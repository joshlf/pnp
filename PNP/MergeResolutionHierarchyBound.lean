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
import PNP.MergeResolutionHierarchyBase
import PNP.MergeResolutionHierarchyPart

/-!
# Generalized Extended-Chain Block-Counting & Master Lower Bound (`Section 6`)

This module finishes the generalized `Section 6` lower-bound engine for `ExtChainCNF spec`
of Vinyals, Li, Fleming, Kolokolova, and Ganesh (*SAT 2023*,
`https://doi.org/10.4230/LIPIcs.SAT.2023.27`; preprint `arXiv:2304.09422v1`,
`https://doi.org/10.48550/arXiv.2304.09422`):

1. **`Lemma 5.4` (`lemma_5_4_ext_uses_all_A`):** Every pruned single-chain derivation of a
   `W`-clause that depends on an `X`-axiom uses every `A_{j, b}` block.
2. **Block-Counting (`Lemma 5.10`, `lemma_5_10_ext_wAx_lower_bound`):** For `1 <= extraMinQ`,
   `(n - 1 - extraMinQ) * (k - wBlockCountExt C) <= 4 * R`.
3. **Master `NoWReuse` Lower Bound (`theorem_6_ext_exactGeneralRMADAG_lower_bound`):** Yields
   `15 * m * (n - 1 - extraMinQ) * ceilLog2Exact n <= 16 * exactDAGResolveCount pi`.
-/

set_option autoImplicit false

namespace PNP.MergeResolutionHierarchyBound

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.CDCLAssertingLearningCore
open PNP.MergeResolutionCore
open PNP.MergeResolutionDAG
open PNP.MergeResolutionPrune
open PNP.MergeResolutionLowerBound
open PNP.MergeResolutionSeparation
open PNP.MergeResolutionConsequences
open PNP.MergeResolutionHierarchyBase
open PNP.MergeResolutionHierarchyPart

/-! ## Section 4: `Lemma 5.4`, Block-Counting `Lemma 5.10`, & Master `Section 6` Lower Bound -/

private theorem hb_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun (h : x = a) => hnd.1 (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem _ hx))
      have ih := hb_nodup_length_le_of_subset as (l₂.erase a) hnd.2 hsub'
      have hlen : (l₂.erase a).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
      rw [List.length_cons]; omega

private theorem hb_list_filter_le_of_imp {α : Type} (l : List α) (f g : α → Bool)
    (himp : ∀ a ∈ l, f a = true → g a = true) : (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      rw [List.filter_cons, List.filter_cons]
      have iha := ih fun y hy => himp y (List.mem_cons_of_mem _ hy)
      have ha := himp a List.mem_cons_self
      cases hfa : f a <;> cases hga : g a
      · simp [iha]
      · simp; omega
      · exact absurd (ha hfa) (by rw [hga]; decide)
      · simp; omega

private theorem hb_wBlockCountExt_mono {k m n extra : Nat} {hasTail : Bool} (hn : 0 < n)
    {c₁ c₂ : Clause (extNumVars k m n hasTail extra)} (hsub : ClauseSubset c₁ c₂) :
    wBlockCountExt k m n extra hasTail hn c₁ ≤ wBlockCountExt k m n extra hasTail hn c₂ := by
  unfold wBlockCountExt wBlocksOfClauseExt
  apply hb_list_filter_le_of_imp
  intro j _ hj
  rw [List.any_eq_true] at hj ⊢
  obtain ⟨lt, hlt, hl⟩ := hj
  exact ⟨lt, hsub lt hlt, hl⟩

private theorem hb_extXVar_ne_wVar {k m n extra : Nat} {hasTail : Bool} {i : Nat}
    (hi : i < xVarCount k m hasTail) (j : Fin k) (q : Fin n) :
    @xVarExtIdx k m n hasTail extra i hi ≠ wVarExtIdx j q := fun h => by
  have hv := congrArg Fin.val h; dsimp only [xVarExtIdx, wVarExtIdx] at hv; omega

private theorem hp_xVarExtIdx_inj {k m n extra : Nat} {hasTail : Bool} {i₁ i₂ : Nat}
    {h₁ : i₁ < xVarCount k m hasTail} {h₂ : i₂ < xVarCount k m hasTail}
    (heq : @xVarExtIdx k m n hasTail extra i₁ h₁ = xVarExtIdx i₂ h₂) : i₁ = i₂ :=
  congrArg Fin.val heq

private theorem hp_ext_wAxioms_all_wVars {extra extraMinQ k m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hnq : extraMinQ ≤ n) (hasTail : Bool)
    {c : Clause (extNumVars k m n hasTail extra)}
    (hc : c ∈ chainWClausesExt k m n hasTail extra ++ allExtraWClauses spec k m n hasTail hnq) :
    isWClauseBool isWExtVar c = true := by
  rcases List.mem_append.mp hc with hW | hE
  · unfold chainWClausesExt at hW
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hW
    obtain ⟨j, q, rfl | rfl⟩ := hW <;>
    · unfold wEqClauseExt isWClauseBool
      simp only [List.all_cons, List.all_nil, Bool.and_true, isWExtVar, wVarExtIdx]
      exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  · unfold allExtraWClauses extraBlockClauses at hE
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hE
    obtain ⟨j, c_s, _, rfl⟩ := hE
    unfold isWClauseBool; rw [List.all_eq_true]
    intro lt hlt; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt
    rcases p with ⟨p1, p2⟩
    cases p1 <;>
    · dsimp only [instExtLit, isWExtVar, wVarExtIdx, extraVarExtIdx]
      exact decide_eq_true (by omega)

private theorem no_neg_x_before_missing_ext {extra extraMinQ k n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 2 ≤ k) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n)
    {nodes : List (ExactDAGNode (extNumVars k 1 n false extra))}
    (hv : exactDAGNodesValid
      (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) nodes)
    (r : Nat) (hr_lt : r + 1 < k) (target : Nat)
    (hmiss : ∀ a c, ExactDAGAncestor nodes a target → nodes[a]? = some (.axiomNode c) →
      c ≠ xChainClauseExt (by omega) (by omega) ⟨r + 1, by omega⟩ true ∧
      c ≠ xChainClauseExt (by omega) (by omega) ⟨r + 1, by omega⟩ false) :
    let hrx : r < xVarCount k 1 false := by unfold xVarCount; simp; omega
    let xNeg : Lit (extNumVars k 1 n false extra) := ⟨xVarExtIdx r hrx, false⟩
    (∀ u, (hu : u < nodes.length) → ExactDAGAncestor nodes u target →
      xNeg ∉ (nodes[u]'hu).clause) ∧
    (∀ a u b, ExactDAGAncestor nodes a u → ExactDAGAncestor nodes u target →
      nodes[a]? = some (.axiomNode
        (xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ b)) →
      ∀ hu : u < nodes.length, ⟨xVarExtIdx r hrx, true⟩ ∈ (nodes[u]'hu).clause) := by
  intro hrx xNeg
  have hnot_neg_ax : ∀ {c : Clause (extNumVars k 1 n false extra)},
      c ∈ ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false →
      c ≠ xChainClauseExt (by omega) (by omega) ⟨r + 1, by omega⟩ true →
      c ≠ xChainClauseExt (by omega) (by omega) ⟨r + 1, by omega⟩ false →
      xNeg ∉ c := by
    intro c hc hnt hnf hmem
    unfold ExtChainCNF at hc
    rcases List.mem_append.mp hc with hWE | hX
    · have hwc := (List.all_eq_true.mp (hp_ext_wAxioms_all_wVars spec hnq false hWE)) xNeg hmem
      dsimp only [xNeg, isWExtVar, xVarExtIdx] at hwc
      have : xVarCount k 1 false ≤ r := of_decide_eq_true hwc
      omega
    · unfold chainXClausesExt xTailClausesExt at hX
      simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hX
      obtain ⟨i, _, rfl | rfl⟩ := hX <;>
      · simp only [xChainClauseExt, aGuardLitsExt, aXStepLitsExt, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with (h | h) | (h | h)
        · exact absurd (congrArg Lit.var h) (hb_extXVar_ne_wVar hrx _ _)
        · exact absurd (congrArg Lit.var h) (hb_extXVar_ne_wVar hrx _ _)
        · split_ifs at h with hp
          · simp only [List.mem_singleton] at h
            have heq : i.1 - 1 = r := by
              have hv := congrArg Fin.val (congrArg Lit.var h).symm
              simpa [xNeg, xVarExtIdx] using hv
            have hi_eq : i = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi_eq] at hnt hnf
            first | exact hnt rfl | exact hnf rfl
          · cases h
        · split_ifs at h with hnx
          · simp only [List.mem_singleton] at h
            cases congrArg Lit.sign h
          · cases h
  have hno_neg : ∀ u, (hu : u < nodes.length) → ExactDAGAncestor nodes u target →
      xNeg ∉ (nodes[u]'hu).clause := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
        intro hu ha
        have hs := hv u hu
        cases hnd : nodes[u] with
        | axiomNode c =>
            rw [hnd] at hs
            have hm := hmiss u c ha (by rw [List.getElem?_eq_getElem hu, hnd])
            exact hnot_neg_ax hs.1 hm.1 hm.2
        | resolveNode iL iR piv cl =>
            have hq : nodes[u]? = some (.resolveNode iL iR piv cl) := by
              rw [List.getElem?_eq_getElem hu, hnd]
            rw [hnd] at hs
            obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
            have hiLn := Nat.lt_trans hiL hu
            have hiRn := Nat.lt_trans hiR hu
            have hnL_e : nodes[iL]'hiLn = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
            have hnR_e : nodes[iR]'hiRn = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
            have h1 := hnL_e ▸ ih iL hiL hiLn (exactDAGAncestor_trans (.stepL hu hq (.refl iL hiLn)) ha)
            have h2 := hnR_e ▸ ih iR hiR hiRn (exactDAGAncestor_trans (.stepR hu hq (.refl iR hiRn)) ha)
            intro hx
            rcases (hres.2.2 xNeg).mp hx with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact h1 hm
            · exact h2 hm
  have hpos : ∀ a u b, ExactDAGAncestor nodes a u → ExactDAGAncestor nodes u target →
      nodes[a]? = some (.axiomNode (xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ b)) →
      ∀ hu : u < nodes.length, ⟨xVarExtIdx r hrx, true⟩ ∈ (nodes[u]'hu).clause := by
    intro a u b hau
    induction hau with
    | refl _ =>
        intro _ hax hu
        simp only [List.getElem?_eq_getElem hu, Option.some.injEq] at hax
        have hcl := congrArg ExactDAGNode.clause hax
        rw [hcl]; unfold xChainClauseExt aXStepLitsExt
        exact List.mem_append_right _ (List.mem_append_right _ (by simp [hrx]))
    | @stepL iL iR u' piv cl hu' hnd hauL ih =>
        intro hat hax _
        have hs := hv u' hu'
        have hu_e : nodes[u']'hu' = .resolveNode iL iR piv cl :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hnd])
        rw [hu_e] at hs
        obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
        have hiLn : iL < nodes.length := Nat.lt_trans hiL hu'
        have hiRn : iR < nodes.length := Nat.lt_trans hiR hu'
        have hnL_e : nodes[iL]'hiLn = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
        have hnR_e : nodes[iR]'hiRn = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
        have hposL : ⟨xVarExtIdx r hrx, true⟩ ∈ nL.clause :=
          hnL_e ▸ ih (exactDAGAncestor_trans (.stepL hu' hnd (.refl iL hiLn)) hat) hax hiLn
        have hneg_R : xNeg ∉ nR.clause :=
          hnR_e ▸ hno_neg iR hiRn (exactDAGAncestor_trans (.stepR hu' hnd (.refl iR hiRn)) hat)
        dsimp only [xNeg] at hneg_R
        have hpiv_ne : piv ≠ xVarExtIdx r hrx := fun hpiv => by
          have h2 := hres.2.1; rw [hpiv] at h2; exact hneg_R h2
        have hmem : ⟨xVarExtIdx r hrx, true⟩ ∈ cl :=
          (hres.2.2 _).mpr (Or.inl ⟨hposL, fun h => hpiv_ne (congrArg Lit.var h).symm⟩)
        rwa [hu_e]
    | @stepR iL iR u' piv cl hu' hnd hauR ih =>
        intro hat hax _
        have hs := hv u' hu'
        have hu_e : nodes[u']'hu' = .resolveNode iL iR piv cl :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hnd])
        rw [hu_e] at hs
        obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
        have hiLn : iL < nodes.length := Nat.lt_trans hiL hu'
        have hiRn : iR < nodes.length := Nat.lt_trans hiR hu'
        have hnL_e : nodes[iL]'hiLn = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
        have hnR_e : nodes[iR]'hiRn = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
        have hposR : ⟨xVarExtIdx r hrx, true⟩ ∈ nR.clause :=
          hnR_e ▸ ih (exactDAGAncestor_trans (.stepR hu' hnd (.refl iR hiRn)) hat) hax hiRn
        have hneg_R : xNeg ∉ nR.clause :=
          hnR_e ▸ hno_neg iR hiRn (exactDAGAncestor_trans (.stepR hu' hnd (.refl iR hiRn)) hat)
        dsimp only [xNeg] at hneg_R
        have hpiv_ne : piv ≠ xVarExtIdx r hrx := fun hpiv => by
          have h2 := hres.2.1; rw [hpiv] at h2; exact hneg_R h2
        have hmem : ⟨xVarExtIdx r hrx, true⟩ ∈ cl :=
          (hres.2.2 _).mpr (Or.inr ⟨hposR, fun h => hpiv_ne (congrArg Lit.var h).symm⟩)
        rwa [hu_e]
  exact ⟨fun u hu ha => hno_neg u hu ha, fun a u b hau hat hax hu => hpos a u b hau hat hax hu⟩

private theorem no_pos_x_after_missing_ext {extra extraMinQ k n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 2 ≤ k) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n)
    {nodes : List (ExactDAGNode (extNumVars k 1 n false extra))}
    (hv : exactDAGNodesValid
      (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) nodes)
    (r : Nat) (hr_lt : r + 1 < k) (target : Nat)
    (hmiss : ∀ a c, ExactDAGAncestor nodes a target → nodes[a]? = some (.axiomNode c) →
      c ≠ xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ true ∧
      c ≠ xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ false) :
    let hrx : r < xVarCount k 1 false := by unfold xVarCount; simp; omega
    let xPos : Lit (extNumVars k 1 n false extra) := ⟨xVarExtIdx r hrx, true⟩
    (∀ u, (hu : u < nodes.length) → ExactDAGAncestor nodes u target →
      xPos ∉ (nodes[u]'hu).clause) ∧
    (∀ a u b, ExactDAGAncestor nodes a u → ExactDAGAncestor nodes u target →
      nodes[a]? = some (.axiomNode
        (xChainClauseExt (by omega) (by omega) ⟨r + 1, by omega⟩ b)) →
      ∀ hu : u < nodes.length, ⟨xVarExtIdx r hrx, false⟩ ∈ (nodes[u]'hu).clause) := by
  intro hrx xPos
  have hnot_pos_ax : ∀ {c : Clause (extNumVars k 1 n false extra)},
      c ∈ ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false →
      c ≠ xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ true →
      c ≠ xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ false →
      xPos ∉ c := by
    intro c hc hnt hnf hmem
    unfold ExtChainCNF at hc
    rcases List.mem_append.mp hc with hWE | hX
    · have hwc := (List.all_eq_true.mp (hp_ext_wAxioms_all_wVars spec hnq false hWE)) xPos hmem
      dsimp only [xPos, isWExtVar, xVarExtIdx] at hwc
      have : xVarCount k 1 false ≤ r := of_decide_eq_true hwc
      omega
    · unfold chainXClausesExt xTailClausesExt at hX
      simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hX
      obtain ⟨i, _, rfl | rfl⟩ := hX <;>
      · simp only [xChainClauseExt, aGuardLitsExt, aXStepLitsExt, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with (h | h) | (h | h)
        · exact absurd (congrArg Lit.var h) (hb_extXVar_ne_wVar hrx _ _)
        · exact absurd (congrArg Lit.var h) (hb_extXVar_ne_wVar hrx _ _)
        · split_ifs at h with hp
          · simp only [List.mem_singleton] at h; cases congrArg Lit.sign h
          · cases h
        · split_ifs at h with hnx
          · simp only [List.mem_singleton] at h
            have heq : i.1 = r := by
              have hv := congrArg Fin.val (congrArg Lit.var h).symm
              simpa [xPos, xVarExtIdx] using hv
            have hi_eq : i = ⟨r, by omega⟩ := Fin.ext heq
            rw [hi_eq] at hnt hnf
            first | exact hnt rfl | exact hnf rfl
          · cases h
  have hno_pos : ∀ u, (hu : u < nodes.length) → ExactDAGAncestor nodes u target →
      xPos ∉ (nodes[u]'hu).clause := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
        intro hu ha
        have hs := hv u hu
        cases hnd : nodes[u] with
        | axiomNode c =>
            rw [hnd] at hs
            have hm := hmiss u c ha (by rw [List.getElem?_eq_getElem hu, hnd])
            exact hnot_pos_ax hs.1 hm.1 hm.2
        | resolveNode iL iR piv cl =>
            have hq : nodes[u]? = some (.resolveNode iL iR piv cl) := by
              rw [List.getElem?_eq_getElem hu, hnd]
            rw [hnd] at hs
            obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
            have hiLn := Nat.lt_trans hiL hu
            have hiRn := Nat.lt_trans hiR hu
            have hnL_e : nodes[iL]'hiLn = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
            have hnR_e : nodes[iR]'hiRn = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
            have h1 := hnL_e ▸ ih iL hiL hiLn (exactDAGAncestor_trans (.stepL hu hq (.refl iL hiLn)) ha)
            have h2 := hnR_e ▸ ih iR hiR hiRn (exactDAGAncestor_trans (.stepR hu hq (.refl iR hiRn)) ha)
            intro hx
            rcases (hres.2.2 xPos).mp hx with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact h1 hm
            · exact h2 hm
  have hneg : ∀ a u b, ExactDAGAncestor nodes a u → ExactDAGAncestor nodes u target →
      nodes[a]? = some (.axiomNode (xChainClauseExt (by omega) (by omega) ⟨r + 1, by omega⟩ b)) →
      ∀ hu : u < nodes.length, ⟨xVarExtIdx r hrx, false⟩ ∈ (nodes[u]'hu).clause := by
    intro a u b hau
    induction hau with
    | refl _ =>
        intro _ hax hu
        simp only [List.getElem?_eq_getElem hu, Option.some.injEq] at hax
        have hcl := congrArg ExactDAGNode.clause hax
        rw [hcl]; unfold xChainClauseExt aXStepLitsExt
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        have h1pos : 0 < r + 1 := Nat.succ_pos r
        simp only [h1pos, ↓reduceDIte, List.mem_singleton]; rfl
    | @stepL iL iR u' piv cl hu' hnd hauL ih =>
        intro hat hax _
        have hs := hv u' hu'
        have hu_e : nodes[u']'hu' = .resolveNode iL iR piv cl :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hnd])
        rw [hu_e] at hs
        obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
        have hiLn : iL < nodes.length := Nat.lt_trans hiL hu'
        have hiRn : iR < nodes.length := Nat.lt_trans hiR hu'
        have hnL_e : nodes[iL]'hiLn = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
        have hnR_e : nodes[iR]'hiRn = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
        have hnegL : ⟨xVarExtIdx r hrx, false⟩ ∈ nL.clause :=
          hnL_e ▸ ih (exactDAGAncestor_trans (.stepL hu' hnd (.refl iL hiLn)) hat) hax hiLn
        have hpos_L : xPos ∉ nL.clause :=
          hnL_e ▸ hno_pos iL hiLn (exactDAGAncestor_trans (.stepL hu' hnd (.refl iL hiLn)) hat)
        dsimp only [xPos] at hpos_L
        have hpiv_ne : piv ≠ xVarExtIdx r hrx := fun hpiv => by
          have h1 := hres.1; rw [hpiv] at h1; exact hpos_L h1
        have hmem : ⟨xVarExtIdx r hrx, false⟩ ∈ cl :=
          (hres.2.2 _).mpr (Or.inl ⟨hnegL, fun h => hpiv_ne (congrArg Lit.var h).symm⟩)
        rwa [hu_e]
    | @stepR iL iR u' piv cl hu' hnd hauR ih =>
        intro hat hax _
        have hs := hv u' hu'
        have hu_e : nodes[u']'hu' = .resolveNode iL iR piv cl :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hu', hnd])
        rw [hu_e] at hs
        obtain ⟨hiL, hiR, nL, nR, hnL, hnR, hres, _⟩ := hs
        have hiLn : iL < nodes.length := Nat.lt_trans hiL hu'
        have hiRn : iR < nodes.length := Nat.lt_trans hiR hu'
        have hnL_e : nodes[iL]'hiLn = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiLn, hnL])
        have hnR_e : nodes[iR]'hiRn = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hiRn, hnR])
        have hnegR : ⟨xVarExtIdx r hrx, false⟩ ∈ nR.clause :=
          hnR_e ▸ ih (exactDAGAncestor_trans (.stepR hu' hnd (.refl iR hiRn)) hat) hax hiRn
        have hpos_L : xPos ∉ nL.clause :=
          hnL_e ▸ hno_pos iL hiLn (exactDAGAncestor_trans (.stepL hu' hnd (.refl iL hiLn)) hat)
        dsimp only [xPos] at hpos_L
        have hpiv_ne : piv ≠ xVarExtIdx r hrx := fun hpiv => by
          have h1 := hres.1; rw [hpiv] at h1; exact hpos_L h1
        have hmem : ⟨xVarExtIdx r hrx, false⟩ ∈ cl :=
          (hres.2.2 _).mpr (Or.inr ⟨hnegR, fun h => hpiv_ne (congrArg Lit.var h).symm⟩)
        rwa [hu_e]
  exact ⟨fun u hu ha => hno_pos u hu ha, fun a u b hau hat hax hu => hneg a u b hau hat hax hu⟩

private theorem lemma_5_4_ext_uses_all_A {extra extraMinQ k n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 2 ≤ k) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n)
    {nodes : List (ExactDAGNode (extNumVars k 1 n false extra))}
    (hv : exactDAGNodesValid
      (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) nodes)
    (hne : nodes ≠ [])
    (hW : isWClauseBool isWExtVar (nodes.getLast hne).clause = true)
    (hdepX : exactNodeDependsX isWExtVar nodes (nodes.length - 1) = true) :
    ∀ j : Fin k, ∃ a b, ExactDAGAncestor nodes a (nodes.length - 1) ∧
      nodes[a]? = some (.axiomNode (xChainClauseExt (by omega) (by omega) ⟨j.1, by
        have := j.2; omega⟩ b)) := by
  have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
  have hlast_lt : nodes.length - 1 < nodes.length := Nat.sub_lt hlen_pos Nat.one_pos
  have hlast_eq : nodes.getLast hne = nodes[nodes.length - 1]'hlast_lt := List.getLast_eq_getElem hne
  rw [hlast_eq] at hW
  let usesA : Nat → Prop := fun r =>
    ∃ (a : Nat) (b : Bool) (hr : r < k), ExactDAGAncestor nodes a (nodes.length - 1) ∧
      nodes[a]? = some (.axiomNode (xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ b))
  have h_adj_fwd : ∀ r, r + 1 < k → usesA r → usesA (r + 1) := by
    intro r hr ⟨a, b, _, ha_anc, hax⟩
    by_contra hno
    have hmiss : ∀ a' c, ExactDAGAncestor nodes a' (nodes.length - 1) →
        nodes[a']? = some (.axiomNode c) →
        c ≠ xChainClauseExt (by omega) (by omega) ⟨r + 1, by omega⟩ true ∧
        c ≠ xChainClauseExt (by omega) (by omega) ⟨r + 1, by omega⟩ false := fun a' c ha' hc =>
      ⟨fun heq => hno ⟨a', true, hr, ha', heq ▸ hc⟩,
       fun heq => hno ⟨a', false, hr, ha', heq ▸ hc⟩⟩
    have hspec := (no_neg_x_before_missing_ext spec hk hn hnq hv r hr (nodes.length - 1) hmiss).2
      a (nodes.length - 1) b ha_anc (.refl _ hlast_lt) hax hlast_lt
    have hwl := (List.all_eq_true.mp hW) _ hspec
    dsimp [isWExtVar, xVarExtIdx] at hwl
    have hlt_x : xVarCount k 1 false ≤ r := of_decide_eq_true hwl
    unfold xVarCount at hlt_x; simp at hlt_x; omega
  have h_adj_bwd : ∀ r, r + 1 < k → usesA (r + 1) → usesA r := by
    intro r hr ⟨a, b, _, ha_anc, hax⟩
    by_contra hno
    have hmiss : ∀ a' c, ExactDAGAncestor nodes a' (nodes.length - 1) →
        nodes[a']? = some (.axiomNode c) →
        c ≠ xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ true ∧
        c ≠ xChainClauseExt (by omega) (by omega) ⟨r, by omega⟩ false := fun a' c ha' hc =>
      ⟨fun heq => hno ⟨a', true, by omega, ha', heq ▸ hc⟩,
       fun heq => hno ⟨a', false, by omega, ha', heq ▸ hc⟩⟩
    have hspec := (no_pos_x_after_missing_ext spec hk hn hnq hv r hr (nodes.length - 1) hmiss).2
      a (nodes.length - 1) b ha_anc (.refl _ hlast_lt) hax hlast_lt
    have hwl := (List.all_eq_true.mp hW) _ hspec
    dsimp [isWExtVar, xVarExtIdx] at hwl
    have hlt_x : xVarCount k 1 false ≤ r := of_decide_eq_true hwl
    unfold xVarCount at hlt_x; simp at hlt_x; omega
  have hstep_fwd : ∀ d r, r + d < k → usesA r → usesA (r + d) := by
    intro d
    induction d with
    | zero => intro r _ h; simpa using h
    | succ d ih =>
        intro r hlt h
        rw [show r + (d + 1) = (r + d) + 1 by omega]
        exact h_adj_fwd (r + d) (by omega) (ih r (by omega) h)
  have hstep_bwd : ∀ d r, d ≤ r → r < k → usesA r → usesA (r - d) := by
    intro d
    induction d with
    | zero => intro r _ _ h; simpa using h
    | succ d ih =>
        intro r hd hr h
        have h1 := ih r (by omega) hr h
        have heq : r - d = (r - (d + 1)) + 1 := by omega
        rw [heq] at h1
        exact h_adj_bwd (r - (d + 1)) (by omega) h1
  obtain ⟨a0, c0, ha0_anc, ha0_ax, hnw0⟩ :=
    (exactNodeDependsX_iff_ancestor isWExtVar hv (nodes.length - 1) hlast_lt).mp hdepX
  have ha0_le := (exactDAGAncestor_le (fun m hm => by
    have hs := hv m hm
    cases hnd : nodes[m] with
    | axiomNode _ => trivial
    | resolveNode _ _ _ _ => rw [hnd] at hs; exact ⟨hs.1, hs.2.1⟩) ha0_anc).1
  have ha0_lt : a0 < nodes.length := Nat.lt_of_le_of_lt ha0_le hlast_lt
  have ha0_v := hv a0 ha0_lt
  have ha0_e : nodes[a0]'ha0_lt = .axiomNode c0 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem ha0_lt, ha0_ax])
  rw [ha0_e] at ha0_v
  have hc0_x : c0 ∈ chainXClausesExt k 1 n (by omega) Nat.one_pos (by omega) false extra := by
    unfold ExtChainCNF at ha0_v
    rcases List.mem_append.mp ha0_v.1 with hWE | hX0
    · exfalso
      have hbad := hp_ext_wAxioms_all_wVars spec hnq false hWE
      rw [hbad] at hnw0; cases hnw0
    · exact hX0
  unfold chainXClausesExt xTailClausesExt at hc0_x
  simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hc0_x
  obtain ⟨i0, _, hc0_eq⟩ := hc0_x
  have huses_i0 : usesA i0.1 := by
    have hi0k : i0.1 < k := by have := i0.2; omega
    have hi0_fin : (⟨i0.1, by omega⟩ : Fin (1 * k)) = i0 := Fin.ext rfl
    rcases hc0_eq with rfl | rfl
    · exact ⟨a0, true, hi0k, ha0_anc, by simpa [hi0_fin] using ha0_ax⟩
    · exact ⟨a0, false, hi0k, ha0_anc, by simpa [hi0_fin] using ha0_ax⟩
  intro j
  have huj : usesA j.1 := by
    by_cases hle : i0.1 ≤ j.1
    · have h1 := hstep_fwd (j.1 - i0.1) i0.1 (by omega) huses_i0
      rwa [show i0.1 + (j.1 - i0.1) = j.1 by omega] at h1
    · have h1 := hstep_bwd (i0.1 - j.1) i0.1 (by omega) (by have := i0.2; omega) huses_i0
      rwa [show i0.1 - (i0.1 - j.1) = j.1 by omega] at h1
  obtain ⟨a, b, _, ha, hax⟩ := huj
  exact ⟨a, b, ha, hax⟩

private def nodeIsAnyWAxExt {k n extra : Nat} :
    ExactDAGNode (extNumVars k 1 n false extra) → Bool
  | .axiomNode c => isWClauseBool isWExtVar c
  | .resolveNode _ _ _ _ => false

private def nodeIsWBlockAxExt (k n extra : Nat) (hn : 0 < n) (j : Fin k) :
    ExactDAGNode (extNumVars k 1 n false extra) → Bool
  | .axiomNode c =>
      isWClauseBool isWExtVar c &&
      match c with
      | lt :: _ => decide (wBlockExtOf? k 1 n false extra hn lt.var = some j)
      | [] => false
  | .resolveNode _ _ _ _ => false

private def wAxHitsExt (k n extra : Nat) (hn : 0 < n) (j : Fin k)
    (nd : ExactDAGNode (extNumVars k 1 n false extra)) (qStar : Nat) : Bool :=
  nodeIsWBlockAxExt k n extra hn j nd &&
  match nd with
  | .axiomNode c =>
      c.any (fun lt => decide (lt.var.1 = xVarCount k 1 false + j.1 * (n + extra) + qStar))
  | .resolveNode _ _ _ _ => false

private def adjSignExt {extra extraMinQ : Nat} (k n : Nat) (spec : ExtSpec extra extraMinQ)
    (j : Fin k) (qStar : Nat) (lt : Lit (extNumVars k 1 n false extra)) : Bool :=
  if lt.var.1 < xVarCount k 1 false + j.1 * (n + extra) + n then
    if lt.var.1 < xVarCount k 1 false + j.1 * (n + extra) + qStar then lt.sign else !lt.sign
  else
    let off := lt.var.1 - (xVarCount k 1 false + j.1 * (n + extra) + n)
    if h : off < extra then
      if spec.adjFlip ⟨off, h⟩ then !lt.sign else lt.sign
    else lt.sign

private def HasEffectivePosNegExt {extra extraMinQ k n : Nat}
    (spec : ExtSpec extra extraMinQ) (hn : 0 < n) (j : Fin k) (qStar : Nat)
    (c : Clause (extNumVars k 1 n false extra)) : Prop :=
  (∃ lt ∈ c, wBlockExtOf? k 1 n false extra hn lt.var = some j ∧
    adjSignExt k n spec j qStar lt = true) ∧
  (∃ lt ∈ c, wBlockExtOf? k 1 n false extra hn lt.var = some j ∧
    adjSignExt k n spec j qStar lt = false)

private def EmptyInBlockExt {k n extra : Nat} (hn : 0 < n) (j : Fin k)
    (c : Clause (extNumVars k 1 n false extra)) : Prop :=
  ∀ lt ∈ c, wBlockExtOf? k 1 n false extra hn lt.var ≠ some j

private theorem hp_list_sum_ite_one_le_of_unique {β : Type} (p : β → Bool) :
    ∀ us : List β, us.Nodup → (∀ a ∈ us, ∀ b ∈ us, p a = true → p b = true → a = b) →
      (us.map (fun u => if p u then 1 else 0)).sum ≤ 1
  | [], _, _ => Nat.zero_le _
  | a :: as, hnd, hu => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons]
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact hp_list_sum_ite_one_le_of_unique p as hnd.2 fun x hx y hy =>
            hu x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      | true =>
          have hz : ∀ ys : List β, (∀ y ∈ ys, p y = false) →
              (ys.map (fun u => if p u then 1 else 0)).sum = 0 := by
            intro ys hy; induction ys with
            | nil => rfl
            | cons y ys' ih =>
                rw [List.map_cons, List.sum_cons, hy y List.mem_cons_self]
                simp [ih fun z hz' => hy z (List.mem_cons_of_mem _ hz')]
          have hrest : (as.map (fun u => if p u then 1 else 0)).sum = 0 :=
            hz as fun y hy => Bool.eq_false_iff.mpr fun hpy =>
              hnd.1 (hu y (List.mem_cons_of_mem _ hy) a List.mem_cons_self hpy hpa ▸ hy)
          rw [hrest]; simp

private theorem hp_sum_fin_countP_le_countP {k : Nat} {α : Type} (xs : List α)
    (f : Fin k → α → Bool) (g : α → Bool)
    (huniq : ∀ a j₁ j₂, f j₁ a = true → f j₂ a = true → j₁ = j₂)
    (himp : ∀ j a, f j a = true → g a = true) :
    ((List.finRange k).map (fun j => xs.countP (f j))).sum ≤ xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hadd : ((List.finRange k).map (fun j => (x :: xs).countP (f j))).sum =
          ((List.finRange k).map (fun j => if f j x then 1 else 0)).sum +
          ((List.finRange k).map (fun j => xs.countP (f j))).sum := by
        have hstep : ∀ is : List (Fin k),
            (is.map (fun j => xs.countP (f j) + if f j x then 1 else 0)).sum =
            (is.map (fun j => if f j x then 1 else 0)).sum +
            (is.map (fun j => xs.countP (f j))).sum := by
          intro is; induction is with
          | nil => rfl
          | cons a as iha => simp only [List.map_cons, List.sum_cons]; omega
        rw [← hstep]; congr 1; apply List.map_congr_left; intro j _; rw [List.countP_cons]
      have hhead : ((List.finRange k).map (fun j => if f j x then 1 else 0)).sum ≤
          if g x then 1 else 0 := by
        by_cases hgx : g x = true
        · simp only [hgx, ↓reduceIte]
          exact hp_list_sum_ite_one_le_of_unique (fun j => f j x) (List.finRange k)
            (List.nodup_finRange k) (fun a _ b _ => huniq x a b)
        · have hgf : g x = false := Bool.eq_false_iff.mpr hgx
          simp only [hgf, Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ is : List (Fin k), (is.map (fun j => if f j x then 1 else 0)).sum = 0 := by
            intro is; induction is with
            | nil => rfl
            | cons a as iha =>
                rw [List.map_cons, List.sum_cons, iha]
                have hfa : f a x = false := Bool.eq_false_iff.mpr fun h => by
                  rw [himp a x h] at hgf; cases hgf
                rw [hfa]; rfl
          rw [hz]
      rw [hadd, List.countP_cons]; omega

private theorem wAxExt_count_le_two_mul_resolve {extra extraMinQ k n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 0 < k) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n)
    {nodes : List (ExactDAGNode (extNumVars k 1 n false extra))}
    (hv : exactDAGNodesValid
      (ExtChainCNF spec k 1 n hk Nat.one_pos (by omega) hnq false) nodes)
    (hne : nodes ≠ [])
    (hdepX : exactNodeDependsX isWExtVar nodes (nodes.length - 1) = true)
    (hanc : ∀ u < nodes.length, ExactDAGAncestor nodes u (nodes.length - 1)) :
    nodes.countP nodeIsAnyWAxExt ≤ 2 * nodes.countP exactDAGNodeIsResolve := by
  have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
  have h1 : nodes.countP (nodeIsAnyWAxExt (k := k) (n := n) (extra := extra)) ≤
      ((List.range nodes.length).map (fun u =>
        if match nodes[u]? with
           | some nd => nodeIsAnyWAxExt nd | none => false then 1 else 0)).sum := by
    have hcnt : nodes.countP (nodeIsAnyWAxExt (k := k) (n := n) (extra := extra)) =
        ((List.range nodes.length).filter (fun u =>
          match nodes[u]? with | some nd => nodeIsAnyWAxExt nd | none => false)).length := by
      clear hdepX hanc hv hne hlen_pos
      induction nodes with
      | nil => rfl
      | cons x xs ih =>
          rw [List.countP_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons,
            List.getElem?_cons_zero]
          by_cases hx : nodeIsAnyWAxExt x = true
          · simp only [hx, ↓reduceIte, List.length_cons, List.filter_map, List.length_map]
            rw [ih]; apply congrArg Nat.succ; apply congrArg List.length
            apply List.filter_congr; intro u _; rfl
          · have hxf : nodeIsAnyWAxExt x = false := Bool.eq_false_iff.mpr hx
            simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.filter_map,
              List.length_map]
            rw [ih]; apply congrArg List.length; apply List.filter_congr; intro u _; rfl
    rw [hcnt]
    induction List.range nodes.length with
    | nil => exact Nat.le_refl _
    | cons a as ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        cases match nodes[a]? with | some nd => nodeIsAnyWAxExt nd | none => false <;>
          simp <;> omega
  have h2 : ((List.range nodes.length).map (fun u =>
        if match nodes[u]? with
           | some nd => nodeIsAnyWAxExt nd | none => false then 1 else 0)).sum ≤
      ((List.range nodes.length).map (fun u => exactDAGOutdegree nodes u)).sum := by
    have hle : ∀ (us : List Nat) (f g : Nat → Nat), (∀ u ∈ us, f u ≤ g u) →
        (us.map f).sum ≤ (us.map g).sum := fun us f g h => by
      induction us with
      | nil => exact Nat.le_refl 0
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    apply hle
    intro u hu
    have hu_lt := List.mem_range.mp hu
    rw [List.getElem?_eq_getElem hu_lt]
    by_cases hax : nodeIsAnyWAxExt (nodes[u]'hu_lt) = true
    · simp only [hax, ↓reduceIte]
      have hne_last : u < nodes.length - 1 := by
        by_contra hge
        have hue : u = nodes.length - 1 := by omega
        subst hue
        cases hnd : nodes[nodes.length - 1]'hu_lt with
        | resolveNode _ _ _ _ => rw [hnd] at hax; cases hax
        | axiomNode c =>
            rw [hnd] at hax
            have hq : nodes[nodes.length - 1]? = some (.axiomNode c) := by
              rw [List.getElem?_eq_getElem hu_lt, hnd]
            rw [exactNodeDependsX_axiom isWExtVar nodes hq] at hdepX
            dsimp only [nodeIsAnyWAxExt] at hax
            rw [hax] at hdepX; cases hdepX
      exact exactDAG_outdegree_pos_of_lt_ancestor hv (hanc u hu_lt) hne_last
    · have haxf : nodeIsAnyWAxExt (nodes[u]'hu_lt) = false := Bool.eq_false_iff.mpr hax
      simp only [haxf, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
  exact Nat.le_trans h1 (Nat.le_trans h2 (exactDAG_sum_outdegree_le_two_mul_resolve nodes nodes.length))

private theorem hp_exists_false_of_filter_lt {α : Type} {l : List α} {p : α → Bool}
    (hlt : (l.filter p).length < l.length) : ∃ x ∈ l, p x = false := by
  induction l with
  | nil => simp at hlt
  | cons a as ih =>
      rw [List.filter_cons, List.length_cons] at hlt
      cases hpa : p a with
      | false => exact ⟨a, List.mem_cons_self, hpa⟩
      | true =>
          simp only [hpa, ↓reduceIte, List.length_cons] at hlt
          obtain ⟨x, hx, hpx⟩ := ih (by omega)
          exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

private theorem wAxHitsExt_sum_le_two {extra extraMinQ k n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 2 ≤ k) (hn : 2 ≤ n) (hnq : extraMinQ ≤ n) (j : Fin k)
    {nodes : List (ExactDAGNode (extNumVars k 1 n false extra))}
    (hv : exactDAGNodesValid
      (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) nodes)
    (nd : ExactDAGNode (extNumVars k 1 n false extra)) (hnd : nd ∈ nodes) :
    ((List.range (n - 1 - extraMinQ)).map
      (fun q0 => if wAxHitsExt k n extra (by omega) j nd (q0 + extraMinQ) then 1 else 0)).sum ≤
      if nodeIsWBlockAxExt k n extra (by omega) j nd then 2 else 0 := by
  by_cases hwb : nodeIsWBlockAxExt k n extra (by omega) j nd = true
  · simp only [hwb, ↓reduceIte]
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hnd
    have hvs := hv idx hidx
    cases hne : nodes[idx]'hidx with
    | resolveNode _ _ _ _ => rw [hne] at hwb; cases hwb
    | axiomNode c =>
        rw [hne] at hvs hwb
        have hW : isWClauseBool isWExtVar c = true := (Bool.and_eq_true _ _).mp hwb |>.1
        have hcWE : c ∈ chainWClausesExt k 1 n false extra ++
            allExtraWClauses spec k 1 n false hnq := by
          unfold ExtChainCNF at hvs
          rcases List.mem_append.mp hvs.1 with hWE | hX0
          · exact hWE
          · exfalso
            unfold chainXClausesExt xTailClausesExt at hX0
            simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
              List.mem_cons, List.not_mem_nil, or_false] at hX0
            obtain ⟨r, _, hr⟩ := hX0
            have hx0_mem : ∃ x0 : Nat, ∃ hx0 : x0 < xVarCount k 1 false,
                ∃ sg, (⟨xVarExtIdx x0 hx0, sg⟩ : Lit (extNumVars k 1 n false extra)) ∈ c := by
              by_cases hx0 : r.1 < xVarCount k 1 false
              · refine ⟨r.1, hx0, true, ?_⟩
                rcases hr with rfl | rfl <;>
                · unfold xChainClauseExt aXStepLitsExt
                  exact List.mem_append_right _ (List.mem_append_right _ (by simp [hx0]))
              · have hrk : r.1 < k := by simpa using r.2
                have hr0 : 0 < r.1 := by unfold xVarCount at hx0; simp at hx0; omega
                have hx1 : r.1 - 1 < xVarCount k 1 false := by unfold xVarCount; simp; omega
                refine ⟨r.1 - 1, hx1, false, ?_⟩
                rcases hr with rfl | rfl <;>
                · unfold xChainClauseExt aXStepLitsExt
                  exact List.mem_append_right _ (List.mem_append_left _ (by simp [hr0]))
            obtain ⟨x0, hx0, sg, hmem⟩ := hx0_mem
            have hwt := (List.all_eq_true.mp hW) _ hmem
            dsimp [isWExtVar, xVarExtIdx] at hwt; exact absurd (of_decide_eq_true hwt) (by omega)
        rcases List.mem_append.mp hcWE with hcW | hcE
        · unfold chainWClausesExt at hcW
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false] at hcW
          obtain ⟨j0, q, hceq⟩ := hcW
          have hhit_lit : ∀ (l : Lit (extNumVars k 1 n false extra)),
              ((List.range (n - 1 - extraMinQ)).map (fun q0 =>
                if decide (l.var.1 =
                  xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ)) then 1 else 0)).sum ≤
                1 := by
            intro l
            refine hp_list_sum_ite_one_le_of_unique
              (fun q0 => decide (l.var.1 =
                xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ)))
              (List.range (n - 1 - extraMinQ)) List.nodup_range fun a _ b _ ha hb => ?_
            have ha' := of_decide_eq_true ha; have hb' := of_decide_eq_true hb; omega
          have hstep_c : ∀ l₁ l₂ : Lit (extNumVars k 1 n false extra), c = [l₁, l₂] →
              ((List.range (n - 1 - extraMinQ)).map (fun q0 =>
                if wAxHitsExt k n extra (by omega) j (.axiomNode c) (q0 + extraMinQ)
                then 1 else 0)).sum ≤ 2 := by
            intro l₁ l₂ rfl
            have hle1 : ((List.range (n - 1 - extraMinQ)).map (fun q0 =>
                if wAxHitsExt k n extra (by omega) j (.axiomNode [l₁, l₂]) (q0 + extraMinQ)
                then 1 else 0)).sum ≤
                ((List.range (n - 1 - extraMinQ)).map (fun q0 =>
                  (if decide (l₁.var.1 =
                    xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ)) then 1 else 0) +
                  (if decide (l₂.var.1 =
                    xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ))
                    then 1 else 0))).sum := by
              have hmap_le : ∀ (us : List Nat) (f g : Nat → Nat), (∀ u ∈ us, f u ≤ g u) →
                  (us.map f).sum ≤ (us.map g).sum := fun us f g h => by
                induction us with
                | nil => exact Nat.le_refl 0
                | cons a as ihu =>
                    simp only [List.map_cons, List.sum_cons]
                    exact Nat.add_le_add (h a List.mem_cons_self)
                      (ihu fun y hy => h y (List.mem_cons_of_mem _ hy))
              apply hmap_le; intro q0 _
              dsimp only [wAxHitsExt]
              cases hc1 : decide (l₁.var.1 =
                  xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ)) <;>
                cases hc2 : decide (l₂.var.1 =
                  xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ)) <;>
                simp [hc1, hc2, hwb]
            have hsplit : ∀ us : List Nat,
                (us.map (fun q0 =>
                  (if decide (l₁.var.1 =
                    xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ)) then 1 else 0) +
                  (if decide (l₂.var.1 =
                    xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ))
                    then 1 else 0))).sum =
                (us.map (fun q0 => if decide (l₁.var.1 =
                  xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ))
                  then 1 else 0)).sum +
                (us.map (fun q0 => if decide (l₂.var.1 =
                  xVarCount k 1 false + j.1 * (n + extra) + (q0 + extraMinQ))
                  then 1 else 0)).sum := by
              intro us; induction us with
              | nil => rfl
              | cons a as ihu => simp only [List.map_cons, List.sum_cons]; omega
            rw [hsplit] at hle1
            exact Nat.le_trans hle1 (Nat.add_le_add (hhit_lit l₁) (hhit_lit l₂))
          rcases hceq with rfl | rfl <;> [exact hstep_c _ _ rfl; exact hstep_c _ _ rfl]
        · unfold allExtraWClauses extraBlockClauses at hcE
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hcE
          obtain ⟨j0, c_s, hc_sm, rfl⟩ := hcE
          have hne_cs : c_s ≠ [] := fun h => by
            have := List.all_eq_true.mp spec.nonempty c_s hc_sm; simp [h] at this
          have hj0_eq : j0 = j := by
            cases hcs : c_s with
            | nil => exact absurd hcs hne_cs
            | cons p0 ps =>
                dsimp only [nodeIsWBlockAxExt] at hwb
                rw [hcs, List.map_cons, Bool.and_eq_true] at hwb
                have hwb2 := of_decide_eq_true hwb.2
                cases hp0 : p0.1 with
                | inl q0 =>
                    dsimp only [instExtLit] at hwb2
                    rw [hp0, wBlockExtOf_wVar] at hwb2; exact Option.some.inj hwb2
                | inr e0 =>
                    dsimp only [instExtLit] at hwb2
                    rw [hp0, wBlockExtOf_extraVar] at hwb2; exact Option.some.inj hwb2
          have hzero : ∀ q0 ∈ List.range (n - 1 - extraMinQ),
              wAxHitsExt k n extra (by omega) j
                (.axiomNode (c_s.map (instExtLit hnq j0))) (q0 + extraMinQ) = false := by
            intro q0 hq0
            have hq0_lt := List.mem_range.mp hq0
            rw [Bool.eq_false_iff]; intro ht
            dsimp only [wAxHitsExt] at ht
            rw [Bool.and_eq_true, List.any_eq_true] at ht
            obtain ⟨lt, hlt_m, hlt_eq⟩ := ht.2
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt_m
            have hveq := of_decide_eq_true hlt_eq
            rw [hj0_eq] at hveq
            cases hp1 : p.1 with
            | inl q1 =>
                dsimp only [instExtLit] at hveq; rw [hp1] at hveq
                dsimp only [wVarExtIdx] at hveq
                have hq1_lt := q1.2; omega
            | inr e1 =>
                dsimp only [instExtLit] at hveq; rw [hp1] at hveq
                dsimp only [extraVarExtIdx] at hveq; omega
          have hsum0 : ∀ qs : List Nat,
              (∀ q0 ∈ qs, wAxHitsExt k n extra (by omega) j
                (.axiomNode (c_s.map (instExtLit hnq j0))) (q0 + extraMinQ) = false) →
              (qs.map (fun q0 => if wAxHitsExt k n extra (by omega) j
                (.axiomNode (c_s.map (instExtLit hnq j0))) (q0 + extraMinQ) then 1 else 0)).sum =
                0 := fun qs hq => by
            induction qs with
            | nil => rfl
            | cons a as ihq =>
                rw [List.map_cons, List.sum_cons, hq a List.mem_cons_self]
                simp [ihq fun b hb => hq b (List.mem_cons_of_mem _ hb)]
          rw [hsum0 _ hzero]; exact Nat.zero_le _
  · have hwbf : nodeIsWBlockAxExt k n extra (by omega) j nd = false := Bool.eq_false_iff.mpr hwb
    simp only [hwbf, Bool.false_eq_true, ↓reduceIte]
    have hz : ∀ us : List Nat,
        (us.map (fun q0 =>
          if wAxHitsExt k n extra (by omega) j nd (q0 + extraMinQ) then 1 else 0)).sum = 0 := by
      intro us; induction us with
      | nil => rfl
      | cons a as ih => rw [List.map_cons, List.sum_cons, ih]; simp [wAxHitsExt, hwbf]
    rw [hz]

private theorem hp_lemma_5_10_ext_step_hasEff {extra extraMinQ k n : Nat}
    (spec : ExtSpec extra extraMinQ) (hn : 2 ≤ n) (j : Fin k) (qStar : Nat)
    {c₁ c₂ c : Clause (extNumVars k 1 n false extra)}
    {piv : Fin (extNumVars k 1 n false extra)}
    (hres : IsExactResolve c₁ c₂ piv c)
    (h1 : EmptyInBlockExt (by omega) j c₁ ∨ HasEffectivePosNegExt spec (by omega) j qStar c₁)
    (h2 : EmptyInBlockExt (by omega) j c₂ ∨ HasEffectivePosNegExt spec (by omega) j qStar c₂) :
    (HasEffectivePosNegExt spec (by omega) j qStar c₁ →
      HasEffectivePosNegExt spec (by omega) j qStar c) ∧
    (HasEffectivePosNegExt spec (by omega) j qStar c₂ →
      HasEffectivePosNegExt spec (by omega) j qStar c) ∧
    (EmptyInBlockExt (by omega) j c ∨ HasEffectivePosNegExt spec (by omega) j qStar c) := by
  have hL : HasEffectivePosNegExt spec (by omega) j qStar c₁ →
      HasEffectivePosNegExt spec (by omega) j qStar c := by
    intro hpn1
    rcases h2 with hemp2 | hpn2
    · have hp_ne : wBlockExtOf? k 1 n false extra (by omega) piv ≠ some j :=
        hemp2 ⟨piv, false⟩ hres.2.1
      refine ⟨?_, ?_⟩
      · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn1.1
        have hne : lt ≠ ⟨piv, true⟩ := fun heq => by rw [heq] at hwb; exact hp_ne hwb
        exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hwb, hadj⟩
      · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn1.2
        have hne : lt ≠ ⟨piv, true⟩ := fun heq => by rw [heq] at hwb; exact hp_ne hwb
        exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hwb, hadj⟩
    · by_cases hpj : wBlockExtOf? k 1 n false extra (by omega) piv = some j
      · have hopp : adjSignExt k n spec j qStar ⟨piv, true⟩ =
            !adjSignExt k n spec j qStar ⟨piv, false⟩ := by
          dsimp only [adjSignExt]
          split_ifs with h1lt h2lt _ h3lt <;> simp
        cases hsg : adjSignExt k n spec j qStar ⟨piv, true⟩ with
        | true =>
            have hsf : adjSignExt k n spec j qStar ⟨piv, false⟩ = false := by
              rw [hsg] at hopp; exact Bool.eq_false_iff.mpr fun h => by rw [h] at hopp; cases hopp
            obtain ⟨lt1, hlt1, hwb1, ha1⟩ := hpn1.2
            obtain ⟨lt2, hlt2, hwb2, ha2⟩ := hpn2.1
            have hne1 : lt1 ≠ ⟨piv, true⟩ := fun heq => by rw [heq, hsg] at ha1; cases ha1
            have hne2 : lt2 ≠ ⟨piv, false⟩ := fun heq => by rw [heq, hsf] at ha2; cases ha2
            exact ⟨⟨lt2, (hres.2.2 lt2).mpr (Or.inr ⟨hlt2, hne2⟩), hwb2, ha2⟩,
                   ⟨lt1, (hres.2.2 lt1).mpr (Or.inl ⟨hlt1, hne1⟩), hwb1, ha1⟩⟩
        | false =>
            have hst : adjSignExt k n spec j qStar ⟨piv, false⟩ = true := by
              rw [hsg] at hopp
              exact Bool.eq_true_of_not_eq_false fun h => by rw [h] at hopp; cases hopp
            obtain ⟨lt1, hlt1, hwb1, ha1⟩ := hpn1.1
            obtain ⟨lt2, hlt2, hwb2, ha2⟩ := hpn2.2
            have hne1 : lt1 ≠ ⟨piv, true⟩ := fun heq => by rw [heq, hsg] at ha1; cases ha1
            have hne2 : lt2 ≠ ⟨piv, false⟩ := fun heq => by rw [heq, hst] at ha2; cases ha2
            exact ⟨⟨lt1, (hres.2.2 lt1).mpr (Or.inl ⟨hlt1, hne1⟩), hwb1, ha1⟩,
                   ⟨lt2, (hres.2.2 lt2).mpr (Or.inr ⟨hlt2, hne2⟩), hwb2, ha2⟩⟩
      · refine ⟨?_, ?_⟩
        · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn1.1
          have hne : lt ≠ ⟨piv, true⟩ := fun heq => by rw [heq] at hwb; exact hpj hwb
          exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hwb, hadj⟩
        · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn1.2
          have hne : lt ≠ ⟨piv, true⟩ := fun heq => by rw [heq] at hwb; exact hpj hwb
          exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hwb, hadj⟩
  have hR : HasEffectivePosNegExt spec (by omega) j qStar c₂ →
      HasEffectivePosNegExt spec (by omega) j qStar c := by
    intro hpn2
    rcases h1 with hemp1 | hpn1
    · have hp_ne : wBlockExtOf? k 1 n false extra (by omega) piv ≠ some j :=
        hemp1 ⟨piv, true⟩ hres.1
      refine ⟨?_, ?_⟩
      · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn2.1
        have hne : lt ≠ ⟨piv, false⟩ := fun heq => by rw [heq] at hwb; exact hp_ne hwb
        exact ⟨lt, (hres.2.2 lt).mpr (Or.inr ⟨hlt, hne⟩), hwb, hadj⟩
      · obtain ⟨lt, hlt, hwb, hadj⟩ := hpn2.2
        have hne : lt ≠ ⟨piv, false⟩ := fun heq => by rw [heq] at hwb; exact hp_ne hwb
        exact ⟨lt, (hres.2.2 lt).mpr (Or.inr ⟨hlt, hne⟩), hwb, hadj⟩
    · exact hL hpn1
  refine ⟨hL, hR, ?_⟩
  rcases h1 with hemp1 | hpn1
  · rcases h2 with hemp2 | hpn2
    · left; intro lt hlt
      rcases (hres.2.2 lt).mp hlt with ⟨hl, _⟩ | ⟨hr, _⟩
      · exact hemp1 lt hl
      · exact hemp2 lt hr
    · right; exact hR hpn2
  · right; exact hL hpn1

/-- **`[VLFK23, Lemma 5.10]` for `ExtChainCNF` (`1 ≤ extraMinQ`):** Every pruned
`ExtChainCNF spec k 1 n false` derivation of an extended `W`-supported clause that depends on an
`X`-axiom uses at least `(n - 1 - extraMinQ)(k - wBlockCountExt C)/4` resolution inferences. -/
theorem lemma_5_10_ext_wAx_lower_bound {extra extraMinQ k n : Nat}
    (spec : ExtSpec extra extraMinQ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hq1 : 1 ≤ extraMinQ) (hnq : extraMinQ ≤ n)
    {nodes : List (ExactDAGNode (extNumVars k 1 n false extra))}
    (hv : exactDAGNodesValid
      (ExtChainCNF spec k 1 n (by omega) Nat.one_pos (by omega) hnq false) nodes)
    (hne : nodes ≠ [])
    (hW : isWClauseBool isWExtVar (nodes.getLast hne).clause = true)
    (hdepX : exactNodeDependsX isWExtVar nodes (nodes.length - 1) = true)
    (hanc : ∀ u < nodes.length, ExactDAGAncestor nodes u (nodes.length - 1)) :
    (n - 1 - extraMinQ) * (k - wBlockCountExt k 1 n extra false (by omega)
        (nodes.getLast hne).clause) ≤
      4 * nodes.countP exactDAGNodeIsResolve := by
  let hn_pos : 0 < n := by omega
  have hper_j : ∀ j : Fin k,
      j ∉ wBlocksOfClauseExt k 1 n extra false hn_pos (nodes.getLast hne).clause →
      n - 1 - extraMinQ ≤ 2 * nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j) := by
    intro j hj_not
    by_contra hlt_cnt
    have hlt_n : 2 * nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j) < n - 1 - extraMinQ :=
      Nat.lt_of_not_le hlt_cnt
    let hitQ : Nat → Bool := fun q0 =>
      nodes.any (fun nd => wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ))
    have hsum_rows :
        ((List.range (n - 1 - extraMinQ)).filter hitQ).length ≤
        ((List.range (n - 1 - extraMinQ)).map (fun q0 =>
          (nodes.map (fun nd =>
            if wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ) then 1 else 0)).sum)).sum := by
      have h1 : ((List.range (n - 1 - extraMinQ)).filter hitQ).length =
          ((List.range (n - 1 - extraMinQ)).map (fun q0 => if hitQ q0 then 1 else 0)).sum := by
        induction List.range (n - 1 - extraMinQ) with
        | nil => rfl
        | cons a as iha =>
            rw [List.filter_cons, List.map_cons, List.sum_cons]
            cases ha : hitQ a <;> (simp [iha]; try omega)
      rw [h1]
      have hmap_le : ∀ (us : List Nat) (f g : Nat → Nat), (∀ u ∈ us, f u ≤ g u) →
          (us.map f).sum ≤ (us.map g).sum := fun us f g h => by
        induction us with
        | nil => exact Nat.le_refl 0
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (h a List.mem_cons_self)
              (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
      apply hmap_le; intro q0 _
      by_cases hhq : hitQ q0 = true
      · simp only [hhq, ↓reduceIte]
        obtain ⟨nd, hnd_m, hnd_t⟩ := List.any_eq_true.mp hhq
        have hany_ge : ∀ (nds : List (ExactDAGNode (extNumVars k 1 n false extra)))
            (p : ExactDAGNode (extNumVars k 1 n false extra) → Bool),
            (∃ y ∈ nds, p y = true) → 1 ≤ (nds.map (fun y => if p y then 1 else 0)).sum := by
          intro nds p ⟨y, hy, hpy⟩
          induction nds with
          | nil => cases hy
          | cons x xs ihx =>
              rw [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hy with rfl | hm'
              · rw [hpy]; simp
              · have := ihx hm'; omega
        exact hany_ge nodes (fun nd => wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ))
          ⟨nd, hnd_m, hnd_t⟩
      · have hhqf : hitQ q0 = false := Bool.eq_false_iff.mpr hhq
        simp only [hhqf, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
    have hswap : ∀ (qs : List Nat) (nds : List (ExactDAGNode (extNumVars k 1 n false extra))),
        (qs.map (fun q0 =>
          (nds.map (fun nd =>
            if wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ) then 1 else 0)).sum)).sum =
        (nds.map (fun nd =>
          (qs.map (fun q0 =>
            if wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ) then 1 else 0)).sum)).sum := by
      intro qs nds
      induction qs with
      | nil =>
          rw [List.map_nil, List.sum_nil]
          have h0 : ∀ ys : List (ExactDAGNode (extNumVars k 1 n false extra)),
              (ys.map (fun _ => 0)).sum = 0 := fun ys => by
            induction ys with
            | nil => rfl
            | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]
          exact (h0 nds).symm
      | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, iha]
          have hadd : ∀ xs : List (ExactDAGNode (extNumVars k 1 n false extra)),
              (xs.map (fun nd =>
                if wAxHitsExt k n extra hn_pos j nd (a + extraMinQ) then 1 else 0)).sum +
              (xs.map (fun nd => (as.map (fun q0 =>
                if wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ) then 1 else 0)).sum)).sum =
              (xs.map (fun nd =>
                (if wAxHitsExt k n extra hn_pos j nd (a + extraMinQ) then 1 else 0) +
                (as.map (fun q0 => if wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ)
                  then 1 else 0)).sum)).sum := by
            intro xs; induction xs with
            | nil => rfl
            | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
          rw [hadd]
    have hsum_cols :
        (nodes.map (fun nd => ((List.range (n - 1 - extraMinQ)).map (fun q0 =>
          if wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ) then 1 else 0)).sum)).sum ≤
        2 * nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j) := by
      have h2m : 2 * nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j) =
          (nodes.map (fun nd =>
            if nodeIsWBlockAxExt k n extra hn_pos j nd then 2 else 0)).sum := by
        have hgen : ∀ (nds : List (ExactDAGNode (extNumVars k 1 n false extra)))
            (p : ExactDAGNode (extNumVars k 1 n false extra) → Bool),
            2 * nds.countP p = (nds.map (fun nd => if p nd then 2 else 0)).sum := fun nds p => by
          induction nds with
          | nil => rfl
          | cons a as ih =>
              rw [List.countP_cons, List.map_cons, List.sum_cons]
              cases hpa : p a <;> (simp; try omega)
        exact hgen nodes (nodeIsWBlockAxExt k n extra hn_pos j)
      rw [h2m]
      have hle_nd : ∀ nd ∈ nodes,
          ((List.range (n - 1 - extraMinQ)).map (fun q0 =>
            if wAxHitsExt k n extra hn_pos j nd (q0 + extraMinQ) then 1 else 0)).sum ≤
          if nodeIsWBlockAxExt k n extra hn_pos j nd then 2 else 0 := fun nd hnd =>
        wAxHitsExt_sum_le_two spec hk hn hnq j hv nd hnd
      have hgen_sum : ∀ (nds : List (ExactDAGNode (extNumVars k 1 n false extra)))
          (f g : ExactDAGNode (extNumVars k 1 n false extra) → Nat),
          (∀ nd ∈ nds, f nd ≤ g nd) → (nds.map f).sum ≤ (nds.map g).sum := fun nds f g h => by
        induction nds with
        | nil => exact Nat.le_refl 0
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (h a List.mem_cons_self)
              (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact hgen_sum nodes _ _ hle_nd
    rw [hswap] at hsum_rows
    have hlt_filt : ((List.range (n - 1 - extraMinQ)).filter hitQ).length <
        (List.range (n - 1 - extraMinQ)).length := by
      rw [List.length_range]; exact Nat.lt_of_le_of_lt (Nat.le_trans hsum_rows hsum_cols) hlt_n
    obtain ⟨q0, hq0_m, hq0_f⟩ := hp_exists_false_of_filter_lt hlt_filt
    have hq0_lt := List.mem_range.mp hq0_m
    let qStar := q0 + extraMinQ
    have hqStar_bounds : 0 < qStar ∧ qStar < n - 1 := by omega
    have hno_hit : ∀ nd ∈ nodes, wAxHitsExt k n extra hn_pos j nd qStar = false := fun nd hnd =>
      Bool.eq_false_iff.mpr fun h => by
        have ht : hitQ q0 = true := List.any_eq_true.mpr ⟨nd, hnd, h⟩
        rw [ht] at hq0_f; cases hq0_f
    have h_inv : ∀ u, (hu : u < nodes.length) →
        EmptyInBlockExt hn_pos j (nodes[u]'hu).clause ∨
        HasEffectivePosNegExt spec hn_pos j qStar (nodes[u]'hu).clause := by
      intro u
      induction u using Nat.strong_induction_on with
      | h u ih =>
          intro hu
          have hsu := hv u hu
          cases hnd : nodes[u]'hu with
          | axiomNode c =>
              rw [hnd] at hsu
              unfold ExtChainCNF at hsu
              rcases List.mem_append.mp hsu.1 with hWE | hX0
              · rcases List.mem_append.mp hWE with hW0 | hE0
                · have hW0_orig := hW0
                  unfold chainWClausesExt at hW0
                  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
                    List.not_mem_nil, or_false] at hW0
                  obtain ⟨j0, q, hceq⟩ := hW0
                  by_cases hj0 : j0 = j
                  · subst j0
                    have hwb_true : nodeIsWBlockAxExt k n extra hn_pos j (nodes[u]'hu) = true := by
                      rw [hnd]; dsimp only [nodeIsWBlockAxExt]; rw [Bool.and_eq_true]
                      refine ⟨hp_ext_wAxioms_all_wVars spec hnq false (List.mem_append_left _ hW0_orig), ?_⟩
                      rcases hceq with rfl | rfl <;>
                      · dsimp [wEqClauseExt]; exact decide_eq_true (wBlockExtOf_wVar hn_pos j _)
                    have hnh := hno_hit (nodes[u]'hu) (List.getElem_mem hu)
                    rw [hnd] at hwb_true hnh; dsimp only [wAxHitsExt] at hnh
                    rw [hwb_true, Bool.true_and, List.any_eq_false] at hnh
                    have hne_q0 : q.1 ≠ qStar := fun heq => by
                      rcases hceq with rfl | rfl <;>
                      · have := hnh _ List.mem_cons_self
                        apply this; simp [wVarExtIdx, heq]
                    have hne_q1 : q.1 + 1 ≠ qStar := fun heq => by
                      rcases hceq with rfl | rfl <;>
                      · have := hnh _ (List.mem_cons_of_mem _ List.mem_cons_self)
                        apply this; simp [wVarExtIdx, heq]
                    right
                    have hlt_lt_or_gt : (q.1 < qStar ∧ q.1 + 1 < qStar) ∨
                        (qStar < q.1 ∧ qStar < q.1 + 1) := by omega
                    have hmk : ∀ sg : Bool,
                        (c = wEqClauseExt j q.1 (Nat.add_lt_of_lt_sub q.2) sg) →
                        HasEffectivePosNegExt spec hn_pos j qStar c := fun sg hce => by
                      subst hce
                      rcases hlt_lt_or_gt with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · have hadj1 : adjSignExt k n spec j qStar
                            ⟨wVarExtIdx j ⟨q.1, by omega⟩, sg⟩ = sg := by
                          dsimp [adjSignExt, wVarExtIdx]
                          have hn1 : xVarCount k 1 false + j.1 * (n + extra) + q.1 <
                              xVarCount k 1 false + j.1 * (n + extra) + n := by omega
                          have hqs1 : xVarCount k 1 false + j.1 * (n + extra) + q.1 <
                              xVarCount k 1 false + j.1 * (n + extra) + qStar := by omega
                          simp [hn1, hqs1]
                        have hadj2 : adjSignExt k n spec j qStar
                            ⟨wVarExtIdx j ⟨q.1 + 1, by have := q.2; omega⟩, !sg⟩ = !sg := by
                          dsimp [adjSignExt, wVarExtIdx]
                          have hn2 : xVarCount k 1 false + j.1 * (n + extra) + (q.1 + 1) <
                              xVarCount k 1 false + j.1 * (n + extra) + n := by
                            have := q.2; omega
                          have hqs2 : xVarCount k 1 false + j.1 * (n + extra) + (q.1 + 1) <
                              xVarCount k 1 false + j.1 * (n + extra) + qStar := by omega
                          simp [hn2, hqs2]
                        cases sg
                        · exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                                  wBlockExtOf_wVar hn_pos j _, hadj2⟩,
                                 ⟨_, List.mem_cons_self, wBlockExtOf_wVar hn_pos j _, hadj1⟩⟩
                        · exact ⟨⟨_, List.mem_cons_self, wBlockExtOf_wVar hn_pos j _, hadj1⟩,
                                 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                                  wBlockExtOf_wVar hn_pos j _, hadj2⟩⟩
                      · have hadj1 : adjSignExt k n spec j qStar
                            ⟨wVarExtIdx j ⟨q.1, by omega⟩, sg⟩ = !sg := by
                          dsimp [adjSignExt, wVarExtIdx]
                          have hn1 : xVarCount k 1 false + j.1 * (n + extra) + q.1 <
                              xVarCount k 1 false + j.1 * (n + extra) + n := by omega
                          have hnqs1 : ¬ (xVarCount k 1 false + j.1 * (n + extra) + q.1 <
                              xVarCount k 1 false + j.1 * (n + extra) + qStar) := by omega
                          simp [hn1, hnqs1]
                        have hadj2 : adjSignExt k n spec j qStar
                            ⟨wVarExtIdx j ⟨q.1 + 1, by have := q.2; omega⟩, !sg⟩ = sg := by
                          dsimp [adjSignExt, wVarExtIdx]
                          have hn2 : xVarCount k 1 false + j.1 * (n + extra) + (q.1 + 1) <
                              xVarCount k 1 false + j.1 * (n + extra) + n := by
                            have := q.2; omega
                          have hnqs2 : ¬ (xVarCount k 1 false + j.1 * (n + extra) + (q.1 + 1) <
                              xVarCount k 1 false + j.1 * (n + extra) + qStar) := by omega
                          simp [hn2, hnqs2]
                        cases sg
                        · exact ⟨⟨_, List.mem_cons_self, wBlockExtOf_wVar hn_pos j _, hadj1⟩,
                                 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                                  wBlockExtOf_wVar hn_pos j _, hadj2⟩⟩
                        · exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                                  wBlockExtOf_wVar hn_pos j _, hadj2⟩,
                                 ⟨_, List.mem_cons_self, wBlockExtOf_wVar hn_pos j _, hadj1⟩⟩
                    rcases hceq with hce | hce <;> [exact hmk true hce; exact hmk false hce]
                  · left; intro lt hlt hwb
                    rcases hceq with rfl | rfl <;>
                    · cases hlt with
                      | head => rw [wBlockExtOf_wVar] at hwb; exact hj0 (Option.some.inj hwb)
                      | tail _ hlt =>
                          cases hlt with
                          | head => rw [wBlockExtOf_wVar] at hwb; exact hj0 (Option.some.inj hwb)
                          | tail _ h => cases h
                · unfold allExtraWClauses extraBlockClauses at hE0
                  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hE0
                  obtain ⟨j0, c_s, hc_sm, rfl⟩ := hE0
                  by_cases hj0 : j0 = j
                  · subst j0
                    right
                    have hap := List.all_eq_true.mp spec.adjPosNeg c_s hc_sm
                    rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hap
                    obtain ⟨p1, hp1_m, hp1_t⟩ := hap.1
                    obtain ⟨p2, hp2_m, hp2_f⟩ := hap.2
                    have hadj_inst : ∀ p : Sum (Fin extraMinQ) (Fin extra) × Bool,
                        adjSignExt k n spec j qStar
                          (instExtLit (k := k) (m := 1) (n := n) (hasTail := false)
                            (extra := extra) hnq j p) =
                        (match p.1 with
                         | .inl _ => p.2
                         | .inr e => if spec.adjFlip e then !p.2 else p.2) := fun ⟨p1', p2'⟩ => by
                      cases p1' with
                      | inl q1 =>
                          dsimp only [instExtLit, adjSignExt, wVarExtIdx]
                          have h1n : xVarCount k 1 false + j.1 * (n + extra) + q1.1 <
                              xVarCount k 1 false + j.1 * (n + extra) + n := by
                            have := q1.2; omega
                          have h1q : xVarCount k 1 false + j.1 * (n + extra) + q1.1 <
                              xVarCount k 1 false + j.1 * (n + extra) + qStar := by
                            have := q1.2; omega
                          simp [h1n, h1q]
                      | inr e1 =>
                          dsimp only [instExtLit, adjSignExt, extraVarExtIdx]
                          have h1n : ¬ (xVarCount k 1 false + j.1 * (n + extra) + n + e1.1 <
                              xVarCount k 1 false + j.1 * (n + extra) + n) := by omega
                          have hoff : xVarCount k 1 false + j.1 * (n + extra) + n + e1.1 -
                              (xVarCount k 1 false + j.1 * (n + extra) + n) = e1.1 := by omega
                          simp only [h1n, ↓reduceIte, hoff, e1.2, ↓reduceDIte]
                    have hwb_inst : ∀ p : Sum (Fin extraMinQ) (Fin extra) × Bool,
                        wBlockExtOf? k 1 n false extra hn_pos
                          (instExtLit (k := k) (m := 1) (n := n) (hasTail := false)
                            (extra := extra) hnq j p).var = some j := fun ⟨p1', _⟩ => by
                      cases p1' with
                      | inl _ => exact wBlockExtOf_wVar hn_pos j _
                      | inr _ => exact wBlockExtOf_extraVar hn_pos j _
                    refine ⟨⟨_, List.mem_map.mpr ⟨p1, hp1_m, rfl⟩, hwb_inst p1, ?_⟩,
                            ⟨_, List.mem_map.mpr ⟨p2, hp2_m, rfl⟩, hwb_inst p2, ?_⟩⟩
                    · rw [hadj_inst p1]
                      cases hp1s : p1.1 <;> simp only [hp1s] at hp1_t ⊢ <;>
                        simpa [beq_iff_eq] using hp1_t
                    · rw [hadj_inst p2]
                      cases hp2s : p2.1 <;> simp only [hp2s] at hp2_f ⊢ <;>
                        simpa [beq_iff_eq] using hp2_f
                  · left; intro lt hlt hwb
                    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hlt
                    cases hp1 : p.1 with
                    | inl _ =>
                        dsimp only [instExtLit] at hwb; rw [hp1, wBlockExtOf_wVar] at hwb
                        exact hj0 (Option.some.inj hwb)
                    | inr _ =>
                        dsimp only [instExtLit] at hwb; rw [hp1, wBlockExtOf_extraVar] at hwb
                        exact hj0 (Option.some.inj hwb)
              · unfold chainXClausesExt xTailClausesExt at hX0
                simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
                  List.mem_cons, List.not_mem_nil, or_false] at hX0
                obtain ⟨r, _, hrb⟩ := hX0
                by_cases hrj : r.1 % k = j.1
                · right
                  have hj_eq : (⟨r.1 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hrj
                  have hmkX : ∀ b : Bool,
                      c = xChainClauseExt (k := k) (m := 1) (n := n) (hasTail := false)
                        (extra := extra) (by omega) hn_pos r b →
                      HasEffectivePosNegExt spec hn_pos j qStar c := fun b hce => by
                    subst hce
                    have hm0 : (⟨wVarExtIdx j ⟨0, hn_pos⟩, !b⟩ :
                        Lit (extNumVars k 1 n false extra)) ∈
                        xChainClauseExt (by omega) hn_pos r b := by
                      unfold xChainClauseExt aGuardLitsExt; rw [← hj_eq]
                      exact List.mem_append_left _ List.mem_cons_self
                    have hmn1 : (⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩ :
                        Lit (extNumVars k 1 n false extra)) ∈
                        xChainClauseExt (by omega) hn_pos r b := by
                      unfold xChainClauseExt aGuardLitsExt; rw [← hj_eq]
                      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    have ha0 : adjSignExt k n spec j qStar ⟨wVarExtIdx j ⟨0, hn_pos⟩, !b⟩ = !b := by
                      dsimp [adjSignExt, wVarExtIdx]; split_ifs <;> cases b <;> first | rfl | omega
                    have han1 : adjSignExt k n spec j qStar
                        ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩ = b := by
                      dsimp [adjSignExt, wVarExtIdx]; split_ifs <;> cases b <;> first | rfl | omega
                    cases b
                    · exact ⟨⟨_, hm0, wBlockExtOf_wVar hn_pos j _, ha0⟩,
                             ⟨_, hmn1, wBlockExtOf_wVar hn_pos j _, han1⟩⟩
                    · exact ⟨⟨_, hmn1, wBlockExtOf_wVar hn_pos j _, han1⟩,
                             ⟨_, hm0, wBlockExtOf_wVar hn_pos j _, ha0⟩⟩
                  rcases hrb with hce | hce <;> [exact hmkX true hce; exact hmkX false hce]
                · left; intro lt hlt hwb
                  have hxmem : ∀ b : Bool,
                      c = xChainClauseExt (k := k) (m := 1) (n := n) (hasTail := false)
                        (extra := extra) (by omega) hn_pos r b → False := fun b hce => by
                    subst hce
                    unfold xChainClauseExt aGuardLitsExt aXStepLitsExt at hlt
                    rcases List.mem_append.mp hlt with hgd | hxs
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgd
                      rcases hgd with rfl | rfl <;>
                      · rw [wBlockExtOf_wVar] at hwb
                        exact hrj (congrArg Fin.val (Option.some.inj hwb))
                    rcases List.mem_append.mp hxs with hl | hr
                    · split_ifs at hl <;> simp at hl
                      subst hl; rw [wBlockExtOf_xVar] at hwb; cases hwb
                    · split_ifs at hr <;> simp at hr
                      subst hr; rw [wBlockExtOf_xVar] at hwb; cases hwb
                  rcases hrb with hce | hce <;> [exact hxmem true hce; exact hxmem false hce]
          | resolveNode iL iR piv cl =>
              rw [hnd] at hsu
              obtain ⟨hLu, hRu, nL, nR, hnL, hnR, hres, _⟩ := hsu
              have hiL_lt : iL < nodes.length := Nat.lt_trans hLu hu
              have hiR_lt : iR < nodes.length := Nat.lt_trans hRu hu
              have hnL_eq : nodes[iL]'hiL_lt = nL :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
              have hnR_eq : nodes[iR]'hiR_lt = nR :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
              have h1 := ih iL hLu hiL_lt; rw [hnL_eq] at h1
              have h2 := ih iR hRu hiR_lt; rw [hnR_eq] at h2
              exact (hp_lemma_5_10_ext_step_hasEff spec hn j qStar hres h1 h2).2.2
    have h_anc_mono : ∀ {a u : Nat}, ExactDAGAncestor nodes a u →
        ∀ ha : a < nodes.length, ∀ hu : u < nodes.length,
        HasEffectivePosNegExt spec hn_pos j qStar (nodes[a]'ha).clause →
        HasEffectivePosNegExt spec hn_pos j qStar (nodes[u]'hu).clause := by
      intro a u hanc_au
      induction hanc_au with
      | refl _ => intro _ _ h; exact h
      | @stepL iL iR j0 v0 c0 hj0 hget _ ih =>
          intro ha0 hj0' hstart
          have hsu := hv j0 hj0
          have hnd : nodes[j0]'hj0 = .resolveNode iL iR v0 c0 :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hj0, hget])
          rw [hnd] at hsu
          obtain ⟨hLj, hRj, nL, nR, hnL, hnR, hres, _⟩ := hsu
          have hiL_lt : iL < nodes.length := Nat.lt_trans hLj hj0
          have hiR_lt : iR < nodes.length := Nat.lt_trans hRj hj0
          have hnL_eq : nodes[iL]'hiL_lt = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
          have hnR_eq : nodes[iR]'hiR_lt = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
          have hL_eff := ih ha0 hiL_lt hstart; rw [hnL_eq] at hL_eff
          have h1 := h_inv iL hiL_lt; rw [hnL_eq] at h1
          have h2 := h_inv iR hiR_lt; rw [hnR_eq] at h2
          have hstep := (hp_lemma_5_10_ext_step_hasEff spec hn j qStar hres h1 h2).1 hL_eff
          rw [hnd]; exact hstep
      | @stepR iL iR j0 v0 c0 hj0 hget _ ih =>
          intro ha0 hj0' hstart
          have hsu := hv j0 hj0
          have hnd : nodes[j0]'hj0 = .resolveNode iL iR v0 c0 :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hj0, hget])
          rw [hnd] at hsu
          obtain ⟨hLj, hRj, nL, nR, hnL, hnR, hres, _⟩ := hsu
          have hiL_lt : iL < nodes.length := Nat.lt_trans hLj hj0
          have hiR_lt : iR < nodes.length := Nat.lt_trans hRj hj0
          have hnL_eq : nodes[iL]'hiL_lt = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
          have hnR_eq : nodes[iR]'hiR_lt = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
          have hR_eff := ih ha0 hiR_lt hstart; rw [hnR_eq] at hR_eff
          have h1 := h_inv iL hiL_lt; rw [hnL_eq] at h1
          have h2 := h_inv iR hiR_lt; rw [hnR_eq] at h2
          have hstep := (hp_lemma_5_10_ext_step_hasEff spec hn j qStar hres h1 h2).2.1 hR_eff
          rw [hnd]; exact hstep
    obtain ⟨a, b, ha_anc, ha_ax⟩ := lemma_5_4_ext_uses_all_A spec hk hn hnq hv hne hW hdepX j
    have ha_le := (exactDAGAncestor_le (fun m hm => by
      have hs := hv m hm
      cases hnd : nodes[m] with
      | axiomNode _ => trivial
      | resolveNode _ _ _ _ => rw [hnd] at hs; exact ⟨hs.1, hs.2.1⟩) ha_anc).1
    have hlen_pos : 0 < nodes.length := List.length_pos_of_ne_nil hne
    have hlast_lt : nodes.length - 1 < nodes.length := Nat.sub_lt hlen_pos Nat.one_pos
    have ha_lt : a < nodes.length := Nat.lt_of_le_of_lt ha_le hlast_lt
    have ha_nd : nodes[a]'ha_lt =
        .axiomNode (xChainClauseExt (by omega) hn_pos ⟨j.1, by have := j.2; omega⟩ b) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem ha_lt, ha_ax])
    have ha_eff : HasEffectivePosNegExt spec hn_pos j qStar (nodes[a]'ha_lt).clause := by
      rw [ha_nd]
      have hm0 : (⟨wVarExtIdx j ⟨0, hn_pos⟩, !b⟩ : Lit (extNumVars k 1 n false extra)) ∈
          xChainClauseExt (by omega) hn_pos ⟨j.1, by have := j.2; omega⟩ b := by
        unfold xChainClauseExt aGuardLitsExt
        have hjf : (⟨j.1 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.2)
        rw [hjf]; exact List.mem_append_left _ List.mem_cons_self
      have hmn1 : (⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩ : Lit (extNumVars k 1 n false extra)) ∈
          xChainClauseExt (by omega) hn_pos ⟨j.1, by have := j.2; omega⟩ b := by
        unfold xChainClauseExt aGuardLitsExt
        have hjf : (⟨j.1 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.2)
        rw [hjf]; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha0 : adjSignExt k n spec j qStar ⟨wVarExtIdx j ⟨0, hn_pos⟩, !b⟩ = !b := by
        dsimp [adjSignExt, wVarExtIdx]; split_ifs <;> cases b <;> first | rfl | omega
      have han1 : adjSignExt k n spec j qStar ⟨wVarExtIdx j ⟨n - 1, by omega⟩, !b⟩ = b := by
        dsimp [adjSignExt, wVarExtIdx]; split_ifs <;> cases b <;> first | rfl | omega
      cases b
      · exact ⟨⟨_, hm0, wBlockExtOf_wVar hn_pos j _, ha0⟩,
               ⟨_, hmn1, wBlockExtOf_wVar hn_pos j _, han1⟩⟩
      · exact ⟨⟨_, hmn1, wBlockExtOf_wVar hn_pos j _, han1⟩,
               ⟨_, hm0, wBlockExtOf_wVar hn_pos j _, ha0⟩⟩
    have hlast_eff := h_anc_mono ha_anc ha_lt hlast_lt ha_eff
    rw [← List.getLast_eq_getElem hne] at hlast_eff
    obtain ⟨lt, hlt, hwb, _⟩ := hlast_eff.1
    exact hj_not (by
      unfold wBlocksOfClauseExt
      exact List.mem_filter.mpr ⟨List.mem_finRange j,
        List.any_eq_true.mpr ⟨lt, hlt, decide_eq_true hwb⟩⟩)
  let J := wBlocksOfClauseExt k 1 n extra false hn_pos (nodes.getLast hne).clause
  let Jbar := (List.finRange k).filter (fun j => !memBool j J)
  have hk_le : k - wBlockCountExt k 1 n extra false hn_pos (nodes.getLast hne).clause ≤
      Jbar.length := by
    have hpart : ∀ (xs : List (Fin k)) (p : Fin k → Bool),
        (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
      intro xs p; induction xs with
      | nil => rfl
      | cons a as ih =>
          rw [List.filter_cons, List.filter_cons, List.length_cons]
          cases hpa : p a <;> (simp; try omega)
    have htot : ((List.finRange k).filter (fun j => memBool j J)).length + Jbar.length = k := by
      simpa [List.length_finRange] using hpart (List.finRange k) (fun j => memBool j J)
    have hJ_le : ((List.finRange k).filter (fun j => memBool j J)).length ≤
        wBlockCountExt k 1 n extra false hn_pos (nodes.getLast hne).clause := by
      apply hb_nodup_length_le_of_subset _ J (List.Nodup.filter _ (List.nodup_finRange k))
      intro j hj; exact (dagMemBool_eq_true _ _).mp (List.mem_filter.mp hj).2
    omega
  have hsum_jbar : (n - 1 - extraMinQ) * Jbar.length ≤
      2 * (Jbar.map (fun j => nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j))).sum := by
    have hjbar_mem : ∀ j ∈ Jbar,
        n - 1 - extraMinQ ≤ 2 * nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j) := fun j hj =>
      hper_j j (fun hmem => by
        have hf := (List.mem_filter.mp hj).2
        rw [(dagMemBool_eq_true j J).mpr hmem] at hf; cases hf)
    have hgen_jbar : ∀ (js : List (Fin k)) (f : Fin k → Nat),
        (∀ j ∈ js, n - 1 - extraMinQ ≤ 2 * f j) →
        (n - 1 - extraMinQ) * js.length ≤ 2 * (js.map f).sum := fun js f hf => by
      induction js with
      | nil => simp
      | cons a as ih =>
          rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.mul_add]
          have h1 := hf a List.mem_cons_self
          have h2 := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
          omega
    exact hgen_jbar Jbar (fun j => nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j)) hjbar_mem
  have hsub_sum :
      (Jbar.map (fun j => nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j))).sum ≤
      ((List.finRange k).map (fun j => nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j))).sum := by
    have hnodup : Jbar.Nodup := List.Nodup.filter _ (List.nodup_finRange k)
    have hsub : ∀ j ∈ Jbar, j ∈ List.finRange k := fun j _ => List.mem_finRange j
    have hgen : ∀ (xs ys : List (Fin k)) (f : Fin k → Nat),
        xs.Nodup → (∀ x ∈ xs, x ∈ ys) → (xs.map f).sum ≤ (ys.map f).sum := by
      intro xs ys f hnd hsub
      induction xs generalizing ys with
      | nil => exact Nat.zero_le _
      | cons a as ih =>
          rw [List.nodup_cons] at hnd; rw [List.map_cons, List.sum_cons]
          have ha : a ∈ ys := hsub a List.mem_cons_self
          obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem ha
          have ih' := ih (ys1 ++ ys2) hnd.2 fun b hb => by
            have hm := hsub b (List.mem_cons_of_mem _ hb)
            rcases List.mem_append.mp hm with h1 | h2
            · exact List.mem_append_left _ h1
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact absurd hb hnd.1
              · exact List.mem_append_right _ h2'
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih' ⊢; omega
    exact hgen Jbar (List.finRange k) _ hnodup hsub
  have hfin_sum :
      ((List.finRange k).map (fun j => nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j))).sum ≤
      nodes.countP nodeIsAnyWAxExt := by
    refine hp_sum_fin_countP_le_countP nodes
      (nodeIsWBlockAxExt k n extra hn_pos) nodeIsAnyWAxExt ?_ ?_
    · intro nd j₁ j₂ h1 h2
      cases nd with
      | resolveNode _ _ _ _ => cases h1
      | axiomNode c =>
          dsimp only [nodeIsWBlockAxExt] at h1 h2
          rw [Bool.and_eq_true] at h1 h2
          cases c with
          | nil => cases h1.2
          | cons lt _ =>
              exact Option.some.inj ((of_decide_eq_true h1.2).symm.trans (of_decide_eq_true h2.2))
    · intro j nd h
      cases nd with
      | resolveNode _ _ _ _ => cases h
      | axiomNode c =>
          dsimp only [nodeIsWBlockAxExt, nodeIsAnyWAxExt] at h ⊢
          exact (Bool.and_eq_true _ _).mp h |>.1
  have hax_res := wAxExt_count_le_two_mul_resolve spec (by omega) hn hnq hv hne hdepX hanc
  calc (n - 1 - extraMinQ) *
        (k - wBlockCountExt k 1 n extra false hn_pos (nodes.getLast hne).clause)
      ≤ (n - 1 - extraMinQ) * Jbar.length := Nat.mul_le_mul_left _ hk_le
    _ ≤ 2 * (Jbar.map (fun j =>
          nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j))).sum := hsum_jbar
    _ ≤ 2 * ((List.finRange k).map (fun j =>
          nodes.countP (nodeIsWBlockAxExt k n extra hn_pos j))).sum :=
          Nat.mul_le_mul_left 2 hsub_sum
    _ ≤ 2 * nodes.countP nodeIsAnyWAxExt := Nat.mul_le_mul_left 2 hfin_sum
    _ ≤ 4 * nodes.countP exactDAGNodeIsResolve := by omega

/-- Core lower-bound engine after `ChoiceVec` restriction & `lemma_5_6_ext_pruneWOnly`: for any
pruned `ExtChainCNF spec k m n hasTail` derivation with `15 * b ≤ k`, `1 ≤ extraMinQ ≤ n`, whose
extended `W`-only nodes are not reused and all clauses satisfy `wBlockCountExt ≤ 60 * b / 8`,
`15 * m * (n - 1 - extraMinQ) * b ≤ 16 * resolveCount`. -/
theorem theorem_6_ext_from_pruneWOnly {extra extraMinQ b k m n : Nat}
    (spec : ExtSpec extra extraMinQ) {hasTail : Bool}
    (hb : 1 ≤ b) (hk15 : 15 * b ≤ k) (hm : 0 < m) (hn : 2 ≤ n)
    (hq1 : 1 ≤ extraMinQ) (hnq : extraMinQ ≤ n)
    {nodes : List (ExactDAGNode (extNumVars k m n hasTail extra))}
    (hv : exactDAGNodesValid
      (ExtChainCNF spec k m n (by omega) hm (by omega) hnq hasTail) nodes)
    (hne : nodes ≠ [])
    (hlastW : isWClauseBool isWExtVar (nodes.getLast hne).clause = true)
    (hlastDepX : exactNodeDependsX isWExtVar nodes (nodes.length - 1) = true)
    (hwout : ∀ u, (hu : u < nodes.length) →
      isWClauseBool isWExtVar (nodes[u]'hu).clause = true →
      (∃ iL iR v0 c0, nodes[u] = .resolveNode iL iR v0 c0) → exactDAGOutdegree nodes u ≤ 1)
    (hmu : ∀ u, (hu : u < nodes.length) →
      wBlockCountExt k m n extra hasTail (by omega) (nodes[u]'hu).clause ≤ 60 * b / 8) :
    15 * m * (n - 1 - extraMinQ) * b ≤ 16 * nodes.countP exactDAGNodeIsResolve := by
  have hk2 : 2 ≤ k := by omega
  have hn_pos : 0 < n := by omega
  let partCnt : Fin m → Nat := fun i =>
    ((List.range nodes.length).filter fun u =>
      inPartExt k m n extra hasTail hn_pos nodes i u &&
      match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length
  have hper_i : ∀ i : Fin m, (n - 1 - extraMinQ) * (15 * b) ≤ 8 * partCnt i := by
    intro i
    obtain ⟨eta, heta_v, heta_ne, heta_W, heta_dx, heta_anc, heta_res, heta_mu⟩ :=
      lemma_5_9_ext_partETA spec hk2 hm hn hnq i hv hne hlastW hlastDepX hwout hmu
    have hlow := lemma_5_10_ext_wAx_lower_bound spec hk2 hn hq1 hnq
      heta_v heta_ne heta_W heta_dx heta_anc
    have hdiff : 15 * b ≤
        2 * (k - wBlockCountExt k 1 n extra false hn_pos (eta.getLast heta_ne).clause) := by
      omega
    have hres_le : eta.countP exactDAGNodeIsResolve ≤ partCnt i := by
      dsimp only [partCnt]; exact heta_res
    calc (n - 1 - extraMinQ) * (15 * b)
        ≤ (n - 1 - extraMinQ) *
            (2 * (k - wBlockCountExt k 1 n extra false hn_pos (eta.getLast heta_ne).clause)) :=
            Nat.mul_le_mul_left _ hdiff
      _ = 2 * ((n - 1 - extraMinQ) *
            (k - wBlockCountExt k 1 n extra false hn_pos (eta.getLast heta_ne).clause)) := by
            rw [Nat.mul_left_comm]
      _ ≤ 2 * (4 * eta.countP exactDAGNodeIsResolve) := Nat.mul_le_mul_left 2 hlow
      _ = 8 * eta.countP exactDAGNodeIsResolve := by omega
      _ ≤ 8 * partCnt i := Nat.mul_le_mul_left 8 hres_le
  have hsum_ge : m * ((n - 1 - extraMinQ) * (15 * b)) ≤
      8 * ((List.finRange m).map partCnt).sum := by
    let target := (n - 1 - extraMinQ) * (15 * b)
    have hconst : ∀ ms : List (Fin m), (ms.map (fun _ => target)).sum = ms.length * target :=
      fun ms => by
        induction ms with
        | nil => simp
        | cons _ as ih =>
            rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
    have hmap_le : ∀ (ms : List (Fin m)) (f g : Fin m → Nat), (∀ i ∈ ms, f i ≤ g i) →
        (ms.map f).sum ≤ (ms.map g).sum := fun ms f g h => by
      induction ms with
      | nil => exact Nat.le_refl 0
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h a List.mem_cons_self)
            (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hmul8 : ∀ ms : List (Fin m),
        (ms.map (fun i => 8 * partCnt i)).sum = 8 * (ms.map partCnt).sum := fun ms => by
      induction ms with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    have h1 := hmap_le (List.finRange m) (fun _ => target) (fun i => 8 * partCnt i)
      (fun i _ => hper_i i)
    rw [hconst, List.length_finRange, hmul8] at h1
    exact h1
  have hpart : ((List.finRange m).map partCnt).sum ≤ 2 * nodes.countP exactDAGNodeIsResolve := by
    have hle := lemma_5_8_ext_partCount hk2 hn_pos nodes
    refine Nat.le_trans (Nat.le_of_eq ?_) hle
    congr 1; apply List.map_congr_left; intro i _; dsimp only [partCnt]
    apply congrArg List.length; apply List.filter_congr; intro u _
    cases nodes[u]? <;> rfl
  have heq_lhs : 15 * m * (n - 1 - extraMinQ) * b = m * ((n - 1 - extraMinQ) * (15 * b)) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [heq_lhs]
  calc m * ((n - 1 - extraMinQ) * (15 * b))
      ≤ 8 * ((List.finRange m).map partCnt).sum := hsum_ge
    _ ≤ 8 * (2 * nodes.countP exactDAGNodeIsResolve) := Nat.mul_le_mul_left 8 hpart
    _ = 16 * nodes.countP exactDAGNodeIsResolve := by omega

/-- **Generalized `Section 6` `ExactGeneralRMADAG` Quadratic Lower Bound (`NoWReuse`):**
For `l = 60 * ceilLog2Exact n`, `hm : 0 < m`, `hn : 2 ≤ n`, `1 ≤ extraMinQ ≤ n`, and
`hm_le : m ≤ 2 ^ ceilLog2Exact n`, any `ExactGeneralRMADAG` refutation of
`ExtChainCNF spec l m n false` that does not reuse derived extended `W`-only nodes satisfies
`15 * m * (n - 1 - extraMinQ) * ceilLog2Exact n ≤ 16 * exactDAGResolveCount π`. -/
theorem theorem_6_ext_exactGeneralRMADAG_lower_bound {extra extraMinQ m n : Nat}
    (spec : ExtSpec extra extraMinQ) (hm : 0 < m) (hn : 2 ≤ n)
    (hq1 : 1 ≤ extraMinQ) (hnq : extraMinQ ≤ n) (hm_le : m ≤ 2 ^ ceilLog2Exact n)
    (π : ExactGeneralRMADAG
      (ExtChainCNF spec (60 * ceilLog2Exact n) m n (by
        have := one_le_ceilLog2Exact hn; omega) hm (by omega) hnq false))
    (h_no_w_reuse : ∀ j, (hj : j < π.nodes.length) →
      exactNodeDependsX isWExtVar π.nodes j = false →
      (∃ iL iR vv c, π.nodes[j] = .resolveNode iL iR vv c) →
      exactDAGOutdegree π.nodes j ≤ 1) :
    15 * m * (n - 1 - extraMinQ) * ceilLog2Exact n ≤ 16 * exactDAGResolveCount π := by
  let b := ceilLog2Exact n
  have hb : 1 ≤ b := one_le_ceilLog2Exact hn
  by_contra hlt
  have hlt' : 16 * exactDAGResolveCount π < 15 * m * (n - 1 - extraMinQ) * b :=
    Nat.lt_of_not_ge hlt
  have hlt_n2 : 16 * exactDAGResolveCount π < 15 * m * (n - 2) * b := by
    have hsub : n - 1 - extraMinQ ≤ n - 2 := by omega
    have hle_p : 15 * m * (n - 1 - extraMinQ) * b ≤ 15 * m * (n - 2) * b := by
      have h1 : 15 * m * (n - 1 - extraMinQ) ≤ 15 * m * (n - 2) := Nat.mul_le_mul_left _ hsub
      exact Nat.mul_le_mul_right b h1
    omega
  obtain ⟨π', hcnt', hlen', h_nw'⟩ := exactGeneralRMADAG_prune_noWReuse isWExtVar π h_no_w_reuse
  have hlt_p : 16 * exactDAGResolveCount π' < 15 * m * (n - 2) * b := by omega
  have h2r : 2 * exactDAGResolveCount π' + 1 ≤ 8 ^ b :=
    nat_15_16_lt_implies_2r_le_8pow hm_le (le_pow_ceilLog2Exact n) hlt_p
  have hlen8 : π'.nodes.length ≤ 8 ^ b := Nat.le_trans hlen' h2r
  obtain ⟨v, hv15, hwblk⟩ := lemma_5_5_ext_restriction spec hb hm hn hnq π' hlen8
  have hk2 : 2 ≤ v.starCount := by omega
  obtain ⟨res⟩ := lemma_5_6_ext_pruneWOnly spec v (by omega) hm hn hnq hk2 π' h_nw'
  have hmu : ∀ u, (hu : u < res.pNodes.length) →
      wBlockCountExt v.starCount m n extra (choiceHasTail v (by omega)) (by omega)
        (res.pNodes[u]'hu).clause ≤ 60 * b / 8 := by
    intro u hu
    obtain ⟨c', hc', hsub⟩ := res.orig_clause u hu
    exact Nat.le_trans (hb_wBlockCountExt_mono (by omega) hsub)
      (hwblk (res.origOf u) (res.orig_lt u hu) c' hc')
  have hlow := theorem_6_ext_from_pruneWOnly spec hb hv15 hm hn hq1 hnq res.valid res.nonempty
    res.last_isW res.last_depX res.w_outdegree_le hmu
  have hres_le : res.pNodes.countP exactDAGNodeIsResolve ≤ exactDAGResolveCount π' :=
    res.resLe_bound
  omega


end PNP.MergeResolutionHierarchyBound
