/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PNP.DS16LinearTerminationAndCoNPCore

/-!
# Trivialisation (`O(n^2)`), Medial Canonicity (`0`-BB), and `O(n^3)` Bounds (DS16 Sections 6–7)

This module formalizes the trivialisation and medial-canonicity theorems of:

- Anupam Das and Lutz Straßburger, *On linear rewriting systems for Boolean logic and some
  applications to proof theory*, *LMCS* 12(4:9):1–27, 2016 (`doi:10.2168/LMCS-12(4:9)2016`,
  `arXiv:1610.08772`; conference version *RTA 2015*, `doi:10.4230/LIPIcs.RTA.2015.127`),
- companion trivialisation proofs from Anupam Das, *Rewriting with Linear Inferences in
  Propositional Logic*, *RTA 2013*, `doi:10.4230/LIPIcs.RTA.2013.158`.

## Main Components

1. **Repaired `O(n^2)` `MSU` Trivialisation (`[DS16-E5]`), Propositions 6.5–6.7, and Theorem 6.8:**
   - `ds16_E5_lem6_3_literal_unsound` (refutation of DS16 Lemma 6.3(1)'s literal `t' ∨ u →* t`) and
     repaired `ds16_lem6_3` (explicit `O(n^2)` pure-`ACU` `MSU` `CoSDeriv .ks` via Das 2013
     Theorem 34).
   - `ds16_rem6_4` (reduction of linear validity to triviality detection), `ds16_prop6_5`
     (erasure/introduction implies triviality), `ds16_prop6_6` (negation elimination or triviality),
     `ds16_prop6_7` (constant-free `ACU'`-normal derivations), and `ds16_thm6_8` (`O(n^4)` length
     bound for complete linear TRSs).
2. **Medial Canonicity (`0`-BB Elimination of `[Str07a]`) and Sharpened Cubic Bound (`Cor. 7.7`):**
   - `ds16_prop7_2`: minimality of `switch` (via `ds16_E2_maj3_not_readOnce`) and `medial` (via
     Gurvich's `ds16_thm4_10`).
   - Context-sensitivity and universal context-elimination lemmas (`LCtx.fill_sub_module`,
     `LCtx.evalSet_fill_replace`).
   - Self-contained `0`-BB `ds16_prop7_4` (`MedialCI s t ↔ MedialDerivAC s t` via 4-case strong
     induction on `|s.vars|`), `ds16_thm7_5` (full 3-way equivalence), and `ds16_cor7_6` (medial
     canonicity).
   - `ds16_cor7_7` (sharpened exact cubic bound `l ≤ (n^2 - n + 1) * n - 1`, `n ≤ 1 ⇒ l = 0`) and
     `ds16_thm6_8_cubic` (cubic length upgrade of Theorem 6.8).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DS16LinearRewriting

open PNP.DeepInference

/-! ## Section 1: Repaired `O(n^2)` `MSU` Trivialisation (`[DS16-E5]`), Propositions 6.5–6.7, and Theorem 6.8 -/

/-- **Erratum `[DS16-E5]` Refutation (`NC3`):** DS16 Lemma 6.3(1) literally claims `t' ∨ u →*_{s,m} t`
for linear `s', t', u` after moving trivial variables aside. On `s = 0 ∧ (1 ∧ 2) ≤ (0 ∨ 1) ∧ 2 = t`
(trivial at `0`, with `s' = t' = 1 ∧ 2`), for EVERY constant-free linear `u` on `{0}`, `t' ∨ u ≤ t`
is FALSE at `{0}` (`true ↛ false`), so no sound derivation `t' ∨ u →* t` can exist. -/
theorem ds16_E5_lem6_3_literal_unsound :
    let s := LTerm.and (.var 0) (.and (.var 1) (.var 2))
    let t := LTerm.and (.or (.var 0) (.var 1)) (.var 2)
    let t' := LTerm.and (.var 1) (.var 2)
    FnLe s.vars s.evalSet t.evalSet ∧ IsTrivialAt s t 0 ∧
    ∀ u : LTerm, u.vars = {0} → ¬ FnLe s.vars (LTerm.or t' u).evalSet t.evalSet := by
  dsimp only
  have hvs : (LTerm.and (.var 0) (.and (.var 1) (.var 2))).vars = {0, 1, 2} := by decide
  refine ⟨?_, ⟨by decide, ?_⟩, fun u hu hle => ?_⟩
  · intro Y hY; rw [hvs] at hY; revert Y hY; decide
  · intro Y hY; rw [hvs] at hY; revert Y hY; decide
  · have hu1 : u.evalSet {0} = true := LTerm.evalSet_of_vars_subset (hu ▸ Finset.Subset.refl _)
    have h1 := hle {0} (by rw [hvs]; decide) (by simp [LTerm.evalSet_or, hu1])
    exact absurd h1 (by decide)

/-- Depth (number of constructors around the hole) of a single-hole `KSCtx`. -/
def ksCtxDepth : KSCtx → Nat
  | .hole => 0
  | .andL C _ | .andR _ C | .orL C _ | .orR _ C => ksCtxDepth C + 1

/-- `ksCtxDepth C` is bounded by `C.size`. -/
theorem ksCtxDepth_le_size : ∀ C : KSCtx, ksCtxDepth C ≤ C.size
  | .hole => Nat.le_refl 0
  | .andL C _ | .andR _ C | .orL C _ | .orR _ C => by
      have ih := ksCtxDepth_le_size C
      simp only [ksCtxDepth, KSCtx.size]; omega

/-- **Das 2013 Proposition 25 (`S/U` Context Push):** `A ∧ C[B] ⊢_{MSU} C[A ∧ B]` using only
`AC + {switch}`, in at most `4 * ksCtxDepth C` steps. -/
def das13_prop25_push_and (A B : KSForm) : (C : KSCtx) →
    CoSDeriv .ks (.and A (C.fill B)) (C.fill (.and A B))
  | .hole => .refl (.and A B)
  | .andL C R =>
      (ksStep (.andAssocR A (C.fill B) R) rfl).trans
        ((das13_prop25_push_and A B C).inCtx (.andL .hole R))
  | .andR L C =>
      (ksStep (.andAssocR A L (C.fill B)) rfl).trans <|
      ((ksStep (.andComm A L) rfl).inCtx (.andL .hole (C.fill B))).trans <|
      (ksStep (.andAssocL L A (C.fill B)) rfl).trans
        ((das13_prop25_push_and A B C).inCtx (.andR L .hole))
  | .orL C R =>
      (ksSwitchR A (C.fill B) R).trans
        ((das13_prop25_push_and A B C).inCtx (.orL .hole R))
  | .orR L C =>
      (ksSwitchRL A L (C.fill B)).trans
        ((das13_prop25_push_and A B C).inCtx (.orR L .hole))

/-- `das13_prop25_push_and` uses only `MSU` rules and has `stepCount ≤ 5 * ksCtxDepth C`. -/
theorem das13_prop25_push_and_props (A B : KSForm) : ∀ C : KSCtx,
    isMSUDeriv (das13_prop25_push_and A B C) ∧
    (das13_prop25_push_and A B C).stepCount ≤ 5 * ksCtxDepth C
  | .hole => ⟨trivial, Nat.le_refl 0⟩
  | .andL C R => by
      obtain ⟨hM, hS⟩ := das13_prop25_push_and_props A B C
      refine ⟨isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_inCtx _ hM), ?_⟩
      simp only [das13_prop25_push_and, ksCtxDepth, CoSDeriv.stepCount_trans,
        CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
      omega
  | .andR L C => by
      obtain ⟨hM, hS⟩ := das13_prop25_push_and_props A B C
      refine ⟨isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_trans (isMSUDeriv_inCtx _ ⟨rfl, trivial⟩)
        (isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_inCtx _ hM))), ?_⟩
      simp only [das13_prop25_push_and, ksCtxDepth, CoSDeriv.stepCount_trans,
        CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
      omega
  | .orL C R => by
      obtain ⟨hM, hS⟩ := das13_prop25_push_and_props A B C
      refine ⟨isMSUDeriv_trans (by repeat constructor) (isMSUDeriv_inCtx _ hM), ?_⟩
      simp only [das13_prop25_push_and, ksCtxDepth, CoSDeriv.stepCount_trans,
        CoSDeriv.stepCount_inCtx, ksSwitchR, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
      omega
  | .orR L C => by
      obtain ⟨hM, hS⟩ := das13_prop25_push_and_props A B C
      refine ⟨isMSUDeriv_trans (by repeat constructor) (isMSUDeriv_inCtx _ hM), ?_⟩
      simp only [das13_prop25_push_and, ksCtxDepth, CoSDeriv.stepCount_trans,
        CoSDeriv.stepCount_inCtx, ksSwitchRL, ksSwitchR, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
      omega

/-- **Das 2013 Lemma 27 (Dual `M/U` Extraction):** For `U = pos x ∨ ⊤` and any deep context `C`,
`C[U] ⊢_{MSU} U ∧ C[⊤]` using only pure `ACU + {medial}` in at most `8 * ksCtxDepth C + 1` steps. -/
def das13_lem27_extract_or_tt (x : Nat) : (C : KSCtx) →
    CoSDeriv .ks (C.fill (.or (.pos x) .tt)) (.and (.or (.pos x) .tt) (C.fill .tt))
  | .hole => ksStep (.andUnitIntro (.or (.pos x) .tt)) rfl
  | .andL C R =>
      ((das13_lem27_extract_or_tt x C).inCtx (.andL .hole R)).trans <|
      ksStep (.andAssocL (.or (.pos x) .tt) (C.fill .tt) R) rfl
  | .andR L C =>
      ((das13_lem27_extract_or_tt x C).inCtx (.andR L .hole)).trans <|
      (ksStep (.andAssocR L (.or (.pos x) .tt) (C.fill .tt)) rfl).trans <|
      ((ksStep (.andComm L (.or (.pos x) .tt)) rfl).inCtx (.andL .hole (C.fill .tt))).trans <|
      ksStep (.andAssocL (.or (.pos x) .tt) L (C.fill .tt)) rfl
  | .orL C R =>
      let U := KSForm.or (.pos x) .tt
      let hU : CoSDeriv .ks (.or U .tt) U :=
        (ksStep (.orAssocL (.pos x) .tt .tt) rfl).trans
          ((ksStep .ttOrElim rfl).inCtx (.orR (.pos x) .hole))
      ((das13_lem27_extract_or_tt x C).inCtx (.orL .hole R)).trans <|
      (((ksStep (.andUnitIntro R) rfl).trans (ksStep (.andComm R .tt) rfl)).inCtx
        (.orR (.and U (C.fill .tt)) .hole)).trans <|
      (ksStep (.medial U (C.fill .tt) .tt R) rfl).trans <|
      hU.inCtx (.andL .hole (.or (C.fill .tt) R))
  | .orR L C =>
      let U := KSForm.or (.pos x) .tt
      let hU : CoSDeriv .ks (.or .tt U) U :=
        (ksStep (.orComm .tt U) rfl).trans <|
        (ksStep (.orAssocL (.pos x) .tt .tt) rfl).trans
          ((ksStep .ttOrElim rfl).inCtx (.orR (.pos x) .hole))
      ((das13_lem27_extract_or_tt x C).inCtx (.orR L .hole)).trans <|
      (((ksStep (.andUnitIntro L) rfl).trans (ksStep (.andComm L .tt) rfl)).inCtx
        (.orL .hole (.and U (C.fill .tt)))).trans <|
      (ksStep (.medial .tt L U (C.fill .tt)) rfl).trans <|
      hU.inCtx (.andL .hole (.or L (C.fill .tt)))

/-- `das13_lem27_extract_or_tt` uses only `MSU` rules and has `stepCount ≤ 8 * ksCtxDepth C + 1`. -/
theorem das13_lem27_extract_or_tt_props (x : Nat) : ∀ C : KSCtx,
    isMSUDeriv (das13_lem27_extract_or_tt x C) ∧
    (das13_lem27_extract_or_tt x C).stepCount ≤ 8 * ksCtxDepth C + 1
  | .hole => ⟨⟨rfl, trivial⟩,
      by simp [das13_lem27_extract_or_tt, ksCtxDepth, ksStep, CoSDeriv.single, CoSDeriv.stepCount]⟩
  | .andL C R => by
      obtain ⟨hM, hS⟩ := das13_lem27_extract_or_tt_props x C
      refine ⟨isMSUDeriv_trans (isMSUDeriv_inCtx _ hM) ⟨rfl, trivial⟩, ?_⟩
      simp only [das13_lem27_extract_or_tt, ksCtxDepth, CoSDeriv.stepCount_trans,
        CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
      omega
  | .andR L C => by
      obtain ⟨hM, hS⟩ := das13_lem27_extract_or_tt_props x C
      refine ⟨isMSUDeriv_trans (isMSUDeriv_inCtx _ hM) (isMSUDeriv_trans ⟨rfl, trivial⟩
        (isMSUDeriv_trans (isMSUDeriv_inCtx _ ⟨rfl, trivial⟩) ⟨rfl, trivial⟩)), ?_⟩
      simp only [das13_lem27_extract_or_tt, ksCtxDepth, CoSDeriv.stepCount_trans,
        CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
      omega
  | .orL C R => by
      obtain ⟨hM, hS⟩ := das13_lem27_extract_or_tt_props x C
      refine ⟨isMSUDeriv_trans (isMSUDeriv_inCtx _ hM) (isMSUDeriv_trans
        (isMSUDeriv_inCtx _ (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩))
        (isMSUDeriv_trans ⟨rfl, trivial⟩
          (isMSUDeriv_inCtx _ (isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_inCtx _ ⟨rfl, trivial⟩))))), ?_⟩
      simp only [das13_lem27_extract_or_tt, ksCtxDepth, CoSDeriv.stepCount_trans,
        CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
      omega
  | .orR L C => by
      obtain ⟨hM, hS⟩ := das13_lem27_extract_or_tt_props x C
      refine ⟨isMSUDeriv_trans (isMSUDeriv_inCtx _ hM) (isMSUDeriv_trans
        (isMSUDeriv_inCtx _ (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩))
        (isMSUDeriv_trans ⟨rfl, trivial⟩
          (isMSUDeriv_inCtx _ (isMSUDeriv_trans ⟨rfl, trivial⟩
            (isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_inCtx _ ⟨rfl, trivial⟩)))))), ?_⟩
      simp only [das13_lem27_extract_or_tt, ksCtxDepth, CoSDeriv.stepCount_trans,
        CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
      omega

/-- Extract the unique single-hole context `C` locating `pos x` inside a negation-free linear
`KSForm`. -/
def ksExtractVarCtx (x : Nat) : KSForm → Option KSCtx
  | .pos v => if v = x then some .hole else none
  | .and a b =>
      match ksExtractVarCtx x a with
      | some C => some (.andL C b)
      | none => (ksExtractVarCtx x b).map (.andR a)
  | .or a b =>
      match ksExtractVarCtx x a with
      | some C => some (.orL C b)
      | none => (ksExtractVarCtx x b).map (.orR a)
  | _ => none

private theorem ksExtractVarCtx_eq_none_of_not_mem {x : Nat} :
    ∀ {φ : KSForm}, x ∉ ksVarSet φ → ksExtractVarCtx x φ = none
  | .tt, _ | .ff, _ | .neg _, _ => rfl
  | .pos v, h => by
      simp only [ksVarSet, Finset.mem_singleton] at h
      simp [ksExtractVarCtx, Ne.symm h]
  | .and a b, h | .or a b, h => by
      simp only [ksVarSet, Finset.mem_union, not_or] at h
      simp [ksExtractVarCtx, ksExtractVarCtx_eq_none_of_not_mem h.1,
        ksExtractVarCtx_eq_none_of_not_mem h.2]

private theorem ksExtractVarCtx_spec {x : Nat} :
    ∀ {φ : KSForm}, ksIsNegFree φ → ksIsLinearForm φ → x ∈ ksVarSet φ →
      ∃ C : KSCtx, ksExtractVarCtx x φ = some C ∧
        C.fill (.pos x) = φ ∧ ksCtxDepth C ≤ φ.size ∧
        (∀ b : Bool, C.fill (if b then .tt else .ff) = φ.substBool x b) ∧
        (∀ b : Bool, ksIsNegFree (φ.substBool x b) ∧ ksIsLinearForm (φ.substBool x b) ∧
          ksVarSet (φ.substBool x b) = (ksVarSet φ).erase x)
  | .tt, _, _, h => by simp [ksVarSet] at h
  | .ff, _, _, h => by simp [ksVarSet] at h
  | .pos v, _, _, h => by
      simp only [ksVarSet, Finset.mem_singleton] at h; subst h
      refine ⟨.hole, by simp [ksExtractVarCtx], rfl, by simp [ksCtxDepth, KSForm.size],
        fun b => by cases b <;> simp [KSCtx.fill, KSForm.substBool, KSForm.subst], fun b => ?_⟩
      cases b <;> simp [KSForm.substBool, KSForm.subst, ksIsNegFree, ksIsLinearForm, ksVarSet]
  | .and a b, ⟨hfa, hfb⟩, ⟨hla, hlb, hd⟩, h => by
      have hsub_none : ∀ {ψ : KSForm} (bv : Bool), ksIsNegFree ψ → x ∉ ksVarSet ψ →
          ψ.substBool x bv = ψ := by
        intro ψ bv hnf hnm
        induction ψ with
        | tt | ff => rfl
        | neg _ => cases hnf
        | pos v =>
            simp only [ksVarSet, Finset.mem_singleton] at hnm
            simp [KSForm.substBool, KSForm.subst, Ne.symm hnm]
        | and p q ihp ihq =>
            simp only [ksVarSet, Finset.mem_union, not_or] at hnm
            simp [KSForm.substBool, KSForm.subst] at ihp ihq ⊢
            exact ⟨ihp hnf.1 hnm.1, ihq hnf.2 hnm.2⟩
        | or p q ihp ihq =>
            simp only [ksVarSet, Finset.mem_union, not_or] at hnm
            simp [KSForm.substBool, KSForm.subst] at ihp ihq ⊢
            exact ⟨ihp hnf.1 hnm.1, ihq hnf.2 hnm.2⟩
      simp only [ksVarSet, Finset.mem_union] at h
      rcases h with hxa | hxb
      · obtain ⟨C, hC, hfill, hdep, hsb, hpr⟩ := ksExtractVarCtx_spec hfa hla hxa
        have hxnb : x ∉ ksVarSet b := Finset.disjoint_left.mp hd hxa
        refine ⟨.andL C b, by simp [ksExtractVarCtx, hC], by simp [KSCtx.fill, hfill],
          by simp only [ksCtxDepth, KSForm.size]; omega, fun bv => ?_, fun bv => ?_⟩
        · simp only [KSCtx.fill, hsb bv, KSForm.substBool, KSForm.subst]
          exact congrArg (KSForm.and _) (hsub_none bv hfb hxnb).symm
        · have hb_eq := hsub_none bv hfb hxnb
          have ⟨h1, h2, h3⟩ := hpr bv
          change ksIsNegFree (.and (a.substBool x bv) (b.substBool x bv)) ∧
            ksIsLinearForm (.and (a.substBool x bv) (b.substBool x bv)) ∧
            ksVarSet (.and (a.substBool x bv) (b.substBool x bv)) = (ksVarSet a ∪ ksVarSet b).erase x
          rw [hb_eq]
          refine ⟨⟨h1, hfb⟩, ⟨h2, hlb, by rw [h3]; exact hd.mono (Finset.erase_subset _ _) (Finset.Subset.refl _)⟩, ?_⟩
          simp only [ksVarSet, h3, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxnb]
      · have hxna : x ∉ ksVarSet a := Finset.disjoint_right.mp hd hxb
        obtain ⟨C, hC, hfill, hdep, hsb, hpr⟩ := ksExtractVarCtx_spec hfb hlb hxb
        refine ⟨.andR a C, by simp [ksExtractVarCtx, ksExtractVarCtx_eq_none_of_not_mem hxna, hC],
          by simp [KSCtx.fill, hfill], by simp only [ksCtxDepth, KSForm.size]; omega, fun bv => ?_, fun bv => ?_⟩
        · simp only [KSCtx.fill, hsb bv, KSForm.substBool, KSForm.subst]
          exact congrArg (fun u => KSForm.and u _) (hsub_none bv hfa hxna).symm
        · have ha_eq := hsub_none bv hfa hxna
          have ⟨h1, h2, h3⟩ := hpr bv
          change ksIsNegFree (.and (a.substBool x bv) (b.substBool x bv)) ∧
            ksIsLinearForm (.and (a.substBool x bv) (b.substBool x bv)) ∧
            ksVarSet (.and (a.substBool x bv) (b.substBool x bv)) = (ksVarSet a ∪ ksVarSet b).erase x
          rw [ha_eq]
          refine ⟨⟨hfa, h1⟩, ⟨hla, h2, by rw [h3]; exact hd.mono (Finset.Subset.refl _) (Finset.erase_subset _ _)⟩, ?_⟩
          simp only [ksVarSet, h3, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxna]
  | .or a b, ⟨hfa, hfb⟩, ⟨hla, hlb, hd⟩, h => by
      have hsub_none : ∀ {ψ : KSForm} (bv : Bool), ksIsNegFree ψ → x ∉ ksVarSet ψ →
          ψ.substBool x bv = ψ := by
        intro ψ bv hnf hnm
        induction ψ with
        | tt | ff => rfl
        | neg _ => cases hnf
        | pos v =>
            simp only [ksVarSet, Finset.mem_singleton] at hnm
            simp [KSForm.substBool, KSForm.subst, Ne.symm hnm]
        | and p q ihp ihq =>
            simp only [ksVarSet, Finset.mem_union, not_or] at hnm
            simp [KSForm.substBool, KSForm.subst] at ihp ihq ⊢
            exact ⟨ihp hnf.1 hnm.1, ihq hnf.2 hnm.2⟩
        | or p q ihp ihq =>
            simp only [ksVarSet, Finset.mem_union, not_or] at hnm
            simp [KSForm.substBool, KSForm.subst] at ihp ihq ⊢
            exact ⟨ihp hnf.1 hnm.1, ihq hnf.2 hnm.2⟩
      simp only [ksVarSet, Finset.mem_union] at h
      rcases h with hxa | hxb
      · obtain ⟨C, hC, hfill, hdep, hsb, hpr⟩ := ksExtractVarCtx_spec hfa hla hxa
        have hxnb : x ∉ ksVarSet b := Finset.disjoint_left.mp hd hxa
        refine ⟨.orL C b, by simp [ksExtractVarCtx, hC], by simp [KSCtx.fill, hfill],
          by simp only [ksCtxDepth, KSForm.size]; omega, fun bv => ?_, fun bv => ?_⟩
        · simp only [KSCtx.fill, hsb bv, KSForm.substBool, KSForm.subst]
          exact congrArg (KSForm.or _) (hsub_none bv hfb hxnb).symm
        · have hb_eq := hsub_none bv hfb hxnb
          have ⟨h1, h2, h3⟩ := hpr bv
          change ksIsNegFree (.or (a.substBool x bv) (b.substBool x bv)) ∧
            ksIsLinearForm (.or (a.substBool x bv) (b.substBool x bv)) ∧
            ksVarSet (.or (a.substBool x bv) (b.substBool x bv)) = (ksVarSet a ∪ ksVarSet b).erase x
          rw [hb_eq]
          refine ⟨⟨h1, hfb⟩, ⟨h2, hlb, by rw [h3]; exact hd.mono (Finset.erase_subset _ _) (Finset.Subset.refl _)⟩, ?_⟩
          simp only [ksVarSet, h3, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxnb]
      · have hxna : x ∉ ksVarSet a := Finset.disjoint_right.mp hd hxb
        obtain ⟨C, hC, hfill, hdep, hsb, hpr⟩ := ksExtractVarCtx_spec hfb hlb hxb
        refine ⟨.orR a C, by simp [ksExtractVarCtx, ksExtractVarCtx_eq_none_of_not_mem hxna, hC],
          by simp [KSCtx.fill, hfill], by simp only [ksCtxDepth, KSForm.size]; omega, fun bv => ?_, fun bv => ?_⟩
        · simp only [KSCtx.fill, hsb bv, KSForm.substBool, KSForm.subst]
          exact congrArg (fun u => KSForm.or u _) (hsub_none bv hfa hxna).symm
        · have ha_eq := hsub_none bv hfa hxna
          have ⟨h1, h2, h3⟩ := hpr bv
          change ksIsNegFree (.or (a.substBool x bv) (b.substBool x bv)) ∧
            ksIsLinearForm (.or (a.substBool x bv) (b.substBool x bv)) ∧
            ksVarSet (.or (a.substBool x bv) (b.substBool x bv)) = (ksVarSet a ∪ ksVarSet b).erase x
          rw [ha_eq]
          refine ⟨⟨hfa, h1⟩, ⟨hla, h2, by rw [h3]; exact hd.mono (Finset.Subset.refl _) (Finset.erase_subset _ _)⟩, ?_⟩
          simp only [ksVarSet, h3, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxna]

/-- Pure-`ACU` reduction (both directions, `stepCount ≤ 2 * φ.size`) of any variable-free
negation-free `KSForm` to its Boolean constant `.tt` or `.ff`. -/
theorem ksVarFree_pureACU_both : ∀ {φ : KSForm} {b : Bool},
    ksIsNegFree φ → ksVarSet φ = ∅ → φ.eval (fun _ => false) = b →
    let c := if b then KSForm.tt else KSForm.ff
    (∃ d : CoSDeriv .ks φ c, isMSUDeriv d ∧ d.stepCount ≤ 2 * φ.size) ∧
    (∃ d : CoSDeriv .ks c φ, isMSUDeriv d ∧ d.stepCount ≤ 2 * φ.size)
  | .tt, _, _, _, rfl => ⟨⟨.refl .tt, trivial, by simp [KSForm.size]⟩, ⟨.refl .tt, trivial, by simp [KSForm.size]⟩⟩
  | .ff, _, _, _, rfl => ⟨⟨.refl .ff, trivial, by simp [KSForm.size]⟩, ⟨.refl .ff, trivial, by simp [KSForm.size]⟩⟩
  | .pos _, _, _, hv, _ => by simp [ksVarSet] at hv
  | .and a b, bv, ⟨hfa, hfb⟩, hv, hev => by
      simp only [ksVarSet, Finset.union_eq_empty] at hv
      cases ha : a.eval (fun _ => false) <;> cases hb : b.eval (fun _ => false)
      all_goals
        simp only [ha, hb, KSForm.eval, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true] at hev
        subst hev
        obtain ⟨⟨da1, hma1, hsa1⟩, ⟨da2, hma2, hsa2⟩⟩ := ksVarFree_pureACU_both hfa hv.1 ha
        obtain ⟨⟨db1, hmb1, hsb1⟩, ⟨db2, hmb2, hsb2⟩⟩ := ksVarFree_pureACU_both hfb hv.2 hb
      · exact ⟨⟨(da1.andCong db1).trans (ksStep .ffAndElim rfl),
            isMSUDeriv_trans (isMSUDeriv_andCong hma1 hmb1) ⟨rfl, trivial⟩,
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨(ksStep .ffAndIntro rfl).trans (da2.andCong db2),
            isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_andCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · exact ⟨⟨(da1.andCong db1).trans (ksStep (.andUnitElim .ff) rfl),
            isMSUDeriv_trans (isMSUDeriv_andCong hma1 hmb1) ⟨rfl, trivial⟩,
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨(ksStep (.andUnitIntro .ff) rfl).trans (da2.andCong db2),
            isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_andCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · exact ⟨⟨(da1.andCong db1).trans ((ksStep (.andComm .tt .ff) rfl).trans (ksStep (.andUnitElim .ff) rfl)),
            isMSUDeriv_trans (isMSUDeriv_andCong hma1 hmb1) (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨((ksStep (.andUnitIntro .ff) rfl).trans (ksStep (.andComm .ff .tt) rfl)).trans (da2.andCong db2),
            isMSUDeriv_trans (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩) (isMSUDeriv_andCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · exact ⟨⟨(da1.andCong db1).trans (ksStep (.andUnitElim .tt) rfl),
            isMSUDeriv_trans (isMSUDeriv_andCong hma1 hmb1) ⟨rfl, trivial⟩,
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨(ksStep (.andUnitIntro .tt) rfl).trans (da2.andCong db2),
            isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_andCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
  | .or a b, bv, ⟨hfa, hfb⟩, hv, hev => by
      simp only [ksVarSet, Finset.union_eq_empty] at hv
      cases ha : a.eval (fun _ => false) <;> cases hb : b.eval (fun _ => false)
      all_goals
        simp only [ha, hb, KSForm.eval, Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true] at hev
        subst hev
        obtain ⟨⟨da1, hma1, hsa1⟩, ⟨da2, hma2, hsa2⟩⟩ := ksVarFree_pureACU_both hfa hv.1 ha
        obtain ⟨⟨db1, hmb1, hsb1⟩, ⟨db2, hmb2, hsb2⟩⟩ := ksVarFree_pureACU_both hfb hv.2 hb
      · exact ⟨⟨(da1.orCong db1).trans (ksStep (.orUnitElim .ff) rfl),
            isMSUDeriv_trans (isMSUDeriv_orCong hma1 hmb1) ⟨rfl, trivial⟩,
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨(ksStep (.orUnitIntro .ff) rfl).trans (da2.orCong db2),
            isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_orCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · exact ⟨⟨(da1.orCong db1).trans ((ksStep (.orComm .ff .tt) rfl).trans (ksStep (.orUnitElim .tt) rfl)),
            isMSUDeriv_trans (isMSUDeriv_orCong hma1 hmb1) (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨((ksStep (.orUnitIntro .tt) rfl).trans (ksStep (.orComm .tt .ff) rfl)).trans (da2.orCong db2),
            isMSUDeriv_trans (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩) (isMSUDeriv_orCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · exact ⟨⟨(da1.orCong db1).trans (ksStep (.orUnitElim .tt) rfl),
            isMSUDeriv_trans (isMSUDeriv_orCong hma1 hmb1) ⟨rfl, trivial⟩,
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨(ksStep (.orUnitIntro .tt) rfl).trans (da2.orCong db2),
            isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_orCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · exact ⟨⟨(da1.orCong db1).trans (ksStep .ttOrElim rfl),
            isMSUDeriv_trans (isMSUDeriv_orCong hma1 hmb1) ⟨rfl, trivial⟩,
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨(ksStep .ttOrIntro rfl).trans (da2.orCong db2),
            isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_orCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩

/-- When no variable of a negation-free linear `KSForm` `φ` is absorbed under `ACU'`
(`ksNormACU' φ = .term r` with `r.vars = ksVarSet φ`), `φ` and `r.toKSForm` are inter-derivable in
**pure `ACU`** (zero `ACU'` absorption!) in `≤ 2 * φ.size` steps. -/
theorem ksNormACU'_pureACU_of_all_vars : ∀ {φ : KSForm} {r : LTerm},
    ksIsNegFree φ → ksIsLinearForm φ → ksNormACU' φ = .term r → r.vars = ksVarSet φ →
      (∃ d : CoSDeriv .ks φ r.toKSForm, isMSUDeriv d ∧ d.stepCount ≤ 2 * φ.size) ∧
      (∃ d : CoSDeriv .ks r.toKSForm φ, isMSUDeriv d ∧ d.stepCount ≤ 2 * φ.size)
  | .tt, _, _, _, h, _ => by cases h
  | .ff, _, _, _, h, _ => by cases h
  | .pos v, r, _, _, h, _ => by
      injection h with h; subst h
      exact ⟨⟨.refl _, trivial, by simp [KSForm.size]⟩, ⟨.refl _, trivial, by simp [KSForm.size]⟩⟩
  | .and a b, r, ⟨hfa, hfb⟩, ⟨hla, hlb, hd⟩, h, hv => by
      dsimp only [ksNormACU'] at h
      cases hna : ksNormACU' a <;> cases hnb : ksNormACU' b <;> rw [hna, hnb] at h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · injection h with h; cases h
        have hrb := (ksNormACU'_linear hfb hlb hnb).2
        have hva : ksVarSet a = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hxa
          have hxr : x ∈ r.vars := hv ▸ Finset.mem_union_left _ hxa
          exact Finset.disjoint_left.mp hd hxa (hrb hxr)
        have hvb : r.vars = ksVarSet b := by rw [hv]; simp [ksVarSet, hva]
        have ha_ev : a.eval (fun _ => false) = true := by
          have := (ksNormACU'_acu'Eq hfa).eval_eq (fun _ => false); rw [hna] at this; exact this
        obtain ⟨⟨da1, hma1, hsa1⟩, ⟨da2, hma2, hsa2⟩⟩ := ksVarFree_pureACU_both hfa hva ha_ev
        obtain ⟨⟨db1, hmb1, hsb1⟩, ⟨db2, hmb2, hsb2⟩⟩ := ksNormACU'_pureACU_of_all_vars hfb hlb hnb hvb
        exact ⟨⟨(da1.andCong db1).trans ((ksStep (.andComm .tt r.toKSForm) rfl).trans
              (ksStep (.andUnitElim r.toKSForm) rfl)),
            isMSUDeriv_trans (isMSUDeriv_andCong hma1 hmb1) (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨((ksStep (.andUnitIntro r.toKSForm) rfl).trans (ksStep (.andComm r.toKSForm .tt) rfl)).trans
              (da2.andCong db2),
            isMSUDeriv_trans (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩) (isMSUDeriv_andCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · cases h
      · injection h with h; cases h
        have hra := (ksNormACU'_linear hfa hla hna).2
        have hvb : ksVarSet b = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hxb
          have hxr : x ∈ r.vars := hv ▸ Finset.mem_union_right _ hxb
          exact Finset.disjoint_left.mp hd (hra hxr) hxb
        have hva : r.vars = ksVarSet a := by rw [hv]; simp [ksVarSet, hvb]
        have hb_ev : b.eval (fun _ => false) = true := by
          have := (ksNormACU'_acu'Eq hfb).eval_eq (fun _ => false); rw [hnb] at this; exact this
        obtain ⟨⟨db1, hmb1, hsb1⟩, ⟨db2, hmb2, hsb2⟩⟩ := ksVarFree_pureACU_both hfb hvb hb_ev
        obtain ⟨⟨da1, hma1, hsa1⟩, ⟨da2, hma2, hsa2⟩⟩ := ksNormACU'_pureACU_of_all_vars hfa hla hna hva
        exact ⟨⟨(da1.andCong db1).trans (ksStep (.andUnitElim r.toKSForm) rfl),
            isMSUDeriv_trans (isMSUDeriv_andCong hma1 hmb1) ⟨rfl, trivial⟩,
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨(ksStep (.andUnitIntro r.toKSForm) rfl).trans (da2.andCong db2),
            isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_andCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · rename_i ta tb; injection h with h; subst h
        have hra := (ksNormACU'_linear hfa hla hna).2
        have hrb := (ksNormACU'_linear hfb hlb hnb).2
        simp only [LTerm.vars, ksVarSet] at hv
        have hva : ta.vars = ksVarSet a := Finset.Subset.antisymm hra fun x hxa =>
          (Finset.mem_union.mp (hv ▸ Finset.mem_union_left _ hxa)).resolve_right
            fun hxb => Finset.disjoint_left.mp hd hxa (hrb hxb)
        have hvb : tb.vars = ksVarSet b := Finset.Subset.antisymm hrb fun x hxb =>
          (Finset.mem_union.mp (hv ▸ Finset.mem_union_right _ hxb)).resolve_left
            fun hxa => Finset.disjoint_left.mp hd (hra hxa) hxb
        obtain ⟨⟨da1, hma1, hsa1⟩, ⟨da2, hma2, hsa2⟩⟩ := ksNormACU'_pureACU_of_all_vars hfa hla hna hva
        obtain ⟨⟨db1, hmb1, hsb1⟩, ⟨db2, hmb2, hsb2⟩⟩ := ksNormACU'_pureACU_of_all_vars hfb hlb hnb hvb
        exact ⟨⟨da1.andCong db1, isMSUDeriv_andCong hma1 hmb1,
            by change (da1.andCong db1).stepCount ≤ _; rw [CoSDeriv.stepCount_andCong]; simp only [KSForm.size]; omega⟩,
          ⟨da2.andCong db2, isMSUDeriv_andCong hma2 hmb2,
            by change (da2.andCong db2).stepCount ≤ _; rw [CoSDeriv.stepCount_andCong]; simp only [KSForm.size]; omega⟩⟩
  | .or a b, r, ⟨hfa, hfb⟩, ⟨hla, hlb, hd⟩, h, hv => by
      dsimp only [ksNormACU'] at h
      cases hna : ksNormACU' a <;> cases hnb : ksNormACU' b <;> rw [hna, hnb] at h
      · cases h
      · cases h
      · injection h with h; cases h
        have hrb := (ksNormACU'_linear hfb hlb hnb).2
        have hva : ksVarSet a = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hxa
          have hxr : x ∈ r.vars := hv ▸ Finset.mem_union_left _ hxa
          exact Finset.disjoint_left.mp hd hxa (hrb hxr)
        have hvb : r.vars = ksVarSet b := by rw [hv]; simp [ksVarSet, hva]
        have ha_ev : a.eval (fun _ => false) = false := by
          have := (ksNormACU'_acu'Eq hfa).eval_eq (fun _ => false); rw [hna] at this; exact this
        obtain ⟨⟨da1, hma1, hsa1⟩, ⟨da2, hma2, hsa2⟩⟩ := ksVarFree_pureACU_both hfa hva ha_ev
        obtain ⟨⟨db1, hmb1, hsb1⟩, ⟨db2, hmb2, hsb2⟩⟩ := ksNormACU'_pureACU_of_all_vars hfb hlb hnb hvb
        exact ⟨⟨(da1.orCong db1).trans ((ksStep (.orComm .ff r.toKSForm) rfl).trans
              (ksStep (.orUnitElim r.toKSForm) rfl)),
            isMSUDeriv_trans (isMSUDeriv_orCong hma1 hmb1) (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨((ksStep (.orUnitIntro r.toKSForm) rfl).trans (ksStep (.orComm r.toKSForm .ff) rfl)).trans
              (da2.orCong db2),
            isMSUDeriv_trans (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩) (isMSUDeriv_orCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · cases h
      · cases h
      · cases h
      · injection h with h; cases h
        have hra := (ksNormACU'_linear hfa hla hna).2
        have hvb : ksVarSet b = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hxb
          have hxr : x ∈ r.vars := hv ▸ Finset.mem_union_right _ hxb
          exact Finset.disjoint_left.mp hd (hra hxr) hxb
        have hva : r.vars = ksVarSet a := by rw [hv]; simp [ksVarSet, hvb]
        have hb_ev : b.eval (fun _ => false) = false := by
          have := (ksNormACU'_acu'Eq hfb).eval_eq (fun _ => false); rw [hnb] at this; exact this
        obtain ⟨⟨db1, hmb1, hsb1⟩, ⟨db2, hmb2, hsb2⟩⟩ := ksVarFree_pureACU_both hfb hvb hb_ev
        obtain ⟨⟨da1, hma1, hsa1⟩, ⟨da2, hma2, hsa2⟩⟩ := ksNormACU'_pureACU_of_all_vars hfa hla hna hva
        exact ⟨⟨(da1.orCong db1).trans (ksStep (.orUnitElim r.toKSForm) rfl),
            isMSUDeriv_trans (isMSUDeriv_orCong hma1 hmb1) ⟨rfl, trivial⟩,
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩,
          ⟨(ksStep (.orUnitIntro r.toKSForm) rfl).trans (da2.orCong db2),
            isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_orCong hma2 hmb2),
            by simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega⟩⟩
      · cases h
      · rename_i ta tb; injection h with h; subst h
        have hra := (ksNormACU'_linear hfa hla hna).2
        have hrb := (ksNormACU'_linear hfb hlb hnb).2
        simp only [LTerm.vars, ksVarSet] at hv
        have hva : ta.vars = ksVarSet a := Finset.Subset.antisymm hra fun x hxa =>
          (Finset.mem_union.mp (hv ▸ Finset.mem_union_left _ hxa)).resolve_right
            fun hxb => Finset.disjoint_left.mp hd hxa (hrb hxb)
        have hvb : tb.vars = ksVarSet b := Finset.Subset.antisymm hrb fun x hxb =>
          (Finset.mem_union.mp (hv ▸ Finset.mem_union_right _ hxb)).resolve_left
            fun hxa => Finset.disjoint_left.mp hd (hra hxa) hxb
        obtain ⟨⟨da1, hma1, hsa1⟩, ⟨da2, hma2, hsa2⟩⟩ := ksNormACU'_pureACU_of_all_vars hfa hla hna hva
        obtain ⟨⟨db1, hmb1, hsb1⟩, ⟨db2, hmb2, hsb2⟩⟩ := ksNormACU'_pureACU_of_all_vars hfb hlb hnb hvb
        exact ⟨⟨da1.orCong db1, isMSUDeriv_orCong hma1 hmb1,
            by change (da1.orCong db1).stepCount ≤ _; rw [CoSDeriv.stepCount_orCong]; simp only [KSForm.size]; omega⟩,
          ⟨da2.orCong db2, isMSUDeriv_orCong hma2 hmb2,
            by change (da2.orCong db2).stepCount ≤ _; rw [CoSDeriv.stepCount_orCong]; simp only [KSForm.size]; omega⟩⟩

private theorem ds16_lem6_3_aux : ∀ (k : Nat) (φ ψ : KSForm),
    (ksVarSet φ).card = k → ksIsNegFree φ → ksIsNegFree ψ →
    ksIsLinearForm φ → ksIsLinearForm ψ → ksVarSet φ = ksVarSet ψ →
    (∀ α : Nat → Bool, φ.eval α = true → ψ.eval α = true) →
    (∃ d : CoSDeriv .ks φ ψ, isMSUDeriv d ∧
      d.stepCount ≤ (12 * (φ.size + ψ.size) + 25) * (k + 1)) ∨
    (∃ (u : KSForm) (s' t' : LTerm),
      s'.IsLinear ∧ t'.IsLinear ∧ s'.vars = t'.vars ∧ s'.vars ⊆ ksVarSet φ ∧
      FnLe s'.vars s'.evalSet t'.evalSet ∧ ¬ IsTrivial s' t' ∧
      (∃ d₁ : CoSDeriv .ks φ (.and u s'.toKSForm), isMSUDeriv d₁ ∧
        d₁.stepCount ≤ (9 * φ.size + 15) * (k + 1)) ∧
      (∃ d₂ : CoSDeriv .ks (.and u t'.toKSForm) ψ, isMSUDeriv d₂ ∧
        d₂.stepCount ≤ (5 * ψ.size + 15) * (k + 1))) := by
  intro k
  induction k with
  | zero =>
      intro φ ψ hcard hφf hψf _ _ hvars hle
      have hvφ : ksVarSet φ = ∅ := Finset.card_eq_zero.mp hcard
      have hvψ : ksVarSet ψ = ∅ := hvars ▸ hvφ
      left
      cases h1 : φ.eval (fun _ => false) <;> cases h2 : ψ.eval (fun _ => false)
      · obtain ⟨⟨dφ, hmφ, hsφ⟩, _⟩ := ksVarFree_pureACU_both hφf hvφ h1
        obtain ⟨_, ⟨dψ, hmψ, hsψ⟩⟩ := ksVarFree_pureACU_both hψf hvψ h2
        exact ⟨dφ.trans dψ, isMSUDeriv_trans hmφ hmψ, by simp only [CoSDeriv.stepCount_trans]; omega⟩
      · obtain ⟨⟨dφ, hmφ, hsφ⟩, _⟩ := ksVarFree_pureACU_both hφf hvφ h1
        obtain ⟨_, ⟨dψ, hmψ, hsψ⟩⟩ := ksVarFree_pureACU_both hψf hvψ h2
        exact ⟨(dφ.trans das13_lem21_su).trans dψ,
          isMSUDeriv_trans (isMSUDeriv_trans hmφ das13_lem21_su_isMSU) hmψ,
          by simp only [CoSDeriv.stepCount_trans, das13_lem21_su, CoSDeriv.stepCount_inCtx,
            ksSwitchR, ksStep, CoSDeriv.single, CoSDeriv.stepCount]; omega⟩
      · exfalso; have := hle (fun _ => false) h1; rw [h2] at this; cases this
      · obtain ⟨⟨dφ, hmφ, hsφ⟩, _⟩ := ksVarFree_pureACU_both hφf hvφ h1
        obtain ⟨_, ⟨dψ, hmψ, hsψ⟩⟩ := ksVarFree_pureACU_both hψf hvψ h2
        exact ⟨dφ.trans dψ, isMSUDeriv_trans hmφ hmψ, by simp only [CoSDeriv.stepCount_trans]; omega⟩
  | succ k ih =>
      intro φ ψ hcard hφf hψf hφl hψl hvars hle
      classical
      by_cases htr : ∃ x ∈ ksVarSet φ, ∀ α : Nat → Bool,
          (φ.substBool x true).eval α = true → (ψ.substBool x false).eval α = true
      · obtain ⟨x, hxφ, hxtr⟩ := htr
        have hxψ : x ∈ ksVarSet ψ := hvars ▸ hxφ
        obtain ⟨Cφ, _, hfillφ, hdepφ, hsbφ, hprφ⟩ := ksExtractVarCtx_spec hφf hφl hxφ
        obtain ⟨Cψ, _, hfillψ, hdepψ, hsbψ, hprψ⟩ := ksExtractVarCtx_spec hψf hψl hxψ
        let φ' := φ.substBool x true
        let ψ' := ψ.substBool x false
        have hcard' : (ksVarSet φ').card = k := by
          rw [(hprφ true).2.2, Finset.card_erase_of_mem hxφ, hcard]; simp
        have hvars' : ksVarSet φ' = ksVarSet ψ' := by
          rw [(hprφ true).2.2, (hprψ false).2.2, hvars]
        have hszφ : φ'.size = φ.size := KSForm.size_substBool x true φ
        have hszψ : ψ'.size = ψ.size := KSForm.size_substBool x false ψ
        have hcast_msu : ∀ {A B : KSForm} (heq : A = B), isMSUDeriv (CoSDeriv.castEq (frag := .ks) heq) := by
          rintro A _ rfl; trivial
        -- Build step 1: `φ ⊢_{MSU} (pos x ∨ tt) ∧ φ'` in `≤ 8 * φ.size + 11` steps
        let h1_leaf : CoSDeriv .ks (.pos x) (.or (.pos x) .tt) :=
          (ksStep (.orUnitIntro (.pos x)) rfl).trans (das13_lem21_su.inCtx (.orR (.pos x) .hole))
        have h1_leaf_msu : isMSUDeriv h1_leaf :=
          isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_inCtx _ das13_lem21_su_isMSU)
        have h1_leaf_cnt : h1_leaf.stepCount ≤ 10 := by
          simp [h1_leaf, das13_lem21_su, ksSwitchR, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
        have hstep1 : ∃ d : CoSDeriv .ks φ (.and (.or (.pos x) .tt) φ'),
            isMSUDeriv d ∧ d.stepCount ≤ 8 * φ.size + 11 := by
          have hfill_t : Cφ.fill .tt = φ' := hsbφ true
          let d := (CoSDeriv.castEq hfillφ.symm).trans <|
            ((h1_leaf.inCtx Cφ).trans (das13_lem27_extract_or_tt x Cφ)).trans
              (CoSDeriv.castEq (congrArg (KSForm.and _) hfill_t))
          obtain ⟨hM, hS⟩ := das13_lem27_extract_or_tt_props x Cφ
          refine ⟨d, isMSUDeriv_trans (hcast_msu _) (isMSUDeriv_trans
            (isMSUDeriv_trans (isMSUDeriv_inCtx _ h1_leaf_msu) hM) (hcast_msu _)), ?_⟩
          have hsc : d.stepCount = h1_leaf.stepCount + (das13_lem27_extract_or_tt x Cφ).stepCount := by
            simp [d]
          omega
        -- Build step 2: `(pos x ∨ tt) ∧ ψ' ⊢_{MSU} ψ` in `≤ 4 * ψ.size + 8` steps
        let h2_leaf : CoSDeriv .ks (.and (.or (.pos x) .tt) .ff) (.pos x) :=
          (ksSwitchLL (.pos x) .tt .ff).trans <|
          (((ksStep (.andComm .tt .ff) rfl).trans (ksStep (.andUnitElim .ff) rfl)).inCtx
            (.orR (.pos x) .hole)).trans <|
          ksStep (.orUnitElim (.pos x)) rfl
        have h2_leaf_msu : isMSUDeriv h2_leaf :=
          isMSUDeriv_trans (by repeat constructor)
            (isMSUDeriv_trans (isMSUDeriv_inCtx _ (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩)) ⟨rfl, trivial⟩)
        have h2_leaf_cnt : h2_leaf.stepCount ≤ 8 := by
          simp [h2_leaf, ksSwitchLL, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
        have hstep2 : ∃ d : CoSDeriv .ks (.and (.or (.pos x) .tt) ψ') ψ,
            isMSUDeriv d ∧ d.stepCount ≤ 5 * ψ.size + 8 := by
          have hfill_f : Cψ.fill .ff = ψ' := hsbψ false
          let d := (CoSDeriv.castEq (congrArg (KSForm.and _) hfill_f.symm)).trans <|
            ((das13_prop25_push_and (.or (.pos x) .tt) .ff Cψ).trans
              (h2_leaf.inCtx Cψ)).trans (CoSDeriv.castEq hfillψ)
          obtain ⟨hM, hS⟩ := das13_prop25_push_and_props (.or (.pos x) .tt) .ff Cψ
          refine ⟨d, isMSUDeriv_trans (hcast_msu _) (isMSUDeriv_trans
            (isMSUDeriv_trans hM (isMSUDeriv_inCtx _ h2_leaf_msu)) (hcast_msu _)), ?_⟩
          have hsc : d.stepCount = (das13_prop25_push_and (.or (.pos x) .tt) .ff Cψ).stepCount +
              h2_leaf.stepCount := by simp [d]
          omega
        obtain ⟨d1, hm1, hs1⟩ := hstep1
        obtain ⟨d2, hm2, hs2⟩ := hstep2
        rcases ih φ' ψ' hcard' (hprφ true).1 (hprψ false).1 (hprφ true).2.1 (hprψ false).2.1
            hvars' hxtr with ⟨dmid, hmmid, hsmid⟩ |
          ⟨u, s', t', hs'L, ht'L, hv', hsub', hle', hnt', ⟨da, hma, hsa⟩, ⟨db, hmb, hsb⟩⟩
        · left
          refine ⟨d1.trans ((dmid.inCtx (.andR (.or (.pos x) .tt) .hole)).trans d2),
            isMSUDeriv_trans hm1 (isMSUDeriv_trans (isMSUDeriv_inCtx _ hmmid) hm2), ?_⟩
          simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
          rw [hszφ, hszψ] at hsmid
          have hmul : (12 * (φ.size + ψ.size) + 25) * (k + 1 + 1) =
              (12 * (φ.size + ψ.size) + 25) * (k + 1) + (12 * (φ.size + ψ.size) + 25) := by ring
          omega
        · right
          let u' := KSForm.and (.or (.pos x) .tt) u
          have hda : ∃ d : CoSDeriv .ks φ (.and u' s'.toKSForm),
              isMSUDeriv d ∧ d.stepCount ≤ (9 * φ.size + 15) * (k + 1 + 1) := by
            refine ⟨d1.trans ((da.inCtx (.andR (.or (.pos x) .tt) .hole)).trans
              (ksStep (.andAssocR (.or (.pos x) .tt) u s'.toKSForm) rfl)),
              isMSUDeriv_trans hm1 (isMSUDeriv_trans (isMSUDeriv_inCtx _ hma) ⟨rfl, trivial⟩), ?_⟩
            simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount]
            rw [hszφ] at hsa
            have hmul : (9 * φ.size + 15) * (k + 1 + 1) =
                (9 * φ.size + 15) * (k + 1) + (9 * φ.size + 15) := by ring
            omega
          have hdb : ∃ d : CoSDeriv .ks (.and u' t'.toKSForm) ψ,
              isMSUDeriv d ∧ d.stepCount ≤ (5 * ψ.size + 15) * (k + 1 + 1) := by
            refine ⟨(ksStep (.andAssocL (.or (.pos x) .tt) u t'.toKSForm) rfl).trans
              ((db.inCtx (.andR (.or (.pos x) .tt) .hole)).trans d2),
              isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_trans (isMSUDeriv_inCtx _ hmb) hm2), ?_⟩
            simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
              CoSDeriv.single, CoSDeriv.stepCount]
            rw [hszψ] at hsb
            have hmul : (5 * ψ.size + 15) * (k + 1 + 1) =
                (5 * ψ.size + 15) * (k + 1) + (5 * ψ.size + 15) := by ring
            omega
          exact ⟨u', s', t', hs'L, ht'L, hv',
            hsub'.trans ((hprφ true).2.2 ▸ Finset.erase_subset x _), hle', hnt', hda, hdb⟩
      · -- No variable in `ksVarSet φ` is trivial! Every variable is essential in BOTH φ and ψ.
        push Not at htr
        have hne : (ksVarSet φ).Nonempty := Finset.card_pos.mp (by omega)
        have hφ_norm : ∃ s' : LTerm, ksNormACU' φ = .term s' ∧ s'.vars = ksVarSet φ := by
          cases hn : ksNormACU' φ with
          | bot =>
              exfalso; obtain ⟨x, hx⟩ := hne
              obtain ⟨α, hα1, _⟩ := htr x hx
              have h1 := (ksNormACU'_acu'Eq hφf).eval_eq (fun u => if u = x then true else α u)
              rw [hn] at h1; rw [KSForm.eval_substBool] at hα1; rw [hα1] at h1; cases h1
          | top =>
              exfalso; obtain ⟨x, hx⟩ := hne
              obtain ⟨α, _, hα2⟩ := htr x hx
              have h1 := (ksNormACU'_acu'Eq hφf).eval_eq (fun u => if u = x then false else α u)
              rw [hn] at h1
              have h2 := hle (fun u => if u = x then false else α u) h1
              rw [KSForm.eval_substBool] at hα2; rw [h2] at hα2; exact hα2 rfl
          | term s' =>
              refine ⟨s', rfl, Finset.Subset.antisymm (ksNormACU'_linear hφf hφl hn).2 fun x hx => ?_⟩
              by_contra hxns
              obtain ⟨α, hα1, hα2⟩ := htr x hx
              have h1 := (ksNormACU'_acu'Eq hφf).eval_eq (fun u => if u = x then true else α u)
              have h2 := (ksNormACU'_acu'Eq hφf).eval_eq (fun u => if u = x then false else α u)
              rw [hn] at h1 h2; dsimp only [ACU'Norm.toKSForm] at h1 h2
              rw [LTerm.eval_toKSForm] at h1 h2
              have heq : s'.eval (fun u => if u = x then true else α u) =
                  s'.eval (fun u => if u = x then false else α u) :=
                LTerm.eval_congr s' fun u hu => by
                  have hne_ux : u ≠ x := fun h => hxns (h ▸ hu)
                  simp [hne_ux]
              rw [KSForm.eval_substBool] at hα1 hα2
              rw [hα1] at h1
              have hφ0 : φ.eval (fun u => if u = x then false else α u) = true := by
                rw [h2, ← heq, ← h1]
              exact hα2 (hle _ hφ0)
        have hψ_norm : ∃ t' : LTerm, ksNormACU' ψ = .term t' ∧ t'.vars = ksVarSet ψ := by
          cases hn : ksNormACU' ψ with
          | bot =>
              exfalso; obtain ⟨x, hx⟩ := hne
              obtain ⟨α, hα1, _⟩ := htr x hx
              have h1 := (ksNormACU'_acu'Eq hψf).eval_eq (fun u => if u = x then true else α u)
              rw [hn] at h1
              rw [KSForm.eval_substBool] at hα1
              have h2 := hle _ hα1; rw [h2] at h1; cases h1
          | top =>
              exfalso; obtain ⟨x, hx⟩ := hne
              obtain ⟨α, _, hα2⟩ := htr x hx
              have h1 := (ksNormACU'_acu'Eq hψf).eval_eq (fun u => if u = x then false else α u)
              rw [hn] at h1; rw [KSForm.eval_substBool] at hα2; exact hα2 h1
          | term t' =>
              refine ⟨t', rfl, Finset.Subset.antisymm (ksNormACU'_linear hψf hψl hn).2 fun x hx => ?_⟩
              by_contra hxnt
              obtain ⟨α, hα1, hα2⟩ := htr x (hvars.symm ▸ hx)
              have h1 := (ksNormACU'_acu'Eq hψf).eval_eq (fun u => if u = x then true else α u)
              have h2 := (ksNormACU'_acu'Eq hψf).eval_eq (fun u => if u = x then false else α u)
              rw [hn] at h1 h2; dsimp only [ACU'Norm.toKSForm] at h1 h2
              rw [LTerm.eval_toKSForm] at h1 h2
              have heq : t'.eval (fun u => if u = x then true else α u) =
                  t'.eval (fun u => if u = x then false else α u) :=
                LTerm.eval_congr t' fun u hu => by
                  have hne_ux : u ≠ x := fun h => hxnt (h ▸ hu)
                  simp [hne_ux]
              rw [KSForm.eval_substBool] at hα1 hα2
              have hψ1 : ψ.eval (fun u => if u = x then true else α u) = true := hle _ hα1
              rw [hψ1] at h1
              exact hα2 (by rw [h2, ← heq, ← h1])
        obtain ⟨s', hs'n, hs'v⟩ := hφ_norm
        obtain ⟨t', ht'n, ht'v⟩ := hψ_norm
        have hs'L := (ksNormACU'_linear hφf hφl hs'n).1
        have ht'L := (ksNormACU'_linear hψf hψl ht'n).1
        have hst_vars : s'.vars = t'.vars := hs'v.trans (hvars.trans ht'v.symm)
        have hst_le : FnLe s'.vars s'.evalSet t'.evalSet := fun Y _ hY1 => by
          have h1 := (ksNormACU'_acu'Eq hφf).eval_eq (fun u => decide (u ∈ Y))
          have h2 := (ksNormACU'_acu'Eq hψf).eval_eq (fun u => decide (u ∈ Y))
          rw [hs'n] at h1; rw [ht'n] at h2
          simp only [ACU'Norm.toKSForm, LTerm.eval_toKSForm] at h1 h2
          change φ.eval (fun u => decide (u ∈ Y)) = s'.evalSet Y at h1
          change ψ.eval (fun u => decide (u ∈ Y)) = t'.evalSet Y at h2
          rw [← h2]; exact hle _ (by rw [h1]; exact hY1)
        have hst_nt : ¬ IsTrivial s' t' := by
          rintro ⟨x, hx, htr'⟩
          obtain ⟨α, hα1, hα2⟩ := htr x (hs'v ▸ hx)
          let Y := (s'.vars.erase x).filter fun u => α u = true
          have hYsub : Y ⊆ s'.vars.erase x := Finset.filter_subset _ _
          have hs'_ev : s'.evalSet (insert x Y) = true := by
            have h1 := (ksNormACU'_acu'Eq hφf).eval_eq (fun u => if u = x then true else α u)
            rw [hs'n] at h1; simp only [ACU'Norm.toKSForm, LTerm.eval_toKSForm] at h1
            rw [KSForm.eval_substBool] at hα1; rw [hα1] at h1
            rw [h1]; apply LTerm.eval_congr s'; intro u hu
            by_cases hux : u = x
            · subst hux; simp
            · simp [Y, hux, hu]
          have ht'_ev : t'.evalSet Y = true := htr' Y hYsub hs'_ev
          have h2 := (ksNormACU'_acu'Eq hψf).eval_eq (fun u => if u = x then false else α u)
          rw [ht'n] at h2; simp only [ACU'Norm.toKSForm, LTerm.eval_toKSForm] at h2
          rw [KSForm.eval_substBool] at hα2
          have ht'_eq : t'.eval (fun u => if u = x then false else α u) = t'.evalSet Y := by
            apply LTerm.eval_congr t'; intro u hu
            have hu' : u ∈ s'.vars := hst_vars.symm ▸ hu
            by_cases hux : u = x
            · subst hux; simp [Y]
            · simp [Y, hux, hu']
          exact hα2 (by rw [h2, ht'_eq, ht'_ev])
        obtain ⟨⟨dφ, hmφ, hsφ⟩, _⟩ := ksNormACU'_pureACU_of_all_vars hφf hφl hs'n hs'v
        obtain ⟨_, ⟨dψ, hmψ, hsψ⟩⟩ := ksNormACU'_pureACU_of_all_vars hψf hψl ht'n ht'v
        right
        refine ⟨.tt, s', t', hs'L, ht'L, hst_vars, hs'v ▸ Finset.Subset.refl _, hst_le, hst_nt, ?_, ?_⟩
        · refine ⟨dφ.trans ((ksStep (.andUnitIntro s'.toKSForm) rfl).trans
              (ksStep (.andComm s'.toKSForm .tt) rfl)),
            isMSUDeriv_trans hmφ (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩), ?_⟩
          simp only [CoSDeriv.stepCount_trans, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
          have hmul : (9 * φ.size + 15) * (k + 1 + 1) ≥ 9 * φ.size + 15 :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        · refine ⟨((ksStep (.andComm .tt t'.toKSForm) rfl).trans
              (ksStep (.andUnitElim t'.toKSForm) rfl)).trans dψ,
            isMSUDeriv_trans (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩) hmψ, ?_⟩
          simp only [CoSDeriv.stepCount_trans, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
          have hmul : (5 * ψ.size + 15) * (k + 1 + 1) ≥ 5 * ψ.size + 15 :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega

/-- **Repaired DS16 Lemma 6.3 (`[DS16-E5]` — `O(n^2)` Pure-`ACU` `MSU` Trivialisation, `Das13`
Theorem 34):** For every sound negation-free constant-free linear inference `s ≤ t` on `n`
variables (`s.vars = t.vars`), EITHER `s → t` completely trivialises with a direct pure-`MSU`
derivation `CoSDeriv .ks s.toKSForm t.toKSForm` of step count `≤ 150 * n ^ 2 + 30`, OR there exist
linear `s', t'` on a nonempty subset of `s.vars` with `s' ≤ t'` **nontrivial** and a guard `u`
with pure-`MSU` derivations `s.toKSForm ⊢ u ∧ s'.toKSForm` and `u ∧ t'.toKSForm ⊢ t.toKSForm`,
each of step count `≤ 60 * n ^ 2 + 30`. -/
theorem ds16_lem6_3 {s t : LTerm} (hs : s.IsLinear) (ht : t.IsLinear)
    (hvars : s.vars = t.vars) (hle : FnLe s.vars s.evalSet t.evalSet) :
    let n := s.vars.card
    (∃ d : CoSDeriv .ks s.toKSForm t.toKSForm, isMSUDeriv d ∧ d.stepCount ≤ 150 * n ^ 2 + 30) ∨
    (∃ (u : KSForm) (s' t' : LTerm),
      s'.IsLinear ∧ t'.IsLinear ∧ s'.vars = t'.vars ∧ s'.vars ⊆ s.vars ∧
      FnLe s'.vars s'.evalSet t'.evalSet ∧ ¬ IsTrivial s' t' ∧
      (∃ d₁ : CoSDeriv .ks s.toKSForm (.and u s'.toKSForm), isMSUDeriv d₁ ∧
        d₁.stepCount ≤ 60 * n ^ 2 + 30) ∧
      (∃ d₂ : CoSDeriv .ks (.and u t'.toKSForm) t.toKSForm, isMSUDeriv d₂ ∧
        d₂.stepCount ≤ 60 * n ^ 2 + 30)) := by
  intro n
  have hle_ks : ∀ α : Nat → Bool, s.toKSForm.eval α = true → t.toKSForm.eval α = true := by
    intro α h1
    let Y := s.vars.filter fun v => α v = true
    have hs1 : s.evalSet Y = true := by
      rw [LTerm.eval_toKSForm] at h1
      rw [← h1]; symm; apply LTerm.eval_congr s; intro v hv; simp [Y, hv]
    have ht1 : t.evalSet Y = true := hle Y (Finset.filter_subset _ _) hs1
    rw [LTerm.eval_toKSForm, ← ht1]
    apply LTerm.eval_congr t; intro v hv
    have hv' : v ∈ s.vars := hvars.symm ▸ hv
    simp [Y, hv']
  have hs_sz : s.toKSForm.size = 2 * n - 1 := by
    have := LTerm.size_eq_two_mul_vars_sub_one hs; rw [LTerm.size_toKSForm]; omega
  have ht_sz : t.toKSForm.size = 2 * n - 1 := by
    have := LTerm.size_eq_two_mul_vars_sub_one ht; rw [← hvars] at this; rw [LTerm.size_toKSForm]; omega
  have hn_pos : 1 ≤ n := s.vars_card_pos
  rcases ds16_lem6_3_aux n s.toKSForm t.toKSForm (by simp [n])
      s.ksIsNegFree_toKSForm t.ksIsNegFree_toKSForm
      (s.ksIsLinearForm_toKSForm.mpr hs) (t.ksIsLinearForm_toKSForm.mpr ht)
      (by simp [hvars]) hle_ks with ⟨d, hm, hsc⟩ |
    ⟨u, s', t', hs'L, ht'L, hv', hsub', hle', hnt', ⟨d1, hm1, hs1⟩, ⟨d2, hm2, hs2⟩⟩
  · left
    refine ⟨d, hm, ?_⟩
    rw [hs_sz, ht_sz] at hsc
    have h1 : (12 * (2 * n - 1 + (2 * n - 1)) + 25) * (n + 1) ≤ (48 * n + 25) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (by omega)
    have h2 : (48 * n + 25) * (n + 1) ≤ 150 * n ^ 2 + 30 := by nlinarith
    omega
  · right
    refine ⟨u, s', t', hs'L, ht'L, hv', by simpa using hsub', hle', hnt', ⟨d1, hm1, ?_⟩, ⟨d2, hm2, ?_⟩⟩
    · rw [hs_sz] at hs1
      have h1 : (9 * (2 * n - 1) + 15) * (n + 1) ≤ (18 * n + 15) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (by omega)
      have h2 : (18 * n + 15) * (n + 1) ≤ 60 * n ^ 2 + 30 := by nlinarith
      omega
    · rw [ht_sz] at hs2
      have h1 : (5 * (2 * n - 1) + 15) * (n + 1) ≤ (10 * n + 15) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (by omega)
      have h2 : (10 * n + 15) * (n + 1) ≤ 60 * n ^ 2 + 30 := by nlinarith
      omega

/-- **DS16 Remark 6.4:** Validity of any linear inference `s ≤ t` reduces to detecting triviality
at a fresh variable `x ∉ s.vars` in `s ∧ x → t ∨ x`. -/
theorem ds16_rem6_4 {s t : LTerm} (_hvars : s.vars = t.vars) {x : Nat} (hx : x ∉ s.vars) :
    FnLe s.vars s.evalSet t.evalSet ↔ IsTrivialAt (.and s (.var x)) (.or t (.var x)) x := by
  have hx' : x ∈ (LTerm.and s (.var x)).vars := by simp [LTerm.vars]
  have herase : (LTerm.and s (.var x)).vars.erase x = s.vars := by
    ext v; simp only [LTerm.vars, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ => h.resolve_right hne, fun hv => ⟨fun heq => hx (heq ▸ hv), Or.inl hv⟩⟩
  constructor
  · intro hle
    refine ⟨hx', fun Y hY hs1 => ?_⟩
    rw [herase] at hY
    have hxY : x ∉ Y := fun hm => hx (hY hm)
    simp only [LTerm.evalSet_and, Bool.and_eq_true, LTerm.evalSet_var, Finset.mem_insert_self,
      decide_true, and_true] at hs1
    have hseq : s.evalSet (insert x Y) = s.evalSet Y := by
      rw [← LTerm.evalSet_inter_vars s (insert x Y), ← LTerm.evalSet_inter_vars s Y]
      congr 1; ext v; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun heq => hx (heq ▸ h2)), h2⟩,
        fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    rw [hseq] at hs1
    simp [LTerm.evalSet_or, hle Y hY hs1]
  · rintro ⟨_, htr⟩ Y hY hs1
    have hY' : Y ⊆ (LTerm.and s (.var x)).vars.erase x := herase ▸ hY
    have hxY : x ∉ Y := fun hm => hx (hY hm)
    have hseq : s.evalSet (insert x Y) = s.evalSet Y := by
      rw [← LTerm.evalSet_inter_vars s (insert x Y), ← LTerm.evalSet_inter_vars s Y]
      congr 1; ext v; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun heq => hx (heq ▸ h2)), h2⟩,
        fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    have ht1 := htr Y hY' (by simp [LTerm.evalSet_and, LTerm.evalSet_var, hseq, hs1])
    simp [LTerm.evalSet_or, LTerm.evalSet_var, hxY] at ht1
    exact ht1

/-- **DS16 Proposition 6.5:** If a sound rule `l → r` between `KSForm`s omits variable `x` from one
side (`x ∉ ksVarSet l` or `x ∉ ksVarSet r`), then `l → r` is semantically trivial at `x`
(any Boolean values `b₁, b₂` substituted for `x` on the left and right still satisfy `l[x:=b₁] ≤ r[x:=b₂]`). -/
theorem ds16_prop6_5 {l r : KSForm}
    (hsound : ∀ α : Nat → Bool, l.eval α = true → r.eval α = true)
    {x : Nat} (hmiss : x ∉ ksVarSet l ∨ x ∉ ksVarSet r) :
    ∀ (b₁ b₂ : Bool) (α : Nat → Bool),
      (l.substBool x b₁).eval α = true → (r.substBool x b₂).eval α = true := by
  intro b₁ b₂ α hl1
  rw [KSForm.eval_substBool] at hl1 ⊢
  rcases hmiss with hnl | hnr
  · have hl2 : l.eval (fun u => if u = x then b₂ else α u) = true := by
      rw [← hl1]; apply ksEval_congr; intro v hv
      have hne : v ≠ x := fun heq => hnl (heq ▸ hv)
      simp [hne]
    exact hsound _ hl2
  · have hr1 := hsound _ hl1
    rw [← hr1]; apply ksEval_congr; intro v hv
    have hne : v ≠ x := fun heq => hnr (heq ▸ hv)
    simp [hne]

/-- Flip polarity of variables belonging to `S : Finset Nat` inside a `KSForm`. -/
def ksFlipVars (S : Finset Nat) : KSForm → KSForm
  | .tt => .tt
  | .ff => .ff
  | .pos v => if v ∈ S then .neg v else .pos v
  | .neg v => if v ∈ S then .pos v else .neg v
  | .and a b => .and (ksFlipVars S a) (ksFlipVars S b)
  | .or a b => .or (ksFlipVars S a) (ksFlipVars S b)

/-- Evaluating `ksFlipVars S φ` under `α` equals evaluating `φ` under `α` flipped on `S`. -/
theorem ksEval_flipVars (S : Finset Nat) (α : Nat → Bool) :
    ∀ φ : KSForm, (ksFlipVars S φ).eval α = φ.eval (fun v => if v ∈ S then !(α v) else α v)
  | .tt | .ff => rfl
  | .pos v => by dsimp only [ksFlipVars, KSForm.eval]; split <;> rfl
  | .neg v => by dsimp only [ksFlipVars, KSForm.eval]; split <;> simp [KSForm.eval]
  | .and a b | .or a b => by
      simp [ksFlipVars, KSForm.eval, ksEval_flipVars S α a, ksEval_flipVars S α b]

/-- Finset of variables occurring negatively (`KSForm.neg v`) in a `KSForm`. -/
def ksNegVars : KSForm → Finset Nat
  | .tt | .ff | .pos _ => ∅
  | .neg v => {v}
  | .and a b | .or a b => ksNegVars a ∪ ksNegVars b

/-- Finset of variables occurring positively (`KSForm.pos v`) in a `KSForm`. -/
def ksPosVars : KSForm → Finset Nat
  | .tt | .ff | .neg _ => ∅
  | .pos v => {v}
  | .and a b | .or a b => ksPosVars a ∪ ksPosVars b

private theorem ksIsNegFree_flipVars_negVars : ∀ {φ : KSForm},
    ksIsLinearForm φ → ksIsNegFree (ksFlipVars (ksNegVars φ) φ) := by
  have hflip_sub : ∀ {φ : KSForm} {S : Finset Nat},
      ksNegVars φ ⊆ S → Disjoint (ksPosVars φ) S → ksIsNegFree (ksFlipVars S φ) := by
    intro φ S hneg hpos
    induction φ with
    | tt | ff => trivial
    | pos v =>
        have hnv : v ∉ S := Finset.disjoint_left.mp hpos (Finset.mem_singleton_self v)
        simp [ksFlipVars, hnv, ksIsNegFree]
    | neg v =>
        have hv : v ∈ S := hneg (Finset.mem_singleton_self v)
        simp [ksFlipVars, hv, ksIsNegFree]
    | and a b iha ihb | or a b iha ihb =>
        simp only [ksNegVars, ksPosVars, Finset.union_subset_iff, Finset.disjoint_union_left] at hneg hpos
        exact ⟨iha hneg.1 hpos.1, ihb hneg.2 hpos.2⟩
  have hdisj_pn : ∀ {φ : KSForm}, ksIsLinearForm φ → Disjoint (ksPosVars φ) (ksNegVars φ) := by
    intro φ hl
    have hpsub : ∀ ψ : KSForm, ksPosVars ψ ⊆ ksVarSet ψ := by
      intro ψ; induction ψ with
      | tt | ff | pos _ | neg _ => simp [ksPosVars, ksVarSet]
      | and a b iha ihb | or a b iha ihb => exact Finset.union_subset_union iha ihb
    have hnsub : ∀ ψ : KSForm, ksNegVars ψ ⊆ ksVarSet ψ := by
      intro ψ; induction ψ with
      | tt | ff | pos _ | neg _ => simp [ksNegVars, ksVarSet]
      | and a b iha ihb | or a b iha ihb => exact Finset.union_subset_union iha ihb
    induction φ with
    | tt | ff | pos _ | neg _ => simp [ksPosVars, ksNegVars]
    | and a b iha ihb | or a b iha ihb =>
        rw [ksPosVars, ksNegVars, Finset.disjoint_union_left, Finset.disjoint_union_right,
            Finset.disjoint_union_right]
        exact ⟨⟨iha hl.1, hl.2.2.mono (hpsub a) (hnsub b)⟩,
          ⟨hl.2.2.symm.mono (hpsub b) (hnsub a), ihb hl.2.1⟩⟩
  intro φ hl
  exact hflip_sub (Finset.Subset.refl _) (hdisj_pn hl)

/-- **DS16 Proposition 6.6:** For every sound linear rule `l → r` on `ksVarSet l = ksVarSet r`,
EITHER every variable has the same polarity on both sides (so flipping `ksNegVars l` yields a
semantically equivalent negation-free linear rule `l' → r'`), OR some variable `x` has opposite
polarities in `l` and `r`, witnessing triviality at `x` (`l[x:=true_lit] ≤ r[x:=false_lit]`). -/
theorem ds16_prop6_6 {l r : KSForm} (hl : ksIsLinearForm l) (hr : ksIsLinearForm r)
    (hvars : ksVarSet l = ksVarSet r)
    (hsound : ∀ α : Nat → Bool, l.eval α = true → r.eval α = true) :
    (ksNegVars l = ksNegVars r ∧
      let S := ksNegVars l
      ksIsNegFree (ksFlipVars S l) ∧ ksIsNegFree (ksFlipVars S r) ∧
      ∀ α : Nat → Bool, (ksFlipVars S l).eval α = true → (ksFlipVars S r).eval α = true) ∨
    (∃ x ∈ ksVarSet l, ∃ b : Bool,
      ((x ∈ ksPosVars l ∧ x ∈ ksNegVars r ∧ b = true) ∨
       (x ∈ ksNegVars l ∧ x ∈ ksPosVars r ∧ b = false)) ∧
      ∀ α : Nat → Bool, (l.substBool x b).eval α = true → (r.substBool x b).eval α = true) := by
  have hunion : ∀ φ : KSForm, ksPosVars φ ∪ ksNegVars φ = ksVarSet φ := by
    intro φ; induction φ with
    | tt | ff | pos _ | neg _ => simp [ksPosVars, ksNegVars, ksVarSet]
    | and a b iha ihb | or a b iha ihb =>
        simp only [ksPosVars, ksNegVars, ksVarSet, ← iha, ← ihb]
        ext v; simp only [Finset.mem_union]; tauto
  by_cases hneg : ksNegVars l = ksNegVars r
  · left
    refine ⟨hneg, ksIsNegFree_flipVars_negVars hl, hneg ▸ ksIsNegFree_flipVars_negVars hr, fun α h1 => ?_⟩
    rw [ksEval_flipVars] at h1 ⊢; exact hsound _ h1
  · right
    have hdiff : (∃ x, x ∈ ksNegVars l ∧ x ∉ ksNegVars r) ∨
        (∃ x, x ∈ ksNegVars r ∧ x ∉ ksNegVars l) := by
      by_contra hno; push Not at hno
      exact hneg (Finset.Subset.antisymm hno.1 hno.2)
    rcases hdiff with ⟨x, hxl, hxnr⟩ | ⟨x, hxr, hxnl⟩
    · have hxv : x ∈ ksVarSet l := (hunion l) ▸ Finset.mem_union_right _ hxl
      have hxpr : x ∈ ksPosVars r :=
        (Finset.mem_union.mp ((hunion r).symm ▸ hvars ▸ hxv)).resolve_right hxnr
      exact ⟨x, hxv, false, Or.inr ⟨hxl, hxpr, rfl⟩, fun α h1 => by
        rw [KSForm.eval_substBool] at h1 ⊢; exact hsound _ h1⟩
    · have hxv : x ∈ ksVarSet l := hvars.symm ▸ (hunion r) ▸ Finset.mem_union_right _ hxr
      have hxpl : x ∈ ksPosVars l :=
        (Finset.mem_union.mp ((hunion l).symm ▸ hxv)).resolve_right hxnl
      exact ⟨x, hxv, true, Or.inl ⟨hxpl, hxr, rfl⟩, fun α h1 => by
        rw [KSForm.eval_substBool] at h1 ⊢; exact hsound _ h1⟩

/-- A sound linear rewriting system `R` on negation-free linear `KSForm`s preserving variable sets
(or subset of variables). -/
structure SoundLinearSystem where
  -- Single rewrite step `step A B`.
  step : KSForm → KSForm → Prop
  -- Every step is semantically sound (`A ≤ B`).
  sound : ∀ {A B : KSForm}, step A B → ∀ α : Nat → Bool, A.eval α = true → B.eval α = true
  -- Every step preserves negation-freedom and linearity and does not introduce new variables.
  preserves : ∀ {A B : KSForm}, step A B → ksIsNegFree A → ksIsLinearForm A →
    ksIsNegFree B ∧ ksIsLinearForm B ∧ ksVarSet B ⊆ ksVarSet A

/-- Finite derivation of length `k` in a rewrite relation `step`. -/
inductive StepSeq (step : KSForm → KSForm → Prop) : Nat → KSForm → KSForm → Prop where
  | refl (A : KSForm) : StepSeq step 0 A A
  | cons {k : Nat} {A B C : KSForm} : step A B → StepSeq step k B C → StepSeq step (k + 1) A C

/-- Composed step relation `=_{ACU'} · →_R · =_{ACU'}` (DS16 Proposition 6.7). -/
def ACU'Step (R : SoundLinearSystem) (s t : LTerm) : Prop :=
  ∃ A B : KSForm, ACU'Eq s.toKSForm A ∧ R.step A B ∧ ACU'Eq B t.toKSForm

/-- **DS16 Proposition 6.7:** Every finite `R`-derivation between constant-free linear terms
`s.toKSForm` and `t.toKSForm` (`s.vars = t.vars`) reduces line-by-line modulo `ACU'` to a
constant-free derivation of the same length `k` in `=_{ACU'} · →_R · =_{ACU'}` (no intermediate line
can normalize to `⊥` or `⊤`). -/
theorem ds16_prop6_7 (R : SoundLinearSystem) {s t : LTerm}
    (hs : s.IsLinear) (ht : t.IsLinear) (hvars : s.vars = t.vars)
    {k : Nat} (hd : StepSeq R.step k s.toKSForm t.toKSForm) :
    ∃ u : Nat → LTerm, u 0 = s ∧ u k = t ∧
      (∀ i ≤ k, (u i).IsLinear ∧ (u i).vars ⊆ s.vars) ∧
      (∀ i < k, ACU'Step R (u i) (u (i + 1))) := by
  -- Extract the sequence of intermediate `KSForm`s along `hd`
  have hex : ∀ {m : Nat} {A B : KSForm}, StepSeq R.step m A B →
      ksIsNegFree A → ksIsLinearForm A →
      ∃ φ : Nat → KSForm, φ 0 = A ∧ φ m = B ∧
        (∀ i ≤ m, ksIsNegFree (φ i) ∧ ksIsLinearForm (φ i) ∧ ksVarSet (φ i) ⊆ ksVarSet A) ∧
        (∀ i < m, R.step (φ i) (φ (i + 1))) := by
    intro m A B hseq
    induction hseq with
    | refl A =>
        intro hnf hl
        exact ⟨fun _ => A, rfl, rfl, fun _ _ => ⟨hnf, hl, Finset.Subset.refl _⟩, fun _ h => by omega⟩
    | @cons k A B C hab hrest ih =>
        intro hnf hl
        obtain ⟨hnfB, hlB, hvB⟩ := R.preserves hab hnf hl
        obtain ⟨φ, h0, hm, hpr, hst⟩ := ih hnfB hlB
        refine ⟨fun i => match i with | 0 => A | j + 1 => φ j, rfl, hm, fun i hi => ?_, fun i hi => ?_⟩
        · cases i with
          | zero => exact ⟨hnf, hl, Finset.Subset.refl _⟩
          | succ j =>
              obtain ⟨h1, h2, h3⟩ := hpr j (by omega)
              exact ⟨h1, h2, h3.trans hvB⟩
        · cases i with
          | zero => simpa [h0] using hab
          | succ j => exact hst j (by omega)
  obtain ⟨φ, hφ0, hφk, hφpr, hφst⟩ :=
    hex hd s.ksIsNegFree_toKSForm (s.ksIsLinearForm_toKSForm.mpr hs)
  have hsound_chain : ∀ {i j : Nat}, i ≤ j → j ≤ k → ∀ α, (φ i).eval α = true → (φ j).eval α = true := by
    intro i j hij hj α
    induction j with
    | zero =>
        obtain rfl : i = 0 := by omega
        exact id
    | succ m ih =>
        by_cases him : i ≤ m
        · intro h1; exact R.sound (hφst m (by omega)) α (ih him (by omega) h1)
        · obtain rfl : i = m + 1 := by omega
          exact id
  have hnorm_term : ∀ i ≤ k, ∃ u : LTerm, ksNormACU' (φ i) = .term u := by
    intro i hi
    cases hn : ksNormACU' (φ i) with
    | term u => exact ⟨u, rfl⟩
    | bot =>
        exfalso
        have h1 : (φ 0).eval (fun _ => true) = true := by
          rw [hφ0, LTerm.eval_toKSForm]
          have := LTerm.evalSet_of_vars_subset (t := s) (Finset.Subset.refl s.vars)
          rw [← this]; exact LTerm.eval_congr s fun v hv => by simp [hv]
        have h2 := hsound_chain (Nat.zero_le i) hi (fun _ => true) h1
        have h3 := (ksNormACU'_acu'Eq (hφpr i hi).1).eval_eq (fun _ => true)
        rw [hn] at h3; rw [h2] at h3; cases h3
    | top =>
        exfalso
        have h1 := (ksNormACU'_acu'Eq (hφpr i hi).1).eval_eq (fun _ => false)
        rw [hn] at h1
        have h2 := hsound_chain hi (Nat.le_refl k) (fun _ => false) h1
        rw [hφk, LTerm.eval_toKSForm] at h2
        have h0 : t.eval (fun _ => false) = false := by
          simpa [LTerm.evalSet] using LTerm.evalSet_empty t
        rw [h0] at h2; cases h2
  have h_all : ∀ i : Nat, ∃ u : LTerm,
      (i = 0 → u = s) ∧ (i = k → u = t) ∧ (i ≤ k → ACU'Eq (u.toKSForm) (φ i) ∧ u.IsLinear ∧ u.vars ⊆ s.vars) := by
    intro i
    by_cases hi0 : i = 0
    · refine ⟨s, fun _ => rfl, fun hik => ?_, fun _ => ?_⟩
      · subst hi0; rw [← hik] at hφk; rw [hφ0] at hφk
        have hinj : ∀ {a b : LTerm}, a.toKSForm = b.toKSForm → a = b := by
          intro a; induction a with
          | var v => intro b h; cases b with | var u => injection h with h; exact congrArg LTerm.var h | _ => cases h
          | and a₁ a₂ ih₁ ih₂ =>
              intro b h; cases b with
              | and b₁ b₂ => injection h with h1 h2; exact congrArg₂ LTerm.and (ih₁ h1) (ih₂ h2)
              | _ => cases h
          | or a₁ a₂ ih₁ ih₂ =>
              intro b h; cases b with
              | or b₁ b₂ => injection h with h1 h2; exact congrArg₂ LTerm.or (ih₁ h1) (ih₂ h2)
              | _ => cases h
        exact hinj hφk
      · rw [hi0, hφ0]; exact ⟨.refl _, hs, Finset.Subset.refl _⟩
    · by_cases hik : i = k
      · refine ⟨t, fun h => (hi0 h).elim, fun _ => rfl, fun _ => ?_⟩
        rw [hik, hφk]; exact ⟨.refl _, ht, hvars ▸ Finset.Subset.refl _⟩
      · by_cases hik_le : i ≤ k
        · obtain ⟨u, hu⟩ := hnorm_term i hik_le
          have hlin_u := ksNormACU'_linear (hφpr i hik_le).1 (hφpr i hik_le).2.1 hu
          have heq_u := ksNormACU'_acu'Eq (hφpr i hik_le).1
          rw [hu] at heq_u
          refine ⟨u, fun h => (hi0 h).elim, fun h => (hik h).elim, fun _ => ?_⟩
          exact ⟨heq_u.symm, hlin_u.1, hlin_u.2.trans ((hφpr i hik_le).2.2.trans (by simp [hφ0]))⟩
        · exact ⟨s, fun h => (hi0 h).elim, fun h => (hik h).elim, fun h => (hik_le h).elim⟩
  choose u hu using h_all
  refine ⟨u, (hu 0).1 rfl, (hu k).2.1 rfl, fun i hi => ((hu i).2.2 hi).2, fun i hi => ?_⟩
  exact ⟨φ i, φ (i + 1), ((hu i).2.2 (Nat.le_of_lt hi)).1, hφst i hi, ((hu (i + 1)).2.2 hi).1.symm⟩

/-- Extended rewrite relation `R ∪ {s, m} ∪ ACU'` used in DS16 Theorem 6.8: one step is either a
single `MSU` (`ACU + {s, m}`) step inside a `KSCtx` or an `ACU'`-wrapped `R`-step `A =_{ACU'} C →_R D =_{ACU'} B`. -/
def ExtLinearStep (R : SoundLinearSystem) (A B : KSForm) : Prop :=
  (∃ (C : KSCtx) (r : CoSLocalRule), isMSURule r = true ∧ A = C.fill r.prem ∧ B = C.fill r.concl) ∨
  (∃ (C : KSCtx) (P Q : KSForm), A = C.fill P ∧ B = C.fill Q ∧
    ∃ P' Q' : KSForm, ACU'Eq P P' ∧ R.step P' Q' ∧ ACU'Eq Q' Q)

private theorem msuDeriv_to_extStepSeq (R : SoundLinearSystem) {A B : KSForm}
    (d : CoSDeriv .ks A B) (hM : isMSUDeriv d) :
    StepSeq (ExtLinearStep R) d.stepCount A B := by
  induction d with
  | refl A => exact .refl A
  | step ctx r _ hp hm rest ih =>
      exact .cons (Or.inl ⟨ctx, r, hM.1, hp, hm⟩) (ih hM.2)

private theorem stepSeq_trans {step : KSForm → KSForm → Prop} {k₁ k₂ : Nat} {A B C : KSForm}
    (h₁ : StepSeq step k₁ A B) (h₂ : StepSeq step k₂ B C) :
    StepSeq step (k₁ + k₂) A C := by
  induction h₁ with
  | refl _ => simpa using h₂
  | cons hs _ ih =>
      have h := StepSeq.cons hs (ih h₂)
      rwa [Nat.succ_add]

private theorem extStepSeq_inCtx (R : SoundLinearSystem) (C : KSCtx) {k : Nat} {A B : KSForm}
    (h : StepSeq (ExtLinearStep R) k A B) :
    StepSeq (ExtLinearStep R) k (C.fill A) (C.fill B) := by
  induction h with
  | refl A => exact .refl (C.fill A)
  | cons hs _ ih =>
      refine .cons ?_ ih
      rcases hs with ⟨C', r, hr, h1, h2⟩ | ⟨C', P, Q, h1, h2, P', Q', e1, hr, e2⟩
      · exact Or.inl ⟨C.comp C', r, hr, by rw [KSCtx.fill_comp, h1], by rw [KSCtx.fill_comp, h2]⟩
      · exact Or.inr ⟨C.comp C', P, Q, by rw [KSCtx.fill_comp, h1], by rw [KSCtx.fill_comp, h2],
          P', Q', e1, hr, e2⟩

/-- Compress any finite `ACU'Step R` chain between linear terms on `X` into a strictly increasing
(semantically distinct) `ACU'Step R` chain of length `l ≤ k` modulo `AC` at the endpoints. -/
theorem compress_acu'Step_chain_modAC (R : SoundLinearSystem) {X : Finset Nat} :
    ∀ (k : Nat) (u : Nat → LTerm),
      (∀ i ≤ k, (u i).IsLinear ∧ (u i).vars = X) →
      (∀ i < k, ACU'Step R (u i) (u (i + 1))) →
      ∃ (l : Nat) (v : Nat → LTerm),
        ACEq (u 0) (v 0) ∧ ACEq (v l) (u k) ∧
        (∀ i ≤ l, (v i).IsLinear ∧ (v i).vars = X) ∧
        (∀ i < l, FnLt X (v i).evalSet (v (i + 1)).evalSet ∧ ACU'Step R (v i) (v (i + 1))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro u hlin hst
      have hle_step : ∀ i < k, FnLe X (u i).evalSet (u (i + 1)).evalSet := by
        intro i hi Y _ h1
        obtain ⟨A, B, e1, hR, e2⟩ := hst i hi
        have eA := e1.eval_eq (fun v => decide (v ∈ Y))
        have eB := e2.eval_eq (fun v => decide (v ∈ Y))
        simp only [LTerm.eval_toKSForm] at eA eB
        change (u i).evalSet Y = A.eval _ at eA
        change B.eval _ = (u (i + 1)).evalSet Y at eB
        rw [← eB]; exact R.sound hR _ (eA ▸ h1)
      by_cases hstrict : ∀ i < k, FnLt X (u i).evalSet (u (i + 1)).evalSet
      · exact ⟨k, u, .refl _, .refl _, hlin, fun i hi => ⟨hstrict i hi, hst i hi⟩⟩
      · classical
        push Not at hstrict
        obtain ⟨j, hj, hnotlt⟩ := hstrict
        have heq_eval : ∀ Y, Y ⊆ X → (u j).evalSet Y = (u (j + 1)).evalSet Y := by
          intro Y hY
          cases h1 : (u j).evalSet Y with
          | true => exact (hle_step j hj Y hY h1).symm
          | false =>
              cases h2 : (u (j + 1)).evalSet Y with
              | false => rfl
              | true => exfalso; exact hnotlt ⟨hle_step j hj, Y, hY, h1, h2⟩
        have hvars_j : (u j).vars = (u (j + 1)).vars :=
          (hlin j (Nat.le_of_lt hj)).2.trans (hlin (j + 1) hj).2.symm
        have hac_j : ACEq (u j) (u (j + 1)) :=
          (ds16_thm4_8 (hlin j (Nat.le_of_lt hj)).1 (hlin (j + 1) hj).1 hvars_j).mp
            (fun Y hY => heq_eval Y ((hlin j (Nat.le_of_lt hj)).2 ▸ hY))
        have hacu'_j : ACU'Eq (u j).toKSForm (u (j + 1)).toKSForm := ACU'Eq.ofACU hac_j.toACUEq
        by_cases hj1k : j + 1 < k
        · let u' (i : Nat) : LTerm := if i ≤ j then u i else u (i + 1)
          have hlin' : ∀ i ≤ k - 1, (u' i).IsLinear ∧ (u' i).vars = X := fun i hi => by
            dsimp only [u']; split <;> exact hlin _ (by omega)
          have hst' : ∀ i < k - 1, ACU'Step R (u' i) (u' (i + 1)) := fun i hi => by
            dsimp only [u']
            by_cases hij : i + 1 ≤ j
            · simp only [hij, show i ≤ j by omega, ↓reduceIte]; exact hst i (by omega)
            · by_cases hij2 : i ≤ j
              · obtain rfl : i = j := by omega
                simp only [Nat.le_refl, show ¬ i + 1 ≤ i by omega, ↓reduceIte]
                obtain ⟨A, B, e1, hR, e2⟩ := hst (i + 1) (by omega)
                exact ⟨A, B, hacu'_j.trans e1, hR, e2⟩
              · simp only [hij2, show ¬ i + 1 ≤ j by omega, ↓reduceIte]; exact hst (i + 1) (by omega)
          obtain ⟨l, v, hv0, hvl, hvlin, hvst⟩ := ih (k - 1) (by omega) u' hlin' hst'
          refine ⟨l, v, ?_, ?_, hvlin, hvst⟩
          · simpa [u'] using hv0
          · have hknj : ¬ k - 1 ≤ j := by omega
            have hkeq : k - 1 + 1 = k := by omega
            simpa [u', hknj, hkeq] using hvl
        · by_cases hj0 : 0 < j
          · let u' (i : Nat) : LTerm := if i < j then u i else u (i + 1)
            have hlin' : ∀ i ≤ k - 1, (u' i).IsLinear ∧ (u' i).vars = X := fun i hi => by
              dsimp only [u']; split <;> exact hlin _ (by omega)
            have hst' : ∀ i < k - 1, ACU'Step R (u' i) (u' (i + 1)) := fun i hi => by
              dsimp only [u']
              by_cases hij : i + 1 < j
              · simp only [hij, show i < j by omega, ↓reduceIte]; exact hst i (by omega)
              · have hieq : i + 1 = j := by omega
                simp only [show i < j by omega, show ¬ i + 1 < j by omega, ↓reduceIte]
                obtain ⟨A, B, e1, hR, e2⟩ := hst i (by omega)
                rw [hieq] at e2 ⊢; exact ⟨A, B, e1, hR, e2.trans hacu'_j⟩
            obtain ⟨l, v, hv0, hvl, hvlin, hvst⟩ := ih (k - 1) (by omega) u' hlin' hst'
            refine ⟨l, v, ?_, ?_, hvlin, hvst⟩
            · simp only [u', hj0, ↓reduceIte] at hv0; exact hv0
            · have hknj : ¬ k - 1 < j := by omega
              have hkeq : k - 1 + 1 = k := by omega
              simpa [u', hknj, hkeq] using hvl
          · -- `j = 0` and `k = 1`: `u 0 =_{AC} u 1`, so length `l = 0` with `v _ = u 0`!
            have hj_eq : j = 0 := by omega
            have hk_eq : k = 1 := by omega
            subst hj_eq; subst hk_eq
            exact ⟨0, fun _ => u 0, .refl _, hac_j, fun _ _ => hlin 0 (by omega), fun _ h => by omega⟩

/-- **DS16 Theorem 6.8 (`O(n^4)` Derivation Length in `R ∪ {s, m} ∪ ACU'`):** If `R` is a sound
and complete linear rewriting system for constant-free linear inferences, then every sound linear
inference `s ≤ t` on `n = |s.vars|` variables has a derivation in `R ∪ {s, m} ∪ ACU'` of length
`l ≤ (n^2 - n + 1) * (n * (n - 1) / 2 + 1) - 1 + 60 * n^2 + 60` (`O(n^4)`), with at most
`(n^2 - n + 1) * (n * (n - 1) / 2 + 1) - 1` `R`-steps (modulo `ACU'`) plus `O(n^2)` `MSU` steps. -/
theorem ds16_thm6_8 (R : SoundLinearSystem)
    (hcomp : ∀ s t : LTerm, s.IsLinear → t.IsLinear → s.vars = t.vars →
      FnLe s.vars s.evalSet t.evalSet → ∃ k, StepSeq R.step k s.toKSForm t.toKSForm)
    {s t : LTerm} (hs : s.IsLinear) (ht : t.IsLinear)
    (hvars : s.vars = t.vars) (hle : FnLe s.vars s.evalSet t.evalSet) :
    let n := s.vars.card
    ∃ (lenR : Nat) (u : KSForm) (s' t' : LTerm),
      lenR ≤ (n ^ 2 - n + 1) * (n * (n - 1) / 2 + 1) - 1 ∧
      ((∃ d : CoSDeriv .ks s.toKSForm t.toKSForm, isMSUDeriv d ∧ d.stepCount ≤ 150 * n ^ 2 + 30) ∨
       (s'.IsLinear ∧ t'.IsLinear ∧ s'.vars = t'.vars ∧ s'.vars ⊆ s.vars ∧
        (∃ d₁ : CoSDeriv .ks s.toKSForm (.and u s'.toKSForm), isMSUDeriv d₁ ∧
          d₁.stepCount ≤ 60 * n ^ 2 + 30) ∧
        (∃ d₂ : CoSDeriv .ks (.and u t'.toKSForm) t.toKSForm, isMSUDeriv d₂ ∧
          d₂.stepCount ≤ 60 * n ^ 2 + 30) ∧
        ∃ v : Nat → LTerm, ACEq s' (v 0) ∧ ACEq (v lenR) t' ∧
          (∀ i ≤ lenR, (v i).IsLinear ∧ (v i).vars = s'.vars) ∧
          (∀ i < lenR, ACU'Step R (v i) (v (i + 1))))) := by
  intro n
  rcases ds16_lem6_3 hs ht hvars hle with hdir |
    ⟨u, s', t', hs'L, ht'L, hv', hsub', hle', hnt', ⟨d1, hm1, hs1⟩, ⟨d2, hm2, hs2⟩⟩
  · exact ⟨0, .tt, s, t, Nat.zero_le _, Or.inl hdir⟩
  · obtain ⟨k, hseq⟩ := hcomp s' t' hs'L ht'L hv' hle'
    obtain ⟨w, hw0, hwk, hwlin, hwst⟩ := ds16_prop6_7 R hs'L ht'L hv' hseq
    -- Because `s' → t'` is nontrivial, every intermediate `w i` must contain all of `s'.vars`!
    have hvars_eq : ∀ i ≤ k, (w i).vars = s'.vars := by
      intro i hi
      apply Finset.Subset.antisymm (hwlin i hi).2
      intro x hxs'
      by_contra hnx
      -- `s' ≤ w i` omits `x` from `w i`, so by `Prop. 6.5` `s' → w i` is trivial at `x`,
      -- and `w i ≤ t'`, so by `Rem. 5.6` `s' → t'` is trivial at `x`!
      have hsound_w : ∀ a b, a ≤ b → b ≤ k → ∀ α, (w a).toKSForm.eval α = true → (w b).toKSForm.eval α = true := by
        intro a b hab hb α
        induction b with
        | zero =>
            obtain rfl : a = 0 := by omega
            exact id
        | succ m ih =>
            by_cases ham : a ≤ m
            · intro h1
              obtain ⟨A, B, e1, hR, e2⟩ := hwst m (by omega)
              rw [← e2.eval_eq α]; exact R.sound hR α (e1.eval_eq α ▸ ih ham (by omega) h1)
            · obtain rfl : a = m + 1 := by omega
              exact id
      have h0i : ∀ α, s'.toKSForm.eval α = true → (w i).toKSForm.eval α = true := fun α h1 =>
        hsound_w 0 i (Nat.zero_le i) hi α (hw0.symm ▸ h1)
      have hik : ∀ α, (w i).toKSForm.eval α = true → t'.toKSForm.eval α = true := fun α h1 =>
        hwk ▸ hsound_w i k hi (Nat.le_refl k) α h1
      have htr_ks := ds16_prop6_5 h0i (x := x) (Or.inr (by simp [hnx])) true false
      apply hnt'
      refine ⟨x, hxs', fun Y hY hs'1 => ?_⟩
      let α : Nat → Bool := fun v => decide (v ∈ Y)
      have hαs : (s'.toKSForm.substBool x true).eval α = true := by
        rw [KSForm.eval_substBool, LTerm.eval_toKSForm]
        trans s'.evalSet (insert x Y)
        · apply LTerm.eval_congr s'; intro v _
          by_cases hvx : v = x
          · subst hvx; simp
          · simp [α, hvx]
        · exact hs'1
      have hαw := htr_ks α hαs
      have hαt := hik (fun v => if v = x then false else α v) (by simpa [KSForm.eval_substBool] using hαw)
      rw [LTerm.eval_toKSForm] at hαt
      rw [← hαt]; symm; apply LTerm.eval_congr t'; intro v _
      by_cases hvx : v = x
      · subst hvx; have hxY : v ∉ Y := fun hm => (Finset.mem_erase.mp (hY hm)).1 rfl
        simp [hxY]
      · simp [α, hvx]
    obtain ⟨lenR, v, hv0, hvl, hvlin, hvst⟩ :=
      compress_acu'Step_chain_modAC R k w (fun i hi => ⟨(hwlin i hi).1, hvars_eq i hi⟩) hwst
    have hnt_v : ¬ IsTrivialFn s'.vars (v 0).evalSet (v lenR).evalSet := by
      rintro ⟨x, hx, htr⟩
      apply hnt'; refine ⟨x, hx, fun Y hY h1 => ?_⟩
      have h1' : (v 0).evalSet (insert x Y) = true := (hw0 ▸ hv0).evalSet_eq (insert x Y) ▸ h1
      have h2 := htr Y hY h1'
      exact (hwk ▸ hvl).evalSet_eq Y ▸ h2
    have hbd_s' : lenR ≤ (s'.vars.card ^ 2 - s'.vars.card + 1) *
        (s'.vars.card * (s'.vars.card - 1) / 2 + 1) - 1 :=
      ds16_thm5_9 hvlin (fun i hi => (hvst i hi).1) hnt_v
    have hm_le : s'.vars.card ≤ n := Finset.card_le_card hsub'
    have hmono_bound : ∀ {a b : Nat}, 1 ≤ a → a ≤ b →
        (a ^ 2 - a + 1) * (a * (a - 1) / 2 + 1) - 1 ≤
        (b ^ 2 - b + 1) * (b * (b - 1) / 2 + 1) - 1 := by
      intro a b ha hab
      have h2 : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)
      have h1 : a ^ 2 - a ≤ b ^ 2 - b := by
        have ha_eq : a ^ 2 - a = a * (a - 1) := by rw [Nat.pow_two, Nat.mul_sub_left_distrib, Nat.mul_one]
        have hb_eq : b ^ 2 - b = b * (b - 1) := by rw [Nat.pow_two, Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      have h3 : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := Nat.div_le_div_right h2
      exact Nat.sub_le_sub_right (Nat.mul_le_mul (by omega) (by omega)) 1
    have hbd_n : lenR ≤ (n ^ 2 - n + 1) * (n * (n - 1) / 2 + 1) - 1 :=
      Nat.le_trans hbd_s' (hmono_bound s'.vars_card_pos hm_le)
    exact ⟨lenR, u, s', t', hbd_n, Or.inr ⟨hs'L, ht'L, hv', hsub',
      ⟨d1, hm1, hs1⟩, ⟨d2, hm2, hs2⟩, v, hw0 ▸ hv0, hwk ▸ hvl, hvlin, fun i hi => (hvst i hi).2⟩⟩

/-! ## Section 2: Minimality, Medial Canonicity (`0`-BB `Prop. 7.4`–`Cor. 7.6`), and `O(n^3)` Bounds (`Cor. 7.7`) -/

/-- **DS16 Definition 7.1:** A sound linear rewrite rule `s → t` on `s.vars = t.vars` is *minimal*
if `s < t` and there is no linear term `u` on the same variables with `s < u < t`. -/
def IsMinimalLinearRule (s t : LTerm) : Prop :=
  s.IsLinear ∧ t.IsLinear ∧ s.vars = t.vars ∧ FnLt s.vars s.evalSet t.evalSet ∧
  ¬ ∃ u : LTerm, u.IsLinear ∧ u.vars = s.vars ∧
      FnLt s.vars s.evalSet u.evalSet ∧ FnLt s.vars u.evalSet t.evalSet

/-- Left-hand side `0 ∧ (1 ∨ 2)` of the binary `switch` rule (DS16 Section 7). -/
def ds16SwitchLHS : LTerm := .and (.var 0) (.or (.var 1) (.var 2))

/-- Right-hand side `(0 ∧ 1) ∨ 2` of the binary `switch` rule (DS16 Section 7). -/
def ds16SwitchRHS : LTerm := .or (.and (.var 0) (.var 1)) (.var 2)

/-- Left-hand side `(0 ∧ 1) ∨ (2 ∧ 3)` of the binary `medial` rule (DS16 Section 7). -/
def ds16MedialLHS : LTerm := .or (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))

/-- Right-hand side `(0 ∨ 2) ∧ (1 ∨ 3)` of the binary `medial` rule (DS16 Section 7). -/
def ds16MedialRHS : LTerm := .and (.or (.var 0) (.var 2)) (.or (.var 1) (.var 3))

/-- **DS16 Proposition 7.2:** Both `switch` and `medial` are minimal sound linear rewrite rules
(proved directly via `ds16_E2_maj3_not_readOnce` for `switch` and Gurvich `ds16_thm4_10` for
`medial`). -/
theorem ds16_prop7_2 :
    IsMinimalLinearRule ds16SwitchLHS ds16SwitchRHS ∧
    IsMinimalLinearRule ds16MedialLHS ds16MedialRHS := by
  constructor
  · have hvL : ds16SwitchLHS.vars = {0, 1, 2} := by decide
    have hvR : ds16SwitchRHS.vars = {0, 1, 2} := by decide
    refine ⟨(LTerm.isLinearB_eq_true_iff _).mp (by decide),
      (LTerm.isLinearB_eq_true_iff _).mp (by decide), hvL.trans hvR.symm, ?_, ?_⟩
    · refine ⟨fun Y hY => ?_, ⟨{2}, by rw [hvL]; decide, by decide, by decide⟩⟩
      rw [hvL] at hY; revert Y hY; decide
    · rintro ⟨u, huL, huV, ⟨hle1, ⟨Y₁, hY₁, hs0, hu1⟩⟩, ⟨hle2, ⟨Y₂, hY₂, hu0, ht1⟩⟩⟩
      rw [hvL] at hY₁ hY₂ hle1 hle2 huV
      have hdiff : ∀ Y ⊆ ({0, 1, 2} : Finset Nat),
          ds16SwitchLHS.evalSet Y = false → ds16SwitchRHS.evalSet Y = true →
          Y = {2} ∨ Y = {1, 2} := by decide
      have hY₁_mem : Y₁ = {2} ∨ Y₁ = {1, 2} :=
        hdiff Y₁ hY₁ hs0 (hle2 Y₁ hY₁ hu1)
      have hY₂_mem : Y₂ = {2} ∨ Y₂ = {1, 2} := by
        refine hdiff Y₂ hY₂ ?_ ht1
        cases h : ds16SwitchLHS.evalSet Y₂ with
        | false => rfl
        | true => exact absurd (hle1 Y₂ hY₂ h) (by rw [hu0]; decide)
      have hu2_false : u.evalSet {2} = false := by
        rcases hY₂_mem with rfl | rfl
        · exact hu0
        · cases h : u.evalSet {2} with
          | false => rfl
          | true =>
              have := LTerm.evalSet_mono (t := u) (show ({2} : Finset Nat) ⊆ {1, 2} by decide) h
              rw [hu0] at this; cases this
      have hu12_true : u.evalSet {1, 2} = true := by
        rcases hY₁_mem with rfl | rfl
        · rw [hu2_false] at hu1; cases hu1
        · exact hu1
      apply ds16_E2_maj3_not_readOnce
      refine Or.inr (Or.inr ⟨u, huL, huV ▸ Finset.Subset.refl _, fun Y hY => ?_⟩)
      have hcases : ∀ W ⊆ ({0, 1, 2} : Finset Nat),
          W = {2} ∨ W = {1, 2} ∨ ds16SwitchLHS.evalSet W = true ∨ ds16SwitchRHS.evalSet W = false := by
        decide
      rcases hcases Y hY with rfl | rfl | hs1 | ht0
      · rw [hu2_false]; decide
      · rw [hu12_true]; decide
      · rw [hle1 Y hY hs1]
        have : ∀ W ⊆ ({0, 1, 2} : Finset Nat), ds16SwitchLHS.evalSet W = true →
            thresholdFn {0, 1, 2} 2 W = true := by decide
        exact (this Y hY hs1).symm
      · have huF : u.evalSet Y = false := by
          cases h : u.evalSet Y with
          | false => rfl
          | true => exact absurd (hle2 Y hY h) (by rw [ht0]; decide)
        rw [huF]
        have : ∀ W ⊆ ({0, 1, 2} : Finset Nat), ds16SwitchRHS.evalSet W = false →
            thresholdFn {0, 1, 2} 2 W = false := by decide
        exact (this Y hY ht0).symm
  · have hvL : ds16MedialLHS.vars = {0, 1, 2, 3} := by decide
    have hvR : ds16MedialRHS.vars = {0, 1, 2, 3} := by decide
    refine ⟨(LTerm.isLinearB_eq_true_iff _).mp (by decide),
      (LTerm.isLinearB_eq_true_iff _).mp (by decide), hvL.trans hvR.symm, ?_, ?_⟩
    · refine ⟨fun Y hY => ?_, ⟨{0, 3}, by rw [hvL]; decide, by decide, by decide⟩⟩
      rw [hvL] at hY; revert Y hY; decide
    · rintro ⟨u, huL, huV, ⟨hle1, ⟨Y₁, hY₁, hs0, hu1⟩⟩, ⟨hle2, ⟨Y₂, hY₂, hu0, ht1⟩⟩⟩
      rw [hvL] at hY₁ hY₂ hle1 hle2 huV
      have hdiff : ∀ Y ⊆ ({0, 1, 2, 3} : Finset Nat),
          ds16MedialLHS.evalSet Y = false → ds16MedialRHS.evalSet Y = true →
          Y = {0, 3} ∨ Y = {1, 2} := by decide
      have hY₁_mem : Y₁ = {0, 3} ∨ Y₁ = {1, 2} :=
        hdiff Y₁ hY₁ hs0 (hle2 Y₁ hY₁ hu1)
      have hY₂_mem : Y₂ = {0, 3} ∨ Y₂ = {1, 2} := by
        refine hdiff Y₂ hY₂ ?_ ht1
        cases h : ds16MedialLHS.evalSet Y₂ with
        | false => rfl
        | true => exact absurd (hle1 Y₂ hY₂ h) (by rw [hu0]; decide)
      have hgurv : GurvichProp ({0, 1, 2, 3} : Finset Nat) u.evalSet :=
        (ds16_thm4_10 (X := {0, 1, 2, 3}) (f := u.evalSet)
          (fun _ _ h1 _ h2 => LTerm.evalSet_mono h1 h2)).mp
          (Or.inr (Or.inr ⟨u, huL, huV ▸ Finset.Subset.refl _, fun _ _ => rfl⟩))
      have hcontrad : ∀ A B : Finset Nat,
          A ⊆ ({0, 1, 2, 3} : Finset Nat) → ({0, 1, 2, 3} : Finset Nat) \ A = B → A.card = 2 →
          (∀ S ∈ A.powerset, S ≠ A → ds16MedialRHS.evalSet S = false) →
          (∀ T ∈ A.powerset, T ≠ A → ds16MedialLHS.evalSet (({0, 1, 2, 3} : Finset Nat) \ T) = true) →
          u.evalSet A = true → u.evalSet B = false → False := by
        intro A B hAX hcomp hcard hsubR hsupL huA huB
        have hmin : IsMinterm ({0, 1, 2, 3} : Finset Nat) u.evalSet A := by
          refine ⟨hAX, huA, fun S hSA => ?_⟩
          have ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hSA
          have hSX : S ⊆ {0, 1, 2, 3} := hsub.trans hAX
          cases h : u.evalSet S with
          | false => rfl
          | true => exact absurd (hle2 S hSX h) (by rw [hsubR S (Finset.mem_powerset.mpr hsub) hne]; decide)
        have hmax : IsMaxterm ({0, 1, 2, 3} : Finset Nat) u.evalSet A := by
          refine ⟨hAX, by rw [hcomp]; exact huB, fun T hTA => ?_⟩
          have ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hTA
          exact hle1 _ Finset.sdiff_subset (hsupL T (Finset.mem_powerset.mpr hsub) hne)
        have h1 := hgurv A A hmin hmax
        rw [Finset.inter_self, hcard] at h1; omega
      rcases hY₁_mem with rfl | rfl <;> rcases hY₂_mem with rfl | rfl
      · rw [hu0] at hu1; cases hu1
      · exact hcontrad {0, 3} {1, 2} (by decide) (by decide) (by decide)
          (by decide) (by decide) hu1 hu0
      · exact hcontrad {1, 2} {0, 3} (by decide) (by decide) (by decide)
          (by decide) (by decide) hu1 hu0
      · rw [hu0] at hu1; cases hu1

/-! ### Helper Properties of `LCtx.fill` -/

/-- Variables of `C.fill t` contain `t.vars`. -/
theorem LCtx.subset_fill_vars : ∀ (C : LCtx) (t : LTerm), t.vars ⊆ (C.fill t).vars
  | .hole, _ => Finset.Subset.refl _
  | .andL C _, t | .orL C _, t => (LCtx.subset_fill_vars C t).trans Finset.subset_union_left
  | .andR _ C, t | .orR _ C, t => (LCtx.subset_fill_vars C t).trans Finset.subset_union_right

/-- Replacing a subterm inside `C` by a term with the same variable set preserves `vars` and
`IsLinear`. -/
theorem LCtx.fill_replace_vars_linear : ∀ (C : LCtx) {a b : LTerm},
    a.vars = b.vars →
    (C.fill a).vars = (C.fill b).vars ∧
    ((C.fill a).IsLinear → b.IsLinear → (C.fill b).IsLinear)
  | .hole, _, _, hv => ⟨hv, fun _ hb => hb⟩
  | .andL C r, a, b, hv => by
      have ⟨ihv, ihl⟩ := LCtx.fill_replace_vars_linear C hv
      refine ⟨by simp [LCtx.fill, LTerm.vars, ihv], fun ⟨h1, h2, hd⟩ hb =>
        ⟨ihl h1 hb, h2, ihv ▸ hd⟩⟩
  | .andR l C, a, b, hv => by
      have ⟨ihv, ihl⟩ := LCtx.fill_replace_vars_linear C hv
      refine ⟨by simp [LCtx.fill, LTerm.vars, ihv], fun ⟨h1, h2, hd⟩ hb =>
        ⟨h1, ihl h2 hb, ihv ▸ hd⟩⟩
  | .orL C r, a, b, hv => by
      have ⟨ihv, ihl⟩ := LCtx.fill_replace_vars_linear C hv
      refine ⟨by simp [LCtx.fill, LTerm.vars, ihv], fun ⟨h1, h2, hd⟩ hb =>
        ⟨ihl h1 hb, h2, ihv ▸ hd⟩⟩
  | .orR l C, a, b, hv => by
      have ⟨ihv, ihl⟩ := LCtx.fill_replace_vars_linear C hv
      refine ⟨by simp [LCtx.fill, LTerm.vars, ihv], fun ⟨h1, h2, hd⟩ hb =>
        ⟨h1, ihl h2 hb, ihv ▸ hd⟩⟩

/-- Context subterm extraction preserves `IsLinear`. -/
theorem LCtx.isLinear_of_fill : ∀ (C : LCtx) {t : LTerm}, (C.fill t).IsLinear → t.IsLinear
  | .hole, _, h => h
  | .andL C _, _, ⟨h, _, _⟩ | .orL C _, _, ⟨h, _, _⟩ => LCtx.isLinear_of_fill C h
  | .andR _ C, _, ⟨_, h, _⟩ | .orR _ C, _, ⟨_, h, _⟩ => LCtx.isLinear_of_fill C h

/-- Difference of `numOr` across a context replacement depends only on the replaced subterms. -/
theorem LCtx.fill_numOr_add : ∀ (C : LCtx) (a b : LTerm),
    (C.fill a).numOr + b.numOr = (C.fill b).numOr + a.numOr
  | .hole, _, _ => Nat.add_comm _ _
  | .andL C r, a, b => by
      have ih := LCtx.fill_numOr_add C a b
      simp only [LCtx.fill, LTerm.numOr]; omega
  | .andR l C, a, b => by
      have ih := LCtx.fill_numOr_add C a b
      simp only [LCtx.fill, LTerm.numOr]; omega
  | .orL C r, a, b => by
      have ih := LCtx.fill_numOr_add C a b
      simp only [LCtx.fill, LTerm.numOr]; omega
  | .orR l C, a, b => by
      have ih := LCtx.fill_numOr_add C a b
      simp only [LCtx.fill, LTerm.numOr]; omega

/-- Contexts are monotone with respect to `evalSet`. -/
theorem LCtx.evalSet_fill_mono : ∀ (C : LCtx) {a b : LTerm} {Y : Finset Nat},
    (a.evalSet Y = true → b.evalSet Y = true) →
    (C.fill a).evalSet Y = true → (C.fill b).evalSet Y = true
  | .hole, _, _, _, h, ha => h ha
  | .andL C r, _, _, _, h, ha => by
      simp only [LCtx.fill, LTerm.evalSet_and, Bool.and_eq_true] at ha ⊢
      exact ⟨LCtx.evalSet_fill_mono C h ha.1, ha.2⟩
  | .andR l C, _, _, _, h, ha => by
      simp only [LCtx.fill, LTerm.evalSet_and, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, LCtx.evalSet_fill_mono C h ha.2⟩
  | .orL C r, _, _, _, h, ha => by
      simp only [LCtx.fill, LTerm.evalSet_or, Bool.or_eq_true] at ha ⊢
      exact ha.imp (LCtx.evalSet_fill_mono C h) id
  | .orR l C, _, _, _, h, ha => by
      simp only [LCtx.fill, LTerm.evalSet_or, Bool.or_eq_true] at ha ⊢
      exact ha.imp id (LCtx.evalSet_fill_mono C h)

/-- Contexts preserve `∧`-edge monotonicity whenever `a.vars = b.vars`. -/
theorem LCtx.andEdge_fill_mono : ∀ (C : LCtx) {a b : LTerm},
    a.vars = b.vars → (∀ x y, a.andEdge x y → b.andEdge x y) →
    ∀ x y, (C.fill a).andEdge x y → (C.fill b).andEdge x y
  | .hole, _, _, _, hedge, x, y, h => hedge x y h
  | .andL C r, a, b, hv, hedge, x, y, h => by
      have hfv := (LCtx.fill_replace_vars_linear C hv).1
      simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h ⊢
      rcases h with ((h1 | h2) | h3) | h4
      · exact Or.inl (Or.inl (Or.inl ⟨hfv ▸ h1.1, h1.2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h2.1, hfv ▸ h2.2⟩))
      · exact Or.inl (Or.inr (LCtx.andEdge_fill_mono C hv hedge x y h3))
      · exact Or.inr h4
  | .andR l C, a, b, hv, hedge, x, y, h => by
      have hfv := (LCtx.fill_replace_vars_linear C hv).1
      simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h ⊢
      rcases h with ((h1 | h2) | h3) | h4
      · exact Or.inl (Or.inl (Or.inl ⟨h1.1, hfv ▸ h1.2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hfv ▸ h2.1, h2.2⟩))
      · exact Or.inl (Or.inr h3)
      · exact Or.inr (LCtx.andEdge_fill_mono C hv hedge x y h4)
  | .orL C r, a, b, hv, hedge, x, y, h => by
      simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h ⊢
      exact h.imp (LCtx.andEdge_fill_mono C hv hedge x y) id
  | .orR l C, a, b, hv, hedge, x, y, h => by
      simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h ⊢
      exact h.imp id (LCtx.andEdge_fill_mono C hv hedge x y)

/-- Subterms placed inside a linear context `C` inherit `andEdge` and `orEdge` directly into
`C.fill sub`. -/
theorem LCtx.edge_of_sub : ∀ (C : LCtx) (sub : LTerm) (x y : Nat),
    (sub.andEdge x y → (C.fill sub).andEdge x y) ∧
    (sub.orEdge x y → (C.fill sub).orEdge x y)
  | .hole, _, _, _ => ⟨id, id⟩
  | .andL C r, sub, x, y => by
      have ⟨ha, ho⟩ := LCtx.edge_of_sub C sub x y
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true]
        exact Or.inl (Or.inr (ha h))
      · simp only [LCtx.fill, LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true]; exact Or.inl (ho h)
  | .andR l C, sub, x, y => by
      have ⟨ha, ho⟩ := LCtx.edge_of_sub C sub x y
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true]
        exact Or.inr (ha h)
      · simp only [LCtx.fill, LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true]; exact Or.inr (ho h)
  | .orL C r, sub, x, y => by
      have ⟨ha, ho⟩ := LCtx.edge_of_sub C sub x y
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true]; exact Or.inl (ha h)
      · simp only [LCtx.fill, LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true]
        exact Or.inl (Or.inr (ho h))
  | .orR l C, sub, x, y => by
      have ⟨ha, ho⟩ := LCtx.edge_of_sub C sub x y
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true]; exact Or.inr (ha h)
      · simp only [LCtx.fill, LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true]
        exact Or.inr (ho h)

/-- Module property of linear contexts: every external variable `w ∈ (C.fill sub).vars \ sub.vars`
has the same uniform relation (all `∧`-edges or all `∨`-edges) to every `x ∈ sub.vars`. -/
theorem LCtx.fill_sub_module : ∀ (C : LCtx) {sub : LTerm},
    (C.fill sub).IsLinear → ∀ w ∈ (C.fill sub).vars, w ∉ sub.vars →
      (∀ x ∈ sub.vars, (C.fill sub).andEdge x w) ∨
      (∀ x ∈ sub.vars, (C.fill sub).orEdge x w)
  | .hole, _, _, _, hw, hnw => (hnw hw).elim
  | .andL C r, sub, ⟨hCL, _, _⟩, w, hw, hnw => by
      simp only [LCtx.fill, LTerm.vars, Finset.mem_union] at hw
      rcases hw with hwC | hwr
      · rcases LCtx.fill_sub_module C hCL w hwC hnw with hA | hO
        · exact Or.inl fun x hx => (LCtx.edge_of_sub (.andL .hole r) (C.fill sub) x w).1 (hA x hx)
        · exact Or.inr fun x hx => (LCtx.edge_of_sub (.andL .hole r) (C.fill sub) x w).2 (hO x hx)
      · left; intro x hx
        simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl (Or.inl (Or.inl ⟨LCtx.subset_fill_vars C sub hx, hwr⟩))
  | .andR l C, sub, ⟨_, hCL, _⟩, w, hw, hnw => by
      simp only [LCtx.fill, LTerm.vars, Finset.mem_union] at hw
      rcases hw with hwl | hwC
      · left; intro x hx
        simp only [LCtx.fill, LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl (Or.inl (Or.inr ⟨LCtx.subset_fill_vars C sub hx, hwl⟩))
      · rcases LCtx.fill_sub_module C hCL w hwC hnw with hA | hO
        · exact Or.inl fun x hx => (LCtx.edge_of_sub (.andR l .hole) (C.fill sub) x w).1 (hA x hx)
        · exact Or.inr fun x hx => (LCtx.edge_of_sub (.andR l .hole) (C.fill sub) x w).2 (hO x hx)
  | .orL C r, sub, ⟨hCL, _, _⟩, w, hw, hnw => by
      simp only [LCtx.fill, LTerm.vars, Finset.mem_union] at hw
      rcases hw with hwC | hwr
      · rcases LCtx.fill_sub_module C hCL w hwC hnw with hA | hO
        · exact Or.inl fun x hx => (LCtx.edge_of_sub (.orL .hole r) (C.fill sub) x w).1 (hA x hx)
        · exact Or.inr fun x hx => (LCtx.edge_of_sub (.orL .hole r) (C.fill sub) x w).2 (hO x hx)
      · right; intro x hx
        simp only [LCtx.fill, LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl (Or.inl (Or.inl ⟨LCtx.subset_fill_vars C sub hx, hwr⟩))
  | .orR l C, sub, ⟨_, hCL, _⟩, w, hw, hnw => by
      simp only [LCtx.fill, LTerm.vars, Finset.mem_union] at hw
      rcases hw with hwl | hwC
      · right; intro x hx
        simp only [LCtx.fill, LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl (Or.inl (Or.inr ⟨LCtx.subset_fill_vars C sub hx, hwl⟩))
      · rcases LCtx.fill_sub_module C hCL w hwC hnw with hA | hO
        · exact Or.inl fun x hx => (LCtx.edge_of_sub (.orR l .hole) (C.fill sub) x w).1 (hA x hx)
        · exact Or.inr fun x hx => (LCtx.edge_of_sub (.orR l .hole) (C.fill sub) x w).2 (hO x hx)

/-- Universal context-elimination identity: for any linear `s = C.fill sub` and any `sub'` with
`sub'.vars = sub.vars`, evaluating `C.fill sub'` at `Y` equals `s.evalSet (Y ∪ sub.vars)` when
`sub'.evalSet Y = true` and `s.evalSet (Y \ sub.vars)` when `sub'.evalSet Y = false`. -/
theorem LCtx.evalSet_fill_replace : ∀ (C : LCtx) {sub sub' : LTerm},
    (C.fill sub).IsLinear → sub'.vars = sub.vars → ∀ Y : Finset Nat,
      (C.fill sub').evalSet Y =
        if sub'.evalSet Y then (C.fill sub).evalSet (Y ∪ sub.vars)
        else (C.fill sub).evalSet (Y \ sub.vars)
  | .hole, sub, sub', _, _, Y => by
      have ht : sub.evalSet (Y ∪ sub.vars) = true :=
        LTerm.evalSet_of_vars_subset Finset.subset_union_right
      have hf : sub.evalSet (Y \ sub.vars) = false := by
        have h1 : sub.evalSet (Y \ sub.vars) = sub.evalSet ∅ := by
          rw [← LTerm.evalSet_inter_vars, ← LTerm.evalSet_inter_vars]
          congr 1; ext x; simp
        rw [h1]
        have h0 : ∀ t : LTerm, t.evalSet ∅ = false := by
          intro t; induction t with
          | var _ => simp [LTerm.evalSet_var]
          | and a b iha ihb => simp [LTerm.evalSet_and, iha, ihb]
          | or a b iha ihb => simp [LTerm.evalSet_or, iha, ihb]
        exact h0 sub
      cases h : sub'.evalSet Y <;> simp [LCtx.fill, ht, hf, h]
  | .andL C r, sub, sub', ⟨hCL, _, hdisj⟩, hv, Y => by
      have ih := LCtx.evalSet_fill_replace C hCL hv Y
      have hd : Disjoint sub.vars r.vars := hdisj.mono_left (LCtx.subset_fill_vars C sub)
      have hrU : r.evalSet (Y ∪ sub.vars) = r.evalSet Y := by
        rw [← LTerm.evalSet_inter_vars r (Y ∪ sub.vars), ← LTerm.evalSet_inter_vars r Y]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hx⟩ => ⟨h.resolve_right (Finset.disjoint_right.mp hd hx), hx⟩,
               fun ⟨h, hx⟩ => ⟨Or.inl h, hx⟩⟩
      have hrS : r.evalSet (Y \ sub.vars) = r.evalSet Y := by
        rw [← LTerm.evalSet_inter_vars r (Y \ sub.vars), ← LTerm.evalSet_inter_vars r Y]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨h, _⟩, hx⟩ => ⟨h, hx⟩,
               fun ⟨h, hx⟩ => ⟨⟨h, Finset.disjoint_right.mp hd hx⟩, hx⟩⟩
      cases h : sub'.evalSet Y <;> simp [LCtx.fill, LTerm.evalSet_and, ih, h, hrU, hrS]
  | .andR l C, sub, sub', ⟨_, hCL, hdisj⟩, hv, Y => by
      have ih := LCtx.evalSet_fill_replace C hCL hv Y
      have hd : Disjoint l.vars sub.vars := hdisj.mono_right (LCtx.subset_fill_vars C sub)
      have hlU : l.evalSet (Y ∪ sub.vars) = l.evalSet Y := by
        rw [← LTerm.evalSet_inter_vars l (Y ∪ sub.vars), ← LTerm.evalSet_inter_vars l Y]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hx⟩ => ⟨h.resolve_right (Finset.disjoint_left.mp hd hx), hx⟩,
               fun ⟨h, hx⟩ => ⟨Or.inl h, hx⟩⟩
      have hlS : l.evalSet (Y \ sub.vars) = l.evalSet Y := by
        rw [← LTerm.evalSet_inter_vars l (Y \ sub.vars), ← LTerm.evalSet_inter_vars l Y]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨h, _⟩, hx⟩ => ⟨h, hx⟩,
               fun ⟨h, hx⟩ => ⟨⟨h, Finset.disjoint_left.mp hd hx⟩, hx⟩⟩
      cases h : sub'.evalSet Y <;> simp [LCtx.fill, LTerm.evalSet_and, ih, h, hlU, hlS]
  | .orL C r, sub, sub', ⟨hCL, _, hdisj⟩, hv, Y => by
      have ih := LCtx.evalSet_fill_replace C hCL hv Y
      have hd : Disjoint sub.vars r.vars := hdisj.mono_left (LCtx.subset_fill_vars C sub)
      have hrU : r.evalSet (Y ∪ sub.vars) = r.evalSet Y := by
        rw [← LTerm.evalSet_inter_vars r (Y ∪ sub.vars), ← LTerm.evalSet_inter_vars r Y]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hx⟩ => ⟨h.resolve_right (Finset.disjoint_right.mp hd hx), hx⟩,
               fun ⟨h, hx⟩ => ⟨Or.inl h, hx⟩⟩
      have hrS : r.evalSet (Y \ sub.vars) = r.evalSet Y := by
        rw [← LTerm.evalSet_inter_vars r (Y \ sub.vars), ← LTerm.evalSet_inter_vars r Y]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨h, _⟩, hx⟩ => ⟨h, hx⟩,
               fun ⟨h, hx⟩ => ⟨⟨h, Finset.disjoint_right.mp hd hx⟩, hx⟩⟩
      cases h : sub'.evalSet Y <;> simp [LCtx.fill, LTerm.evalSet_or, ih, h, hrU, hrS]
  | .orR l C, sub, sub', ⟨_, hCL, hdisj⟩, hv, Y => by
      have ih := LCtx.evalSet_fill_replace C hCL hv Y
      have hd : Disjoint l.vars sub.vars := hdisj.mono_right (LCtx.subset_fill_vars C sub)
      have hlU : l.evalSet (Y ∪ sub.vars) = l.evalSet Y := by
        rw [← LTerm.evalSet_inter_vars l (Y ∪ sub.vars), ← LTerm.evalSet_inter_vars l Y]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hx⟩ => ⟨h.resolve_right (Finset.disjoint_left.mp hd hx), hx⟩,
               fun ⟨h, hx⟩ => ⟨Or.inl h, hx⟩⟩
      have hlS : l.evalSet (Y \ sub.vars) = l.evalSet Y := by
        rw [← LTerm.evalSet_inter_vars l (Y \ sub.vars), ← LTerm.evalSet_inter_vars l Y]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨h, _⟩, hx⟩ => ⟨h, hx⟩,
               fun ⟨h, hx⟩ => ⟨⟨h, Finset.disjoint_left.mp hd hx⟩, hx⟩⟩
      cases h : sub'.evalSet Y <;> simp [LCtx.fill, LTerm.evalSet_or, ih, h, hlU, hlS]

/-! ### Medial Rewriting Modulo `AC`, `MedialCI`, and `0`-BB Proofs of `Prop. 7.4`–`Cor. 7.7` -/

/-- A single constant-free binary `medial` step modulo `AC`:
`s =_{AC} C[(a ∧ b) ∨ (c ∧ d)] →_m C[(a ∨ c) ∧ (b ∨ d)] =_{AC} t`. -/
inductive MedialStepAC : LTerm → LTerm → Prop where
  | mk (C : LCtx) (a b c d s t : LTerm) :
      ACEq s (C.fill (.or (.and a b) (.and c d))) →
      ACEq (C.fill (.and (.or a c) (.or b d))) t →
      MedialStepAC s t

/-- Multi-step derivation in `medial` modulo `AC` (`s →*_m t`). -/
inductive MedialDerivAC : LTerm → LTerm → Prop where
  | ofAC {s t : LTerm} : ACEq s t → MedialDerivAC s t
  | step {s u t : LTerm} : MedialStepAC s u → MedialDerivAC u t → MedialDerivAC s t

/-- Reflexivity of `MedialDerivAC`. -/
theorem MedialDerivAC.refl (s : LTerm) : MedialDerivAC s s := .ofAC (.refl s)

/-- Single `MedialStepAC` yields a `MedialDerivAC`. -/
theorem MedialDerivAC.ofStep {s t : LTerm} (h : MedialStepAC s t) : MedialDerivAC s t :=
  .step h (.refl t)

/-- Prepending `ACEq` to `MedialStepAC`. -/
theorem MedialStepAC.ofAC_left {s s' t : LTerm} (h1 : ACEq s s') (h2 : MedialStepAC s' t) :
    MedialStepAC s t := by
  cases h2 with
  | mk C a b c d _ _ hl hr => exact .mk C a b c d s t (.trans h1 hl) hr

/-- Appending `ACEq` to `MedialStepAC`. -/
theorem MedialStepAC.ofAC_right {s t t' : LTerm} (h1 : MedialStepAC s t) (h2 : ACEq t t') :
    MedialStepAC s t' := by
  cases h1 with
  | mk C a b c d _ _ hl hr => exact .mk C a b c d s t' hl (.trans hr h2)

/-- Transitivity of `MedialDerivAC`. -/
theorem MedialDerivAC.trans {s u t : LTerm} (h1 : MedialDerivAC s u) (h2 : MedialDerivAC u t) :
    MedialDerivAC s t := by
  induction h1 with
  | ofAC hac =>
      cases h2 with
      | ofAC hac' => exact .ofAC (.trans hac hac')
      | step hs hd => exact .step (hs.ofAC_left hac) hd
  | step hs _ ih => exact .step hs (ih h2)

/-- Context closure of `MedialStepAC`. -/
theorem MedialStepAC.inCtx (D : LCtx) {s t : LTerm} (h : MedialStepAC s t) :
    MedialStepAC (D.fill s) (D.fill t) := by
  cases h with
  | mk C a b c d _ _ hl hr =>
      exact .mk (D.comp C) a b c d (D.fill s) (D.fill t)
        (by rw [LCtx.fill_comp]; exact hl.inCtx D)
        (by rw [LCtx.fill_comp]; exact hr.inCtx D)

/-- Context closure of `MedialDerivAC`. -/
theorem MedialDerivAC.inCtx (D : LCtx) {s t : LTerm} (h : MedialDerivAC s t) :
    MedialDerivAC (D.fill s) (D.fill t) := by
  induction h with
  | ofAC hac => exact .ofAC (hac.inCtx D)
  | step hs _ ih => exact .step (hs.inCtx D) ih

/-- Congruence of `MedialDerivAC` under `LTerm.and`. -/
theorem MedialDerivAC.andCong {s₁ t₁ s₂ t₂ : LTerm}
    (h1 : MedialDerivAC s₁ t₁) (h2 : MedialDerivAC s₂ t₂) :
    MedialDerivAC (.and s₁ s₂) (.and t₁ t₂) :=
  (h1.inCtx (.andL .hole s₂)).trans (h2.inCtx (.andR t₁ .hole))

/-- Congruence of `MedialDerivAC` under `LTerm.or`. -/
theorem MedialDerivAC.orCong {s₁ t₁ s₂ t₂ : LTerm}
    (h1 : MedialDerivAC s₁ t₁) (h2 : MedialDerivAC s₂ t₂) :
    MedialDerivAC (.or s₁ s₂) (.or t₁ t₂) :=
  (h1.inCtx (.orL .hole s₂)).trans (h2.inCtx (.orR t₁ .hole))

/-- Every `MedialStepAC` preserves `vars`, `IsLinear`, `andEdge`, is semantically sound (`FnLe`),
strictly increases `numOr` by `1`, and embeds into a `CoSDeriv .ks`. -/
theorem MedialStepAC.props {s t : LTerm} (h : MedialStepAC s t) :
    s.vars = t.vars ∧
    (s.IsLinear → t.IsLinear) ∧
    (∀ Y, s.evalSet Y = true → t.evalSet Y = true) ∧
    (∀ x y, s.andEdge x y → t.andEdge x y) ∧
    t.numOr = s.numOr + 1 ∧
    Nonempty (CoSDeriv .ks s.toKSForm t.toKSForm) := by
  cases h with
  | mk C a b c d _ _ hl hr =>
      have hv_sub : (LTerm.or (.and a b) (.and c d)).vars =
          (LTerm.and (.or a c) (.or b d)).vars := by
        ext x; simp only [LTerm.vars, Finset.mem_union]; tauto
      have hfv := (LCtx.fill_replace_vars_linear C hv_sub).1
      have hv : s.vars = t.vars := hl.vars_eq.trans (hfv.trans hr.vars_eq)
      refine ⟨hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro hsL
        have h1 : (C.fill (.or (.and a b) (.and c d))).IsLinear := (hl.isLinear_iff).mp hsL
        have hsubL : (LTerm.or (.and a b) (.and c d)).IsLinear := LCtx.isLinear_of_fill C h1
        rcases hsubL with ⟨⟨haL, hbL, hdab⟩, ⟨hcL, hdL, hdcd⟩, hd_lr⟩
        simp only [LTerm.vars, Finset.disjoint_union_left, Finset.disjoint_union_right] at hd_lr
        have hsubR : (LTerm.and (.or a c) (.or b d)).IsLinear :=
          ⟨⟨haL, hcL, hd_lr.1.1⟩, ⟨hbL, hdL, hd_lr.2.2⟩,
            by simp only [LTerm.vars, Finset.disjoint_union_left, Finset.disjoint_union_right]
               exact ⟨⟨hdab, hd_lr.1.2.symm⟩, ⟨hd_lr.2.1, hdcd⟩⟩⟩
        exact (hr.isLinear_iff).mp ((LCtx.fill_replace_vars_linear C hv_sub).2 h1 hsubR)
      · intro Y hsY
        rw [← hr.evalSet_eq]
        refine LCtx.evalSet_fill_mono C (fun hsub => ?_) (hl.evalSet_eq Y ▸ hsY)
        simp only [LTerm.evalSet_or, LTerm.evalSet_and, Bool.or_eq_true, Bool.and_eq_true] at hsub ⊢
        tauto
      · intro x y hxy
        rw [← LTerm.andEdge_of_acEq hr]
        refine LCtx.andEdge_fill_mono C hv_sub (fun u v huv => ?_) x y
          ((LTerm.andEdge_of_acEq hl x y).mp hxy)
        simp only [LTerm.andEdge, LTerm.andEdgeB, LTerm.vars, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, Finset.mem_union] at huv ⊢
        tauto
      · have hno := LCtx.fill_numOr_add C (.or (.and a b) (.and c d)) (.and (.or a c) (.or b d))
        have h1 : (LTerm.or (.and a b) (.and c d)).numOr = a.numOr + b.numOr + c.numOr + d.numOr + 1 := by
          simp [LTerm.numOr]; omega
        have h2 : (LTerm.and (.or a c) (.or b d)).numOr = a.numOr + b.numOr + c.numOr + d.numOr + 2 := by
          simp [LTerm.numOr]; omega
        have hnl := hl.numOr_eq
        have hnr := hr.numOr_eq
        omega
      · obtain ⟨d1⟩ := hl.toCoSDeriv_nonempty
        obtain ⟨d2⟩ := hr.toCoSDeriv_nonempty
        have dm : CoSDeriv .ks
            (C.fill (.or (.and a b) (.and c d))).toKSForm
            (C.fill (.and (.or a c) (.or b d))).toKSForm := by
          rw [LCtx.fill_toKSForm, LCtx.fill_toKSForm]
          exact CoSDeriv.inCtx C.toKSCtx (ksStep (.medial a.toKSForm b.toKSForm c.toKSForm d.toKSForm) rfl)
        exact ⟨(d1.trans dm).trans d2⟩

/-- Aggregate properties of `MedialDerivAC` (vars, linearity, soundness, `∧`-edge preservation,
monotonicity of `numOr`, strict `numOr` increase under `FnLt`, and `CoSDeriv .ks` embedding). -/
theorem MedialDerivAC.props {s t : LTerm} (h : MedialDerivAC s t) :
    s.vars = t.vars ∧
    (s.IsLinear → t.IsLinear) ∧
    FnLe s.vars s.evalSet t.evalSet ∧
    (∀ x y, s.andEdge x y → t.andEdge x y) ∧
    s.numOr ≤ t.numOr ∧
    (FnLt s.vars s.evalSet t.evalSet → s.numOr < t.numOr) ∧
    Nonempty (CoSDeriv .ks s.toKSForm t.toKSForm) := by
  induction h with
  | ofAC hac =>
      refine ⟨hac.vars_eq, (hac.isLinear_iff).mp, fun Y _ hY => hac.evalSet_eq Y ▸ hY,
        fun x y hxy => (LTerm.andEdge_of_acEq hac x y).mp hxy,
        Nat.le_of_eq hac.numOr_eq, fun ⟨_, Y, _, hs0, ht1⟩ => ?_, hac.toCoSDeriv_nonempty⟩
      rw [← hac.evalSet_eq Y, hs0] at ht1; cases ht1
  | step hs _ ih =>
      have ⟨hv1, hl1, hev1, he1, hno1, ⟨d1⟩⟩ := hs.props
      have ⟨hv2, hl2, hev2, he2, hno2, _, ⟨d2⟩⟩ := ih
      refine ⟨hv1.trans hv2, fun hL => hl2 (hl1 hL),
        fun Y hY h1 => hev2 Y (hv1 ▸ hY) (hev1 Y h1),
        fun x y hxy => he2 x y (he1 x y hxy),
        by omega, fun _ => by omega, ⟨d1.trans d2⟩⟩

/-- `AC`-equivalence preserves `∨`-edges of the relation web. -/
theorem LTerm.orEdge_of_acEq {s t : LTerm} (h : ACEq s t) (x y : Nat) :
    s.orEdge x y ↔ t.orEdge x y := by
  rw [← LTerm.andEdge_dualOp, ← LTerm.andEdge_dualOp]
  exact LTerm.andEdge_of_acEq h.dualOp x y

/-- **DS16 Definition 7.3:** The medial relation-web criterion `MedialCI s t` (`s CI t`). -/
def MedialCI (s t : LTerm) : Prop :=
  (∀ x y, s.andEdge x y → t.andEdge x y) ∧
  (∀ x y, s.orEdge x y → t.andEdge x y →
    ∃ w z, s.andEdge x z ∧ s.andEdge y w ∧ s.orEdge x w ∧ s.orEdge y z ∧ s.orEdge w z ∧
           t.andEdge x z ∧ t.andEdge y w ∧ t.andEdge w z ∧ t.orEdge x w ∧ t.orEdge y z)

/-- Helper: `MedialCI` is invariant under `ACEq` on both arguments. -/
theorem MedialCI.ofAC {s s' t t' : LTerm} (hs : ACEq s s') (ht : ACEq t t')
    (hci : MedialCI s t) : MedialCI s' t' := by
  refine ⟨fun x y h => (LTerm.andEdge_of_acEq ht x y).mp (hci.1 x y ((LTerm.andEdge_of_acEq hs x y).mpr h)),
    fun x y ho ha => ?_⟩
  have h1 := hci.2 x y ((LTerm.orEdge_of_acEq hs x y).mpr ho) ((LTerm.andEdge_of_acEq ht x y).mpr ha)
  obtain ⟨w, z, a1, a2, o1, o2, o3, b1, b2, b3, p1, p2⟩ := h1
  exact ⟨w, z,
    (LTerm.andEdge_of_acEq hs _ _).mp a1, (LTerm.andEdge_of_acEq hs _ _).mp a2,
    (LTerm.orEdge_of_acEq hs _ _).mp o1, (LTerm.orEdge_of_acEq hs _ _).mp o2,
    (LTerm.orEdge_of_acEq hs _ _).mp o3,
    (LTerm.andEdge_of_acEq ht _ _).mp b1, (LTerm.andEdge_of_acEq ht _ _).mp b2,
    (LTerm.andEdge_of_acEq ht _ _).mp b3,
    (LTerm.orEdge_of_acEq ht _ _).mp p1, (LTerm.orEdge_of_acEq ht _ _).mp p2⟩

/-- Helper: `orEdge` of `restrictOpt` agrees with `t.orEdge` on `U`. -/
private theorem orEdge_restrictOpt {U : Finset Nat} {t r : LTerm} (ht : t.IsLinear)
    (hr : t.restrictOpt U = some r) {x y : Nat} (hx : x ∈ r.vars) (hy : y ∈ r.vars) :
    r.orEdge x y ↔ t.orEdge x y := by
  have hrL := LTerm.restrictOpt_isLinear ht hr
  have hv := LTerm.restrictOpt_vars hr
  have hx' : x ∈ t.vars ∧ x ∈ U := Finset.mem_inter.mp (hv ▸ hx)
  have hy' : y ∈ t.vars ∧ y ∈ U := Finset.mem_inter.mp (hv ▸ hy)
  by_cases hxy : x = y
  · subst hxy; exact ⟨fun h => (LTerm.orEdge_irrefl hrL x h).elim, fun h => (LTerm.orEdge_irrefl ht x h).elim⟩
  · rw [LTerm.orEdge_iff_not_andEdge hrL hx hy hxy,
        LTerm.orEdge_iff_not_andEdge ht hx'.1 hy'.1 hxy,
        LTerm.andEdge_restrictOpt hr hx'.2 hy'.2]

/-- **DS16 Proposition 7.4 (Forward `0`-BB Elimination of `[Str07a]`):**
For any linear terms `s, t` with `s.vars = t.vars`, `MedialCI s t` implies `MedialDerivAC s t`
via direct `4`-case strong induction on `|s.vars|` (zero external citations). -/
theorem ds16_prop7_4_of_ci : ∀ (n : Nat) (s t : LTerm),
    s.vars.card ≤ n → s.IsLinear → t.IsLinear → s.vars = t.vars →
    MedialCI s t → MedialDerivAC s t := by
  intro n
  induction n with
  | zero =>
      intro s _ hcard
      have := s.vars_card_pos; omega
  | succ n ih =>
      intro s t hcard hsL htL hvars hci
      by_cases h1 : s.vars.card ≤ 1
      · -- Base case: both `s` and `t` are single variables with the same variable
        cases s with
        | var v =>
            cases t with
            | var w =>
                have : v = w := Finset.singleton_injective hvars
                subst this; exact .refl (.var v)
            | and t₁ t₂ =>
                exfalso
                have hc : (LTerm.and t₁ t₂).vars.card = t₁.vars.card + t₂.vars.card :=
                  Finset.card_union_of_disjoint htL.2.2
                have hpos1 := t₁.vars_card_pos; have hpos2 := t₂.vars_card_pos
                rw [hvars] at h1; omega
            | or t₁ t₂ =>
                exfalso
                have hc : (LTerm.or t₁ t₂).vars.card = t₁.vars.card + t₂.vars.card :=
                  Finset.card_union_of_disjoint htL.2.2
                have hpos1 := t₁.vars_card_pos; have hpos2 := t₂.vars_card_pos
                rw [hvars] at h1; omega
        | and s₁ s₂ =>
            exfalso
            have hc : (LTerm.and s₁ s₂).vars.card = s₁.vars.card + s₂.vars.card :=
              Finset.card_union_of_disjoint hsL.2.2
            have := s₁.vars_card_pos; have := s₂.vars_card_pos; omega
        | or s₁ s₂ =>
            exfalso
            have hc : (LTerm.or s₁ s₂).vars.card = s₁.vars.card + s₂.vars.card :=
              Finset.card_union_of_disjoint hsL.2.2
            have := s₁.vars_card_pos; have := s₂.vars_card_pos; omega
      · -- Inductive cases (`s.vars.card ≥ 2`, so neither `s` nor `t` is `.var`)
        cases t with
        | var w =>
            exfalso; rw [hvars, LTerm.vars, Finset.card_singleton] at h1; omega
        | or t₁ t₂ =>
            -- Case 1: `t = t₁ ∨ t₂`. By `CI(1)`, no `s.andEdge` crosses `(t₁.vars, t₂.vars)`.
            rcases htL with ⟨ht₁L, ht₂L, hdt⟩
            have hne1 : (s.vars ∩ t₁.vars).Nonempty := by
              rw [hvars, LTerm.vars, Finset.union_inter_cancel_left]; exact t₁.vars_nonempty
            have hne2 : (s.vars ∩ t₂.vars).Nonempty := by
              rw [hvars, LTerm.vars, Finset.union_inter_cancel_right]; exact t₂.vars_nonempty
            have hno : ∀ x ∈ t₁.vars, ∀ y ∈ t₂.vars, ¬ s.andEdge x y := by
              intro x hx y hy hand
              have htand := hci.1 x y hand
              have htor : (LTerm.or t₁ t₂).orEdge x y := by
                simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                  decide_eq_true_eq]
                exact Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))
              have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdt hx (h ▸ hy)
              exact (LTerm.orEdge_iff_not_andEdge (t := .or t₁ t₂) ⟨ht₁L, ht₂L, hdt⟩
                (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy) hxy).mp htor htand
            have hsplit : ACEq s (.or (s.restrictTerm t₁.vars) (s.restrictTerm t₂.vars)) :=
              LTerm.acEq_or_of_no_andEdge hsL hdt (hvars ▸ Finset.Subset.refl _) hne1 hne2 hno
            have hr1 := LTerm.restrictOpt_eq_some_restrictTerm hne1
            have hr2 := LTerm.restrictOpt_eq_some_restrictTerm hne2
            have hv1 : (s.restrictTerm t₁.vars).vars = t₁.vars := by
              rw [LTerm.restrictOpt_vars hr1, hvars, LTerm.vars, Finset.union_inter_cancel_left]
            have hv2 : (s.restrictTerm t₂.vars).vars = t₂.vars := by
              rw [LTerm.restrictOpt_vars hr2, hvars, LTerm.vars, Finset.union_inter_cancel_right]
            have hl1 : (s.restrictTerm t₁.vars).IsLinear := LTerm.restrictOpt_isLinear hsL hr1
            have hl2 : (s.restrictTerm t₂.vars).IsLinear := LTerm.restrictOpt_isLinear hsL hr2
            have hcard_t : s.vars.card = t₁.vars.card + t₂.vars.card := by
              rw [hvars, LTerm.vars, Finset.card_union_of_disjoint hdt]
            have hlt1 : (s.restrictTerm t₁.vars).vars.card ≤ n := by
              rw [hv1]; have := t₂.vars_card_pos; omega
            have hlt2 : (s.restrictTerm t₂.vars).vars.card ≤ n := by
              rw [hv2]; have := t₁.vars_card_pos; omega
            have hci_side : ∀ (ti tj : LTerm) (r : LTerm),
                Disjoint ti.vars tj.vars →
                (∀ x y, (LTerm.or t₁ t₂).andEdge x y ↔ ti.andEdge x y ∨ tj.andEdge x y) →
                (∀ x y, x ∈ ti.vars → y ∈ ti.vars →
                  ((LTerm.or t₁ t₂).orEdge x y ↔ ti.orEdge x y)) →
                s.restrictOpt ti.vars = some r → r.vars = ti.vars → MedialCI r ti := by
              intro ti tj r hdj hta hto hr hrv
              refine ⟨fun x y hxy => ?_, fun x y ho ha => ?_⟩
              · have ⟨hx, hy⟩ := LTerm.andEdge_mem_vars hxy
                have hxa := hci.1 x y ((LTerm.andEdge_restrictOpt hr (hrv ▸ hx) (hrv ▸ hy)).mp hxy)
                rcases (hta x y).mp hxa with h | h
                · exact h
                · exact (Finset.disjoint_left.mp hdj (hrv ▸ hx) (LTerm.andEdge_mem_vars h).1).elim
              · have ⟨hx, hy⟩ := LTerm.orEdge_mem_vars ho
                have hso := (orEdge_restrictOpt hsL hr hx hy).mp ho
                have hta_xy : (LTerm.or t₁ t₂).andEdge x y := (hta x y).mpr (Or.inl ha)
                obtain ⟨w, z, a1, a2, o1, o2, o3, b1, b2, b3, p1, p2⟩ := hci.2 x y hso hta_xy
                have hz : z ∈ ti.vars := by
                  rcases (hta x z).mp b1 with h | h
                  · exact (LTerm.andEdge_mem_vars h).2
                  · exact (Finset.disjoint_left.mp hdj (hrv ▸ hx) (LTerm.andEdge_mem_vars h).1).elim
                have hw : w ∈ ti.vars := by
                  rcases (hta y w).mp b2 with h | h
                  · exact (LTerm.andEdge_mem_vars h).2
                  · exact (Finset.disjoint_left.mp hdj (hrv ▸ hy) (LTerm.andEdge_mem_vars h).1).elim
                have htb : ∀ u v, u ∈ ti.vars → v ∈ ti.vars →
                    (LTerm.or t₁ t₂).andEdge u v → ti.andEdge u v := fun u v hu _ huv => by
                  rcases (hta u v).mp huv with h | h
                  · exact h
                  · exact (Finset.disjoint_left.mp hdj hu (LTerm.andEdge_mem_vars h).1).elim
                exact ⟨w, z,
                  (LTerm.andEdge_restrictOpt hr (hrv ▸ hx) hz).mpr a1,
                  (LTerm.andEdge_restrictOpt hr (hrv ▸ hy) hw).mpr a2,
                  (orEdge_restrictOpt hsL hr hx (hrv.symm ▸ hw)).mpr o1,
                  (orEdge_restrictOpt hsL hr hy (hrv.symm ▸ hz)).mpr o2,
                  (orEdge_restrictOpt hsL hr (hrv.symm ▸ hw) (hrv.symm ▸ hz)).mpr o3,
                  htb x z (hrv ▸ hx) hz b1, htb y w (hrv ▸ hy) hw b2, htb w z hw hz b3,
                  (hto x w (hrv ▸ hx) hw).mp p1, (hto y z (hrv ▸ hy) hz).mp p2⟩
            have hci1 : MedialCI (s.restrictTerm t₁.vars) t₁ :=
              hci_side t₁ t₂ _ hdt (fun x y => by simp [LTerm.andEdge, LTerm.andEdgeB])
                (fun x y hx hy => by
                  have hx2 := Finset.disjoint_left.mp hdt hx
                  have hy2 := Finset.disjoint_left.mp hdt hy
                  have hnt2 : ¬ t₂.orEdge x y := fun h => hx2 (LTerm.orEdge_mem_vars h).1
                  simp [LTerm.orEdge, LTerm.orEdgeB, hx2, hy2,
                    show t₂.orEdgeB x y = false by
                      cases h : t₂.orEdgeB x y with | false => rfl | true => exact (hnt2 h).elim])
                hr1 hv1
            have hci2 : MedialCI (s.restrictTerm t₂.vars) t₂ :=
              hci_side t₂ t₁ _ hdt.symm
                (fun x y => by simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true]; exact or_comm)
                (fun x y hx hy => by
                  have hx1 := Finset.disjoint_right.mp hdt hx
                  have hy1 := Finset.disjoint_right.mp hdt hy
                  have hnt1 : ¬ t₁.orEdge x y := fun h => hx1 (LTerm.orEdge_mem_vars h).1
                  simp [LTerm.orEdge, LTerm.orEdgeB, hx1, hy1,
                    show t₁.orEdgeB x y = false by
                      cases h : t₁.orEdgeB x y with | false => rfl | true => exact (hnt1 h).elim])
                hr2 hv2
            exact (MedialDerivAC.ofAC hsplit).trans
              ((ih _ _ hlt1 hl1 ht₁L hv1 hci1).orCong (ih _ _ hlt2 hl2 ht₂L hv2 hci2))
        | and t₁ t₂ =>
            cases s with
            | var v =>
                exfalso; rw [LTerm.vars, Finset.card_singleton] at h1; omega
            | and s₁ s₂ =>
                -- Case 2: `s = s₁ ∧ s₂`, `t = t₁ ∧ t₂`. By `CI(1)`, no `t.orEdge` crosses `(s₁, s₂)`.
                rcases hsL with ⟨hs₁L, hs₂L, hds⟩
                have hne1 : ((LTerm.and t₁ t₂).vars ∩ s₁.vars).Nonempty := by
                  rw [← hvars, LTerm.vars, Finset.union_inter_cancel_left]; exact s₁.vars_nonempty
                have hne2 : ((LTerm.and t₁ t₂).vars ∩ s₂.vars).Nonempty := by
                  rw [← hvars, LTerm.vars, Finset.union_inter_cancel_right]; exact s₂.vars_nonempty
                have hno : ∀ x ∈ s₁.vars, ∀ y ∈ s₂.vars, ¬ (LTerm.and t₁ t₂).orEdge x y := by
                  intro x hx y hy htor
                  have hsand : (LTerm.and s₁ s₂).andEdge x y := by
                    simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                      decide_eq_true_eq]
                    exact Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))
                  have htand := hci.1 x y hsand
                  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hds hx (h ▸ hy)
                  exact (LTerm.orEdge_iff_not_andEdge htL
                    (hvars ▸ Finset.mem_union_left _ hx) (hvars ▸ Finset.mem_union_right _ hy) hxy).mp
                    htor htand
                have hsplit : ACEq (.and t₁ t₂)
                    (.and ((LTerm.and t₁ t₂).restrictTerm s₁.vars)
                          ((LTerm.and t₁ t₂).restrictTerm s₂.vars)) :=
                  LTerm.acEq_and_of_no_orEdge htL hds (hvars ▸ Finset.Subset.refl _) hne1 hne2 hno
                have hr1 := LTerm.restrictOpt_eq_some_restrictTerm hne1
                have hr2 := LTerm.restrictOpt_eq_some_restrictTerm hne2
                have hv1 : ((LTerm.and t₁ t₂).restrictTerm s₁.vars).vars = s₁.vars := by
                  rw [LTerm.restrictOpt_vars hr1, ← hvars, LTerm.vars, Finset.union_inter_cancel_left]
                have hv2 : ((LTerm.and t₁ t₂).restrictTerm s₂.vars).vars = s₂.vars := by
                  rw [LTerm.restrictOpt_vars hr2, ← hvars, LTerm.vars, Finset.union_inter_cancel_right]
                have hl1 := LTerm.restrictOpt_isLinear htL hr1
                have hl2 := LTerm.restrictOpt_isLinear htL hr2
                have hcard_s : (LTerm.and s₁ s₂).vars.card = s₁.vars.card + s₂.vars.card :=
                  Finset.card_union_of_disjoint hds
                have hlt1 : s₁.vars.card ≤ n := by have := s₂.vars_card_pos; omega
                have hlt2 : s₂.vars.card ≤ n := by have := s₁.vars_card_pos; omega
                have hci_side : ∀ (si sj : LTerm) (r : LTerm),
                    Disjoint si.vars sj.vars →
                    (∀ x y, (LTerm.and s₁ s₂).orEdge x y ↔ si.orEdge x y ∨ sj.orEdge x y) →
                    (∀ x y, x ∈ si.vars → y ∈ si.vars →
                      ((LTerm.and s₁ s₂).andEdge x y ↔ si.andEdge x y)) →
                    (LTerm.and t₁ t₂).restrictOpt si.vars = some r → r.vars = si.vars →
                    MedialCI si r := by
                  intro si sj r hdj hso hsa hr hrv
                  refine ⟨fun x y hxy => ?_, fun x y ho ha => ?_⟩
                  · have ⟨hx, hy⟩ := LTerm.andEdge_mem_vars hxy
                    exact (LTerm.andEdge_restrictOpt hr hx hy).mpr
                      (hci.1 x y ((hsa x y hx hy).mpr hxy))
                  · have ⟨hx, hy⟩ := LTerm.orEdge_mem_vars ho
                    have ha_t := (LTerm.andEdge_restrictOpt hr hx hy).mp ha
                    obtain ⟨w, z, a1, a2, o1, o2, o3, b1, b2, b3, p1, p2⟩ :=
                      hci.2 x y ((hso x y).mpr (Or.inl ho)) ha_t
                    have hw : w ∈ si.vars := by
                      rcases (hso x w).mp o1 with h | h
                      · exact (LTerm.orEdge_mem_vars h).2
                      · exact (Finset.disjoint_left.mp hdj hx (LTerm.orEdge_mem_vars h).1).elim
                    have hz : z ∈ si.vars := by
                      rcases (hso y z).mp o2 with h | h
                      · exact (LTerm.orEdge_mem_vars h).2
                      · exact (Finset.disjoint_left.mp hdj hy (LTerm.orEdge_mem_vars h).1).elim
                    have hso_in : ∀ u v, u ∈ si.vars → v ∈ si.vars →
                        (LTerm.and s₁ s₂).orEdge u v → si.orEdge u v := fun u v hu _ huv => by
                      rcases (hso u v).mp huv with h | h
                      · exact h
                      · exact (Finset.disjoint_left.mp hdj hu (LTerm.orEdge_mem_vars h).1).elim
                    exact ⟨w, z,
                      (hsa x z hx hz).mp a1, (hsa y w hy hw).mp a2,
                      hso_in x w hx hw o1, hso_in y z hy hz o2, hso_in w z hw hz o3,
                      (LTerm.andEdge_restrictOpt hr hx hz).mpr b1,
                      (LTerm.andEdge_restrictOpt hr hy hw).mpr b2,
                      (LTerm.andEdge_restrictOpt hr hw hz).mpr b3,
                      (orEdge_restrictOpt htL hr (hrv.symm ▸ hx) (hrv.symm ▸ hw)).mpr p1,
                      (orEdge_restrictOpt htL hr (hrv.symm ▸ hy) (hrv.symm ▸ hz)).mpr p2⟩
                have hci1 : MedialCI s₁ ((LTerm.and t₁ t₂).restrictTerm s₁.vars) :=
                  hci_side s₁ s₂ _ hds (fun x y => by simp [LTerm.orEdge, LTerm.orEdgeB])
                    (fun x y hx hy => by
                      have hx2 := Finset.disjoint_left.mp hds hx
                      have hy2 := Finset.disjoint_left.mp hds hy
                      have hns2 : ¬ s₂.andEdge x y := fun h => hx2 (LTerm.andEdge_mem_vars h).1
                      simp [LTerm.andEdge, LTerm.andEdgeB, hx2, hy2,
                        show s₂.andEdgeB x y = false by
                          cases h : s₂.andEdgeB x y with | false => rfl | true => exact (hns2 h).elim])
                    hr1 hv1
                have hci2 : MedialCI s₂ ((LTerm.and t₁ t₂).restrictTerm s₂.vars) :=
                  hci_side s₂ s₁ _ hds.symm
                    (fun x y => by simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true]; exact or_comm)
                    (fun x y hx hy => by
                      have hx1 := Finset.disjoint_right.mp hds hx
                      have hy1 := Finset.disjoint_right.mp hds hy
                      have hns1 : ¬ s₁.andEdge x y := fun h => hx1 (LTerm.andEdge_mem_vars h).1
                      simp [LTerm.andEdge, LTerm.andEdgeB, hx1, hy1,
                        show s₁.andEdgeB x y = false by
                          cases h : s₁.andEdgeB x y with | false => rfl | true => exact (hns1 h).elim])
                    hr2 hv2
                exact ((ih _ _ hlt1 hs₁L hl1 hv1.symm hci1).andCong
                  (ih _ _ hlt2 hs₂L hl2 hv2.symm hci2)).trans (.ofAC hsplit.symm)
            | or s₁ s₂ =>
                -- Case 3 (Crucial Medial Case): `s = s₁ ∨ s₂` and `t = t₁ ∧ t₂`!
                rcases hsL with ⟨hs₁L, hs₂L, hds⟩
                rcases htL with ⟨ht₁L, ht₂L, hdt⟩
                -- First show ALL FOUR intersections `s_a.vars ∩ t_b.vars` are nonempty!
                have hquad_ne : ∀ (sa sb ta tb : LTerm),
                    Disjoint sa.vars sb.vars → Disjoint ta.vars tb.vars →
                    sa.vars ∪ sb.vars = ta.vars ∪ tb.vars →
                    (∀ x ∈ sa.vars, ∀ y ∈ sb.vars, (LTerm.or s₁ s₂).orEdge x y) →
                    (∀ x ∈ ta.vars, ∀ y ∈ tb.vars, (LTerm.and t₁ t₂).andEdge x y) →
                    (∀ x y, (LTerm.or s₁ s₂).andEdge x y →
                      (x ∈ sa.vars ∧ y ∈ sa.vars) ∨ (x ∈ sb.vars ∧ y ∈ sb.vars)) →
                    (∀ x y, (LTerm.and t₁ t₂).orEdge x y →
                      (x ∈ ta.vars ∧ y ∈ ta.vars) ∨ (x ∈ tb.vars ∧ y ∈ tb.vars)) →
                    (sa.vars ∩ ta.vars).Nonempty := by
                  intro sa sb ta tb hd_s hd_t hvu hso hta hsand htor
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  have hd_sata : Disjoint sa.vars ta.vars := Finset.disjoint_iff_inter_eq_empty.mpr hemp
                  obtain ⟨x, hx⟩ := sa.vars_nonempty
                  obtain ⟨y, hy⟩ := ta.vars_nonempty
                  have hxtb : x ∈ tb.vars := by
                    have hmem : x ∈ ta.vars ∪ tb.vars := hvu ▸ Finset.mem_union_left _ hx
                    exact (Finset.mem_union.mp hmem).resolve_left (Finset.disjoint_left.mp hd_sata hx)
                  have hysb : y ∈ sb.vars := by
                    have hmem : y ∈ sa.vars ∪ sb.vars := hvu.symm ▸ Finset.mem_union_left _ hy
                    exact (Finset.mem_union.mp hmem).resolve_left (Finset.disjoint_right.mp hd_sata hy)
                  have hso_xy : (LTerm.or s₁ s₂).orEdge x y := hso x hx y hysb
                  have hta_xy : (LTerm.and t₁ t₂).andEdge x y := LTerm.andEdge_symm (hta y hy x hxtb)
                  obtain ⟨_, z, hxz_s, _, _, _, _, _, _, _, _, hyz_t⟩ := hci.2 x y hso_xy hta_xy
                  have hz_sa : z ∈ sa.vars := by
                    rcases hsand x z hxz_s with ⟨_, h⟩ | ⟨h, _⟩
                    · exact h
                    · exact (Finset.disjoint_left.mp hd_s hx h).elim
                  have hz_ta : z ∈ ta.vars := by
                    rcases htor y z hyz_t with ⟨_, h⟩ | ⟨h, _⟩
                    · exact h
                    · exact (Finset.disjoint_left.mp hd_t hy h).elim
                  exact Finset.disjoint_left.mp hd_sata hz_sa hz_ta
                have hsand_in : ∀ x y, (LTerm.or s₁ s₂).andEdge x y →
                    (x ∈ s₁.vars ∧ y ∈ s₁.vars) ∨ (x ∈ s₂.vars ∧ y ∈ s₂.vars) := by
                  intro x y h
                  simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h
                  exact h.imp LTerm.andEdge_mem_vars LTerm.andEdge_mem_vars
                have htor_in : ∀ x y, (LTerm.and t₁ t₂).orEdge x y →
                    (x ∈ t₁.vars ∧ y ∈ t₁.vars) ∨ (x ∈ t₂.vars ∧ y ∈ t₂.vars) := by
                  intro x y h
                  simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true] at h
                  exact h.imp LTerm.orEdge_mem_vars LTerm.orEdge_mem_vars
                have hso12 : ∀ x ∈ s₁.vars, ∀ y ∈ s₂.vars, (LTerm.or s₁ s₂).orEdge x y :=
                  fun x hx y hy => by
                    simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                      decide_eq_true_eq]; exact Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))
                have hta12 : ∀ x ∈ t₁.vars, ∀ y ∈ t₂.vars, (LTerm.and t₁ t₂).andEdge x y :=
                  fun x hx y hy => by
                    simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                      decide_eq_true_eq]; exact Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))
                have hvars_u : s₁.vars ∪ s₂.vars = t₁.vars ∪ t₂.vars := hvars
                have hne11 : (s₁.vars ∩ t₁.vars).Nonempty :=
                  hquad_ne s₁ s₂ t₁ t₂ hds hdt hvars_u hso12 hta12 hsand_in htor_in
                have hne12 : (s₁.vars ∩ t₂.vars).Nonempty :=
                  hquad_ne s₁ s₂ t₂ t₁ hds hdt.symm (by rw [hvars_u, Finset.union_comm]) hso12
                    (fun x hx y hy => LTerm.andEdge_symm (hta12 y hy x hx)) hsand_in
                    (fun x y h => (htor_in x y h).symm)
                have hne21 : (s₂.vars ∩ t₁.vars).Nonempty :=
                  hquad_ne s₂ s₁ t₁ t₂ hds.symm hdt (by rw [Finset.union_comm, hvars_u])
                    (fun x hx y hy => LTerm.orEdge_symm (hso12 y hy x hx)) hta12
                    (fun x y h => (hsand_in x y h).symm) htor_in
                have hne22 : (s₂.vars ∩ t₂.vars).Nonempty :=
                  hquad_ne s₂ s₁ t₂ t₁ hds.symm hdt.symm
                    (by rw [Finset.union_comm, hvars_u, Finset.union_comm])
                    (fun x hx y hy => LTerm.orEdge_symm (hso12 y hy x hx))
                    (fun x hx y hy => LTerm.andEdge_symm (hta12 y hy x hx))
                    (fun x y h => (hsand_in x y h).symm)
                    (fun x y h => (htor_in x y h).symm)
                let s11 := s₁.restrictTerm t₁.vars
                let s12 := s₁.restrictTerm t₂.vars
                let s21 := s₂.restrictTerm t₁.vars
                let s22 := s₂.restrictTerm t₂.vars
                have hr11 := LTerm.restrictOpt_eq_some_restrictTerm hne11
                have hr12 := LTerm.restrictOpt_eq_some_restrictTerm hne12
                have hr21 := LTerm.restrictOpt_eq_some_restrictTerm hne21
                have hr22 := LTerm.restrictOpt_eq_some_restrictTerm hne22
                have hv11 : s11.vars = s₁.vars ∩ t₁.vars := LTerm.restrictOpt_vars hr11
                have hv12 : s12.vars = s₁.vars ∩ t₂.vars := LTerm.restrictOpt_vars hr12
                have hv21 : s21.vars = s₂.vars ∩ t₁.vars := LTerm.restrictOpt_vars hr21
                have hv22 : s22.vars = s₂.vars ∩ t₂.vars := LTerm.restrictOpt_vars hr22
                have hl11 := LTerm.restrictOpt_isLinear hs₁L hr11
                have hl12 := LTerm.restrictOpt_isLinear hs₁L hr12
                have hl21 := LTerm.restrictOpt_isLinear hs₂L hr21
                have hl22 := LTerm.restrictOpt_isLinear hs₂L hr22
                have hsub_s1 : s₁.vars ⊆ t₁.vars ∪ t₂.vars := hvars_u ▸ Finset.subset_union_left
                have hsub_s2 : s₂.vars ⊆ t₁.vars ∪ t₂.vars := hvars_u ▸ Finset.subset_union_right
                have hsub_t1 : t₁.vars ⊆ s₁.vars ∪ s₂.vars := hvars_u.symm ▸ Finset.subset_union_left
                have hsub_t2 : t₂.vars ⊆ s₁.vars ∪ s₂.vars := hvars_u.symm ▸ Finset.subset_union_right
                have hvs1 : s₁.vars = (LTerm.and s11 s12).vars := by
                  rw [LTerm.vars, hv11, hv12, ← Finset.inter_union_distrib_left]
                  exact (Finset.inter_eq_left.mpr hsub_s1).symm
                have hvs2 : s₂.vars = (LTerm.and s21 s22).vars := by
                  rw [LTerm.vars, hv21, hv22, ← Finset.inter_union_distrib_left]
                  exact (Finset.inter_eq_left.mpr hsub_s2).symm
                have hvt1 : (LTerm.or s11 s21).vars = t₁.vars := by
                  rw [LTerm.vars, hv11, hv21, ← Finset.union_inter_distrib_right]
                  exact Finset.inter_eq_right.mpr hsub_t1
                have hvt2 : (LTerm.or s12 s22).vars = t₂.vars := by
                  rw [LTerm.vars, hv12, hv22, ← Finset.union_inter_distrib_right]
                  exact Finset.inter_eq_right.mpr hsub_t2
                have hL_s1' : (LTerm.and s11 s12).IsLinear :=
                  ⟨hl11, hl12, hv11 ▸ hv12 ▸ hdt.mono Finset.inter_subset_right Finset.inter_subset_right⟩
                have hL_s2' : (LTerm.and s21 s22).IsLinear :=
                  ⟨hl21, hl22, hv21 ▸ hv22 ▸ hdt.mono Finset.inter_subset_right Finset.inter_subset_right⟩
                have hL_t1' : (LTerm.or s11 s21).IsLinear :=
                  ⟨hl11, hl21, hv11 ▸ hv21 ▸ hds.mono Finset.inter_subset_left Finset.inter_subset_left⟩
                have hL_t2' : (LTerm.or s12 s22).IsLinear :=
                  ⟨hl12, hl22, hv12 ▸ hv22 ▸ hds.mono Finset.inter_subset_left Finset.inter_subset_left⟩
                -- Helper proving `MedialCI sa (sa|_{t₁} ∧ sa|_{t₂})` for `sa ∈ {s₁, s₂}`
                have hci_s_half : ∀ (sa sb r1 r2 : LTerm),
                    sa.IsLinear → Disjoint sa.vars sb.vars →
                    sa.vars ⊆ t₁.vars ∪ t₂.vars →
                    sa.restrictOpt t₁.vars = some r1 → sa.restrictOpt t₂.vars = some r2 →
                    (∀ x y, sa.andEdge x y → (LTerm.or s₁ s₂).andEdge x y) →
                    (∀ x y, sa.orEdge x y → (LTerm.or s₁ s₂).orEdge x y) →
                    (∀ x y, x ∈ sa.vars → (LTerm.or s₁ s₂).andEdge x y → y ∈ sa.vars ∧ sa.andEdge x y) →
                    (∀ x y, x ∈ sa.vars → y ∈ sa.vars → (LTerm.or s₁ s₂).orEdge x y → sa.orEdge x y) →
                    MedialCI sa (.and r1 r2) := by
                  intro sa _ r1 r2 hsaL _ hsub hr1' hr2' ha_up ho_up ha_dn ho_dn
                  have hv1' := LTerm.restrictOpt_vars hr1'
                  have hv2' := LTerm.restrictOpt_vars hr2'
                  have hr1L := LTerm.restrictOpt_isLinear hsaL hr1'
                  have hr2L := LTerm.restrictOpt_isLinear hsaL hr2'
                  have hdr : Disjoint r1.vars r2.vars :=
                    hv1' ▸ hv2' ▸ hdt.mono Finset.inter_subset_right Finset.inter_subset_right
                  have hand_rr : ∀ u v, u ∈ sa.vars → v ∈ sa.vars →
                      ((LTerm.and r1 r2).andEdge u v ↔
                        (u ∈ t₁.vars ∧ v ∈ t₁.vars ∧ sa.andEdge u v) ∨
                        (u ∈ t₂.vars ∧ v ∈ t₂.vars ∧ sa.andEdge u v) ∨
                        (u ∈ t₁.vars ∧ v ∈ t₂.vars) ∨ (u ∈ t₂.vars ∧ v ∈ t₁.vars)) := by
                    intro u v hu hv
                    simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                      decide_eq_true_eq, hv1', hv2', Finset.mem_inter, hu, hv, true_and]
                    constructor
                    · rintro (((h | h) | h) | h)
                      · exact Or.inr (Or.inr (Or.inl h))
                      · exact Or.inr (Or.inr (Or.inr h))
                      · have ⟨hu1, hv1⟩ := LTerm.andEdge_mem_vars h
                        have hu1' := (Finset.mem_inter.mp (hv1' ▸ hu1)).2
                        have hv1' := (Finset.mem_inter.mp (hv1' ▸ hv1)).2
                        exact Or.inl ⟨hu1', hv1', (LTerm.andEdge_restrictOpt hr1' hu1' hv1').mp h⟩
                      · have ⟨hu2, hv2⟩ := LTerm.andEdge_mem_vars h
                        have hu2' := (Finset.mem_inter.mp (hv2' ▸ hu2)).2
                        have hv2' := (Finset.mem_inter.mp (hv2' ▸ hv2)).2
                        exact Or.inr (Or.inl ⟨hu2', hv2', (LTerm.andEdge_restrictOpt hr2' hu2' hv2').mp h⟩)
                    · rintro (⟨hu1, hv1, h⟩ | ⟨hu2, hv2, h⟩ | h | h)
                      · exact Or.inl (Or.inr ((LTerm.andEdge_restrictOpt hr1' hu1 hv1).mpr h))
                      · exact Or.inr ((LTerm.andEdge_restrictOpt hr2' hu2 hv2).mpr h)
                      · exact Or.inl (Or.inl (Or.inl h))
                      · exact Or.inl (Or.inl (Or.inr h))
                  have hor_rr : ∀ u v, u ∈ sa.vars → v ∈ sa.vars →
                      ((LTerm.and r1 r2).orEdge u v ↔
                        (u ∈ t₁.vars ∧ v ∈ t₁.vars ∧ sa.orEdge u v) ∨
                        (u ∈ t₂.vars ∧ v ∈ t₂.vars ∧ sa.orEdge u v)) := by
                    intro u v hu hv
                    simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true]
                    constructor
                    · rintro (h | h)
                      · have ⟨hu1, hv1⟩ := LTerm.orEdge_mem_vars h
                        exact Or.inl ⟨(Finset.mem_inter.mp (hv1' ▸ hu1)).2,
                          (Finset.mem_inter.mp (hv1' ▸ hv1)).2,
                          (orEdge_restrictOpt hsaL hr1' hu1 hv1).mp h⟩
                      · have ⟨hu2, hv2⟩ := LTerm.orEdge_mem_vars h
                        exact Or.inr ⟨(Finset.mem_inter.mp (hv2' ▸ hu2)).2,
                          (Finset.mem_inter.mp (hv2' ▸ hv2)).2,
                          (orEdge_restrictOpt hsaL hr2' hu2 hv2).mp h⟩
                    · rintro (⟨hu1, hv1, h⟩ | ⟨hu2, hv2, h⟩)
                      · exact Or.inl ((orEdge_restrictOpt hsaL hr1'
                          (hv1'.symm ▸ Finset.mem_inter.mpr ⟨hu, hu1⟩)
                          (hv1'.symm ▸ Finset.mem_inter.mpr ⟨hv, hv1⟩)).mpr h)
                      · exact Or.inr ((orEdge_restrictOpt hsaL hr2'
                          (hv2'.symm ▸ Finset.mem_inter.mpr ⟨hu, hu2⟩)
                          (hv2'.symm ▸ Finset.mem_inter.mpr ⟨hv, hv2⟩)).mpr h)
                  refine ⟨fun x y hxy => ?_, fun x y ho ha => ?_⟩
                  · have ⟨hx, hy⟩ := LTerm.andEdge_mem_vars hxy
                    rw [hand_rr x y hx hy]
                    rcases Finset.mem_union.mp (hsub hx) with hx1 | hx2 <;>
                      rcases Finset.mem_union.mp (hsub hy) with hy1 | hy2
                    · exact Or.inl ⟨hx1, hy1, hxy⟩
                    · exact Or.inr (Or.inr (Or.inl ⟨hx1, hy2⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hx2, hy1⟩))
                    · exact Or.inr (Or.inl ⟨hx2, hy2, hxy⟩)
                  · have ⟨hx, hy⟩ := LTerm.orEdge_mem_vars ho
                    have hxy : x ≠ y := fun h => LTerm.orEdge_irrefl hsaL x (h ▸ ho)
                    have hna : ¬ sa.andEdge x y :=
                      (LTerm.orEdge_iff_not_andEdge hsaL hx hy hxy).mp ho
                    have hcross : (x ∈ t₁.vars ∧ y ∈ t₂.vars) ∨ (x ∈ t₂.vars ∧ y ∈ t₁.vars) := by
                      rcases (hand_rr x y hx hy).mp ha with ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | h
                      · exact (hna h).elim
                      · exact (hna h).elim
                      · exact Or.inl h
                      · exact Or.inr h
                    have hta_xy : (LTerm.and t₁ t₂).andEdge x y := by
                      rcases hcross with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
                      · exact hta12 x hx1 y hy2
                      · exact LTerm.andEdge_symm (hta12 y hy1 x hx2)
                    obtain ⟨w, z, a1, a2, o1, o2, o3, _, _, _, p1, p2⟩ :=
                      hci.2 x y (ho_up x y ho) hta_xy
                    have ⟨hz_sa, hxz_sa⟩ := ha_dn x z hx a1
                    have ⟨hw_sa, hyw_sa⟩ := ha_dn y w hy a2
                    have hxw_sa := ho_dn x w hx hw_sa o1
                    have hyz_sa := ho_dn y z hy hz_sa o2
                    have hwz_sa := ho_dn w z hw_sa hz_sa o3
                    have hsame : ∀ u v, (LTerm.and t₁ t₂).orEdge u v →
                        (u ∈ t₁.vars → v ∈ t₁.vars) ∧ (u ∈ t₂.vars → v ∈ t₂.vars) := by
                      intro u v huv
                      rcases htor_in u v huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
                      · exact ⟨fun _ => hv1, fun hu2 => (Finset.disjoint_left.mp hdt hu1 hu2).elim⟩
                      · exact ⟨fun hu1 => (Finset.disjoint_left.mp hdt hu1 hu2).elim, fun _ => hv2⟩
                    rcases hcross with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
                    · have hw1 : w ∈ t₁.vars := (hsame x w p1).1 hx1
                      have hz2 : z ∈ t₂.vars := (hsame y z p2).2 hy2
                      exact ⟨w, z, hxz_sa, hyw_sa, hxw_sa, hyz_sa, hwz_sa,
                        (hand_rr x z hx hz_sa).mpr (Or.inr (Or.inr (Or.inl ⟨hx1, hz2⟩))),
                        (hand_rr y w hy hw_sa).mpr (Or.inr (Or.inr (Or.inr ⟨hy2, hw1⟩))),
                        (hand_rr w z hw_sa hz_sa).mpr (Or.inr (Or.inr (Or.inl ⟨hw1, hz2⟩))),
                        (hor_rr x w hx hw_sa).mpr (Or.inl ⟨hx1, hw1, hxw_sa⟩),
                        (hor_rr y z hy hz_sa).mpr (Or.inr ⟨hy2, hz2, hyz_sa⟩)⟩
                    · have hw2 : w ∈ t₂.vars := (hsame x w p1).2 hx2
                      have hz1 : z ∈ t₁.vars := (hsame y z p2).1 hy1
                      exact ⟨w, z, hxz_sa, hyw_sa, hxw_sa, hyz_sa, hwz_sa,
                        (hand_rr x z hx hz_sa).mpr (Or.inr (Or.inr (Or.inr ⟨hx2, hz1⟩))),
                        (hand_rr y w hy hw_sa).mpr (Or.inr (Or.inr (Or.inl ⟨hy1, hw2⟩))),
                        (hand_rr w z hw_sa hz_sa).mpr (Or.inr (Or.inr (Or.inr ⟨hw2, hz1⟩))),
                        (hor_rr x w hx hw_sa).mpr (Or.inr ⟨hx2, hw2, hxw_sa⟩),
                        (hor_rr y z hy hz_sa).mpr (Or.inl ⟨hy1, hz1, hyz_sa⟩)⟩
                -- Helper proving `MedialCI (s₁|_{ta} ∨ s₂|_{ta}) ta` for `ta ∈ {t₁, t₂}`
                have hci_t_half : ∀ (ta tb r1 r2 : LTerm),
                    ta.IsLinear → Disjoint ta.vars tb.vars →
                    ta.vars ⊆ s₁.vars ∪ s₂.vars →
                    s₁.restrictOpt ta.vars = some r1 → s₂.restrictOpt ta.vars = some r2 →
                    (∀ x y, ta.andEdge x y → (LTerm.and t₁ t₂).andEdge x y) →
                    (∀ x y, x ∈ ta.vars → (LTerm.and t₁ t₂).orEdge x y → y ∈ ta.vars ∧ ta.orEdge x y) →
                    (∀ x y, x ∈ ta.vars → y ∈ ta.vars → (LTerm.and t₁ t₂).andEdge x y → ta.andEdge x y) →
                    MedialCI (.or r1 r2) ta := by
                  intro ta _ r1 r2 htaL _ hsub hr1' hr2' hta_up hto_dn hta_dn
                  have hv1' := LTerm.restrictOpt_vars hr1'
                  have hv2' := LTerm.restrictOpt_vars hr2'
                  have hand_rr : ∀ u v, u ∈ ta.vars → v ∈ ta.vars →
                      ((LTerm.or r1 r2).andEdge u v ↔ (LTerm.or s₁ s₂).andEdge u v) := by
                    intro u v hu hv
                    have h1 := LTerm.andEdge_restrictOpt hr1' hu hv
                    have h2 := LTerm.andEdge_restrictOpt hr2' hu hv
                    simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h1 h2 ⊢
                    rw [h1, h2]
                  have hor_rr : ∀ u v, u ∈ ta.vars → v ∈ ta.vars →
                      ((LTerm.or r1 r2).orEdge u v ↔ (LTerm.or s₁ s₂).orEdge u v) := by
                    intro u v hu hv
                    have hrL : (LTerm.or r1 r2).IsLinear :=
                      ⟨LTerm.restrictOpt_isLinear hs₁L hr1', LTerm.restrictOpt_isLinear hs₂L hr2',
                        hv1' ▸ hv2' ▸ hds.mono Finset.inter_subset_left Finset.inter_subset_left⟩
                    have hvr : (LTerm.or r1 r2).vars = ta.vars := by
                      rw [LTerm.vars, hv1', hv2', ← Finset.union_inter_distrib_right]
                      exact Finset.inter_eq_right.mpr hsub
                    by_cases huv : u = v
                    · subst huv
                      exact ⟨fun h => (LTerm.orEdge_irrefl hrL u h).elim,
                             fun h => (LTerm.orEdge_irrefl (t := .or s₁ s₂) ⟨hs₁L, hs₂L, hds⟩ u h).elim⟩
                    · rw [LTerm.orEdge_iff_not_andEdge hrL (hvr.symm ▸ hu) (hvr.symm ▸ hv) huv,
                          LTerm.orEdge_iff_not_andEdge (t := .or s₁ s₂) ⟨hs₁L, hs₂L, hds⟩ (hsub hu) (hsub hv) huv,
                          hand_rr u v hu hv]
                  refine ⟨fun x y hxy => ?_, fun x y ho ha => ?_⟩
                  · have ⟨hx, hy⟩ := LTerm.andEdge_mem_vars hxy
                    have hvr : (LTerm.or r1 r2).vars = ta.vars := by
                      rw [LTerm.vars, hv1', hv2', ← Finset.union_inter_distrib_right]
                      exact Finset.inter_eq_right.mpr hsub
                    have hx' : x ∈ ta.vars := hvr ▸ hx
                    have hy' : y ∈ ta.vars := hvr ▸ hy
                    exact hta_dn x y hx' hy' (hci.1 x y ((hand_rr x y hx' hy').mp hxy))
                  · have ⟨hx, hy⟩ := LTerm.andEdge_mem_vars ha
                    obtain ⟨w, z, a1, a2, o1, o2, o3, b1, b2, b3, p1, p2⟩ :=
                      hci.2 x y ((hor_rr x y hx hy).mp ho) (hta_up x y ha)
                    have ⟨hw_ta, hxw_ta⟩ := hto_dn x w hx p1
                    have ⟨hz_ta, hyz_ta⟩ := hto_dn y z hy p2
                    exact ⟨w, z,
                      (hand_rr x z hx hz_ta).mpr a1, (hand_rr y w hy hw_ta).mpr a2,
                      (hor_rr x w hx hw_ta).mpr o1, (hor_rr y z hy hz_ta).mpr o2,
                      (hor_rr w z hw_ta hz_ta).mpr o3,
                      hta_dn x z hx hz_ta b1, hta_dn y w hy hw_ta b2, hta_dn w z hw_ta hz_ta b3,
                      hxw_ta, hyz_ta⟩
                have hci_s1 : MedialCI s₁ (.and s11 s12) :=
                  hci_s_half s₁ s₂ s11 s12 hs₁L hds hsub_s1 hr11 hr12
                    (fun x y h => by simp [LTerm.andEdge, LTerm.andEdgeB, h])
                    (fun x y h => by simp [LTerm.orEdge, LTerm.orEdgeB, h])
                    (fun x y hx h => by
                      simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h
                      rcases h with h | h
                      · exact ⟨(LTerm.andEdge_mem_vars h).2, h⟩
                      · exact (Finset.disjoint_left.mp hds hx (LTerm.andEdge_mem_vars h).1).elim)
                    (fun x y hx hy h => by
                      have hx2 := Finset.disjoint_left.mp hds hx
                      have hy2 := Finset.disjoint_left.mp hds hy
                      simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                        decide_eq_true_eq] at h
                      rcases h with ((⟨_, h2⟩ | ⟨h2, _⟩) | h) | h
                      · exact (hy2 h2).elim
                      · exact (hx2 h2).elim
                      · exact h
                      · exact (hx2 (LTerm.orEdge_mem_vars h).1).elim)
                have hci_s2 : MedialCI s₂ (.and s21 s22) :=
                  hci_s_half s₂ s₁ s21 s22 hs₂L hds.symm hsub_s2 hr21 hr22
                    (fun x y h => by simp [LTerm.andEdge, LTerm.andEdgeB, h])
                    (fun x y h => by simp [LTerm.orEdge, LTerm.orEdgeB, h])
                    (fun x y hx h => by
                      simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h
                      rcases h with h | h
                      · exact (Finset.disjoint_right.mp hds hx (LTerm.andEdge_mem_vars h).1).elim
                      · exact ⟨(LTerm.andEdge_mem_vars h).2, h⟩)
                    (fun x y hx hy h => by
                      have hx1 := Finset.disjoint_right.mp hds hx
                      have hy1 := Finset.disjoint_right.mp hds hy
                      simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                        decide_eq_true_eq] at h
                      rcases h with ((⟨h1, _⟩ | ⟨_, h1⟩) | h) | h
                      · exact (hx1 h1).elim
                      · exact (hy1 h1).elim
                      · exact (hx1 (LTerm.orEdge_mem_vars h).1).elim
                      · exact h)
                have hci_t1 : MedialCI (.or s11 s21) t₁ :=
                  hci_t_half t₁ t₂ s11 s21 ht₁L hdt hsub_t1 hr11 hr21
                    (fun x y h => by simp [LTerm.andEdge, LTerm.andEdgeB, h])
                    (fun x y hx h => by
                      simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true] at h
                      rcases h with h | h
                      · exact ⟨(LTerm.orEdge_mem_vars h).2, h⟩
                      · exact (Finset.disjoint_left.mp hdt hx (LTerm.orEdge_mem_vars h).1).elim)
                    (fun x y hx hy h => by
                      have hx2 := Finset.disjoint_left.mp hdt hx
                      have hy2 := Finset.disjoint_left.mp hdt hy
                      simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                        decide_eq_true_eq] at h
                      rcases h with ((⟨_, h2⟩ | ⟨h2, _⟩) | h) | h
                      · exact (hy2 h2).elim
                      · exact (hx2 h2).elim
                      · exact h
                      · exact (hx2 (LTerm.andEdge_mem_vars h).1).elim)
                have hci_t2 : MedialCI (.or s12 s22) t₂ :=
                  hci_t_half t₂ t₁ s12 s22 ht₂L hdt.symm hsub_t2 hr12 hr22
                    (fun x y h => by simp [LTerm.andEdge, LTerm.andEdgeB, h])
                    (fun x y hx h => by
                      simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true] at h
                      rcases h with h | h
                      · exact (Finset.disjoint_right.mp hdt hx (LTerm.orEdge_mem_vars h).1).elim
                      · exact ⟨(LTerm.orEdge_mem_vars h).2, h⟩)
                    (fun x y hx hy h => by
                      have hx1 := Finset.disjoint_right.mp hdt hx
                      have hy1 := Finset.disjoint_right.mp hdt hy
                      simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                        decide_eq_true_eq] at h
                      rcases h with ((⟨h1, _⟩ | ⟨_, h1⟩) | h) | h
                      · exact (hx1 h1).elim
                      · exact (hy1 h1).elim
                      · exact (hx1 (LTerm.andEdge_mem_vars h).1).elim
                      · exact h)
                have hcard_s : (LTerm.or s₁ s₂).vars.card = s₁.vars.card + s₂.vars.card :=
                  Finset.card_union_of_disjoint hds
                have hcard_t : (LTerm.and t₁ t₂).vars.card = t₁.vars.card + t₂.vars.card :=
                  Finset.card_union_of_disjoint hdt
                have hlt_s1 : s₁.vars.card ≤ n := by have := s₂.vars_card_pos; omega
                have hlt_s2 : s₂.vars.card ≤ n := by have := s₁.vars_card_pos; omega
                have hlt_t1 : (LTerm.or s11 s21).vars.card ≤ n := by
                  rw [hvt1]; have := t₂.vars_card_pos; rw [hvars] at hcard; omega
                have hlt_t2 : (LTerm.or s12 s22).vars.card ≤ n := by
                  rw [hvt2]; have := t₁.vars_card_pos; rw [hvars] at hcard; omega
                have d_s1 := ih _ _ hlt_s1 hs₁L hL_s1' hvs1 hci_s1
                have d_s2 := ih _ _ hlt_s2 hs₂L hL_s2' hvs2 hci_s2
                have d_t1 := ih _ _ hlt_t1 hL_t1' ht₁L hvt1 hci_t1
                have d_t2 := ih _ _ hlt_t2 hL_t2' ht₂L hvt2 hci_t2
                have d_med : MedialDerivAC (.or (.and s11 s12) (.and s21 s22))
                    (.and (.or s11 s21) (.or s12 s22)) :=
                  .ofStep (.mk .hole s11 s12 s21 s22 _ _ (.refl _) (.refl _))
                exact ((d_s1.orCong d_s2).trans d_med).trans (d_t1.andCong d_t2)

/-- **DS16 Theorem 7.5 (`(1) ⇒ (2)`):** Soundness plus `∧`-edge preservation `(**)` implies the
medial criterion `MedialCI s t` (via `ds16_thm4_6`, `ds16_prop4_4`, Gurvich `ds16_thm4_10`, and
`P_4`-freeness of `W_∧(s)` and `W_∨(t)`). -/
theorem ds16_thm7_5_one_to_two {s t : LTerm} (hsL : s.IsLinear) (htL : t.IsLinear)
    (hvars : s.vars = t.vars) (hle : FnLe s.vars s.evalSet t.evalSet)
    (hpres : ∀ x y, s.andEdge x y → t.andEdge x y) :
    MedialCI s t := by
  refine ⟨hpres, fun x y hso hta => ?_⟩
  have hms : IsMonotoneOn s.vars s.evalSet := fun _ _ h1 _ h2 => LTerm.evalSet_mono h1 h2
  have hmt : IsMonotoneOn s.vars t.evalSet := fun _ _ h1 _ h2 => LTerm.evalSet_mono h1 h2
  have ⟨hx, hy⟩ := LTerm.orEdge_mem_vars hso
  have hxy : x ≠ y := fun h => LTerm.orEdge_irrefl hsL x (h ▸ hso)
  have hpres_or : ∀ u v, t.orEdge u v → s.orEdge u v := by
    intro u v huv
    have ⟨hu, hv⟩ := LTerm.orEdge_mem_vars huv
    have hne : u ≠ v := fun h => LTerm.orEdge_irrefl htL u (h ▸ huv)
    exact (LTerm.orEdge_iff_not_andEdge hsL (hvars.symm ▸ hu) (hvars.symm ▸ hv) hne).mpr fun ha =>
      (LTerm.orEdge_iff_not_andEdge htL hu hv hne).mp huv (hpres u v ha)
  -- Helper: given `s.orEdge a b` and `t.andEdge a b`, produce `c` separating `a` from `b` in both!
  have hsep : ∀ a b, s.orEdge a b → t.andEdge a b →
      ∃ c, s.andEdge a c ∧ t.andEdge a c ∧ s.orEdge b c ∧ t.orEdge b c := by
    intro a b hab_s hab_t
    have ⟨ha, hb⟩ := LTerm.orEdge_mem_vars hab_s
    -- Extend `{a}` to a maximal `∧`-clique `S` of `s` (hence `S ∈ MIN(s)`).
    obtain ⟨S, hSmax_s, haS⟩ := exists_maxClique_superset (X := s.vars) (E := s.andEdge) (S := {a})
      ⟨Finset.singleton_subset_iff.mpr ha, fun u hu v hv hne => by
        simp only [Finset.mem_singleton] at hu hv; exact (hne (hu.trans hv.symm)).elim⟩
    have haS' : a ∈ S := haS (Finset.mem_singleton_self a)
    have hS_min_s : IsMinterm s.vars s.evalSet S := (ds16_thm4_6_minterm hsL S).mpr hSmax_s
    -- `S` is a `∧`-clique of `t`, and by soundness `Prop. 4.4`, `S` is a minterm of `t`!
    have hS_cl_t : IsCliqueOn t.vars t.andEdge S :=
      ⟨hvars ▸ hSmax_s.1.1, fun u hu v hv hne => hpres u v (hSmax_s.1.2 u hu v hv hne)⟩
    have hS_min_t : IsMinterm s.vars t.evalSet S := by
      obtain ⟨S', hS'min_t, hS'S⟩ := (ds16_prop4_4 hms hmt).1.mp hle S hS_min_s
      have hS'max_t := (ds16_thm4_6_minterm htL S').mp (hvars ▸ hS'min_t)
      have heq := hS'max_t.2 S hS_cl_t hS'S
      exact heq ▸ hS'min_t
    -- Dually, extend `{b}` to a maximal `∨`-clique `T` of `t` (hence `T ∈ MAX(t)` and `T ∈ MAX(s)`).
    obtain ⟨T, hTmax_t, hbT⟩ := exists_maxClique_superset (X := t.vars) (E := t.orEdge) (S := {b})
      ⟨Finset.singleton_subset_iff.mpr (hvars ▸ hb), fun u hu v hv hne => by
        simp only [Finset.mem_singleton] at hu hv; exact (hne (hu.trans hv.symm)).elim⟩
    have hbT' : b ∈ T := hbT (Finset.mem_singleton_self b)
    have hT_max_t : IsMaxterm s.vars t.evalSet T := hvars ▸ (ds16_thm4_6_maxterm htL T).mpr hTmax_t
    have hT_cl_s : IsCliqueOn s.vars s.orEdge T :=
      ⟨hvars.symm ▸ hTmax_t.1.1, fun u hu v hv hne => hpres_or u v (hTmax_t.1.2 u hu v hv hne)⟩
    have hT_max_s : IsMaxterm s.vars s.evalSet T := by
      obtain ⟨T', hT'max_s, hT'T⟩ := (ds16_prop4_4 hms hmt).2.mp hle T hT_max_t
      have hT'max_cl := (ds16_thm4_6_maxterm hsL T').mp hT'max_s
      have heq := hT'max_cl.2 T hT_cl_s hT'T
      exact heq ▸ hT'max_s
    -- By Gurvich (`ds16_thm4_10` / `minterm_inter_maxterm_nonempty`), `∃ c ∈ S ∩ T`!
    obtain ⟨c, hc⟩ := minterm_inter_maxterm_nonempty hms hS_min_s hT_max_s
    obtain ⟨hcS, hcT⟩ := Finset.mem_inter.mp hc
    have hca : a ≠ c := by
      rintro rfl
      have hne_ab : a ≠ b := fun h => LTerm.orEdge_irrefl hsL a (h ▸ hab_s)
      have hor_t := hTmax_t.1.2 a hcT b hbT' hne_ab
      exact (LTerm.orEdge_iff_not_andEdge htL (hvars ▸ ha) (hvars ▸ hb) hne_ab).mp hor_t hab_t
    have hcb : b ≠ c := by
      rintro rfl
      have hne_ab : a ≠ b := fun h => LTerm.orEdge_irrefl hsL a (h ▸ hab_s)
      have hand_s := hSmax_s.1.2 a haS' b hcS hne_ab
      exact (LTerm.orEdge_iff_not_andEdge hsL ha hb hne_ab).mp hab_s hand_s
    exact ⟨c, hSmax_s.1.2 a haS' c hcS hca, hS_cl_t.2 a haS' c hcS hca,
      hT_cl_s.2 b hbT' c hcT hcb, hTmax_t.1.2 b hbT' c hcT hcb⟩
  obtain ⟨z, hxz_s, hxz_t, hyz_s, hyz_t⟩ := hsep x y hso hta
  obtain ⟨w, hyw_s, hyw_t, hxw_s, hxw_t⟩ := hsep y x (LTerm.orEdge_symm hso) (LTerm.andEdge_symm hta)
  have ⟨_, hz⟩ := LTerm.andEdge_mem_vars hxz_s
  have ⟨_, hw⟩ := LTerm.andEdge_mem_vars hyw_s
  have hwz : w ≠ z := by
    rintro rfl
    have hwx : x ≠ w := fun h => LTerm.andEdge_irrefl hsL x (h ▸ hxz_s)
    exact (LTerm.orEdge_iff_not_andEdge hsL hx hw hwx).mp hxw_s hxz_s
  -- `s.orEdge w z` by `P_4`-freeness of `W_∧(s)` (path `x - z - w - y`)!
  have hwz_s : s.orEdge w z := by
    refine (LTerm.orEdge_iff_not_andEdge hsL hw hz hwz).mpr fun hwz_a => ?_
    have hxw_ne : x ≠ w := fun h => LTerm.orEdge_irrefl hsL x (h ▸ hxw_s)
    have hzy_ne : z ≠ y := fun h => LTerm.orEdge_irrefl hsL y (h ▸ hyz_s)
    have hp4 := LTerm.andEdge_P4_free hsL x hx z hz w hw y hy hxw_ne hxy hzy_ne
      hxz_s (LTerm.andEdge_symm hwz_a) (LTerm.andEdge_symm hyw_s)
    rcases hp4 with h1 | h2 | h3
    · exact (LTerm.orEdge_iff_not_andEdge hsL hx hw hxw_ne).mp hxw_s h1
    · exact (LTerm.orEdge_iff_not_andEdge hsL hx hy hxy).mp hso h2
    · exact (LTerm.orEdge_iff_not_andEdge hsL hy hz hzy_ne.symm).mp hyz_s (LTerm.andEdge_symm h3)
  -- `t.andEdge w z` by `P_4`-freeness of `W_∨(t) = W_∧(t.dualOp)` (path `x - w - z - y`)!
  have hwz_t : t.andEdge w z := by
    by_contra hna
    have hwz_o : t.orEdge w z :=
      (LTerm.orEdge_iff_not_andEdge htL (hvars ▸ hw) (hvars ▸ hz) hwz).mpr hna
    have hxz_ne : x ≠ z := fun h => LTerm.andEdge_irrefl htL x (h ▸ hxz_t)
    have hwy_ne : w ≠ y := fun h => LTerm.andEdge_irrefl htL y (h ▸ hyw_t)
    have hp4 := LTerm.andEdge_P4_free (LTerm.isLinear_dualOp htL)
      x (by simpa [hvars] using hx) w (by simpa [hvars] using hw)
      z (by simpa [hvars] using hz) y (by simpa [hvars] using hy)
      hxz_ne hxy hwy_ne
      ((LTerm.andEdge_dualOp t x w).mpr hxw_t)
      ((LTerm.andEdge_dualOp t w z).mpr hwz_o)
      ((LTerm.andEdge_dualOp t z y).mpr (LTerm.orEdge_symm hyz_t))
    rcases hp4 with h1 | h2 | h3
    · exact (LTerm.orEdge_iff_not_andEdge htL (hvars ▸ hx) (hvars ▸ hz) hxz_ne).mp
        ((LTerm.andEdge_dualOp t x z).mp h1) hxz_t
    · exact (LTerm.orEdge_iff_not_andEdge htL (hvars ▸ hx) (hvars ▸ hy) hxy).mp
        ((LTerm.andEdge_dualOp t x y).mp h2) hta
    · exact (LTerm.orEdge_iff_not_andEdge htL (hvars ▸ hw) (hvars ▸ hy) hwy_ne).mp
        ((LTerm.andEdge_dualOp t w y).mp h3) (LTerm.andEdge_symm hyw_t)
  exact ⟨w, z, hxz_s, hyw_s, hxw_s, hyz_s, hwz_s, hxz_t, hyw_t, hwz_t, hxw_t, hyz_t⟩

/-- **DS16 Proposition 7.4 (Full Equivalence, `0`-BB):** For constant-free negation-free linear terms
`s, t` with `s.vars = t.vars`, `MedialCI s t ↔ MedialDerivAC s t`. -/
theorem ds16_prop7_4 {s t : LTerm} (hsL : s.IsLinear) (htL : t.IsLinear) (hvars : s.vars = t.vars) :
    MedialCI s t ↔ MedialDerivAC s t :=
  ⟨ds16_prop7_4_of_ci s.vars.card s t (Nat.le_refl _) hsL htL hvars,
   fun hd => let ⟨_, _, hle, hpres, _, _, _⟩ := hd.props
             ds16_thm7_5_one_to_two hsL htL hvars hle hpres⟩

/-- **DS16 Theorem 7.5 (`0`-BB Three-Way Equivalence):** For linear terms `s, t` with
`s.vars = t.vars`, the following are equivalent:
1. `s ≤ t` and `(**)` (`∀ x y, s.andEdge x y → t.andEdge x y`);
2. `MedialCI s t`;
3. `MedialDerivAC s t` (`s →*_m t` modulo `AC`). -/
theorem ds16_thm7_5 {s t : LTerm} (hsL : s.IsLinear) (htL : t.IsLinear) (hvars : s.vars = t.vars) :
    ((FnLe s.vars s.evalSet t.evalSet ∧ ∀ x y, s.andEdge x y → t.andEdge x y) ↔ MedialCI s t) ∧
    (MedialCI s t ↔ MedialDerivAC s t) :=
  ⟨⟨fun ⟨hle, hpres⟩ => ds16_thm7_5_one_to_two hsL htL hvars hle hpres,
    fun hci => let ⟨_, _, hle, hpres, _, _, _⟩ := ((ds16_prop7_4 hsL htL hvars).mp hci).props
               ⟨hle, hpres⟩⟩,
   ds16_prop7_4 hsL htL hvars⟩

/-- **DS16 Corollary 7.6 (Canonicity of Medial):** Every minimal sound linear rewrite rule `s → t`
satisfying `(**)` (`s.andEdge x y → t.andEdge x y`) is a SINGLE binary `medial` step modulo `AC`! -/
theorem ds16_cor7_6 {s t : LTerm} (hmin : IsMinimalLinearRule s t)
    (hpres : ∀ x y, s.andEdge x y → t.andEdge x y) :
    MedialStepAC s t := by
  rcases hmin with ⟨hsL, htL, hvars, hlt, hno⟩
  have hd : MedialDerivAC s t :=
    (ds16_thm7_5 hsL htL hvars).2.mp ((ds16_thm7_5 hsL htL hvars).1.mp ⟨hlt.1, hpres⟩)
  cases hd with
  | ofAC hac =>
      exfalso; obtain ⟨Y, _, hs0, ht1⟩ := hlt.2
      rw [← hac.evalSet_eq Y, hs0] at ht1; cases ht1
  | step hstep hrest =>
      rename_i u
      have ⟨hvu, huL', hle_su, _, hno_su, _⟩ := hstep.props
      have huL : u.IsLinear := huL' hsL
      have ⟨_, _, hle_ut, _, _, _, _⟩ := hrest.props
      have hlt_su : FnLt s.vars s.evalSet u.evalSet := by
        refine ⟨fun Y _ hY => hle_su Y hY, ?_⟩
        by_contra hsame
        push Not at hsame
        have heq : ∀ Y ⊆ s.vars, s.evalSet Y = u.evalSet Y := fun Y hY => by
          cases hsY : s.evalSet Y with
          | true => exact (hle_su Y hsY).symm
          | false =>
              cases huY : u.evalSet Y with
              | false => rfl
              | true => exact absurd (hsame Y hY hsY) (by rw [huY]; decide)
        have hac := (ds16_thm4_8 hsL huL hvu).mp heq
        have := hac.numOr_eq; omega
      by_cases hlt_ut : FnLt s.vars u.evalSet t.evalSet
      · exact (hno ⟨u, huL, hvu.symm, hlt_su, hlt_ut⟩).elim
      · have heq_ut : ∀ Y ⊆ u.vars, u.evalSet Y = t.evalSet Y := by
          intro Y hY
          cases huY : u.evalSet Y with
          | true => exact (hle_ut Y hY huY).symm
          | false =>
              cases htY : t.evalSet Y with
              | false => rfl
              | true =>
                  exfalso; apply hlt_ut
                  exact ⟨fun W hW h => hle_ut W (hvu ▸ hW) h,
                         ⟨Y, hvu ▸ hY, huY, htY⟩⟩
        have hac_ut : ACEq u t := (ds16_thm4_8 huL htL (hvu.symm.trans hvars)).mp heq_ut
        exact hstep.ofAC_right hac_ut

/-- **DS16 Corollary 7.7 (Sharpened Exact Cubic Bound `O(n^3)`):** Any strictly increasing
nontrivial constant-free negation-free linear chain `t 0 < t 1 < ⋯ < t l` on `X` (`n = X.card`)
has length `l ≤ (n ^ 2 - n + 1) * n - 1` (and `n ≤ 1 → l = 0`), replacing `e_∧` in Lemma 5.13
with `#_∨` (`numOr`) via Theorem 7.5. -/
theorem ds16_cor7_7 {X : Finset Nat} {l : Nat} {t : Nat → LTerm}
    (hlin : ∀ i ≤ l, (t i).IsLinear ∧ (t i).vars = X)
    (hstrict : ∀ i < l, FnLt X (t i).evalSet (t (i + 1)).evalSet)
    (hnt : ¬ IsTrivialFn X (t 0).evalSet (t l).evalSet) :
    l ≤ (X.card ^ 2 - X.card + 1) * X.card - 1 := by
  have hpos : 0 < X.card := (hlin 0 (Nat.zero_le l)).2 ▸ (t 0).vars_card_pos
  have hmono : ∀ i ≤ l, IsMonotoneOn X (t i).evalSet :=
    fun _ _ _ _ h12 _ => LTerm.evalSet_mono h12
  have hro : ∀ i ≤ l, IsReadOnceOn X (t i).evalSet := fun i hi =>
    Or.inr (Or.inr ⟨t i, (hlin i hi).1, (hlin i hi).2 ▸ Finset.Subset.refl _, fun _ _ => rfl⟩)
  obtain ⟨S, T, hST, hSTinter, hSTchain⟩ :=
    ds16_lem5_8 hmono hro (fun i hi => (hstrict i hi).1) hnt
  have hmu_bounds : ∀ i ≤ l, X.card ≤ ds16Mu X T i ∧ ds16Mu X T i ≤ X.card ^ 2 := fun i hi => by
    have hobs := ds16_obs5_10
      (fun x hx => ⟨(hSTinter x hx i hi).1, (hST x hx i hi).1.1⟩)
      (fun x hx => ⟨(hSTinter x hx i hi).2.1, (hST x hx i hi).2.1⟩)
    exact ⟨hobs.2.2.1, hobs.2.2.2⟩
  have ha : ∀ i ≤ l, ds16Mu X T i - X.card ≤ X.card ^ 2 - X.card := fun i hi =>
    Nat.sub_le_sub_right (hmu_bounds i hi).2 X.card
  have hb : ∀ i ≤ l, (t i).numOr ≤ X.card - 1 := fun i hi => by
    have ⟨hL, hV⟩ := hlin i hi
    have hsum := LTerm.numAnd_add_numOr_add_one hL
    rw [hV] at hsum; omega
  have hlex : ∀ i < l,
      ds16Mu X T i - X.card < ds16Mu X T (i + 1) - X.card ∨
        (ds16Mu X T i - X.card = ds16Mu X T (i + 1) - X.card ∧ (t i).numOr < (t (i + 1)).numOr) := by
    intro i hi
    have hle_mu : ds16Mu X T i ≤ ds16Mu X T (i + 1) :=
      Finset.sum_le_sum fun x hx => Finset.card_le_card (hSTchain x hx i hi).2
    have hlo1 := (hmu_bounds i (Nat.le_of_lt hi)).1
    have hlo2 := (hmu_bounds (i + 1) hi).1
    have ⟨hLi, hVi⟩ := hlin i (Nat.le_of_lt hi)
    have ⟨hLi1, hVi1⟩ := hlin (i + 1) hi
    by_cases hlt_m : ds16Mu X T i < ds16Mu X T (i + 1)
    · exact Or.inl (by omega)
    · have hmu_eq : ds16Mu X T i = ds16Mu X T (i + 1) := by omega
      right; refine ⟨by omega, ?_⟩
      have hpres : ∀ x y, (t i).andEdge x y → (t (i + 1)).andEdge x y := by
        intro x y hxy
        have ⟨hx, hy⟩ := LTerm.andEdge_mem_vars hxy
        have hne : x ≠ y := fun h => LTerm.andEdge_irrefl hLi x (h ▸ hxy)
        rcases LTerm.andEdge_or_orEdge hLi1 (hVi1.symm ▸ hVi ▸ hx) (hVi1.symm ▸ hVi ▸ hy) hne with h | hor
        · exact h.1
        · exfalso
          have hlt_i : FnLt (t i).vars (t i).evalSet (t (i + 1)).evalSet := hVi.symm ▸ hstrict i hi
          obtain ⟨Si, Sj, hSi, hSj, hss⟩ := ds16_prop5_11 hLi hLi1 (hVi.trans hVi1.symm) hlt_i.1 hxy hor.1
          obtain ⟨z, hzX, hzss⟩ := ds16_prop5_12 (hmono i (Nat.le_of_lt hi)) (hmono (i + 1) hi)
            (hro i (Nat.le_of_lt hi)) (hro (i + 1) hi)
            (fun a ha => ⟨(hST a ha i (Nat.le_of_lt hi)).2, (hST a ha (i + 1) hi).2,
              (hSTinter a ha i (Nat.le_of_lt hi)).2.1, (hSTchain a ha i hi).2⟩)
            (hVi ▸ hSi) (hVi1 ▸ hSj) hss
          have hlt_sum : ds16Mu X T i < ds16Mu X T (i + 1) :=
            Finset.sum_lt_sum (fun a ha => Finset.card_le_card (hSTchain a ha i hi).2)
              ⟨z, hzX, Finset.card_lt_card hzss⟩
          omega
      have hmed : MedialDerivAC (t i) (t (i + 1)) :=
        (ds16_thm7_5 hLi hLi1 (hVi.trans hVi1.symm)).2.mp
          ((ds16_thm7_5 hLi hLi1 (hVi.trans hVi1.symm)).1.mp
            ⟨hVi.symm ▸ (hstrict i hi).1, hpres⟩)
      exact hmed.props.2.2.2.2.2.1 (hVi.symm ▸ hstrict i hi)
  have hbd := lex_strict_chain_bound ha hb hlex
  have hsub1 : X.card - 1 + 1 = X.card := by omega
  rw [hsub1] at hbd; exact hbd

/-- Guard case of DS16 Corollary 7.7: on `|X| ≤ 1`, every strictly increasing linear chain has `l = 0`. -/
theorem ds16_cor7_7_card_le_one {X : Finset Nat} {l : Nat} {t : Nat → LTerm}
    (hX : X.card ≤ 1)
    (hlin : ∀ i ≤ l, (t i).IsLinear ∧ (t i).vars = X)
    (hstrict : ∀ i < l, FnLt X (t i).evalSet (t (i + 1)).evalSet)
    (hnt : ¬ IsTrivialFn X (t 0).evalSet (t l).evalSet) :
    l = 0 := by
  have hb := ds16_cor7_7 hlin hstrict hnt
  have hpos : 0 < X.card := (hlin 0 (Nat.zero_le l)).2 ▸ (t 0).vars_card_pos
  have h1 : X.card = 1 := by omega
  rw [h1] at hb; simp at hb; exact hb

/-- **Cubic Upgrade of DS16 Theorem 6.8 (via Corollary 7.7):** If `R` is a sound and complete
linear rewriting system for constant-free linear inferences, then every sound linear inference
`s ≤ t` on `n = |s.vars|` variables has a derivation in `R ∪ {s, m} ∪ ACU'` whose nontrivial
`R`-segment has cubic length `lenR ≤ (n ^ 2 - n + 1) * n - 1` plus `O(n^2)` `MSU` steps. -/
theorem ds16_thm6_8_cubic (R : SoundLinearSystem)
    (hcomp : ∀ s t : LTerm, s.IsLinear → t.IsLinear → s.vars = t.vars →
      FnLe s.vars s.evalSet t.evalSet → ∃ k, StepSeq R.step k s.toKSForm t.toKSForm)
    {s t : LTerm} (hs : s.IsLinear) (ht : t.IsLinear)
    (hvars : s.vars = t.vars) (hle : FnLe s.vars s.evalSet t.evalSet) :
    let n := s.vars.card
    ∃ (lenR : Nat) (u : KSForm) (s' t' : LTerm),
      lenR ≤ (n ^ 2 - n + 1) * n - 1 ∧
      ((∃ d : CoSDeriv .ks s.toKSForm t.toKSForm, isMSUDeriv d ∧ d.stepCount ≤ 150 * n ^ 2 + 30) ∨
       (s'.IsLinear ∧ t'.IsLinear ∧ s'.vars = t'.vars ∧ s'.vars ⊆ s.vars ∧
        (∃ d₁ : CoSDeriv .ks s.toKSForm (.and u s'.toKSForm), isMSUDeriv d₁ ∧
          d₁.stepCount ≤ 60 * n ^ 2 + 30) ∧
        (∃ d₂ : CoSDeriv .ks (.and u t'.toKSForm) t.toKSForm, isMSUDeriv d₂ ∧
          d₂.stepCount ≤ 60 * n ^ 2 + 30) ∧
        ∃ v : Nat → LTerm, ACEq s' (v 0) ∧ ACEq (v lenR) t' ∧
          (∀ i ≤ lenR, (v i).IsLinear ∧ (v i).vars = s'.vars) ∧
          (∀ i < lenR, ACU'Step R (v i) (v (i + 1))))) := by
  intro n
  rcases ds16_lem6_3 hs ht hvars hle with hdir |
    ⟨u, s', t', hs'L, ht'L, hv', hsub', hle', hnt', ⟨d1, hm1, hs1⟩, ⟨d2, hm2, hs2⟩⟩
  · exact ⟨0, .tt, s, t, Nat.zero_le _, Or.inl hdir⟩
  · obtain ⟨k, hseq⟩ := hcomp s' t' hs'L ht'L hv' hle'
    obtain ⟨w, hw0, hwk, hwlin, hwst⟩ := ds16_prop6_7 R hs'L ht'L hv' hseq
    have hvars_eq : ∀ i ≤ k, (w i).vars = s'.vars := by
      intro i hi
      apply Finset.Subset.antisymm (hwlin i hi).2
      intro x hxs'
      by_contra hnx
      have hsound_w : ∀ a b, a ≤ b → b ≤ k →
          ∀ α, (w a).toKSForm.eval α = true → (w b).toKSForm.eval α = true := by
        intro a b hab hb α
        induction b with
        | zero =>
            obtain rfl : a = 0 := by omega
            exact id
        | succ m ih =>
            by_cases ham : a ≤ m
            · intro h1; obtain ⟨A, B, e1, hR, e2⟩ := hwst m (by omega)
              rw [← e2.eval_eq α]; exact R.sound hR α (e1.eval_eq α ▸ ih ham (by omega) h1)
            · obtain rfl : a = m + 1 := by omega
              exact id
      have h0i : ∀ α, s'.toKSForm.eval α = true → (w i).toKSForm.eval α = true := fun α h1 =>
        hsound_w 0 i (Nat.zero_le i) hi α (hw0.symm ▸ h1)
      have hik : ∀ α, (w i).toKSForm.eval α = true → t'.toKSForm.eval α = true := fun α h1 =>
        hwk ▸ hsound_w i k hi (Nat.le_refl k) α h1
      have htr_ks := ds16_prop6_5 h0i (x := x) (Or.inr (by simp [hnx])) true false
      apply hnt'
      refine ⟨x, hxs', fun Y hY hs'1 => ?_⟩
      let α : Nat → Bool := fun v => decide (v ∈ Y)
      have hαs : (s'.toKSForm.substBool x true).eval α = true := by
        rw [KSForm.eval_substBool, LTerm.eval_toKSForm]
        trans s'.evalSet (insert x Y)
        · apply LTerm.eval_congr s'; intro v _
          by_cases hvx : v = x
          · subst hvx; simp
          · simp [α, hvx]
        · exact hs'1
      have hαw := htr_ks α hαs
      have hαt := hik (fun v => if v = x then false else α v) (by simpa [KSForm.eval_substBool] using hαw)
      rw [LTerm.eval_toKSForm] at hαt
      rw [← hαt]; symm; apply LTerm.eval_congr t'; intro v _
      by_cases hvx : v = x
      · subst hvx; have hxY : v ∉ Y := fun hm => (Finset.mem_erase.mp (hY hm)).1 rfl
        simp [hxY]
      · simp [α, hvx]
    obtain ⟨lenR, v, hv0, hvl, hvlin, hvst⟩ :=
      compress_acu'Step_chain_modAC R k w (fun i hi => ⟨(hwlin i hi).1, hvars_eq i hi⟩) hwst
    have hnt_v : ¬ IsTrivialFn s'.vars (v 0).evalSet (v lenR).evalSet := by
      rintro ⟨x, hx, htr⟩
      apply hnt'; refine ⟨x, hx, fun Y hY h1 => ?_⟩
      have h1' : (v 0).evalSet (insert x Y) = true := (hw0 ▸ hv0).evalSet_eq (insert x Y) ▸ h1
      have h2 := htr Y hY h1'
      exact (hwk ▸ hvl).evalSet_eq Y ▸ h2
    have hbd_s' : lenR ≤ (s'.vars.card ^ 2 - s'.vars.card + 1) * s'.vars.card - 1 :=
      ds16_cor7_7 hvlin (fun i hi => (hvst i hi).1) hnt_v
    have hm_le : s'.vars.card ≤ n := Finset.card_le_card hsub'
    have hmono_bound : ∀ {a b : Nat}, 1 ≤ a → a ≤ b →
        (a ^ 2 - a + 1) * a - 1 ≤ (b ^ 2 - b + 1) * b - 1 := by
      intro a b ha hab
      have h2 : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)
      have ha_eq : a ^ 2 - a = a * (a - 1) := by rw [Nat.pow_two, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hb_eq : b ^ 2 - b = b * (b - 1) := by rw [Nat.pow_two, Nat.mul_sub_left_distrib, Nat.mul_one]
      exact Nat.sub_le_sub_right (Nat.mul_le_mul (by omega) hab) 1
    exact ⟨lenR, u, s', t', Nat.le_trans hbd_s' (hmono_bound s'.vars_card_pos hm_le),
      Or.inr ⟨hs'L, ht'L, hv', hsub', ⟨d1, hm1, hs1⟩, ⟨d2, hm2, hs2⟩,
        v, hw0 ▸ hv0, hwk ▸ hvl, hvlin, fun i hi => (hvst i hi).2⟩⟩

end PNP.DS16LinearRewriting
