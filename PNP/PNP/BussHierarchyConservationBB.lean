/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.BussHierarchyBBAndMax

/-!
# Arbitrary-Level Relativized Buss Conservation, `PLS^{Σᵖ_{i-1}(α)}`, and KPT Collapses (`∀ i ≥ 1`)

This module builds on `PNP.BussHierarchyBBAndMax` (`BBΣⁱ_b(α)`, `BBΠⁱ_b(α)`, `Σⁱ_b(α)-MAX`) to
establish Buss conservativity, relativized `PLS^{Σᵖ_{i-1}(α)}` totality in `Tⁱ₂(α)`, and
Krajíček–Pudlák–Takeuti collapses for every `i ≥ 1` and arbitrary unary natural-number oracles
`α : Nat → Nat`:

1. **Buss (`Contemp. Math.` 106, 1990) `∀Σⁱ⁺¹_b(α)`-Conservativity:**
   - `relExactTranscript`, `ti2Conserv_proves_relLexMaxTranscript`,
     `buss_relativized_si2_succ_conservative_over_ti2`, and `relTi2_and_si2_succ_same_sigma_i_b`.
2. **Derived `Tⁱ₂(α)` Addition Algebra & Relativized `PLS^{Σᵖ_{i-1}(α)}` Totality:**
   - Derives `relT2i_addZeroRight`, `relT2i_addSuccRight`, `relT2i_addOneComm`,
     `relT2i_succAddEqAddSuccLeft`, `relT2i_addSuccRightToLeft`, `relT2i_addComm`,
     `relT2i_addMonoLeft`, and `relT2i_addLeLeft` inside `RelLKBProof`.
   - Defines syntactic relativized PLS instances `RelSyntacticPLSInstance i ctx` and proves
     formal totality inside `Tⁱ₂(α)` (`relPls_i_totality_in_t2i`, `fullRelPls_i_totality_in_t2i`).
3. **Krajíček–Pudlák–Takeuti (`APAL` 52, 1991) Collapses:**
   - `RelKPTProtocol_i`, `RelS2iKPTProof`, `relKPT_student_witnessing`,
     `relKPT_student_witnessing_closed`, `kpt_s2i_eq_t2i_implies_pls_i_in_fp_i`,
     `kpt_s2i_eq_s2i_succ_implies_oracle_collapse`, and `kpt_t2i_eq_s2i_succ_collapses_ph`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussHierarchyConservationBB

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedS22AndT22Calculi
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra
open PNP.BussHierarchyWitnessing
open PNP.BussHierarchyBBAndMax

/-! ## Section 1: Exact Adaptive `Σⁱ_b(α)` Transcripts & Buss (`Contemp. Math.` 106, 1990) Conservation -/

@[simp] private theorem relAllOnesTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t : RelPV1Term c₁) :
    (relAllOnesTerm t).subst σ = relAllOnesTerm (t.subst σ) := rfl

@[simp] private theorem relAllOnesTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t : RelPV1Term c₁) :
    (relAllOnesTerm t).rename r = relAllOnesTerm (t.rename r) := rfl

@[simp] private theorem relMsbBitTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t a j : RelPV1Term c₁) :
    (relMsbBitTerm t a j).subst σ = relMsbBitTerm (t.subst σ) (a.subst σ) (j.subst σ) := by
  simp only [relMsbBitTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app (liftPureToRel msbBitFunc))
  funext q; cases q using Fin.cases with
  | zero => rfl
  | succ s => cases s using Fin.cases with
    | zero => rfl
    | succ r => rw [Subsingleton.elim r 0]; rfl

@[simp] private theorem relMsbPrefixTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t a j : RelPV1Term c₁) :
    (relMsbPrefixTerm t a j).subst σ = relMsbPrefixTerm (t.subst σ) (a.subst σ) (j.subst σ) := by
  simp only [relMsbPrefixTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app (liftPureToRel msbPrefixFunc))
  funext q; cases q using Fin.cases with
  | zero => rfl
  | succ s => cases s using Fin.cases with
    | zero => rfl
    | succ r => rw [Subsingleton.elim r 0]; rfl

@[simp] private theorem relFlipMsbZeroTailTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t a j : RelPV1Term c₁) :
    (relFlipMsbZeroTailTerm t a j).subst σ =
      relFlipMsbZeroTailTerm (t.subst σ) (a.subst σ) (j.subst σ) := by
  simp only [relFlipMsbZeroTailTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app (liftPureToRel flipMsbZeroTailFunc))
  funext q; cases q using Fin.cases with
  | zero => rfl
  | succ s => cases s using Fin.cases with
    | zero => rfl
    | succ r => rw [Subsingleton.elim r 0]; rfl

@[simp] private theorem relMsbBitTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t a j : RelPV1Term c₁) :
    (relMsbBitTerm t a j).rename r = relMsbBitTerm (t.rename r) (a.rename r) (j.rename r) := by
  rw [← relPV1Term_subst_var, relMsbBitTerm_subst_loc,
    relPV1Term_subst_var, relPV1Term_subst_var, relPV1Term_subst_var]

@[simp] private theorem relMsbPrefixTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t a j : RelPV1Term c₁) :
    (relMsbPrefixTerm t a j).rename r =
      relMsbPrefixTerm (t.rename r) (a.rename r) (j.rename r) := by
  rw [← relPV1Term_subst_var, relMsbPrefixTerm_subst_loc,
    relPV1Term_subst_var, relPV1Term_subst_var, relPV1Term_subst_var]

@[simp] private theorem relFlipMsbZeroTailTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t a j : RelPV1Term c₁) :
    (relFlipMsbZeroTailTerm t a j).rename r =
      relFlipMsbZeroTailTerm (t.rename r) (a.rename r) (j.rename r) := by
  rw [← relPV1Term_subst_var, relFlipMsbZeroTailTerm_subst_loc,
    relPV1Term_subst_var, relPV1Term_subst_var, relPV1Term_subst_var]

private theorem liftPureTerm_zero_loc {ctx c₂ : Nat} (σ : Fin ctx → RelPV1Term c₂) :
    (liftPureTerm zeroTerm).subst σ = relZeroTerm := by
  simp only [zeroTerm, liftPureTerm, liftPureToRel, RelPV1Term.subst, relZeroTerm]
  exact congrArg (RelPV1Term.app (RelPV1Func.zero 0)) (funext fun z => z.elim0)

private theorem liftPureTerm_one_loc {ctx c₂ : Nat} (σ : Fin ctx → RelPV1Term c₂) :
    (liftPureTerm oneTerm).subst σ = relOneTerm := by
  simp only [oneTerm, s1Term, liftPureTerm, liftPureToRel, RelPV1Term.subst, relOneTerm, relS1Term]
  apply congrArg (RelPV1Term.app RelPV1Func.s1); funext _
  exact liftPureTerm_zero_loc σ

private theorem relHier_msbBitZero {ctx : Nat} (t j : RelPV1Term ctx) :
    RelHierAx ctx (.neg (.eq (relMsbBitTerm t relZeroTerm j) relOneTerm)) := by
  let σ : Fin 2 → RelPV1Term ctx := relVec2 t j
  have h := RelHierBasicAx.ofPure σ (.msbBitZero (.var 0) (.var 1))
  have heq : (liftPureForm (.neg (.eq (msbBitTerm (.var 0) zeroTerm (.var 1)) oneTerm))).subst σ =
      .neg (.eq (relMsbBitTerm t relZeroTerm j) relOneTerm) := by
    simp only [liftPureForm, RelBussForm.subst, RelBussForm.neg.injEq, RelBussForm.eq.injEq]
    refine ⟨?_, liftPureTerm_one_loc σ⟩
    simp only [msbBitTerm, liftPureTerm, RelPV1Term.subst, relMsbBitTerm]
    apply congrArg (RelPV1Term.app (liftPureToRel msbBitFunc)); funext q
    cases q using Fin.cases with
    | zero => rfl
    | succ s => cases s using Fin.cases with
      | zero => exact liftPureTerm_zero_loc σ
      | succ r => rw [Subsingleton.elim r 0]; rfl
  rw [← heq]; exact .hier h

private theorem relHier_msbBitBool {ctx : Nat} (t a j : RelPV1Term ctx) :
    RelHierAx ctx (.disj (.eq (relMsbBitTerm t a j) relZeroTerm)
      (.eq (relMsbBitTerm t a j) relOneTerm)) := by
  let σ : Fin 3 → RelPV1Term ctx := relVec3 t a j
  have h := RelHierBasicAx.ofPure σ (.msbBitBool (.var 0) (.var 1) (.var 2))
  have heq : (liftPureForm (.disj (.eq (msbBitTerm (.var 0) (.var 1) (.var 2)) zeroTerm)
      (.eq (msbBitTerm (.var 0) (.var 1) (.var 2)) oneTerm))).subst σ =
      .disj (.eq (relMsbBitTerm t a j) relZeroTerm)
        (.eq (relMsbBitTerm t a j) relOneTerm) := by
    simp only [liftPureForm, RelBussForm.subst, RelBussForm.disj.injEq, RelBussForm.eq.injEq]
    have hbit : (liftPureTerm (msbBitTerm (.var 0) (.var 1) (.var 2))).subst σ =
        relMsbBitTerm t a j := by
      simp only [msbBitTerm, liftPureTerm, RelPV1Term.subst, relMsbBitTerm]
      apply congrArg (RelPV1Term.app (liftPureToRel msbBitFunc)); funext q
      cases q using Fin.cases with
      | zero => rfl
      | succ s => cases s using Fin.cases with
        | zero => rfl
        | succ r => rw [Subsingleton.elim r 0]; rfl
    exact ⟨⟨hbit, liftPureTerm_zero_loc σ⟩, ⟨hbit, liftPureTerm_one_loc σ⟩⟩
  rw [← heq]; exact .hier h

private theorem liftPureTerm_msb_helpers {ctx c₂ : Nat} (σ : Fin ctx → RelPV1Term c₂)
    (t a j : PV1Term false ctx) :
    ((liftPureTerm (allOnesTerm t)).subst σ = relAllOnesTerm ((liftPureTerm t).subst σ)) ∧
    ((liftPureTerm (bitLenTerm t)).subst σ = relBitLenTerm ((liftPureTerm t).subst σ)) ∧
    ((liftPureTerm (BoundedArithmeticCollapseCore.succTerm t)).subst σ =
      relSuccTerm ((liftPureTerm t).subst σ)) ∧
    ((liftPureTerm (msbBitTerm t a j)).subst σ =
      relMsbBitTerm ((liftPureTerm t).subst σ) ((liftPureTerm a).subst σ)
        ((liftPureTerm j).subst σ)) ∧
    ((liftPureTerm (msbPrefixTerm t a j)).subst σ =
      relMsbPrefixTerm ((liftPureTerm t).subst σ) ((liftPureTerm a).subst σ)
        ((liftPureTerm j).subst σ)) ∧
    ((liftPureTerm (flipMsbZeroTailTerm t a j)).subst σ =
      relFlipMsbZeroTailTerm ((liftPureTerm t).subst σ) ((liftPureTerm a).subst σ)
        ((liftPureTerm j).subst σ)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bitLenTerm, liftPureTerm, RelPV1Term.subst, relBitLenTerm]
  · simp only [BoundedArithmeticCollapseCore.succTerm, liftPureTerm, RelPV1Term.subst, relSuccTerm]
  · simp only [msbBitTerm, liftPureTerm, RelPV1Term.subst, relMsbBitTerm]
    apply congrArg (RelPV1Term.app (liftPureToRel msbBitFunc)); funext q
    cases q using Fin.cases with
    | zero => rfl
    | succ s => cases s using Fin.cases with
      | zero => rfl
      | succ r => rw [Subsingleton.elim r 0]; rfl
  · simp only [msbPrefixTerm, liftPureTerm, RelPV1Term.subst, relMsbPrefixTerm]
    apply congrArg (RelPV1Term.app (liftPureToRel msbPrefixFunc)); funext q
    cases q using Fin.cases with
    | zero => rfl
    | succ s => cases s using Fin.cases with
      | zero => rfl
      | succ r => rw [Subsingleton.elim r 0]; rfl
  · simp only [flipMsbZeroTailTerm, liftPureTerm, RelPV1Term.subst, relFlipMsbZeroTailTerm]
    apply congrArg (RelPV1Term.app (liftPureToRel flipMsbZeroTailFunc)); funext q
    cases q using Fin.cases with
    | zero => rfl
    | succ s => cases s using Fin.cases with
      | zero => rfl
      | succ r => rw [Subsingleton.elim r 0]; rfl

private theorem relHier_flipMsbLeAllOnes {ctx : Nat} (t a j : RelPV1Term ctx) :
    RelHierAx ctx (.impl (.conj (.le a (relAllOnesTerm t)) (.le j (relBitLenTerm t)))
      (.le (relFlipMsbZeroTailTerm t a j) (relAllOnesTerm t))) := by
  let σ : Fin 3 → RelPV1Term ctx := relVec3 t a j
  have h := RelHierBasicAx.ofPure σ (.flipMsbLeAllOnes (.var 0) (.var 1) (.var 2))
  have hl := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 2)
  have hs0 : (liftPureTerm (.var 0)).subst σ = t := rfl
  have hs1 : (liftPureTerm (.var 1)).subst σ = a := rfl
  have hs2 : (liftPureTerm (.var 2)).subst σ = j := rfl
  have heq : (liftPureForm (.impl (.conj (.le (.var 1) (allOnesTerm (.var 0)))
      (.le (.var 2) (bitLenTerm (.var 0))))
      (.le (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2)) (allOnesTerm (.var 0))))).subst σ =
      .impl (.conj (.le a (relAllOnesTerm t)) (.le j (relBitLenTerm t)))
        (.le (relFlipMsbZeroTailTerm t a j) (relAllOnesTerm t)) := by
    simp only [liftPureForm, RelBussForm.subst, hl.1, hl.2.1, hl.2.2.2.2.2, hs0, hs1, hs2]
  rw [← heq]; exact .hier h

private theorem relHier_flipMsbGt {ctx : Nat} (t a j : RelPV1Term ctx) :
    RelHierAx ctx (.impl (.conj (.le j (relBitLenTerm t))
      (.eq (relMsbBitTerm t a j) relZeroTerm))
      (.le (relSuccTerm a) (relFlipMsbZeroTailTerm t a j))) := by
  let σ : Fin 3 → RelPV1Term ctx := relVec3 t a j
  have h := RelHierBasicAx.ofPure σ (.flipMsbGt (.var 0) (.var 1) (.var 2))
  have hl := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 2)
  have hsu := (liftPureTerm_msb_helpers σ (.var 1) (.var 0) (.var 2)).2.2.1
  have hs0 : (liftPureTerm (.var 0)).subst σ = t := rfl
  have hs1 : (liftPureTerm (.var 1)).subst σ = a := rfl
  have hs2 : (liftPureTerm (.var 2)).subst σ = j := rfl
  have heq : (liftPureForm (.impl (.conj (.le (.var 2) (bitLenTerm (.var 0)))
      (.eq (msbBitTerm (.var 0) (.var 1) (.var 2)) zeroTerm))
      (.le (BoundedArithmeticCollapseCore.succTerm (.var 1))
        (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2))))).subst σ =
      .impl (.conj (.le j (relBitLenTerm t)) (.eq (relMsbBitTerm t a j) relZeroTerm))
        (.le (relSuccTerm a) (relFlipMsbZeroTailTerm t a j)) := by
    simp only [liftPureForm, RelBussForm.subst, hl.2.1, hl.2.2.2.1, hl.2.2.2.2.2, hsu,
      liftPureTerm_zero_loc, hs0, hs1, hs2]
  rw [← heq]; exact .hier h

private theorem relHier_flipMsbPrefixSelf {ctx : Nat} (t a j : RelPV1Term ctx) :
    RelHierAx ctx (.impl (.le j (relBitLenTerm t))
      (.eq (relMsbPrefixTerm t (relFlipMsbZeroTailTerm t a j) j)
        (relMsbPrefixTerm t a j))) := by
  let σ : Fin 3 → RelPV1Term ctx := relVec3 t a j
  have h := RelHierBasicAx.ofPure σ (.flipMsbPrefixSelf (.var 0) (.var 1) (.var 2))
  have hl := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 2)
  have hps := (liftPureTerm_msb_helpers σ (.var 0) (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2))
    (.var 2)).2.2.2.2.1
  rw [hl.2.2.2.2.2] at hps
  have hs0 : (liftPureTerm (.var 0)).subst σ = t := rfl
  have hs1 : (liftPureTerm (.var 1)).subst σ = a := rfl
  have hs2 : (liftPureTerm (.var 2)).subst σ = j := rfl
  have heq : (liftPureForm (.impl (.le (.var 2) (bitLenTerm (.var 0)))
      (.eq (msbPrefixTerm (.var 0) (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2)) (.var 2))
        (msbPrefixTerm (.var 0) (.var 1) (.var 2))))).subst σ =
      .impl (.le j (relBitLenTerm t))
        (.eq (relMsbPrefixTerm t (relFlipMsbZeroTailTerm t a j) j)
          (relMsbPrefixTerm t a j)) := by
    simp only [liftPureForm, RelBussForm.subst, hl.2.1, hl.2.2.2.2.1, hps, hs0, hs1, hs2]
  rw [← heq]; exact .hier h

private theorem relHier_flipMsbBitLt {ctx : Nat} (t a j k : RelPV1Term ctx) :
    RelHierAx ctx (.impl (.conj (.le j (relBitLenTerm t)) (.le (relSuccTerm k) j))
      (.eq (relMsbBitTerm t (relFlipMsbZeroTailTerm t a j) k) (relMsbBitTerm t a k))) := by
  let σ : Fin 4 → RelPV1Term ctx := Fin.cases t (Fin.cases a (Fin.cases j (fun _ => k)))
  have h := RelHierBasicAx.ofPure σ (.flipMsbBitLt (.var 0) (.var 1) (.var 2) (.var 3))
  have hl := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 2)
  have hlk := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 3)
  have hsu := (liftPureTerm_msb_helpers σ (.var 3) (.var 0) (.var 2)).2.2.1
  have hbs := (liftPureTerm_msb_helpers σ (.var 0) (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2))
    (.var 3)).2.2.2.1
  rw [hl.2.2.2.2.2] at hbs
  have hs0 : (liftPureTerm (.var 0)).subst σ = t := rfl
  have hs1 : (liftPureTerm (.var 1)).subst σ = a := rfl
  have hs2 : (liftPureTerm (.var 2)).subst σ = j := rfl
  have hs3 : (liftPureTerm (.var 3)).subst σ = k := rfl
  have heq : (liftPureForm (.impl (.conj (.le (.var 2) (bitLenTerm (.var 0)))
      (.le (BoundedArithmeticCollapseCore.succTerm (.var 3)) (.var 2)))
      (.eq (msbBitTerm (.var 0) (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2)) (.var 3))
        (msbBitTerm (.var 0) (.var 1) (.var 3))))).subst σ =
      .impl (.conj (.le j (relBitLenTerm t)) (.le (relSuccTerm k) j))
        (.eq (relMsbBitTerm t (relFlipMsbZeroTailTerm t a j) k) (relMsbBitTerm t a k)) := by
    simp only [liftPureForm, RelBussForm.subst, hl.2.1, hsu, hbs, hlk.2.2.2.1, hs0, hs1, hs2, hs3]
  rw [← heq]; exact .hier h

private theorem relHier_flipMsbPrefixLt {ctx : Nat} (t a j k : RelPV1Term ctx) :
    RelHierAx ctx (.impl (.conj (.le j (relBitLenTerm t)) (.le (relSuccTerm k) j))
      (.eq (relMsbPrefixTerm t (relFlipMsbZeroTailTerm t a j) k)
        (relMsbPrefixTerm t a k))) := by
  let σ : Fin 4 → RelPV1Term ctx := Fin.cases t (Fin.cases a (Fin.cases j (fun _ => k)))
  have h := RelHierBasicAx.ofPure σ (.flipMsbPrefixLt (.var 0) (.var 1) (.var 2) (.var 3))
  have hl := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 2)
  have hlk := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 3)
  have hsu := (liftPureTerm_msb_helpers σ (.var 3) (.var 0) (.var 2)).2.2.1
  have hps := (liftPureTerm_msb_helpers σ (.var 0) (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2))
    (.var 3)).2.2.2.2.1
  rw [hl.2.2.2.2.2] at hps
  have hs0 : (liftPureTerm (.var 0)).subst σ = t := rfl
  have hs1 : (liftPureTerm (.var 1)).subst σ = a := rfl
  have hs2 : (liftPureTerm (.var 2)).subst σ = j := rfl
  have hs3 : (liftPureTerm (.var 3)).subst σ = k := rfl
  have heq : (liftPureForm (.impl (.conj (.le (.var 2) (bitLenTerm (.var 0)))
      (.le (BoundedArithmeticCollapseCore.succTerm (.var 3)) (.var 2)))
      (.eq (msbPrefixTerm (.var 0) (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2)) (.var 3))
        (msbPrefixTerm (.var 0) (.var 1) (.var 3))))).subst σ =
      .impl (.conj (.le j (relBitLenTerm t)) (.le (relSuccTerm k) j))
        (.eq (relMsbPrefixTerm t (relFlipMsbZeroTailTerm t a j) k)
          (relMsbPrefixTerm t a k)) := by
    simp only [liftPureForm, RelBussForm.subst, hl.2.1, hsu, hps, hlk.2.2.2.2.1, hs0, hs1, hs2, hs3]
  rw [← heq]; exact .hier h

private theorem relHier_flipMsbBitGt {ctx : Nat} (t a j k : RelPV1Term ctx) :
    RelHierAx ctx (.impl (.conj (.le k (relBitLenTerm t)) (.le (relSuccTerm j) k))
      (.neg (.eq (relMsbBitTerm t (relFlipMsbZeroTailTerm t a j) k) relOneTerm))) := by
  let σ : Fin 4 → RelPV1Term ctx := Fin.cases t (Fin.cases a (Fin.cases j (fun _ => k)))
  have h := RelHierBasicAx.ofPure σ (.flipMsbBitGt (.var 0) (.var 1) (.var 2) (.var 3))
  have hl := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 2)
  have hlk := liftPureTerm_msb_helpers σ (.var 0) (.var 1) (.var 3)
  have hsu := (liftPureTerm_msb_helpers σ (.var 2) (.var 0) (.var 3)).2.2.1
  have hbs := (liftPureTerm_msb_helpers σ (.var 0) (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2))
    (.var 3)).2.2.2.1
  rw [hl.2.2.2.2.2] at hbs
  have hs0 : (liftPureTerm (.var 0)).subst σ = t := rfl
  have hs1 : (liftPureTerm (.var 1)).subst σ = a := rfl
  have hs2 : (liftPureTerm (.var 2)).subst σ = j := rfl
  have hs3 : (liftPureTerm (.var 3)).subst σ = k := rfl
  have heq : (liftPureForm (.impl (.conj (.le (.var 3) (bitLenTerm (.var 0)))
      (.le (BoundedArithmeticCollapseCore.succTerm (.var 2)) (.var 3)))
      (.neg (.eq (msbBitTerm (.var 0) (flipMsbZeroTailTerm (.var 0) (.var 1) (.var 2)) (.var 3))
        oneTerm)))).subst σ =
      .impl (.conj (.le k (relBitLenTerm t)) (.le (relSuccTerm j) k))
        (.neg (.eq (relMsbBitTerm t (relFlipMsbZeroTailTerm t a j) k) relOneTerm)) := by
    simp only [liftPureForm, RelBussForm.subst, hlk.2.1, hsu, hbs, liftPureTerm_one_loc,
      hs0, hs1, hs2, hs3]
  rw [← heq]; exact .hier h

/-- Two-variable substitution plugging `(p, j)` into the first two variables of a `(ctx + 2)`-ary
relativized formula while shifting the `ctx` ambient parameters by `m` into `ctx + m`. -/
def relSubstPrefixJ {ctx : Nat} (m : Nat) (p j : RelPV1Term (ctx + m)) :
    Fin (ctx + 2) → RelPV1Term (ctx + m) :=
  Fin.cases p (Fin.cases j (fun k => .var ⟨k.val + m, by omega⟩))

/-- Soundness predicate `relSoundTranscript t Q` for an adaptive `Σⁱ_b(α)`-oracle transcript `a`
(`var 0`) of length `|t| + 1`: every `1`-bit `relMsbBitTerm t a j = 1` satisfies
`Q(relMsbPrefixTerm t a j, j, x)`. -/
def relSoundTranscript {ctx : Nat} (t : RelPV1Term ctx) (Q : RelBussForm (ctx + 2)) :
    RelBussForm (ctx + 1) :=
  let t2 : RelPV1Term (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
  .allSharp (t.rename Fin.succ)
    (.impl (.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm)
      (Q.subst (relSubstPrefixJ 2 (relMsbPrefixTerm t2 (.var 1) (.var 0)) (.var 0))))

/-- Completeness predicate `relCompleteTranscript t Q` for an adaptive `Σⁱ_b(α)`-oracle transcript:
every true query `Q(relMsbPrefixTerm t a j, j, x)` has `relMsbBitTerm t a j = 1`. -/
def relCompleteTranscript {ctx : Nat} (t : RelPV1Term ctx) (Q : RelBussForm (ctx + 2)) :
    RelBussForm (ctx + 1) :=
  let t2 : RelPV1Term (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
  .allSharp (t.rename Fin.succ)
    (.impl (Q.subst (relSubstPrefixJ 2 (relMsbPrefixTerm t2 (.var 1) (.var 0)) (.var 0)))
      (.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm))

/-- Exact adaptive `Σⁱ_b(α)`-oracle transcript predicate `relExactTranscript t Q`: both sound and
complete at every query index `j ≤ |t|`. -/
def relExactTranscript {ctx : Nat} (t : RelPV1Term ctx) (Q : RelBussForm (ctx + 2)) :
    RelBussForm (ctx + 1) :=
  .conj (relSoundTranscript t Q) (relCompleteTranscript t Q)

/-- `relSoundTranscript t Q` stays in `Σⁱ_b(α)` whenever `Q ∈ Σⁱ_b(α)`. -/
theorem isRelSigmaKb_relSoundTranscript {i ctx : Nat} (t : RelPV1Term ctx)
    (Q : RelBussForm (ctx + 2)) (hQ : IsRelSigmaKb i Q = true) :
    IsRelSigmaKb i (relSoundTranscript t Q) = true := by
  dsimp only [relSoundTranscript]
  rw [isRelSigmaKb_allSharp_eq, isRelSigmaKb_impl_eq, Bool.and_eq_true, isRelSigmaKb_subst]
  exact ⟨isRelLowerKb_of_isRelSigma0b i rfl, hQ⟩

/-- `relExactTranscript t Q` belongs to `Σⁱ⁺¹_b(α)` whenever `Q ∈ Σⁱ_b(α)`. -/
theorem isRelSigmaKb_relExactTranscript {i ctx : Nat} (t : RelPV1Term ctx)
    (Q : RelBussForm (ctx + 2)) (hQ : IsRelSigmaKb i Q = true) :
    IsRelSigmaKb (i + 1) (relExactTranscript t Q) = true := by
  dsimp only [relExactTranscript, relCompleteTranscript]
  rw [isRelSigmaKb_conj_eq, isRelSigmaKb_allSharp_eq, isRelSigmaKb_impl_eq, Bool.and_eq_true,
    Bool.and_eq_true, isRelLowerKb_subst]
  exact ⟨isRelSigmaKb_succ i (isRelSigmaKb_relSoundTranscript t Q hQ),
    isRelLowerKb_succ_of_isRelSigmaKb hQ, isRelSigmaKb_of_isRelSigma0b (i + 1) rfl⟩

/-- Standard-model semantics of `relExactTranscript t Q` across every oracle `α : Oracle`: bit `j`
of `a` (from MSB) equals `1` iff `Q` holds on the strict prefix of `a` before query `j`. -/
theorem relSat_relExactTranscript_iff (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat)
    (t : RelPV1Term ctx) (Q : RelBussForm (ctx + 2)) :
    RelSat α (consEnv a ρ) (relExactTranscript t Q) ↔
      ∀ j ≤ bitLen (evalRelTerm α ρ t),
        ((a / 2 ^ (bitLen (evalRelTerm α ρ t) - j)) % 2 = 1 ↔
          RelSat α (consEnv (a / 2 ^ (bitLen (evalRelTerm α ρ t) - j + 1)) (consEnv j ρ)) Q) := by
  have hQ_ev : ∀ j : Nat,
      RelSat α (consEnv j (consEnv a ρ))
        (Q.subst (relSubstPrefixJ 2
          (relMsbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) (.var 0))) ↔
      RelSat α (consEnv (a / 2 ^ (bitLen (evalRelTerm α ρ t) - j + 1)) (consEnv j ρ)) Q := by
    intro j
    rw [relSat_subst]
    have hce : (fun k => evalRelTerm α (consEnv j (consEnv a ρ))
        (relSubstPrefixJ 2 (relMsbPrefixTerm ((t.rename Fin.succ).rename Fin.succ)
          (.var 1) (.var 0)) (.var 0) k)) =
        consEnv (a / 2 ^ (bitLen (evalRelTerm α ρ t) - j + 1)) (consEnv j ρ) := by
      funext k; cases k using Fin.cases with
      | zero =>
          simp only [relSubstPrefixJ, Fin.cases_zero, evalRelTerm_relMsbPrefix, evalRelTerm,
            consEnv_zero]
          have ht : evalRelTerm α (consEnv j (consEnv a ρ)) ((t.rename Fin.succ).rename Fin.succ) =
              evalRelTerm α ρ t := by simp only [evalRelTerm_rename, consEnv_succ]
          rw [ht]; rfl
      | succ q => cases q using Fin.cases <;> rfl
    rw [hce]
  have hbit_ev : ∀ j : Nat,
      evalRelTerm α (consEnv j (consEnv a ρ))
        (relMsbBitTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) =
      (a / 2 ^ (bitLen (evalRelTerm α ρ t) - j)) % 2 := by
    intro j
    simp only [evalRelTerm_relMsbBit]
    have ht : evalRelTerm α (consEnv j (consEnv a ρ)) ((t.rename Fin.succ).rename Fin.succ) =
        evalRelTerm α ρ t := by simp only [evalRelTerm_rename, consEnv_succ]
    rw [ht]; rfl
  have ht_ev : evalRelTerm α (consEnv a ρ) (t.rename Fin.succ) = evalRelTerm α ρ t := by
    simp only [evalRelTerm_rename, consEnv_succ]
  simp only [relExactTranscript, relSoundTranscript, relCompleteTranscript, RelSat, ht_ev, hbit_ev,
    evalRelTerm_one, hQ_ev]
  exact ⟨fun ⟨hS, hC⟩ j hj => ⟨hS j hj, hC j hj⟩,
    fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩⟩

/-- Uniqueness of the exact adaptive `Σⁱ_b(α)`-oracle transcript `a ≤ relAllOnesTerm t` in `Nat`
across every oracle `α : Oracle`. -/
theorem relExactTranscript_unique (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) (Q : RelBussForm (ctx + 2)) {a₁ a₂ : Nat}
    (ha₁ : a₁ ≤ evalRelTerm α ρ (relAllOnesTerm t))
    (ha₂ : a₂ ≤ evalRelTerm α ρ (relAllOnesTerm t))
    (h1 : RelSat α (consEnv a₁ ρ) (relExactTranscript t Q))
    (h2 : RelSat α (consEnv a₂ ρ) (relExactTranscript t Q)) : a₁ = a₂ := by
  set L := bitLen (evalRelTerm α ρ t)
  rw [relSat_relExactTranscript_iff] at h1 h2
  have hpref : ∀ m ≤ L + 1, a₁ / 2 ^ (L + 1 - m) = a₂ / 2 ^ (L + 1 - m) := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [Nat.sub_zero]
        have hlt1 : a₁ < 2 ^ (L + 1) := by
          rw [evalRelTerm_relAllOnes] at ha₁
          change a₁ ≤ 2 ^ (L + 1) - 1 at ha₁
          have hp := Nat.two_pow_pos (L + 1); omega
        have hlt2 : a₂ < 2 ^ (L + 1) := by
          rw [evalRelTerm_relAllOnes] at ha₂
          change a₂ ≤ 2 ^ (L + 1) - 1 at ha₂
          have hp := Nat.two_pow_pos (L + 1); omega
        rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hdiv1 : (a₁ / 2 ^ (L - m)) / 2 = a₁ / 2 ^ (L + 1 - m) := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
        have hdiv2 : (a₂ / 2 ^ (L - m)) / 2 = a₂ / 2 ^ (L + 1 - m) := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
        have hbit_iff : ((a₁ / 2 ^ (L - m)) % 2 = 1) ↔ ((a₂ / 2 ^ (L - m)) % 2 = 1) := by
          rw [h1 m (by omega), h2 m (by omega)]
          have heqP : L - m + 1 = L + 1 - m := by omega
          rw [heqP, hprev]
        have hmod : (a₁ / 2 ^ (L - m)) % 2 = (a₂ / 2 ^ (L - m)) % 2 := by
          have hb1 : (a₁ / 2 ^ (L - m)) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hb2 : (a₂ / 2 ^ (L - m)) % 2 < 2 := Nat.mod_lt _ (by omega)
          omega
        have hsub : L + 1 - (m + 1) = L - m := by omega
        rw [hsub]
        have h1eq := Nat.div_add_mod (a₁ / 2 ^ (L - m)) 2
        have h2eq := Nat.div_add_mod (a₂ / 2 ^ (L - m)) 2
        omega
  have hfin := hpref (L + 1) (Nat.le_refl _)
  simpa only [Nat.sub_self, Nat.pow_zero, Nat.div_one] using hfin

private theorem relSoundTranscript_substOne {ctx : Nat} (t : RelPV1Term ctx)
    (Q : RelBussForm (ctx + 2)) (u : RelPV1Term ctx) :
    (relSoundTranscript t Q).subst (relSubstOne u) =
      .allSharp t (.impl (.eq (relMsbBitTerm (t.rename Fin.succ) (u.rename Fin.succ) (.var 0))
          relOneTerm)
        (Q.subst (relSubstPrefixJ 1
          (relMsbPrefixTerm (t.rename Fin.succ) (u.rename Fin.succ) (.var 0)) (.var 0)))) := by
  have ht2 : ((t.rename Fin.succ).rename Fin.succ).subst (liftRelSubst (relSubstOne u)) =
      t.rename Fin.succ := by
    rw [relPV1Term_subst_liftRelSubst_rename_succ, relPV1Term_substOne_rename_loc]
  have hQSub : (Q.subst (relSubstPrefixJ 2
      (relMsbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) (.var 0))).subst
      (liftRelSubst (relSubstOne u)) =
      Q.subst (relSubstPrefixJ 1
        (relMsbPrefixTerm (t.rename Fin.succ) (u.rename Fin.succ) (.var 0)) (.var 0)) := by
    rw [relBussForm_subst_subst]; congr 1; funext k; cases k using Fin.cases with
    | zero =>
        simp only [relSubstPrefixJ, Fin.cases_zero, relMsbPrefixTerm_subst_loc, ht2,
          RelPV1Term.subst]; rfl
    | succ q => cases q using Fin.cases <;> rfl
  simp only [relSoundTranscript, RelBussForm.subst, relPV1Term_substOne_rename_loc,
    relMsbBitTerm_subst_loc, ht2, relOneTerm_subst_loc, hQSub]
  rfl

/-- **Buss (`Contemp. Math.` 106, 1990) / Krajíček (1995, Lemma 7.2.2) Lexicographically Maximal
Adaptive `Σⁱ_b(α)`-Oracle Transcript in `Tⁱ₂(α)` (`ti2Conserv_proves_relLexMaxTranscript`):**
For EVERY level `i ≥ 1`, every term `t`, and every adaptive `Σⁱ_b(α)` query predicate `Q`,
`Ti2ConservProof i` formally derives the existence of an exact adaptive `Σⁱ_b(α)`-oracle
transcript `∃ a ≤ relAllOnesTerm t, relExactTranscript t Q`. -/
def ti2Conserv_proves_relLexMaxTranscript {i ctx : Nat} (hi : 1 ≤ i)
    (t : RelPV1Term ctx) (Q : RelBussForm (ctx + 2)) (hQ : IsRelSigmaKb i Q = true) :
    Ti2ConservProof i [] [.exB (relAllOnesTerm t) (relExactTranscript t Q)] := by
  have hSoundSig : IsRelSigmaKb i (relSoundTranscript t Q) = true :=
    isRelSigmaKb_relSoundTranscript t Q hQ
  have hExactSig : IsRelSigmaKb (i + 1) (relExactTranscript t Q) = true :=
    isRelSigmaKb_relExactTranscript t Q hQ
  have hGoalSig : IsRelSigmaKb (i + 1) (.exB (relAllOnesTerm t) (relExactTranscript t Q)) = true := by
    rw [isRelSigmaKb_exB_succ_eq]; exact hExactSig
  -- Step 1: `a = 0` is trivially a sound transcript via `relHier_msbBitZero`.
  have hExSound : Ti2ConservProof i [] [.exB (relAllOnesTerm t) (relSoundTranscript t Q)] := by
    apply RelLKBProof.exBR relZeroTerm (by omega) (allRelSigmaKb_nil_loc _ _)
      (.basicAx (.basic (.leZero (relAllOnesTerm t))) List.mem_cons_self)
    rw [relSoundTranscript_substOne]
    apply RelLKBProof.allSharpR (by
        rw [isRelSigmaKb_impl_eq, Bool.and_eq_true, isRelSigmaKb_subst]
        exact ⟨isRelLowerKb_of_isRelSigma0b (i + 1) rfl, isRelSigmaKb_succ i hQ⟩)
      (allRelSigmaKb_nil_loc _ _)
    apply RelLKBProof.implR (isRelLowerKb_of_isRelSigma0b (i + 1) rfl)
    rw [relZeroTerm_rename_loc]
    exact RelLKBProof.cut (.neg (.eq (relMsbBitTerm (t.rename Fin.succ) relZeroTerm (.var 0))
        relOneTerm))
      (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
      (.basicAx (relHier_msbBitZero (t.rename Fin.succ) (.var 0)) List.mem_cons_self)
      (.negL (isRelLowerKb_of_isRelSigma0b (i + 1) rfl)
        (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
  -- Step 2: Cut with `ti2Conserv_proves_relSigmaKb_max` for the lex-maximal sound transcript.
  have hMax := ti2Conserv_proves_relSigmaKb_max hi (relAllOnesTerm t) (relSoundTranscript t Q) hSoundSig
  have hExMax : Ti2ConservProof i []
      [relMaxWitnessForm_i (relAllOnesTerm t) (relSoundTranscript t Q)] :=
    .cut (.exB (relAllOnesTerm t) (relSoundTranscript t Q))
      (by rw [isRelSigmaKb_exB_succ_eq]; exact isRelSigmaKb_succ i hSoundSig)
      (.weaken (fun _ hg => hg) (fun _ hd => by
          rcases List.mem_cons.mp hd with rfl | h'; exact List.mem_cons_self; cases h')
        (allRelSigmaKb_cons_loc
          (by rw [isRelSigmaKb_exB_succ_eq]; exact isRelSigmaKb_succ i hSoundSig)
          (allRelSigmaKb_nil_loc _ _)) hExSound)
      hMax
  apply RelLKBProof.cut (relMaxWitnessForm_i (relAllOnesTerm t) (relSoundTranscript t Q))
    (isRelSigmaKb_relMaxWitnessForm_i hi (relAllOnesTerm t) (relSoundTranscript t Q) hSoundSig)
    (.weaken (fun _ hg => hg) (fun _ hd => by
        rcases List.mem_cons.mp hd with rfl | h'; exact List.mem_cons_self; cases h')
      (allRelSigmaKb_cons_loc
        (isRelSigmaKb_relMaxWitnessForm_i hi (relAllOnesTerm t) (relSoundTranscript t Q) hSoundSig)
        (allRelSigmaKb_nil_loc _ _)) hExMax)
  -- Step 3: Unpack the maximal sound transcript `a = var 0` and prove `relExactTranscript t Q`.
  dsimp only [relMaxWitnessForm_i]
  apply RelLKBProof.exBL (by omega)
  rw [List.map_nil, List.map_cons, List.map_nil]
  have hGoal1_sig : IsRelSigmaKb (i + 1)
      ((RelBussForm.exB (relAllOnesTerm t) (relExactTranscript t Q)).rename Fin.succ) = true := by
    rw [isRelSigmaKb_rename]; exact hGoalSig
  have hΔG1 : AllRelSigmaKb (i + 1)
      [(RelBussForm.exB (relAllOnesTerm t) (relExactTranscript t Q)).rename Fin.succ] :=
    allRelSigmaKb_cons_loc hGoal1_sig (allRelSigmaKb_nil_loc _ _)
  apply RelLKBProof.weaken
    (Γ₁ := [.conj (relSoundTranscript t Q) (.allB ((relAllOnesTerm t).rename Fin.succ)
        (.impl (.le (relSuccTerm (.var 1)) (.var 0))
          (relDualNegK ((relSoundTranscript t Q).rename relShift1Ren)))),
      .le (.var 0) ((relAllOnesTerm t).rename Fin.succ)])
    (Δ₁ := [(RelBussForm.exB (relAllOnesTerm t) (relExactTranscript t Q)).rename Fin.succ])
    (fun _ hg => by
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hg' with rfl | h'; exact List.mem_cons_self; cases h')
    (fun _ hd => hd) hΔG1
  apply RelLKBProof.conjL
  apply RelLKBProof.exBR (.var 0) (by omega) (allRelSigmaKb_nil_loc _ _)
    (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
  rw [relBussForm_substOne_var0_liftRen]
  apply RelLKBProof.conjR (allRelSigmaKb_nil_loc _ _)
    (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_succ i hSoundSig))
  -- Prove `relCompleteTranscript t Q`.
  dsimp only [relCompleteTranscript]
  let t2 : RelPV1Term (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
  let qAt : RelBussForm (ctx + 2) :=
    Q.subst (relSubstPrefixJ 2 (relMsbPrefixTerm t2 (.var 1) (.var 0)) (.var 0))
  apply RelLKBProof.allSharpR (by
      rw [isRelSigmaKb_impl_eq, Bool.and_eq_true, isRelLowerKb_subst]
      exact ⟨isRelLowerKb_succ_of_isRelSigmaKb hQ, isRelSigmaKb_of_isRelSigma0b (i + 1) rfl⟩)
    (allRelSigmaKb_nil_loc _ _)
  apply RelLKBProof.implR (by rw [isRelLowerKb_subst]; exact isRelLowerKb_succ_of_isRelSigmaKb hQ)
  apply RelLKBProof.cut (.disj (.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relZeroTerm)
      (.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm))
    (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
    (.basicAx (relHier_msbBitBool t2 (.var 1) (.var 0)) List.mem_cons_self)
  apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
    (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
  swap
  · exact .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
  · let zTerm : RelPV1Term (ctx + 2) := relFlipMsbZeroTailTerm t2 (.var 1) (.var 0)
    have hΔ1 : AllRelSigmaKb (i + 1) [.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm] :=
      allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl) (allRelSigmaKb_nil_loc _ _)
    have hAllOnes2 : ((relAllOnesTerm t).rename Fin.succ).rename Fin.succ = relAllOnesTerm t2 := rfl
    have hPiMax : IsRelPiKb i (.impl (.le (relSuccTerm (.var 1)) (.var 0))
        (relDualNegK ((relSoundTranscript t Q).rename relShift1Ren))) = true := by
      have hR := isRelPiKb_relDualNegK (k := i) (φ := (relSoundTranscript t Q).rename relShift1Ren)
        (by rw [isRelSigmaKb_rename]; exact hSoundSig)
      cases i with
      | zero => omega
      | succ k => cases k with
        | zero =>
            rw [show (0 : Nat) + 1 = 1 from rfl, isRelPiKb_one, IsRelPi1b, Bool.and_eq_true]
            exact ⟨rfl, hR⟩
        | succ m =>
            rw [isRelPiKb_impl_succ2, Bool.and_eq_true]
            exact ⟨isRelLowerKb_of_isRelSigma0b (m + 2) rfl, hR⟩
    let maxA' : RelBussForm (ctx + 2) :=
      (RelBussForm.allB ((relAllOnesTerm t).rename Fin.succ)
        (.impl (.le (relSuccTerm (.var 1)) (.var 0))
          (relDualNegK ((relSoundTranscript t Q).rename relShift1Ren)))).rename Fin.succ
    apply RelLKBProof.weaken
      (Γ₁ := [maxA', .eq (relMsbBitTerm t2 (.var 1) (.var 0)) relZeroTerm, qAt,
        .le (.var 0) (relBitLenTerm t2), (relSoundTranscript t Q).rename Fin.succ,
        .le (.var 1) (relAllOnesTerm t2)])
      (Δ₁ := [.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm])
      (fun _ hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg'' with rfl | hg'''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hg''' with rfl | hg4
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hg4 with rfl | hg5
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    List.mem_cons_self))
                · rcases List.mem_cons.mp hg5 with rfl | h'
                  · have hleA : RelBussForm.le (.var 1) (relAllOnesTerm t2) =
                        (RelBussForm.le (.var 0) ((relAllOnesTerm t).rename Fin.succ)).rename Fin.succ := by
                      simp only [RelBussForm.rename, hAllOnes2]; rfl
                    rw [hleA]
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                  · cases h')
      (fun _ hd => hd) hΔ1
    have hMaxA'_eq : maxA' = .allB (relAllOnesTerm t2)
        ((RelBussForm.impl (.le (relSuccTerm (.var 1)) (.var 0))
          (relDualNegK ((relSoundTranscript t Q).rename relShift1Ren))).rename (liftRen Fin.succ)) := by
      simp only [maxA', RelBussForm.rename, hAllOnes2]
    rw [hMaxA'_eq]
    apply RelLKBProof.allBL (fLvl := i + 1) zTerm (by omega)
      (by rw [isRelPiKb_rename]; exact hPiMax) hΔ1
    · exact relLKB_hierImpl hΔ1 (relHier_flipMsbLeAllOnes t2 (.var 1) (.var 0))
        (.conjR hΔ1
          (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))
            List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
          (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
    · let soundZ : RelBussForm (ctx + 2) :=
        .allSharp t2 (.impl (.eq (relMsbBitTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0))
            relOneTerm)
          (Q.subst (relSubstPrefixJ 3
            (relMsbPrefixTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0)) (.var 0))))
      have hSubZ : (((RelBussForm.impl (.le (relSuccTerm (.var 1)) (.var 0))
          (relDualNegK ((relSoundTranscript t Q).rename relShift1Ren))).rename (liftRen Fin.succ))).subst
          (relSubstOne zTerm) = .impl (.le (relSuccTerm (.var 1)) zTerm) (relDualNegK soundZ) := by
        have hSZ : (((relSoundTranscript t Q).rename relShift1Ren).rename (liftRen Fin.succ)).subst
            (relSubstOne zTerm) = soundZ := by
          rw [relBussForm_rename_rename, relBussForm_subst_rename]
          have hσ : (fun r => relSubstOne zTerm (liftRen Fin.succ (relShift1Ren r))) =
              Fin.cases zTerm (fun k => .var k.succ.succ) := by
            funext r; cases r using Fin.cases <;> rfl
          rw [hσ]
          dsimp only [relSoundTranscript, soundZ, RelBussForm.subst]
          have htSub : (t.rename Fin.succ).subst (Fin.cases zTerm (fun k => .var k.succ.succ)) = t2 := by
            rw [relPV1Term_subst_rename]
            have hf : (fun j : Fin ctx =>
                Fin.cases zTerm (fun k => RelPV1Term.var (ctx := ctx + 2) k.succ.succ) j.succ) =
                fun k => RelPV1Term.var k.succ.succ := rfl
            rw [hf, relPV1Term_subst_var]; dsimp only [t2]; rw [relPV1Term_rename_rename]
          have ht2Sub : ((t.rename Fin.succ).rename Fin.succ).subst
              (liftRelSubst (Fin.cases zTerm (fun k => .var k.succ.succ))) = t2.rename Fin.succ := by
            simp only [relPV1Term_rename_rename, relPV1Term_subst_rename, t2]
            have hf : (fun j : Fin ctx =>
                liftRelSubst (Fin.cases zTerm (fun k => RelPV1Term.var (ctx := ctx + 2) k.succ.succ))
                  j.succ.succ) = fun k => RelPV1Term.var k.succ.succ.succ := rfl
            rw [hf, relPV1Term_subst_var]
          have hprefSub : (relMsbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)).subst
              (liftRelSubst (Fin.cases zTerm (fun k => .var k.succ.succ))) =
              relMsbPrefixTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0) := by
            simp only [relMsbPrefixTerm_subst_loc, ht2Sub, RelPV1Term.subst]; rfl
          have hQSub : (Q.subst (relSubstPrefixJ 2
              (relMsbPrefixTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1) (.var 0)) (.var 0))).subst
              (liftRelSubst (Fin.cases zTerm (fun k => .var k.succ.succ))) =
              Q.subst (relSubstPrefixJ 3
                (relMsbPrefixTerm (t2.rename Fin.succ) (zTerm.rename Fin.succ) (.var 0)) (.var 0)) := by
            rw [relBussForm_subst_subst]; congr 1; funext k; cases k using Fin.cases with
            | zero => exact hprefSub
            | succ q => cases q using Fin.cases <;> rfl
          have h0_sub : liftRelSubst (Fin.cases zTerm (fun k => RelPV1Term.var (ctx := ctx + 2) k.succ.succ))
              0 = RelPV1Term.var 0 := rfl
          have h1_sub : liftRelSubst (Fin.cases zTerm (fun k => RelPV1Term.var (ctx := ctx + 2) k.succ.succ))
              1 = zTerm.rename Fin.succ := rfl
          simp only [RelBussForm.allSharp.injEq, RelBussForm.impl.injEq, RelBussForm.eq.injEq,
            relMsbBitTerm_subst_loc, relOneTerm_subst_loc, RelPV1Term.subst,
            h0_sub, h1_sub, htSub, ht2Sub, hQSub, and_self]
        simp only [RelBussForm.subst, RelBussForm.rename, relDualNegK_rename, relDualNegK_subst,
          RelBussForm.impl.injEq, RelBussForm.le.injEq, hSZ, relSuccTerm_rename_loc,
          relSuccTerm_subst_loc, RelPV1Term.rename, RelPV1Term.subst, true_and, and_true]
        exact ⟨rfl, rfl⟩
      rw [hSubZ]
      apply RelLKBProof.implL (isRelLowerKb_of_isRelSigma0b (i + 1) rfl)
      · exact relLKB_hierImpl hΔ1 (relHier_flipMsbGt t2 (.var 1) (.var 0))
          (.conjR hΔ1
            (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
            (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
      · have hSoundZSig : IsRelSigmaKb i soundZ = true := by
          dsimp only [soundZ]
          rw [isRelSigmaKb_allSharp_eq, isRelSigmaKb_impl_eq, Bool.and_eq_true, isRelSigmaKb_subst]
          exact ⟨isRelLowerKb_of_isRelSigma0b i rfl, hQ⟩
        apply (lkb_relDualNegK_rules hi soundZ hSoundZSig).2 hΔ1
        dsimp only [soundZ]
        apply RelLKBProof.allSharpR (by
            rw [isRelSigmaKb_impl_eq, Bool.and_eq_true, isRelSigmaKb_subst]
            exact ⟨isRelLowerKb_of_isRelSigma0b (i + 1) rfl, isRelSigmaKb_succ i hQ⟩) hΔ1
        apply RelLKBProof.implR (isRelLowerKb_of_isRelSigma0b (i + 1) rfl)
        let t3 : RelPV1Term (ctx + 3) := t2.rename Fin.succ
        let z3 : RelPV1Term (ctx + 3) := zTerm.rename Fin.succ
        have hz3_eq : z3 = relFlipMsbZeroTailTerm t3 (.var 2) (.var 1) := by
          simp only [z3, zTerm, relFlipMsbZeroTailTerm_rename_loc, t3, RelPV1Term.rename]; rfl
        have hΔ3 : AllRelSigmaKb (i + 1) (List.map (RelBussForm.rename Fin.succ)
            [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) :=
          allRelSigmaKb_map_rename Fin.succ hΔ1
        let Γbase : List (RelBussForm (ctx + 3)) :=
          RelBussForm.eq (relMsbBitTerm t3 z3 (.var 0)) relOneTerm ::
          RelBussForm.le (.var 0) (relBitLenTerm t3) ::
          List.map (RelBussForm.rename Fin.succ)
            [.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relZeroTerm, qAt,
             .le (.var 0) (relBitLenTerm t2), (relSoundTranscript t Q).rename Fin.succ,
             .le (.var 1) (relAllOnesTerm t2)]
        apply RelLKBProof.cut (.disj (.le (.var 1) (.var 0)) (.le (relSuccTerm (.var 0)) (.var 1)))
          (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
          (.basicAx (.arith (.ltSucc (.var 1) (.var 0))) List.mem_cons_self)
        apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
          (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
        · -- Case `j ≤ k`: split on `k ≤ j ∨ succ j ≤ k`.
          apply RelLKBProof.cut (.disj (.le (.var 0) (.var 1)) (.le (relSuccTerm (.var 1)) (.var 0)))
            (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
            (.basicAx (.arith (.ltSucc (.var 0) (.var 1))) List.mem_cons_self)
          apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
            (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
          · -- Subcase `k = j`.
            let Γeq : List (RelBussForm (ctx + 3)) :=
              RelBussForm.le (.var 0) (.var 1) :: RelBussForm.le (.var 1) (.var 0) :: Γbase
            have hQatRen : qAt.rename Fin.succ =
                Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 (.var 2) (.var 1)) (.var 1)) := by
              dsimp only [qAt]; rw [relBussForm_rename_subst]; congr 1
              funext r; cases r using Fin.cases with
              | zero =>
                  simp only [relSubstPrefixJ, Fin.cases_zero, relMsbPrefixTerm_rename_loc,
                    t3, RelPV1Term.rename]; rfl
              | succ q => cases q using Fin.cases <;> rfl
            have hQ1 : Ti2ConservProof i Γeq
                (Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 z3 (.var 1)) (.var 1)) ::
                  List.map (RelBussForm.rename Fin.succ)
                    [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) := by
              have hFsub : ∀ u : RelPV1Term (ctx + 3),
                  (Q.subst (relSubstPrefixJ 4 (.var 0) (.var 2))).subst (relSubstOne u) =
                    Q.subst (relSubstPrefixJ 3 u (.var 1)) := by
                intro u; rw [relBussForm_subst_subst]; congr 1
                funext r; cases r using Fin.cases with
                | zero => rfl
                | succ q => cases q using Fin.cases <;> rfl
              rw [← hFsub]
              exact relLKB_cutEqSubstR hΔ3 (relMsbPrefixTerm t3 (.var 2) (.var 1))
                (relMsbPrefixTerm t3 z3 (.var 1)) (Q.subst (relSubstPrefixJ 4 (.var 0) (.var 2)))
                (by rw [isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hQ)
                (by
                  apply RelLKBProof.weaken (Γ₁ := Γeq)
                    (Δ₁ := .eq (relMsbPrefixTerm t3 (.var 2) (.var 1))
                        (relMsbPrefixTerm t3 z3 (.var 1)) ::
                      List.map (RelBussForm.rename Fin.succ)
                        [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm])
                    (fun _ hg => hg) (fun _ hd => hd)
                    (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl) hΔ3)
                  exact relLKB_eqSymm hΔ3 _ _ (by
                    rw [hz3_eq]
                    have hjLe : RelBussForm.le (.var 1) (relBitLenTerm t3) =
                        (RelBussForm.le (.var 0) (relBitLenTerm t2)).rename Fin.succ := by
                      simp only [RelBussForm.rename, relBitLenTerm_rename_loc, t3, RelPV1Term.rename]
                      rfl
                    exact relLKB_hierImpl hΔ3 (relHier_flipMsbPrefixSelf t3 (.var 2) (.var 1))
                      (by
                        rw [hjLe]
                        exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
                          List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))))
                (by
                  rw [hFsub, ← hQatRen]
                  exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                    List.mem_cons_self
                    (by rw [isRelSigmaKb_rename, isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hQ))
            have hFsub2 : ∀ u : RelPV1Term (ctx + 3),
                (Q.subst (relSubstPrefixJ 4
                  (relMsbPrefixTerm (t3.rename Fin.succ) (z3.rename Fin.succ) (.var 0)) (.var 0))).subst
                  (relSubstOne u) = Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 z3 u) u) := by
              intro u; rw [relBussForm_subst_subst]; congr 1
              funext r; cases r using Fin.cases with
              | zero =>
                  simp only [relSubstPrefixJ, Fin.cases_zero, relMsbPrefixTerm_subst_loc,
                    relPV1Term_substOne_rename_loc, RelPV1Term.subst]; rfl
              | succ q => cases q using Fin.cases <;> rfl
            have hEqJK3 : Ti2ConservProof i Γeq
                (.eq (.var 1) (.var 0) ::
                  List.map (RelBussForm.rename Fin.succ)
                    [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) :=
              relLKB_eqSymm hΔ3 (.var 0) (.var 1)
                (relLKB_leAntisym hΔ3 (.var 0) (.var 1)
                  (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
                  (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                    (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
            have hStep2 := relLKB_cutEqSubstR hΔ3 (.var 1) (.var 0)
              (Q.subst (relSubstPrefixJ 4
                (relMsbPrefixTerm (t3.rename Fin.succ) (z3.rename Fin.succ) (.var 0)) (.var 0)))
              (by rw [isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hQ) hEqJK3 (by rw [hFsub2]; exact hQ1)
            rwa [hFsub2] at hStep2
          · -- Subcase `succ j ≤ k`.
            let Γgt : List (RelBussForm (ctx + 3)) :=
              RelBussForm.le (relSuccTerm (.var 1)) (.var 0) :: RelBussForm.le (.var 1) (.var 0) :: Γbase
            have hΔQ : AllRelSigmaKb (i + 1)
                (Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 z3 (.var 0)) (.var 0)) ::
                  List.map (RelBussForm.rename Fin.succ)
                    [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) :=
              allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hQ) hΔ3
            have hNegBit : Ti2ConservProof i Γgt
                (.neg (.eq (relMsbBitTerm t3 z3 (.var 0)) relOneTerm) ::
                  Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 z3 (.var 0)) (.var 0)) ::
                  List.map (RelBussForm.rename Fin.succ)
                    [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) := by
              have hNeg : Ti2ConservProof i Γgt
                  (.neg (.eq (relMsbBitTerm t3 (relFlipMsbZeroTailTerm t3 (.var 2) (.var 1)) (.var 0))
                      relOneTerm) ::
                    Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 z3 (.var 0)) (.var 0)) ::
                    List.map (RelBussForm.rename Fin.succ)
                      [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) :=
                relLKB_hierImpl hΔQ (relHier_flipMsbBitGt t3 (.var 2) (.var 1) (.var 0))
                  (.conjR hΔQ
                    (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      List.mem_cons_self)))
                      List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
                    (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
              rwa [← hz3_eq] at hNeg
            exact .cut (.neg (.eq (relMsbBitTerm t3 z3 (.var 0)) relOneTerm))
              (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl) hNegBit
              (.negL (isRelLowerKb_of_isRelSigma0b (i + 1) rfl)
                (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
        · -- Case `succ k ≤ j`.
          let Γlt : List (RelBussForm (ctx + 3)) :=
            RelBussForm.le (relSuccTerm (.var 0)) (.var 1) :: Γbase
          have hjLe : RelBussForm.le (.var 1) (relBitLenTerm t3) =
              (RelBussForm.le (.var 0) (relBitLenTerm t2)).rename Fin.succ := by
            simp only [RelBussForm.rename, relBitLenTerm_rename_loc, t3, RelPV1Term.rename]; rfl
          have hPrefEq : Ti2ConservProof i Γlt
              (.eq (relMsbPrefixTerm t3 z3 (.var 0)) (relMsbPrefixTerm t3 (.var 2) (.var 0)) ::
                List.map (RelBussForm.rename Fin.succ)
                  [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) := by
            rw [hz3_eq]
            exact relLKB_hierImpl hΔ3 (relHier_flipMsbPrefixLt t3 (.var 2) (.var 1) (.var 0))
              (.conjR hΔ3
                (by
                  rw [hjLe]
                  exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                    List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
                (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))
          have hSoundA3 : ((relSoundTranscript t Q).rename Fin.succ).rename Fin.succ =
              .allSharp t3 (.impl (.eq (relMsbBitTerm (t3.rename Fin.succ) (.var 3) (.var 0))
                  relOneTerm)
                (Q.subst (relSubstPrefixJ 4
                  (relMsbPrefixTerm (t3.rename Fin.succ) (.var 3) (.var 0)) (.var 0)))) := by
            dsimp only [relSoundTranscript, t3, t2]
            have h1_r2 : liftRen Fin.succ (liftRen Fin.succ (1 : Fin (ctx + 2))) = 3 := rfl
            simp only [RelBussForm.rename, RelBussForm.allSharp.injEq, RelBussForm.impl.injEq,
              RelBussForm.eq.injEq, relBussForm_rename_subst, relMsbBitTerm_rename_loc,
              relOneTerm_rename_loc, RelPV1Term.rename, liftRen_zero, liftRen_succ,
              relPV1Term_rename_rename, h1_r2, true_and]
            congr 1; funext r; cases r using Fin.cases with
            | zero =>
                simp only [relSubstPrefixJ, Fin.cases_zero, relMsbPrefixTerm_rename_loc,
                  RelPV1Term.rename, liftRen_zero, liftRen_succ, relPV1Term_rename_rename, h1_r2]
            | succ q => cases q using Fin.cases <;> rfl
          have hQA : Ti2ConservProof i Γlt
              (Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) ::
                List.map (RelBussForm.rename Fin.succ)
                  [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) := by
            have hΔQ' : AllRelSigmaKb (i + 1)
                (Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) ::
                  List.map (RelBussForm.rename Fin.succ)
                    [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) :=
              allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hQ) hΔ3
            have hBitA1 : Ti2ConservProof i Γlt
                (.eq (relMsbBitTerm t3 (.var 2) (.var 0)) relOneTerm ::
                  Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) ::
                  List.map (RelBussForm.rename Fin.succ)
                    [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm]) :=
              relLKB_eqTrans hΔQ' (relMsbBitTerm t3 (.var 2) (.var 0))
                (relMsbBitTerm t3 z3 (.var 0)) relOneTerm
                (relLKB_eqSymm hΔQ' _ _ (by
                  rw [hz3_eq]
                  exact relLKB_hierImpl hΔQ' (relHier_flipMsbBitLt t3 (.var 2) (.var 1) (.var 0))
                    (.conjR hΔQ'
                      (by
                        rw [hjLe]
                        exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self)))))
                          List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
                      (.ax List.mem_cons_self List.mem_cons_self
                        (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)))))
                (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                  (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
            apply RelLKBProof.weaken
              (Γ₁ := ((relSoundTranscript t Q).rename Fin.succ).rename Fin.succ :: Γlt)
              (Δ₁ := Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) ::
                List.map (RelBussForm.rename Fin.succ)
                  [RelBussForm.eq (relMsbBitTerm t2 (.var 1) (.var 0)) relOneTerm])
              (fun _ hg => by
                rcases List.mem_cons.mp hg with rfl | hg'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      List.mem_cons_self)))))
                · exact hg')
              (fun _ hd => hd) hΔQ'
            rw [hSoundA3]
            apply RelLKBProof.allSharpL (.var 0) hΔQ'
              (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
            have hInstA : (RelBussForm.impl
                (.eq (relMsbBitTerm (t3.rename Fin.succ) (.var 3) (.var 0)) relOneTerm)
                (Q.subst (relSubstPrefixJ 4
                  (relMsbPrefixTerm (t3.rename Fin.succ) (.var 3) (.var 0)) (.var 0)))).subst
                (relSubstOne (.var 0)) =
                .impl (.eq (relMsbBitTerm t3 (.var 2) (.var 0)) relOneTerm)
                  (Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 (.var 2) (.var 0)) (.var 0))) := by
              have hprefInst : (relMsbPrefixTerm (t3.rename Fin.succ) (.var 3) (.var 0)).subst
                  (relSubstOne (.var 0)) =
                  relMsbPrefixTerm t3 (.var 2) (.var 0) := by
                simp only [relMsbPrefixTerm_subst_loc, relPV1Term_substOne_rename_loc,
                  RelPV1Term.subst]; rfl
              have hQInst : (Q.subst (relSubstPrefixJ 4
                  (relMsbPrefixTerm (t3.rename Fin.succ) (.var 3) (.var 0)) (.var 0))).subst
                  (relSubstOne (.var 0)) =
                  Q.subst (relSubstPrefixJ 3 (relMsbPrefixTerm t3 (.var 2) (.var 0)) (.var 0)) := by
                rw [relBussForm_subst_subst]; congr 1; funext r; cases r using Fin.cases with
                | zero => exact hprefInst
                | succ q => cases q using Fin.cases <;> rfl
              simp only [RelBussForm.subst, relMsbBitTerm_subst_loc, relOneTerm_subst_loc,
                relPV1Term_substOne_rename_loc, RelPV1Term.subst, hQInst]; rfl
            rw [hInstA]
            apply RelLKBProof.implL (isRelLowerKb_of_isRelSigma0b (i + 1) rfl) hBitA1
            exact .ax List.mem_cons_self List.mem_cons_self
              (by rw [isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hQ)
          have hFsub3 : ∀ u : RelPV1Term (ctx + 3),
              (Q.subst (relSubstPrefixJ 4 (.var 0) (.var 1))).subst (relSubstOne u) =
                Q.subst (relSubstPrefixJ 3 u (.var 0)) := by
            intro u; rw [relBussForm_subst_subst]; congr 1
            funext r; cases r using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          have hFinal := relLKB_cutEqSubstR hΔ3 (relMsbPrefixTerm t3 (.var 2) (.var 0))
            (relMsbPrefixTerm t3 z3 (.var 0)) (Q.subst (relSubstPrefixJ 4 (.var 0) (.var 1)))
            (by rw [isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hQ)
            (relLKB_eqSymm hΔ3 _ _ hPrefEq) (by rw [hFsub3]; exact hQA)
          rwa [hFsub3] at hFinal

/-- **Relativized Buss (`Contemp. Math.` 106, 1990) `∀Σⁱ⁺¹_b(α)`-Conservativity of `Sⁱ⁺¹₂(α)`
over `Tⁱ₂(α)` (`buss_relativized_si2_succ_conservative_over_ti2`):**
For EVERY level `i ≥ 1` and EVERY oracle `α : Oracle`:
1. `Tⁱ₂(α)` over `Σⁱ⁺¹_b(α)` sequents (`Ti2ConservProof i`) embeds into `Sⁱ⁺¹₂(α)`
   (`ti2Conserv_to_s2i_succ`),
2. `Tⁱ₂(α)` formally proves `Σⁱ_b(α)-MAX` (`ti2Conserv_proves_relSigmaKb_max`),
3. `Tⁱ₂(α)` formally proves the existence of every exact adaptive `Σⁱ_b(α)`-oracle transcript
   (`ti2Conserv_proves_relLexMaxTranscript`), and
4. Every `Sⁱ⁺¹₂(α)`-provable (hence every `Ti2ConservProof i`-provable) `Σⁱ⁺¹_b(α)` sentence
   `∃ y ≤ t(x), φ(x, y)` is constructively witnessed in `FP^{Σᵖ_i(α)}`
   (`RelOraclePV1Func_i i ctx`). -/
theorem buss_relativized_si2_succ_conservative_over_ti2 (i : Nat) (hi : 1 ≤ i) :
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
          RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ) :=
  ⟨fun π => ⟨ti2Conserv_to_s2i_succ π⟩,
   fun t φ hφ => ⟨ti2Conserv_proves_relSigmaKb_max hi t φ hφ⟩,
   fun t Q hQ => ⟨ti2Conserv_proves_relLexMaxTranscript hi t Q hQ⟩,
   fun π => s2i_witnessing_fp_sigma_pred (Nat.succ_pos i) π⟩

/-- **Shared `∀Σⁱ_b(α)` / `∀Σⁱ⁺¹_b(α)` Witnessing Between `Tⁱ₂(α)` and `Sⁱ⁺¹₂(α)`
(`relTi2_and_si2_succ_same_sigma_i_b`):**
For every `i ≥ 1` and every oracle `α : Oracle`:
1. Every `T2iProof i`-provable `∀Σⁱ_b(α)` sentence lifts to `S^{i+1}_2(α)` (`t2i_le_s2i_succ`)
   and is constructively witnessed in `FP^{Σᵖ_i(α)}`, and
2. Every `Ti2ConservProof i`-provable `∀Σⁱ⁺¹_b(α)` sentence is constructively witnessed in
   `FP^{Σᵖ_i(α)}`. -/
theorem relTi2_and_si2_succ_same_sigma_i_b (i : Nat) (_hi : 1 ≤ i) :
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
          RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ) :=
  ⟨fun π => ⟨⟨t2i_le_s2i_succ π⟩, s2i_witnessing_fp_sigma_pred (Nat.succ_pos i) (t2i_le_s2i_succ π)⟩,
   fun π => s2i_witnessing_fp_sigma_pred (Nat.succ_pos i) (ti2Conserv_to_s2i_succ π)⟩

/-! ## Section 2: Derived Addition Algebra & `PLS^{Σᵖ_{i-1}(α)}` Totality Inside `Tⁱ₂(α)` -/

@[simp] private theorem relAddTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (a b : RelPV1Term c₁) :
    (relAddTerm a b).subst σ = relAddTerm (a.subst σ) (b.subst σ) := by
  simp only [relAddTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app (liftPureToRel addFunc))
  funext q; cases q using Fin.cases with
  | zero => rfl
  | succ s => rw [Subsingleton.elim s 0]; rfl

@[simp] private theorem relAddTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : RelPV1Term c₁) :
    (relAddTerm a b).rename r = relAddTerm (a.rename r) (b.rename r) := by
  rw [← relPV1Term_subst_var, relAddTerm_subst_loc, relPV1Term_subst_var, relPV1Term_subst_var]

@[simp] private theorem relPredTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t : RelPV1Term c₁) : (relPredTerm t).subst σ = relPredTerm (t.subst σ) := by
  simp only [relPredTerm, RelPV1Term.subst]

private theorem relPV1Term_subst_id_loc {ctx : Nat} : ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.subst]; congr 1; funext j; exact relPV1Term_subst_id_loc (args j)

private theorem relBussForm_subst_id_loc {ctx : Nat} :
    ∀ φ : RelBussForm ctx, φ.subst RelPV1Term.var = φ
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ RelBussForm.eq (relPV1Term_subst_id_loc t₁) (relPV1Term_subst_id_loc t₂)
  | .le t₁ t₂ => congrArg₂ RelBussForm.le (relPV1Term_subst_id_loc t₁) (relPV1Term_subst_id_loc t₂)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_id_loc φ)
  | .conj φ ψ =>
      congrArg₂ RelBussForm.conj (relBussForm_subst_id_loc φ) (relBussForm_subst_id_loc ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_id_loc φ) (relBussForm_subst_id_loc ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_id_loc φ) (relBussForm_subst_id_loc ψ)
  | .exB t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_id_loc t]
      have hl : liftRelSubst (RelPV1Term.var (ctx := ctx)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [hl, relBussForm_subst_id_loc φ]
  | .allB t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_id_loc t]
      have hl : liftRelSubst (RelPV1Term.var (ctx := ctx)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [hl, relBussForm_subst_id_loc φ]
  | .exSharp t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_id_loc t]
      have hl : liftRelSubst (RelPV1Term.var (ctx := ctx)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [hl, relBussForm_subst_id_loc φ]
  | .allSharp t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_id_loc t]
      have hl : liftRelSubst (RelPV1Term.var (ctx := ctx)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [hl, relBussForm_subst_id_loc φ]

private theorem relSubstOne_zero_loc {ctx : Nat} (u : RelPV1Term ctx) :
    (RelPV1Term.var 0 : RelPV1Term (ctx + 1)).subst (relSubstOne u) = u := rfl

private def relLKB_eqCongr {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (t₁ t₂ : RelPV1Term ctx) (u : RelPV1Term (ctx + 1))
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq t₁ t₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (u.subst (relSubstOne t₁)) (u.subst (relSubstOne t₂)) :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq ((u.subst (relSubstOne t₁)).rename Fin.succ) u
  have hsub : ∀ v : RelPV1Term ctx,
      ψ.subst (relSubstOne v) = .eq (u.subst (relSubstOne t₁)) (u.subst (relSubstOne v)) := fun v => by
    simp only [ψ, RelBussForm.subst, relPV1Term_substOne_rename_loc]
  have hres := relLKB_cutEqSubstR hΔ t₁ t₂ ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub t₁]; exact .eqRefl _ List.mem_cons_self)
  rwa [hsub t₂] at hres

private def relLKB_succCongr {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a b : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relSuccTerm a) (relSuccTerm b) :: Δ) := by
  have h := relLKB_eqCongr hΔ a b (relSuccTerm (.var 0)) heq
  simpa only [relSuccTerm_subst_loc, relSubstOne_zero_loc] using h

private def relLKB_predCongr {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a b : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq a b :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relPredTerm a) (relPredTerm b) :: Δ) := by
  have h := relLKB_eqCongr hΔ a b (relPredTerm (.var 0)) heq
  simpa only [relPredTerm_subst_loc, relSubstOne_zero_loc] using h

private def relLKB_addCongrR_loc {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a b₁ b₂ : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq b₁ b₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relAddTerm a b₁) (relAddTerm a b₂) :: Δ) := by
  have h := relLKB_eqCongr hΔ b₁ b₂ (relAddTerm (a.rename Fin.succ) (.var 0)) heq
  simpa only [relAddTerm_subst_loc, relPV1Term_substOne_rename_loc, relSubstOne_zero_loc] using h

private def relLKB_addCongrL_loc {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a₁ a₂ b : RelPV1Term ctx)
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq a₁ a₂ :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relAddTerm a₁ b) (relAddTerm a₂ b) :: Δ) := by
  have h := relLKB_eqCongr hΔ a₁ a₂ (relAddTerm (.var 0) (b.rename Fin.succ)) heq
  simpa only [relAddTerm_subst_loc, relPV1Term_substOne_rename_loc, relSubstOne_zero_loc] using h

/-- Derived right additive identity `t + 0 = t` inside `RelLKBProof` (no induction needed:
`(t + 0) + 1 = t + (0 + 1) = t + 1 = succ t`, then apply `pred`). -/
def relT2i_addZeroRight {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ) (t : RelPV1Term ctx) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relAddTerm t relZeroTerm) t :: Δ) :=
  let h1 : RelLKBProof mode fLvl indLvl Γ
      (.eq (relAddTerm (relAddTerm t relZeroTerm) relOneTerm)
           (relAddTerm t (relAddTerm relZeroTerm relOneTerm)) :: Δ) :=
    .basicAx (.arith (.addAssoc t relZeroTerm relOneTerm)) List.mem_cons_self
  let h2 : RelLKBProof mode fLvl indLvl Γ
      (.eq (relAddTerm t (relAddTerm relZeroTerm relOneTerm)) (relAddTerm t relOneTerm) :: Δ) :=
    relLKB_addCongrR_loc hΔ t _ _ (.basicAx (.arith (.addZeroLeft relOneTerm)) List.mem_cons_self)
  let h3 : RelLKBProof mode fLvl indLvl Γ
      (.eq (relAddTerm t relOneTerm) (relSuccTerm t) :: Δ) :=
    .basicAx (.arith (.addOneSucc t)) List.mem_cons_self
  let h4 : RelLKBProof mode fLvl indLvl Γ
      (.eq (relSuccTerm (relAddTerm t relZeroTerm))
           (relAddTerm (relAddTerm t relZeroTerm) relOneTerm) :: Δ) :=
    relLKB_eqSymm hΔ _ _ (.basicAx (.arith (.addOneSucc (relAddTerm t relZeroTerm))) List.mem_cons_self)
  let hSuccEq := relLKB_eqTrans hΔ _ _ _ h4 (relLKB_eqTrans hΔ _ _ _ h1 (relLKB_eqTrans hΔ _ _ _ h2 h3))
  let hp := relLKB_predCongr hΔ _ _ hSuccEq
  relLKB_eqTrans hΔ _ _ _
    (relLKB_eqSymm hΔ _ _ (.basicAx (.basic (.predSucc (relAddTerm t relZeroTerm))) List.mem_cons_self))
    (relLKB_eqTrans hΔ _ _ _ hp (.basicAx (.basic (.predSucc t)) List.mem_cons_self))

/-- Derived right successor law `a + succ b = succ (a + b)` inside `RelLKBProof`. -/
def relT2i_addSuccRight {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ) (a b : RelPV1Term ctx) :
    RelLKBProof mode fLvl indLvl Γ (.eq (relAddTerm a (relSuccTerm b)) (relSuccTerm (relAddTerm a b)) :: Δ) :=
  let h1 : RelLKBProof mode fLvl indLvl Γ
      (.eq (relAddTerm a (relSuccTerm b)) (relAddTerm a (relAddTerm b relOneTerm)) :: Δ) :=
    relLKB_addCongrR_loc hΔ a (relSuccTerm b) (relAddTerm b relOneTerm)
      (relLKB_eqSymm hΔ _ _ (.basicAx (.arith (.addOneSucc b)) List.mem_cons_self))
  let h2 : RelLKBProof mode fLvl indLvl Γ
      (.eq (relAddTerm a (relAddTerm b relOneTerm)) (relAddTerm (relAddTerm a b) relOneTerm) :: Δ) :=
    relLKB_eqSymm hΔ _ _ (.basicAx (.arith (.addAssoc a b relOneTerm)) List.mem_cons_self)
  let h3 : RelLKBProof mode fLvl indLvl Γ
      (.eq (relAddTerm (relAddTerm a b) relOneTerm) (relSuccTerm (relAddTerm a b)) :: Δ) :=
    .basicAx (.arith (.addOneSucc (relAddTerm a b))) List.mem_cons_self
  relLKB_eqTrans hΔ _ _ _ h1 (relLKB_eqTrans hΔ _ _ _ h2 h3)

/-- Derived `1 + t = t + 1` via linear `Σ⁰_b(α)-IND` inside `RelLKBProof .ind`. -/
def relT2i_addOneComm {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (t : RelPV1Term ctx) :
    RelLKBProof .ind fLvl indLvl Γ (.eq (relAddTerm relOneTerm t) (relAddTerm t relOneTerm) :: Δ) := by
  let φ : RelBussForm (ctx + 1) := .eq (relAddTerm relOneTerm (.var 0)) (relAddTerm (.var 0) relOneTerm)
  have hφ0 : IsRelSigmaKb indLvl φ = true := isRelSigmaKb_of_isRelSigma0b indLvl rfl
  have hsub : ∀ u : RelPV1Term ctx,
      φ.subst (relSubstOne u) = .eq (relAddTerm relOneTerm u) (relAddTerm u relOneTerm) := fun u => by
    simp only [φ, RelBussForm.subst, relAddTerm_subst_loc, relOneTerm_subst_loc]; rfl
  have hBase : RelLKBProof .ind fLvl indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) := by
    rw [hsub relZeroTerm]
    exact relLKB_eqTrans hΔ _ _ _
      (relT2i_addZeroRight hΔ relOneTerm)
      (relLKB_eqSymm hΔ _ _ (.basicAx (.arith (.addZeroLeft relOneTerm)) List.mem_cons_self))
  have hStep : RelLKBProof .ind fLvl indLvl
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) := by
    have hsubS : φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
        .eq (relAddTerm relOneTerm (relSuccTerm (.var 0)))
            (relAddTerm (relSuccTerm (.var 0)) relOneTerm) := by
      simp only [φ, RelBussForm.subst, relAddTerm_subst_loc, relOneTerm_subst_loc,
        relSuccTerm_subst_loc]; rfl
    rw [hsubS]
    let Γ' := φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ)
    have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) := allRelSigmaKb_map_rename Fin.succ hΔ
    have hIH : RelLKBProof .ind fLvl indLvl Γ' (φ :: Δ.map (·.rename Fin.succ)) :=
      .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
    have h1 : RelLKBProof .ind fLvl indLvl Γ'
        (.eq (relAddTerm relOneTerm (relSuccTerm (.var 0)))
             (relSuccTerm (relAddTerm relOneTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) :=
      relT2i_addSuccRight hΔ' relOneTerm (.var 0)
    have h2 : RelLKBProof .ind fLvl indLvl Γ'
        (.eq (relSuccTerm (relAddTerm relOneTerm (.var 0)))
             (relSuccTerm (relAddTerm (.var 0) relOneTerm)) :: Δ.map (·.rename Fin.succ)) :=
      relLKB_succCongr hΔ' _ _ hIH
    have h3 : RelLKBProof .ind fLvl indLvl Γ'
        (.eq (relSuccTerm (relAddTerm (.var 0) relOneTerm))
             (relSuccTerm (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) :=
      relLKB_succCongr hΔ' _ _ (.basicAx (.arith (.addOneSucc (.var 0))) List.mem_cons_self)
    have h4 : RelLKBProof .ind fLvl indLvl Γ'
        (.eq (relSuccTerm (relSuccTerm (.var 0)))
             (relAddTerm (relSuccTerm (.var 0)) relOneTerm) :: Δ.map (·.rename Fin.succ)) :=
      relLKB_eqSymm hΔ' _ _ (.basicAx (.arith (.addOneSucc (relSuccTerm (.var 0)))) List.mem_cons_self)
    exact relLKB_eqTrans hΔ' _ _ _ h1 (relLKB_eqTrans hΔ' _ _ _ h2 (relLKB_eqTrans hΔ' _ _ _ h3 h4))
  have hind := RelLKBProof.ind φ t rfl hφ0 hΔ hBase hStep
  rwa [hsub t] at hind

/-- Derived `succ (a + b) = succ a + b` inside `RelLKBProof .ind`. -/
def relT2i_succAddEqAddSuccLeft {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (a b : RelPV1Term ctx) :
    RelLKBProof .ind fLvl indLvl Γ
      (.eq (relSuccTerm (relAddTerm a b)) (relAddTerm (relSuccTerm a) b) :: Δ) :=
  let h1 : RelLKBProof .ind fLvl indLvl Γ
      (.eq (relSuccTerm (relAddTerm a b)) (relAddTerm (relAddTerm a b) relOneTerm) :: Δ) :=
    relLKB_eqSymm hΔ _ _ (.basicAx (.arith (.addOneSucc (relAddTerm a b))) List.mem_cons_self)
  let h2 : RelLKBProof .ind fLvl indLvl Γ
      (.eq (relAddTerm (relAddTerm a b) relOneTerm) (relAddTerm a (relAddTerm b relOneTerm)) :: Δ) :=
    .basicAx (.arith (.addAssoc a b relOneTerm)) List.mem_cons_self
  let h3 : RelLKBProof .ind fLvl indLvl Γ
      (.eq (relAddTerm a (relAddTerm b relOneTerm)) (relAddTerm a (relAddTerm relOneTerm b)) :: Δ) :=
    relLKB_addCongrR_loc hΔ a _ _ (relLKB_eqSymm hΔ _ _ (relT2i_addOneComm hΔ b))
  let h4 : RelLKBProof .ind fLvl indLvl Γ
      (.eq (relAddTerm a (relAddTerm relOneTerm b)) (relAddTerm (relAddTerm a relOneTerm) b) :: Δ) :=
    relLKB_eqSymm hΔ _ _ (.basicAx (.arith (.addAssoc a relOneTerm b)) List.mem_cons_self)
  let h5 : RelLKBProof .ind fLvl indLvl Γ
      (.eq (relAddTerm (relAddTerm a relOneTerm) b) (relAddTerm (relSuccTerm a) b) :: Δ) :=
    relLKB_addCongrL_loc hΔ _ _ b (.basicAx (.arith (.addOneSucc a)) List.mem_cons_self)
  relLKB_eqTrans hΔ _ _ _ h1 (relLKB_eqTrans hΔ _ _ _ h2 (relLKB_eqTrans hΔ _ _ _ h3
    (relLKB_eqTrans hΔ _ _ _ h4 h5)))

/-- Derived `a + succ b = succ a + b` inside `RelLKBProof .ind`. -/
def relT2i_addSuccRightToLeft {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (a b : RelPV1Term ctx) :
    RelLKBProof .ind fLvl indLvl Γ
      (.eq (relAddTerm a (relSuccTerm b)) (relAddTerm (relSuccTerm a) b) :: Δ) :=
  relLKB_eqTrans hΔ _ _ _ (relT2i_addSuccRight hΔ a b) (relT2i_succAddEqAddSuccLeft hΔ a b)

/-- Derived commutativity `a + b = b + a` via linear `Σ⁰_b(α)-IND` inside `RelLKBProof .ind`. -/
def relT2i_addComm {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (a b : RelPV1Term ctx) :
    RelLKBProof .ind fLvl indLvl Γ (.eq (relAddTerm a b) (relAddTerm b a) :: Δ) := by
  let φ : RelBussForm (ctx + 1) :=
    .eq (relAddTerm (a.rename Fin.succ) (.var 0)) (relAddTerm (.var 0) (a.rename Fin.succ))
  have hφ0 : IsRelSigmaKb indLvl φ = true := isRelSigmaKb_of_isRelSigma0b indLvl rfl
  have hsub : ∀ u : RelPV1Term ctx,
      φ.subst (relSubstOne u) = .eq (relAddTerm a u) (relAddTerm u a) := fun u => by
    simp only [φ, RelBussForm.subst, relAddTerm_subst_loc, relPV1Term_substOne_rename_loc]; rfl
  have hBase : RelLKBProof .ind fLvl indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) := by
    rw [hsub relZeroTerm]
    exact relLKB_eqTrans hΔ _ _ _
      (relT2i_addZeroRight hΔ a)
      (relLKB_eqSymm hΔ _ _ (.basicAx (.arith (.addZeroLeft a)) List.mem_cons_self))
  have hStep : RelLKBProof .ind fLvl indLvl
      (φ :: .le (relSuccTerm (.var 0)) (b.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) := by
    have hsubS : φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
        .eq (relAddTerm (a.rename Fin.succ) (relSuccTerm (.var 0)))
            (relAddTerm (relSuccTerm (.var 0)) (a.rename Fin.succ)) := by
      have ha : (a.rename Fin.succ).subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
          a.rename Fin.succ := by
        rw [relPV1Term_subst_rename]; exact relPV1Term_subst_var Fin.succ a
      simp only [φ, RelBussForm.subst, relAddTerm_subst_loc, relSuccTerm_subst_loc, ha]; rfl
    rw [hsubS]
    let Γ' := φ :: .le (relSuccTerm (.var 0)) (b.rename Fin.succ) :: Γ.map (·.rename Fin.succ)
    have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) := allRelSigmaKb_map_rename Fin.succ hΔ
    have hIH : RelLKBProof .ind fLvl indLvl Γ' (φ :: Δ.map (·.rename Fin.succ)) :=
      .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
    have h1 : RelLKBProof .ind fLvl indLvl Γ'
        (.eq (relAddTerm (a.rename Fin.succ) (relSuccTerm (.var 0)))
             (relSuccTerm (relAddTerm (a.rename Fin.succ) (.var 0))) :: Δ.map (·.rename Fin.succ)) :=
      relT2i_addSuccRight hΔ' (a.rename Fin.succ) (.var 0)
    have h2 : RelLKBProof .ind fLvl indLvl Γ'
        (.eq (relSuccTerm (relAddTerm (a.rename Fin.succ) (.var 0)))
             (relSuccTerm (relAddTerm (.var 0) (a.rename Fin.succ))) :: Δ.map (·.rename Fin.succ)) :=
      relLKB_succCongr hΔ' _ _ hIH
    have h3 : RelLKBProof .ind fLvl indLvl Γ'
        (.eq (relSuccTerm (relAddTerm (.var 0) (a.rename Fin.succ)))
             (relAddTerm (relSuccTerm (.var 0)) (a.rename Fin.succ)) :: Δ.map (·.rename Fin.succ)) :=
      relT2i_succAddEqAddSuccLeft hΔ' (.var 0) (a.rename Fin.succ)
    exact relLKB_eqTrans hΔ' _ _ _ h1 (relLKB_eqTrans hΔ' _ _ _ h2 h3)
  have hind := RelLKBProof.ind φ b rfl hφ0 hΔ hBase hStep
  rwa [hsub b] at hind

/-- Derived monotonicity `a ≤ b ⊢ a + c ≤ b + c` via linear `Σ⁰_b(α)-IND` inside `RelLKBProof .ind`. -/
def relT2i_addMonoLeft {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (a b c : RelPV1Term ctx)
    (hle : RelLKBProof .ind fLvl indLvl Γ (.le a b :: Δ)) :
    RelLKBProof .ind fLvl indLvl Γ (.le (relAddTerm a c) (relAddTerm b c) :: Δ) := by
  let φ : RelBussForm (ctx + 1) :=
    .le (relAddTerm (a.rename Fin.succ) (.var 0)) (relAddTerm (b.rename Fin.succ) (.var 0))
  have hφ0 : IsRelSigmaKb indLvl φ = true := isRelSigmaKb_of_isRelSigma0b indLvl rfl
  have hsub : ∀ u : RelPV1Term ctx,
      φ.subst (relSubstOne u) = .le (relAddTerm a u) (relAddTerm b u) := fun u => by
    simp only [φ, RelBussForm.subst, relAddTerm_subst_loc, relPV1Term_substOne_rename_loc]; rfl
  have hBase : RelLKBProof .ind fLvl indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) := by
    rw [hsub relZeroTerm]
    exact relLKB_leOfEqLeft hΔ (relLKB_eqSymm hΔ _ _ (relT2i_addZeroRight hΔ a))
      (relLKB_leOfEqRight hΔ (relLKB_eqSymm hΔ _ _ (relT2i_addZeroRight hΔ b)) hle)
  have hStep : RelLKBProof .ind fLvl indLvl
      (φ :: .le (relSuccTerm (.var 0)) (c.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) := by
    have hsubS : φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
        .le (relAddTerm (a.rename Fin.succ) (relSuccTerm (.var 0)))
            (relAddTerm (b.rename Fin.succ) (relSuccTerm (.var 0))) := by
      have hren : ∀ t : RelPV1Term ctx,
          (t.rename Fin.succ).subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
            t.rename Fin.succ := fun t => by
        rw [relPV1Term_subst_rename]; exact relPV1Term_subst_var Fin.succ t
      simp only [φ, RelBussForm.subst, relAddTerm_subst_loc, relSuccTerm_subst_loc, hren]; rfl
    rw [hsubS]
    let Γ' := φ :: .le (relSuccTerm (.var 0)) (c.rename Fin.succ) :: Γ.map (·.rename Fin.succ)
    have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) := allRelSigmaKb_map_rename Fin.succ hΔ
    have hIH : RelLKBProof .ind fLvl indLvl Γ' (φ :: Δ.map (·.rename Fin.succ)) :=
      .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
    have hMono : RelLKBProof .ind fLvl indLvl Γ'
        (.le (relSuccTerm (relAddTerm (a.rename Fin.succ) (.var 0)))
             (relSuccTerm (relAddTerm (b.rename Fin.succ) (.var 0))) :: Δ.map (·.rename Fin.succ)) :=
      relLKB_hierImpl hΔ'
        (.basic (.leMonoSucc (relAddTerm (a.rename Fin.succ) (.var 0))
          (relAddTerm (b.rename Fin.succ) (.var 0)))) hIH
    exact relLKB_leOfEqLeft hΔ'
      (relLKB_eqSymm hΔ' _ _ (relT2i_addSuccRight hΔ' (a.rename Fin.succ) (.var 0)))
      (relLKB_leOfEqRight hΔ'
        (relLKB_eqSymm hΔ' _ _ (relT2i_addSuccRight hΔ' (b.rename Fin.succ) (.var 0))) hMono)
  have hind := RelLKBProof.ind φ c rfl hφ0 hΔ hBase hStep
  rwa [hsub c] at hind

/-- Derived `a ≤ a + b` inside `RelLKBProof .ind`. -/
def relT2i_addLeLeft {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) (a b : RelPV1Term ctx) :
    RelLKBProof .ind fLvl indLvl Γ (.le a (relAddTerm a b) :: Δ) := by
  have h1 : RelLKBProof .ind fLvl indLvl Γ (.le (relAddTerm relZeroTerm a) (relAddTerm b a) :: Δ) :=
    relT2i_addMonoLeft hΔ relZeroTerm b a (.basicAx (.basic (.leZero b)) List.mem_cons_self)
  have h2 := relLKB_leOfEqLeft hΔ (.basicAx (.arith (.addZeroLeft a)) List.mem_cons_self) h1
  exact relLKB_leOfEqRight hΔ (relT2i_addComm hΔ b a) h2

/-- Syntactic relativized `PLS^{Σᵖ_{i-1}(α)}` instance over `RelPV1Term` and `RelBussForm`:
- `feasible s` is an `IsRelLowerKb i` predicate (`Σᵖ_{i-1}(α)`-decidable / `Δ^b_i(α)`),
- `initTerm` is provably bounded by `solBound`, `costBound`, and `feasible` inside `Tⁱ₂(α)`. -/
structure RelSyntacticPLSInstance (i ctx : Nat) where
  solBound : RelPV1Term ctx
  costBound : RelPV1Term ctx
  initTerm : RelPV1Term ctx
  costTerm : RelPV1Term (ctx + 1)
  nextTerm : RelPV1Term (ctx + 1)
  feasible : RelBussForm (ctx + 1)
  hFeas : IsRelLowerKb i feasible = true
  hInitBound : T2iProof i [] [.le initTerm solBound]
  hInitCost : T2iProof i [] [.le (costTerm.subst (relSubstOne initTerm)) costBound]
  hInitFeas : T2iProof i [] [feasible.subst (relSubstOne initTerm)]

/-- Local-optimum formula `localOpt(s)` in context `ctx + 1` (`.var 0 = s`):
`feasible(s) ∧ (feasible(next s) → next s ≤ solBound → cost(s) ≤ cost(next s))`. -/
def RelSyntacticPLSInstance.localOpt {i ctx : Nat} (inst : RelSyntacticPLSInstance i ctx) :
    RelBussForm (ctx + 1) :=
  .conj inst.feasible
    (.impl (inst.feasible.subst (relSubstZeroInPlace inst.nextTerm))
      (.impl (.le inst.nextTerm (inst.solBound.rename Fin.succ))
        (.le inst.costTerm (inst.costTerm.subst (relSubstZeroInPlace inst.nextTerm)))))

/-- Whenever `1 ≤ i`, `inst.localOpt` is syntactically `IsRelSigmaKb i`. -/
theorem RelSyntacticPLSInstance.isRelSigmaKb_localOpt {i ctx : Nat} (hi : 1 ≤ i)
    (inst : RelSyntacticPLSInstance i ctx) :
    IsRelSigmaKb i inst.localOpt = true := by
  dsimp only [RelSyntacticPLSInstance.localOpt]
  have hF : IsRelLowerKb i inst.feasible = true := inst.hFeas
  cases i with
  | zero => omega
  | succ lvl =>
      cases lvl with
      | zero =>
          change IsRelSigma0b inst.feasible = true at hF
          simp only [isRelSigmaKb_conj_eq, isRelSigmaKb_impl_eq, Bool.and_eq_true]
          refine ⟨isRelSigmaKb_of_isRelLowerKb hF,
            isRelLowerKb_of_isRelSigma0b 1 (by rw [isRelSigma0b_subst]; exact hF),
            isRelLowerKb_of_isRelSigma0b 1 rfl, isRelSigmaKb_of_isRelSigma0b 1 rfl⟩
      | succ m =>
          simp only [isRelSigmaKb_conj_eq, isRelSigmaKb_impl_eq, Bool.and_eq_true]
          refine ⟨isRelSigmaKb_of_isRelLowerKb hF,
            by rw [isRelLowerKb_subst_loc]; exact hF,
            isRelLowerKb_of_isRelSigma0b (m + 2) rfl, isRelSigmaKb_of_isRelSigma0b (m + 2) rfl⟩

/-- Standard-model local optimality predicate for `RelSyntacticPLSInstance` under oracle `α`. -/
def RelSyntacticPLSInstance.IsLocalOptimum {i ctx : Nat} (inst : RelSyntacticPLSInstance i ctx)
    (α : Oracle) (ρ : Fin ctx → Nat) (s : Nat) : Prop :=
  s ≤ evalRelTerm α ρ inst.solBound ∧ RelSat α (consEnv s ρ) inst.localOpt

private theorem relPV1Term_rename_subst_loc {a b c : Nat} (σ : Fin a → RelPV1Term b)
    (r : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.rename, RelPV1Term.subst]; congr 1; funext j
      exact relPV1Term_rename_subst_loc σ r (args j)

private theorem relBussForm_subst_var_loc {a b : Nat} (r : Fin a → Fin b) (φ : RelBussForm a) :
    φ.subst (fun i => RelPV1Term.var (r i)) = φ.rename r := by
  rw [← relBussForm_subst_id_loc (φ.rename r), relBussForm_subst_rename]

private theorem isRelLowerKb_rename_loc {k c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    {φ : RelBussForm c₁} : IsRelLowerKb k (φ.rename r) = IsRelLowerKb k φ := by
  rw [← relBussForm_subst_var_loc]; exact isRelLowerKb_subst_loc _

private theorem relPV1Term_subst_lift_relShift1 {ctx : Nat} (u : RelPV1Term ctx)
    (t : RelPV1Term (ctx + 1)) :
    (t.rename relShift1Ren).subst (liftRelSubst (relSubstOne u)) = t := by
  rw [relPV1Term_subst_rename]
  have h : (fun j => liftRelSubst (relSubstOne u) (relShift1Ren j)) = RelPV1Term.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, relPV1Term_subst_id_loc]

private theorem relBussForm_subst_lift_relShift1 {ctx : Nat} (u : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    (φ.rename relShift1Ren).subst (liftRelSubst (relSubstOne u)) = φ := by
  rw [relBussForm_subst_rename]
  have h : (fun j => liftRelSubst (relSubstOne u) (relShift1Ren j)) = RelPV1Term.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, relBussForm_subst_id_loc]

private theorem relPV1Term_subst_lift_succ0_relShift1 {ctx : Nat} (t : RelPV1Term (ctx + 1)) :
    (t.rename relShift1Ren).subst (liftRelSubst (relSubstZeroInPlace (relSuccTerm (.var 0)))) =
      t.rename relShift1Ren := by
  rw [relPV1Term_subst_rename]
  have h : (fun i => liftRelSubst
      (relSubstZeroInPlace (relSuccTerm (RelPV1Term.var (ctx := ctx + 1) 0))) (relShift1Ren i)) =
      fun i => RelPV1Term.var (relShift1Ren i) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, relPV1Term_subst_var]

private theorem relBussForm_subst_lift_succ0_relShift1 {ctx : Nat} (φ : RelBussForm (ctx + 1)) :
    (φ.rename relShift1Ren).subst (liftRelSubst (relSubstZeroInPlace (relSuccTerm (.var 0)))) =
      φ.rename relShift1Ren := by
  rw [relBussForm_subst_rename]
  have h : (fun i => liftRelSubst
      (relSubstZeroInPlace (relSuccTerm (RelPV1Term.var (ctx := ctx + 1) 0))) (relShift1Ren i)) =
      fun i => RelPV1Term.var (relShift1Ren i) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, relBussForm_subst_var_loc]

private theorem relPV1Term_subst_next_relShift1 {ctx : Nat} (t nextT : RelPV1Term (ctx + 1)) :
    (t.subst (relSubstZeroInPlace nextT)).rename relShift1Ren =
      (t.rename relShift1Ren).subst (relSubstZeroInPlace (nextT.rename relShift1Ren)) := by
  rw [relPV1Term_rename_subst_loc, relPV1Term_subst_rename]
  congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem relBussForm_subst_next_relShift1 {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (nextT : RelPV1Term (ctx + 1)) :
    (φ.subst (relSubstZeroInPlace nextT)).rename relShift1Ren =
      (φ.rename relShift1Ren).subst (relSubstZeroInPlace (nextT.rename relShift1Ren)) := by
  rw [relBussForm_rename_subst, relBussForm_subst_rename]
  congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem relPV1Term_rename_succ_relShift1 {ctx : Nat} (u : RelPV1Term ctx) :
    (u.rename Fin.succ).rename relShift1Ren = (u.rename Fin.succ).rename Fin.succ := by
  rw [relPV1Term_rename_rename, relPV1Term_rename_rename]; rfl

/-- **Formal Totality of Relativized `PLS^{Σᵖ_{i-1}(α)}` Inside `Tⁱ₂(α)` (`relPls_i_totality_in_t2i`):**
For EVERY level `i ≥ 1` and EVERY syntactic relativized PLS instance `inst : RelSyntacticPLSInstance i ctx`,
`Tⁱ₂(α)` constructively proves `∃ s ≤ solBound, localOpt(s)` via linear `Σⁱ_b(α)-IND`. -/
def relPls_i_totality_in_t2i {i ctx : Nat} (hi : 1 ≤ i)
    (inst : RelSyntacticPLSInstance i ctx) :
    T2iProof i [] [.exB inst.solBound inst.localOpt] := by
  let B1 : RelPV1Term (ctx + 1) := inst.solBound.rename Fin.succ
  let C1 : RelPV1Term (ctx + 1) := inst.costBound.rename Fin.succ
  let B2 : RelPV1Term (ctx + 2) := B1.rename Fin.succ
  let C2 : RelPV1Term (ctx + 2) := C1.rename Fin.succ
  let feas2 : RelBussForm (ctx + 2) := inst.feasible.rename relShift1Ren
  let cost2 : RelPV1Term (ctx + 2) := inst.costTerm.rename relShift1Ren
  let next2 : RelPV1Term (ctx + 2) := inst.nextTerm.rename relShift1Ren
  let opt2 : RelBussForm (ctx + 2) := inst.localOpt.rename relShift1Ren
  let inv : RelBussForm (ctx + 1) :=
    .exB B1 (.conj feas2 (.disj (.le (relAddTerm cost2 (.var 1)) C2) opt2))
  have hinv_sig : IsRelSigmaKb i inv = true := by
    cases i with
    | zero => omega
    | succ lvl =>
        dsimp only [inv]
        rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_conj_eq, isRelSigmaKb_disj_eq,
          Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨isRelSigmaKb_of_isRelLowerKb (by rw [isRelLowerKb_rename_loc]; exact inst.hFeas),
          isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl, ?_⟩
        rw [isRelSigmaKb_rename]; exact inst.isRelSigmaKb_localOpt (Nat.succ_pos lvl)
  have hinv_sub_term : ∀ (u : RelPV1Term ctx),
      inv.subst (relSubstOne u) =
        .exB inst.solBound
          (.conj inst.feasible (.disj (.le (relAddTerm inst.costTerm (u.rename Fin.succ))
            (inst.costBound.rename Fin.succ)) inst.localOpt)) := by
    intro u
    simp only [inv, RelBussForm.subst, B1, C1, C2, feas2, cost2, opt2,
      relPV1Term_substOne_rename_loc, relBussForm_subst_lift_relShift1, relAddTerm_subst_loc,
      relPV1Term_subst_lift_relShift1]
    congr 1; congr 1; congr 1; congr 1
    · rw [relPV1Term_subst_rename, relPV1Term_subst_rename]
      have h3 : (fun j : Fin ctx =>
          liftRelSubst (relSubstOne u) (Fin.succ (Fin.succ j))) =
          fun j => RelPV1Term.var j.succ := rfl
      rw [h3, relPV1Term_subst_var]
  have hinv_sub_succ : inv.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
      .exB B1 (.conj feas2 (.disj (.le (relAddTerm cost2 (relSuccTerm (.var 1))) C2) opt2)) := by
    have hv1 : (RelPV1Term.var 1 : RelPV1Term (ctx + 2)).subst
        (liftRelSubst (relSubstZeroInPlace (relSuccTerm (.var 0)))) = relSuccTerm (.var 1) := rfl
    simp only [inv, RelBussForm.subst, B1, C1, C2, feas2, cost2, opt2,
      relBussForm_subst_lift_succ0_relShift1, relAddTerm_subst_loc,
      relPV1Term_subst_lift_succ0_relShift1]
    have hB1 : B1.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) = B1 := by
      simp only [B1, relPV1Term_subst_rename]; exact relPV1Term_subst_var Fin.succ _
    have hC2 : C2.subst (liftRelSubst (relSubstZeroInPlace (relSuccTerm (.var 0)))) = C2 := by
      simp only [C2, C1, relPV1Term_subst_rename, relPV1Term_rename_rename]
      have h : (fun j : Fin ctx =>
          liftRelSubst (relSubstZeroInPlace (relSuccTerm (RelPV1Term.var (ctx := ctx + 1) 0)))
            (Fin.succ (Fin.succ j))) = fun j => RelPV1Term.var j.succ.succ := rfl
      rw [h, relPV1Term_subst_var]
    rw [hB1, hC2, hv1]
  have hBase : T2iProof i [] [inv.subst (relSubstOne relZeroTerm)] := by
    rw [hinv_sub_term relZeroTerm]
    apply RelLKBProof.exBR inst.initTerm hi (allRelSigmaKb_nil_loc i ctx) inst.hInitBound
    have hsub0 : (RelBussForm.conj inst.feasible
        (.disj (.le (relAddTerm inst.costTerm (relZeroTerm.rename Fin.succ))
          (inst.costBound.rename Fin.succ)) inst.localOpt)).subst (relSubstOne inst.initTerm) =
        RelBussForm.conj (inst.feasible.subst (relSubstOne inst.initTerm))
          (.disj (.le (relAddTerm (inst.costTerm.subst (relSubstOne inst.initTerm)) relZeroTerm)
            inst.costBound) (inst.localOpt.subst (relSubstOne inst.initTerm))) := by
      simp only [RelBussForm.subst, relAddTerm_subst_loc, relZeroTerm_rename_loc,
        relZeroTerm_subst_loc, relPV1Term_substOne_rename_loc]
    rw [hsub0]
    apply RelLKBProof.conjR (allRelSigmaKb_nil_loc i ctx) inst.hInitFeas
    apply RelLKBProof.disjR
    have hΔ0 : AllRelSigmaKb i [inst.localOpt.subst (relSubstOne inst.initTerm)] :=
      allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst]; exact inst.isRelSigmaKb_localOpt hi)
        (allRelSigmaKb_nil_loc i ctx)
    exact relLKB_leOfEqLeft hΔ0
      (relLKB_eqSymm hΔ0 _ _ (relT2i_addZeroRight hΔ0 (inst.costTerm.subst (relSubstOne inst.initTerm))))
      (.weaken (fun _ h => h) (fun _ hm => (List.mem_cons.mp hm).elim
          (· ▸ List.mem_cons_self) (fun h' => by cases h'))
        (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b i rfl) (allRelSigmaKb_nil_loc i ctx))
        inst.hInitCost)
  have hStep : T2iProof i
      [inv, .le (relSuccTerm (.var 0)) ((relSuccTerm inst.costBound).rename Fin.succ)]
      [inv.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))] := by
    apply RelLKBProof.exBL hi
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil]
    have hGoal_ren : (inv.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))).rename Fin.succ =
        .exB B2 (.conj (feas2.rename (liftRen Fin.succ))
          (.disj (.le (relAddTerm (cost2.rename (liftRen Fin.succ)) (relSuccTerm (.var 2)))
            (C2.rename Fin.succ)) (opt2.rename (liftRen Fin.succ)))) := by
      have hs1 : (relSuccTerm (RelPV1Term.var 1 : RelPV1Term (ctx + 2))).rename (liftRen Fin.succ) =
          relSuccTerm (.var 2) := rfl
      have hC2ren : C2.rename (liftRen Fin.succ) = C2.rename Fin.succ := by
        simp only [C2, C1, relPV1Term_rename_rename]; rfl
      rw [hinv_sub_succ]
      simp only [RelBussForm.rename, relAddTerm_rename_loc, hs1, hC2ren]; rfl
    set goal := (inv.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))).rename Fin.succ
    have hgoal_sig : IsRelSigmaKb i goal = true := by
      dsimp only [goal]; rw [isRelSigmaKb_rename, isRelSigmaKb_subst]; exact hinv_sig
    have hGoal_sub : ∀ (u : RelPV1Term (ctx + 2)),
        (RelBussForm.conj (feas2.rename (liftRen Fin.succ))
          (.disj (.le (relAddTerm (cost2.rename (liftRen Fin.succ)) (relSuccTerm (.var 2)))
            (C2.rename Fin.succ)) (opt2.rename (liftRen Fin.succ)))).subst (relSubstOne u) =
        RelBussForm.conj (feas2.subst (relSubstZeroInPlace u))
          (.disj (.le (relAddTerm (cost2.subst (relSubstZeroInPlace u)) (relSuccTerm (.var 1))) C2)
            (opt2.subst (relSubstZeroInPlace u))) := by
      intro u
      have hren : ∀ (t : RelPV1Term (ctx + 2)),
          (t.rename (liftRen Fin.succ)).subst (relSubstOne u) = t.subst (relSubstZeroInPlace u) := by
        intro t; rw [relPV1Term_subst_rename]; congr 1; funext j; cases j using Fin.cases <;> rfl
      have hrenF : ∀ (ψ : RelBussForm (ctx + 2)),
          (ψ.rename (liftRen Fin.succ)).subst (relSubstOne u) = ψ.subst (relSubstZeroInPlace u) := by
        intro ψ; rw [relBussForm_subst_rename]; congr 1; funext j; cases j using Fin.cases <;> rfl
      simp only [RelBussForm.subst, hrenF, relAddTerm_subst_loc, hren, relSuccTerm_subst_loc,
        relPV1Term_substOne_rename_loc]; rfl
    let γ0 := RelBussForm.le (.var 0) B2
    let γ1 := RelBussForm.conj feas2 (.disj (.le (relAddTerm cost2 (.var 1)) C2) opt2)
    have hΔG : AllRelSigmaKb i [goal] := allRelSigmaKb_cons_loc hgoal_sig (allRelSigmaKb_nil_loc i _)
    apply RelLKBProof.weaken (Γ₁ := [γ1, γ0]) (Δ₁ := [goal])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hg' with rfl | h'; exact List.mem_cons_self; cases h')
      (fun _ hd => hd) hΔG
    apply RelLKBProof.conjL
    apply RelLKBProof.weaken (Γ₁ := [.disj (.le (relAddTerm cost2 (.var 1)) C2) opt2, feas2, γ0])
      (Δ₁ := [goal])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg'' with rfl | h'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · cases h')
      (fun _ hd => hd) hΔG
    have hopt2_sig : IsRelSigmaKb i opt2 = true := by
      rw [isRelSigmaKb_rename]; exact inst.isRelSigmaKb_localOpt hi
    have hfeas2_sig : IsRelSigmaKb i feas2 = true :=
      isRelSigmaKb_of_isRelLowerKb (by rw [isRelLowerKb_rename_loc]; exact inst.hFeas)
    have hsub_var0 : ∀ (ψ : RelBussForm (ctx + 2)),
        ψ.subst (relSubstZeroInPlace (.var 0)) = ψ := by
      intro ψ
      have h : relSubstZeroInPlace (.var 0 : RelPV1Term (ctx + 2)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h, relBussForm_subst_id_loc]
    apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b i rfl) hopt2_sig
    · have htryS : T2iProof i [.le (relAddTerm cost2 (.var 1)) C2, feas2, γ0] [opt2, goal] := by
        have hopt2_eq : opt2 = .conj feas2
            (.impl (feas2.subst (relSubstZeroInPlace next2))
              (.impl (.le next2 B2) (.le cost2 (cost2.subst (relSubstZeroInPlace next2))))) := by
          simp only [opt2, RelSyntacticPLSInstance.localOpt, RelBussForm.rename, feas2, cost2, next2,
            B2, B1, relBussForm_subst_next_relShift1, relPV1Term_subst_next_relShift1,
            relPV1Term_rename_succ_relShift1]
        rw [hopt2_eq]
        apply RelLKBProof.conjR hΔG
        · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hfeas2_sig
        · apply RelLKBProof.implR (by rw [isRelLowerKb_subst_loc, isRelLowerKb_rename_loc]; exact inst.hFeas)
          apply RelLKBProof.implR (isRelLowerKb_of_isRelSigma0b i rfl)
          apply RelLKBProof.cut (.disj (.le cost2 (cost2.subst (relSubstZeroInPlace next2)))
              (.le (relSuccTerm (cost2.subst (relSubstZeroInPlace next2))) cost2))
            (isRelSigmaKb_of_isRelSigma0b i rfl)
          · exact .basicAx (.arith (.ltSucc cost2 (cost2.subst (relSubstZeroInPlace next2))))
              List.mem_cons_self
          · apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b i rfl)
              (isRelSigmaKb_of_isRelSigma0b i rfl)
            · exact .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b i rfl)
            · apply RelLKBProof.weaken (Δ₁ := [goal]) (fun _ hg => hg)
                (fun _ hd => (List.mem_cons.mp hd).elim
                  (· ▸ List.mem_cons_of_mem _ List.mem_cons_self) (fun h' => by cases h'))
                hΔG
              rw [hGoal_ren]
              apply RelLKBProof.exBR next2 hi (allRelSigmaKb_nil_loc i _)
                (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                  (isRelSigmaKb_of_isRelSigma0b i rfl))
              rw [hGoal_sub next2]
              apply RelLKBProof.conjR (allRelSigmaKb_nil_loc i _)
                (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  List.mem_cons_self
                  (isRelSigmaKb_of_isRelLowerKb
                    (by rw [isRelLowerKb_subst_loc, isRelLowerKb_rename_loc]; exact inst.hFeas)))
              apply RelLKBProof.disjR
              have hΔ1 : AllRelSigmaKb i [opt2.subst (relSubstZeroInPlace next2)] :=
                allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst]; exact hopt2_sig)
                  (allRelSigmaKb_nil_loc i _)
              apply relLKB_leTrans hΔ1 _ (relAddTerm cost2 (.var 1)) _
              · exact relLKB_leOfEqLeft hΔ1
                  (relLKB_eqSymm hΔ1 _ _
                    (relT2i_addSuccRightToLeft hΔ1 (cost2.subst (relSubstZeroInPlace next2)) (.var 1)))
                  (relT2i_addMonoLeft hΔ1 (relSuccTerm (cost2.subst (relSubstZeroInPlace next2)))
                    cost2 (.var 1)
                    (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b i rfl)))
              · exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
                  List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b i rfl)
      apply RelLKBProof.cut opt2 hopt2_sig htryS
      rw [hGoal_ren]
      apply RelLKBProof.exBR (.var 0) hi (allRelSigmaKb_nil_loc i _)
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
          List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b i rfl))
      rw [hGoal_sub (.var 0), hsub_var0 feas2, hsub_var0 opt2]
      apply RelLKBProof.conjR (allRelSigmaKb_nil_loc i _)
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self hfeas2_sig)
      apply RelLKBProof.disjR
      exact .ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hopt2_sig
    · rw [hGoal_ren]
      apply RelLKBProof.exBR (.var 0) hi (allRelSigmaKb_nil_loc i _)
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b i rfl))
      rw [hGoal_sub (.var 0), hsub_var0 feas2, hsub_var0 opt2]
      apply RelLKBProof.conjR (allRelSigmaKb_nil_loc i _)
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hfeas2_sig)
      apply RelLKBProof.disjR
      exact .ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hopt2_sig
  have hInd : T2iProof i [] [inv.subst (relSubstOne (relSuccTerm inst.costBound))] :=
    RelLKBProof.ind inv (relSuccTerm inst.costBound) rfl hinv_sig (allRelSigmaKb_nil_loc i ctx)
      hBase hStep
  have hMainSig : IsRelSigmaKb i (.exB inst.solBound inst.localOpt) = true := by
    cases i with
    | zero => omega
    | succ lvl => rw [isRelSigmaKb_exB_succ_eq]; exact inst.isRelSigmaKb_localOpt (Nat.succ_pos lvl)
  apply RelLKBProof.cut (inv.subst (relSubstOne (relSuccTerm inst.costBound)))
    (by rw [isRelSigmaKb_subst]; exact hinv_sig)
    (relLKB_weakenR (.exB inst.solBound inst.localOpt)
      (allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst]; exact hinv_sig) (allRelSigmaKb_nil_loc i ctx))
      hInd |> fun p =>
        .weaken (fun _ h => h) (fun _ hm => (List.mem_cons.mp hm).elim
          (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          (fun h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) (fun h' => by cases h')))
          (allRelSigmaKb_cons_loc hMainSig
            (allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst]; exact hinv_sig)
              (allRelSigmaKb_nil_loc i ctx)))
          p)
  rw [hinv_sub_term (relSuccTerm inst.costBound)]
  apply RelLKBProof.exBL hi
  rw [List.map_nil, List.map_cons, List.map_nil]
  have hGoal_ren : (RelBussForm.exB inst.solBound inst.localOpt).rename Fin.succ =
      .exB B1 (inst.localOpt.rename (liftRen Fin.succ)) := rfl
  have hGoal_sig : IsRelSigmaKb i ((RelBussForm.exB inst.solBound inst.localOpt).rename Fin.succ) = true := by
    rw [isRelSigmaKb_rename]
    cases i with
    | zero => omega
    | succ lvl => rw [isRelSigmaKb_exB_succ_eq]; exact inst.isRelSigmaKb_localOpt (Nat.succ_pos lvl)
  have hΔG : AllRelSigmaKb i [(RelBussForm.exB inst.solBound inst.localOpt).rename Fin.succ] :=
    allRelSigmaKb_cons_loc hGoal_sig (allRelSigmaKb_nil_loc i _)
  apply RelLKBProof.weaken
    (Γ₁ := [.conj inst.feasible (.disj (.le (relAddTerm inst.costTerm ((relSuccTerm inst.costBound).rename Fin.succ))
      (inst.costBound.rename Fin.succ)) inst.localOpt), .le (.var 0) B1])
    (Δ₁ := [(RelBussForm.exB inst.solBound inst.localOpt).rename Fin.succ])
    (fun g hg => (List.mem_cons.mp hg).elim
      (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      (fun h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) (fun h' => by cases h')))
    (fun _ hd => hd) hΔG
  apply RelLKBProof.conjL
  apply RelLKBProof.weaken
    (Γ₁ := [.disj (.le (relAddTerm inst.costTerm ((relSuccTerm inst.costBound).rename Fin.succ)) C1)
      inst.localOpt, .le (.var 0) B1])
    (Δ₁ := [(RelBussForm.exB inst.solBound inst.localOpt).rename Fin.succ])
    (fun g hg => (List.mem_cons.mp hg).elim
      (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      (fun h => (List.mem_cons.mp h).elim
        (· ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun h' => by cases h')))
    (fun _ hd => hd) hΔG
  apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b i rfl) (inst.isRelSigmaKb_localOpt hi)
  · have hsucc_eq : (relSuccTerm inst.costBound).rename Fin.succ = relSuccTerm C1 := by
      simp only [relSuccTerm_rename_loc]; rfl
    exact RelLKBProof.cut (.neg (.le (relSuccTerm C1) C1)) (isRelSigmaKb_of_isRelSigma0b i rfl)
      (.basicAx (.basic (.succNotLeSelf C1)) List.mem_cons_self)
      (.negL (isRelLowerKb_of_isRelSigma0b i rfl)
        (relLKB_leTrans hΔG _ (relAddTerm inst.costTerm (relSuccTerm C1)) _
          (relLKB_leOfEqRight hΔG
            (relT2i_addComm hΔG (relSuccTerm C1) inst.costTerm)
            (relT2i_addLeLeft hΔG (relSuccTerm C1) inst.costTerm))
          (by
            rw [← hsucc_eq]
            exact .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b i rfl))))
  · rw [hGoal_ren]
    apply RelLKBProof.exBR (.var 0) hi (allRelSigmaKb_nil_loc i _)
      (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (isRelSigmaKb_of_isRelSigma0b i rfl))
    rw [relBussForm_substOne_var0_liftRen]
    exact .ax List.mem_cons_self List.mem_cons_self (inst.isRelSigmaKb_localOpt hi)

/-- Unrestricted-cut totality `FullT2iProof i [] [.exB inst.solBound inst.localOpt]` for every
`RelSyntacticPLSInstance i ctx` (`i ≥ 1`). -/
def fullRelPls_i_totality_in_t2i {i ctx : Nat} (hi : 1 ≤ i)
    (inst : RelSyntacticPLSInstance i ctx) :
    FullT2iProof i [] [.exB inst.solBound inst.localOpt] :=
  BussHierarchyBBAndMax.relLKB_to_fullRelLKB (relPls_i_totality_in_t2i hi inst)

/-! ## Section 3: Krajíček–Pudlák–Takeuti (`APAL` 52, 1991) Collapses (`∀ i ≥ 1`) -/

private theorem relWitnessAllK_implies_allSat_loc (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (w : Nat) (Γ : List (RelBussForm ctx)),
      relWitnessAllK α ρ w Γ = true → AllSat α ρ Γ
  | _, [], _, _, h => by cases h
  | w, _ :: Γ, h, φ, hmem => by
      simp only [relWitnessAllK, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact relWitnessBoolK_implies_relSat α ρ (fstNat w) φ h.1
      · exact relWitnessAllK_implies_allSat_loc α ρ (sndNat w) Γ h.2 φ hmem'

private def relProjAllOPV1_loc {lvl ctx : Nat} :
    ∀ {Γ : List (RelBussForm ctx)} {γ : RelBussForm ctx}, γ ∈ Γ →
      RelOraclePV1Func_i lvl (ctx + 1)
  | [], _, h => absurd h List.not_mem_nil
  | φ :: _, γ, h =>
      if heq : γ = φ then relFstOPV1_i (.proj 0)
      else .comp (relProjAllOPV1_loc (lvl := lvl) ((List.mem_cons.mp h).resolve_left heq))
        (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ))

private theorem relProjAllOPV1_loc_spec (α : Oracle) {lvl ctx : Nat} :
    ∀ {Γ : List (RelBussForm ctx)} {γ : RelBussForm ctx} (h : γ ∈ Γ)
      (ρ : Fin ctx → Nat) (w : Nat),
      relWitnessAllK α ρ w Γ = true →
      relWitnessBoolK α ρ
        (evalRelOPV1_i α (relProjAllOPV1_loc (lvl := lvl) h) (consEnv w ρ)) γ = true
  | [], _, h, _, _, _ => absurd h List.not_mem_nil
  | φ :: Γ, γ, h, ρ, w, hall => by
      simp only [relWitnessAllK, Bool.and_eq_true] at hall
      dsimp only [relProjAllOPV1_loc]
      by_cases heq : γ = φ
      · subst heq; simp only [↓reduceDIte, evalRelOPV1_i_fst, evalRelOPV1_i, consEnv_zero]
        exact hall.1
      · simp only [heq, ↓reduceDIte, evalRelOPV1_i_comp_snd_shift]
        exact relProjAllOPV1_loc_spec α ((List.mem_cons.mp h).resolve_left heq) ρ (sndNat w) hall.2

private def relRepackAllOPV1_loc {lvl ctx : Nat} :
    ∀ (Γ₁ : List (RelBussForm ctx)) {Γ₂ : List (RelBussForm ctx)},
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → RelOraclePV1Func_i lvl (ctx + 1)
  | [], _, _ => .zero (ctx + 1)
  | γ :: Γ₁, _, h =>
      relPairOPV1_i (relProjAllOPV1_loc (h γ List.mem_cons_self))
        (relRepackAllOPV1_loc Γ₁ (fun g hg => h g (List.mem_cons_of_mem _ hg)))

private theorem relRepackAllOPV1_loc_spec (α : Oracle) {lvl ctx : Nat} :
    ∀ (Γ₁ : List (RelBussForm ctx)) {Γ₂ : List (RelBussForm ctx)}
      (h : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (ρ : Fin ctx → Nat) (w : Nat),
      relWitnessAllK α ρ w Γ₂ = true →
      relWitnessAllK α ρ
        (evalRelOPV1_i α (relRepackAllOPV1_loc (lvl := lvl) Γ₁ h) (consEnv w ρ)) Γ₁ = true
  | [], _, _, _, _, _ => rfl
  | γ :: Γ₁, _, h, ρ, w, hall => by
      simp only [relRepackAllOPV1_loc, evalRelOPV1_i_pair, relWitnessAllK, fstNat_pairNat,
        sndNat_pairNat, Bool.and_eq_true]
      exact ⟨relProjAllOPV1_loc_spec α (h γ List.mem_cons_self) ρ w hall,
        relRepackAllOPV1_loc_spec α Γ₁ (fun g hg => h g (List.mem_cons_of_mem _ hg)) ρ w hall⟩

/-- Constant-round `FP^{Σᵖ_{lvl}(α)}` Student vs. honest `Πᵖ_{lvl+1}(α)` Teacher interactive
protocol (`RelKPTProtocol_i`) for a relativized `∀∃∀` sentence
`∃ y ≤ t(x), ∀ z ≤ u(x, y), ψ(z, y, x)`: in each round the Student proposes a candidate
`y = f(x, z₁, …, zⱼ)` computable in `RelOraclePV1Func_i lvl`, and either `y` is valid or any
Teacher counterexample `z ≤ u(y)` refuting `ψ(z, y)` advances to the remaining protocol. -/
inductive RelKPTProtocol_i (lvl : Nat) :
    {ctx : Nat} → RelPV1Term ctx → RelPV1Term (ctx + 1) → RelBussForm (ctx + 2) → Nat → Type
  | single {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
      {ψ : RelBussForm (ctx + 2)} (f : RelOraclePV1Func_i lvl ctx) :
      RelKPTProtocol_i lvl t u ψ 1
  | step {ctx r : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
      {ψ : RelBussForm (ctx + 2)} (f : RelOraclePV1Func_i lvl ctx)
      (next : RelKPTProtocol_i lvl (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ))) r) :
      RelKPTProtocol_i lvl t u ψ (r + 1)

/-- Winning semantics of `RelKPTProtocol_i` against oracle `α`: the Student wins on input `ρ`
within `r` rounds against every honest Teacher supplying counterexamples `z ≤ u(y)` with
`¬ ψ(z, y)`. -/
def RelKPTProtocol_i.Wins {lvl : Nat} :
    ∀ {ctx r : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
      {ψ : RelBussForm (ctx + 2)},
      RelKPTProtocol_i lvl t u ψ r → Oracle → (Fin ctx → Nat) → Prop
  | _, _, t, u, ψ, .single f, α, ρ =>
      let y := evalRelOPV1_i α f ρ
      y ≤ evalRelTerm α ρ t ∧
        ∀ z ≤ evalRelTerm α (consEnv y ρ) u, RelSat α (consEnv z (consEnv y ρ)) ψ
  | _, _, t, u, ψ, .step f next, α, ρ =>
      let y := evalRelOPV1_i α f ρ
      (y ≤ evalRelTerm α ρ t ∧
          ∀ z ≤ evalRelTerm α (consEnv y ρ) u, RelSat α (consEnv z (consEnv y ρ)) ψ) ∨
        (∀ z ≤ evalRelTerm α (consEnv y ρ) u,
          ¬ RelSat α (consEnv z (consEnv y ρ)) ψ → next.Wins α (consEnv z ρ))

/-- Precomposition of a `RelKPTProtocol_i` with a vector of `RelOraclePV1Func_i lvl` argument maps. -/
def RelKPTProtocol_i.precomp {lvl : Nat} :
    ∀ {c₁ c₂ r : Nat} {t : RelPV1Term c₁} {u : RelPV1Term (c₁ + 1)}
      {ψ : RelBussForm (c₁ + 2)}, (Fin c₁ → RelOraclePV1Func_i lvl c₂) →
      (t' : RelPV1Term c₂) → (u' : RelPV1Term (c₂ + 1)) → (ψ' : RelBussForm (c₂ + 2)) →
      RelKPTProtocol_i lvl t u ψ r → RelKPTProtocol_i lvl t' u' ψ' r
  | _, _, _, _, _, _, args, _, _, _, .single f => .single (.comp f args)
  | _, _, _, _, _, _, args, _, _, _, .step f next =>
      .step (.comp f args)
        (next.precomp (Fin.cases (.proj 0) (fun j => .comp (args j) (fun q => .proj q.succ))) _ _ _)

/-- Branching combinator on two `RelKPTProtocol_i` protocols of equal round count `r` decided by a
`0/1` `RelOraclePV1Func_i lvl` predicate. -/
def RelKPTProtocol_i.branch {lvl : Nat} :
    ∀ {ctx r : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
      {ψ : RelBussForm (ctx + 2)}, RelOraclePV1Func_i lvl ctx →
      RelKPTProtocol_i lvl t u ψ r → RelKPTProtocol_i lvl t u ψ r →
      RelKPTProtocol_i lvl t u ψ r
  | _, _, _, _, _, cond, .single f₁, .single f₂ => .single (relIteOPV1_i cond f₁ f₂)
  | _, _, _, _, _, cond, .step f₁ n₁, .step f₂ n₂ =>
      .step (relIteOPV1_i cond f₁ f₂) (n₁.branch (.comp cond (fun q => .proj q.succ)) n₂)

/-- Single-round padding combinator lifting `RelKPTProtocol_i` from `r` rounds to `r + 1` rounds. -/
def RelKPTProtocol_i.pad1 {lvl : Nat} :
    ∀ {ctx r : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
      {ψ : RelBussForm (ctx + 2)},
      RelKPTProtocol_i lvl t u ψ r → RelKPTProtocol_i lvl t u ψ (r + 1)
  | _, _, _, _, _, .single f => .step f (.single (.comp f (fun q => .proj q.succ)))
  | _, _, _, _, _, .step f next => .step f next.pad1

/-- Round-padding combinator lifting `RelKPTProtocol_i` from `r` rounds to `r + k` rounds. -/
def RelKPTProtocol_i.pad {lvl : Nat} {ctx r : Nat} {t : RelPV1Term ctx}
    {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)} :
    (k : Nat) → RelKPTProtocol_i lvl t u ψ r → RelKPTProtocol_i lvl t u ψ (r + k)
  | 0, P => P
  | k + 1, P => (P.pad k).pad1

/-- Transporting `RelKPTProtocol_i` along a round-count equality. -/
def RelKPTProtocol_i.cast {lvl ctx r₁ r₂ : Nat} {t : RelPV1Term ctx}
    {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)} (h : r₁ = r₂)
    (P : RelKPTProtocol_i lvl t u ψ r₁) : RelKPTProtocol_i lvl t u ψ r₂ :=
  h ▸ P

/-- Single-round padding preserves winning of `RelKPTProtocol_i`. -/
theorem RelKPTProtocol_i.wins_pad1 {lvl : Nat} :
    ∀ {ctx r : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
      {ψ : RelBussForm (ctx + 2)} (P : RelKPTProtocol_i lvl t u ψ r)
      (α : Oracle) (ρ : Fin ctx → Nat),
      P.Wins α ρ → P.pad1.Wins α ρ
  | _, _, _, _, _, .single _, _, _, hw => Or.inl hw
  | _, _, _, _, _, .step _ next, α, ρ, hw =>
      hw.elim Or.inl (fun h => Or.inr (fun z hz hnz => next.wins_pad1 α (consEnv z ρ) (h z hz hnz)))

/-- Padding preserves winning of `RelKPTProtocol_i`. -/
theorem RelKPTProtocol_i.wins_pad {lvl : Nat} {ctx r : Nat} {t : RelPV1Term ctx}
    {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)} :
    ∀ (k : Nat) (P : RelKPTProtocol_i lvl t u ψ r) (α : Oracle) (ρ : Fin ctx → Nat),
      P.Wins α ρ → (P.pad k).Wins α ρ
  | 0, _, _, _, hw => hw
  | k + 1, P, α, ρ, hw => RelKPTProtocol_i.wins_pad1 (P.pad k) α ρ (P.wins_pad k α ρ hw)

private theorem RelKPTProtocol_i.wins_cast {lvl ctx r₁ r₂ : Nat} {t : RelPV1Term ctx}
    {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)} (h : r₁ = r₂)
    (P : RelKPTProtocol_i lvl t u ψ r₁) (α : Oracle) (ρ : Fin ctx → Nat) (hw : P.Wins α ρ) :
    (P.cast h).Wins α ρ := by
  subst h; exact hw

/-- Branching specification for `RelKPTProtocol_i.branch`. -/
theorem RelKPTProtocol_i.wins_branch {lvl : Nat} :
    ∀ {ctx r : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)}
      {ψ : RelBussForm (ctx + 2)} (cond : RelOraclePV1Func_i lvl ctx)
      (P₁ P₂ : RelKPTProtocol_i lvl t u ψ r) (α : Oracle) (ρ : Fin ctx → Nat),
      (evalRelOPV1_i α cond ρ ≠ 0 → P₁.Wins α ρ → (P₁.branch cond P₂).Wins α ρ) ∧
      (evalRelOPV1_i α cond ρ = 0 → P₂.Wins α ρ → (P₁.branch cond P₂).Wins α ρ)
  | _, _, _, _, _, cond, .single f₁, .single f₂, α, ρ =>
      ⟨fun hne hw => by simpa only [branch, Wins, evalRelOPV1_i_ite, hne, ↓reduceIte] using hw,
       fun h0 hw => by simpa only [branch, Wins, evalRelOPV1_i_ite, h0, ↓reduceIte] using hw⟩
  | _, _, _, _, _, cond, .step f₁ n₁, .step f₂ n₂, α, ρ =>
      ⟨fun hne hw => by
          simp only [branch, Wins, evalRelOPV1_i_ite, hne, ↓reduceIte]
          exact hw.elim Or.inl (fun h => Or.inr (fun z hz hnz =>
            (n₁.wins_branch (.comp cond (fun q => .proj q.succ)) n₂ α (consEnv z ρ)).1
              (by simpa only [evalRelOPV1_i, consEnv_succ] using hne) (h z hz hnz))),
       fun h0 hw => by
          simp only [branch, Wins, evalRelOPV1_i_ite, h0, ↓reduceIte]
          exact hw.elim Or.inl (fun h => Or.inr (fun z hz hnz =>
            (n₁.wins_branch (.comp cond (fun q => .proj q.succ)) n₂ α (consEnv z ρ)).2
              (by simpa only [evalRelOPV1_i, consEnv_succ] using h0) (h z hz hnz)))⟩

/-- Precomposition preserves winning of `RelKPTProtocol_i` across all oracles `α : Oracle`. -/
theorem RelKPTProtocol_i.wins_precomp {lvl : Nat} :
    ∀ {c₁ r : Nat} {t₁ : RelPV1Term c₁} {u₁ : RelPV1Term (c₁ + 1)}
      {ψ₁ : RelBussForm (c₁ + 2)} (Q : RelKPTProtocol_i lvl t₁ u₁ ψ₁ r)
      {c₂ : Nat} {t₂ : RelPV1Term c₂} {u₂ : RelPV1Term (c₂ + 1)}
      {ψ₂ : RelBussForm (c₂ + 2)} (as : Fin c₁ → RelOraclePV1Func_i lvl c₂)
      (α : Oracle) (xs : Fin c₂ → Nat),
      (evalRelTerm α xs t₂ = evalRelTerm α (fun j => evalRelOPV1_i α (as j) xs) t₁) →
      (∀ y, evalRelTerm α (consEnv y xs) u₂ =
        evalRelTerm α (consEnv y (fun j => evalRelOPV1_i α (as j) xs)) u₁) →
      (∀ y z, RelSat α (consEnv z (consEnv y xs)) ψ₂ ↔
        RelSat α (consEnv z (consEnv y (fun j => evalRelOPV1_i α (as j) xs))) ψ₁) →
      Q.Wins α (fun j => evalRelOPV1_i α (as j) xs) →
      (Q.precomp as t₂ u₂ ψ₂).Wins α xs
  | _, _, _, _, _, .single g, _, _, _, _, as, α, xs, ht, hu, hψ, hw => by
      dsimp only [RelKPTProtocol_i.precomp, RelKPTProtocol_i.Wins, evalRelOPV1_i] at hw ⊢
      rw [ht]
      exact ⟨hw.1, fun z hz => (hψ _ z).mpr (hw.2 z (by rwa [← hu]))⟩
  | _, _, _, u₁, ψ₁, .step g nxt, _, _, u₂, ψ₂, as, α, xs, ht, hu, hψ, hw => by
      dsimp only [RelKPTProtocol_i.precomp, RelKPTProtocol_i.Wins, evalRelOPV1_i] at hw ⊢
      rcases hw with hw1 | hw2
      · exact Or.inl ⟨by rw [ht]; exact hw1.1, fun z hz => (hψ _ z).mpr (hw1.2 z (by rwa [← hu]))⟩
      · right; intro z hz hnz
        have hsub : (fun j => evalRelOPV1_i α
            (Fin.cases (.proj 0) (fun q => .comp (as q) (fun p => .proj p.succ)) j)
            (consEnv z xs)) = consEnv z (fun j => evalRelOPV1_i α (as j) xs) := by
          funext j; cases j using Fin.cases with
          | zero => rfl
          | succ q => simp only [Fin.cases_succ, evalRelOPV1_i, consEnv_succ]
        apply RelKPTProtocol_i.wins_precomp nxt _ α (consEnv z xs)
        · rw [hsub]; simp only [evalRelTerm_rename, consEnv_succ]; exact ht
        · intro y; rw [hsub]
          have h1 : evalRelTerm α (consEnv y (consEnv z xs)) (u₂.rename (liftRen Fin.succ)) =
              evalRelTerm α (consEnv y xs) u₂ := by
            rw [evalRelTerm_rename]; congr 1; funext j; cases j using Fin.cases <;> rfl
          have h2 : evalRelTerm α (consEnv y (consEnv z (fun j => evalRelOPV1_i α (as j) xs)))
              (u₁.rename (liftRen Fin.succ)) =
              evalRelTerm α (consEnv y (fun j => evalRelOPV1_i α (as j) xs)) u₁ := by
            rw [evalRelTerm_rename]; congr 1; funext j; cases j using Fin.cases <;> rfl
          rw [h1, h2]; exact hu y
        · intro y z2; rw [hsub]
          have h1 : RelSat α (consEnv z2 (consEnv y (consEnv z xs)))
              (ψ₂.rename (liftRen (liftRen Fin.succ))) ↔ RelSat α (consEnv z2 (consEnv y xs)) ψ₂ := by
            rw [relSat_rename]; apply iff_of_eq; congr 1; funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          have h2 : RelSat α (consEnv z2 (consEnv y (consEnv z (fun j => evalRelOPV1_i α (as j) xs))))
              (ψ₁.rename (liftRen (liftRen Fin.succ))) ↔
              RelSat α (consEnv z2 (consEnv y (fun j => evalRelOPV1_i α (as j) xs))) ψ₁ := by
            rw [relSat_rename]; apply iff_of_eq; congr 1; funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          rw [h1, h2]; exact hψ y z2
        · rw [hsub]; exact hw2 z (by rwa [← hu]) (fun h => hnz ((hψ _ z).mpr h))

/-- Constructive (`Type`-valued) free-cut-free KPT Student–Teacher derivation `RelS2iKPTProof i Γ t u ψ`
in `Sⁱ₂(α)` (`i ≥ 1`) of a relativized `∀∃∀` sentence `∃ y ≤ t(x), ∀ z ≤ u(x, y), ψ(z, y, x)`
from `Σⁱ_b(α)` hypotheses `Γ`. -/
inductive RelS2iKPTProof (i : Nat) :
    {ctx : Nat} → List (RelBussForm ctx) →
    RelPV1Term ctx → RelPV1Term (ctx + 1) → RelBussForm (ctx + 2) → Type
  | base {ctx : Nat} {Γ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)} (θ : RelBussForm (ctx + 1)) :
      S2iProof i Γ [.exB t θ] →
      (∀ (α : Oracle) (ρ : Fin ctx → Nat) (y : Nat),
        AllSat α ρ Γ → y ≤ evalRelTerm α ρ t → RelSat α (consEnv y ρ) θ →
        ∀ z ≤ evalRelTerm α (consEnv y ρ) u, RelSat α (consEnv z (consEnv y ρ)) ψ) →
      RelS2iKPTProof i Γ t u ψ
  | tryCand {ctx : Nat} {Γ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)} (θ : RelBussForm (ctx + 1)) :
      S2iProof i Γ [.exB t θ] →
      (∀ (α : Oracle) (ρ : Fin ctx → Nat) (y z : Nat),
        AllSat α ρ Γ → y ≤ evalRelTerm α ρ t → RelSat α (consEnv y ρ) θ →
        z ≤ evalRelTerm α (consEnv y ρ) u → ¬ RelSat α (consEnv z (consEnv y ρ)) ψ →
        AllSat α (consEnv z ρ) (Γ.map (·.rename Fin.succ))) →
      RelS2iKPTProof i (Γ.map (·.rename Fin.succ)) (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ))) →
      RelS2iKPTProof i Γ t u ψ
  | caseSplit {ctx : Nat} {Γ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)} (A : RelBussForm ctx) :
      IsRelLowerKb i A = true →
      RelS2iKPTProof i (A :: Γ) t u ψ →
      RelS2iKPTProof i (.neg A :: Γ) t u ψ →
      RelS2iKPTProof i Γ t u ψ
  | weaken {ctx : Nat} {Γ₁ Γ₂ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → RelS2iKPTProof i Γ₁ t u ψ → RelS2iKPTProof i Γ₂ t u ψ

private def relKPT_extract_aux (lvl : Nat) :
    ∀ {ctx : Nat} {Γ : List (RelBussForm ctx)}
      {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)},
      RelS2iKPTProof (lvl + 1) Γ t u ψ →
      Σ (r : Nat), { P : RelKPTProtocol_i lvl (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
          (ψ.rename (liftRen (liftRen Fin.succ))) r //
        ∀ (α : Oracle) (ρ : Fin ctx → Nat) (w : Nat),
          relWitnessAllK α ρ w Γ = true → P.Wins α (consEnv w ρ) }
  | c, Γ, t, u, ψ, .base θ hSi2 hVer =>
      let ⟨fWit, hfWit⟩ := s2i_witness_extract lvl hSi2
      let f : RelOraclePV1Func_i lvl (c + 1) := relFstOPV1_i (relFstOPV1_i fWit)
      ⟨1, ⟨.single f, fun α ρ w hall => by
        have hout := hfWit α ρ w hall
        simp only [relWitnessAnyK, Bool.or_false, relWitnessBoolK, Bool.and_eq_true,
          decide_eq_true_eq] at hout
        have hAll : AllSat α ρ Γ := relWitnessAllK_implies_allSat_loc α ρ w Γ hall
        have hy_le : evalRelOPV1_i α f (consEnv w ρ) ≤ evalRelTerm α ρ t := by
          simpa only [f, evalRelOPV1_i_fst] using hout.1
        have hθy : RelSat α (consEnv (evalRelOPV1_i α f (consEnv w ρ)) ρ) θ := by
          have h := relWitnessBoolK_implies_relSat α _ _ θ hout.2
          simpa only [f, evalRelOPV1_i_fst] using h
        dsimp only [RelKPTProtocol_i.Wins]
        refine ⟨by simpa only [evalRelTerm_rename, consEnv_succ] using hy_le, fun z hz => ?_⟩
        have hz' : z ≤ evalRelTerm α (consEnv (evalRelOPV1_i α f (consEnv w ρ)) ρ) u := by
          have hru : evalRelTerm α (consEnv (evalRelOPV1_i α f (consEnv w ρ)) (consEnv w ρ))
              (u.rename (liftRen Fin.succ)) =
              evalRelTerm α (consEnv (evalRelOPV1_i α f (consEnv w ρ)) ρ) u := by
            rw [evalRelTerm_rename]; congr 1; funext j; cases j using Fin.cases <;> rfl
          rwa [hru] at hz
        have hsat := hVer α ρ (evalRelOPV1_i α f (consEnv w ρ)) hAll hy_le hθy z hz'
        rw [relSat_rename]
        have hce : (fun j => consEnv z (consEnv (evalRelOPV1_i α f (consEnv w ρ)) (consEnv w ρ))
            (liftRen (liftRen Fin.succ) j)) =
            consEnv z (consEnv (evalRelOPV1_i α f (consEnv w ρ)) ρ) := by
          funext j; cases j using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        rwa [hce]⟩⟩
  | c, Γ, t, u, ψ, .tryCand θ hSi2 hStep rest =>
      let ⟨fWit, hfWit⟩ := s2i_witness_extract lvl hSi2
      let ⟨r, ⟨Pnext, hPnext⟩⟩ := relKPT_extract_aux lvl rest
      let f : RelOraclePV1Func_i lvl (c + 1) := relFstOPV1_i (relFstOPV1_i fWit)
      let args : Fin (c + 2) → RelOraclePV1Func_i lvl (c + 2) :=
        Fin.cases (.proj 1) (Fin.cases (.proj 0) (fun j => .proj j.succ.succ))
      let Pnext' := Pnext.precomp args
        ((t.rename Fin.succ).rename Fin.succ)
        ((u.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))
        ((ψ.rename (liftRen (liftRen Fin.succ))).rename (liftRen (liftRen Fin.succ)))
      ⟨r + 1, ⟨.step f Pnext', fun α ρ w hall => by
        have hkeep : ∀ {k₁ k₂ : Nat} (φ₀ : RelBussForm k₁), True := fun _ => trivial
        clear hkeep
        right; intro z hz hnz
        have hAll : AllSat α ρ Γ := relWitnessAllK_implies_allSat_loc α ρ w Γ hall
        have hout := hfWit α ρ w hall
        simp only [relWitnessAnyK, Bool.or_false, relWitnessBoolK, Bool.and_eq_true,
          decide_eq_true_eq] at hout
        have hy_le : evalRelOPV1_i α f (consEnv w ρ) ≤ evalRelTerm α ρ t := by
          simpa only [f, evalRelOPV1_i_fst] using hout.1
        have hθy : RelSat α (consEnv (evalRelOPV1_i α f (consEnv w ρ)) ρ) θ := by
          have h := relWitnessBoolK_implies_relSat α _ _ θ hout.2
          simpa only [f, evalRelOPV1_i_fst] using h
        have _ := hStep
        have hargs : (fun j => evalRelOPV1_i α (args j) (consEnv z (consEnv w ρ))) =
            consEnv w (consEnv z ρ) := by
          funext j; cases j using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        apply RelKPTProtocol_i.wins_precomp Pnext args α (consEnv z (consEnv w ρ))
        · rw [hargs]; simp only [evalRelTerm_rename, consEnv_succ]
        · intro y; rw [hargs]
          simp only [evalRelTerm_rename]; congr 1
          funext j; cases j using Fin.cases <;> rfl
        · intro y z2; rw [hargs]
          simp only [relSat_rename]; apply iff_of_eq; congr 1
          funext j; cases j using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        · rw [hargs]; exact hPnext α (consEnv z ρ) w (by rwa [relWitnessAllK_map_rename_succ])⟩⟩
  | c, Γ, t, u, ψ, .caseSplit A hLo d₁ d₂ =>
      let ⟨r₁, ⟨P₁, hP₁⟩⟩ := relKPT_extract_aux lvl d₁
      let ⟨r₂, ⟨P₂, hP₂⟩⟩ := relKPT_extract_aux lvl d₂
      let dec : RelOraclePV1Func_i lvl (c + 1) :=
        .comp (relLowerKbDecider lvl A) (fun j => .proj j.succ)
      let wA : RelOraclePV1Func_i lvl (c + 1) :=
        .comp (relLowerKbWitnessFinder lvl A) (fun j => .proj j.succ)
      let Q₁ := (P₁.precomp (Fin.cases (relPairOPV1_i wA (.proj 0)) (fun j => .proj j.succ))
        (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ)))).pad r₂
      let Q₂ := (P₂.precomp (Fin.cases (relPairOPV1_i (.zero _) (.proj 0)) (fun j => .proj j.succ))
        (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ)))).pad r₁
      let Q₂' := Q₂.cast (Nat.add_comm r₂ r₁)
      ⟨r₁ + r₂, ⟨Q₁.branch dec Q₂', fun α ρ w hall => by
        have hdec : evalRelOPV1_i α dec (consEnv w ρ) =
            if relEvalFormBool α ρ A then 1 else 0 := by
          simp only [dec, evalRelOPV1_i, consEnv_succ]
          exact (relOracleCheckers_correct α lvl).2.2.1 A ρ hLo
        have hpre0 : ∀ {c₀ r₀ : Nat} {t₀ : RelPV1Term c₀} {u₀ : RelPV1Term (c₀ + 1)}
            {ψ₀ : RelBussForm (c₀ + 2)} (g : RelOraclePV1Func_i lvl (c₀ + 1))
            (Q : RelKPTProtocol_i lvl (t₀.rename Fin.succ) (u₀.rename (liftRen Fin.succ))
              (ψ₀.rename (liftRen (liftRen Fin.succ))) r₀) (ρ₀ : Fin c₀ → Nat) (w₀ : Nat),
            Q.Wins α (consEnv (evalRelOPV1_i α g (consEnv w₀ ρ₀)) ρ₀) →
            (Q.precomp (Fin.cases g (fun j => .proj j.succ)) (t₀.rename Fin.succ)
              (u₀.rename (liftRen Fin.succ)) (ψ₀.rename (liftRen (liftRen Fin.succ)))).Wins
              α (consEnv w₀ ρ₀) := by
          intro c₀ r₀ t₀ u₀ ψ₀ g Q ρ₀ w₀ hw
          have ha : (fun j => evalRelOPV1_i α (Fin.cases g (fun q => .proj q.succ) j)
              (consEnv w₀ ρ₀)) =
              consEnv (evalRelOPV1_i α g (consEnv w₀ ρ₀)) ρ₀ := by
            funext j; cases j using Fin.cases <;> rfl
          apply RelKPTProtocol_i.wins_precomp Q (Fin.cases g (fun j => .proj j.succ)) α (consEnv w₀ ρ₀)
          · rw [ha]; simp only [evalRelTerm_rename, consEnv_succ]
          · intro y; rw [ha]; simp only [evalRelTerm_rename]; congr 1
            funext j; cases j using Fin.cases <;> rfl
          · intro y z; rw [ha]; simp only [relSat_rename]; apply iff_of_eq; congr 1
            funext j; cases j using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          · rwa [ha]
        cases hb : relEvalFormBool α ρ A with
        | true =>
            have hne : evalRelOPV1_i α dec (consEnv w ρ) ≠ 0 := by simp [hdec, hb]
            apply (Q₁.wins_branch dec Q₂' α (consEnv w ρ)).1 hne
            apply RelKPTProtocol_i.wins_pad
            apply hpre0
            have hwA : relWitnessBoolK α ρ (evalRelOPV1_i α wA (consEnv w ρ)) A = true := by
              simp only [wA, evalRelOPV1_i, consEnv_succ]
              exact relWitnessBoolK_lowerKbWitnessFinder α lvl A ρ hLo
                ((relEvalFormBool_iff_relSat α ρ A).mp hb)
            have hpair : evalRelOPV1_i α (relPairOPV1_i wA (.proj 0)) (consEnv w ρ) =
                pairNat (evalRelOPV1_i α wA (consEnv w ρ)) w := by
              simp [evalRelOPV1_i_pair, evalRelOPV1_i]
            rw [hpair]
            exact hP₁ α ρ (pairNat (evalRelOPV1_i α wA (consEnv w ρ)) w)
              (by simp [relWitnessAllK, hwA, hall])
        | false =>
            have h0 : evalRelOPV1_i α dec (consEnv w ρ) = 0 := by simp [hdec, hb]
            apply (Q₁.wins_branch dec Q₂' α (consEnv w ρ)).2 h0
            have hQ2w : Q₂.Wins α (consEnv w ρ) := by
              apply RelKPTProtocol_i.wins_pad
              apply hpre0
              have hpair : evalRelOPV1_i α (lvl := lvl)
                  (relPairOPV1_i (.zero (c + 1)) (.proj 0))
                  (consEnv w ρ) = pairNat 0 w := by simp [evalRelOPV1_i_pair, evalRelOPV1_i]
              rw [hpair]
              exact hP₂ α ρ (pairNat 0 w) (by simp [relWitnessAllK, relWitnessBoolK, hb, hall])
            exact RelKPTProtocol_i.wins_cast (Nat.add_comm r₂ r₁) Q₂ α (consEnv w ρ) hQ2w⟩⟩
  | c, _, t, u, ψ, .weaken hsub π =>
      let ⟨r, ⟨P, hP⟩⟩ := relKPT_extract_aux lvl π
      let rA := relRepackAllOPV1_loc (lvl := lvl) _ hsub
      let P' := P.precomp (Fin.cases rA (fun j => .proj j.succ))
        (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ)))
      ⟨r, ⟨P', fun α ρ w hall => by
        have ha : (fun j => evalRelOPV1_i α (Fin.cases rA (fun q => .proj q.succ) j)
            (consEnv w ρ)) = consEnv (evalRelOPV1_i α rA (consEnv w ρ)) ρ := by
          funext j; cases j using Fin.cases <;> rfl
        apply RelKPTProtocol_i.wins_precomp P (Fin.cases rA (fun j => .proj j.succ)) α (consEnv w ρ)
        · rw [ha]; simp only [evalRelTerm_rename, consEnv_succ]
        · intro y; rw [ha]; simp only [evalRelTerm_rename]; congr 1
          funext j; cases j using Fin.cases <;> rfl
        · intro y z; rw [ha]; simp only [relSat_rename]; apply iff_of_eq; congr 1
          funext j; cases j using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases <;> rfl
        · rw [ha]; exact hP α ρ (evalRelOPV1_i α rA (consEnv w ρ))
            (relRepackAllOPV1_loc_spec α _ hsub ρ w hall)⟩⟩

/-- **Arbitrary-Level KPT Student–Teacher Witnessing (`relKPT_student_witnessing`):**
For EVERY level `i ≥ 1`, every `RelS2iKPTProof i Γ t u ψ` derivation constructively yields an
explicit constant-round `FP^{Σᵖ_{i-1}(α)}` Student protocol `RelKPTProtocol_i (i - 1)` winning
uniformly across all oracles `α : Oracle` on all inputs witnessing `Γ`. -/
theorem relKPT_student_witnessing {i ctx : Nat} (hi : 1 ≤ i) {Γ : List (RelBussForm ctx)}
    {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)}
    (π : RelS2iKPTProof i Γ t u ψ) :
    ∃ (r : Nat) (P : RelKPTProtocol_i (i - 1) (t.rename Fin.succ) (u.rename (liftRen Fin.succ))
        (ψ.rename (liftRen (liftRen Fin.succ))) r),
      ∀ (α : Oracle) (ρ : Fin ctx → Nat) (w : Nat),
        relWitnessAllK α ρ w Γ = true → P.Wins α (consEnv w ρ) := by
  cases i with
  | zero => omega
  | succ lvl =>
      rcases relKPT_extract_aux lvl π with ⟨r, P, hP⟩
      exact ⟨r, P, hP⟩

/-- Closed-context specialization of `relKPT_student_witnessing` removing the empty-antecedent
witness slot `w = 0`. -/
theorem relKPT_student_witnessing_closed {i ctx : Nat} (hi : 1 ≤ i)
    {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)}
    (π : RelS2iKPTProof i [] t u ψ) :
    ∃ (r : Nat) (P : RelKPTProtocol_i (i - 1) t u ψ r),
      ∀ (α : Oracle) (ρ : Fin ctx → Nat), P.Wins α ρ := by
  rcases relKPT_student_witnessing hi π with ⟨r, P0, hP0⟩
  let P := P0.precomp (Fin.cases (.zero ctx) (fun j => .proj j)) t u ψ
  refine ⟨r, P, fun α ρ => ?_⟩
  have ha : (fun j => evalRelOPV1_i α (lvl := i - 1)
      (Fin.cases (.zero ctx) (fun q => .proj q) j) ρ) = consEnv 0 ρ := by
    funext j; cases j using Fin.cases <;> rfl
  apply RelKPTProtocol_i.wins_precomp P0 (Fin.cases (.zero ctx) (fun j => .proj j)) α ρ
  · rw [ha]; simp only [evalRelTerm_rename, consEnv_succ]
  · intro y; rw [ha]; simp only [evalRelTerm_rename]; congr 1
    funext j; cases j using Fin.cases <;> rfl
  · intro y z; rw [ha]; simp only [relSat_rename]; apply iff_of_eq; congr 1
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases <;> rfl
  · rw [ha]; exact hP0 α ρ 0 rfl

/-- **Krajíček–Pudlák–Takeuti (`APAL` 52, 1991) Collapse 1 (`kpt_s2i_eq_t2i_implies_pls_i_in_fp_i`):**
For EVERY level `i ≥ 1`: if `Sⁱ₂(α) =_{∀Σⁱ_b(α)} Tⁱ₂(α)`, then EVERY `RelSyntacticPLSInstance i ctx`
(`PLS^{Σᵖ_{i-1}(α)}`) is solved uniformly over all oracles `α` by a single `RelOraclePV1Func_i (i - 1)`
function (`FP^{Σᵖ_{i-1}(α)}`). -/
theorem kpt_s2i_eq_t2i_implies_pls_i_in_fp_i {i : Nat} (hi : 1 ≤ i)
    (hEq : ∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
      T2iProof i [] [.exB t φ] → Nonempty (S2iProof i [] [.exB t φ]))
    {ctx : Nat} (inst : RelSyntacticPLSInstance i ctx) :
    ∃ f : RelOraclePV1Func_i (i - 1) ctx,
      ∀ (α : Oracle) (ρ : Fin ctx → Nat), inst.IsLocalOptimum α ρ (evalRelOPV1_i α f ρ) := by
  have hTi2 : T2iProof i [] [.exB inst.solBound inst.localOpt] := relPls_i_totality_in_t2i hi inst
  rcases hEq hTi2 with ⟨hSi2⟩
  exact s2i_witnessing_fp_sigma_pred hi hSi2

/-- **Krajíček–Pudlák–Takeuti (`APAL` 52, 1991) Collapse 2 (`kpt_s2i_eq_s2i_succ_implies_oracle_collapse`):**
For EVERY level `i ≥ 1`:
1. If `Sⁱ₂(α) =_{∀Σⁱ_b(α)} Sⁱ⁺¹₂(α)`, then **`PLS^{Σᵖ_{i-1}(α)} ⊆ FP^{Σᵖ_{i-1}(α)}`**, AND
2. If `Sⁱ₂(α)` collapses `Sⁱ⁺¹₂(α)` on `∀∃∀` sentences via `RelS2iKPTProof i`, then EVERY
   `Sⁱ⁺¹₂(α)`-provable `∀∃∀` sentence (in particular `Σⁱ_b(α)-MAX` and `relExactTranscript`)
   collapses uniformly across all oracles `α` to an `O(1)`-round `FP^{Σᵖ_{i-1}(α)}`
   Student–Teacher protocol `RelKPTProtocol_i (i - 1)`. -/
theorem kpt_s2i_eq_s2i_succ_implies_oracle_collapse {i : Nat} (hi : 1 ≤ i) :
    ((∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
        S2iProof (i + 1) [] [.exB t φ] → Nonempty (S2iProof i [] [.exB t φ])) →
      ∀ {ctx : Nat} (inst : RelSyntacticPLSInstance i ctx),
        ∃ f : RelOraclePV1Func_i (i - 1) ctx,
          ∀ (α : Oracle) (ρ : Fin ctx → Nat), inst.IsLocalOptimum α ρ (evalRelOPV1_i α f ρ)) ∧
    ((∀ {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)},
        S2iProof (i + 1) [] [.exB t (.allB u ψ)] → Nonempty (RelS2iKPTProof i [] t u ψ)) →
      ∀ {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)},
        S2iProof (i + 1) [] [.exB t (.allB u ψ)] →
        ∃ (r : Nat) (P : RelKPTProtocol_i (i - 1) t u ψ r),
          ∀ (α : Oracle) (ρ : Fin ctx → Nat), P.Wins α ρ) :=
  ⟨fun hEq {_} inst =>
      kpt_s2i_eq_t2i_implies_pls_i_in_fp_i hi (fun {_ _ _} π => hEq (t2i_le_s2i_succ π)) inst,
   fun hKPT {_ _ _ _} π =>
      let ⟨πk⟩ := hKPT π
      relKPT_student_witnessing_closed hi πk⟩

/-- **Arbitrary-Level KPT Collapse Under `Tⁱ₂(α) = Sⁱ⁺¹₂(α)` (`kpt_t2i_eq_s2i_succ_collapses_ph`):**
Uniting Buss (`Contemp. Math.` 106, 1990) conservation with Krajíček–Pudlák–Takeuti (`APAL` 52, 1991)
for every `i ≥ 1`:
1. If `Sⁱ₂(α)` proves `Σⁱ⁺¹_b(α)` sentences on a par with `Tⁱ₂(α)`, then `PLS^{Σᵖ_{i-1}(α)} ⊆ FP^{Σᵖ_{i-1}(α)}`.
2. If `Tⁱ₂(α)` equals `Sⁱ⁺¹₂(α)` on `∀∃∀` sentences via `RelS2iKPTProof (i + 1)`, every
   `Ti2ConservProof i`-provable `∀∃∀` sentence — including `relExactTranscript` whenever verified in
   `Ti2ConservProof i` — collapses to an `O(1)`-round `FP^{Σᵖ_i(α)}` Student–Teacher protocol, and
   `Tⁱ₂(α) ⊆ Sⁱ⁺¹₂(α)` preserves `FP^{Σᵖ_i(α)}` witnessing (`relTi2_and_si2_succ_same_sigma_i_b`). -/
theorem kpt_t2i_eq_s2i_succ_collapses_ph {i : Nat} (hi : 1 ≤ i) :
    ((∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
        T2iProof i [] [.exB t φ] → Nonempty (S2iProof i [] [.exB t φ])) →
      ∀ {ctx : Nat} (inst : RelSyntacticPLSInstance i ctx),
        ∃ f : RelOraclePV1Func_i (i - 1) ctx,
          ∀ (α : Oracle) (ρ : Fin ctx → Nat), inst.IsLocalOptimum α ρ (evalRelOPV1_i α f ρ)) ∧
    ((∀ {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)},
        Ti2ConservProof i [] [.exB t (.allB u ψ)] → Nonempty (RelS2iKPTProof (i + 1) [] t u ψ)) →
      ∀ {ctx : Nat} {t : RelPV1Term ctx} {u : RelPV1Term (ctx + 1)} {ψ : RelBussForm (ctx + 2)},
        Ti2ConservProof i [] [.exB t (.allB u ψ)] →
        ∃ (r : Nat) (P : RelKPTProtocol_i i t u ψ r),
          ∀ (α : Oracle) (ρ : Fin ctx → Nat), P.Wins α ρ) ∧
    (∀ {ctx : Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)},
      Ti2ConservProof i [] [.exB t φ] →
      ∃ f : RelOraclePV1Func_i i ctx,
        ∀ (α : Oracle) (ρ : Fin ctx → Nat),
          evalRelOPV1_i α f ρ ≤ evalRelTerm α ρ t ∧
          RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ) :=
  ⟨fun hEq {_} inst => kpt_s2i_eq_t2i_implies_pls_i_in_fp_i hi hEq inst,
   fun hKPT {_ _ _ _} π =>
     let ⟨πk⟩ := hKPT π
     relKPT_student_witnessing_closed (Nat.succ_pos i) πk,
   fun π => s2i_witnessing_fp_sigma_pred (Nat.succ_pos i) (ti2Conserv_to_s2i_succ π)⟩

end PNP.BussHierarchyConservationBB
