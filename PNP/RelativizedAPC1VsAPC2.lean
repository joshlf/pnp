/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedAPC2Core

/-!
# Unconditional Relativized Strictness `APC₁(α) ⊊ APC₂(α)` (`PNP.RelativizedAPC1VsAPC2`)

This module establishes Emil Jeřábek's unconditional relativized separation `APC₁(α) ⊊ APC₂(α)`
(*APAL* 2004/2007/2009; *J. Symbolic Logic* 2007):

1. **Section 1 — `APC₂(α) ⊢ WPHP(α)` (`relAPC2_proves_wphp`):**
   Constructs a `PV(Σ₁ᵇ(α))` binary-search partial inverse (`invFunc`) using `hasInFunc`
   (`Σ₁ᵇ(α)` interval membership) and `OPEN(PV(Σ₁ᵇ(α)))-PIND`, then applies `dWPHP(PV(Σ₁ᵇ(α)))`
   to `invFunc` to derive `wphpForm` inside `RelAPC2Proof`.
2. **Section 2 — `RelAPC1Proof` Calculus & `APC₁(α) ⊆ APC₂(α)` (`relAPC1_to_relAPC2`, `relAPC1_sound`):**
   Formalizes `RelAPC1Proof` (`S¹₂(α) + dWPHP(PV(α))`) and embeds it constructively into
   `RelAPC2Proof`.
3. **Section 3 — Bounded `dWPHP` Game Trees (`RTree`, `compileAPC1`, `compileAPC1_wins`):**
   Compiles every `RelAPC1Proof` into a bounded-round, polynomial-query `RTree` game tree
   used in `PNP.RelativizedAPC1VsAPC2Separation` to derive `APC₁(α) ⊊ APC₂(α)`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedAPC1VsAPC2

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.BoundedArithHierarchyPLSWitnessing
open PNP.BoundedArithHierarchyConservativity
open PNP.RelativizedBoundedArithmetic
open PNP.TFNPBoundedArithLattice
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.APC1WitnessingCore
open PNP.APC1WitnessingAndPPLS
open PNP.APC2HigherApproxCounting
open PNP.RelativizedAPC2Core

/-! ## Section 1: `APC₂(α)` Proves `WPHP(α)` via `Σ₁ᵇ(α)` Binary Search + `dWPHP(PV(Σ₁ᵇ(α)))` -/

private theorem relVec2_subst2 {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) (a b : RelAPC2Term c₁) :
    (fun j : Fin 2 => (relVec2 a b j).subst σ) = relVec2 (a.subst σ) (b.subst σ) := by
  funext j; fin_cases j <;> rfl

private theorem relVec2_rename2 {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (a b : RelAPC2Term c₁) :
    (fun j : Fin 2 => (relVec2 a b j).rename r) = relVec2 (a.rename r) (b.rename r) := by
  funext j; fin_cases j <;> rfl

private theorem relVec3_subst2 {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (a b c : RelAPC2Term c₁) :
    (fun j : Fin 3 => (relVec3 a b c j).subst σ) = relVec3 (a.subst σ) (b.subst σ) (c.subst σ) := by
  funext j; fin_cases j <;> rfl

private theorem relVec3_rename2 {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b c : RelAPC2Term c₁) :
    (fun j : Fin 3 => (relVec3 a b c j).rename r) = relVec3 (a.rename r) (b.rename r) (c.rename r) := by
  funext j; fin_cases j <;> rfl

private theorem relAPC2Term_rename_substOne2 {ctx : Nat} (u t : RelAPC2Term ctx) :
    (t.rename Fin.succ).subst (relSubstOne2 u) = t := by
  induction t with
  | var _ => rfl
  | app f args ih =>
      simp only [RelAPC2Term.rename, RelAPC2Term.subst]
      congr 1; funext j; exact ih j

private theorem relAPC2Term_rename_substZeroInPlace2 {ctx : Nat}
    (u : RelAPC2Term (ctx + 1)) (t : RelAPC2Term ctx) :
    (t.rename Fin.succ).subst (relSubstZeroInPlace2 u) = t.rename Fin.succ := by
  induction t with
  | var _ => rfl
  | app f args ih =>
      simp only [RelAPC2Term.rename, RelAPC2Term.subst]
      congr 1; funext j; exact ih j

/-- Cobham `s1` term `2t + 1` in `RelAPC2Term`. -/
def relS1Term2 {ctx : Nat} (t : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 .s1) (fun _ => t)

/-- Bounded oracle query term `min (α x) b` in `RelAPC2Term`. -/
def relOracleTerm2 {ctx : Nat} (b x : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 .oracle) (relVec2 b x)

/-- Cobham smash term `2 ^ (|a| * |b|)` in `RelAPC2Term`. -/
def relSmashTerm2 {ctx : Nat} (a b : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 .smash) (relVec2 a b)

/-- Pairing term `pairNat a b` in `RelAPC2Term`. -/
def relPairTerm2 {ctx : Nat} (a b : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 (liftPureToRel pairPV1Func)) (relVec2 a b)

/-- Sequence lookup term `seqGetNat s y` in `RelAPC2Term`. -/
def relSeqGetTerm2 {ctx : Nat} (s y : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 (liftPureToRel seqGetPV1Func)) (relVec2 s y)

/-- Sequence pad-append term `padAppendNat wm arr v` in `RelAPC2Term`. -/
def relPadAppendTerm2 {ctx : Nat} (wm arr v : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 (liftPureToRel padAppendPV1Func)) (relVec3 wm arr v)

/-- Sequence array bound `smash (s1 1) tN` in `RelAPC2Term`. -/
def maxRowBound2 {ctx : Nat} (tN : RelAPC2Term ctx) : RelAPC2Term ctx :=
  relSmashTerm2 (relS1Term2 relOneTerm2) tN

/-- 2-element packed array `(a, b)` with entry bound `tN` in `RelAPC2Term`. -/
def maxRowPack2 {ctx : Nat} (tN a b : RelAPC2Term ctx) : RelAPC2Term ctx :=
  relPadAppendTerm2 tN (relPadAppendTerm2 tN relZeroTerm2 a) b

/-- Slot `0` of packed array `arr` with bound `tN` in `RelAPC2Term`. -/
def maxRowGet02 {ctx : Nat} (tN arr : RelAPC2Term ctx) : RelAPC2Term ctx :=
  relSeqGetTerm2 (relPairTerm2 (relPairTerm2 tN relOneTerm2) arr) relZeroTerm2

/-- Slot `1` of packed array `arr` with bound `tN` in `RelAPC2Term`. -/
def maxRowGet12 {ctx : Nat} (tN arr : RelAPC2Term ctx) : RelAPC2Term ctx :=
  relSeqGetTerm2 (relPairTerm2 (relPairTerm2 tN relOneTerm2) arr) relOneTerm2

private theorem ofRelPV1_relVec2_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (a b : RelPV1Term c₁) :
    (fun j : Fin 2 => (RelAPC2Term.ofRelPV1 (relVec2 a b j)).subst σ) =
      relVec2 ((RelAPC2Term.ofRelPV1 a).subst σ) ((RelAPC2Term.ofRelPV1 b).subst σ) := by
  funext j; fin_cases j <;> rfl

private theorem ofRelPV1_relVec3_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (a b c : RelPV1Term c₁) :
    (fun j : Fin 3 => (RelAPC2Term.ofRelPV1 (relVec3 a b c j)).subst σ) =
      relVec3 ((RelAPC2Term.ofRelPV1 a).subst σ) ((RelAPC2Term.ofRelPV1 b).subst σ)
        ((RelAPC2Term.ofRelPV1 c).subst σ) := by
  funext j; fin_cases j <;> rfl

private theorem ofRelPV1_relZeroTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) :
    (RelAPC2Term.ofRelPV1 relZeroTerm).subst σ = relZeroTerm2 := by
  simp only [relZeroTerm, relZeroTerm2, RelAPC2Term.ofRelPV1, RelAPC2Term.subst]
  congr 1; funext j; exact Fin.elim0 j

private theorem ofRelPV1_relOneTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) :
    (RelAPC2Term.ofRelPV1 relOneTerm).subst σ = relOneTerm2 := by
  simp only [relOneTerm, relOneTerm2, RelAPC2Term.ofRelPV1, RelAPC2Term.subst]
  congr 1; funext _; exact ofRelPV1_relZeroTerm_subst σ

private theorem ofRelPV1_relS0Term_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (t : RelPV1Term c₁) :
    (RelAPC2Term.ofRelPV1 (relS0Term t)).subst σ = relS0Term2 ((RelAPC2Term.ofRelPV1 t).subst σ) :=
  rfl

private theorem ofRelPV1_relOracleTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (b x : RelPV1Term c₁) :
    (RelAPC2Term.ofRelPV1 (relOracleTerm b x)).subst σ =
      relOracleTerm2 ((RelAPC2Term.ofRelPV1 b).subst σ) ((RelAPC2Term.ofRelPV1 x).subst σ) := by
  simp only [relOracleTerm, relOracleTerm2, RelAPC2Term.ofRelPV1, RelAPC2Term.subst,
    ofRelPV1_relVec2_subst]

private theorem ofRelPV1_maxRowBound_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (t : RelPV1Term c₁) :
    (RelAPC2Term.ofRelPV1 (maxRowBound t)).subst σ =
      maxRowBound2 ((RelAPC2Term.ofRelPV1 t).subst σ) := by
  simp only [maxRowBound, maxRowBound2, relSmashTerm, relS1Term, relSmashTerm2, relS1Term2,
    RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relVec2_subst, ofRelPV1_relOneTerm_subst]

private theorem ofRelPV1_maxRowGet0_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (t a : RelPV1Term c₁) :
    (RelAPC2Term.ofRelPV1 (maxRowGet0 t a)).subst σ =
      maxRowGet02 ((RelAPC2Term.ofRelPV1 t).subst σ) ((RelAPC2Term.ofRelPV1 a).subst σ) := by
  simp only [maxRowGet0, maxRowGet02, relSeqGetTerm, relPairTerm, relSeqGetTerm2, relPairTerm2,
    RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relVec2_subst,
    ofRelPV1_relOneTerm_subst, ofRelPV1_relZeroTerm_subst]

private theorem ofRelPV1_maxRowGet1_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (t a : RelPV1Term c₁) :
    (RelAPC2Term.ofRelPV1 (maxRowGet1 t a)).subst σ =
      maxRowGet12 ((RelAPC2Term.ofRelPV1 t).subst σ) ((RelAPC2Term.ofRelPV1 a).subst σ) := by
  simp only [maxRowGet1, maxRowGet12, relSeqGetTerm, relPairTerm, relSeqGetTerm2, relPairTerm2,
    RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relVec2_subst, ofRelPV1_relOneTerm_subst]

private def apc2_wL {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} (φ : RelAPC2Form ctx)
    (π : RelAPC2Proof Γ Δ) : RelAPC2Proof (φ :: Γ) Δ :=
  .weaken (fun _ hm => List.mem_cons_of_mem _ hm) (fun _ hm => hm) π

private def apc2_wR {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} (φ : RelAPC2Form ctx)
    (π : RelAPC2Proof Γ Δ) : RelAPC2Proof Γ (φ :: Δ) :=
  .weaken (fun _ hm => hm) (fun _ hm => List.mem_cons_of_mem _ hm) π

private def apc2_swapR {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {φ ψ : RelAPC2Form ctx}
    (π : RelAPC2Proof Γ (φ :: ψ :: Δ)) : RelAPC2Proof Γ (ψ :: φ :: Δ) :=
  .weaken (fun _ hm => hm) (fun _ hm => by
    rcases List.mem_cons.mp hm with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)) π

private def apc2_ax0 {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ : RelAPC2Form ctx) :
    RelAPC2Proof (φ :: Γ) (φ :: Δ) :=
  .ax φ List.mem_cons_self List.mem_cons_self

private def apc2_mp {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {A B : RelAPC2Form ctx}
    (himp : RelAPC2Proof Γ (.impl A B :: Δ)) (hA : RelAPC2Proof Γ (A :: Δ)) :
    RelAPC2Proof Γ (B :: Δ) :=
  .cut Γ (B :: Δ) (.impl A B) (apc2_swapR (apc2_wR B himp))
    (.implL Γ (B :: Δ) A B (apc2_swapR (apc2_wR B hA)) (apc2_ax0 Γ Δ B))

private def apc2_mpAx {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) {A B : RelAPC2Form ctx}
    (hax : RelAPC2Ax ctx (.impl A B)) (hA : RelAPC2Proof Γ (A :: Δ)) :
    RelAPC2Proof Γ (B :: Δ) :=
  apc2_mp (.basicAx Γ Δ hax) hA

private def apc2_mp2Ax {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) {A B C : RelAPC2Form ctx}
    (hax : RelAPC2Ax ctx (.impl (.conj A B) C))
    (hA : RelAPC2Proof Γ (A :: Δ)) (hB : RelAPC2Proof Γ (B :: Δ)) :
    RelAPC2Proof Γ (C :: Δ) :=
  apc2_mpAx Γ Δ hax (.conjR Γ Δ A B hA hB)

private def apc2_contraNeg {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} (A : RelAPC2Form ctx)
    (hA : RelAPC2Proof Γ (A :: Δ)) (hNeg : RelAPC2Proof Γ (.neg A :: Δ)) :
    RelAPC2Proof Γ Δ :=
  .cut Γ Δ (.neg A) hNeg (.negL Γ Δ A hA)

private def relVec2D {α : Type} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def relVec3D {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def apc2_eqRefl {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.eq t t :: Δ) :=
  .basicAx Γ Δ (by
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, RelAPC2Term.ofRelPV1,
      RelAPC2Term.subst] using RelAPC2Ax.ofRelBasic (fun (_ : Fin 1) => t) (.eqRefl (.var 0)))

private def apc2_eqSubstCongr {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (t₁ t₂ : RelAPC2Term ctx) (φ : RelAPC2Form (ctx + 1))
    {P Q : RelAPC2Form ctx} (hp : φ.subst (relSubstOne2 t₁) = P)
    (hq : φ.subst (relSubstOne2 t₂) = Q)
    (heq : RelAPC2Proof Γ (.eq t₁ t₂ :: Δ)) (hP : RelAPC2Proof Γ (P :: Δ)) :
    RelAPC2Proof Γ (Q :: Δ) := by
  subst hp; subst hq
  refine .cut Γ (φ.subst (relSubstOne2 t₂) :: Δ) (.eq t₁ t₂) (apc2_swapR (apc2_wR _ heq)) ?_
  refine .cut (.eq t₁ t₂ :: Γ) (φ.subst (relSubstOne2 t₂) :: Δ) (φ.subst (relSubstOne2 t₁))
    (apc2_wL _ (apc2_swapR (apc2_wR _ hP))) ?_
  exact .weaken (fun _ hm => by
    rcases List.mem_cons.mp hm with rfl | h1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | _
      · exact List.mem_cons_self
      · contradiction)
    (fun _ hm => by
      rcases List.mem_cons.mp hm with rfl | _
      · exact List.mem_cons_self
      · contradiction)
    (.eqSubst t₁ t₂ φ)

private def apc2_eqSym {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {t₁ t₂ : RelAPC2Term ctx}
    (h : RelAPC2Proof Γ (.eq t₁ t₂ :: Δ)) : RelAPC2Proof Γ (.eq t₂ t₁ :: Δ) :=
  let φ : RelAPC2Form (ctx + 1) := .eq (.var 0) (t₁.rename Fin.succ)
  apc2_eqSubstCongr t₁ t₂ φ
    (by simp only [φ, RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
    (by simp only [φ, RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
    h (apc2_eqRefl Γ Δ t₁)

private def apc2_eqTrans {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {t₁ t₂ t₃ : RelAPC2Term ctx}
    (h12 : RelAPC2Proof Γ (.eq t₁ t₂ :: Δ)) (h23 : RelAPC2Proof Γ (.eq t₂ t₃ :: Δ)) :
    RelAPC2Proof Γ (.eq t₁ t₃ :: Δ) :=
  let φ : RelAPC2Form (ctx + 1) := .eq (t₁.rename Fin.succ) (.var 0)
  apc2_eqSubstCongr t₂ t₃ φ
    (by simp only [φ, RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
    (by simp only [φ, RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
    h23 h12

private def apc2_leZero {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.le relZeroTerm2 t :: Δ) :=
  .basicAx Γ Δ (by
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relZeroTerm2,
      RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relZeroTerm_subst] using
      RelAPC2Ax.ofRelBasic (fun (_ : Fin 1) => t) (.leZero (.var 0)))

private def apc2_leRefl {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.le t t :: Δ) :=
  .basicAx Γ Δ (by
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, RelAPC2Term.ofRelPV1,
      RelAPC2Term.subst] using RelAPC2Ax.ofRelBasic (fun (_ : Fin 1) => t) (.leRefl (.var 0)))

private def apc2_leTrans {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {a b c : RelAPC2Term ctx}
    (hab : RelAPC2Proof Γ (.le a b :: Δ)) (hbc : RelAPC2Proof Γ (.le b c :: Δ)) :
    RelAPC2Proof Γ (.le a c :: Δ) :=
  let hax : RelAPC2Ax ctx (.impl (.conj (.le a b) (.le b c)) (.le a c)) := by
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, RelAPC2Term.ofRelPV1,
      RelAPC2Term.subst, relVec3D] using
      RelAPC2Ax.ofRelBasic (relVec3D a b c) (.leTrans (.var 0) (.var 1) (.var 2))
  apc2_mp2Ax Γ Δ hax hab hbc

private def apc2_leAntisym {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {a b : RelAPC2Term ctx}
    (hab : RelAPC2Proof Γ (.le a b :: Δ)) (hba : RelAPC2Proof Γ (.le b a :: Δ)) :
    RelAPC2Proof Γ (.eq a b :: Δ) :=
  let hax : RelAPC2Ax ctx (.impl (.conj (.le a b) (.le b a)) (.eq a b)) := by
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, RelAPC2Term.ofRelPV1,
      RelAPC2Term.subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D a b) (.leAntisym (.var 0) (.var 1))
  apc2_mp2Ax Γ Δ hax hab hba

private def apc2_leTotal {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (a b : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.disj (.le a b) (.le b a) :: Δ) :=
  .basicAx Γ Δ (by
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, RelAPC2Term.ofRelPV1,
      RelAPC2Term.subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D a b) (.leTotal (.var 0) (.var 1)))

private def apc2_eqDec {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (a b : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.disj (.eq a b) (.neg (.eq a b)) :: Δ) :=
  .basicAx Γ Δ (by
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, RelAPC2Term.ofRelPV1,
      RelAPC2Term.subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D a b) (.eqDec (.var 0) (.var 1)))

private def apc2_leDec {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (a b : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.disj (.le a b) (.neg (.le a b)) :: Δ) :=
  .basicAx Γ Δ (by
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, RelAPC2Term.ofRelPV1,
      RelAPC2Term.subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D a b) (.leDec (.var 0) (.var 1)))

private def apc2_byCasesDisj {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {A B : RelAPC2Form ctx}
    (hdisj : RelAPC2Proof Γ (.disj A B :: Δ))
    (hA : RelAPC2Proof (A :: Γ) Δ) (hB : RelAPC2Proof (B :: Γ) Δ) :
    RelAPC2Proof Γ Δ :=
  .cut Γ Δ (.disj A B) hdisj (.disjL Γ Δ A B hA hB)

private def apc2_byCasesEq {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} (a b : RelAPC2Term ctx)
    (hEq : RelAPC2Proof (.eq a b :: Γ) Δ) (hNe : RelAPC2Proof (.neg (.eq a b) :: Γ) Δ) :
    RelAPC2Proof Γ Δ :=
  apc2_byCasesDisj (apc2_eqDec Γ Δ a b) hEq hNe

private def apc2_byCasesLe {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} (a b : RelAPC2Term ctx)
    (hLe : RelAPC2Proof (.le a b :: Γ) Δ) (hNot : RelAPC2Proof (.neg (.le a b) :: Γ) Δ) :
    RelAPC2Proof Γ Δ :=
  apc2_byCasesDisj (apc2_leDec Γ Δ a b) hLe hNot

private def apc2_succNotLeSelf {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.neg (.le (relSuccTerm2 t) t) :: Δ) :=
  .basicAx Γ Δ (by
    have hb : RelBasicAx 1 (.neg (.le (relSuccTerm (.var 0)) (.var 0))) := .succNotLeSelf (.var 0)
    have heq : (RelAPC2Form.ofRelBuss (.neg (.le (relSuccTerm (.var 0)) (.var 0)))).subst
        (fun (_ : Fin 1) => t) = .neg (.le (relSuccTerm2 t) t) := by
      simp only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relSuccTerm2, relSuccTerm]
      rfl
    rw [← heq]; exact .ofRelBasic _ hb)

private def apc2_succZeroEqOne {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) :
    RelAPC2Proof Γ (.eq (relSuccTerm2 relZeroTerm2) relOneTerm2 :: Δ) :=
  .basicAx Γ Δ (by
    have hb : RelBasicAx 0 (.eq (relSuccTerm relZeroTerm) relOneTerm) := .succZeroEqOne
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relSuccTerm2, relSuccTerm,
      RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relZeroTerm_subst,
      ofRelPV1_relOneTerm_subst] using
      RelAPC2Ax.ofRelBasic (Fin.elim0 : Fin 0 → RelAPC2Term ctx) hb)

private def apc2_oneNeZero {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) :
    RelAPC2Proof Γ (.neg (.eq relOneTerm2 relZeroTerm2) :: Δ) := by
  refine .negR Γ Δ _ ?_
  let Γ₁ := .eq relOneTerm2 relZeroTerm2 :: Γ
  let hS1 : RelAPC2Proof Γ₁ (.eq (relSuccTerm2 relZeroTerm2) relZeroTerm2 :: Δ) :=
    apc2_eqTrans (apc2_succZeroEqOne Γ₁ Δ) (apc2_ax0 Γ Δ _)
  let hLe : RelAPC2Proof Γ₁ (.le (relSuccTerm2 relZeroTerm2) relZeroTerm2 :: Δ) :=
    apc2_eqSubstCongr (relSuccTerm2 relZeroTerm2) relZeroTerm2
      (.le (relSuccTerm2 relZeroTerm2) (.var 0))
      (by simp only [RelAPC2Form.subst, relSuccTerm2, relSuccTerm, relZeroTerm2,
            RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relZeroTerm_subst]; rfl)
      (by simp only [RelAPC2Form.subst, relSuccTerm2, relSuccTerm, relZeroTerm2,
            RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relZeroTerm_subst]; rfl)
      hS1 (apc2_leRefl Γ₁ Δ _)
  exact apc2_contraNeg _ hLe (apc2_succNotLeSelf Γ₁ Δ relZeroTerm2)

private def apc2_ltToSuccLe {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {a b : RelAPC2Term ctx}
    (hle : RelAPC2Proof Γ (.le a b :: Δ)) (hne : RelAPC2Proof Γ (.neg (.eq a b) :: Δ)) :
    RelAPC2Proof Γ (.le (relSuccTerm2 a) b :: Δ) := by
  have hax : RelAPC2Ax ctx (.impl (.conj (.le a b) (.neg (.eq a b))) (.le (relSuccTerm2 a) b)) := by
    have hb := RelBasicAx.ltToSuccLe (.var (0 : Fin 2)) (.var 1)
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relSuccTerm2, relSuccTerm,
      RelAPC2Term.ofRelPV1, RelAPC2Term.subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D a b) hb
  exact apc2_mp2Ax Γ Δ hax hle hne

private def apc2_succLeToLt {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {a b : RelAPC2Term ctx}
    (h : RelAPC2Proof Γ (.le (relSuccTerm2 a) b :: Δ)) :
    RelAPC2Proof Γ (.conj (.le a b) (.neg (.eq a b)) :: Δ) := by
  have hax : RelAPC2Ax ctx (.impl (.le (relSuccTerm2 a) b) (.conj (.le a b) (.neg (.eq a b)))) := by
    have hb := RelBasicAx.succLeToLt (.var (0 : Fin 2)) (.var 1)
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relSuccTerm2, relSuccTerm,
      RelAPC2Term.ofRelPV1, RelAPC2Term.subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D a b) hb
  exact apc2_mpAx Γ Δ hax h

private def apc2_ltToLeNotLe {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {a b : RelAPC2Term ctx}
    (h : RelAPC2Proof Γ (.le (relSuccTerm2 a) b :: Δ)) :
    RelAPC2Proof Γ (.neg (.le b a) :: Δ) := by
  refine .negR Γ Δ _ ?_
  have hconj := apc2_wL (.le b a) (apc2_succLeToLt h)
  refine .cut (.le b a :: Γ) Δ _ hconj (.conjL _ Δ _ _ ?_)
  have hlt1 : RelAPC2Proof (.le a b :: .neg (.eq a b) :: .le b a :: Γ) Δ :=
    .cut _ Δ (.eq a b)
      (apc2_leAntisym (apc2_ax0 _ Δ _) (.ax (.le b a) (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self))
      (apc2_contraNeg (.eq a b) (apc2_ax0 _ Δ _)
        (.ax (.neg (.eq a b)) (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self))
  exact hlt1

private def apc2_notLeToLt {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {a b : RelAPC2Term ctx}
    (h : RelAPC2Proof Γ (.neg (.le b a) :: Δ)) :
    RelAPC2Proof Γ (.le (relSuccTerm2 a) b :: Δ) := by
  refine apc2_byCasesLe a b ?_ ?_
  · refine apc2_byCasesEq a b ?_ ?_
    · have hba : RelAPC2Proof (.eq a b :: .le a b :: Γ) (.le b a :: .le (relSuccTerm2 a) b :: Δ) :=
        apc2_eqSubstCongr a b (.le (.var 0) (a.rename Fin.succ))
          (by simp only [RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
          (by simp only [RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
          (apc2_ax0 _ _ _) (apc2_leRefl _ _ a)
      exact apc2_contraNeg _ hba (apc2_swapR (apc2_wR _ (apc2_wL _ (apc2_wL _ h))))
    · exact apc2_ltToSuccLe (.ax (.le a b) (.tail _ List.mem_cons_self) List.mem_cons_self)
        (apc2_ax0 _ Δ _)
  · exact apc2_byCasesDisj (apc2_leTotal _ _ a b)
      (apc2_contraNeg (.le a b) (apc2_ax0 _ _ _)
        (.ax (.neg (.le a b)) (.tail _ List.mem_cons_self) List.mem_cons_self))
      (apc2_contraNeg (.le b a) (apc2_ax0 _ _ _)
        (apc2_swapR (apc2_wR _ (apc2_wL _ (apc2_wL _ h)))))

private def apc2_ltConj {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {a b : RelAPC2Term ctx}
    (h : RelAPC2Proof Γ (relLtForm2 a b :: Δ)) :
    RelAPC2Proof Γ (.le a b :: Δ) × RelAPC2Proof Γ (.neg (.eq a b) :: Δ) :=
  let hs := apc2_succLeToLt (apc2_notLeToLt h)
  ⟨.cut Γ (.le a b :: Δ) _ (apc2_swapR (apc2_wR _ hs)) (.conjL _ _ _ _ (apc2_ax0 _ _ _)),
   .cut Γ (.neg (.eq a b) :: Δ) _ (apc2_swapR (apc2_wR _ hs))
     (.conjL _ _ _ _ (.ax (.neg (.eq a b)) (.tail _ List.mem_cons_self) List.mem_cons_self))⟩

private def apc2_halfLe {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.le (relHalfTerm2 t) t :: Δ) :=
  .basicAx Γ Δ (by
    have hb : RelBasicAx 1 (.le (relHalfTerm (.var 0)) (.var 0)) := .halfLe (.var 0)
    have heq : (RelAPC2Form.ofRelBuss (.le (relHalfTerm (.var 0)) (.var 0))).subst
        (fun (_ : Fin 1) => t) = .le (relHalfTerm2 t) t := rfl
    rw [← heq]; exact .ofRelBasic _ hb)

private def apc2_leS0 {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.le t (relS0Term2 t) :: Δ) :=
  .basicAx Γ Δ (by
    have hb : RelBasicAx 1 (.le (.var 0) (relS0Term (.var 0))) := .leS0 (.var 0)
    have heq : (RelAPC2Form.ofRelBuss (.le (.var 0) (relS0Term (.var 0)))).subst
        (fun (_ : Fin 1) => t) = .le t (relS0Term2 t) := rfl
    rw [← heq]; exact .ofRelBasic _ hb)

private def apc2_oracleLeBound {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (b x : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.le (relOracleTerm2 b x) b :: Δ) :=
  .basicAx Γ Δ (by
    have hb := RelBasicAx.oracleLeBound (.var (0 : Fin 2)) (.var 1)
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, RelAPC2Term.ofRelPV1,
      RelAPC2Term.subst, ofRelPV1_relOracleTerm_subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D b x) hb)

private theorem relZeroTerm2_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (relZeroTerm2 (ctx := c₁)).rename r = relZeroTerm2 := by
  simp only [relZeroTerm2, relZeroTerm, RelAPC2Term.ofRelPV1, RelAPC2Term.rename]
  congr 1; funext i; exact Fin.elim0 i

private theorem relZeroTerm2_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) :
    (relZeroTerm2 (ctx := c₁)).subst σ = relZeroTerm2 := by
  simp only [relZeroTerm2, relZeroTerm, RelAPC2Term.ofRelPV1, RelAPC2Term.subst]
  congr 1; funext i; exact Fin.elim0 i

private theorem relOneTerm2_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (relOneTerm2 (ctx := c₁)).rename r = relOneTerm2 := by
  simp only [relOneTerm2, relOneTerm, RelAPC2Term.ofRelPV1, RelAPC2Term.rename]
  congr 1; funext _; exact relZeroTerm2_rename r

private theorem relOneTerm2_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) :
    (relOneTerm2 (ctx := c₁)).subst σ = relOneTerm2 := by
  simp only [relOneTerm2, relOneTerm, RelAPC2Term.ofRelPV1, RelAPC2Term.subst]
  congr 1; funext _; exact relZeroTerm2_subst σ

private theorem relSuccTerm2_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (t : RelAPC2Term c₁) :
    (relSuccTerm2 t).subst σ = relSuccTerm2 (t.subst σ) := by
  simp only [relSuccTerm2, relSuccTerm, RelAPC2Term.ofRelPV1, RelAPC2Term.subst]

private def apc2_halfOneEqZero {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) :
    RelAPC2Proof Γ (.eq (relHalfTerm2 relOneTerm2) relZeroTerm2 :: Δ) := by
  have h0 := s12Alpha_to_relAPC2
    (sepHalfOneEqZero (Or.inl rfl) ([] : List (RelBussForm ctx)) ([] : List (RelBussForm ctx)))
  have heq : RelAPC2Form.ofRelBuss (.eq (relHalfTerm (ctx := ctx) relOneTerm) relZeroTerm) =
      .eq (relHalfTerm2 (ctx := ctx) relOneTerm2) relZeroTerm2 := by
    simp only [RelAPC2Form.ofRelBuss, relHalfTerm, relHalfTerm2, relOneTerm, relOneTerm2,
      relZeroTerm, relZeroTerm2, RelAPC2Term.ofRelPV1]
  rw [List.map_cons, List.map_nil, heq] at h0
  exact .weaken (fun _ hm => by cases hm) (fun _ hm => by
    rcases List.mem_cons.mp hm with rfl | h1
    · exact List.mem_cons_self
    · cases h1) h0

private def apc2_bitLenOneEqOne {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) :
    RelAPC2Proof Γ (.eq (relBitLenTerm2 relOneTerm2) relOneTerm2 :: Δ) := by
  have h0 := s12Alpha_to_relAPC2
    (sepBitLenOneEqOne (Or.inl rfl) ([] : List (RelBussForm ctx)) ([] : List (RelBussForm ctx)))
  have heq : RelAPC2Form.ofRelBuss (.eq (relBitLenTerm (ctx := ctx) relOneTerm) relOneTerm) =
      .eq (relBitLenTerm2 (ctx := ctx) relOneTerm2) relOneTerm2 := by
    simp only [RelAPC2Form.ofRelBuss, relBitLenTerm, relBitLenTerm2, relOneTerm, relOneTerm2,
      relZeroTerm, relZeroTerm2, RelAPC2Term.ofRelPV1]
  rw [List.map_cons, List.map_nil, heq] at h0
  exact .weaken (fun _ hm => by cases hm) (fun _ hm => by
    rcases List.mem_cons.mp hm with rfl | h1
    · exact List.mem_cons_self
    · cases h1) h0

private def apc2_conjProj1 {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {A B : RelAPC2Form ctx}
    (h : RelAPC2Proof Γ (.conj A B :: Δ)) : RelAPC2Proof Γ (A :: Δ) :=
  .cut Γ (A :: Δ) (.conj A B) (apc2_swapR (apc2_wR A h))
    (.conjL Γ (A :: Δ) A B (.ax A List.mem_cons_self List.mem_cons_self))

private def apc2_conjProj2 {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} {A B : RelAPC2Form ctx}
    (h : RelAPC2Proof Γ (.conj A B :: Δ)) : RelAPC2Proof Γ (B :: Δ) :=
  .cut Γ (B :: Δ) (.conj A B) (apc2_swapR (apc2_wR B h))
    (.conjL Γ (B :: Δ) A B (.ax B (.tail _ List.mem_cons_self) List.mem_cons_self))

private def apc2_maxRowPack_le {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (tM a b : RelAPC2Term ctx)
    (ha : RelAPC2Proof Γ (.le a tM :: Δ)) (hb : RelAPC2Proof Γ (.le b tM :: Δ)) :
    RelAPC2Proof Γ (.le (maxRowPack2 tM a b) (maxRowBound2 tM) :: Δ) := by
  have h0ax : RelAPC2Ax ctx (.impl (.le a tM)
      (.le (relSuccTerm2 (relPadAppendTerm2 tM relZeroTerm2 a))
        (relSmashTerm2 (relS1Term2 relZeroTerm2) tM))) := by
    have hraw := RelBasicAx.padAppendZeroLtSmash (.var (0 : Fin 2)) (.var 1)
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relSuccTerm, relSuccTerm2,
      relPadAppendTerm, relPadAppendTerm2, relSmashTerm, relSmashTerm2, relS1Term, relS1Term2,
      RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relVec3_subst,
      ofRelPV1_relVec2_subst, ofRelPV1_relZeroTerm_subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D tM a) hraw
  have h0 := apc2_mpAx Γ Δ h0ax ha
  have h0H : RelAPC2Proof Γ (.eq relZeroTerm2 (relHalfTerm2 relOneTerm2) :: Δ) :=
    apc2_eqSym (apc2_halfOneEqZero Γ Δ)
  let φ' : RelAPC2Form (ctx + 1) :=
    .le (relSuccTerm2 (relPadAppendTerm2 (tM.rename Fin.succ) relZeroTerm2 (a.rename Fin.succ)))
      (relSmashTerm2 (relS1Term2 (.var 0)) (tM.rename Fin.succ))
  have hHalf : RelAPC2Proof Γ
      (.le (relSuccTerm2 (relPadAppendTerm2 tM relZeroTerm2 a))
        (relSmashTerm2 (relS1Term2 (relHalfTerm2 relOneTerm2)) tM) :: Δ) :=
    apc2_eqSubstCongr relZeroTerm2 (relHalfTerm2 relOneTerm2) φ'
      (by simp only [φ', RelAPC2Form.subst, relSuccTerm2_subst, relPadAppendTerm2, relSmashTerm2,
            relS1Term2, RelAPC2Term.subst, relVec3_subst2, relVec2_subst2,
            relZeroTerm2_subst, relAPC2Term_rename_substOne2]; rfl)
      (by simp only [φ', RelAPC2Form.subst, relSuccTerm2_subst, relPadAppendTerm2, relSmashTerm2,
            relS1Term2, RelAPC2Term.subst, relVec3_subst2, relVec2_subst2,
            relZeroTerm2_subst, relAPC2Term_rename_substOne2]; rfl)
      h0H h0
  have hStepAx : RelAPC2Ax ctx
      (.impl (.conj (.le relOneTerm2 relOneTerm2) (.conj (.le b tM)
        (.le (relSuccTerm2 (relPadAppendTerm2 tM relZeroTerm2 a))
          (relSmashTerm2 (relS1Term2 (relHalfTerm2 relOneTerm2)) tM))))
        (.le (relSuccTerm2 (maxRowPack2 tM a b)) (maxRowBound2 tM))) := by
    have hraw := RelBasicAx.padAppendStepLtSmash (.var (0 : Fin 3)) relOneTerm
      (relPadAppendTerm (.var 0) relZeroTerm (.var 1)) (.var 2)
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relSuccTerm, relSuccTerm2,
      relPadAppendTerm, relPadAppendTerm2, relSmashTerm, relSmashTerm2, relS1Term, relS1Term2,
      relHalfTerm, relHalfTerm2, maxRowPack2, maxRowBound2,
      RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relVec3_subst,
      ofRelPV1_relVec2_subst, ofRelPV1_relOneTerm_subst, ofRelPV1_relZeroTerm_subst,
      relVec3D] using RelAPC2Ax.ofRelBasic (relVec3D tM a b) hraw
  have hStep := apc2_mp2Ax Γ Δ hStepAx (apc2_leRefl Γ Δ relOneTerm2)
    (.conjR Γ Δ _ _ hb hHalf)
  exact apc2_conjProj1 (apc2_succLeToLt hStep)

private def apc2_maxRowGet0_pack {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (tM a b : RelAPC2Term ctx) (ha : RelAPC2Proof Γ (.le a tM :: Δ)) :
    RelAPC2Proof Γ (.eq (maxRowGet02 tM (maxRowPack2 tM a b)) a :: Δ) := by
  have hOldAx : RelAPC2Ax ctx
      (.impl (.conj (.le relOneTerm2 relOneTerm2)
          (.le relZeroTerm2 (relBitLenTerm2 (relHalfTerm2 relOneTerm2))))
        (.eq (maxRowGet02 tM (maxRowPack2 tM a b))
          (relSeqGetTerm2 (relPairTerm2 (relPairTerm2 tM (relHalfTerm2 relOneTerm2))
            (relPadAppendTerm2 tM relZeroTerm2 a)) relZeroTerm2))) := by
    have hraw := RelBasicAx.seqGetStepOld (.var (0 : Fin 3)) relOneTerm
      (relPadAppendTerm (.var 0) relZeroTerm (.var 1)) (.var 2) relZeroTerm
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, maxRowGet02, maxRowPack2,
      relSeqGetTerm, relSeqGetTerm2, relPairTerm, relPairTerm2, relPadAppendTerm,
      relPadAppendTerm2, relBitLenTerm, relBitLenTerm2, relHalfTerm, relHalfTerm2,
      RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relVec3_subst,
      ofRelPV1_relVec2_subst, ofRelPV1_relOneTerm_subst, ofRelPV1_relZeroTerm_subst,
      relVec3D] using RelAPC2Ax.ofRelBasic (relVec3D tM a b) hraw
  have hOld := apc2_mp2Ax Γ Δ hOldAx (apc2_leRefl Γ Δ relOneTerm2) (apc2_leZero Γ Δ _)
  let φ : RelAPC2Form (ctx + 1) :=
    .eq (maxRowGet02 (tM.rename Fin.succ)
        (maxRowPack2 (tM.rename Fin.succ) (a.rename Fin.succ) (b.rename Fin.succ)))
      (relSeqGetTerm2 (relPairTerm2 (relPairTerm2 (tM.rename Fin.succ) (.var 0))
        (relPadAppendTerm2 (tM.rename Fin.succ) relZeroTerm2 (a.rename Fin.succ))) relZeroTerm2)
  have hMid : RelAPC2Proof Γ (.eq (maxRowGet02 tM (maxRowPack2 tM a b))
      (relSeqGetTerm2 (relPairTerm2 (relPairTerm2 tM relZeroTerm2)
        (relPadAppendTerm2 tM relZeroTerm2 a)) relZeroTerm2) :: Δ) :=
    apc2_eqSubstCongr (relHalfTerm2 relOneTerm2) relZeroTerm2 φ
      (by simp only [φ, RelAPC2Form.subst, maxRowGet02, maxRowPack2, relSeqGetTerm2, relPairTerm2,
            relPadAppendTerm2, RelAPC2Term.subst, relVec2_subst2, relVec3_subst2,
            relZeroTerm2_subst, relOneTerm2_subst, relAPC2Term_rename_substOne2]; rfl)
      (by simp only [φ, RelAPC2Form.subst, maxRowGet02, maxRowPack2, relSeqGetTerm2, relPairTerm2,
            relPadAppendTerm2, RelAPC2Term.subst, relVec2_subst2, relVec3_subst2,
            relZeroTerm2_subst, relOneTerm2_subst, relAPC2Term_rename_substOne2]; rfl)
      (apc2_halfOneEqZero Γ Δ) hOld
  have hBaseAx : RelAPC2Ax ctx (.impl (.le a tM)
      (.eq (relSeqGetTerm2 (relPairTerm2 (relPairTerm2 tM relZeroTerm2)
        (relPadAppendTerm2 tM relZeroTerm2 a)) relZeroTerm2) a)) := by
    have hraw := RelBasicAx.seqGetBase (.var (0 : Fin 2)) (.var 1)
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relSeqGetTerm, relSeqGetTerm2,
      relPairTerm, relPairTerm2, relPadAppendTerm, relPadAppendTerm2,
      RelAPC2Term.ofRelPV1, RelAPC2Term.subst, ofRelPV1_relVec3_subst,
      ofRelPV1_relVec2_subst, ofRelPV1_relZeroTerm_subst, relVec2D] using
      RelAPC2Ax.ofRelBasic (relVec2D tM a) hraw
  exact apc2_eqTrans hMid (apc2_mpAx Γ Δ hBaseAx ha)

private def apc2_maxRowGet1_pack {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (tM a b : RelAPC2Term ctx) (hb : RelAPC2Proof Γ (.le b tM :: Δ)) :
    RelAPC2Proof Γ (.eq (maxRowGet12 tM (maxRowPack2 tM a b)) b :: Δ) := by
  have hNewAx : RelAPC2Ax ctx (.impl (.conj (.le relOneTerm2 relOneTerm2) (.le b tM))
      (.eq (relSeqGetTerm2 (relPairTerm2 (relPairTerm2 tM relOneTerm2) (maxRowPack2 tM a b))
        (relBitLenTerm2 relOneTerm2)) b)) := by
    have hraw := RelBasicAx.seqGetStepNew (.var (0 : Fin 3)) relOneTerm
      (relPadAppendTerm (.var 0) relZeroTerm (.var 1)) (.var 2)
    simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, maxRowPack2, relSeqGetTerm,
      relSeqGetTerm2, relPairTerm, relPairTerm2, relPadAppendTerm, relPadAppendTerm2,
      relBitLenTerm, relBitLenTerm2, RelAPC2Term.ofRelPV1, RelAPC2Term.subst,
      ofRelPV1_relVec3_subst, ofRelPV1_relVec2_subst, ofRelPV1_relOneTerm_subst,
      ofRelPV1_relZeroTerm_subst, relVec3D] using RelAPC2Ax.ofRelBasic (relVec3D tM a b) hraw
  have hNew := apc2_mp2Ax Γ Δ hNewAx (apc2_leRefl Γ Δ relOneTerm2) hb
  let φ : RelAPC2Form (ctx + 1) :=
    .eq (relSeqGetTerm2 (relPairTerm2 (relPairTerm2 (tM.rename Fin.succ) relOneTerm2)
      (maxRowPack2 (tM.rename Fin.succ) (a.rename Fin.succ) (b.rename Fin.succ))) (.var 0))
      (b.rename Fin.succ)
  exact apc2_eqSubstCongr (relBitLenTerm2 relOneTerm2) relOneTerm2 φ
    (by simp only [φ, RelAPC2Form.subst, maxRowPack2, relSeqGetTerm2, relPairTerm2,
          relPadAppendTerm2, RelAPC2Term.subst, relVec2_subst2, relVec3_subst2,
          relZeroTerm2_subst, relOneTerm2_subst, relAPC2Term_rename_substOne2]; rfl)
    (by simp only [φ, RelAPC2Form.subst, maxRowGet12, maxRowPack2, relSeqGetTerm2, relPairTerm2,
          relPadAppendTerm2, RelAPC2Term.subst, relVec2_subst2, relVec3_subst2,
          relZeroTerm2_subst, relOneTerm2_subst, relAPC2Term_rename_substOne2]; rfl)
    (apc2_bitLenOneEqOne Γ Δ) hNew

/-- Length-4 vector helper for `hasInFunc` arguments. -/
def relVec4 {α : Type} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private theorem relVec4_subst2 {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (a b c d : RelAPC2Term c₁) :
    (fun j : Fin 4 => (relVec4 a b c d j).subst σ) =
      relVec4 (a.subst σ) (b.subst σ) (c.subst σ) (d.subst σ) := by
  funext j; fin_cases j <;> rfl

private theorem relVec4_rename2 {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b c d : RelAPC2Term c₁) :
    (fun j : Fin 4 => (relVec4 a b c d j).rename r) =
      relVec4 (a.rename r) (b.rename r) (c.rename r) (d.rename r) := by
  funext j; fin_cases j <;> rfl

/-- Length-5 vector helper for `hasInPredRel` arguments. -/
def relVec5 {α : Type} (a b c d e : α) : Fin 5 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

private theorem finCases4_eq_relVec5 {α : Type} (a₀ a₁ a₂ a₃ a₄ : α) :
    Fin.cases a₀ (relVec4 a₁ a₂ a₃ a₄) = relVec5 a₀ a₁ a₂ a₃ a₄ := by
  funext j; fin_cases j <;> rfl

/-- Pure `RelPV1Func 5` check `lo ≤ w ∧ w + 1 ≤ lo + hw ∧ min (α w) N = y` on `(w, lo, hw, y, N)`. -/
def hasInPredRel : RelPV1Func 5 :=
  let pLo : RelPV1Func 5 := .comp .leB (relVec2 (.proj 1) (.proj 0))
  let pHi : RelPV1Func 5 := .comp .leB (relVec2
    (.comp (liftPureToRel succFunc) (fun _ => .proj 0))
    (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc) (relVec2 (.proj 1) (.proj 2))))
  let pVal : RelPV1Func 5 := .comp .eqB (relVec2
    (.comp .oracle (relVec2 (.proj 4) (.proj 0))) (.proj 3))
  relAndBoolFn pLo (relAndBoolFn pHi pVal)

/-- `Σ₁ᵇ(α)` bounded interval-membership oracle `(lo, hw, y, N) ↦ 1` iff `∃ w ≤ 2N, w ∈ [lo, lo+hw) ∧ f(w) = y`. -/
def hasInFunc : OracleRelPV1Func 1 4 :=
  .sigmaOracle (.ofRelPV1 (.comp .s0 (fun _ => .proj 3))) (.ofRelPV1 hasInPredRel)

/-- Pure `hw` helper `halvePow(2N, c)` in `RelPV1Func 4` on `(c, prev, y, N)`. -/
def loLoopHwRel : RelPV1Func 4 :=
  .comp (liftPureToRel BoundedArithmeticCollapseCore.halvePowFunc)
    (relVec2 (.comp .s0 (fun _ => .proj 3)) (.proj 0))

/-- Binary-search step function for `loLoopFunc` on `(c, prev, y, N)`. -/
def loLoopStepFunc : OracleRelPV1Func 1 4 :=
  let hw : OracleRelPV1Func 1 4 := .ofRelPV1 loLoopHwRel
  let hasLeft : OracleRelPV1Func 1 4 :=
    .comp hasInFunc (relVec4 (.ofRelPV1 (.proj 1)) hw (.ofRelPV1 (.proj 2)) (.ofRelPV1 (.proj 3)))
  let rightLo : OracleRelPV1Func 1 4 :=
    .ofRelPV1 (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc)
      (relVec2 (.proj 1) loLoopHwRel))
  .comp (.ofRelPV1 .cond) (relVec3 hasLeft (.ofRelPV1 (.proj 1)) rightLo)

/-- Binary-search `LRN` loop `loLoop(c, y, N)` computing lower endpoint of witness interval. -/
def loLoopFunc : OracleRelPV1Func 1 3 :=
  .lrn (.ofRelPV1 (.zero 2)) loLoopStepFunc loLoopStepFunc (.ofRelPV1 (.comp .s0 (fun _ => .proj 2)))

/-- Binary-search partial inverse `inv(y, N) = loLoop(2N, y, N)` in `PV(Σ₁ᵇ(α))`. -/
def invFunc : OracleRelPV1Func 1 2 :=
  .comp loLoopFunc
    (relVec3 (.ofRelPV1 (.comp .s0 (fun _ => .proj 1))) (.ofRelPV1 (.proj 0)) (.ofRelPV1 (.proj 1)))

private theorem finCases2_eq_relVec3 {α : Type} (a₀ a₁ a₂ : α) :
    Fin.cases a₀ (relVec2 a₁ a₂) = relVec3 a₀ a₁ a₂ := by
  funext j; fin_cases j <;> rfl

private theorem finCases3_eq_relVec4 {α : Type} (a₀ a₁ a₂ a₃ : α) :
    Fin.cases a₀ (Fin.cases a₁ (relVec2 a₂ a₃)) = relVec4 a₀ a₁ a₂ a₃ := by
  funext j; fin_cases j <;> rfl

private def apc2_ofRelPV1_compEq {ctx m k : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (g : RelPV1Func m) (hs : Fin m → RelPV1Func k) (args : Fin k → RelAPC2Term ctx) :
    RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.comp g hs)) args)
      (.app (.ofRelPV1 g) (fun j => .app (.ofRelPV1 (hs j)) args)) :: Δ) :=
  .basicAx Γ Δ (.ofRelPV1CompAx g hs args)

private def apc2_ofRelPV1_projEq {ctx k : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (i : Fin k) (args : Fin k → RelAPC2Term ctx) :
    RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.proj i)) args) (args i) :: Δ) :=
  .basicAx Γ Δ (.projAx i args)

private def apc2_compEq {ctx m k : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (g : OracleRelPV1Func 1 m) (hs : Fin m → OracleRelPV1Func 1 k)
    (args : Fin k → RelAPC2Term ctx) :
    RelAPC2Proof Γ (.eq (.app (.comp g hs) args) (.app g (fun j => .app (hs j) args)) :: Δ) :=
  .basicAx Γ Δ (.compAx g hs args)

private def apc2_congVec2 {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (f : OracleRelPV1Func 1 2) {a₁ a₂ b₁ b₂ : RelAPC2Term ctx}
    (ha : RelAPC2Proof Γ (.eq a₁ a₂ :: Δ)) (hb : RelAPC2Proof Γ (.eq b₁ b₂ :: Δ)) :
    RelAPC2Proof Γ (.eq (.app f (relVec2 a₁ b₁)) (.app f (relVec2 a₂ b₂)) :: Δ) := by
  let φ₁ : RelAPC2Form (ctx + 1) :=
    .eq (.app f (relVec2 (a₁.rename Fin.succ) (b₁.rename Fin.succ)))
      (.app f (relVec2 (.var 0) (b₁.rename Fin.succ)))
  have h1 : RelAPC2Proof Γ (.eq (.app f (relVec2 a₁ b₁)) (.app f (relVec2 a₂ b₁)) :: Δ) :=
    apc2_eqSubstCongr a₁ a₂ φ₁
      (by simp only [φ₁, RelAPC2Form.subst, RelAPC2Term.subst, relVec2_subst2,
            relAPC2Term_rename_substOne2]; rfl)
      (by simp only [φ₁, RelAPC2Form.subst, RelAPC2Term.subst, relVec2_subst2,
            relAPC2Term_rename_substOne2]; rfl)
      ha (apc2_eqRefl Γ Δ _)
  let φ₂ : RelAPC2Form (ctx + 1) :=
    .eq (.app f (relVec2 (a₁.rename Fin.succ) (b₁.rename Fin.succ)))
      (.app f (relVec2 (a₂.rename Fin.succ) (.var 0)))
  exact apc2_eqSubstCongr b₁ b₂ φ₂
    (by simp only [φ₂, RelAPC2Form.subst, RelAPC2Term.subst, relVec2_subst2,
          relAPC2Term_rename_substOne2]; rfl)
    (by simp only [φ₂, RelAPC2Form.subst, RelAPC2Term.subst, relVec2_subst2,
          relAPC2Term_rename_substOne2]; rfl)
    hb h1

private def apc2_congVec3 {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (f : OracleRelPV1Func 1 3) {a₁ a₂ b₁ b₂ c₁ c₂ : RelAPC2Term ctx}
    (ha : RelAPC2Proof Γ (.eq a₁ a₂ :: Δ)) (hb : RelAPC2Proof Γ (.eq b₁ b₂ :: Δ))
    (hc : RelAPC2Proof Γ (.eq c₁ c₂ :: Δ)) :
    RelAPC2Proof Γ (.eq (.app f (relVec3 a₁ b₁ c₁)) (.app f (relVec3 a₂ b₂ c₂)) :: Δ) := by
  let φ₁ : RelAPC2Form (ctx + 1) :=
    .eq (.app f (relVec3 (a₁.rename Fin.succ) (b₁.rename Fin.succ) (c₁.rename Fin.succ)))
      (.app f (relVec3 (.var 0) (b₁.rename Fin.succ) (c₁.rename Fin.succ)))
  have h1 : RelAPC2Proof Γ
      (.eq (.app f (relVec3 a₁ b₁ c₁)) (.app f (relVec3 a₂ b₁ c₁)) :: Δ) :=
    apc2_eqSubstCongr a₁ a₂ φ₁
      (by simp only [φ₁, RelAPC2Form.subst, RelAPC2Term.subst, relVec3_subst2,
            relAPC2Term_rename_substOne2]; rfl)
      (by simp only [φ₁, RelAPC2Form.subst, RelAPC2Term.subst, relVec3_subst2,
            relAPC2Term_rename_substOne2]; rfl)
      ha (apc2_eqRefl Γ Δ _)
  let φ₂ : RelAPC2Form (ctx + 1) :=
    .eq (.app f (relVec3 (a₁.rename Fin.succ) (b₁.rename Fin.succ) (c₁.rename Fin.succ)))
      (.app f (relVec3 (a₂.rename Fin.succ) (.var 0) (c₁.rename Fin.succ)))
  have h2 : RelAPC2Proof Γ
      (.eq (.app f (relVec3 a₁ b₁ c₁)) (.app f (relVec3 a₂ b₂ c₁)) :: Δ) :=
    apc2_eqSubstCongr b₁ b₂ φ₂
      (by simp only [φ₂, RelAPC2Form.subst, RelAPC2Term.subst, relVec3_subst2,
            relAPC2Term_rename_substOne2]; rfl)
      (by simp only [φ₂, RelAPC2Form.subst, RelAPC2Term.subst, relVec3_subst2,
            relAPC2Term_rename_substOne2]; rfl)
      hb h1
  let φ₃ : RelAPC2Form (ctx + 1) :=
    .eq (.app f (relVec3 (a₁.rename Fin.succ) (b₁.rename Fin.succ) (c₁.rename Fin.succ)))
      (.app f (relVec3 (a₂.rename Fin.succ) (b₂.rename Fin.succ) (.var 0)))
  exact apc2_eqSubstCongr c₁ c₂ φ₃
    (by simp only [φ₃, RelAPC2Form.subst, RelAPC2Term.subst, relVec3_subst2,
          relAPC2Term_rename_substOne2]; rfl)
    (by simp only [φ₃, RelAPC2Form.subst, RelAPC2Term.subst, relVec3_subst2,
          relAPC2Term_rename_substOne2]; rfl)
    hc h2

private def apc2_congVec1 {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (f : OracleRelPV1Func 1 1) {a₁ a₂ : RelAPC2Term ctx}
    (ha : RelAPC2Proof Γ (.eq a₁ a₂ :: Δ)) :
    RelAPC2Proof Γ (.eq (.app f (fun _ => a₁)) (.app f (fun _ => a₂)) :: Δ) := by
  let φ : RelAPC2Form (ctx + 1) :=
    .eq (.app f (fun _ => a₁.rename Fin.succ)) (.app f (fun _ => .var 0))
  exact apc2_eqSubstCongr a₁ a₂ φ
    (by simp only [φ, RelAPC2Form.subst, RelAPC2Term.subst, relAPC2Term_rename_substOne2]; rfl)
    (by simp only [φ, RelAPC2Form.subst, RelAPC2Term.subst, relAPC2Term_rename_substOne2]; rfl)
    ha (apc2_eqRefl Γ Δ _)

private def apc2_zeroK_eq {ctx k : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (args : Fin k → RelAPC2Term ctx) :
    RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.zero k)) args) relZeroTerm2 :: Δ) :=
  .basicAx Γ Δ (.zeroKAx args)

private def apc2_eqSubstLeftNe {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    {a b c : RelAPC2Term ctx}
    (hab : RelAPC2Proof Γ (.eq a b :: Δ)) (hne : RelAPC2Proof Γ (.neg (.eq a c) :: Δ)) :
    RelAPC2Proof Γ (.neg (.eq b c) :: Δ) := by
  refine .negR Γ Δ _ ?_
  have hbc : RelAPC2Proof (.eq b c :: Γ) (.eq b c :: Δ) := apc2_ax0 Γ Δ (.eq b c)
  have hac := apc2_eqTrans (apc2_wL (.eq b c) hab) hbc
  exact apc2_contraNeg (.eq a c) hac (apc2_wL (.eq b c) hne)

private def apc2_eqSubstLeftLe {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    {a b c : RelAPC2Term ctx}
    (hab : RelAPC2Proof Γ (.eq a b :: Δ)) (hle : RelAPC2Proof Γ (.le a c :: Δ)) :
    RelAPC2Proof Γ (.le b c :: Δ) :=
  apc2_eqSubstCongr a b (.le (.var 0) (c.rename Fin.succ))
    (by simp only [RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
    (by simp only [RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
    hab hle

private def apc2_eqSubstRightLe {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    {a b c : RelAPC2Term ctx}
    (hab : RelAPC2Proof Γ (.eq a b :: Δ)) (hle : RelAPC2Proof Γ (.le c a :: Δ)) :
    RelAPC2Proof Γ (.le c b :: Δ) :=
  apc2_eqSubstCongr a b (.le (c.rename Fin.succ) (.var 0))
    (by simp only [RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
    (by simp only [RelAPC2Form.subst, relSubstOne2, relAPC2Term_rename_substOne2]; rfl)
    hab hle

private def apc2_minEqLeft {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    {a b : RelAPC2Term ctx} (hle : RelAPC2Proof Γ (.le a b :: Δ)) :
    RelAPC2Proof Γ (.eq (relMinTerm2 a b) a :: Δ) := by
  have h1 := apc2_mpAx Γ Δ (.leBTrueAx a b) hle
  have hne := apc2_eqSubstLeftNe (apc2_eqSym h1) (apc2_oneNeZero Γ Δ)
  exact apc2_mpAx Γ Δ (.condTrueAx (relLeB2 a b) a b) hne

private def apc2_andBool_eq {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (f g : RelPV1Func 5) (args : Fin 5 → RelAPC2Term ctx) :
    RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (relAndBoolFn f g)) args)
      (relCondTerm2 (.app (.ofRelPV1 f) args) (.app (.ofRelPV1 g) args) relZeroTerm2) :: Δ) := by
  have h1 := apc2_ofRelPV1_compEq Γ Δ .cond (relVec3 f g (.zero 5)) args
  have hvec : (fun j : Fin 3 =>
      RelAPC2Term.app (.ofRelPV1 (relVec3 f g (.zero 5) j)) args) =
      relVec3 (.app (.ofRelPV1 f) args) (.app (.ofRelPV1 g) args)
        (.app (.ofRelPV1 (.zero 5)) args) := by
    funext j; fin_cases j <;> rfl
  rw [hvec] at h1
  have h2 := apc2_congVec3 (.ofRelPV1 .cond)
    (apc2_eqRefl Γ Δ (.app (.ofRelPV1 f) args))
    (apc2_eqRefl Γ Δ (.app (.ofRelPV1 g) args))
    (apc2_zeroK_eq Γ Δ args)
  exact apc2_eqTrans h1 h2

private def apc2_andBool_intro {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (f g : RelPV1Func 5) (args : Fin 5 → RelAPC2Term ctx)
    (hf : RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 f) args) relZeroTerm2) :: Δ))
    (hg : RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 g) args) relZeroTerm2) :: Δ)) :
    RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 (relAndBoolFn f g)) args) relZeroTerm2) :: Δ) := by
  have heq := apc2_eqTrans (apc2_andBool_eq Γ Δ f g args)
    (apc2_mpAx Γ Δ (.condTrueAx _ _ relZeroTerm2) hf)
  exact apc2_eqSubstLeftNe (apc2_eqSym heq) hg

private def apc2_andBool_elim {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (f g : RelPV1Func 5) (args : Fin 5 → RelAPC2Term ctx)
    (h : RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 (relAndBoolFn f g)) args) relZeroTerm2) :: Δ)) :
    RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 f) args) relZeroTerm2) :: Δ) ×
      RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 g) args) relZeroTerm2) :: Δ) := by
  have hf : RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 f) args) relZeroTerm2) :: Δ) := by
    refine apc2_byCasesEq (.app (.ofRelPV1 f) args) relZeroTerm2 ?_ (apc2_ax0 Γ Δ _)
    have h0 : RelAPC2Proof (.eq (.app (.ofRelPV1 f) args) relZeroTerm2 :: Γ)
        (.eq (.app (.ofRelPV1 (relAndBoolFn f g)) args) relZeroTerm2 :: Δ) :=
      apc2_eqTrans (apc2_andBool_eq _ Δ f g args)
        (apc2_mpAx _ Δ (.condFalseAx _ _ relZeroTerm2) (apc2_ax0 Γ Δ _))
    exact apc2_wR _ (apc2_contraNeg
      (.eq (.app (.ofRelPV1 (relAndBoolFn f g)) args) relZeroTerm2) h0 (apc2_wL _ h))
  have hg : RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 g) args) relZeroTerm2) :: Δ) := by
    have heq := apc2_eqTrans (apc2_andBool_eq Γ Δ f g args)
      (apc2_mpAx Γ Δ (.condTrueAx _ _ relZeroTerm2) hf)
    exact apc2_eqSubstLeftNe heq h
  exact ⟨hf, hg⟩

private def apc2_hasInPred_parts {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (w lo hw y tN : RelAPC2Term ctx) :
    let args := relVec5 w lo hw y tN
    let pLo : RelPV1Func 5 := .comp .leB (relVec2 (.proj 1) (.proj 0))
    let pHi : RelPV1Func 5 := .comp .leB (relVec2
      (.comp (liftPureToRel succFunc) (fun _ => .proj 0))
      (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc) (relVec2 (.proj 1) (.proj 2))))
    let pVal : RelPV1Func 5 := .comp .eqB (relVec2
      (.comp .oracle (relVec2 (.proj 4) (.proj 0))) (.proj 3))
    RelAPC2Proof Γ (.eq (.app (.ofRelPV1 pLo) args) (relLeB2 lo w) :: Δ) ×
      RelAPC2Proof Γ (.eq (.app (.ofRelPV1 pHi) args)
        (relLeB2 (relSuccTerm2 w) (relAddTerm2 lo hw)) :: Δ) ×
      RelAPC2Proof Γ (.eq (.app (.ofRelPV1 pVal) args) (relEqB2 (relOracleTerm2 tN w) y) :: Δ) := by
  intro args pLo pHi pVal
  have hLo : RelAPC2Proof Γ (.eq (.app (.ofRelPV1 pLo) args) (relLeB2 lo w) :: Δ) := by
    have h1 := apc2_ofRelPV1_compEq Γ Δ .leB (relVec2 (.proj 1) (.proj 0)) args
    have hv : (fun j : Fin 2 =>
        RelAPC2Term.app (.ofRelPV1 (relVec2 (.proj 1) (.proj 0) j)) args) =
        relVec2 (.app (.ofRelPV1 (.proj 1)) args) (.app (.ofRelPV1 (.proj 0)) args) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    exact apc2_eqTrans h1 (apc2_congVec2 (.ofRelPV1 .leB)
      (apc2_ofRelPV1_projEq Γ Δ 1 args) (apc2_ofRelPV1_projEq Γ Δ 0 args))
  have hSucc : RelAPC2Proof Γ
      (.eq (.app (.ofRelPV1 (.comp (liftPureToRel succFunc) (fun _ => .proj 0))) args)
        (relSuccTerm2 w) :: Δ) := by
    have h1 := apc2_ofRelPV1_compEq Γ Δ (liftPureToRel succFunc) (fun _ => .proj 0) args
    have h2 : RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (liftPureToRel succFunc))
        (fun _ => RelAPC2Term.app (.ofRelPV1 (.proj 0)) args)) (relSuccTerm2 w) :: Δ) :=
      apc2_congVec1 (.ofRelPV1 (liftPureToRel succFunc)) (apc2_ofRelPV1_projEq Γ Δ 0 args)
    exact apc2_eqTrans h1 h2
  have hAdd : RelAPC2Proof Γ
      (.eq (.app (.ofRelPV1 (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc)
        (relVec2 (.proj 1) (.proj 2)))) args) (relAddTerm2 lo hw) :: Δ) := by
    have h1 := apc2_ofRelPV1_compEq Γ Δ (liftPureToRel BoundedArithmeticCollapseCore.addFunc)
      (relVec2 (.proj 1) (.proj 2)) args
    have hv : (fun j : Fin 2 =>
        RelAPC2Term.app (.ofRelPV1 (relVec2 (.proj 1) (.proj 2) j)) args) =
        relVec2 (.app (.ofRelPV1 (.proj 1)) args) (.app (.ofRelPV1 (.proj 2)) args) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    exact apc2_eqTrans h1 (apc2_congVec2
      (.ofRelPV1 (liftPureToRel BoundedArithmeticCollapseCore.addFunc))
      (apc2_ofRelPV1_projEq Γ Δ 1 args) (apc2_ofRelPV1_projEq Γ Δ 2 args))
  have hHi : RelAPC2Proof Γ (.eq (.app (.ofRelPV1 pHi) args)
      (relLeB2 (relSuccTerm2 w) (relAddTerm2 lo hw)) :: Δ) := by
    have h1 := apc2_ofRelPV1_compEq Γ Δ .leB
      (relVec2 (.comp (liftPureToRel succFunc) (fun _ => .proj 0))
        (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc) (relVec2 (.proj 1) (.proj 2))))
      args
    have hv : (fun j : Fin 2 => RelAPC2Term.app (.ofRelPV1 (relVec2
        (.comp (liftPureToRel succFunc) (fun _ => .proj 0))
        (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc) (relVec2 (.proj 1) (.proj 2)))
        j)) args) =
        relVec2 (.app (.ofRelPV1 (.comp (liftPureToRel succFunc) (fun _ => .proj 0))) args)
          (.app (.ofRelPV1 (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc)
            (relVec2 (.proj 1) (.proj 2)))) args) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    exact apc2_eqTrans h1 (apc2_congVec2 (.ofRelPV1 .leB) hSucc hAdd)
  have hOracle : RelAPC2Proof Γ
      (.eq (.app (.ofRelPV1 (.comp .oracle (relVec2 (.proj 4) (.proj 0)))) args)
        (relOracleTerm2 tN w) :: Δ) := by
    have h1 := apc2_ofRelPV1_compEq Γ Δ .oracle (relVec2 (.proj 4) (.proj 0)) args
    have hv : (fun j : Fin 2 =>
        RelAPC2Term.app (.ofRelPV1 (relVec2 (.proj 4) (.proj 0) j)) args) =
        relVec2 (.app (.ofRelPV1 (.proj 4)) args) (.app (.ofRelPV1 (.proj 0)) args) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    exact apc2_eqTrans h1 (apc2_congVec2 (.ofRelPV1 .oracle)
      (apc2_ofRelPV1_projEq Γ Δ 4 args) (apc2_ofRelPV1_projEq Γ Δ 0 args))
  have hVal : RelAPC2Proof Γ (.eq (.app (.ofRelPV1 pVal) args)
      (relEqB2 (relOracleTerm2 tN w) y) :: Δ) := by
    have h1 := apc2_ofRelPV1_compEq Γ Δ .eqB
      (relVec2 (.comp .oracle (relVec2 (.proj 4) (.proj 0))) (.proj 3)) args
    have hv : (fun j : Fin 2 => RelAPC2Term.app (.ofRelPV1 (relVec2
        (.comp .oracle (relVec2 (.proj 4) (.proj 0))) (.proj 3) j)) args) =
        relVec2 (.app (.ofRelPV1 (.comp .oracle (relVec2 (.proj 4) (.proj 0)))) args)
          (.app (.ofRelPV1 (.proj 3)) args) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    exact apc2_eqTrans h1 (apc2_congVec2 (.ofRelPV1 .eqB) hOracle (apc2_ofRelPV1_projEq Γ Δ 3 args))
  exact ⟨hLo, hHi, hVal⟩

private def apc2_hasInPred_intro {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (w lo hw y tN : RelAPC2Term ctx)
    (h1 : RelAPC2Proof Γ (.le lo w :: Δ))
    (h2 : RelAPC2Proof Γ (.le (relSuccTerm2 w) (relAddTerm2 lo hw) :: Δ))
    (h3 : RelAPC2Proof Γ (.eq (relOracleTerm2 tN w) y :: Δ)) :
    RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 hasInPredRel) (relVec5 w lo hw y tN)) relZeroTerm2) :: Δ) := by
  obtain ⟨eLo, eHi, eVal⟩ := apc2_hasInPred_parts Γ Δ w lo hw y tN
  have hLo1 := apc2_eqTrans eLo (apc2_mpAx Γ Δ (.leBTrueAx lo w) h1)
  have hHi1 := apc2_eqTrans eHi (apc2_mpAx Γ Δ (.leBTrueAx _ _) h2)
  have hVal1 := apc2_eqTrans eVal (apc2_mpAx Γ Δ (.eqBTrueAx _ _) h3)
  have hLoNe := apc2_eqSubstLeftNe (apc2_eqSym hLo1) (apc2_oneNeZero Γ Δ)
  have hHiNe := apc2_eqSubstLeftNe (apc2_eqSym hHi1) (apc2_oneNeZero Γ Δ)
  have hValNe := apc2_eqSubstLeftNe (apc2_eqSym hVal1) (apc2_oneNeZero Γ Δ)
  exact apc2_andBool_intro _ _ _ hLoNe (apc2_andBool_intro _ _ _ hHiNe hValNe)

private def apc2_hasInPred_elim {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (w lo hw y tN : RelAPC2Term ctx)
    (h : RelAPC2Proof Γ (.neg (.eq (.app (.ofRelPV1 hasInPredRel) (relVec5 w lo hw y tN)) relZeroTerm2) :: Δ)) :
    RelAPC2Proof Γ (.le lo w :: Δ) ×
      RelAPC2Proof Γ (.le (relSuccTerm2 w) (relAddTerm2 lo hw) :: Δ) ×
      RelAPC2Proof Γ (.eq (relOracleTerm2 tN w) y :: Δ) := by
  obtain ⟨eLo, eHi, eVal⟩ := apc2_hasInPred_parts Γ Δ w lo hw y tN
  obtain ⟨nLo, nRest⟩ := apc2_andBool_elim _ _ _ h
  obtain ⟨nHi, nVal⟩ := apc2_andBool_elim _ _ _ nRest
  have rLo : RelAPC2Proof Γ (.le lo w :: Δ) := by
    refine apc2_byCasesLe lo w (apc2_ax0 Γ Δ _) ?_
    have h0 := apc2_eqTrans (apc2_wL _ eLo) (apc2_mpAx _ Δ (.leBFalseAx lo w) (apc2_ax0 Γ Δ _))
    exact apc2_wR _ (apc2_contraNeg _ h0 (apc2_wL _ nLo))
  have rHi : RelAPC2Proof Γ (.le (relSuccTerm2 w) (relAddTerm2 lo hw) :: Δ) := by
    refine apc2_byCasesLe (relSuccTerm2 w) (relAddTerm2 lo hw) (apc2_ax0 Γ Δ _) ?_
    have h0 := apc2_eqTrans (apc2_wL _ eHi) (apc2_mpAx _ Δ (.leBFalseAx _ _) (apc2_ax0 Γ Δ _))
    exact apc2_wR _ (apc2_contraNeg _ h0 (apc2_wL _ nHi))
  have rVal : RelAPC2Proof Γ (.eq (relOracleTerm2 tN w) y :: Δ) := by
    refine apc2_byCasesEq (relOracleTerm2 tN w) y (apc2_ax0 Γ Δ _) ?_
    have h0 := apc2_eqTrans (apc2_wL _ eVal) (apc2_mpAx _ Δ (.eqBFalseAx _ _) (apc2_ax0 Γ Δ _))
    exact apc2_wR _ (apc2_contraNeg _ h0 (apc2_wL _ nVal))
  exact ⟨rLo, rHi, rVal⟩

private def apc2_hasIn_bd_eq {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (lo hw y tN : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 3))) (relVec4 lo hw y tN))
      (relS0Term2 tN) :: Δ) := by
  have h1 := apc2_ofRelPV1_compEq Γ Δ .s0 (fun _ => .proj 3) (relVec4 lo hw y tN)
  have h2 := apc2_congVec1 (.ofRelPV1 .s0) (apc2_ofRelPV1_projEq Γ Δ 3 (relVec4 lo hw y tN))
  exact apc2_eqTrans h1 h2

private def apc2_hasIn_intro {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (w lo hw y tN : RelAPC2Term ctx)
    (hwBd : RelAPC2Proof Γ (.le w (relS0Term2 tN) :: Δ))
    (h1 : RelAPC2Proof Γ (.le lo w :: Δ))
    (h2 : RelAPC2Proof Γ (.le (relSuccTerm2 w) (relAddTerm2 lo hw) :: Δ))
    (h3 : RelAPC2Proof Γ (.eq (relOracleTerm2 tN w) y :: Δ)) :
    RelAPC2Proof Γ (.eq (.app hasInFunc (relVec4 lo hw y tN)) relOneTerm2 :: Δ) := by
  have hSpec : RelAPC2Proof Γ (relSigmaSpecForm (.ofRelPV1 (.comp .s0 (fun _ => .proj 3)))
      (.ofRelPV1 hasInPredRel) (relVec4 lo hw y tN) :: Δ) :=
    .basicAx Γ Δ (.sigmaSpec _ _ _)
  have hPred := apc2_hasInPred_intro w lo hw y tN h1 h2 h3
  have hwBd' := apc2_eqSubstRightLe (apc2_eqSym (apc2_hasIn_bd_eq Γ Δ lo hw y tN)) hwBd
  let witPred : RelAPC2Form (ctx + 1) := .neg (.eq (.app (.ofRelPV1 hasInPredRel)
    (Fin.cases (.var 0) (fun i => (relVec4 lo hw y tN i).rename Fin.succ))) relZeroTerm2)
  have hSubst : witPred.subst (relSubstOne2 w) =
      .neg (.eq (.app (.ofRelPV1 hasInPredRel) (relVec5 w lo hw y tN)) relZeroTerm2) := by
    simp only [witPred, RelAPC2Form.subst, RelAPC2Term.subst, relZeroTerm2_subst]
    congr 2; congr 1; funext j
    rcases j with ⟨j, hj⟩
    match j, hj with
    | 0, _ => rfl
    | 1, _ => exact relAPC2Term_rename_substOne2 w lo
    | 2, _ => exact relAPC2Term_rename_substOne2 w hw
    | 3, _ => exact relAPC2Term_rename_substOne2 w y
    | 4, _ => exact relAPC2Term_rename_substOne2 w tN
    | _ + 5, hj => omega
  have hex : RelAPC2Proof Γ (.exB (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 3)))
      (relVec4 lo hw y tN)) witPred :: Δ) :=
    .exBR Γ Δ _ w witPred hwBd' (by rw [hSubst]; exact hPred)
  exact apc2_mp (apc2_conjProj2 (apc2_conjProj2 hSpec)) hex

private def apc2_hasIn_elim {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (lo hw y tN : RelAPC2Term ctx)
    (hEq : RelAPC2Proof Γ (.eq (.app hasInFunc (relVec4 lo hw y tN)) relOneTerm2 :: Δ))
    (hBody : RelAPC2Proof
      (.le (.var 0) (relS0Term2 (tN.rename Fin.succ)) ::
       .le (lo.rename Fin.succ) (.var 0) ::
       .le (relSuccTerm2 (.var 0)) (relAddTerm2 (lo.rename Fin.succ) (hw.rename Fin.succ)) ::
       .eq (relOracleTerm2 (tN.rename Fin.succ) (.var 0)) (y.rename Fin.succ) ::
       Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ))) :
    RelAPC2Proof Γ Δ := by
  have hSpec : RelAPC2Proof Γ (relSigmaSpecForm (.ofRelPV1 (.comp .s0 (fun _ => .proj 3)))
      (.ofRelPV1 hasInPredRel) (relVec4 lo hw y tN) :: Δ) :=
    .basicAx Γ Δ (.sigmaSpec _ _ _)
  let witPred : RelAPC2Form (ctx + 1) := .neg (.eq (.app (.ofRelPV1 hasInPredRel)
    (Fin.cases (.var 0) (fun i => (relVec4 lo hw y tN i).rename Fin.succ))) relZeroTerm2)
  have hex : RelAPC2Proof Γ (.exB (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 3)))
      (relVec4 lo hw y tN)) witPred :: Δ) :=
    apc2_mp (apc2_conjProj1 (apc2_conjProj2 hSpec)) hEq
  refine .cut Γ Δ _ hex (.exBL Γ Δ _ witPred ?_)
  let Γ₁ : List (RelAPC2Form (ctx + 1)) :=
    (.le (.var 0) ((RelAPC2Term.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 3)))
      (relVec4 lo hw y tN)).rename Fin.succ)) :: witPred :: Γ.map (·.rename Fin.succ)
  let Δ₁ : List (RelAPC2Form (ctx + 1)) := Δ.map (·.rename Fin.succ)
  have hwBd : RelAPC2Proof Γ₁ (.le (.var 0) (relS0Term2 (tN.rename Fin.succ)) :: Δ₁) := by
    have hbdEq := apc2_hasIn_bd_eq Γ₁ Δ₁ (lo.rename Fin.succ) (hw.rename Fin.succ)
      (y.rename Fin.succ) (tN.rename Fin.succ)
    have hr : (RelAPC2Term.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 3)))
        (relVec4 lo hw y tN)).rename Fin.succ =
        .app (.ofRelPV1 (.comp .s0 (fun _ => .proj 3)))
          (relVec4 (lo.rename Fin.succ) (hw.rename Fin.succ)
            (y.rename Fin.succ) (tN.rename Fin.succ)) := by
      simp only [RelAPC2Term.rename]; congr 1; funext j; fin_cases j <;> rfl
    rw [← hr] at hbdEq
    exact apc2_eqSubstRightLe hbdEq (apc2_ax0 _ Δ₁ _)
  have hwWit : RelAPC2Proof Γ₁ (.neg (.eq (.app (.ofRelPV1 hasInPredRel)
      (relVec5 (.var 0) (lo.rename Fin.succ) (hw.rename Fin.succ)
        (y.rename Fin.succ) (tN.rename Fin.succ))) relZeroTerm2) :: Δ₁) := by
    have hvec : Fin.cases (.var 0) (fun i => (relVec4 lo hw y tN i).rename Fin.succ) =
        relVec5 (.var 0) (lo.rename Fin.succ) (hw.rename Fin.succ)
          (y.rename Fin.succ) (tN.rename Fin.succ) := by
      funext j; fin_cases j <;> rfl
    rw [← hvec]; exact .ax witPred (.tail _ List.mem_cons_self) List.mem_cons_self
  obtain ⟨rLo, rHi, rVal⟩ := apc2_hasInPred_elim _ _ _ _ _ hwWit
  refine .cut Γ₁ Δ₁ _ hwBd (.cut _ Δ₁ _ (apc2_wL _ rLo) (.cut _ Δ₁ _ (apc2_wL _ (apc2_wL _ rHi))
    (.cut _ Δ₁ _ (apc2_wL _ (apc2_wL _ (apc2_wL _ rVal))) ?_)))
  exact .weaken (fun _ hm => by
    rcases List.mem_cons.mp hm with rfl | h1
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4))))))
    (fun _ hm => hm) hBody

private def apc2_loLoop_zero {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (tY tN : RelAPC2Term ctx) :
    RelAPC2Proof Γ (.eq (.app loLoopFunc (relVec3 relZeroTerm2 tY tN)) relZeroTerm2 :: Δ) := by
  have h1 : RelAPC2Proof Γ (.eq (.app loLoopFunc (Fin.cases relZeroTerm2 (relVec2 tY tN)))
      (.app (.ofRelPV1 (.zero 2)) (relVec2 tY tN)) :: Δ) :=
    .basicAx Γ Δ (.lrnZeroAx _ _ _ _ (relVec2 tY tN))
  rw [finCases2_eq_relVec3] at h1
  exact apc2_eqTrans h1 (apc2_zeroK_eq Γ Δ (relVec2 tY tN))

private def apc2_loLoopStep_eq {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (c prev tY tN : RelAPC2Term ctx) :
    let hw := relHalvePowTerm2 (relS0Term2 tN) c
    let hasLeft := .app hasInFunc (relVec4 prev hw tY tN)
    RelAPC2Proof Γ (.eq (.app loLoopStepFunc (relVec4 c prev tY tN))
      (relCondTerm2 hasLeft prev (relAddTerm2 prev hw)) :: Δ) := by
  intro hw hasLeft
  let args := relVec4 c prev tY tN
  have hCond := apc2_compEq Γ Δ (.ofRelPV1 .cond)
    (relVec3 (.comp hasInFunc (relVec4 (.ofRelPV1 (.proj 1)) (.ofRelPV1 loLoopHwRel)
      (.ofRelPV1 (.proj 2)) (.ofRelPV1 (.proj 3))))
      (.ofRelPV1 (.proj 1))
      (.ofRelPV1 (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc)
        (relVec2 (.proj 1) loLoopHwRel)))) args
  have hHw : RelAPC2Proof Γ (.eq (.app (.ofRelPV1 loLoopHwRel) args) hw :: Δ) := by
    have h1 := apc2_ofRelPV1_compEq Γ Δ (liftPureToRel BoundedArithmeticCollapseCore.halvePowFunc)
      (relVec2 (.comp .s0 (fun _ => .proj 3)) (.proj 0)) args
    have hv : (fun j : Fin 2 =>
        RelAPC2Term.app (.ofRelPV1 (relVec2 (.comp .s0 (fun _ => .proj 3)) (.proj 0) j)) args) =
        relVec2 (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 3))) args)
          (.app (.ofRelPV1 (.proj 0)) args) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    have h2N : RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 3))) args)
        (relS0Term2 tN) :: Δ) :=
      apc2_eqTrans (apc2_ofRelPV1_compEq Γ Δ .s0 (fun _ => .proj 3) args)
        (apc2_congVec1 (.ofRelPV1 .s0) (apc2_ofRelPV1_projEq Γ Δ 3 args))
    exact apc2_eqTrans h1 (apc2_congVec2
      (.ofRelPV1 (liftPureToRel BoundedArithmeticCollapseCore.halvePowFunc))
      h2N (apc2_ofRelPV1_projEq Γ Δ 0 args))
  have hHL : RelAPC2Proof Γ (.eq (.app (.comp hasInFunc (relVec4 (.ofRelPV1 (.proj 1))
      (.ofRelPV1 loLoopHwRel) (.ofRelPV1 (.proj 2)) (.ofRelPV1 (.proj 3)))) args) hasLeft :: Δ) := by
    have h1 := apc2_compEq Γ Δ hasInFunc
      (relVec4 (.ofRelPV1 (.proj 1)) (.ofRelPV1 loLoopHwRel)
        (.ofRelPV1 (.proj 2)) (.ofRelPV1 (.proj 3))) args
    have hv : (fun j : Fin 4 =>
        RelAPC2Term.app (relVec4 (.ofRelPV1 (.proj 1)) (.ofRelPV1 loLoopHwRel)
          (.ofRelPV1 (.proj 2)) (.ofRelPV1 (.proj 3)) j) args) =
        relVec4 (.app (.ofRelPV1 (.proj 1)) args) (.app (.ofRelPV1 loLoopHwRel) args)
          (.app (.ofRelPV1 (.proj 2)) args) (.app (.ofRelPV1 (.proj 3)) args) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    have h12 : RelAPC2Proof Γ (.eq (.app hasInFunc (relVec4 (.app (.ofRelPV1 (.proj 1)) args)
        (.app (.ofRelPV1 loLoopHwRel) args) (.app (.ofRelPV1 (.proj 2)) args)
        (.app (.ofRelPV1 (.proj 3)) args))) hasLeft :: Δ) := by
      -- Congruence over 4 arguments via 4 single-slot `eqSubstCongr` steps:
      have step1 : RelAPC2Proof Γ (.eq (.app hasInFunc (relVec4 (.app (.ofRelPV1 (.proj 1)) args)
          (.app (.ofRelPV1 loLoopHwRel) args) (.app (.ofRelPV1 (.proj 2)) args)
          (.app (.ofRelPV1 (.proj 3)) args)))
          (.app hasInFunc (relVec4 prev (.app (.ofRelPV1 loLoopHwRel) args)
            (.app (.ofRelPV1 (.proj 2)) args) (.app (.ofRelPV1 (.proj 3)) args))) :: Δ) :=
        apc2_eqSubstCongr (.app (.ofRelPV1 (.proj 1)) args) prev
          (.eq (.app hasInFunc (relVec4
            ((RelAPC2Term.app (.ofRelPV1 (.proj 1)) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 loLoopHwRel) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 (.proj 2)) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 (.proj 3)) args).rename Fin.succ)))
            (.app hasInFunc (relVec4 (.var 0)
              ((RelAPC2Term.app (.ofRelPV1 loLoopHwRel) args).rename Fin.succ)
              ((RelAPC2Term.app (.ofRelPV1 (.proj 2)) args).rename Fin.succ)
              ((RelAPC2Term.app (.ofRelPV1 (.proj 3)) args).rename Fin.succ))))
          (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
                relAPC2Term_rename_substOne2]; rfl)
          (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
                relAPC2Term_rename_substOne2]; rfl)
          (show RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.proj 1)) args) prev :: Δ) from
            by simpa only [args, relVec4] using apc2_ofRelPV1_projEq Γ Δ 1 args)
          (apc2_eqRefl Γ Δ _)
      have step2 : RelAPC2Proof Γ (.eq (.app hasInFunc (relVec4 (.app (.ofRelPV1 (.proj 1)) args)
          (.app (.ofRelPV1 loLoopHwRel) args) (.app (.ofRelPV1 (.proj 2)) args)
          (.app (.ofRelPV1 (.proj 3)) args)))
          (.app hasInFunc (relVec4 prev hw
            (.app (.ofRelPV1 (.proj 2)) args) (.app (.ofRelPV1 (.proj 3)) args))) :: Δ) :=
        apc2_eqSubstCongr (.app (.ofRelPV1 loLoopHwRel) args) hw
          (.eq (.app hasInFunc (relVec4
            ((RelAPC2Term.app (.ofRelPV1 (.proj 1)) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 loLoopHwRel) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 (.proj 2)) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 (.proj 3)) args).rename Fin.succ)))
            (.app hasInFunc (relVec4 (prev.rename Fin.succ) (.var 0)
              ((RelAPC2Term.app (.ofRelPV1 (.proj 2)) args).rename Fin.succ)
              ((RelAPC2Term.app (.ofRelPV1 (.proj 3)) args).rename Fin.succ))))
          (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
                relAPC2Term_rename_substOne2]; rfl)
          (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
                relAPC2Term_rename_substOne2]; rfl)
          hHw step1
      have step3 : RelAPC2Proof Γ (.eq (.app hasInFunc (relVec4 (.app (.ofRelPV1 (.proj 1)) args)
          (.app (.ofRelPV1 loLoopHwRel) args) (.app (.ofRelPV1 (.proj 2)) args)
          (.app (.ofRelPV1 (.proj 3)) args)))
          (.app hasInFunc (relVec4 prev hw tY (.app (.ofRelPV1 (.proj 3)) args))) :: Δ) :=
        apc2_eqSubstCongr (.app (.ofRelPV1 (.proj 2)) args) tY
          (.eq (.app hasInFunc (relVec4
            ((RelAPC2Term.app (.ofRelPV1 (.proj 1)) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 loLoopHwRel) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 (.proj 2)) args).rename Fin.succ)
            ((RelAPC2Term.app (.ofRelPV1 (.proj 3)) args).rename Fin.succ)))
            (.app hasInFunc (relVec4 (prev.rename Fin.succ) (hw.rename Fin.succ)
              (.var 0) ((RelAPC2Term.app (.ofRelPV1 (.proj 3)) args).rename Fin.succ))))
          (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
                relAPC2Term_rename_substOne2]; rfl)
          (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
                relAPC2Term_rename_substOne2]; rfl)
          (show RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.proj 2)) args) tY :: Δ) from
            by simpa only [args, relVec4] using apc2_ofRelPV1_projEq Γ Δ 2 args)
          step2
      exact apc2_eqSubstCongr (.app (.ofRelPV1 (.proj 3)) args) tN
        (.eq (.app hasInFunc (relVec4
          ((RelAPC2Term.app (.ofRelPV1 (.proj 1)) args).rename Fin.succ)
          ((RelAPC2Term.app (.ofRelPV1 loLoopHwRel) args).rename Fin.succ)
          ((RelAPC2Term.app (.ofRelPV1 (.proj 2)) args).rename Fin.succ)
          ((RelAPC2Term.app (.ofRelPV1 (.proj 3)) args).rename Fin.succ)))
          (.app hasInFunc (relVec4 (prev.rename Fin.succ) (hw.rename Fin.succ)
            (tY.rename Fin.succ) (.var 0))))
        (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
              relAPC2Term_rename_substOne2]; rfl)
        (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
              relAPC2Term_rename_substOne2]; rfl)
        (show RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.proj 3)) args) tN :: Δ) from
          by simpa only [args, relVec4] using apc2_ofRelPV1_projEq Γ Δ 3 args)
        step3
    exact apc2_eqTrans h1 h12
  have hRight : RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.comp
      (liftPureToRel BoundedArithmeticCollapseCore.addFunc) (relVec2 (.proj 1) loLoopHwRel))) args)
      (relAddTerm2 prev hw) :: Δ) := by
    have h1 := apc2_ofRelPV1_compEq Γ Δ (liftPureToRel BoundedArithmeticCollapseCore.addFunc)
      (relVec2 (.proj 1) loLoopHwRel) args
    have hv : (fun j : Fin 2 =>
        RelAPC2Term.app (.ofRelPV1 (relVec2 (.proj 1) loLoopHwRel j)) args) =
        relVec2 (.app (.ofRelPV1 (.proj 1)) args) (.app (.ofRelPV1 loLoopHwRel) args) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    exact apc2_eqTrans h1 (apc2_congVec2
      (.ofRelPV1 (liftPureToRel BoundedArithmeticCollapseCore.addFunc))
      (apc2_ofRelPV1_projEq Γ Δ 1 args) hHw)
  have hVec3 : (fun j : Fin 3 => RelAPC2Term.app (relVec3 (.comp hasInFunc
      (relVec4 (.ofRelPV1 (.proj 1)) (.ofRelPV1 loLoopHwRel) (.ofRelPV1 (.proj 2))
        (.ofRelPV1 (.proj 3))))
      (.ofRelPV1 (.proj 1))
      (.ofRelPV1 (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc)
        (relVec2 (.proj 1) loLoopHwRel))) j) args) =
      relVec3
        (RelAPC2Term.app (.comp hasInFunc (relVec4 (.ofRelPV1 (.proj 1)) (.ofRelPV1 loLoopHwRel)
          (.ofRelPV1 (.proj 2)) (.ofRelPV1 (.proj 3)))) args)
        (RelAPC2Term.app (.ofRelPV1 (.proj 1)) args)
        (RelAPC2Term.app (.ofRelPV1 (.comp (liftPureToRel BoundedArithmeticCollapseCore.addFunc)
          (relVec2 (.proj 1) loLoopHwRel))) args) := by
    funext j; fin_cases j <;> rfl
  rw [hVec3] at hCond
  exact apc2_eqTrans hCond (apc2_congVec3 (.ofRelPV1 .cond) hHL (apc2_ofRelPV1_projEq Γ Δ 1 args) hRight)

private theorem ofRelPV1_liftPure_zero_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) :
    (RelAPC2Term.ofRelPV1 (liftPureTermToRel PV1BoundedArithmetic.zeroTerm)).subst σ =
      relZeroTerm2 := by
  simp only [liftPureTermToRel, PV1BoundedArithmetic.zeroTerm, relZeroTerm2, relZeroTerm,
    RelAPC2Term.ofRelPV1, RelAPC2Term.subst]
  congr 1; funext j; exact Fin.elim0 j

private theorem ofRelPV1_liftPure_one_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) :
    (RelAPC2Term.ofRelPV1 (liftPureTermToRel PV1BoundedArithmetic.oneTerm)).subst σ =
      relOneTerm2 := by
  simp only [liftPureTermToRel, PV1BoundedArithmetic.oneTerm, PV1BoundedArithmetic.s1Term,
    relOneTerm2, relOneTerm, RelAPC2Term.ofRelPV1, RelAPC2Term.subst]
  congr 1; funext _; exact ofRelPV1_liftPure_zero_subst σ

private theorem ofRelPV1_liftPure_vec2_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (a b : PV1Term false c₁) :
    (fun j : Fin 2 =>
        (RelAPC2Term.ofRelPV1 (liftPureTermToRel (vec2 a b j))).subst σ) =
      relVec2
        ((RelAPC2Term.ofRelPV1 (liftPureTermToRel a)).subst σ)
        ((RelAPC2Term.ofRelPV1 (liftPureTermToRel b)).subst σ) := by
  funext j; fin_cases j <;> rfl

private def apc2_inv_correct {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx))
    (tX tY tN : RelAPC2Term ctx)
    (hxBd : RelAPC2Proof Γ (.le tX (relS0Term2 tN) :: Δ))
    (hxVal : RelAPC2Proof Γ (.eq (relOracleTerm2 tN tX) tY :: Δ)) :
    RelAPC2Proof Γ (.le (.app invFunc (relVec2 tY tN)) (relS0Term2 tN) :: Δ) ×
      RelAPC2Proof Γ (.eq (relOracleTerm2 tN (.app invFunc (relVec2 tY tN))) tY :: Δ) := by
  let invBody : RelAPC2Form (ctx + 1) :=
    let c : RelAPC2Term (ctx + 1) := .var 0
    let tN' := tN.rename Fin.succ
    let tY' := tY.rename Fin.succ
    let t2N' := relS0Term2 tN'
    let loT := .app loLoopFunc (relVec3 c tY' tN')
    let hwT := relHalvePowTerm2 t2N' c
    .impl (.le c t2N')
      (.conj (.le loT t2N') (.eq (.app hasInFunc (relVec4 loT hwT tY' tN')) relOneTerm2))
  have hBase : RelAPC2Proof Γ (invBody.subst (relSubstOne2 relZeroTerm2) :: Δ) := by
    have hsub : invBody.subst (relSubstOne2 relZeroTerm2) =
        .impl (.le relZeroTerm2 (relS0Term2 tN))
          (.conj (.le (.app loLoopFunc (relVec3 relZeroTerm2 tY tN)) (relS0Term2 tN))
            (.eq (.app hasInFunc (relVec4 (.app loLoopFunc (relVec3 relZeroTerm2 tY tN))
              (relHalvePowTerm2 (relS0Term2 tN) relZeroTerm2) tY tN)) relOneTerm2)) := by
      simp only [invBody, RelAPC2Form.subst, RelAPC2Term.subst, relS0Term2, relHalvePowTerm2,
        relVec2_subst2, relVec3_subst2, relVec4_subst2, relZeroTerm2_subst, relOneTerm2_subst,
        relAPC2Term_rename_substOne2]
      rfl
    rw [hsub]
    refine .implR Γ Δ _ _ ?_
    let Γ₀ := .le relZeroTerm2 (relS0Term2 tN) :: Γ
    have hlo0 := apc2_loLoop_zero Γ₀ Δ tY tN
    have hle0 : RelAPC2Proof Γ₀ (.le (.app loLoopFunc (relVec3 relZeroTerm2 tY tN)) (relS0Term2 tN) :: Δ) :=
      apc2_eqSubstLeftLe (apc2_eqSym hlo0) (apc2_leZero Γ₀ Δ _)
    have hhp0 : RelAPC2Proof Γ₀ (.le (relSuccTerm2 (relS0Term2 tN))
        (relHalvePowTerm2 (relS0Term2 tN) relZeroTerm2) :: Δ) :=
      .basicAx Γ₀ Δ (by
        have ha := ArithBasicAx.halvePowZero (.var (0 : Fin 1))
        simpa only [liftPureFormToRel, liftPureTermToRel, RelAPC2Form.ofRelBuss, RelAPC2Form.subst,
          BoundedArithmeticCollapseCore.succTerm, BoundedArithmeticCollapseCore.halvePowTerm,
          relSuccTerm2, relSuccTerm, relHalvePowTerm2, RelAPC2Term.ofRelPV1, RelAPC2Term.subst,
          ofRelPV1_liftPure_vec2_subst, ofRelPV1_liftPure_zero_subst] using
          RelAPC2Ax.ofArithBasic (fun (_ : Fin 1) => relS0Term2 tN) ha)
    have hsuccX : RelAPC2Proof Γ₀ (.le (relSuccTerm2 tX) (relSuccTerm2 (relS0Term2 tN)) :: Δ) := by
      have hax : RelAPC2Ax ctx (.impl (.le tX (relS0Term2 tN))
          (.le (relSuccTerm2 tX) (relSuccTerm2 (relS0Term2 tN)))) := by
        have hb := RelBasicAx.leMonoSucc (.var (0 : Fin 2)) (.var 1)
        simpa only [RelAPC2Form.ofRelBuss, RelAPC2Form.subst, relSuccTerm2, relSuccTerm,
          RelAPC2Term.ofRelPV1, RelAPC2Term.subst, relVec2D] using
          RelAPC2Ax.ofRelBasic (relVec2D tX (relS0Term2 tN)) hb
      exact apc2_mpAx Γ₀ Δ hax (apc2_wL _ hxBd)
    have haddZ : RelAPC2Proof Γ₀ (.eq (relAddTerm2 relZeroTerm2
        (relHalvePowTerm2 (relS0Term2 tN) relZeroTerm2))
        (relHalvePowTerm2 (relS0Term2 tN) relZeroTerm2) :: Δ) :=
      .basicAx Γ₀ Δ (by
        have ha := ArithBasicAx.addZeroLeft (.var (0 : Fin 1))
        simpa only [liftPureFormToRel, liftPureTermToRel, RelAPC2Form.ofRelBuss, RelAPC2Form.subst,
          BoundedArithmeticCollapseCore.addTerm, relAddTerm2, RelAPC2Term.ofRelPV1,
          RelAPC2Term.subst, ofRelPV1_liftPure_vec2_subst, ofRelPV1_liftPure_zero_subst] using
          RelAPC2Ax.ofArithBasic (fun (_ : Fin 1) => relHalvePowTerm2 (relS0Term2 tN) relZeroTerm2) ha)
    have hXhi : RelAPC2Proof Γ₀ (.le (relSuccTerm2 tX)
        (relAddTerm2 (.app loLoopFunc (relVec3 relZeroTerm2 tY tN))
          (relHalvePowTerm2 (relS0Term2 tN) relZeroTerm2)) :: Δ) := by
      have h1 := apc2_eqSubstRightLe (apc2_eqSym haddZ) (apc2_leTrans hsuccX hhp0)
      exact apc2_eqSubstCongr relZeroTerm2 (.app loLoopFunc (relVec3 relZeroTerm2 tY tN))
        (.le (relSuccTerm2 (tX.rename Fin.succ))
          (relAddTerm2 (.var 0) ((relHalvePowTerm2 (relS0Term2 tN) relZeroTerm2).rename Fin.succ)))
        (by simp only [RelAPC2Form.subst, relSuccTerm2_subst, relAddTerm2, RelAPC2Term.subst,
              relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
        (by simp only [RelAPC2Form.subst, relSuccTerm2_subst, relAddTerm2, RelAPC2Term.subst,
              relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
        (apc2_eqSym hlo0) h1
    have hXlo : RelAPC2Proof Γ₀ (.le (.app loLoopFunc (relVec3 relZeroTerm2 tY tN)) tX :: Δ) :=
      apc2_eqSubstLeftLe (apc2_eqSym hlo0) (apc2_leZero Γ₀ Δ tX)
    exact .conjR Γ₀ Δ _ _ hle0
      (apc2_hasIn_intro tX _ _ tY tN (apc2_wL _ hxBd) hXlo hXhi (apc2_wL _ hxVal))
  have hStep : RelAPC2Proof
      ((.le relOneTerm2 (.var 0)) ::
        (invBody.subst (relSubstZeroInPlace2 (relHalfTerm2 (.var 0)))) :: Γ.map (·.rename Fin.succ))
      (invBody :: Δ.map (·.rename Fin.succ)) := by
    have hhalfSub : invBody.subst (relSubstZeroInPlace2 (relHalfTerm2 (.var 0))) =
        .impl (.le (relHalfTerm2 (.var 0)) (relS0Term2 (tN.rename Fin.succ)))
          (.conj
            (.le (.app loLoopFunc (relVec3 (relHalfTerm2 (.var 0)) (tY.rename Fin.succ) (tN.rename Fin.succ)))
              (relS0Term2 (tN.rename Fin.succ)))
            (.eq (.app hasInFunc (relVec4
              (.app loLoopFunc (relVec3 (relHalfTerm2 (.var 0)) (tY.rename Fin.succ) (tN.rename Fin.succ)))
              (relHalvePowTerm2 (relS0Term2 (tN.rename Fin.succ)) (relHalfTerm2 (.var 0)))
              (tY.rename Fin.succ) (tN.rename Fin.succ))) relOneTerm2)) := by
      simp only [invBody, RelAPC2Form.subst, RelAPC2Term.subst, relS0Term2, relHalvePowTerm2,
        relVec2_subst2, relVec3_subst2, relVec4_subst2, relOneTerm2_subst,
        relAPC2Term_rename_substZeroInPlace2]
      rfl
    rw [hhalfSub]
    refine .implR _ _ _ _ ?_
    let c : RelAPC2Term (ctx + 1) := .var 0
    let tN' := tN.rename Fin.succ
    let tY' := tY.rename Fin.succ
    let t2N' := relS0Term2 tN'
    let prev : RelAPC2Term (ctx + 1) := .app loLoopFunc (relVec3 (relHalfTerm2 c) tY' tN')
    let hw := relHalvePowTerm2 t2N' c
    let Γ₁ : List (RelAPC2Form (ctx + 1)) := .le c t2N' :: (.le relOneTerm2 c) ::
      (.impl (.le (relHalfTerm2 c) t2N')
        (.conj (.le prev t2N') (.eq (.app hasInFunc
          (relVec4 prev (relHalvePowTerm2 t2N' (relHalfTerm2 c)) tY' tN')) relOneTerm2))) ::
      Γ.map (·.rename Fin.succ)
    let Δ₁ := Δ.map (·.rename Fin.succ)
    have hHalfLe : RelAPC2Proof Γ₁ (.le (relHalfTerm2 c) t2N' :: Δ₁) :=
      apc2_leTrans (apc2_halfLe Γ₁ Δ₁ c) (.ax (.le c t2N') List.mem_cons_self List.mem_cons_self)
    have hIHconj : RelAPC2Proof Γ₁ (.conj (.le prev t2N') (.eq (.app hasInFunc
        (relVec4 prev (relHalvePowTerm2 t2N' (relHalfTerm2 c)) tY' tN')) relOneTerm2) :: Δ₁) :=
      apc2_mp (.ax _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self) hHalfLe
    have hPrevBd := apc2_conjProj1 hIHconj
    have hPrevHas := apc2_conjProj2 hIHconj
    refine apc2_hasIn_elim prev (relHalvePowTerm2 t2N' (relHalfTerm2 c)) tY' tN'
      (apc2_swapR (apc2_wR _ hPrevHas)) ?_
    -- Now in context `ctx + 2` with `.var 0 = w`, `.var 1 = c`!
    let c2 : RelAPC2Term (ctx + 2) := .var 1
    let w2 : RelAPC2Term (ctx + 2) := .var 0
    let tN2 := tN'.rename Fin.succ
    let tY2 := tY'.rename Fin.succ
    let t2N2 := relS0Term2 tN2
    let prev2 := prev.rename Fin.succ
    let hw2 := relHalvePowTerm2 t2N2 c2
    let lo2 : RelAPC2Term (ctx + 2) := .app loLoopFunc (relVec3 c2 tY2 tN2)
    let hasLeft : RelAPC2Term (ctx + 2) := .app hasInFunc (relVec4 prev2 hw2 tY2 tN2)
    let stepTerm := relCondTerm2 hasLeft prev2 (relAddTerm2 prev2 hw2)
    let Δ₂ := Δ₁.map (·.rename Fin.succ)
    let Γ₂ : List (RelAPC2Form (ctx + 2)) :=
      (.le w2 t2N2) :: (.le prev2 w2) ::
      (.le (relSuccTerm2 w2) (relAddTerm2 prev2 (relHalvePowTerm2 t2N2 (relHalfTerm2 c2)))) ::
      (.eq (relOracleTerm2 tN2 w2) tY2) ::
      Γ₁.map (·.rename Fin.succ)
    have hD2Eq : (RelAPC2Form.conj (.le (.app loLoopFunc (relVec3 c tY' tN')) t2N')
        (.eq (.app hasInFunc (relVec4 (.app loLoopFunc (relVec3 c tY' tN')) hw tY' tN'))
          relOneTerm2)).rename Fin.succ =
        .conj (.le lo2 t2N2) (.eq (.app hasInFunc (relVec4 lo2 hw2 tY2 tN2)) relOneTerm2) := by
      simp only [lo2, hw2, t2N2, tY2, tN2, c2, t2N', hw, c, tY', tN',
        RelAPC2Form.rename, RelAPC2Term.rename, relS0Term2, relHalvePowTerm2,
        relVec2_rename2, relVec3_rename2, relVec4_rename2, relOneTerm2_rename]
      rfl
    have hG2Eq : (.le (.var 0) (relS0Term2 (tN'.rename Fin.succ)) ::
        .le (prev.rename Fin.succ) (.var 0) ::
        .le (relSuccTerm2 (.var 0))
          (relAddTerm2 (prev.rename Fin.succ)
            ((relHalvePowTerm2 t2N' (relHalfTerm2 c)).rename Fin.succ)) ::
        .eq (relOracleTerm2 (tN'.rename Fin.succ) (.var 0)) (tY'.rename Fin.succ) ::
        Γ₁.map (·.rename Fin.succ)) = Γ₂ := by
      simp only [Γ₂, w2, t2N2, prev2, tN2, tY2, c2, relS0Term2, relSuccTerm2, relAddTerm2,
        relHalvePowTerm2, relHalfTerm2, relOracleTerm2, RelAPC2Term.rename, relVec2_rename2]
      rfl
    rw [hG2Eq, List.map_cons, hD2Eq]
    have hcBd : RelAPC2Proof Γ₂ (.le c2 t2N2 :: Δ₂) :=
      .ax _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) List.mem_cons_self
    have hc1 : RelAPC2Proof Γ₂ (.le relOneTerm2 c2 :: Δ₂) := by
      have hr : (RelAPC2Form.le relOneTerm2 c).rename Fin.succ = .le relOneTerm2 c2 := by
        simp only [RelAPC2Form.rename, relOneTerm2_rename]; rfl
      rw [← hr]
      exact .ax _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
        List.mem_cons_self
    have hLrn : RelAPC2Proof Γ₂ (.eq lo2 (relMinTerm2 stepTerm t2N2) :: Δ₂) := by
      have hprev2Eq : .app loLoopFunc (relVec3 (relHalfTerm2 c2) tY2 tN2) = prev2 := by
        simp only [prev2, prev, c2, c, tY2, tN2, RelAPC2Term.rename, relHalfTerm2,
          relVec3_rename2]
        rfl
      have hraw : RelAPC2Proof Γ₂ (.impl (.le relOneTerm2 c2)
          (.eq lo2 (relMinTerm2 (.app loLoopStepFunc (relVec4 c2 prev2 tY2 tN2))
            (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 2))) (relVec3 c2 tY2 tN2)))) :: Δ₂) := by
        have h0 := RelAPC2Proof.basicAx Γ₂ Δ₂ (.lrnSymStepAx (.ofRelPV1 (.zero 2))
          loLoopStepFunc (.ofRelPV1 (.comp .s0 (fun _ => .proj 2))) c2 (relVec2 tY2 tN2))
        change RelAPC2Proof Γ₂ (.impl (.le relOneTerm2 c2)
          (.eq (.app loLoopFunc (Fin.cases c2 (relVec2 tY2 tN2)))
            (relMinTerm2 (.app loLoopStepFunc (Fin.cases c2
              (Fin.cases (.app loLoopFunc (Fin.cases (relHalfTerm2 c2) (relVec2 tY2 tN2)))
                (relVec2 tY2 tN2))))
              (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 2))) (Fin.cases c2 (relVec2 tY2 tN2))))) ::
            Δ₂) at h0
        rw [finCases2_eq_relVec3 (relHalfTerm2 c2) tY2 tN2, hprev2Eq,
          finCases2_eq_relVec3 c2 tY2 tN2, finCases3_eq_relVec4] at h0
        exact h0
      have hmin := apc2_mp hraw hc1
      have hStepEq := apc2_loLoopStep_eq Γ₂ Δ₂ c2 prev2 tY2 tN2
      have hBdEq : RelAPC2Proof Γ₂ (.eq (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 2)))
          (relVec3 c2 tY2 tN2)) t2N2 :: Δ₂) :=
        apc2_eqTrans (apc2_ofRelPV1_compEq Γ₂ Δ₂ .s0 (fun _ => .proj 2) (relVec3 c2 tY2 tN2))
          (apc2_congVec1 (.ofRelPV1 .s0) (apc2_ofRelPV1_projEq Γ₂ Δ₂ 2 (relVec3 c2 tY2 tN2)))
      have hMinCong := apc2_congVec3 (.ofRelPV1 .cond)
        (apc2_congVec2 (.ofRelPV1 .leB) hStepEq hBdEq) hStepEq hBdEq
      exact apc2_eqTrans hmin hMinCong
    have hPow2 : RelAPC2Proof Γ₂ (.eq (relHalvePowTerm2 t2N2 (relHalfTerm2 c2)) (relS0Term2 hw2) :: Δ₂) :=
      apc2_mp2Ax Γ₂ Δ₂ (.halvePowStepDoubleAx t2N2 c2) hc1 hcBd
    have hInS0 : RelAPC2Proof Γ₂ (.le (relSuccTerm2 w2) (relAddTerm2 prev2 (relS0Term2 hw2)) :: Δ₂) :=
      apc2_eqSubstRightLe
        (apc2_congVec2 (.ofRelPV1 (liftPureToRel BoundedArithmeticCollapseCore.addFunc))
          (apc2_eqRefl Γ₂ Δ₂ prev2) hPow2)
        (.ax _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
    have hSplit : RelAPC2Proof Γ₂ (.disj
        (.conj (.le prev2 w2) (.le (relSuccTerm2 w2) (relAddTerm2 prev2 hw2)))
        (.conj (.le (relAddTerm2 prev2 hw2) w2)
          (.le (relSuccTerm2 w2) (relAddTerm2 (relAddTerm2 prev2 hw2) hw2))) :: Δ₂) :=
      apc2_mp2Ax Γ₂ Δ₂ (.addIntervalSplitAx prev2 hw2 w2)
        (.ax _ (.tail _ List.mem_cons_self) List.mem_cons_self) hInS0
    have hSpecHL : RelAPC2Proof Γ₂ (relSigmaSpecForm (.ofRelPV1 (.comp .s0 (fun _ => .proj 3)))
        (.ofRelPV1 hasInPredRel) (relVec4 prev2 hw2 tY2 tN2) :: Δ₂) :=
      .basicAx Γ₂ Δ₂ (.sigmaSpec _ _ _)
    have h01 := apc2_conjProj1 hSpecHL
    refine apc2_byCasesDisj (apc2_swapR (apc2_wR _ h01)) ?_ ?_
    · -- Case 1: `hasLeft = 0`, hence right half `prev2 + hw2 ≤ w2 ≤ 2N2`!
      let Γ_c1 : List (RelAPC2Form (ctx + 2)) := .eq hasLeft relZeroTerm2 :: Γ₂
      refine apc2_byCasesDisj (apc2_swapR (apc2_wR _ (apc2_wL (.eq hasLeft relZeroTerm2) hSplit))) ?_ ?_
      · -- Subcase `w2` in left half contradicts `hasLeft = 0`:
        let Γ_c1a := .conj (.le prev2 w2) (.le (relSuccTerm2 w2) (relAddTerm2 prev2 hw2)) :: Γ_c1
        have hHL1 : RelAPC2Proof Γ_c1a (.eq (.app hasInFunc (relVec4 prev2 hw2 tY2 tN2)) relOneTerm2 :: Δ₂) :=
          apc2_hasIn_intro w2 prev2 hw2 tY2 tN2
            (.ax _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
            (apc2_conjProj1 (apc2_ax0 Γ_c1 Δ₂ _))
            (apc2_conjProj2 (apc2_ax0 Γ_c1 Δ₂ _))
            (.ax _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) List.mem_cons_self)
        have h0eq1 : RelAPC2Proof Γ_c1a (.eq relZeroTerm2 relOneTerm2 :: Δ₂) :=
          apc2_eqTrans (apc2_eqSym (.ax (.eq hasLeft relZeroTerm2)
            (.tail _ List.mem_cons_self) List.mem_cons_self)) hHL1
        exact apc2_wR _ (apc2_contraNeg _ (apc2_eqSym h0eq1) (apc2_oneNeZero Γ_c1a Δ₂))
      · -- Subcase `prev2 + hw2 ≤ w2 ∧ w2 + 1 ≤ (prev2 + hw2) + hw2`:
        let Γ_c1b := .conj (.le (relAddTerm2 prev2 hw2) w2)
          (.le (relSuccTerm2 w2) (relAddTerm2 (relAddTerm2 prev2 hw2) hw2)) :: Γ_c1
        have hLoW := apc2_conjProj1 (apc2_ax0 Γ_c1 Δ₂ (.conj (.le (relAddTerm2 prev2 hw2) w2)
          (.le (relSuccTerm2 w2) (relAddTerm2 (relAddTerm2 prev2 hw2) hw2))))
        have hHiW := apc2_conjProj2 (apc2_ax0 Γ_c1 Δ₂ (.conj (.le (relAddTerm2 prev2 hw2) w2)
          (.le (relSuccTerm2 w2) (relAddTerm2 (relAddTerm2 prev2 hw2) hw2))))
        have hBdRight := apc2_leTrans hLoW
          (.ax _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
        have hStepEq := apc2_mpAx Γ_c1b Δ₂ (.condFalseAx hasLeft prev2 (relAddTerm2 prev2 hw2))
          (.ax (.eq hasLeft relZeroTerm2) (.tail _ List.mem_cons_self) List.mem_cons_self)
        have hMinLeft := apc2_minEqLeft (apc2_eqSubstLeftLe (apc2_eqSym hStepEq) hBdRight)
        have hLoEq : RelAPC2Proof Γ_c1b (.eq lo2 (relAddTerm2 prev2 hw2) :: Δ₂) :=
          apc2_eqTrans (apc2_wL _ (apc2_wL _ hLrn)) (apc2_eqTrans hMinLeft hStepEq)
        have hGoal1 : RelAPC2Proof Γ_c1b (.le lo2 t2N2 :: Δ₂) :=
          apc2_eqSubstLeftLe (apc2_eqSym hLoEq) hBdRight
        have hGoal2 := apc2_hasIn_intro w2 lo2 hw2 tY2 tN2
          (.ax _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
          (apc2_eqSubstLeftLe (apc2_eqSym hLoEq) hLoW)
          (apc2_eqSubstRightLe
            (apc2_congVec2 (.ofRelPV1 (liftPureToRel BoundedArithmeticCollapseCore.addFunc))
              (apc2_eqSym hLoEq) (apc2_eqRefl Γ_c1b Δ₂ hw2))
            hHiW)
          (.ax _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) List.mem_cons_self)
        exact .conjR Γ_c1b Δ₂ _ _ hGoal1 hGoal2
    · -- Case 2: `hasLeft = 1`, hence `stepTerm = prev2 ≤ 2N2`!
      let Γ_c2 : List (RelAPC2Form (ctx + 2)) := .eq hasLeft relOneTerm2 :: Γ₂
      have hNe0 := apc2_eqSubstLeftNe (apc2_eqSym (apc2_ax0 Γ₂ Δ₂ (.eq hasLeft relOneTerm2)))
        (apc2_oneNeZero Γ_c2 Δ₂)
      have hStepEq := apc2_mpAx Γ_c2 Δ₂ (.condTrueAx hasLeft prev2 (relAddTerm2 prev2 hw2)) hNe0
      have hPrevBd2 : RelAPC2Proof Γ_c2 (.le prev2 t2N2 :: Δ₂) := by
        have hHalf2 : RelAPC2Proof Γ₂ (.le (relHalfTerm2 c2) t2N2 :: Δ₂) :=
          apc2_leTrans (apc2_halfLe Γ₂ Δ₂ c2) hcBd
        have hPrevΓ₂ : RelAPC2Proof Γ₂ (.le prev2 t2N2 :: Δ₂) :=
          apc2_conjProj1 (apc2_mp (.ax _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ List.mem_cons_self)))))) List.mem_cons_self) hHalf2)
        exact apc2_wL (.eq hasLeft relOneTerm2) hPrevΓ₂
      have hMinLeft := apc2_minEqLeft (apc2_eqSubstLeftLe (apc2_eqSym hStepEq) hPrevBd2)
      have hLoEq : RelAPC2Proof Γ_c2 (.eq lo2 prev2 :: Δ₂) :=
        apc2_eqTrans (apc2_wL _ hLrn) (apc2_eqTrans hMinLeft hStepEq)
      have hGoal1 : RelAPC2Proof Γ_c2 (.le lo2 t2N2 :: Δ₂) :=
        apc2_eqSubstLeftLe (apc2_eqSym hLoEq) hPrevBd2
      have hGoal2 : RelAPC2Proof Γ_c2 (.eq (.app hasInFunc (relVec4 lo2 hw2 tY2 tN2)) relOneTerm2 :: Δ₂) :=
        apc2_eqSubstCongr prev2 lo2
          (.eq (.app hasInFunc (relVec4 (.var 0) (hw2.rename Fin.succ) (tY2.rename Fin.succ) (tN2.rename Fin.succ)))
            relOneTerm2)
          (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
                relOneTerm2_subst, relAPC2Term_rename_substOne2]; rfl)
          (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2,
                relOneTerm2_subst, relAPC2Term_rename_substOne2]; rfl)
          (apc2_eqSym hLoEq) (apc2_ax0 Γ₂ Δ₂ (.eq hasLeft relOneTerm2))
      exact .conjR Γ_c2 Δ₂ _ _ hGoal1 hGoal2
  have hPind := RelAPC2Proof.pind Γ Δ invBody (.inl rfl) (relS0Term2 tN) hBase hStep
  have hFin : RelAPC2Proof Γ
      (.conj (.le (.app loLoopFunc (relVec3 (relS0Term2 tN) tY tN)) (relS0Term2 tN))
        (.eq (.app hasInFunc (relVec4 (.app loLoopFunc (relVec3 (relS0Term2 tN) tY tN))
          (relHalvePowTerm2 (relS0Term2 tN) (relS0Term2 tN)) tY tN)) relOneTerm2) :: Δ) := by
    have hsub : invBody.subst (relSubstOne2 (relS0Term2 tN)) =
        .impl (.le (relS0Term2 tN) (relS0Term2 tN))
          (.conj (.le (.app loLoopFunc (relVec3 (relS0Term2 tN) tY tN)) (relS0Term2 tN))
            (.eq (.app hasInFunc (relVec4 (.app loLoopFunc (relVec3 (relS0Term2 tN) tY tN))
              (relHalvePowTerm2 (relS0Term2 tN) (relS0Term2 tN)) tY tN)) relOneTerm2)) := by
      simp only [invBody, RelAPC2Form.subst, RelAPC2Term.subst, relS0Term2, relHalvePowTerm2,
        relVec2_subst2, relVec3_subst2, relVec4_subst2, relOneTerm2_subst,
        relAPC2Term_rename_substOne2]
      rfl
    rw [hsub] at hPind
    exact apc2_mp hPind (apc2_leRefl Γ Δ _)
  have hInvEq : RelAPC2Proof Γ (.eq (.app invFunc (relVec2 tY tN))
      (.app loLoopFunc (relVec3 (relS0Term2 tN) tY tN)) :: Δ) := by
    have h1 := apc2_compEq Γ Δ loLoopFunc (relVec3 (.ofRelPV1 (.comp .s0 (fun _ => .proj 1)))
      (.ofRelPV1 (.proj 0)) (.ofRelPV1 (.proj 1))) (relVec2 tY tN)
    have hv : (fun j : Fin 3 =>
        RelAPC2Term.app (relVec3 (.ofRelPV1 (.comp .s0 (fun _ => .proj 1)))
          (.ofRelPV1 (.proj 0)) (.ofRelPV1 (.proj 1)) j) (relVec2 tY tN)) =
        relVec3 (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 1))) (relVec2 tY tN))
          (.app (.ofRelPV1 (.proj 0)) (relVec2 tY tN))
          (.app (.ofRelPV1 (.proj 1)) (relVec2 tY tN)) := by
      funext j; fin_cases j <;> rfl
    rw [hv] at h1
    have h2N : RelAPC2Proof Γ (.eq (.app (.ofRelPV1 (.comp .s0 (fun _ => .proj 1)))
        (relVec2 tY tN)) (relS0Term2 tN) :: Δ) :=
      apc2_eqTrans (apc2_ofRelPV1_compEq Γ Δ .s0 (fun _ => .proj 1) (relVec2 tY tN))
        (apc2_congVec1 (.ofRelPV1 .s0) (apc2_ofRelPV1_projEq Γ Δ 1 (relVec2 tY tN)))
    exact apc2_eqTrans h1 (apc2_congVec3 loLoopFunc h2N
      (apc2_ofRelPV1_projEq Γ Δ 0 (relVec2 tY tN))
      (apc2_ofRelPV1_projEq Γ Δ 1 (relVec2 tY tN)))
  have hInvBd : RelAPC2Proof Γ (.le (.app invFunc (relVec2 tY tN)) (relS0Term2 tN) :: Δ) :=
    apc2_eqSubstLeftLe (apc2_eqSym hInvEq) (apc2_conjProj1 hFin)
  have hSelf1 : RelAPC2Proof Γ
      (.eq (relHalvePowTerm2 (relS0Term2 tN) (relS0Term2 tN)) relOneTerm2 :: Δ) :=
    .basicAx Γ Δ (by
      have ha := ArithBasicAx.halvePowSelf (.var (0 : Fin 1))
      simpa only [liftPureFormToRel, liftPureTermToRel, RelAPC2Form.ofRelBuss, RelAPC2Form.subst,
        BoundedArithmeticCollapseCore.halvePowTerm, relHalvePowTerm2, RelAPC2Term.ofRelPV1,
        RelAPC2Term.subst, ofRelPV1_liftPure_vec2_subst, ofRelPV1_liftPure_one_subst] using
        RelAPC2Ax.ofArithBasic (fun (_ : Fin 1) => relS0Term2 tN) ha)
  have hHasUnit : RelAPC2Proof Γ (.eq (.app hasInFunc (relVec4 (.app invFunc (relVec2 tY tN))
      relOneTerm2 tY tN)) relOneTerm2 :: Δ) :=
    apc2_eqSubstCongr (.app loLoopFunc (relVec3 (relS0Term2 tN) tY tN))
      (.app invFunc (relVec2 tY tN))
      (.eq (.app hasInFunc (relVec4 (.var 0) relOneTerm2 (tY.rename Fin.succ) (tN.rename Fin.succ)))
        relOneTerm2)
      (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2, relOneTerm2_subst,
            relAPC2Term_rename_substOne2]; rfl)
      (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2, relOneTerm2_subst,
            relAPC2Term_rename_substOne2]; rfl)
      (apc2_eqSym hInvEq)
      (apc2_eqSubstCongr (relHalvePowTerm2 (relS0Term2 tN) (relS0Term2 tN)) relOneTerm2
        (.eq (.app hasInFunc (relVec4 ((RelAPC2Term.app loLoopFunc
          (relVec3 (relS0Term2 tN) tY tN)).rename Fin.succ)
          (.var 0) (tY.rename Fin.succ) (tN.rename Fin.succ))) relOneTerm2)
        (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2, relOneTerm2_subst,
              relAPC2Term_rename_substOne2]; rfl)
        (by simp only [RelAPC2Form.subst, RelAPC2Term.subst, relVec4_subst2, relOneTerm2_subst,
              relAPC2Term_rename_substOne2]; rfl)
        hSelf1 (apc2_conjProj2 hFin))
  have hInvVal : RelAPC2Proof Γ (.eq (relOracleTerm2 tN (.app invFunc (relVec2 tY tN))) tY :: Δ) := by
    refine apc2_hasIn_elim (.app invFunc (relVec2 tY tN)) relOneTerm2 tY tN
      (apc2_swapR (apc2_wR _ hHasUnit)) ?_
    let w : RelAPC2Term (ctx + 1) := .var 0
    let inv' : RelAPC2Term (ctx + 1) := (RelAPC2Term.app invFunc (relVec2 tY tN)).rename Fin.succ
    let tN' := tN.rename Fin.succ
    let tY' := tY.rename Fin.succ
    let Δ' := (.eq (relOracleTerm2 tN (.app invFunc (relVec2 tY tN))) tY :: Δ).map (·.rename Fin.succ)
    let Γh : List (RelAPC2Form (ctx + 1)) :=
      .le w (relS0Term2 tN') ::
      .le inv' w ::
      .le (relSuccTerm2 w) (relAddTerm2 inv' relOneTerm2) ::
      .eq (relOracleTerm2 tN' w) tY' ::
      Γ.map (·.rename Fin.succ)
    have hG : (.le (.var 0) (relS0Term2 (tN.rename Fin.succ)) ::
        .le ((RelAPC2Term.app invFunc (relVec2 tY tN)).rename Fin.succ) (.var 0) ::
        .le (relSuccTerm2 (.var 0))
          (relAddTerm2 ((RelAPC2Term.app invFunc (relVec2 tY tN)).rename Fin.succ)
            (relOneTerm2.rename Fin.succ)) ::
        .eq (relOracleTerm2 (tN.rename Fin.succ) (.var 0)) (tY.rename Fin.succ) ::
        Γ.map (·.rename Fin.succ)) = Γh := by
      simp only [Γh, w, tN', inv', tY', relOneTerm2_rename]
    rw [hG]
    have hAddOne : RelAPC2Proof Γh (.eq (relAddTerm2 inv' relOneTerm2) (relSuccTerm2 inv') :: Δ') :=
      .basicAx Γh Δ' (by
        have ha := ArithBasicAx.addOneSucc (.var (0 : Fin 1))
        simpa only [liftPureFormToRel, liftPureTermToRel, RelAPC2Form.ofRelBuss, RelAPC2Form.subst,
          BoundedArithmeticCollapseCore.addTerm, BoundedArithmeticCollapseCore.succTerm,
          relAddTerm2, relSuccTerm2, relSuccTerm, RelAPC2Term.ofRelPV1, RelAPC2Term.subst,
          ofRelPV1_liftPure_vec2_subst, ofRelPV1_liftPure_one_subst] using
          RelAPC2Ax.ofArithBasic (fun (_ : Fin 1) => inv') ha)
    have hLeSucc : RelAPC2Proof Γh (.le (relSuccTerm2 w) (relSuccTerm2 inv') :: Δ') :=
      apc2_eqSubstRightLe hAddOne
        (.ax _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
    have hwEqInv : RelAPC2Proof Γh (.eq w inv' :: Δ') :=
      apc2_mp2Ax Γh Δ' (.eqOfUnitIntervalAx inv' w)
        (.ax _ (.tail _ List.mem_cons_self) List.mem_cons_self) hLeSucc
    have hValW : RelAPC2Proof Γh (.eq (relOracleTerm2 tN' w) tY' :: Δ') :=
      .ax _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self
    exact .weaken (fun _ hm => hm)
      (fun _ hm => by
        rcases List.mem_cons.mp hm with rfl | h1
        · exact List.mem_cons_self
        · exact h1)
      (apc2_eqSubstCongr w inv'
        (.eq (relOracleTerm2 (tN'.rename Fin.succ) (.var 0)) (tY'.rename Fin.succ))
        (by simp only [RelAPC2Form.subst, relOracleTerm2, RelAPC2Term.subst,
              relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
        (by simp only [RelAPC2Form.subst, RelAPC2Form.rename, relOracleTerm2, RelAPC2Term.subst,
              RelAPC2Term.rename, relVec2_subst2, relVec2_rename2, inv', tN', tY',
              relAPC2Term_rename_substOne2]; rfl)
        hwEqInv hValW)
  exact ⟨hInvBd, hInvVal⟩

private theorem ofRelPV1_relVec2 {ctx : Nat} (a b : RelPV1Term ctx) :
    (fun j : Fin 2 => RelAPC2Term.ofRelPV1 (relVec2 a b j)) =
      relVec2 (.ofRelPV1 a) (.ofRelPV1 b) := by
  funext j; fin_cases j <;> rfl

private theorem ofRelPV1_relVec3 {ctx : Nat} (a b c : RelPV1Term ctx) :
    (fun j : Fin 3 => RelAPC2Term.ofRelPV1 (relVec3 a b c j)) =
      relVec3 (.ofRelPV1 a) (.ofRelPV1 b) (.ofRelPV1 c) := by
  funext j; fin_cases j <;> rfl

private theorem ofRelBuss_wphpBody :
    RelAPC2Form.ofRelBuss wphpBody =
      let tN : RelAPC2Term 2 := .var 1
      let t2N := relS0Term2 tN
      let i := maxRowGet02 t2N (.var 0)
      let j := maxRowGet12 t2N (.var 0)
      let fi := relOracleTerm2 tN i
      let fj := relOracleTerm2 tN j
      .disj (.eq tN relZeroTerm2)
        (.disj (.conj (.le i t2N) (.eq fi tN))
          (.conj (.le i t2N) (.conj (.le j t2N) (.conj (.neg (.eq i j)) (.eq fi fj))))) := by
  simp only [wphpBody, RelAPC2Form.ofRelBuss, maxRowGet0, maxRowGet1,
    maxRowGet02, maxRowGet12, relSeqGetTerm, relSeqGetTerm2, relPairTerm, relPairTerm2,
    relS0Term, relS0Term2, relOracleTerm, relOracleTerm2, relOneTerm, relOneTerm2,
    relZeroTerm, relZeroTerm2, RelAPC2Term.ofRelPV1, ofRelPV1_relVec2]

private theorem ofRelBuss_wphpBody_subst {ctx : Nat} (p tN : RelAPC2Term ctx) :
    let t2N := relS0Term2 tN
    let i := maxRowGet02 t2N p
    let j := maxRowGet12 t2N p
    let fi := relOracleTerm2 tN i
    let fj := relOracleTerm2 tN j
    (RelAPC2Form.ofRelBuss wphpBody).subst (relVec2D p tN) =
      .disj (.eq tN relZeroTerm2)
        (.disj (.conj (.le i t2N) (.eq fi tN))
          (.conj (.le i t2N) (.conj (.le j t2N) (.conj (.neg (.eq i j)) (.eq fi fj))))) := by
  simp only [wphpBody, RelAPC2Form.ofRelBuss, RelAPC2Form.subst,
    ofRelPV1_relS0Term_subst, ofRelPV1_relZeroTerm_subst, ofRelPV1_relOracleTerm_subst,
    ofRelPV1_maxRowGet0_subst, ofRelPV1_maxRowGet1_subst]
  rfl

private theorem ofRelBuss_wphpForm :
    RelAPC2Form.ofRelBuss wphpForm =
      .exB (maxRowBound2 (relS0Term2 (.var 0))) (RelAPC2Form.ofRelBuss wphpBody) := by
  simp only [wphpForm, RelAPC2Form.ofRelBuss, maxRowBound, maxRowBound2, relSmashTerm,
    relS1Term, relSmashTerm2, relS1Term2, relS0Term, relS0Term2, relOneTerm, relOneTerm2,
    relZeroTerm, relZeroTerm2, RelAPC2Term.ofRelPV1, ofRelPV1_relVec2]

private theorem wphpBody_substOne_ctx1 (p : RelAPC2Term 1) :
    (RelAPC2Form.ofRelBuss wphpBody).subst (relSubstOne2 p) =
      (RelAPC2Form.ofRelBuss wphpBody).subst (relVec2D p (.var 0)) := by
  congr 1; funext i; fin_cases i <;> rfl

private theorem wphpBody_rename_lift_substOne (p : RelAPC2Term 2) :
    ((RelAPC2Form.ofRelBuss wphpBody).rename (liftRen Fin.succ)).subst (relSubstOne2 p) =
      (RelAPC2Form.ofRelBuss wphpBody).subst (relVec2D p (.var 1)) := by
  rw [ofRelBuss_wphpBody_subst, ofRelBuss_wphpBody]
  simp only [RelAPC2Form.rename, RelAPC2Form.subst, maxRowGet02, maxRowGet12,
    relSeqGetTerm2, relPairTerm2, relS0Term2, relOracleTerm2,
    RelAPC2Term.rename, RelAPC2Term.subst, relVec2_rename2, relVec2_subst2,
    relZeroTerm2_rename, relZeroTerm2_subst, relOneTerm2_rename, relOneTerm2_subst]
  rfl

/-- **Constructive `APC₂(α) ⊢ WPHP(α)` (`relAPC2_proves_wphp`):**
`RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]` derives the weak pigeonhole principle
`WPHP_{N}^{2N}(α)` via `OPEN(PV(Σ₁ᵇ(α)))-PIND` binary-search inversion (`invFunc`) and
`dWPHP(PV(Σ₁ᵇ(α)))` (`RelAPC2Ax.dwphp2`). -/
theorem relAPC2_proves_wphp :
    Nonempty (RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]) := by
  refine ⟨?_⟩
  rw [ofRelBuss_wphpForm]
  let tN : RelAPC2Term 1 := .var 0
  let t2N : RelAPC2Term 1 := relS0Term2 tN
  let boundT : RelAPC2Term 1 := maxRowBound2 t2N
  let body1 : RelAPC2Form 2 := RelAPC2Form.ofRelBuss wphpBody
  refine apc2_byCasesEq tN relZeroTerm2 ?_ ?_
  · -- Case `N = 0`: witness `p = relZeroTerm2`.
    refine .exBR _ _ boundT relZeroTerm2 body1 (apc2_leZero _ _ _) ?_
    rw [wphpBody_substOne_ctx1, ofRelBuss_wphpBody_subst]
    exact .disjR _ _ _ _ (.ax (.eq tN relZeroTerm2) List.mem_cons_self List.mem_cons_self)
  · -- Case `N ≠ 0`: apply `dwphp2 tN (.app invFunc (relVec2 (.var 0) (.var 1)))`.
    let fInv : RelAPC2Term 2 := .app invFunc (relVec2 (.var 0) (.var 1))
    let dw := RelAPC2Proof.basicAx [.neg (.eq tN relZeroTerm2)] [] (RelAPC2Ax.dwphp2 tN fInv)
    let xWit := apc2_mp dw (apc2_ax0 [] [] _)
    refine .cut _ _ _ (apc2_swapR (apc2_wR _ xWit)) (.exBL _ _ (relS0Term2 tN) _ ?_)
    have hMap : (([.exB boundT body1] : List (RelAPC2Form 1)).map (·.rename Fin.succ)) =
        [.exB (maxRowBound2 (relS0Term2 (.var 1))) (body1.rename (liftRen Fin.succ))] := by
      simp only [List.map_cons, List.map_nil, RelAPC2Form.rename, boundT, maxRowBound2,
        relSmashTerm2, relS1Term2, relOneTerm2_rename, relS0Term2, RelAPC2Term.rename,
        relVec2_rename2]
      rfl
    rw [hMap]
    let x₀ : RelAPC2Term 2 := .var 0
    let tN2 : RelAPC2Term 2 := .var 1
    let t2N2 : RelAPC2Term 2 := relS0Term2 tN2
    let boundT2 : RelAPC2Term 2 := maxRowBound2 t2N2
    let body2 : RelAPC2Form 3 := body1.rename (liftRen Fin.succ)
    -- Cleanly unpack `relDwphp2Matrix` from the 2nd hypothesis of `.exBL` (`conjL`):
    refine .weaken (fun _ hm => hm) (fun _ hm => hm)
      (.cut _ [.exB boundT2 body2] (relDwphp2Matrix tN (relS0Term2 tN) fInv) ?_ ?_)
    · exact .ax _ (.tail _ List.mem_cons_self) List.mem_cons_self
    · let allForm : RelAPC2Form 2 := RelAPC2Form.allB (tN.rename Fin.succ)
        (.impl (relLtForm2 (.var 0) ((tN.rename Fin.succ).rename Fin.succ))
          (.neg (.eq (fInv.rename (liftRen Fin.succ)) (.var (Fin.succ 0)))))
      let Γw : List (RelAPC2Form 2) := [relLtForm2 x₀ t2N2, allForm]
      refine .conjL _ _ _ _ ?_
      suffices hMain : RelAPC2Proof Γw [.exB boundT2 body2] from
        .weaken (fun φ hm => by
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hrest with rfl | hbad
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · cases hbad) (fun _ hm => hm) hMain
      have hx0Le : RelAPC2Proof Γw [.le x₀ t2N2] :=
        (apc2_ltConj (apc2_ax0 [allForm] [] (relLtForm2 x₀ t2N2))).1
      let v : RelAPC2Term 2 := relOracleTerm2 tN2 x₀
      have hvLe : RelAPC2Proof Γw [.le v tN2] :=
        apc2_oracleLeBound Γw [] tN2 x₀
      refine apc2_byCasesEq v tN2 ?_ ?_
      · -- Subcase `v = tN2` (overflow `f(x0) = N`): pack `(x0, x0)`.
        let p : RelAPC2Term 2 := maxRowPack2 t2N2 x₀ x₀
        have hx0LeW : RelAPC2Proof (.eq v tN2 :: Γw) [.le x₀ t2N2] :=
          apc2_wL (.eq v tN2) hx0Le
        have hpBd : RelAPC2Proof (.eq v tN2 :: Γw) [.le p boundT2] :=
          apc2_maxRowPack_le (.eq v tN2 :: Γw) [] t2N2 x₀ x₀ hx0LeW hx0LeW
        have hGet0 : RelAPC2Proof (.eq v tN2 :: Γw) [.eq (maxRowGet02 t2N2 p) x₀] :=
          apc2_maxRowGet0_pack (.eq v tN2 :: Γw) [] t2N2 x₀ x₀ hx0LeW
        have hGet0Le : RelAPC2Proof (.eq v tN2 :: Γw) [.le (maxRowGet02 t2N2 p) t2N2] :=
          apc2_eqSubstLeftLe (apc2_eqSym hGet0) hx0LeW
        have hGet0Val : RelAPC2Proof (.eq v tN2 :: Γw)
            [.eq (relOracleTerm2 tN2 (maxRowGet02 t2N2 p)) tN2] :=
          apc2_eqSubstCongr x₀ (maxRowGet02 t2N2 p)
            (.eq (relOracleTerm2 (tN2.rename Fin.succ) (.var 0)) (tN2.rename Fin.succ))
            (by simp only [RelAPC2Form.subst, relOracleTerm2, RelAPC2Term.subst,
                  relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
            (by simp only [RelAPC2Form.subst, relOracleTerm2, RelAPC2Term.subst,
                  relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
            (apc2_eqSym hGet0) (apc2_ax0 Γw [] (.eq v tN2))
        refine .exBR (.eq v tN2 :: Γw) [] boundT2 p body2 hpBd ?_
        rw [wphpBody_rename_lift_substOne p, ofRelBuss_wphpBody_subst]
        exact .disjR _ [] _ _ (apc2_wR _ (.disjR _ [] _ _
          (apc2_swapR (apc2_wR _ (.conjR _ [] _ _ hGet0Le hGet0Val)))))
      · -- Subcase `v ≠ tN2`: since `v ≤ tN2`, `v < tN2`, apply `allBL` at `v` and `apc2_inv_correct`.
        let x₁ : RelAPC2Term 2 := .app invFunc (relVec2 v tN2)
        let Γn : List (RelAPC2Form 2) := .neg (.eq v tN2) :: Γw
        have hvLt : RelAPC2Proof Γn [.le (relSuccTerm2 v) tN2] :=
          apc2_ltToSuccLe (apc2_wL (.neg (.eq v tN2)) hvLe)
            (apc2_ax0 Γw [] (.neg (.eq v tN2)))
        have hvNotLe : RelAPC2Proof Γn [.neg (.le tN2 v)] :=
          apc2_ltToLeNotLe hvLt
        have hvLtT : RelAPC2Proof Γn [.le v tN2] :=
          apc2_wL (.neg (.eq v tN2)) hvLe
        have hInvNe : RelAPC2Proof Γn [.neg (.eq x₁ x₀)] := by
          have hallMem : allForm ∈ Γn := .tail _ (.tail _ List.mem_cons_self)
          refine .cut Γn [.neg (.eq x₁ x₀)] allForm
            (apc2_swapR (apc2_wR (.neg (.eq x₁ x₀)) (.ax allForm hallMem List.mem_cons_self)))
            (.allBL Γn [.neg (.eq x₁ x₀)] tN2 v _
              (apc2_swapR (apc2_wR (.neg (.eq x₁ x₀)) hvLtT)) ?_)
          have hsub : ((RelAPC2Form.impl (relLtForm2 (.var 0) ((tN.rename Fin.succ).rename Fin.succ))
              (.neg (.eq (fInv.rename (liftRen Fin.succ)) (.var (Fin.succ 0))))).subst
              (relSubstOne2 v)) =
              .impl (relLtForm2 v tN2) (.neg (.eq x₁ x₀)) := by
            simp only [RelAPC2Form.subst, relLtForm2, RelAPC2Term.subst, relSubstOne2,
              fInv, RelAPC2Term.rename, liftRen, relVec2_rename2, relVec2_subst2, x₁, x₀, tN2, tN]
            rfl
          rw [hsub]
          exact .implL Γn [.neg (.eq x₁ x₀)] _ _
            (apc2_swapR (apc2_wR (.neg (.eq x₁ x₀)) hvNotLe))
            (apc2_ax0 Γn [] (.neg (.eq x₁ x₀)))
        obtain ⟨hx1Bd, hx1Val⟩ := apc2_inv_correct Γn [] x₀ v tN2
          (apc2_wL (.neg (.eq v tN2)) hx0Le) (apc2_eqRefl Γn [] v)
        let p : RelAPC2Term 2 := maxRowPack2 t2N2 x₀ x₁
        have hx0LeW : RelAPC2Proof Γn [.le x₀ t2N2] :=
          apc2_wL (.neg (.eq v tN2)) hx0Le
        have hpBd : RelAPC2Proof Γn [.le p boundT2] :=
          apc2_maxRowPack_le Γn [] t2N2 x₀ x₁ hx0LeW hx1Bd
        have hGet0 := apc2_maxRowGet0_pack Γn [] t2N2 x₀ x₁ hx0LeW
        have hGet1 := apc2_maxRowGet1_pack Γn [] t2N2 x₀ x₁ hx1Bd
        have hG0Le : RelAPC2Proof Γn [.le (maxRowGet02 t2N2 p) t2N2] :=
          apc2_eqSubstLeftLe (apc2_eqSym hGet0) hx0LeW
        have hG1Le : RelAPC2Proof Γn [.le (maxRowGet12 t2N2 p) t2N2] :=
          apc2_eqSubstLeftLe (apc2_eqSym hGet1) hx1Bd
        have hG0NeG1 : RelAPC2Proof Γn [.neg (.eq (maxRowGet02 t2N2 p) (maxRowGet12 t2N2 p))] := by
          have h1 : RelAPC2Proof Γn [.neg (.eq (maxRowGet02 t2N2 p) x₁)] :=
            apc2_eqSubstLeftNe (apc2_eqSym hGet0)
              (show RelAPC2Proof Γn [.neg (.eq x₀ x₁)] from by
                refine .negR Γn [] _ ?_
                exact apc2_contraNeg (.eq x₁ x₀) (apc2_eqSym (apc2_ax0 Γn [] (.eq x₀ x₁)))
                  (apc2_wL (.eq x₀ x₁) hInvNe))
          refine .negR Γn [] _ ?_
          have hEqX0X1 := apc2_eqTrans
            (apc2_ax0 Γn [] (.eq (maxRowGet02 t2N2 p) (maxRowGet12 t2N2 p)))
            (apc2_wL (.eq (maxRowGet02 t2N2 p) (maxRowGet12 t2N2 p)) hGet1)
          exact apc2_contraNeg (.eq (maxRowGet02 t2N2 p) x₁) hEqX0X1
            (apc2_wL (.eq (maxRowGet02 t2N2 p) (maxRowGet12 t2N2 p)) h1)
        have hF0EqF1 : RelAPC2Proof Γn
            [.eq (relOracleTerm2 tN2 (maxRowGet02 t2N2 p))
              (relOracleTerm2 tN2 (maxRowGet12 t2N2 p))] := by
          have h0V : RelAPC2Proof Γn [.eq (relOracleTerm2 tN2 (maxRowGet02 t2N2 p)) v] :=
            apc2_eqSubstCongr x₀ (maxRowGet02 t2N2 p)
              (.eq (relOracleTerm2 (tN2.rename Fin.succ) (.var 0)) (v.rename Fin.succ))
              (by simp only [RelAPC2Form.subst, relOracleTerm2, RelAPC2Term.subst,
                    relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
              (by simp only [RelAPC2Form.subst, relOracleTerm2, RelAPC2Term.subst,
                    relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
              (apc2_eqSym hGet0) (apc2_eqRefl Γn [] v)
          have h1V : RelAPC2Proof Γn [.eq (relOracleTerm2 tN2 (maxRowGet12 t2N2 p)) v] :=
            apc2_eqSubstCongr x₁ (maxRowGet12 t2N2 p)
              (.eq (relOracleTerm2 (tN2.rename Fin.succ) (.var 0)) (v.rename Fin.succ))
              (by simp only [RelAPC2Form.subst, relOracleTerm2, RelAPC2Term.subst,
                    relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
              (by simp only [RelAPC2Form.subst, relOracleTerm2, RelAPC2Term.subst,
                    relVec2_subst2, relAPC2Term_rename_substOne2]; rfl)
              (apc2_eqSym hGet1) hx1Val
          exact apc2_eqTrans h0V (apc2_eqSym h1V)
        refine .exBR Γn [] boundT2 p body2 hpBd ?_
        rw [wphpBody_rename_lift_substOne p, ofRelBuss_wphpBody_subst]
        refine .disjR Γn [] _ _ (apc2_wR _ (.disjR Γn [] _ _
          (apc2_wR _ (.conjR Γn [] _ _ hG0Le
            (.conjR Γn [] _ _ hG1Le
              (.conjR Γn [] _ _ hG0NeG1 hF0EqF1))))))

/-! ## Section 2: `RelAPC1Proof` Calculus, `APC₁(α) ⊆ APC₂(α)`, and Soundness -/

/-- Relativized `dWPHP(PV(α))` Skolem hypothesis `⟨a, f, y⟩` in context `ctx`. -/
structure RelDWPHPHyp (ctx : Nat) where
  -- Domain bound term `a(x) > 0`.
  a : RelPV1Term ctx
  -- Map term `f(z, x)` taking `.var 0 = z < a` to `[0, 2a)`.
  f : RelPV1Term (ctx + 1)
  -- Witnessed non-image term `y` satisfying `a ≠ 0 → y < 2a ∧ ∀ z < a, f(z) ≠ y`.
  y : RelPV1Term ctx
  deriving DecidableEq

/-- Weakening / variable renaming of a `RelDWPHPHyp` hypothesis. -/
def RelDWPHPHyp.rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (h : RelDWPHPHyp c₁) :
    RelDWPHPHyp c₂ :=
  ⟨h.a.rename r, h.f.rename (liftRen r), h.y.rename r⟩

private def relLtForm {ctx : Nat} (a b : RelPV1Term ctx) : RelBussForm ctx :=
  .neg (.le b a)

/-- Quantifier-free anti-collision formula instantiated at term `u` for hypothesis `h`. -/
def relDwphpAntiCol {ctx : Nat} (h : RelDWPHPHyp ctx) (u : RelPV1Term ctx) :
    RelBussForm ctx :=
  .impl (.neg (.eq h.a relZeroTerm))
    (.conj (relLtForm h.y (relS0Term h.a))
      (.impl (relLtForm u h.a) (.neg (.eq (h.f.subst (relSubstOne u)) h.y))))

/-- `relDwphpAntiCol h u` is quantifier-free (`IsRelSigma0b = true`) and hence `Σ₁ᵇ(α)`. -/
theorem relDwphpAntiCol_isSigma0b {ctx : Nat} (h : RelDWPHPHyp ctx) (u : RelPV1Term ctx) :
    IsRelSigma0b (relDwphpAntiCol h u) = true := by
  simp [relDwphpAntiCol, relLtForm, IsRelSigma0b]

/-- `relDwphpAntiCol h u` is `Σ₁ᵇ(α)` (`IsRelSigma1b = true`). -/
theorem relDwphpAntiCol_isSigma1b {ctx : Nat} (h : RelDWPHPHyp ctx) (u : RelPV1Term ctx) :
    IsRelSigma1b (relDwphpAntiCol h u) = true :=
  isRelSigma1b_of_isRelSigma0b (relDwphpAntiCol_isSigma0b h u)

/-- Semantic satisfaction of `RelDWPHPHyp` hypothesis `h` under oracle `α` and valuation `ρ`. -/
def RelHypSat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (h : RelDWPHPHyp ctx) : Prop :=
  evalRelTerm α ρ h.a ≠ 0 →
    evalRelTerm α ρ h.y < 2 * evalRelTerm α ρ h.a ∧
    ∀ x < evalRelTerm α ρ h.a,
      evalRelTerm α (consEnv x ρ) h.f ≠ evalRelTerm α ρ h.y

/-- Conjunctive semantic satisfaction of a list of `RelDWPHPHyp` hypotheses. -/
def RelHypsSat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (hyps : List (RelDWPHPHyp ctx)) : Prop :=
  ∀ h ∈ hyps, RelHypSat α ρ h

private theorem relHypSat_rename (α : Oracle) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (ρ : Fin c₂ → Nat) (h : RelDWPHPHyp c₁) :
    RelHypSat α ρ (h.rename r) ↔ RelHypSat α (fun i => ρ (r i)) h := by
  simp only [RelHypSat, RelDWPHPHyp.rename, evalRelTerm_rename]
  refine imp_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl ?_))
  have hcons : (fun i => consEnv x ρ (liftRen r i)) = consEnv x (fun i => ρ (r i)) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [hcons]

private theorem relHypsSat_map_rename (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (hyps : List (RelDWPHPHyp ctx)) :
    RelHypsSat α (consEnv y ρ) (hyps.map (RelDWPHPHyp.rename Fin.succ)) ↔ RelHypsSat α ρ hyps := by
  constructor
  · intro h hy hm
    have := h (hy.rename Fin.succ) (List.mem_map.mpr ⟨hy, hm, rfl⟩)
    rw [relHypSat_rename] at this
    exact this
  · intro h hy hm
    rcases List.mem_map.mp hm with ⟨h0, hm0, rfl⟩
    rw [relHypSat_rename]
    exact h h0 hm0

private theorem relSat_relDwphpAntiCol_of_hyp (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {h : RelDWPHPHyp ctx} (hsat : RelHypSat α ρ h) (u : RelPV1Term ctx) :
    RelSat α ρ (relDwphpAntiCol h u) := by
  simp only [relDwphpAntiCol, relLtForm, relS0Term, relZeroTerm, RelSat,
    evalRelTerm_zero, evalRelTerm_s0, evalRelTerm_substOne]
  intro hne
  obtain ⟨hyBd, hno⟩ := hsat (by exact hne)
  exact ⟨Nat.not_le.mpr hyBd, fun hlt => hno _ (Nat.not_le.mp hlt)⟩

/-- `RelBussForm` matrix formula corresponding to a `RelDWPHPHyp` hypothesis. -/
def RelDWPHPHyp.toRelMatrix {ctx : Nat} (h : RelDWPHPHyp ctx) : RelBussForm ctx :=
  .impl (.neg (.eq h.a relZeroTerm))
    (.conj (relLtForm h.y (relS0Term h.a))
      (.allB h.a (.impl (relLtForm (.var 0) (weakenRelTerm h.a))
        (.neg (.eq h.f (weakenRelTerm h.y))))))

/-- Embed a `RelDWPHPHyp` hypothesis as an `RelAPC2Form` formula with universal non-image. -/
def RelDWPHPHyp.toAPC2Matrix {ctx : Nat} (h : RelDWPHPHyp ctx) : RelAPC2Form ctx :=
  .ofRelBuss h.toRelMatrix

private theorem relPV1Term_rename_comp {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    ∀ t : RelPV1Term c₁, (t.rename r₁).rename r₂ = t.rename (r₂ ∘ r₁)
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_comp r₁ r₂ _

private theorem toRelMatrix_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (h : RelDWPHPHyp c₁) :
    (h.rename r).toRelMatrix = h.toRelMatrix.rename r := by
  simp only [RelDWPHPHyp.toRelMatrix, RelDWPHPHyp.rename, RelBussForm.rename,
    relLtForm, relS0Term, relZeroTerm, weakenRelTerm, RelPV1Term.rename]
  refine congrArg₂ RelBussForm.impl ?_ (congrArg₂ RelBussForm.conj ?_ ?_)
  · congr 2; congr 1; funext j; exact Fin.elim0 j
  · exact congrArg RelBussForm.neg (congrArg₂ RelBussForm.le rfl rfl)
  · refine congrArg₂ RelBussForm.allB rfl (congrArg₂ RelBussForm.impl ?_ ?_)
    · refine congrArg RelBussForm.neg (congrArg₂ RelBussForm.le ?_ rfl)
      exact (relPV1Term_rename_comp r Fin.succ h.a).trans
        (relPV1Term_rename_comp Fin.succ (liftRen r) h.a).symm
    · refine congrArg RelBussForm.neg (congrArg₂ RelBussForm.eq rfl ?_)
      exact (relPV1Term_rename_comp r Fin.succ h.y).trans
        (relPV1Term_rename_comp Fin.succ (liftRen r) h.y).symm

private theorem toAPC2Matrix_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (h : RelDWPHPHyp c₁) :
    (h.rename r).toAPC2Matrix = h.toAPC2Matrix.rename r := by
  simp only [RelDWPHPHyp.toAPC2Matrix, toRelMatrix_rename, ofRelBuss_rename]

private theorem map_toAPC2Matrix_rename {ctx : Nat} (hyps : List (RelDWPHPHyp ctx)) :
    (hyps.map (RelDWPHPHyp.rename Fin.succ)).map RelDWPHPHyp.toAPC2Matrix =
      (hyps.map RelDWPHPHyp.toAPC2Matrix).map (·.rename Fin.succ) := by
  induction hyps with
  | nil => rfl
  | cons h tl ih => simp only [List.map_cons, toAPC2Matrix_rename, ih]

/-- Semantic equivalence of `RelDWPHPHyp.toAPC2Matrix` with `RelHypSat`. -/
theorem relSat2_toAPC2Matrix_iff (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (h : RelDWPHPHyp ctx) :
    RelSat2 α ρ h.toAPC2Matrix ↔ RelHypSat α ρ h := by
  rw [RelDWPHPHyp.toAPC2Matrix, relSat2_ofRelBuss_iff]
  simp only [RelDWPHPHyp.toRelMatrix, relLtForm, relS0Term, relZeroTerm, RelSat,
    evalRelTerm_zero, evalRelTerm_s0, weakenRelTerm, evalRelTerm_rename, RelHypSat]
  refine imp_congr Iff.rfl (and_congr Nat.not_le (forall_congr' fun x => ?_))
  have hx : (fun i : Fin ctx => consEnv x ρ (Fin.succ i)) = ρ := rfl
  simp only [hx, Nat.not_le]
  exact ⟨fun h hlt => h (Nat.le_of_lt hlt) hlt, fun h _ hlt => h hlt⟩

/-- Syntactic relativized `APC₁(α) = S¹₂(α) + dWPHP(PV(α))` sequent proof calculus with explicit
`RelDWPHPHyp` oracle-witnessing hypothesis context `hyps`. -/
inductive RelAPC1Proof :
    {ctx : Nat} → List (RelBussForm ctx) → List (RelBussForm ctx) →
    List (RelDWPHPHyp ctx) → Type
  | ofS12 {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
      (hΓ : AllRelSigma1b Γ) (hΔ : AllRelSigma1b Δ)
      (π : S12AlphaProof ctx Γ Δ) : RelAPC1Proof Γ Δ hyps
  | weaken {ctx : Nat} {Γ Γ' Δ Δ' : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
      (hΓ : AllRelSigma1b Γ') (hΔ : AllRelSigma1b Δ')
      (wΓ : ∀ φ ∈ Γ, φ ∈ Γ') (wΔ : ∀ φ ∈ Δ, φ ∈ Δ')
      (π : RelAPC1Proof Γ Δ hyps) : RelAPC1Proof Γ' Δ' hyps
  | cut {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
      (χ : RelBussForm ctx) (hχ : IsRelSigma1b χ = true)
      (d₁ : RelAPC1Proof Γ (χ :: Δ) hyps) (d₂ : RelAPC1Proof (χ :: Γ) Δ hyps) :
      RelAPC1Proof Γ Δ hyps
  | dwphpElim {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
      (a : RelPV1Term ctx) (f : RelPV1Term (ctx + 1))
      (π : RelAPC1Proof (Γ.map weakenRelForm) (Δ.map weakenRelForm)
        (⟨a.rename Fin.succ, f.rename (liftRen Fin.succ), .var 0⟩ ::
          hyps.map (RelDWPHPHyp.rename Fin.succ))) :
      RelAPC1Proof Γ Δ hyps
  | dwphpInst {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
      (h : RelDWPHPHyp ctx) (hmem : h ∈ hyps) (u : RelPV1Term ctx)
      (π : RelAPC1Proof (relDwphpAntiCol h u :: Γ) Δ hyps) :
      RelAPC1Proof Γ Δ hyps

/-- Every formula appearing in a `RelAPC1Proof` sequent lies in `Σ₁ᵇ(α)`. -/
theorem relAPC1_allSigma1b :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
      RelAPC1Proof Γ Δ hyps → AllRelSigma1b Γ ∧ AllRelSigma1b Δ
  | _, _, _, _, .ofS12 hΓ hΔ _ => ⟨hΓ, hΔ⟩
  | _, _, _, _, .weaken hΓ hΔ _ _ _ => ⟨hΓ, hΔ⟩
  | _, _, _, _, .cut _ _ d₁ d₂ =>
      let ⟨hΓ₁, _⟩ := relAPC1_allSigma1b d₁
      let ⟨_, hΔ₂⟩ := relAPC1_allSigma1b d₂
      ⟨hΓ₁, hΔ₂⟩
  | _, _, _, _, .dwphpElim _ _ π =>
      let ⟨hΓ, hΔ⟩ := relAPC1_allSigma1b π
      ⟨fun φ hm => by
          have := hΓ (weakenRelForm φ) (List.mem_map.mpr ⟨φ, hm, rfl⟩)
          simpa only [weakenRelForm, isRelSigma1b_rename] using this,
       fun ψ hm => by
          have := hΔ (weakenRelForm ψ) (List.mem_map.mpr ⟨ψ, hm, rfl⟩)
          simpa only [weakenRelForm, isRelSigma1b_rename] using this⟩
  | _, _, _, _, .dwphpInst _ _ _ π =>
      let ⟨hΓ, hΔ⟩ := relAPC1_allSigma1b π
      ⟨fun φ hm => hΓ φ (.tail _ hm), hΔ⟩

private theorem map_weakenRelForm_ofRelBuss {ctx : Nat} (L : List (RelBussForm ctx)) :
    (L.map weakenRelForm).map RelAPC2Form.ofRelBuss =
      (L.map RelAPC2Form.ofRelBuss).map (·.rename Fin.succ) := by
  induction L with
  | nil => rfl
  | cons φ tl ih => simp only [List.map_cons, weakenRelForm, ofRelBuss_rename, ih]

private theorem ofRelBuss_substOne2 {ctx : Nat} (u : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
    RelAPC2Form.ofRelBuss (φ.subst (relSubstOne u)) =
      (RelAPC2Form.ofRelBuss φ).subst (relSubstOne2 (.ofRelPV1 u)) := by
  rw [ofRelBuss_subst]; congr 1
  funext i; cases i using Fin.cases <;> rfl

/-- Faithful embedding `RelAPC1Proof Γ Δ hyps ⊆ RelAPC2Proof`: every proof in
`APC₁(α) = S¹₂(α) + dWPHP(PV(α))` embeds constructively into `APC₂(α)`. -/
def relAPC1_to_relAPC2 :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
      RelAPC1Proof Γ Δ hyps →
      RelAPC2Proof
        (Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix)
        (Δ.map RelAPC2Form.ofRelBuss)
  | _, _, _, _, .ofS12 _ _ π =>
      .weaken (fun _ hm => List.mem_append_left _ hm) (fun _ hm => hm) (s12Alpha_to_relAPC2 π)
  | _, Γ, Δ, hyps, .weaken _ _ wΓ wΔ π =>
      .weaken
        (fun φ hm => by
          rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp h1
            exact List.mem_append_left _ (List.mem_map.mpr ⟨γ, wΓ γ hγ, rfl⟩)
          · exact List.mem_append_right _ h2)
        (fun ψ hm => by
          obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hm
          exact List.mem_map.mpr ⟨δ, wΔ δ hδ, rfl⟩)
        (relAPC1_to_relAPC2 π)
  | _, Γ, Δ, hyps, .cut χ _ d₁ d₂ =>
      .cut (Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix)
        (Δ.map RelAPC2Form.ofRelBuss) (.ofRelBuss χ)
        (relAPC1_to_relAPC2 d₁) (relAPC1_to_relAPC2 d₂)
  | ctx, Γ, Δ, hyps, .dwphpElim a f π => by
      let a2 : RelAPC2Term ctx := .ofRelPV1 a
      let f2 : RelAPC2Term (ctx + 1) := .ofRelPV1 f
      let hNew : RelDWPHPHyp (ctx + 1) := ⟨a.rename Fin.succ, f.rename (liftRen Fin.succ), .var 0⟩
      let mat : RelAPC2Form (ctx + 1) := hNew.toAPC2Matrix
      let Γ₂ := Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix
      let Δ₂ := Δ.map RelAPC2Form.ofRelBuss
      have ih := relAPC1_to_relAPC2 π
      simp only [List.map_cons, map_weakenRelForm_ofRelBuss, map_toAPC2Matrix_rename] at ih
      have hFromMat : RelAPC2Proof (mat :: Γ₂.map (·.rename Fin.succ)) (Δ₂.map (·.rename Fin.succ)) :=
        .weaken (fun φ hm => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_cons_of_mem _ (by
              obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp h1
              exact List.mem_map.mpr ⟨ψ, List.mem_append_left _ hψ, rfl⟩)
          · rcases List.mem_cons.mp h2 with rfl | h2t
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (by
                obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp h2t
                exact List.mem_map.mpr ⟨ψ, List.mem_append_right _ hψ, rfl⟩))
          (fun _ hm => hm) ih
      have hMatDef : mat = .impl (.neg (.eq (a2.rename Fin.succ) relZeroTerm2))
          (relDwphp2Matrix a2 (relS0Term2 a2) f2) := by
        simp only [mat, RelDWPHPHyp.toAPC2Matrix, RelDWPHPHyp.toRelMatrix, hNew,
          RelAPC2Form.ofRelBuss, relDwphp2Matrix, relS0Term, relS0Term2, relZeroTerm,
          relZeroTerm2, relLtForm, relLtForm2, weakenRelTerm, a2, f2,
          ofRelPV1_rename, RelAPC2Term.ofRelPV1, RelAPC2Term.rename]
      refine apc2_byCasesEq a2 relZeroTerm2 ?_ ?_
      · have hExMat : RelAPC2Proof (.eq a2 relZeroTerm2 :: Γ₂) (.exB (relS0Term2 a2) mat :: Δ₂) := by
          have hsub : mat.subst (relSubstOne2 relZeroTerm2) =
              .impl (.neg (.eq a2 relZeroTerm2))
                ((relDwphp2Matrix a2 (relS0Term2 a2) f2).subst (relSubstOne2 relZeroTerm2)) := by
            rw [hMatDef]
            simp only [RelAPC2Form.subst, RelAPC2Term.subst, relZeroTerm2_subst,
              relAPC2Term_rename_substOne2]
          refine .exBR (.eq a2 relZeroTerm2 :: Γ₂) Δ₂ (relS0Term2 a2) relZeroTerm2 mat
            (apc2_leZero _ Δ₂ _) ?_
          rw [hsub]
          refine .implR _ Δ₂ _ _ ?_
          exact apc2_wR _ (apc2_contraNeg (.eq a2 relZeroTerm2)
            (.ax (.eq a2 relZeroTerm2) (.tail _ List.mem_cons_self) List.mem_cons_self)
            (apc2_ax0 _ Δ₂ _))
        refine .cut (.eq a2 relZeroTerm2 :: Γ₂) Δ₂ (.exB (relS0Term2 a2) mat) hExMat
          (.exBL _ _ _ _ (.weaken (fun φ hm => by
            rcases List.mem_cons.mp hm with rfl | h1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact .tail _ List.mem_cons_self
              · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp h2
                exact .tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))))
            (fun ψ hm => by
              obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hm
              exact List.mem_map.mpr ⟨δ, hδ, rfl⟩)
            (apc2_wL _ hFromMat)))
      · have hdw : RelAPC2Proof (.neg (.eq a2 relZeroTerm2) :: Γ₂)
            (.exB (relS0Term2 a2) (relDwphp2Matrix a2 (relS0Term2 a2) f2) :: Δ₂) :=
          apc2_mp (.basicAx _ Δ₂ (RelAPC2Ax.dwphp2 a2 f2)) (apc2_ax0 Γ₂ Δ₂ _)
        refine .cut (.neg (.eq a2 relZeroTerm2) :: Γ₂) Δ₂
          (.exB (relS0Term2 a2) (relDwphp2Matrix a2 (relS0Term2 a2) f2)) hdw (.exBL _ _ _ _ ?_)
        refine .cut _ _ mat ?_ (.weaken (fun φ hm => by
          rcases List.mem_cons.mp hm with rfl | h1
          · exact List.mem_cons_self
          · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp h1
            exact .tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨ψ, .tail _ hψ, rfl⟩))))
          (fun ψ hm => by
            obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hm
            exact List.mem_map.mpr ⟨δ, hδ, rfl⟩)
          hFromMat)
        rw [hMatDef]
        refine .implR _ _ _ _ (.ax _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
  | _, Γ, Δ, hyps, .dwphpInst h hmem u π => by
      have ih := relAPC1_to_relAPC2 π
      simp only [List.map_cons] at ih
      refine .cut _ _ (.ofRelBuss (relDwphpAntiCol h u)) ?_ ih
      have hmat : h.toAPC2Matrix ∈
          Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix :=
        List.mem_append_right _ (List.mem_map.mpr ⟨h, hmem, rfl⟩)
      have heqAnti : RelAPC2Form.ofRelBuss (relDwphpAntiCol h u) =
          .impl (.neg (.eq (.ofRelPV1 h.a) relZeroTerm2))
            (.conj (relLtForm2 (.ofRelPV1 h.y) (relS0Term2 (.ofRelPV1 h.a)))
              (.impl (relLtForm2 (.ofRelPV1 u) (.ofRelPV1 h.a))
                (.neg (.eq ((RelAPC2Term.ofRelPV1 h.f).subst (relSubstOne2 (.ofRelPV1 u)))
                  (.ofRelPV1 h.y))))) := by
        simp only [relDwphpAntiCol, relLtForm, relLtForm2, relS0Term, relS0Term2,
          relZeroTerm, relZeroTerm2, RelAPC2Form.ofRelBuss, RelAPC2Term.ofRelPV1, ofRelPV1_subst]
        congr 2; congr 2; congr 2
        funext i; cases i using Fin.cases <;> rfl
      have hMatForm : h.toAPC2Matrix =
          .impl (.neg (.eq (.ofRelPV1 h.a) relZeroTerm2))
            (.conj (relLtForm2 (.ofRelPV1 h.y) (relS0Term2 (.ofRelPV1 h.a)))
              (.allB (.ofRelPV1 h.a)
                (.impl (relLtForm2 (.var 0) ((RelAPC2Term.ofRelPV1 h.a).rename Fin.succ))
                  (.neg (.eq (.ofRelPV1 h.f) ((RelAPC2Term.ofRelPV1 h.y).rename Fin.succ)))))) := by
        simp only [RelDWPHPHyp.toAPC2Matrix, RelDWPHPHyp.toRelMatrix, relLtForm, relLtForm2,
          relS0Term, relS0Term2, relZeroTerm, relZeroTerm2, weakenRelTerm,
          RelAPC2Form.ofRelBuss, ofRelPV1_rename, RelAPC2Term.ofRelPV1]
      rw [heqAnti]
      refine .implR _ _ _ _ ?_
      refine .cut _ _ h.toAPC2Matrix (.ax h.toAPC2Matrix (.tail _ hmat) List.mem_cons_self) ?_
      rw [hMatForm]
      refine .implL _ _ _ _ (.ax _ List.mem_cons_self List.mem_cons_self) ?_
      refine .conjL _ _ _ _ ?_
      refine .conjR _ _ _ _ (.ax _ List.mem_cons_self List.mem_cons_self) ?_
      refine .implR _ _ _ _ ?_
      let Γi := relLtForm2 (.ofRelPV1 u) (.ofRelPV1 h.a) ::
        relLtForm2 (.ofRelPV1 h.y) (relS0Term2 (.ofRelPV1 h.a)) ::
        (.allB (.ofRelPV1 h.a) (.impl (relLtForm2 (.var 0) ((RelAPC2Term.ofRelPV1 h.a).rename Fin.succ))
          (.neg (.eq (.ofRelPV1 h.f) ((RelAPC2Term.ofRelPV1 h.y).rename Fin.succ))))) ::
        (.neg (.eq (.ofRelPV1 h.a) relZeroTerm2)) ::
        (Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix)
      let Δi := .neg (.eq ((RelAPC2Term.ofRelPV1 h.f).subst (relSubstOne2 (.ofRelPV1 u)))
          (.ofRelPV1 h.y)) ::
        Δ.map RelAPC2Form.ofRelBuss
      have huLe : RelAPC2Proof Γi (.le (.ofRelPV1 u) (.ofRelPV1 h.a) :: Δi) :=
        (apc2_ltConj (apc2_ax0 _ Δi (relLtForm2 (.ofRelPV1 u) (.ofRelPV1 h.a)))).1
      refine .cut Γi Δi (.allB (.ofRelPV1 h.a) _)
        (.ax _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self) ?_
      refine .allBL Γi Δi (.ofRelPV1 h.a) (.ofRelPV1 u) _ huLe ?_
      have hsub : ((RelAPC2Form.impl
            (relLtForm2 (.var 0) ((RelAPC2Term.ofRelPV1 h.a).rename Fin.succ))
            (.neg (.eq (.ofRelPV1 h.f) ((RelAPC2Term.ofRelPV1 h.y).rename Fin.succ)))).subst
          (relSubstOne2 (.ofRelPV1 u))) =
          .impl (relLtForm2 (.ofRelPV1 u) (.ofRelPV1 h.a))
            (.neg (.eq ((RelAPC2Term.ofRelPV1 h.f).subst (relSubstOne2 (.ofRelPV1 u)))
              (.ofRelPV1 h.y))) := by
        simp only [RelAPC2Form.subst, relLtForm2, RelAPC2Term.subst, relSubstOne2,
          relAPC2Term_rename_substOne2]
        rfl
      rw [hsub]
      refine .implL _ _ _ _ (.ax _ List.mem_cons_self List.mem_cons_self) ?_
      exact .ax _ List.mem_cons_self List.mem_cons_self

/-- Standard-model soundness of `RelAPC1Proof` across all oracles `α : Oracle`. -/
theorem relAPC1_sound (α : Oracle) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    {hyps : List (RelDWPHPHyp ctx)} (π : RelAPC1Proof Γ Δ hyps) (ρ : Fin ctx → Nat)
    (hΓ : ∀ γ ∈ Γ, RelSat α ρ γ) (hhyps : RelHypsSat α ρ hyps) :
    ∃ δ ∈ Δ, RelSat α ρ δ := by
  have h2 := relAPC2_sound α (relAPC1_to_relAPC2 π) ρ (fun φ hm => by
    rcases List.mem_append.mp hm with h1 | h2
    · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp h1
      exact (relSat2_ofRelBuss_iff α ρ γ).mpr (hΓ γ hγ)
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp h2
      exact (relSat2_toAPC2Matrix_iff α ρ h).mpr (hhyps h hh))
  obtain ⟨δ', hm', hs'⟩ := h2
  obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hm'
  exact ⟨δ, hδ, (relSat2_ofRelBuss_iff α ρ δ).mp hs'⟩

/-! ## Section 3: Query & `dWPHP` Game Trees (`RTree`) and Constructive `APC₁(α)` Witness Extraction -/

/-- Bounded-query, bounded-round interactive `dWPHP(PV(α))` game tree returning `αOut` leaves:
depth `d` bounds `.ask` rounds, and depth `q` bounds `.query` oracle accesses per branch. -/
inductive RTree (αOut : Type) : Nat → Nat → Type
  | leaf (out : αOut) : RTree αOut 0 0
  | skipD {d q : Nat} (next : RTree αOut d q) : RTree αOut (d + 1) q
  | skipQ {d q : Nat} (next : RTree αOut d q) : RTree αOut d (q + 1)
  | query {d q : Nat} (x : Nat) (cont : Nat → RTree αOut d q) : RTree αOut d (q + 1)
  | ask {d q : Nat} (A : Nat) (hA : 0 < A) (g : Oracle → Nat → Nat)
      (cont : Nat → RTree αOut d q) : RTree αOut (d + 1) q

/-- Evaluation of a `0`-round deterministic query tree `RTree αOut 0 q` on oracle `α`. -/
def RTree.eval0 {αOut : Type} : ∀ {q : Nat}, RTree αOut 0 q → Oracle → αOut
  | _, .leaf out, _ => out
  | _, .skipQ next, α => next.eval0 α
  | _, .query x cont, α => (cont (α x)).eval0 α

/-- Universal winning condition `RTree.Wins Pred α t` across all non-images at `.ask` nodes. -/
def RTree.Wins {αOut : Type} (Pred : Oracle → αOut → Prop) (α : Oracle) :
    ∀ {d q : Nat}, RTree αOut d q → Prop
  | _, _, .leaf out => Pred α out
  | _, _, .skipD next => next.Wins Pred α
  | _, _, .skipQ next => next.Wins Pred α
  | _, _, .query x cont => (cont (α x)).Wins Pred α
  | _, _, .ask A _ g cont => ∀ y < 2 * A, (∀ x < A, g α x ≠ y) → (cont y).Wins Pred α

/-- For `0`-round trees (`d = 0`), `RTree.Wins` coincides with `Pred α (t.eval0 α)`. -/
theorem RTree.eval0_wins_iff {αOut : Type} (Pred : Oracle → αOut → Prop) (α : Oracle) :
    ∀ {q : Nat} (t : RTree αOut 0 q), t.Wins Pred α ↔ Pred α (t.eval0 α)
  | _, .leaf _ => Iff.rfl
  | _, .skipQ next => next.eval0_wins_iff Pred α
  | _, .query x cont => (cont (α x)).eval0_wins_iff Pred α

/-- Pad `.skipD` round budget by `+ k` without affecting oracle queries or `Wins`. -/
def RTree.skipDk {αOut : Type} : ∀ (k : Nat) {d q : Nat}, RTree αOut d q → RTree αOut (d + k) q
  | 0, _, _, t => t
  | k + 1, _, _, t => .skipD (t.skipDk k)

/-- Pad `.skipQ` query budget by `+ k` without affecting `ask` rounds or `Wins`. -/
def RTree.skipQk {αOut : Type} : ∀ (k : Nat) {d q : Nat}, RTree αOut d q → RTree αOut d (q + k)
  | 0, _, _, t => t
  | k + 1, _, _, t => .skipQ (t.skipQk k)

/-- Cast round index along an equality `d₁ = d₂`. -/
def RTree.castD {αOut : Type} {d₁ d₂ q : Nat} (h : d₁ = d₂) (t : RTree αOut d₁ q) :
    RTree αOut d₂ q :=
  h ▸ t

/-- Cast query index along an equality `q₁ = q₂`. -/
def RTree.castQ {αOut : Type} {d q₁ q₂ : Nat} (h : q₁ = q₂) (t : RTree αOut d q₁) :
    RTree αOut d q₂ :=
  h ▸ t

/-- Monotone round weakening `d₁ ≤ d₂`. -/
def RTree.weakenLeD {αOut : Type} {d₁ d₂ q : Nat} (h : d₁ ≤ d₂) (t : RTree αOut d₁ q) :
    RTree αOut d₂ q :=
  RTree.castD (Nat.add_sub_of_le h) (t.skipDk (d₂ - d₁))

/-- Monotone query weakening `q₁ ≤ q₂`. -/
def RTree.weakenLeQ {αOut : Type} {d q₁ q₂ : Nat} (h : q₁ ≤ q₂) (t : RTree αOut d q₁) :
    RTree αOut d q₂ :=
  RTree.castQ (Nat.add_sub_of_le h) (t.skipQk (q₂ - q₁))

private theorem RTree.wins_skipDk {αOut : Type} (P : Oracle → αOut → Prop) (α : Oracle) :
    ∀ (k : Nat) {d q : Nat} (t : RTree αOut d q), (t.skipDk k).Wins P α ↔ t.Wins P α
  | 0, _, _, _ => Iff.rfl
  | k + 1, _, _, t => by simpa only [RTree.skipDk, RTree.Wins] using RTree.wins_skipDk P α k t

private theorem RTree.wins_skipQk {αOut : Type} (P : Oracle → αOut → Prop) (α : Oracle) :
    ∀ (k : Nat) {d q : Nat} (t : RTree αOut d q), (t.skipQk k).Wins P α ↔ t.Wins P α
  | 0, _, _, _ => Iff.rfl
  | k + 1, _, _, t => by simpa only [RTree.skipQk, RTree.Wins] using RTree.wins_skipQk P α k t

private theorem RTree.wins_castD {αOut : Type} (P : Oracle → αOut → Prop) (α : Oracle)
    {d₁ d₂ q : Nat} (h : d₁ = d₂) (t : RTree αOut d₁ q) :
    (t.castD h).Wins P α ↔ t.Wins P α := by
  subst h; rfl

private theorem RTree.wins_castQ {αOut : Type} (P : Oracle → αOut → Prop) (α : Oracle)
    {d q₁ q₂ : Nat} (h : q₁ = q₂) (t : RTree αOut d q₁) :
    (t.castQ h).Wins P α ↔ t.Wins P α := by
  subst h; rfl

private theorem RTree.wins_weakenLeD {αOut : Type} (P : Oracle → αOut → Prop) (α : Oracle)
    {d₁ d₂ q : Nat} (h : d₁ ≤ d₂) (t : RTree αOut d₁ q) :
    (t.weakenLeD h).Wins P α ↔ t.Wins P α := by
  rw [RTree.weakenLeD, RTree.wins_castD, RTree.wins_skipDk]

private theorem RTree.wins_weakenLeQ {αOut : Type} (P : Oracle → αOut → Prop) (α : Oracle)
    {d q₁ q₂ : Nat} (h : q₁ ≤ q₂) (t : RTree αOut d q₁) :
    (t.weakenLeQ h).Wins P α ↔ t.Wins P α := by
  rw [RTree.weakenLeQ, RTree.wins_castQ, RTree.wins_skipQk]

/-- Sequential composition `t.bind k` preserving round-and-query additive budgets `d₂ + d₁` and
`q₂ + q₁` definitionally without index casts. -/
def RTree.bind {αOut βOut : Type} :
    ∀ {d₁ q₁ d₂ q₂ : Nat}, RTree αOut d₁ q₁ → (αOut → RTree βOut d₂ q₂) →
      RTree βOut (d₂ + d₁) (q₂ + q₁)
  | _, _, _, _, .leaf out, k => k out
  | _, _, _, _, .skipD next, k => .skipD (next.bind k)
  | _, _, _, _, .skipQ next, k => .skipQ (next.bind k)
  | _, _, _, _, .query x cont, k => .query x (fun v => (cont v).bind k)
  | _, _, _, _, .ask A hA g cont, k => .ask A hA g (fun y => (cont y).bind k)

/-- `RTree.bind` preserves `Wins` monotonically through continuations. -/
theorem RTree.wins_bind {αOut βOut : Type} (Pred : Oracle → βOut → Prop) (α : Oracle) :
    ∀ {d₁ q₁ d₂ q₂ : Nat} (t : RTree αOut d₁ q₁) (k : αOut → RTree βOut d₂ q₂),
      t.Wins (fun _ a => (k a).Wins Pred α) α → (t.bind k).Wins Pred α
  | _, _, _, _, .leaf _, _, h => h
  | _, _, _, _, .skipD next, k, h => RTree.wins_bind Pred α next k h
  | _, _, _, _, .skipQ next, k, h => RTree.wins_bind Pred α next k h
  | _, _, _, _, .query x cont, k, h => RTree.wins_bind Pred α (cont (α x)) k h
  | _, _, _, _, .ask _ _ _ cont, k, h => fun y hy hno =>
      RTree.wins_bind Pred α (cont y) k (h y hy hno)

/-- Post-composition of leaf payloads `fn : αOut → βOut`. -/
def RTree.mapLeaf {αOut βOut : Type} (fn : αOut → βOut) :
    ∀ {d q : Nat}, RTree αOut d q → RTree βOut d q
  | _, _, .leaf out => .leaf (fn out)
  | _, _, .skipD next => .skipD (next.mapLeaf fn)
  | _, _, .skipQ next => .skipQ (next.mapLeaf fn)
  | _, _, .query x cont => .query x (fun v => (cont v).mapLeaf fn)
  | _, _, .ask A hA g cont => .ask A hA g (fun y => (cont y).mapLeaf fn)

/-- `mapLeaf` equivalence for `RTree.Wins`. -/
theorem RTree.wins_mapLeaf {αOut βOut : Type} (fn : αOut → βOut)
    (Pred : Oracle → βOut → Prop) (α : Oracle) :
    ∀ {d q : Nat} (t : RTree αOut d q),
      (t.mapLeaf fn).Wins Pred α ↔ t.Wins (fun α' a => Pred α' (fn a)) α
  | _, _, .leaf _ => Iff.rfl
  | _, _, .skipD next => next.wins_mapLeaf fn Pred α
  | _, _, .skipQ next => next.wins_mapLeaf fn Pred α
  | _, _, .query x cont => (cont (α x)).wins_mapLeaf fn Pred α
  | _, _, .ask _ _ _ cont =>
      forall_congr' fun y => imp_congr Iff.rfl (imp_congr Iff.rfl ((cont y).wins_mapLeaf fn Pred α))

/-- Monotonicity of `RTree.Wins` in the leaf predicate. -/
theorem RTree.mono_wins {αOut : Type} {P₁ P₂ : Oracle → αOut → Prop} (α : Oracle)
    (hmono : ∀ α' a, P₁ α' a → P₂ α' a) :
    ∀ {d q : Nat} (t : RTree αOut d q), t.Wins P₁ α → t.Wins P₂ α
  | _, _, .leaf a, h => hmono α a h
  | _, _, .skipD next, h => next.mono_wins α hmono h
  | _, _, .skipQ next, h => next.mono_wins α hmono h
  | _, _, .query x cont, h => (cont (α x)).mono_wins α hmono h
  | _, _, .ask _ _ _ cont, h => fun y hy hno => (cont y).mono_wins α hmono (h y hy hno)

/-- Fixed-oracle monotonicity of `RTree.Wins` at `α`. -/
theorem RTree.mono_wins_at {αOut : Type} {P₁ P₂ : Oracle → αOut → Prop} (α : Oracle)
    (hmono : ∀ a, P₁ α a → P₂ α a) :
    ∀ {d q : Nat} (t : RTree αOut d q), t.Wins P₁ α → t.Wins P₂ α
  | _, _, .leaf a, h => hmono a h
  | _, _, .skipD next, h => next.mono_wins_at α hmono h
  | _, _, .skipQ next, h => next.mono_wins_at α hmono h
  | _, _, .query x cont, h => (cont (α x)).mono_wins_at α hmono h
  | _, _, .ask _ _ _ cont, h => fun y hy hno => (cont y).mono_wins_at α hmono (h y hy hno)

private theorem bitLen_eq_zero_iff (n : Nat) : bitLen n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have h1 : bitLen n ≤ 0 := by omega
    have h2 := bitLen_le_iff_lt_two_pow.mp h1
    omega
  · rintro rfl; exact bitLen_zero

private theorem bitLen_div_two_le_pred {c s : Nat} (hpos : 0 < c) (hbd : bitLen c ≤ s + 1) :
    bitLen (c / 2) ≤ s := by
  have h1 : bitLen (c / 2) = bitLen c - 1 := by
    simpa [Nat.pow_one] using BussS12Witnessing.bitLen_div_two_pow c 1
  have h2 : bitLen c ≠ 0 := fun hz => by
    have := (bitLen_eq_zero_iff c).mp hz; omega
  omega

private theorem bitLen_evalLRN_prev_le (α : Oracle) {k : Nat}
    (base : RelPV1Func k) (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1))
    (rest : Fin k → Nat) (L : Nat) (hrest : maxBitLen rest ≤ L)
    (cur : Nat) (hcur : bitLen cur ≤ L) :
    bitLen (evalLRN
      (evalRelPV1 α base rest)
      (fun c p => evalRelPV1 α step0 (consEnv c (consEnv p rest)))
      (fun c p => evalRelPV1 α step1 (consEnv c (consEnv p rest)))
      (fun c => evalRelPV1 α bound (consEnv c rest)) (cur / 2)) ≤
      ((relLenPoly base).max (relLenPoly bound)).eval L := by
  cases hcd : cur / 2 with
  | zero =>
      rw [evalLRN]
      exact Nat.le_trans (relPV1_poly_bitLen α base rest)
        (Nat.le_trans ((relLenPoly base).eval_mono hrest) (PolyBound.le_eval_max_left _ _ L))
  | succ m =>
      rw [evalLRN]
      have hmBd : bitLen (m + 1) ≤ L :=
        Nat.le_trans (bitLen_mono (by omega : m + 1 ≤ cur)) hcur
      have hmb : maxBitLen (consEnv (m + 1) rest) ≤ L := by
        rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨hmBd, hrest⟩
      exact Nat.le_trans (bitLen_min_le_right _ _)
        (Nat.le_trans (relPV1_poly_bitLen α bound _)
          (Nat.le_trans ((relLenPoly bound).eval_mono hmb) (PolyBound.le_eval_max_right _ _ L)))

private theorem RTree.eval0_weakenLeQ {αOut : Type} (α : Oracle)
    {q₁ q₂ : Nat} (h : q₁ ≤ q₂) (t : RTree αOut 0 q₁) :
    (t.weakenLeQ h).eval0 α = t.eval0 α :=
  (RTree.eval0_wins_iff (fun _ out => out = t.eval0 α) α _).mp
    ((RTree.wins_weakenLeQ (fun _ out => out = t.eval0 α) α h t).mpr
      ((RTree.eval0_wins_iff (fun _ out => out = t.eval0 α) α t).mpr rfl))

private theorem RTree.eval0_bind {αOut βOut : Type} (α : Oracle)
    {q₁ q₂ : Nat} (t : RTree αOut 0 q₁) (k : αOut → RTree βOut 0 q₂) :
    (t.bind k).eval0 α = (k (t.eval0 α)).eval0 α :=
  (RTree.eval0_wins_iff (fun _ out => out = (k (t.eval0 α)).eval0 α) α _).mp
    (RTree.wins_bind (fun _ out => out = (k (t.eval0 α)).eval0 α) α t k
      ((RTree.eval0_wins_iff _ α t).mpr
        ((RTree.eval0_wins_iff (fun _ out => out = (k (t.eval0 α)).eval0 α) α
          (k (t.eval0 α))).mpr rfl)))

private theorem RTree.eval0_mapLeaf {αOut βOut : Type} (α : Oracle) (fn : αOut → βOut)
    {q : Nat} (t : RTree αOut 0 q) : (t.mapLeaf fn).eval0 α = fn (t.eval0 α) :=
  (RTree.eval0_wins_iff (fun _ out => out = fn (t.eval0 α)) α _).mp
    ((RTree.wins_mapLeaf fn (fun _ out => out = fn (t.eval0 α)) α t).mpr
      ((RTree.eval0_wins_iff _ α t).mpr rfl))

private def lrnIterPoly {k : Nat}
    (base : RelPV1Func k) (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1)) :
    PolyBound :=
  let prevLen := PolyBound.id.max ((relLenPoly base).max (relLenPoly bound))
  (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).add (relQueryPoly bound)

private theorem RTree.eval0_castQ {αOut : Type} (α : Oracle)
    {q₁ q₂ : Nat} (h : q₁ = q₂) (t : RTree αOut 0 q₁) :
    (t.castQ h).eval0 α = t.eval0 α := by
  subst h; rfl

private theorem compileVecBound {m k : Nat} (hs : Fin (m + 1) → RelPV1Func k) (L : Nat) :
    (sumPolyFin (fun i => relQueryPoly (hs i.succ))).eval L + (relQueryPoly (hs 0)).eval L ≤
      (sumPolyFin (fun j => relQueryPoly (hs j))).eval L := by
  have hadd := PolyBound.le_eval_add (relQueryPoly (hs 0))
    (sumPolyFin (fun i => relQueryPoly (hs i.succ))) L
  change _ ≤ ((relQueryPoly (hs 0)).add (sumPolyFin (fun i => relQueryPoly (hs i.succ)))).eval L
  omega

private theorem compileCompBound {m k : Nat} (g : RelPV1Func m) (hs : Fin m → RelPV1Func k)
    (L : Nat) :
    (relQueryPoly g).eval ((maxPolyFin (fun j => relLenPoly (hs j))).eval L) +
      (sumPolyFin (fun j => relQueryPoly (hs j))).eval L ≤
    (relQueryPoly (.comp g hs)).eval L := by
  have h1 := PolyBound.le_eval_add (sumPolyFin (fun j => relQueryPoly (hs j)))
    ((relQueryPoly g).comp (maxPolyFin (fun j => relLenPoly (hs j)))) L
  have h2 := PolyBound.le_eval_comp (relQueryPoly g) (maxPolyFin (fun j => relLenPoly (hs j))) L
  simp only [relQueryPoly]
  omega

private theorem compileLrnIterBound {k : Nat}
    (base : RelPV1Func k) (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1))
    (L : Nat) :
    (relQueryPoly bound).eval L +
      ((relQueryPoly step0).max (relQueryPoly step1)).eval
        ((PolyBound.id.max ((relLenPoly base).max (relLenPoly bound))).eval L) ≤
    (lrnIterPoly base step0 step1 bound).eval L := by
  let prevLen := PolyBound.id.max ((relLenPoly base).max (relLenPoly bound))
  let qStep := (relQueryPoly step0).max (relQueryPoly step1)
  have h1 := PolyBound.le_eval_comp qStep prevLen L
  have h2 := PolyBound.le_eval_add (qStep.comp prevLen) (relQueryPoly bound) L
  change (relQueryPoly bound).eval L + qStep.eval (prevLen.eval L) ≤
    ((qStep.comp prevLen).add (relQueryPoly bound)).eval L
  omega

private theorem compileLrnStepEq {k : Nat}
    (base : RelPV1Func k) (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1))
    (L s : Nat) :
    (lrnIterPoly base step0 step1 bound).eval L +
      ((relQueryPoly base).eval L + s * (lrnIterPoly base step0 step1 bound).eval L) =
    (relQueryPoly base).eval L + (s + 1) * (lrnIterPoly base step0 step1 bound).eval L := by
  rw [Nat.succ_mul]; omega

private theorem compileLrnTotalBound {k : Nat}
    (base : RelPV1Func k) (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1))
    (L : Nat) :
    (relQueryPoly base).eval L + L * (lrnIterPoly base step0 step1 bound).eval L ≤
      (relQueryPoly (.lrn base step0 step1 bound)).eval L := by
  have hId : L ≤ PolyBound.id.eval L := by rw [PolyBound.eval_id]; exact Nat.le_succ L
  have hmul : L * (lrnIterPoly base step0 step1 bound).eval L ≤
      (PolyBound.id.mul (lrnIterPoly base step0 step1 bound)).eval L := by
    rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hId
  have hadd := PolyBound.le_eval_add (relQueryPoly base)
    (PolyBound.id.mul (lrnIterPoly base step0 step1 bound)) L
  simp only [relQueryPoly]
  exact Nat.le_trans (Nat.add_le_add_left hmul _) hadd

private def compileQVec (L : Nat) :
    ∀ {m k : Nat} (hs : Fin m → RelPV1Func k),
      (∀ j : Fin m, RTree Nat 0 ((relQueryPoly (hs j)).eval L)) →
      RTree (Fin m → Nat) 0 ((sumPolyFin (fun j => relQueryPoly (hs j))).eval L)
  | 0, _, _, _ => (RTree.leaf Fin.elim0).weakenLeQ (Nat.zero_le _)
  | _ + 1, _, hs, f =>
      ((f 0).bind fun v0 =>
        (compileQVec L (fun i => hs i.succ) (fun i => f i.succ)).mapLeaf
          (fun vR => consEnv v0 vR)).weakenLeQ (compileVecBound hs L)

private theorem compileQVec_eval0 (L : Nat) (α : Oracle) :
    ∀ {m k : Nat} (hs : Fin m → RelPV1Func k)
      (f : ∀ j : Fin m, RTree Nat 0 ((relQueryPoly (hs j)).eval L)) (j : Fin m),
      (compileQVec L hs f).eval0 α j = (f j).eval0 α
  | 0, _, _, _, j => Fin.elim0 j
  | _ + 1, _, hs, f, j => by
      rw [compileQVec, RTree.eval0_weakenLeQ, RTree.eval0_bind, RTree.eval0_mapLeaf]
      cases j using Fin.cases with
      | zero => rfl
      | succ i => exact compileQVec_eval0 L α (fun r => hs r.succ) (fun r => f r.succ) i

private def compileLRN {k : Nat}
    (base : RelPV1Func k) (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1))
    (L : Nat) (rest : Fin k → Nat)
    (rBase : RTree Nat 0 ((relQueryPoly base).eval L))
    (fStep0 : ∀ L', (Fin (k + 2) → Nat) → RTree Nat 0 ((relQueryPoly step0).eval L'))
    (fStep1 : ∀ L', (Fin (k + 2) → Nat) → RTree Nat 0 ((relQueryPoly step1).eval L'))
    (fBound : ∀ L', (Fin (k + 1) → Nat) → RTree Nat 0 ((relQueryPoly bound).eval L')) :
    ∀ (stepLimit : Nat), Nat →
      RTree Nat 0
        ((relQueryPoly base).eval L + stepLimit * (lrnIterPoly base step0 step1 bound).eval L)
  | 0, _ => rBase.weakenLeQ (Nat.le_add_right _ _)
  | _ + 1, 0 => rBase.weakenLeQ (Nat.le_add_right _ _)
  | s + 1, m + 1 =>
      let cur := m + 1
      let lStep := (PolyBound.id.max ((relLenPoly base).max (relLenPoly bound))).eval L
      let qStep := ((relQueryPoly step0).max (relQueryPoly step1)).eval lStep
      let prev := compileLRN base step0 step1 bound L rest rBase fStep0 fStep1 fBound s (cur / 2)
      let cont : Nat → RTree Nat 0 ((lrnIterPoly base step0 step1 bound).eval L) := fun p =>
        let stepT : RTree Nat 0 qStep :=
          if cur % 2 = 0 then
            (fStep0 lStep (consEnv cur (consEnv p rest))).weakenLeQ
              (PolyBound.le_eval_max_left _ _ _)
          else
            (fStep1 lStep (consEnv cur (consEnv p rest))).weakenLeQ
              (PolyBound.le_eval_max_right _ _ _)
        (stepT.bind (fun sv =>
          (fBound L (consEnv cur rest)).mapLeaf (fun bv => Nat.min sv bv))).weakenLeQ
            (compileLrnIterBound base step0 step1 bound L)
      (prev.bind cont).castQ (compileLrnStepEq base step0 step1 bound L s)

private theorem compileLRN_eval0 {k : Nat}
    (base : RelPV1Func k) (step0 step1 : RelPV1Func (k + 2)) (bound : RelPV1Func (k + 1))
    (L : Nat) (rest : Fin k → Nat) (hrest : maxBitLen rest ≤ L) (α : Oracle)
    (rBase : RTree Nat 0 ((relQueryPoly base).eval L))
    (ihBase : rBase.eval0 α = evalRelPV1 α base rest)
    (fStep0 : ∀ L', (Fin (k + 2) → Nat) → RTree Nat 0 ((relQueryPoly step0).eval L'))
    (ihStep0 : ∀ L' env, maxBitLen env ≤ L' → (fStep0 L' env).eval0 α = evalRelPV1 α step0 env)
    (fStep1 : ∀ L', (Fin (k + 2) → Nat) → RTree Nat 0 ((relQueryPoly step1).eval L'))
    (ihStep1 : ∀ L' env, maxBitLen env ≤ L' → (fStep1 L' env).eval0 α = evalRelPV1 α step1 env)
    (fBound : ∀ L', (Fin (k + 1) → Nat) → RTree Nat 0 ((relQueryPoly bound).eval L'))
    (ihBound : ∀ L' env, maxBitLen env ≤ L' → (fBound L' env).eval0 α = evalRelPV1 α bound env) :
    ∀ (stepLimit cur : Nat), bitLen cur ≤ stepLimit → bitLen cur ≤ L →
      (compileLRN base step0 step1 bound L rest rBase fStep0 fStep1 fBound stepLimit cur).eval0 α =
        evalLRN
          (evalRelPV1 α base rest)
          (fun c p => evalRelPV1 α step0 (consEnv c (consEnv p rest)))
          (fun c p => evalRelPV1 α step1 (consEnv c (consEnv p rest)))
          (fun c => evalRelPV1 α bound (consEnv c rest)) cur
  | 0, cur, hlim, _ => by
      have hcz : cur = 0 := (bitLen_eq_zero_iff cur).mp (Nat.le_zero.mp hlim)
      subst hcz
      rw [compileLRN, RTree.eval0_weakenLeQ, ihBase]
      exact (evalLRN.eq_1 _ _ _ _).symm
  | s + 1, 0, _, _ => by
      rw [compileLRN, RTree.eval0_weakenLeQ, ihBase]
      exact (evalLRN.eq_1 _ _ _ _).symm
  | s + 1, m + 1, hlim, hcur => by
      let cur := m + 1
      let prevL := (relLenPoly base).max (relLenPoly bound)
      let lStep := (PolyBound.id.max prevL).eval L
      have hdivL : bitLen (cur / 2) ≤ L :=
        Nat.le_trans (bitLen_mono (Nat.div_le_self _ _)) hcur
      have hdivS : bitLen (cur / 2) ≤ s :=
        bitLen_div_two_le_pred (Nat.succ_pos m) hlim
      have ihPrev := compileLRN_eval0 base step0 step1 bound L rest hrest α rBase ihBase
        fStep0 ihStep0 fStep1 ihStep1 fBound ihBound s (cur / 2) hdivS hdivL
      have hCurRest : maxBitLen (consEnv cur rest) ≤ L := by
        rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨hcur, hrest⟩
      let prevVal := evalLRN
        (evalRelPV1 α base rest)
        (fun c p => evalRelPV1 α step0 (consEnv c (consEnv p rest)))
        (fun c p => evalRelPV1 α step1 (consEnv c (consEnv p rest)))
        (fun c => evalRelPV1 α bound (consEnv c rest)) (cur / 2)
      have hp : bitLen prevVal ≤ prevL.eval L :=
        bitLen_evalLRN_prev_le α base step0 step1 bound rest L hrest cur hcur
      have hlId : L ≤ lStep :=
        Nat.le_trans (by simp only [PolyBound.eval_id]; exact Nat.le_succ L)
          (PolyBound.le_eval_max_left _ _ L)
      have hEnv : maxBitLen (consEnv cur (consEnv prevVal rest)) ≤ lStep := by
        rw [maxBitLen_consEnv, maxBitLen_consEnv]
        exact Nat.max_le.mpr ⟨Nat.le_trans hcur hlId, Nat.max_le.mpr
          ⟨Nat.le_trans hp (PolyBound.le_eval_max_right _ _ L), Nat.le_trans hrest hlId⟩⟩
      rw [compileLRN, RTree.eval0_castQ, RTree.eval0_bind, ihPrev]
      dsimp only
      rw [RTree.eval0_weakenLeQ, RTree.eval0_bind, RTree.eval0_mapLeaf, ihBound L _ hCurRest]
      conv_rhs => rw [evalLRN.eq_2]
      congr 1
      split_ifs with hc
      · rw [RTree.eval0_weakenLeQ, ihStep0 lStep _ hEnv]
      · rw [RTree.eval0_weakenLeQ, ihStep1 lStep _ hEnv]

/-- Compile any `RelPV1Func k` at input `xs` into a `0`-round oracle query tree
`RTree Nat 0 ((relQueryPoly f).eval L)`. -/
def compileQTree : ∀ {k : Nat} (f : RelPV1Func k) (L : Nat), (Fin k → Nat) →
    RTree Nat 0 ((relQueryPoly f).eval L)
  | _, .zero _, _, _ => (RTree.leaf 0).weakenLeQ (Nat.zero_le _)
  | _, .proj i, _, xs => (RTree.leaf (xs i)).weakenLeQ (Nat.zero_le _)
  | _, .s0, _, xs => (RTree.leaf (2 * xs 0)).weakenLeQ (Nat.zero_le _)
  | _, .s1, _, xs => (RTree.leaf (2 * xs 0 + 1)).weakenLeQ (Nat.zero_le _)
  | _, .half, _, xs => (RTree.leaf (xs 0 / 2)).weakenLeQ (Nat.zero_le _)
  | _, .smash, _, xs => (RTree.leaf (smash (xs 0) (xs 1))).weakenLeQ (Nat.zero_le _)
  | _, .cond, _, xs =>
      (RTree.leaf (if xs 0 = 0 then xs 2 else xs 1)).weakenLeQ (Nat.zero_le _)
  | _, .eqB, _, xs =>
      (RTree.leaf (if xs 0 = xs 1 then 1 else 0)).weakenLeQ (Nat.zero_le _)
  | _, .leB, _, xs =>
      (RTree.leaf (if xs 0 ≤ xs 1 then 1 else 0)).weakenLeQ (Nat.zero_le _)
  | _, .oracle, _, xs =>
      (RTree.query (xs 1) fun v => .leaf (Nat.min v (xs 0))).weakenLeQ
        (by simp only [relQueryPoly, PolyBound.eval_const]; omega)
  | _, .comp g hs, L, xs =>
      let L' := (maxPolyFin (fun j => relLenPoly (hs j))).eval L
      let tVec := compileQVec L hs (fun j => compileQTree (hs j) L xs)
      (tVec.bind fun args => compileQTree g L' args).weakenLeQ (compileCompBound g hs L)
  | _, .lrn base step0 step1 bound, L, xs =>
      (compileLRN base step0 step1 bound L (tailEnv xs)
        (compileQTree base L (tailEnv xs))
        (fun L' env => compileQTree step0 L' env)
        (fun L' env => compileQTree step1 L' env)
        (fun L' env => compileQTree bound L' env)
        L (xs 0)).weakenLeQ (compileLrnTotalBound base step0 step1 bound L)

/-- Every compiled query tree `(compileQTree f L xs)` evaluates to `evalRelPV1 α f xs` whenever
`maxBitLen xs ≤ L`. -/
theorem compileQTree_eval0 :
    ∀ {k : Nat} (f : RelPV1Func k) (L : Nat) (xs : Fin k → Nat),
      maxBitLen xs ≤ L → ∀ α : Oracle, (compileQTree f L xs).eval0 α = evalRelPV1 α f xs
  | _, .zero _, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .proj _, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .s0, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .s1, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .half, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .smash, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .cond, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .eqB, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .leB, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .oracle, _, _, _, _ => by rw [compileQTree, RTree.eval0_weakenLeQ]; rfl
  | _, .comp g hs, L, xs, hxs, α => by
      let L' := (maxPolyFin (fun j => relLenPoly (hs j))).eval L
      have hargs : maxBitLen (fun j => evalRelPV1 α (hs j) xs) ≤ L' := by
        apply maxBitLen_le; intro j
        exact Nat.le_trans (relPV1_poly_bitLen α (hs j) xs)
          (Nat.le_trans ((relLenPoly (hs j)).eval_mono hxs)
            (le_eval_maxPolyFin (fun j => relLenPoly (hs j)) j L))
      have hevVec : (compileQVec L hs (fun j => compileQTree (hs j) L xs)).eval0 α =
          fun j => evalRelPV1 α (hs j) xs := by
        funext j
        rw [compileQVec_eval0, compileQTree_eval0 (hs j) L xs hxs α]
      rw [compileQTree, RTree.eval0_weakenLeQ, RTree.eval0_bind, hevVec]
      rw [compileQTree_eval0 g L' _ hargs α, evalRelPV1_comp]
  | _, .lrn base step0 step1 bound, L, xs, hxs, α => by
      have hrest : maxBitLen (tailEnv xs) ≤ L := Nat.le_trans (maxBitLen_tailEnv_le xs) hxs
      have hxs0 : bitLen (xs 0) ≤ L := Nat.le_trans (bitLen_le_maxBitLen xs 0) hxs
      rw [compileQTree, RTree.eval0_weakenLeQ]
      rw [compileLRN_eval0 base step0 step1 bound L (tailEnv xs) hrest α
        (compileQTree base L (tailEnv xs))
        (compileQTree_eval0 base L (tailEnv xs) hrest α)
        (fun L' env => compileQTree step0 L' env)
        (fun L' env henv => compileQTree_eval0 step0 L' env henv α)
        (fun L' env => compileQTree step1 L' env)
        (fun L' env henv => compileQTree_eval0 step1 L' env henv α)
        (fun L' env => compileQTree bound L' env)
        (fun L' env henv => compileQTree_eval0 bound L' env henv α)
        L (xs 0) hxs0 hxs0]
      rw [evalRelPV1_lrn]

/-! ### Compiling `RelAPC1Proof` Derivations into Bounded `RTree` Games -/

private theorem maxBitLen_consEnv_le {ctx : Nat} {w : Nat} {ρ : Fin ctx → Nat} {L : Nat}
    (hw : bitLen w ≤ L) (hρ : maxBitLen ρ ≤ L) :
    maxBitLen (consEnv w ρ) ≤ L := by
  rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨hw, hρ⟩

private theorem le_eval_id (L : Nat) : L ≤ PolyBound.id.eval L := by
  rw [PolyBound.eval_id]; exact Nat.le_succ L

private def pairLenPoly (p q : PolyBound) : PolyBound :=
  (relLenPoly (relPairFn (.proj (0 : Fin 2)) (.proj (1 : Fin 2)))).comp (p.max q)

private theorem bitLen_pairNat_poly_le {a b L : Nat} {p q : PolyBound}
    (ha : bitLen a ≤ p.eval L) (hb : bitLen b ≤ q.eval L) :
    bitLen (BussS12Witnessing.pairNat a b) ≤ (pairLenPoly p q).eval L := by
  let f : RelPV1Func 2 := relPairFn (.proj (0 : Fin 2)) (.proj (1 : Fin 2))
  have heq : BussS12Witnessing.pairNat a b = evalRelPV1 (fun _ => 0) f (relVec2 a b) := by
    simp only [f, evalRelPV1_relPairFn, evalRelPV1_proj]; rfl
  have hmax : maxBitLen (relVec2 a b) ≤ (p.max q).eval L := by
    apply maxBitLen_le; intro j; fin_cases j
    · exact Nat.le_trans ha (PolyBound.le_eval_max_left _ _ L)
    · exact Nat.le_trans hb (PolyBound.le_eval_max_right _ _ L)
  rw [heq]
  exact Nat.le_trans (relPV1_poly_bitLen _ f _)
    (Nat.le_trans ((relLenPoly f).eval_mono hmax) (PolyBound.le_eval_comp _ _ L))

private def lookupWitNat {ctx : Nat} (φ : RelBussForm ctx) :
    List (RelBussForm ctx) → Nat → Nat
  | [], _ => 0
  | ψ :: Γ, w =>
      if φ = ψ then BussS12Witnessing.fstNat w
      else lookupWitNat φ Γ (BussS12Witnessing.sndNat w)

private theorem lookupWitNat_le :
    ∀ {ctx : Nat} (φ : RelBussForm ctx) (Γ : List (RelBussForm ctx)) (w : Nat),
      lookupWitNat φ Γ w ≤ w
  | _, _, [], _ => Nat.zero_le _
  | _, φ, ψ :: Γ, w => by
      simp only [lookupWitNat]; split_ifs
      · exact BussS12Witnessing.fstNat_le w
      · exact Nat.le_trans (lookupWitNat_le φ Γ (BussS12Witnessing.sndNat w))
          (BussS12Witnessing.sndNat_le w)

private theorem lookupWitNat_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : RelBussForm ctx) :
    ∀ (Γ : List (RelBussForm ctx)) (w : Nat),
      φ ∈ Γ → RelWitnessAll α ρ Γ w → RelWitnessSat α ρ φ (lookupWitNat φ Γ w)
  | [], _, hm, _ => False.elim (List.not_mem_nil hm)
  | ψ :: Γ, w, hm, hw => by
      simp only [lookupWitNat]; split_ifs with heq
      · subst heq; exact hw.1
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact False.elim (heq rfl)
        · exact lookupWitNat_spec α ρ φ Γ (BussS12Witnessing.sndNat w) hm' hw.2

private def pullAllNat {ctx : Nat} :
    List (RelBussForm ctx) → List (RelBussForm ctx) → Nat → Nat
  | [], _, _ => 0
  | φ :: Γ₁, Γ₂, w => BussS12Witnessing.pairNat (lookupWitNat φ Γ₂ w) (pullAllNat Γ₁ Γ₂ w)

private def pullAllPoly : Nat → PolyBound
  | 0 => PolyBound.const 0
  | n + 1 => pairLenPoly PolyBound.id (pullAllPoly n)

private theorem pullAllNat_bitLen :
    ∀ {ctx : Nat} (Γ₁ Γ₂ : List (RelBussForm ctx)) (w L : Nat),
      bitLen w ≤ L → bitLen (pullAllNat Γ₁ Γ₂ w) ≤ (pullAllPoly Γ₁.length).eval L
  | _, [], _, _, _, _ => by simp only [pullAllNat, bitLen_zero]; exact Nat.zero_le _
  | _, φ :: Γ₁, Γ₂, w, L, hw => by
      simp only [pullAllNat, List.length_cons, pullAllPoly]
      exact bitLen_pairNat_poly_le
        (Nat.le_trans (bitLen_mono (lookupWitNat_le φ Γ₂ w))
          (Nat.le_trans hw (le_eval_id L)))
        (pullAllNat_bitLen Γ₁ Γ₂ w L hw)

private theorem pullAllNat_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Γ₁ Γ₂ : List (RelBussForm ctx)) (w : Nat),
      (∀ φ ∈ Γ₁, φ ∈ Γ₂) → RelWitnessAll α ρ Γ₂ w →
      RelWitnessAll α ρ Γ₁ (pullAllNat Γ₁ Γ₂ w)
  | [], _, _, _, _ => trivial
  | φ :: Γ₁, Γ₂, w, hsub, hw => by
      simp only [pullAllNat, RelWitnessAll,
        BussS12Witnessing.fstNat_pairNat, BussS12Witnessing.sndNat_pairNat]
      exact ⟨lookupWitNat_spec α ρ φ Γ₂ w (hsub φ List.mem_cons_self) hw,
        pullAllNat_spec α ρ Γ₁ Γ₂ w (fun ψ hm => hsub ψ (.tail _ hm)) hw⟩

private def injectWitFn {ctx : Nat} (φ : RelBussForm ctx) (vFn : RelPV1Func (ctx + 1)) :
    List (RelBussForm ctx) → RelPV1Func (ctx + 1)
  | [] => .zero (ctx + 1)
  | ψ :: Δ =>
      if φ = ψ then relPairFn vFn (.zero (ctx + 1))
      else relPairFn (.zero (ctx + 1)) (injectWitFn φ vFn Δ)

private theorem injectWitFn_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : RelBussForm ctx) (vFn : RelPV1Func (ctx + 1)) :
    ∀ (Δ : List (RelBussForm ctx)) (w : Nat),
      φ ∈ Δ → RelWitnessSat α ρ φ (evalRelPV1 α vFn (consEnv w ρ)) →
      RelWitnessAny α ρ Δ (evalRelPV1 α (injectWitFn φ vFn Δ) (consEnv w ρ))
  | [], _, hm, _ => False.elim (List.not_mem_nil hm)
  | ψ :: Δ, w, hm, hv => by
      simp only [injectWitFn]; split_ifs with heq
      · subst heq
        simp only [evalRelPV1_relPairFn, RelWitnessAny, BussS12Witnessing.fstNat_pairNat]
        exact Or.inl hv
      · simp only [evalRelPV1_relPairFn, RelWitnessAny, BussS12Witnessing.sndNat_pairNat]
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact False.elim (heq rfl)
        · exact Or.inr (injectWitFn_spec α ρ φ vFn Δ w hm' hv)

private def pushAnyFn {ctx : Nat} (Δ₁ Δ₂ : List (RelBussForm ctx)) : RelPV1Func (ctx + 1) :=
  match Δ₁ with
  | [] => .zero (ctx + 1)
  | φ :: Δ₁' =>
      relIteFn
        (.comp (relWitnessCheckFn φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (injectWitFn φ (relFstFn (.proj 0)) Δ₂)
        (.comp (pushAnyFn Δ₁' Δ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))

private theorem pushAnyFn_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Δ₁ Δ₂ : List (RelBussForm ctx)) (w : Nat),
      AllRelSigma1b Δ₁ → (∀ φ ∈ Δ₁, φ ∈ Δ₂) → RelWitnessAny α ρ Δ₁ w →
      RelWitnessAny α ρ Δ₂ (evalRelPV1 α (pushAnyFn Δ₁ Δ₂) (consEnv w ρ))
  | [], _, _, _, _, h => False.elim h
  | φ :: Δ₁, Δ₂, w, hΔ, hsub, hor => by
      have hφ : IsRelSigma1b φ = true := hΔ φ List.mem_cons_self
      have hΔ' : AllRelSigma1b Δ₁ := fun ψ hm => hΔ ψ (.tail _ hm)
      have hchk := evalRelPV1_relWitnessCheckFn α ρ (BussS12Witnessing.fstNat w) hφ
      simp only [pushAnyFn, evalRelPV1_relIteFn, evalRelPV1_comp_cons_succ,
        evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
      by_cases hc : evalRelPV1 α (relWitnessCheckFn φ)
          (consEnv (BussS12Witnessing.fstNat w) ρ) = 0
      · simp only [hc, ↓reduceIte]
        rcases hor with hw1 | hw2
        · have := hchk.2.mpr hw1; omega
        · exact pushAnyFn_spec α ρ Δ₁ Δ₂ (BussS12Witnessing.sndNat w) hΔ'
            (fun ψ hm => hsub ψ (.tail _ hm)) hw2
      · have hc1 : evalRelPV1 α (relWitnessCheckFn φ)
            (consEnv (BussS12Witnessing.fstNat w) ρ) = 1 := by
          have := hchk.1; omega
        simp only [hc, ↓reduceIte]
        exact injectWitFn_spec α ρ φ (relFstFn (.proj 0)) Δ₂ w
          (hsub φ List.mem_cons_self) (by simpa using hchk.2.mp hc1)

private def pullInPoly (n : Nat) : PolyBound := PolyBound.id.max (pullAllPoly n)
private def elimLPoly {ctx : Nat} (a : RelPV1Term ctx) : PolyBound :=
  PolyBound.id.max ((relLenPoly a.toFunc).add (PolyBound.const 0))
private def instLPoly : PolyBound :=
  (pairLenPoly (PolyBound.const 0) PolyBound.id).max PolyBound.id

/-- Static `RTree` round budget (`ask` depth) of a `RelAPC1Proof` derivation. -/
def apc1D :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
      RelAPC1Proof Γ Δ hyps → Nat
  | _, _, _, _, .ofS12 _ _ _ => 0
  | _, _, _, _, .weaken _ _ _ _ π => apc1D π
  | _, _, _, _, .cut _ _ d₁ d₂ => apc1D d₂ + apc1D d₁
  | _, _, _, _, .dwphpElim _ _ π => apc1D π + 1
  | _, _, _, _, .dwphpInst _ _ _ π => apc1D π

/-- Static polynomial bit-length bound on witnesses produced by `compileAPC1`. -/
def apc1OutPoly :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
      RelAPC1Proof Γ Δ hyps → PolyBound
  | _, _, _, _, .ofS12 hΓ hΔ π => relLenPoly (s12AlphaWitnessExtractor π hΓ hΔ)
  | _, _, _, _, .weaken (Γ := Γ) (Δ := Δ) (Δ' := Δ') _ _ _ _ π =>
      let l1 := pullInPoly Γ.length
      let l2 := l1.max ((apc1OutPoly π).comp l1)
      (relLenPoly (pushAnyFn Δ Δ')).comp l2
  | _, _, _, _, .cut _ _ d₁ d₂ =>
      let l1 := PolyBound.id.max (apc1OutPoly d₁)
      let l2 := (pairLenPoly l1 PolyBound.id).max PolyBound.id
      (apc1OutPoly d₁).max ((apc1OutPoly d₂).comp l2)
  | _, _, _, _, .dwphpElim a _ π => (apc1OutPoly π).comp (elimLPoly a)
  | _, _, _, _, .dwphpInst _ _ _ π => (apc1OutPoly π).comp instLPoly

/-- Static polynomial oracle-query budget on branches of `compileAPC1`. -/
def apc1QPoly :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
      RelAPC1Proof Γ Δ hyps → PolyBound
  | _, _, _, _, .ofS12 hΓ hΔ π => relQueryPoly (s12AlphaWitnessExtractor π hΓ hΔ)
  | _, _, _, _, .weaken (Γ := Γ) (Δ := Δ) (Δ' := Δ') _ _ _ _ π =>
      let l1 := pullInPoly Γ.length
      let l2 := l1.max ((apc1OutPoly π).comp l1)
      ((relQueryPoly (pushAnyFn Δ Δ')).comp l2).add ((apc1QPoly π).comp l1)
  | _, _, _, _, .cut χ _ d₁ d₂ =>
      let l1 := PolyBound.id.max (apc1OutPoly d₁)
      let l2 := (pairLenPoly l1 PolyBound.id).max PolyBound.id
      (((apc1QPoly d₂).comp l2).add ((relQueryPoly (relWitnessCheckFn χ)).comp l1)).add
        (apc1QPoly d₁)
  | _, _, _, _, .dwphpElim a _ π =>
      ((apc1QPoly π).comp (elimLPoly a)).add (relQueryPoly a.toFunc)
  | _, _, _, _, .dwphpInst _ _ _ π => (apc1QPoly π).comp instLPoly

/-- Constructive compilation of any `RelAPC1Proof` into an interactive `dWPHP` game tree
`RTree Nat (apc1D π) ((apc1QPoly π).eval L)`. -/
def compileAPC1 :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
      (π : RelAPC1Proof Γ Δ hyps) (L : Nat), (Fin ctx → Nat) → Nat →
      RTree Nat (apc1D π) ((apc1QPoly π).eval L)
  | _, _, _, _, .ofS12 hΓ hΔ π, L, ρ, wΓ =>
      compileQTree (s12AlphaWitnessExtractor π hΓ hΔ) L (consEnv wΓ ρ)
  | _, _, _, _, .weaken (Γ := Γ) (Γ' := Γ') (Δ := Δ) (Δ' := Δ') hΓ' hΔ' wΓsub wΔsub π,
      L, ρ, wΓ' =>
      let l1Poly := pullInPoly Γ.length
      let l2Poly := l1Poly.max ((apc1OutPoly π).comp l1Poly)
      let l1 := l1Poly.eval L
      let l2 := l2Poly.eval L
      let wΓ := pullAllNat Γ Γ' wΓ'
      let t := compileAPC1 π l1 ρ wΓ
      let cont : Nat → RTree Nat 0 ((relQueryPoly (pushAnyFn Δ Δ')).eval l2) := fun wΔ =>
        compileQTree (pushAnyFn Δ Δ') l2 (consEnv wΔ ρ)
      have hq : (relQueryPoly (pushAnyFn Δ Δ')).eval l2 + (apc1QPoly π).eval l1 ≤
          (apc1QPoly (.weaken hΓ' hΔ' wΓsub wΔsub π)).eval L := by
        have h1 := PolyBound.le_eval_comp (relQueryPoly (pushAnyFn Δ Δ')) l2Poly L
        have h2 := PolyBound.le_eval_comp (apc1QPoly π) l1Poly L
        have hadd := PolyBound.le_eval_add ((relQueryPoly (pushAnyFn Δ Δ')).comp l2Poly)
          ((apc1QPoly π).comp l1Poly) L
        dsimp only [apc1QPoly]
        exact Nat.le_trans (Nat.add_le_add h1 h2) hadd
      ((t.bind cont).castD (Nat.zero_add _)).weakenLeQ hq
  | _, _, _, _, .cut χ hχ d₁ d₂, L, ρ, wΓ =>
      let l1Poly := PolyBound.id.max (apc1OutPoly d₁)
      let l2Poly := (pairLenPoly l1Poly PolyBound.id).max PolyBound.id
      let l1 := l1Poly.eval L
      let l2 := l2Poly.eval L
      let t₁ := compileAPC1 d₁ L ρ wΓ
      let cont : Nat →
          RTree Nat (apc1D d₂)
            ((apc1QPoly d₂).eval l2 + (relQueryPoly (relWitnessCheckFn χ)).eval l1) := fun w₁ =>
        let chk := compileQTree (relWitnessCheckFn χ) l1 (consEnv (BussS12Witnessing.fstNat w₁) ρ)
        let afterChk : Nat → RTree Nat (apc1D d₂) ((apc1QPoly d₂).eval l2) := fun b =>
          if b = 1 then compileAPC1 d₂ l2 ρ (BussS12Witnessing.pairNat (BussS12Witnessing.fstNat w₁) wΓ)
          else ((RTree.leaf (BussS12Witnessing.sndNat w₁)).weakenLeD
            (Nat.zero_le _)).weakenLeQ (Nat.zero_le _)
        chk.bind afterChk
      have hq : ((apc1QPoly d₂).eval l2 + (relQueryPoly (relWitnessCheckFn χ)).eval l1) +
          (apc1QPoly d₁).eval L ≤ (apc1QPoly (.cut χ hχ d₁ d₂)).eval L := by
        have h2 := PolyBound.le_eval_comp (apc1QPoly d₂) l2Poly L
        have hc := PolyBound.le_eval_comp (relQueryPoly (relWitnessCheckFn χ)) l1Poly L
        have ha1 := PolyBound.le_eval_add ((apc1QPoly d₂).comp l2Poly)
          ((relQueryPoly (relWitnessCheckFn χ)).comp l1Poly) L
        have ha2 := PolyBound.le_eval_add
          (((apc1QPoly d₂).comp l2Poly).add ((relQueryPoly (relWitnessCheckFn χ)).comp l1Poly))
          (apc1QPoly d₁) L
        dsimp only [apc1QPoly]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add h2 hc) ha1) _) ha2
      (t₁.bind cont).weakenLeQ hq
  | _, _, _, _, .dwphpElim a f π, L, ρ, wΓ =>
      let l' := (elimLPoly a).eval L
      let tA := compileQTree a.toFunc L ρ
      let contA : Nat → RTree Nat (apc1D π + 1) ((apc1QPoly π).eval l') := fun A =>
        if hpos : 0 < A then
          RTree.ask A hpos (fun α' x => evalRelTerm α' (consEnv x ρ) f) fun y =>
            if y < 2 * A then compileAPC1 π l' (consEnv y ρ) wΓ
            else ((RTree.leaf 0).weakenLeD (Nat.zero_le _)).weakenLeQ (Nat.zero_le _)
        else RTree.skipD (compileAPC1 π l' (consEnv 0 ρ) wΓ)
      have hq : (apc1QPoly π).eval l' + (relQueryPoly a.toFunc).eval L ≤
          (apc1QPoly (.dwphpElim a f π)).eval L := by
        have h1 := PolyBound.le_eval_comp (apc1QPoly π) (elimLPoly a) L
        have ha := PolyBound.le_eval_add ((apc1QPoly π).comp (elimLPoly a)) (relQueryPoly a.toFunc) L
        dsimp only [apc1QPoly]
        exact Nat.le_trans (Nat.add_le_add_right h1 _) ha
      (tA.bind contA).weakenLeQ hq
  | _, _, _, _, .dwphpInst _ _ _ π, L, ρ, wΓ =>
      let l' := instLPoly.eval L
      (compileAPC1 π l' ρ (BussS12Witnessing.pairNat 0 wΓ)).weakenLeQ
        (by dsimp only [apc1QPoly]; exact PolyBound.le_eval_comp (apc1QPoly π) instLPoly L)

/-- Game-tree winning soundness of `compileAPC1`: under oracle `α` and valid antecedent/hypotheses,
every non-image strategy reaches a bounded witness for the succedent `Δ`. -/
theorem compileAPC1_wins (α : Oracle) :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
      (π : RelAPC1Proof Γ Δ hyps) (L : Nat) (ρ : Fin ctx → Nat) (wΓ : Nat),
      maxBitLen (consEnv wΓ ρ) ≤ L →
      RelWitnessAll α ρ Γ wΓ →
      RelHypsSat α ρ hyps →
      (compileAPC1 π L ρ wΓ).Wins
        (fun _ w => RelWitnessAny α ρ Δ w ∧ bitLen w ≤ (apc1OutPoly π).eval L) α
  | _, _, _, _, .ofS12 hΓ hΔ π, L, ρ, wΓ, hL, hwΓ, _ => by
      rw [compileAPC1]
      dsimp only [apc1D, apc1QPoly, apc1OutPoly]
      rw [RTree.eval0_wins_iff,
        compileQTree_eval0 (s12AlphaWitnessExtractor π hΓ hΔ) L _ hL α]
      exact ⟨s12AlphaWitnessExtractor_sound α π hΓ hΔ ρ wΓ hwΓ,
        Nat.le_trans (relPV1_poly_bitLen α _ _) ((relLenPoly _).eval_mono hL)⟩
  | _, _, _, hyps, .weaken (Γ := Γ) (Γ' := Γ') (Δ := Δ) (Δ' := Δ') hΓ' hΔ' wΓsub wΔsub π,
      L, ρ, wΓ', hL, hwΓ', hhyps => by
      have hwΓBd : bitLen wΓ' ≤ L := Nat.le_trans (bitLen_le_maxBitLen (consEnv wΓ' ρ) 0) hL
      have hρBd : maxBitLen ρ ≤ L := Nat.le_trans (maxBitLen_tailEnv_le (consEnv wΓ' ρ)) hL
      let l1Poly := pullInPoly Γ.length
      let l2Poly := l1Poly.max ((apc1OutPoly π).comp l1Poly)
      let l1 := l1Poly.eval L
      let l2 := l2Poly.eval L
      let wΓ := pullAllNat Γ Γ' wΓ'
      have hwΓ'Bd : maxBitLen (consEnv wΓ ρ) ≤ l1 := maxBitLen_consEnv_le
        (Nat.le_trans (pullAllNat_bitLen Γ Γ' wΓ' L hwΓBd) (PolyBound.le_eval_max_right _ _ L))
        (Nat.le_trans hρBd (Nat.le_trans (le_eval_id L) (PolyBound.le_eval_max_left _ _ L)))
      have hπ := compileAPC1_wins α π l1 ρ wΓ hwΓ'Bd
        (pullAllNat_spec α ρ Γ Γ' wΓ' wΓsub hwΓ') hhyps
      have hΔ1 : AllRelSigma1b Δ := (relAPC1_allSigma1b π).2
      rw [compileAPC1]
      dsimp only [apc1OutPoly]
      refine (RTree.wins_weakenLeQ _ α _ _).mpr ((RTree.wins_castD _ α _ _).mpr ?_)
      refine RTree.wins_bind _ α _ _ (RTree.mono_wins_at α (fun wΔ ⟨hwΔ, hlenΔ⟩ => ?_) _ hπ)
      have hΔCons : maxBitLen (consEnv wΔ ρ) ≤ l2 := maxBitLen_consEnv_le
        (Nat.le_trans hlenΔ (Nat.le_trans (PolyBound.le_eval_comp _ _ _)
          (PolyBound.le_eval_max_right _ _ L)))
        (Nat.le_trans hρBd (Nat.le_trans (le_eval_id L)
          (Nat.le_trans (PolyBound.le_eval_max_left _ _ L) (PolyBound.le_eval_max_left _ _ L))))
      rw [RTree.eval0_wins_iff, compileQTree_eval0 (pushAnyFn Δ Δ') l2 _ hΔCons α]
      exact ⟨pushAnyFn_spec α ρ Δ Δ' wΔ hΔ1 wΔsub hwΔ,
        Nat.le_trans (relPV1_poly_bitLen α _ _)
          (Nat.le_trans ((relLenPoly _).eval_mono hΔCons) (PolyBound.le_eval_comp _ _ L))⟩
  | _, Γ, Δ, hyps, .cut χ hχ d₁ d₂, L, ρ, wΓ, hL, hwΓ, hhyps => by
      have hwΓBd : bitLen wΓ ≤ L := Nat.le_trans (bitLen_le_maxBitLen (consEnv wΓ ρ) 0) hL
      have hρBd : maxBitLen ρ ≤ L := Nat.le_trans (maxBitLen_tailEnv_le (consEnv wΓ ρ)) hL
      let l1Poly := PolyBound.id.max (apc1OutPoly d₁)
      let l2Poly := (pairLenPoly l1Poly PolyBound.id).max PolyBound.id
      let l1 := l1Poly.eval L
      let l2 := l2Poly.eval L
      have hd₁ := compileAPC1_wins α d₁ L ρ wΓ hL hwΓ hhyps
      rw [compileAPC1]
      dsimp only [apc1OutPoly]
      refine (RTree.wins_weakenLeQ _ α _ _).mpr ?_
      refine RTree.wins_bind _ α _ _ (RTree.mono_wins_at α (fun w₁ ⟨hw₁, hlen₁⟩ => ?_) _ hd₁)
      have hFstBd : bitLen (BussS12Witnessing.fstNat w₁) ≤ l1 :=
        Nat.le_trans (bitLen_mono (BussS12Witnessing.fstNat_le w₁))
          (Nat.le_trans hlen₁ (PolyBound.le_eval_max_right _ _ L))
      have hρL1 : maxBitLen ρ ≤ l1 :=
        Nat.le_trans hρBd (Nat.le_trans (le_eval_id L) (PolyBound.le_eval_max_left _ _ L))
      have hChkCons : maxBitLen (consEnv (BussS12Witnessing.fstNat w₁) ρ) ≤ l1 :=
        maxBitLen_consEnv_le hFstBd hρL1
      refine RTree.wins_bind _ α _ _ ?_
      rw [RTree.eval0_wins_iff, compileQTree_eval0 (relWitnessCheckFn χ) l1 _ hChkCons α]
      have hchk := evalRelPV1_relWitnessCheckFn α ρ (BussS12Witnessing.fstNat w₁) hχ
      by_cases hb : evalRelPV1 α (relWitnessCheckFn χ)
          (consEnv (BussS12Witnessing.fstNat w₁) ρ) = 1
      · simp only [hb, ↓reduceIte]
        have hPairBd : bitLen (BussS12Witnessing.pairNat (BussS12Witnessing.fstNat w₁) wΓ) ≤ l2 :=
          Nat.le_trans (bitLen_pairNat_poly_le hFstBd (Nat.le_trans hwΓBd (le_eval_id L)))
            (PolyBound.le_eval_max_left _ _ L)
        have hρL2 : maxBitLen ρ ≤ l2 :=
          Nat.le_trans hρBd (Nat.le_trans (le_eval_id L) (PolyBound.le_eval_max_right _ _ L))
        have hd₂ := compileAPC1_wins α d₂ l2 ρ
          (BussS12Witnessing.pairNat (BussS12Witnessing.fstNat w₁) wΓ)
          (maxBitLen_consEnv_le hPairBd hρL2)
          ⟨by rw [BussS12Witnessing.fstNat_pairNat]; exact hchk.2.mp hb,
           by rw [BussS12Witnessing.sndNat_pairNat]; exact hwΓ⟩ hhyps
        exact RTree.mono_wins_at α (fun w₂ ⟨hw₂, hl₂⟩ =>
          ⟨hw₂, Nat.le_trans hl₂ (Nat.le_trans (PolyBound.le_eval_comp _ _ _)
            (PolyBound.le_eval_max_right _ _ L))⟩) _ hd₂
      · simp only [hb, ↓reduceIte]
        rw [RTree.wins_weakenLeQ, RTree.wins_weakenLeD]
        rcases hw₁ with hχSat | hΔSat
        · exact False.elim (hb (hchk.2.mpr hχSat))
        · exact ⟨hΔSat, Nat.le_trans (bitLen_mono (BussS12Witnessing.sndNat_le w₁))
            (Nat.le_trans hlen₁ (PolyBound.le_eval_max_left _ _ L))⟩
  | _, Γ, Δ, hyps, .dwphpElim a f π, L, ρ, wΓ, hL, hwΓ, hhyps => by
      have hwΓBd : bitLen wΓ ≤ L := Nat.le_trans (bitLen_le_maxBitLen (consEnv wΓ ρ) 0) hL
      have hρBd : maxBitLen ρ ≤ L := Nat.le_trans (maxBitLen_tailEnv_le (consEnv wΓ ρ)) hL
      let l' := (elimLPoly a).eval L
      have hlId : L ≤ l' :=
        Nat.le_trans (le_eval_id L) (PolyBound.le_eval_max_left _ _ L)
      rw [compileAPC1]
      dsimp only [apc1OutPoly]
      refine (RTree.wins_weakenLeQ _ α _ _).mpr ?_
      refine RTree.wins_bind _ α _ _ ?_
      rw [RTree.eval0_wins_iff, compileQTree_eval0 a.toFunc L ρ hρBd α, evalRelPV1_termToFunc]
      by_cases hpos : 0 < evalRelTerm α ρ a
      · simp only [hpos, ↓reduceDIte]
        intro y hy hno
        simp only [hy, ↓reduceIte]
        have hyBd : bitLen y ≤ l' := by
          have hyLe : y ≤ 2 * evalRelTerm α ρ a := Nat.le_of_lt hy
          have hb1 := Nat.le_trans (bitLen_mono hyLe) (bitLen_s0_le _)
          have hb2 : bitLen (evalRelTerm α ρ a) ≤ (relLenPoly a.toFunc).eval L := by
            rw [← evalRelPV1_termToFunc α ρ a]
            exact Nat.le_trans (relPV1_poly_bitLen α _ _) ((relLenPoly _).eval_mono hρBd)
          have hadd := PolyBound.le_eval_add (relLenPoly a.toFunc) (PolyBound.const 0) L
          have hconst : (PolyBound.const 0).eval L = 1 := by simp [PolyBound.eval_const]
          exact Nat.le_trans (Nat.le_trans hb1 (by omega)) (PolyBound.le_eval_max_right _ _ L)
        have hConsY : maxBitLen (consEnv wΓ (consEnv y ρ)) ≤ l' :=
          maxBitLen_consEnv_le (Nat.le_trans hwΓBd hlId)
            (maxBitLen_consEnv_le hyBd (Nat.le_trans hρBd hlId))
        have hwΓ' : RelWitnessAll α (consEnv y ρ) (Γ.map weakenRelForm) wΓ :=
          (relWitnessAll_map_weaken α y ρ Γ wΓ).mpr hwΓ
        have hNew : RelHypSat α (consEnv y ρ)
            ⟨a.rename Fin.succ, f.rename (liftRen Fin.succ), .var 0⟩ := by
          intro _
          simp only [evalRelTerm_rename, evalRelTerm]
          have hcons : (fun i : Fin _ => consEnv y ρ (Fin.succ i)) = ρ := rfl
          simp only [hcons, consEnv_zero]
          refine ⟨hy, fun x hx => ?_⟩
          have hlift : (fun i : Fin _ => consEnv x (consEnv y ρ) (liftRen Fin.succ i)) =
              consEnv x ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hlift]
          exact hno x hx
        have hhyps' : RelHypsSat α (consEnv y ρ)
            (⟨a.rename Fin.succ, f.rename (liftRen Fin.succ), .var 0⟩ ::
              hyps.map (RelDWPHPHyp.rename Fin.succ)) := by
          intro h hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hNew
          · exact (relHypsSat_map_rename α y ρ hyps).mpr hhyps h hm'
        have hπ := compileAPC1_wins α π l' (consEnv y ρ) wΓ hConsY hwΓ' hhyps'
        exact RTree.mono_wins α (fun _ w' ⟨hw', hlen'⟩ =>
          ⟨(relWitnessAny_map_weaken α y ρ Δ w').mp hw',
           Nat.le_trans hlen' (PolyBound.le_eval_comp _ _ L)⟩) _ hπ
      · simp only [hpos, ↓reduceDIte]
        dsimp only [RTree.Wins]
        have hCons0 : maxBitLen (consEnv wΓ (consEnv 0 ρ)) ≤ l' :=
          maxBitLen_consEnv_le (Nat.le_trans hwΓBd hlId)
            (maxBitLen_consEnv_le (by rw [bitLen_zero]; exact Nat.zero_le _)
              (Nat.le_trans hρBd hlId))
        have hwΓ' : RelWitnessAll α (consEnv 0 ρ) (Γ.map weakenRelForm) wΓ :=
          (relWitnessAll_map_weaken α 0 ρ Γ wΓ).mpr hwΓ
        have hNew : RelHypSat α (consEnv 0 ρ)
            ⟨a.rename Fin.succ, f.rename (liftRen Fin.succ), .var 0⟩ := by
          intro hne
          simp only [evalRelTerm_rename] at hne
          have hcons : (fun i : Fin _ => consEnv 0 ρ (Fin.succ i)) = ρ := rfl
          rw [hcons] at hne; omega
        have hhyps' : RelHypsSat α (consEnv 0 ρ)
            (⟨a.rename Fin.succ, f.rename (liftRen Fin.succ), .var 0⟩ ::
              hyps.map (RelDWPHPHyp.rename Fin.succ)) := by
          intro h hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hNew
          · exact (relHypsSat_map_rename α 0 ρ hyps).mpr hhyps h hm'
        have hπ := compileAPC1_wins α π l' (consEnv 0 ρ) wΓ hCons0 hwΓ' hhyps'
        exact RTree.mono_wins α (fun _ w' ⟨hw', hlen'⟩ =>
          ⟨(relWitnessAny_map_weaken α 0 ρ Δ w').mp hw',
           Nat.le_trans hlen' (PolyBound.le_eval_comp _ _ L)⟩) _ hπ
  | _, Γ, Δ, hyps, .dwphpInst h hmem u π, L, ρ, wΓ, hL, hwΓ, hhyps => by
      have hwΓBd : bitLen wΓ ≤ L := Nat.le_trans (bitLen_le_maxBitLen (consEnv wΓ ρ) 0) hL
      have hρBd : maxBitLen ρ ≤ L := Nat.le_trans (maxBitLen_tailEnv_le (consEnv wΓ ρ)) hL
      let l' := instLPoly.eval L
      have hPairBd : bitLen (BussS12Witnessing.pairNat 0 wΓ) ≤ l' :=
        Nat.le_trans (bitLen_pairNat_poly_le (by rw [bitLen_zero]; exact Nat.zero_le _)
          (Nat.le_trans hwΓBd (le_eval_id L))) (PolyBound.le_eval_max_left _ _ L)
      have hρBd' : maxBitLen ρ ≤ l' :=
        Nat.le_trans hρBd (Nat.le_trans (le_eval_id L) (PolyBound.le_eval_max_right _ _ L))
      have hAnti : RelWitnessSat α ρ (relDwphpAntiCol h u) 0 :=
        (relWitnessSat_pos α ρ 0 (relDwphpAntiCol_isSigma0b h u)).mpr
          (relSat_relDwphpAntiCol_of_hyp α ρ (hhyps h hmem) u)
      have hwΓ' : RelWitnessAll α ρ (relDwphpAntiCol h u :: Γ) (BussS12Witnessing.pairNat 0 wΓ) :=
        ⟨by rw [BussS12Witnessing.fstNat_pairNat]; exact hAnti,
         by rw [BussS12Witnessing.sndNat_pairNat]; exact hwΓ⟩
      rw [compileAPC1]
      dsimp only [apc1OutPoly]
      refine (RTree.wins_weakenLeQ _ α _ _).mpr ?_
      exact RTree.mono_wins α (fun _ w' ⟨hw', hlen'⟩ =>
        ⟨hw', Nat.le_trans hlen' (PolyBound.le_eval_comp _ _ L)⟩) _
        (compileAPC1_wins α π l' ρ (BussS12Witnessing.pairNat 0 wΓ)
          (maxBitLen_consEnv_le hPairBd hρBd') hwΓ' hhyps)

end PNP.RelativizedAPC1VsAPC2
