/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLMultiRunCore

/-!
# Reflexive Time-Layered Graph & `MATPOW` Combinators for Savitch Squaring

This module provides the foundational `V⁰` quantifier combinators, parametric `MATPOW` clause
extractors, and reflexive time-layered graph (`E_L`) combinators supporting the syntactic inclusion
`VNL ⊆ VNC²` (`PNP/VNLToVNC2Savitch.lean`) in the Cook–Nguyen (2010, Chapter IX, *Logical
Foundations of Proof Complexity*) second-order bounded-arithmetic hierarchy:

- **`v0_matPow_base` & `v0_matPow_step`:** Parametric `V⁰` extractors instantiating the base
  (`q ≤ p < 2 * q`) and internal (`0 < p < q`) Boolean matrix-squaring clauses of `matPowForm` at
  arbitrary numeric terms.
- **`VNLToVNC2GraphCore` (`savMP_base`, `savMP_step_elim`, `savMP_step_intro`):** Encodes the
  `(s + 1) * a`-vertex reflexive time-layered DAG `E_L` of a directed graph `E` on `[0, a)` and
  derives its base-layer characterization and internal-layer midpoint decomposition rules inside
  `V0ExtProof`.

All definitions and proofs are computable and use only standard Lean axioms (`0` `sorry`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

namespace VNLToVNC2GraphCore

/-! ## Section 0: Scoped Sequent Membership Macros & Parametric `V⁰` Quantifier Combinators -/

/-- Empty-list base case for discharging sequent-sublist obligations in `V0ExtProof`. -/
theorem mNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h

/-- Cons-cell step for discharging sequent-sublist obligations in `V0ExtProof`. -/
theorem mCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'

/-- Head membership witness for `SigmaB0Form` sequent lists. -/
theorem mHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l

/-- Tail membership witness for `SigmaB0Form` sequent lists. -/
theorem mTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l :=
  .tail b h

scoped macro "v0step" : tactic => `(tactic| (first
  | rfl
  | exact mHead
  | assumption
  | refine mTail ?_))
scoped macro "v0lhs1" : tactic => `(tactic| first | exact mNil | refine mCons ?_ ?_)
scoped macro "v0lhs6" : tactic => `(tactic| (
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1))
scoped macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step))
scoped macro "v0m" : tactic => `(tactic| (
  v0lhs6; v0lhs6; v0lhs6; v0lhs6; v0lhs6; v0lhs6; v0lhs6; v0lhs6
  all_goals (try intro _ _)
  v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6))

/-- Closes an identity sequent goal `Γ ⊢ Δ` when `φ ∈ Δ` and `φ ∈ Γ` via `v0m`. -/
def v0Hyp {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hR : φ ∈ Δ := by v0m) (hL : φ ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0W (.ax φ) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hL)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hR)

/-- Single-parameter `Σ^B_0` predicate template whose ambient free numeric variables are bounded
by `base`, enabling capture-free quantifier rules without syntactic `substNum` rewrites. -/
structure BndParamPred (base : Nat) where
  -- Formula instantiated at numeric term `t` with ambient free variables `≤ base`.
  atTerm : NumTerm → SigmaB0Form
  -- Shape invariance requiring environment agreement only on variables `≤ base`.
  shape : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {t₁ t₂ : NumTerm},
    (∀ y ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
    (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) →
    SameArithShapeEnv C s₁ s₂ (atTerm t₁) (atTerm t₂)

private theorem bndParam_subst {base : Nat} (P : BndParamPred base) (x : Nat) (hx : base < x)
    (s : NumTerm) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var
      (P.atTerm (.var x)) (P.atTerm s) :=
  P.shape
    (fun _ _ _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
    (fun _ _ _ => by simp [evalSub, updateEnv])

/-- Right introduction rule for `.bAll x b (P.atTerm (.var x))` over a `BndParamPred`. -/
def bAllR_p {base : Nat} {Γ Δ : List SigmaB0Form} (x : Nat) (hx : base < x) (b : NumTerm)
    (P : BndParamPred base) (bnd : Nat)
    (hbody : ∀ z, bnd < z → V0ExtProof (.lt (.var z) b :: Γ) (P.atTerm (.var z) :: Δ)) :
    V0ExtProof Γ (.bAll x b (P.atTerm (.var x)) :: Δ) :=
  v0BAllIntroBnd x b (P.atTerm (.var x)) bnd (fun z => P.atTerm (.var z))
    (fun z _ => bndParam_subst P x hx (.var z)) hbody

/-- Left elimination rule for `.bEx x b (P.atTerm (.var x))` over a `BndParamPred`. -/
def bExL_p {base : Nat} {Γ Δ : List SigmaB0Form} (x : Nat) (hx : base < x) (b : NumTerm)
    (P : BndParamPred base) (bnd : Nat)
    (hbody : ∀ z, bnd < z → V0ExtProof (.lt (.var z) b :: P.atTerm (.var z) :: Γ) Δ) :
    V0ExtProof (.bEx x b (P.atTerm (.var x)) :: Γ) Δ :=
  v0BExElimBnd x b (P.atTerm (.var x)) bnd (fun z => P.atTerm (.var z))
    (fun z _ => bndParam_subst P x hx (.var z)) hbody

/-- Left instantiation rule for `.bAll x b (P.atTerm (.var x))` at term `s` over a `BndParamPred`. -/
def bAllL_p {base : Nat} {Γ Δ : List SigmaB0Form} (x : Nat) (hx : base < x) (b s : NumTerm)
    (P : BndParamPred base) (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hcont : V0ExtProof (P.atTerm s :: Γ) Δ) :
    V0ExtProof (.bAll x b (P.atTerm (.var x)) :: Γ) Δ :=
  v0BAllUse x b s (P.atTerm (.var x)) (P.atTerm s) (bndParam_subst P x hx s) hlt hcont

/-- Right witness rule for `.bEx x b (P.atTerm (.var x))` at term `s` over a `BndParamPred`. -/
def bExR_p {base : Nat} {Γ Δ : List SigmaB0Form} (x : Nat) (hx : base < x) (b s : NumTerm)
    (P : BndParamPred base) (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hwit : V0ExtProof Γ (P.atTerm s :: Δ)) :
    V0ExtProof Γ (.bEx x b (P.atTerm (.var x)) :: Δ) :=
  v0BExWit x b s (P.atTerm (.var x)) (P.atTerm s) (bndParam_subst P x hx s) hlt hwit

/-- Congruence of `SameArithShapeEnv` across fresh bounded universal quantifiers `.bAll`. -/
theorem shape_bAll_fresh {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (base y₁ y₂ : Nat) (hy₁ : base < y₁) (hy₂ : base < y₂)
    (b₁ b₂ : NumTerm) (φ₁ φ₂ : SigmaB0Form)
    (hf : ∀ x ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hb : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L b₁ = evalSub s₂ ρ L b₂)
    (hbody : ∀ sy : NumTerm,
      (∀ x ≤ base, ∀ ρ L, satArithList C ρ L →
        (updateEnv s₁ y₁ sy x).evalLen ρ L = (updateEnv s₂ y₂ sy x).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv s₁ y₁ sy) ρ L (.var y₁) =
          evalSub (updateEnv s₂ y₂ sy) ρ L (.var y₂)) →
      SameArithShapeEnv C (updateEnv s₁ y₁ sy) (updateEnv s₂ y₂ sy) φ₁ φ₂) :
    SameArithShapeEnv C s₁ s₂ (.bAll y₁ b₁ φ₁) (.bAll y₂ b₂ φ₂) :=
  ⟨hb, fun sy => hbody sy
    (fun x hx ρ L hC => by
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      exact hf x hx ρ L hC)
    (fun _ _ _ => by simp [evalSub, updateEnv])⟩

/-- Congruence of `SameArithShapeEnv` across fresh bounded existential quantifiers `.bEx`. -/
theorem shape_bEx_fresh {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (base y₁ y₂ : Nat) (hy₁ : base < y₁) (hy₂ : base < y₂)
    (b₁ b₂ : NumTerm) (φ₁ φ₂ : SigmaB0Form)
    (hf : ∀ x ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hb : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L b₁ = evalSub s₂ ρ L b₂)
    (hbody : ∀ sy : NumTerm,
      (∀ x ≤ base, ∀ ρ L, satArithList C ρ L →
        (updateEnv s₁ y₁ sy x).evalLen ρ L = (updateEnv s₂ y₂ sy x).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv s₁ y₁ sy) ρ L (.var y₁) =
          evalSub (updateEnv s₂ y₂ sy) ρ L (.var y₂)) →
      SameArithShapeEnv C (updateEnv s₁ y₁ sy) (updateEnv s₂ y₂ sy) φ₁ φ₂) :
    SameArithShapeEnv C s₁ s₂ (.bEx y₁ b₁ φ₁) (.bEx y₂ b₂ φ₂) :=
  ⟨hb, fun sy => hbody sy
    (fun x hx ρ L hC => by
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      exact hf x hx ρ L hC)
    (fun _ _ _ => by simp [evalSub, updateEnv])⟩

/-- `evalSub` agreement on numeric term `t` from environment agreement up to `base ≥ t.maxVar`. -/
theorem evalSub_term_of_le {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {base : Nat} (t : NumTerm) (ht : t.maxVar ≤ base)
    (hf : ∀ x ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
    evalSub s₁ ρ L t = evalSub s₂ ρ L t :=
  evalSub_congr_maxVar s₁ s₂ ρ L t fun y hy => hf y (Nat.le_trans hy ht) ρ L hC

private theorem evalSub_upd_lt {s : Nat → NumTerm} {y : Nat} (t : NumTerm) (ht : t.maxVar < y)
    (sy : NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv s y sy) ρ L t = evalSub s ρ L t :=
  evalSub_congr_maxVar _ _ ρ L t fun _ hz => by rw [updateEnv_ne _ _ (by omega)]

/-- Lifts `evalSub` equality across `updateEnv` on fresh variables `y₁ > t₁.maxVar`, `y₂ > t₂.maxVar`. -/
theorem evalSub_lift_upd {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {t₁ t₂ : NumTerm} (y₁ y₂ : Nat) (sy : NumTerm)
    (h : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (ht₁ : t₁.maxVar < y₁) (ht₂ : t₂.maxVar < y₂) :
    ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ y₁ sy) ρ L t₁ = evalSub (updateEnv s₂ y₂ sy) ρ L t₂ :=
  fun ρ L hC => by rw [evalSub_upd_lt t₁ ht₁, evalSub_upd_lt t₂ ht₂]; exact h ρ L hC

private def savPairDecodeElim {Γ Δ : List SigmaB0Form} (yTerm aTerm bTerm : NumTerm) (bnd : Nat)
    (hLt : V0ExtProof Γ (.lt yTerm (.mul aTerm bTerm) :: Δ))
    (hBody : ∀ zq zr : Nat, bnd < zq → zq < zr →
      V0ExtProof (.lt (.var zq) aTerm :: .lt (.var zr) bTerm ::
        .eq yTerm (.add (.mul (.var zq) bTerm) (.var zr)) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let b0 := max yTerm.maxVar (max aTerm.maxVar bTerm.maxVar)
  let q0 := b0 + 1; let r0 := q0 + 1
  let Pq : BndParamPred b0 :=
    { atTerm := fun qt =>
        let ry := max b0 qt.maxVar + 1
        .bEx ry bTerm (.eq yTerm (.add (.mul qt bTerm) (.var ry)))
      shape := fun {_ _ _ qt1 qt2} hf hqt => by
        let ry1 := max b0 qt1.maxVar + 1; let ry2 := max b0 qt2.maxVar + 1
        exact shape_bEx_fresh b0 ry1 ry2 (by dsimp only [ry1]; omega) (by dsimp only [ry2]; omega)
          bTerm bTerm _ _ hf
          (evalSub_term_of_le bTerm (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf)
          fun sy hf1 hry => by
            have hqt1 := evalSub_lift_upd ry1 ry2 sy hqt (by dsimp only [ry1]; omega)
              (by dsimp only [ry2]; omega)
            intro ρ L hC
            have hy1 := evalSub_term_of_le yTerm (Nat.le_max_left _ _) hf1 ρ L hC
            have hb1 := evalSub_term_of_le bTerm
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf1 ρ L hC
            have hq1 := hqt1 ρ L hC
            have hr1 := hry ρ L hC
            dsimp only [evalSub, NumTerm.evalLen] at hy1 hb1 hq1 hr1 ⊢
            rw [hy1, hq1, hb1, hr1] }
  have hPq0 : Pq.atTerm (.var q0) =
      .bEx r0 bTerm (.eq yTerm (.add (.mul (.var q0) bTerm) (.var r0))) := by
    have hr_eq : max b0 (NumTerm.var q0).maxVar + 1 = r0 := by
      dsimp only [r0, q0, NumTerm.maxVar]; omega
    dsimp only [Pq]; rw [hr_eq]
  refine .cut (.lt yTerm (.mul aTerm bTerm)) hLt ?_
  refine v0CutW _ (v0_pair_decode yTerm aTerm bTerm) (by v0m) ?_
  change V0ExtProof (.bEx q0 aTerm _ :: _) Δ
  rw [← hPq0]
  refine bExL_p q0 (by dsimp only [q0]; omega) aTerm Pq (max bnd b0 + 2) fun zq _ => ?_
  let bZq := max b0 zq
  let r1 := max b0 (NumTerm.var zq).maxVar + 1
  let Pr : BndParamPred bZq :=
    { atTerm := fun rt => .eq yTerm (.add (.mul (.var zq) bTerm) rt)
      shape := fun hf hrt ρ L hC => by
        have hy1 := evalSub_term_of_le yTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf ρ L hC
        have hb1 := evalSub_term_of_le bTerm
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _) |>.trans (Nat.le_max_left _ _))
          hf ρ L hC
        have hzq1 := evalSub_term_of_le (.var zq)
          (by dsimp only [NumTerm.maxVar, bZq]; exact Nat.le_max_right _ _) hf ρ L hC
        have hr1 := hrt ρ L hC
        dsimp only [evalSub, NumTerm.evalLen] at hy1 hb1 hzq1 hr1 ⊢
        rw [hy1, hzq1, hb1, hr1] }
  exact v0SwapL _ _ (bExL_p r1 (by dsimp only [r1, bZq, NumTerm.maxVar]; omega) bTerm Pr
    (zq + 2) fun zr _ => v0WL (hBody zq zr (by omega) (by omega)) (by v0m))

private def savPredExists (xTerm : NumTerm) :
    let y := xTerm.maxVar + 1
    V0ExtProof [.lt .zero xTerm] [.bEx y xTerm (.eq xTerm (.add (.var y) .one))] := by
  let b0 := xTerm.maxVar
  let mkP (t : NumTerm) : SigmaB0Form :=
    let y := max b0 t.maxVar + 1
    .imp (.lt .zero t) (.bEx y t (.eq t (.add (.var y) .one)))
  let P : TermPredForm :=
    { boundVar := b0 + 2
      pred := mkP
      pred_maxVar := fun t => by
        dsimp only [mkP, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
        repeat first | apply Nat.max_le.mpr; constructor | omega
      pred_shape := fun C s₁ s₂ t₁ t₂ hf ht => by
        let y1 := max b0 t₁.maxVar + 1; let y2 := max b0 t₂.maxVar + 1
        refine sameArithShapeEnv_imp
          (fun ρ L hC => by show 0 < evalSub _ ρ L _ ↔ 0 < evalSub _ ρ L _; rw [ht ρ L hC])
          (shape_bEx_fresh b0 y1 y2 (by dsimp only [y1]; omega) (by dsimp only [y2]; omega)
            t₁ t₂ _ _ (fun x hx => hf x (by omega)) ht fun sy _ hy => fun ρ L hC => by
              have ht1 := evalSub_lift_upd y1 y2 sy ht (by dsimp only [y1]; omega)
                (by dsimp only [y2]; omega) ρ L hC
              have hy1 := hy ρ L hC
              dsimp only [evalSub, NumTerm.evalLen] at ht1 hy1 ⊢
              rw [ht1, hy1]) }
  have hind : V0ExtProof [] [mkP xTerm] :=
    v0IndPred P [] [] xTerm
      (v0ImpR _ _ (v0W (v0ArithFalse (.lt .zero .zero) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m)))
      (fun z hz => by
        clear hz
        let z1 := NumTerm.add (.var z) .one
        let yz := max b0 z1.maxVar + 1
        let Py : BndParamPred (max b0 z) :=
          { atTerm := fun yt => .eq z1 (.add yt .one)
            shape := fun hf hyt ρ L hC => by
              have hz_eq := evalSub_term_of_le (.var z)
                (by dsimp only [NumTerm.maxVar]; exact Nat.le_max_right _ _) hf ρ L hC
              have hy_eq := hyt ρ L hC
              dsimp only [z1, evalSub, NumTerm.evalLen] at hz_eq hy_eq ⊢
              rw [hz_eq, hy_eq] }
        refine v0ImpR _ _ ?_
        exact v0W (bExR_p (Γ := []) (Δ := []) yz
            (by dsimp only [yz, z1, NumTerm.maxVar]; omega) z1 (.var z) Py
            (v0ArithTrue (.lt (.var z) z1) rfl fun _ _ => by
              simp [z1, satArithAtom, NumTerm.evalLen])
            (v0ArithTrue (.eq z1 (.add (.var z) .one)) rfl fun _ _ => by
              simp [z1, satArithAtom, NumTerm.evalLen]))
          (by v0m) (by v0m))
  have hy_eq : max b0 xTerm.maxVar + 1 = xTerm.maxVar + 1 := by dsimp only [b0]; omega
  dsimp only [mkP] at hind; rw [hy_eq] at hind
  exact v0Cut0 _ hind (v0ImpL _ _ (v0Hyp (.lt .zero xTerm)) (v0Hyp _))

/-- Eliminates `0 < xTerm` in `V0ExtProof` into a fresh predecessor `zp < xTerm` with
`xTerm = zp + 1`. -/
def savPredElim {Γ Δ : List SigmaB0Form} (xTerm : NumTerm) (bnd : Nat)
    (hPos : V0ExtProof Γ (.lt .zero xTerm :: Δ))
    (hBody : ∀ zp : Nat, bnd < zp →
      V0ExtProof (.lt (.var zp) xTerm :: .eq xTerm (.add (.var zp) .one) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let y := xTerm.maxVar + 1
  let Py : BndParamPred xTerm.maxVar :=
    { atTerm := fun yt => .eq xTerm (.add yt .one)
      shape := fun hf hyt ρ L hC => by
        have hx := evalSub_term_of_le xTerm (Nat.le_refl _) hf ρ L hC
        have hy := hyt ρ L hC
        dsimp only [evalSub, NumTerm.evalLen] at hx hy ⊢; rw [hx, hy] }
  refine .cut (.lt .zero xTerm) hPos ?_
  refine v0CutW _ (savPredExists xTerm) (by v0m) ?_
  exact bExL_p y (by dsimp only [y]; omega) xTerm Py (max bnd y + 2) fun zp _ =>
    v0WL (hBody zp (by omega)) (by v0m)

private def v0_matPow_both (E Y : Nat) (aTerm qTerm pTerm uTerm vTerm : NumTerm) :
    let twoQ := NumTerm.add qTerm qTerm
    let w := max (max aTerm.maxVar qTerm.maxVar)
      (max pTerm.maxVar (max uTerm.maxVar vTerm.maxVar)) + 1
    let twoP := NumTerm.add pTerm pTerm
    V0ExtProof [matPowForm E Y aTerm qTerm, .lt pTerm twoQ, .lt uTerm aTerm, .lt vTerm aTerm]
      [.and
        (.imp (.le qTerm pTerm)
          (.iff (.mem (matPowIdx aTerm pTerm uTerm vTerm) Y)
            (.or (.eq uTerm vTerm) (.mem (.add (.mul uTerm aTerm) vTerm) E))))
        (.imp (.and (.lt .zero pTerm) (.lt pTerm qTerm))
          (.iff (.mem (matPowIdx aTerm pTerm uTerm vTerm) Y)
            (.bEx w aTerm
              (.and (.mem (matPowIdx aTerm twoP uTerm (.var w)) Y)
                (.mem (matPowIdx aTerm twoP (.var w) vTerm) Y)))))] := by
  dsimp only [matPowForm]
  let b0 := max aTerm.maxVar qTerm.maxVar
  let p0 := b0 + 1; let u0 := p0 + 1; let v0 := u0 + 1; let w0 := v0 + 1
  let twoQ := NumTerm.add qTerm qTerm
  let bP := max b0 pTerm.maxVar
  let bPU := max bP uTerm.maxVar
  let mkBody (pt ut vt : NumTerm) : SigmaB0Form :=
    let wy := max b0 (max pt.maxVar (max ut.maxVar vt.maxVar)) + 1
    let twoP := NumTerm.add pt pt
    .and
      (.imp (.le qTerm pt)
        (.iff (.mem (matPowIdx aTerm pt ut vt) Y)
          (.or (.eq ut vt) (.mem (.add (.mul ut aTerm) vt) E))))
      (.imp (.and (.lt .zero pt) (.lt pt qTerm))
        (.iff (.mem (matPowIdx aTerm pt ut vt) Y)
          (.bEx wy aTerm
            (.and (.mem (matPowIdx aTerm twoP ut (.var wy)) Y)
              (.mem (matPowIdx aTerm twoP (.var wy) vt) Y)))))
  have hShape : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
      {pt1 pt2 ut1 ut2 vt1 vt2 : NumTerm},
      (∀ x ≤ b0, ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pt1 = evalSub s₂ ρ L pt2) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L ut1 = evalSub s₂ ρ L ut2) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vt1 = evalSub s₂ ρ L vt2) →
      SameArithShapeEnv C s₁ s₂ (mkBody pt1 ut1 vt1) (mkBody pt2 ut2 vt2) := by
    intro C s₁ s₂ pt1 pt2 ut1 ut2 vt1 vt2 hf hpt hut hvt
    let w1 := max b0 (max pt1.maxVar (max ut1.maxVar vt1.maxVar)) + 1
    let w2 := max b0 (max pt2.maxVar (max ut2.maxVar vt2.maxVar)) + 1
    have ha := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf
    have hq := evalSub_term_of_le qTerm (Nat.le_max_right _ _) hf
    have hcell : ∀ ρ L, satArithList C ρ L →
        evalSub s₁ ρ L (matPowIdx aTerm pt1 ut1 vt1) =
          evalSub s₂ ρ L (matPowIdx aTerm pt2 ut2 vt2) := fun ρ L hC => by
      have e1 := hpt ρ L hC; have e2 := ha ρ L hC; have e3 := hut ρ L hC; have e4 := hvt ρ L hC
      dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
      rw [e1, e2, e3, e4]
    dsimp only [mkBody]
    refine ⟨sameArithShapeEnv_imp
        (fun ρ L hC => by show evalSub _ ρ L _ ≤ evalSub _ ρ L _ ↔ _; rw [hq ρ L hC, hpt ρ L hC])
        (sameArithShapeEnv_iff ⟨rfl, hcell⟩
          ⟨fun ρ L hC => by show evalSub _ ρ L _ = evalSub _ ρ L _ ↔ _; rw [hut ρ L hC, hvt ρ L hC],
           ⟨rfl, fun ρ L hC => by
             have e1 := hut ρ L hC; have e2 := ha ρ L hC; have e3 := hvt ρ L hC
             dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢
             rw [e1, e2, e3]⟩⟩),
      sameArithShapeEnv_imp
        ⟨fun ρ L hC => by show 0 < evalSub _ ρ L _ ↔ 0 < evalSub _ ρ L _; rw [hpt ρ L hC],
         fun ρ L hC => by show evalSub _ ρ L _ < evalSub _ ρ L _ ↔ _; rw [hpt ρ L hC, hq ρ L hC]⟩
        (sameArithShapeEnv_iff ⟨rfl, hcell⟩
          (shape_bEx_fresh b0 w1 w2 (by dsimp only [w1]; omega) (by dsimp only [w2]; omega)
            aTerm aTerm _ _ hf ha fun sw hf1 hwy => by
              have ha1 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1
              have hpt1 := evalSub_lift_upd w1 w2 sw hpt (by dsimp only [w1]; omega)
                (by dsimp only [w2]; omega)
              have hut1 := evalSub_lift_upd w1 w2 sw hut (by dsimp only [w1]; omega)
                (by dsimp only [w2]; omega)
              have hvt1 := evalSub_lift_upd w1 w2 sw hvt (by dsimp only [w1]; omega)
                (by dsimp only [w2]; omega)
              exact ⟨⟨rfl, fun ρ L hC => by
                  have e1 := hpt1 ρ L hC; have e2 := ha1 ρ L hC
                  have e3 := hut1 ρ L hC; have e4 := hwy ρ L hC
                  dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
                  rw [e1, e2, e3, e4]⟩,
                ⟨rfl, fun ρ L hC => by
                  have e1 := hpt1 ρ L hC; have e2 := ha1 ρ L hC
                  have e3 := hwy ρ L hC; have e4 := hvt1 ρ L hC
                  dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
                  rw [e1, e2, e3, e4]⟩⟩))⟩
  let Pp : BndParamPred b0 :=
    { atTerm := fun pt =>
        let uy := max b0 pt.maxVar + 1; let vy := uy + 1
        .bAll uy aTerm (.bAll vy aTerm (mkBody pt (.var uy) (.var vy)))
      shape := fun {_ _ _ pt1 pt2} hf hpt => by
        let u1 := max b0 pt1.maxVar + 1; let v1 := u1 + 1
        let u2 := max b0 pt2.maxVar + 1; let v2 := u2 + 1
        exact shape_bAll_fresh b0 u1 u2 (by dsimp only [u1]; omega) (by dsimp only [u2]; omega)
          aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf) fun su hf1 huy =>
          shape_bAll_fresh b0 v1 v2 (by dsimp only [v1, u1]; omega) (by dsimp only [v2, u2]; omega)
            aTerm aTerm _ _ hf1 (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1) fun sv hf2 hvy =>
            hShape hf2
              (evalSub_lift_upd v1 v2 sv
                (evalSub_lift_upd u1 u2 su hpt (by dsimp only [u1]; omega) (by dsimp only [u2]; omega))
                (by dsimp only [v1, u1]; omega) (by dsimp only [v2, u2]; omega))
              (evalSub_lift_upd v1 v2 sv huy (by dsimp only [v1, NumTerm.maxVar]; omega)
                (by dsimp only [v2, NumTerm.maxVar]; omega))
              hvy }
  let Pu : BndParamPred bP :=
    { atTerm := fun ut =>
        let vy := max bP ut.maxVar + 1
        .bAll vy aTerm (mkBody pTerm ut (.var vy))
      shape := fun {_ _ _ ut1 ut2} hf hut => by
        let v1 := max bP ut1.maxVar + 1; let v2 := max bP ut2.maxVar + 1
        exact shape_bAll_fresh bP v1 v2 (by dsimp only [v1]; omega) (by dsimp only [v2]; omega)
          aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
          fun sv hf1 hvy => hShape
            (fun x hx => hf1 x (Nat.le_trans hx (Nat.le_max_left _ _)))
            (evalSub_term_of_le pTerm (Nat.le_max_right _ _) hf1)
            (evalSub_lift_upd v1 v2 sv hut (by dsimp only [v1]; omega) (by dsimp only [v2]; omega))
            hvy }
  let Pv : BndParamPred bPU :=
    { atTerm := fun vt => mkBody pTerm uTerm vt
      shape := fun hf hvt => hShape
        (fun x hx => hf x
          (Nat.le_trans hx (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
        (evalSub_term_of_le pTerm (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf)
        (evalSub_term_of_le uTerm (Nat.le_max_right _ _) hf) hvt }
  have hPp0 : Pp.atTerm (.var p0) =
      .bAll u0 aTerm (.bAll v0 aTerm (mkBody (.var p0) (.var u0) (.var v0))) := by
    have hu_eq : max b0 (NumTerm.var p0).maxVar + 1 = u0 := by
      dsimp only [u0, p0, NumTerm.maxVar]; omega
    dsimp only [Pp]; rw [hu_eq]
  have hBody0 : mkBody (.var p0) (.var u0) (.var v0) =
      .and
        (.imp (.le qTerm (.var p0))
          (.iff (.mem (matPowIdx aTerm (.var p0) (.var u0) (.var v0)) Y)
            (.or (.eq (.var u0) (.var v0)) (.mem (.add (.mul (.var u0) aTerm) (.var v0)) E))))
        (.imp (.and (.lt .zero (.var p0)) (.lt (.var p0) qTerm))
          (.iff (.mem (matPowIdx aTerm (.var p0) (.var u0) (.var v0)) Y)
            (.bEx w0 aTerm
              (.and (.mem (matPowIdx aTerm (.add (.var p0) (.var p0)) (.var u0) (.var w0)) Y)
                (.mem (matPowIdx aTerm (.add (.var p0) (.var p0)) (.var w0) (.var v0)) Y))))) := by
    have hw_eq :
        max b0 (max (NumTerm.var p0).maxVar
          (max (NumTerm.var u0).maxVar (NumTerm.var v0).maxVar)) + 1 = w0 := by
      dsimp only [w0, v0, u0, p0, NumTerm.maxVar]; omega
    dsimp only [mkBody]; rw [hw_eq]
  let u1 := max b0 pTerm.maxVar + 1
  let v1 := max bP uTerm.maxVar + 1
  have hPu_eq : Pp.atTerm pTerm = .bAll u1 aTerm (Pu.atTerm (.var u1)) := by
    have hv_eq : max bP (NumTerm.var u1).maxVar + 1 = u1 + 1 := by
      dsimp only [u1, bP, NumTerm.maxVar]; omega
    dsimp only [Pp, Pu, u1]; rw [hv_eq]
  change V0ExtProof (.bAll p0 twoQ _ :: _) _
  rw [← hBody0, ← hPp0]
  refine bAllL_p p0 (by dsimp only [p0]; omega) twoQ pTerm Pp (v0Hyp (.lt pTerm twoQ)) ?_
  rw [hPu_eq]
  refine bAllL_p u1 (by dsimp only [u1]; omega) aTerm uTerm Pu (v0Hyp (.lt uTerm aTerm)) ?_
  exact bAllL_p v1 (by dsimp only [v1]; omega) aTerm vTerm Pv (v0Hyp (.lt vTerm aTerm)) (v0Hyp _)

end VNLToVNC2GraphCore

open VNLToVNC2GraphCore in
/-- Base-layer extractor for `matPowForm E Y aTerm qTerm`: for `qTerm ≤ pTerm < 2 * qTerm` and
`uTerm, vTerm < aTerm`, derives
`Y[matPowIdx aTerm pTerm uTerm vTerm] ↔ uTerm = vTerm ∨ E(uTerm, vTerm)`. -/
def v0_matPow_base (E Y : Nat) (aTerm qTerm pTerm uTerm vTerm : NumTerm) :
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [matPowForm E Y aTerm qTerm, .lt pTerm twoQ, .le qTerm pTerm,
      .lt uTerm aTerm, .lt vTerm aTerm]
      [SigmaB0Form.iff (.mem (matPowIdx aTerm pTerm uTerm vTerm) Y)
        (.or (.eq uTerm vTerm) (.mem (.add (.mul uTerm aTerm) vTerm) E))] :=
  v0CutW _ (VNLToVNC2GraphCore.v0_matPow_both E Y aTerm qTerm pTerm uTerm vTerm) (by v0m)
    (v0AndL _ _ (v0ImpL _ _ (v0Hyp (.le qTerm pTerm)) (v0Hyp _)))

open VNLToVNC2GraphCore in
/-- Internal-layer extractor for `matPowForm E Y aTerm qTerm`: for `0 < pTerm < qTerm` (with
`pTerm < 2 * qTerm`) and `uTerm, vTerm < aTerm`, derives the Boolean matrix-squaring equivalence
for layer `pTerm` in terms of layer `pTerm + pTerm`. -/
def v0_matPow_step (E Y : Nat) (aTerm qTerm pTerm uTerm vTerm : NumTerm) :
    let twoQ := NumTerm.add qTerm qTerm
    let w := max (max aTerm.maxVar qTerm.maxVar)
      (max pTerm.maxVar (max uTerm.maxVar vTerm.maxVar)) + 1
    let twoP := NumTerm.add pTerm pTerm
    V0ExtProof [matPowForm E Y aTerm qTerm, .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm,
      .lt uTerm aTerm, .lt vTerm aTerm]
      [SigmaB0Form.iff (.mem (matPowIdx aTerm pTerm uTerm vTerm) Y)
        (.bEx w aTerm
          (.and (.mem (matPowIdx aTerm twoP uTerm (.var w)) Y)
            (.mem (matPowIdx aTerm twoP (.var w) vTerm) Y)))] :=
  v0CutW _ (VNLToVNC2GraphCore.v0_matPow_both E Y aTerm qTerm pTerm uTerm vTerm) (by v0m)
    (v0AndL _ _ (v0SwapL _ _ (v0ImpL _ _
      (.andR _ _ (v0Hyp (.lt .zero pTerm)) (v0Hyp (.lt pTerm qTerm))) (v0Hyp _))))

namespace VNLToVNC2GraphCore

/-! ## Section 1: Reflexive Time-Layered Graph `E_L` & Layered `MATPOW` Combinators -/

/-- Row-major pair index `q * bTerm + r` for time-layered Savitch encodings. -/
abbrev savIdx (bTerm q r : NumTerm) : NumTerm :=
  .add (.mul q bTerm) r

/-- Reflexive directed edge formula `u = v ∨ E[u * aTerm + v]`. -/
abbrev savReflEdge (E : Nat) (aTerm u v : NumTerm) : SigmaB0Form :=
  .or (.eq u v) (.mem (savIdx aTerm u v) E)

/-- Shape invariance of `savReflEdge` under environment agreement on `a`, `u`, and `v`. -/
theorem savReflEdge_shape {C : List SigmaB0Form} (E : Nat)
    {s₁ s₂ : Nat → NumTerm} {a1 a2 u1 u2 v1 v2 : NumTerm}
    (ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a1 = evalSub s₂ ρ L a2)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u1 = evalSub s₂ ρ L u2)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v1 = evalSub s₂ ρ L v2) :
    SameArithShapeEnv C s₁ s₂ (savReflEdge E a1 u1 v1) (savReflEdge E a2 u2 v2) :=
  ⟨fun ρ L hC => by show evalSub _ ρ L _ = evalSub _ ρ L _ ↔ _; rw [hu ρ L hC, hv ρ L hC],
   ⟨rfl, fun ρ L hC => by
     have e1 := hu ρ L hC; have e2 := ha ρ L hC; have e3 := hv ρ L hC
     dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢
     rw [e1, e2, e3]⟩⟩

/-- Left-endpoint equality transport for `savReflEdge` in `V0ExtProof`. -/
def savReflEdge_eqL (E : Nat) (aTerm u1 u2 v : NumTerm) :
    V0ExtProof [.eq u1 u2, savReflEdge E aTerm u1 v] [savReflEdge E aTerm u2 v] :=
  v0SwapL _ _ (.orL _ _
    (.orR₁ _ _ (v0Arith2 (.eq u1 v) (.eq u1 u2) (.eq u2 v) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega))
    (.orR₂ _ _ (v0Cut1 (.eq (savIdx aTerm u1 v) (savIdx aTerm u2 v))
      (v0Arith1 (.eq u1 u2) (.eq (savIdx aTerm u1 v) (savIdx aTerm u2 v)) rfl rfl
        fun ρ L h1 => by dsimp only [savIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
      (v0WL (v0MemEq _ _ E) (by v0m)))))

/-- Right-endpoint equality transport for `savReflEdge` in `V0ExtProof`. -/
def savReflEdge_eqR (E : Nat) (aTerm u v1 v2 : NumTerm) :
    V0ExtProof [.eq v1 v2, savReflEdge E aTerm u v1] [savReflEdge E aTerm u v2] :=
  v0SwapL _ _ (.orL _ _
    (.orR₁ _ _ (v0Arith2 (.eq u v1) (.eq v1 v2) (.eq u v2) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega))
    (.orR₂ _ _ (v0Cut1 (.eq (savIdx aTerm u v1) (savIdx aTerm u v2))
      (v0Arith1 (.eq v1 v2) (.eq (savIdx aTerm u v1) (savIdx aTerm u v2)) rfl rfl
        fun ρ L h1 => by dsimp only [savIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
      (v0WL (v0MemEq _ _ E) (by v0m)))))

/-- Lookup atom `M(pTerm, (t1, u), (t2, v))` in the layered `MATPOW` matrix `M` over
`(sTerm + 1) * aTerm` vertices. -/
abbrev savCell (M : Nat) (aTerm sTerm pTerm t1 u t2 v : NumTerm) : SigmaB0Form :=
  .mem (matPowIdx (pathLenTerm aTerm sTerm) pTerm (savIdx aTerm t1 u) (savIdx aTerm t2 v)) M

/-- Shape invariance of `savCell` under environment agreement on ambient parameters and indices. -/
theorem savCell_shape {C : List SigmaB0Form} (M : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {p1 p2 t1a t1b u1 u2 t2a t2b v1 v2 : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p1 = evalSub s₂ ρ L p2)
    (ht1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t1a = evalSub s₂ ρ L t1b)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u1 = evalSub s₂ ρ L u2)
    (ht2 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t2a = evalSub s₂ ρ L t2b)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v1 = evalSub s₂ ρ L v2) :
    SameArithShapeEnv C s₁ s₂
      (savCell M aTerm sTerm p1 t1a u1 t2a v1)
      (savCell M aTerm sTerm p2 t1b u2 t2b v2) := by
  have ha := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf
  have hs := evalSub_term_of_le sTerm (Nat.le_max_right _ _) hf
  refine ⟨rfl, fun ρ L hC => ?_⟩
  have ea := ha ρ L hC; have es := hs ρ L hC; have ep := hp ρ L hC
  have et1 := ht1 ρ L hC; have eu := hu ρ L hC; have et2 := ht2 ρ L hC; have ev := hv ρ L hC
  dsimp only [matPowIdx, pathLenTerm, savIdx, evalSub, NumTerm.evalLen] at ea es ep et1 eu et2 ev ⊢
  rw [ep, es, ea, et1, eu, et2, ev]

/-- Source-pair equality transport for `savCell` in `V0ExtProof`. -/
def savCell_eqL (M : Nat) (aTerm sTerm p t1a u1 t1b u2 t2 v : NumTerm) :
    V0ExtProof [.eq t1a t1b, .eq u1 u2, savCell M aTerm sTerm p t1a u1 t2 v]
      [savCell M aTerm sTerm p t1b u2 t2 v] :=
  let AL := pathLenTerm aTerm sTerm
  v0Cut1 (.eq (matPowIdx AL p (savIdx aTerm t1a u1) (savIdx aTerm t2 v))
      (matPowIdx AL p (savIdx aTerm t1b u2) (savIdx aTerm t2 v)))
    (v0Arith2 (.eq t1a t1b) (.eq u1 u2)
      (.eq (matPowIdx AL p (savIdx aTerm t1a u1) (savIdx aTerm t2 v))
        (matPowIdx AL p (savIdx aTerm t1b u2) (savIdx aTerm t2 v))) rfl rfl rfl
      fun ρ L h1 h2 => by
        dsimp only [matPowIdx, savIdx, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])
    (v0WL (v0MemEq _ _ M) (by v0m))

/-- Target-pair equality transport for `savCell` in `V0ExtProof`. -/
def savCell_eqR (M : Nat) (aTerm sTerm p t1 u t2a v1 t2b v2 : NumTerm) :
    V0ExtProof [.eq t2a t2b, .eq v1 v2, savCell M aTerm sTerm p t1 u t2a v1]
      [savCell M aTerm sTerm p t1 u t2b v2] :=
  let AL := pathLenTerm aTerm sTerm
  v0Cut1 (.eq (matPowIdx AL p (savIdx aTerm t1 u) (savIdx aTerm t2a v1))
      (matPowIdx AL p (savIdx aTerm t1 u) (savIdx aTerm t2b v2)))
    (v0Arith2 (.eq t2a t2b) (.eq v1 v2)
      (.eq (matPowIdx AL p (savIdx aTerm t1 u) (savIdx aTerm t2a v1))
        (matPowIdx AL p (savIdx aTerm t1 u) (savIdx aTerm t2b v2))) rfl rfl rfl
      fun ρ L h1 h2 => by
        dsimp only [matPowIdx, savIdx, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])
    (v0WL (v0MemEq _ _ M) (by v0m))

/-- Comprehension body defining the `(s + 1) * a`-vertex reflexive time-layered DAG `E_L` of `E`. -/
def savLayEdgePsi (E : Nat) (aTerm sTerm idxTerm : NumTerm) : SigmaB0Form :=
  let base := max (max aTerm.maxVar sTerm.maxVar) idxTerm.maxVar
  let t1 := base + 1; let u := t1 + 1; let v := u + 1
  let AL := pathLenTerm aTerm sTerm
  .bEx t1 sTerm (.bEx u aTerm (.bEx v aTerm
    (.and
      (.eq idxTerm (savIdx AL (savIdx aTerm (.var t1) (.var u))
        (savIdx aTerm (.add (.var t1) .one) (.var v))))
      (savReflEdge E aTerm (.var u) (.var v)))))

/-- `savLayEdgePsi` does not reference any string variable `Z` distinct from `E` and absent from
its numeric term arguments. -/
theorem savLayEdgePsi_hasStrVar (E Z : Nat) (aTerm sTerm idxTerm : NumTerm)
    (hZE : Z ≠ E) (hZa : aTerm.hasStrVar Z = false)
    (hZs : sTerm.hasStrVar Z = false) (hZi : idxTerm.hasStrVar Z = false) :
    (savLayEdgePsi E aTerm sTerm idxTerm).hasStrVar Z = false := by
  dsimp only [savLayEdgePsi, pathLenTerm, savIdx, savReflEdge, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZs, hZi, Ne.symm hZE]

private theorem savLayEdgePsi_shape {C : List SigmaB0Form} (E : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {i₁ i₂ : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hi : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂) :
    SameArithShapeEnv C s₁ s₂ (savLayEdgePsi E aTerm sTerm i₁) (savLayEdgePsi E aTerm sTerm i₂) := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  have hAL_max : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let t1_1 := max b0 i₁.maxVar + 1; let u_1 := t1_1 + 1; let v_1 := u_1 + 1
  let t1_2 := max b0 i₂.maxVar + 1; let u_2 := t1_2 + 1; let v_2 := u_2 + 1
  dsimp only [savLayEdgePsi]
  refine shape_bEx_fresh b0 t1_1 t1_2 (by dsimp only [t1_1]; omega) (by dsimp only [t1_2]; omega)
    sTerm sTerm _ _ hf (evalSub_term_of_le sTerm (Nat.le_max_right _ _) hf) fun st hf1 ht1 => ?_
  have hi1 := evalSub_lift_upd t1_1 t1_2 st hi (by dsimp only [t1_1]; omega) (by dsimp only [t1_2]; omega)
  refine shape_bEx_fresh b0 u_1 u_2 (by dsimp only [u_1, t1_1]; omega) (by dsimp only [u_2, t1_2]; omega)
    aTerm aTerm _ _ hf1 (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1) fun su hf2 hu => ?_
  have ht2 := evalSub_lift_upd u_1 u_2 su ht1 (by dsimp only [u_1, NumTerm.maxVar]; omega)
    (by dsimp only [u_2, NumTerm.maxVar]; omega)
  have hi2 := evalSub_lift_upd u_1 u_2 su hi1 (by dsimp only [u_1, t1_1]; omega)
    (by dsimp only [u_2, t1_2]; omega)
  refine shape_bEx_fresh b0 v_1 v_2 (by dsimp only [v_1, u_1, t1_1]; omega)
    (by dsimp only [v_2, u_2, t1_2]; omega)
    aTerm aTerm _ _ hf2 (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf2) fun sv hf3 hv => ?_
  have ha3 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf3
  have hAL3 := evalSub_term_of_le AL hAL_max hf3
  have ht3 := evalSub_lift_upd v_1 v_2 sv ht2 (by dsimp only [v_1, u_1, NumTerm.maxVar]; omega)
    (by dsimp only [v_2, u_2, NumTerm.maxVar]; omega)
  have hu3 := evalSub_lift_upd v_1 v_2 sv hu (by dsimp only [v_1, NumTerm.maxVar]; omega)
    (by dsimp only [v_2, NumTerm.maxVar]; omega)
  have hi3 := evalSub_lift_upd v_1 v_2 sv hi2 (by dsimp only [v_1, u_1, t1_1]; omega)
    (by dsimp only [v_2, u_2, t1_2]; omega)
  refine ⟨fun ρ L hC => ?_, savReflEdge_shape E ha3 hu3 hv⟩
  have e1 := hi3 ρ L hC; have e2 := ht3 ρ L hC; have e3 := hu3 ρ L hC
  have e4 := hv ρ L hC; have e5 := ha3 ρ L hC; have e6 := hAL3 ρ L hC
  dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
  rw [e1, e2, e3, e4, e5, e6]

/-- Defining comprehension axiom formula for the reflexive time-layered graph `EL`. -/
abbrev savDefEL (E EL idxVar : Nat) (aTerm sTerm : NumTerm) : SigmaB0Form :=
  let AL := pathLenTerm aTerm sTerm
  .bAll idxVar (.mul AL AL)
    (.iff (.mem (.var idxVar) EL) (savLayEdgePsi E aTerm sTerm (.var idxVar)))

private def savLayEdge_fwd (E EL idxVar : Nat) (aTerm sTerm t1 u t2 v : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [savDefEL E EL idxVar aTerm sTerm,
      .lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm,
      .mem (savIdx AL (savIdx aTerm t1 u) (savIdx aTerm t2 v)) EL]
      [.and (.lt t1 sTerm) (.and (.eq t2 (.add t1 .one)) (savReflEdge E aTerm u v))] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x1 := savIdx aTerm t1 u
  let x2 := savIdx aTerm t2 v
  let cell := savIdx AL x1 x2
  let Pdef : BndParamPred b0 :=
    { atTerm := fun it => .iff (.mem it EL) (savLayEdgePsi E aTerm sTerm it)
      shape := fun hf hit => sameArithShapeEnv_iff ⟨rfl, hit⟩ (savLayEdgePsi_shape E aTerm sTerm hf hit) }
  have hx1_lt : V0ExtProof [.lt t1 qTerm, .lt u aTerm] [.lt x1 AL] := v0_pair_lt t1 u qTerm aTerm
  have hx2_lt : V0ExtProof [.lt t2 qTerm, .lt v aTerm] [.lt x2 AL] := v0_pair_lt t2 v qTerm aTerm
  have hcell_lt : V0ExtProof [.lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm]
      [.lt cell (.mul AL AL)] :=
    v0CutW (.lt x1 AL) hx1_lt (by v0m)
      (v0CutW (.lt x2 AL) hx2_lt (by v0m) (v0WL (v0_pair_lt x1 x2 AL AL) (by v0m)))
  have hInst : V0ExtProof [savDefEL E EL idxVar aTerm sTerm,
      .lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm, .mem cell EL]
      [savLayEdgePsi E aTerm sTerm cell] :=
    bAllL_p idxVar hidx (.mul AL AL) cell Pdef (v0W hcell_lt (by v0m) (by v0m))
      (v0IffMP (.mem cell EL) (savLayEdgePsi E aTerm sTerm cell)
        (v0Hyp (Pdef.atTerm cell)) (v0Hyp (.mem cell EL)))
  let bCell := max b0 cell.maxVar
  let t1v := bCell + 1; let uv := t1v + 1; let vv := uv + 1
  have ha_bC : aTerm.maxVar ≤ bCell :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hAL_bC : AL.maxVar ≤ bCell := by
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let Pt1 : BndParamPred bCell :=
    { atTerm := fun tt =>
        let uy := max bCell tt.maxVar + 1; let vy := uy + 1
        .bEx uy aTerm (.bEx vy aTerm
          (.and (.eq cell (savIdx AL (savIdx aTerm tt (.var uy))
              (savIdx aTerm (.add tt .one) (.var vy))))
            (savReflEdge E aTerm (.var uy) (.var vy))))
      shape := fun {_ _ _ tt1 tt2} hf htt => by
        let u1 := max bCell tt1.maxVar + 1; let v1 := u1 + 1
        let u2 := max bCell tt2.maxVar + 1; let v2 := u2 + 1
        exact shape_bEx_fresh bCell u1 u2 (by dsimp only [u1]; omega) (by dsimp only [u2]; omega)
          aTerm aTerm _ _ hf (evalSub_term_of_le aTerm ha_bC hf) fun su hf1 huy =>
            shape_bEx_fresh bCell v1 v2 (by dsimp only [v1, u1]; omega) (by dsimp only [v2, u2]; omega)
              aTerm aTerm _ _ hf1 (evalSub_term_of_le aTerm ha_bC hf1) fun sv hf2 hvy => by
                have ha2 := evalSub_term_of_le aTerm ha_bC hf2
                have hAL2 := evalSub_term_of_le AL hAL_bC hf2
                have hc2 := evalSub_term_of_le cell (Nat.le_max_right _ _) hf2
                have htt2 := evalSub_lift_upd v1 v2 sv
                  (evalSub_lift_upd u1 u2 su htt (by dsimp only [u1]; omega) (by dsimp only [u2]; omega))
                  (by dsimp only [v1, u1]; omega) (by dsimp only [v2, u2]; omega)
                have huy2 := evalSub_lift_upd v1 v2 sv huy (by dsimp only [v1, NumTerm.maxVar]; omega)
                  (by dsimp only [v2, NumTerm.maxVar]; omega)
                exact ⟨fun ρ L hC => by
                    have e1 := hc2 ρ L hC; have e2 := htt2 ρ L hC; have e3 := huy2 ρ L hC
                    have e4 := hvy ρ L hC; have e5 := ha2 ρ L hC; have e6 := hAL2 ρ L hC
                    dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
                    rw [e1, e2, e3, e4, e5, e6],
                  savReflEdge_shape E ha2 huy2 hvy⟩ }
  have hPt1_eq : Pt1.atTerm (.var t1v) =
      .bEx uv aTerm (.bEx vv aTerm
        (.and (.eq cell (savIdx AL (savIdx aTerm (.var t1v) (.var uv))
            (savIdx aTerm (.add (.var t1v) .one) (.var vv))))
          (savReflEdge E aTerm (.var uv) (.var vv)))) := by
    have huv_eq : max bCell (NumTerm.var t1v).maxVar + 1 = uv := by
      dsimp only [uv, t1v, NumTerm.maxVar]; omega
    dsimp only [Pt1]; rw [huv_eq]
  refine v0CutW _ hInst (by v0m) ?_
  change V0ExtProof (.bEx t1v sTerm _ :: _) _
  rw [← hPt1_eq]
  refine bExL_p t1v (by dsimp only [t1v]; omega) sTerm Pt1 (max bCell idxVar + 2) fun zt _ => ?_
  let bZ1 := max bCell zt
  let uz1 := max bCell (NumTerm.var zt).maxVar + 1
  let Pu : BndParamPred bZ1 :=
    { atTerm := fun ut =>
        let vy := max bZ1 ut.maxVar + 1
        .bEx vy aTerm
          (.and (.eq cell (savIdx AL (savIdx aTerm (.var zt) ut)
              (savIdx aTerm (.add (.var zt) .one) (.var vy))))
            (savReflEdge E aTerm ut (.var vy)))
      shape := fun {_ _ _ ut1 ut2} hf hut => by
        let v1 := max bZ1 ut1.maxVar + 1; let v2 := max bZ1 ut2.maxVar + 1
        exact shape_bEx_fresh bZ1 v1 v2 (by dsimp only [v1]; omega) (by dsimp only [v2]; omega)
          aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_trans ha_bC (Nat.le_max_left _ _)) hf)
          fun sv hf1 hvy => by
            have ha1 := evalSub_term_of_le aTerm (Nat.le_trans ha_bC (Nat.le_max_left _ _)) hf1
            have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_bC (Nat.le_max_left _ _)) hf1
            have hc1 := evalSub_term_of_le cell
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf1
            have hzt1 := evalSub_term_of_le (.var zt)
              (by dsimp only [NumTerm.maxVar, bZ1]; exact Nat.le_max_right _ _) hf1
            have hut1 := evalSub_lift_upd v1 v2 sv hut (by dsimp only [v1]; omega)
              (by dsimp only [v2]; omega)
            exact ⟨fun ρ L hC => by
                have e1 := hc1 ρ L hC; have e2 := hzt1 ρ L hC; have e3 := hut1 ρ L hC
                have e4 := hvy ρ L hC; have e5 := ha1 ρ L hC; have e6 := hAL1 ρ L hC
                dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
                rw [e1, e2, e3, e4, e5, e6],
              savReflEdge_shape E ha1 hut1 hvy⟩ }
  have hPu_eq : Pt1.atTerm (.var zt) = .bEx uz1 aTerm (Pu.atTerm (.var uz1)) := by
    have hv_eq : max bZ1 (NumTerm.var uz1).maxVar + 1 = uz1 + 1 := by
      dsimp only [uz1, bZ1, NumTerm.maxVar]; omega
    dsimp only [Pt1, Pu]; rw [hv_eq]
  rw [hPu_eq]
  refine v0SwapL _ _ (bExL_p uz1 (by dsimp only [uz1, bZ1, NumTerm.maxVar]; omega) aTerm Pu
    (zt + 2) fun zu _ => ?_)
  let bZ2 := max bZ1 zu
  let vz1 := max bZ1 (NumTerm.var zu).maxVar + 1
  let Pv : BndParamPred bZ2 :=
    { atTerm := fun vt =>
        .and (.eq cell (savIdx AL (savIdx aTerm (.var zt) (.var zu))
            (savIdx aTerm (.add (.var zt) .one) vt)))
          (savReflEdge E aTerm (.var zu) vt)
      shape := fun hf hvt => by
        have ha1 := evalSub_term_of_le aTerm
          (Nat.le_trans ha_bC (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hAL1 := evalSub_term_of_le AL
          (Nat.le_trans hAL_bC (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hc1 := evalSub_term_of_le cell
          (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hzt1 := evalSub_term_of_le (.var zt)
          (Nat.le_trans (by dsimp only [NumTerm.maxVar, bZ1]; exact Nat.le_max_right _ _)
            (Nat.le_max_left _ _)) hf
        have hzu1 := evalSub_term_of_le (.var zu)
          (by dsimp only [NumTerm.maxVar, bZ2]; exact Nat.le_max_right _ _) hf
        exact ⟨fun ρ L hC => by
            have e1 := hc1 ρ L hC; have e2 := hzt1 ρ L hC; have e3 := hzu1 ρ L hC
            have e4 := hvt ρ L hC; have e5 := ha1 ρ L hC; have e6 := hAL1 ρ L hC
            dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
            rw [e1, e2, e3, e4, e5, e6],
          savReflEdge_shape E ha1 hzu1 hvt⟩ }
  refine v0SwapL _ _ (bExL_p vz1 (by dsimp only [vz1, bZ2, NumTerm.maxVar]; omega) aTerm Pv
    (zu + 2) fun zv _ => ?_)
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  let zt1 := NumTerm.add (.var zt) .one
  let y1 := savIdx aTerm (.var zt) (.var zu)
  let y2 := savIdx aTerm zt1 (.var zv)
  have hzt_q : V0ExtProof [.lt (.var zt) sTerm] [.lt (.var zt) qTerm] :=
    v0Arith1 (.lt (.var zt) sTerm) (.lt (.var zt) qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have hzt1_q : V0ExtProof [.lt (.var zt) sTerm] [.lt zt1 qTerm] :=
    v0Arith1 (.lt (.var zt) sTerm) (.lt zt1 qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [zt1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  refine v0CutW _ hx1_lt (by v0m) (v0CutW _ hx2_lt (by v0m) ?_)
  refine v0CutW _ hzt_q (by v0m) (v0CutW _ hzt1_q (by v0m) ?_)
  refine v0CutW (.lt y1 AL) (v0_pair_lt (.var zt) (.var zu) qTerm aTerm) (by v0m) ?_
  refine v0CutW (.lt y2 AL) (v0_pair_lt zt1 (.var zv) qTerm aTerm) (by v0m) ?_
  refine v0CutW _ (v0_pair_inj x1 x2 y1 y2 AL) (by v0m) (v0AndL _ _ ?_)
  refine v0CutW _ (v0_pair_inj t1 u (.var zt) (.var zu) aTerm) (by v0m) (v0AndL _ _ ?_)
  refine v0CutW _ (v0_pair_inj t2 v zt1 (.var zv) aTerm) (by v0m) (v0AndL _ _ ?_)
  refine .andR _ _
    (v0Arith2 (.eq t1 (.var zt)) (.lt (.var zt) sTerm) (.lt t1 sTerm) rfl rfl rfl
      (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m))
    (.andR _ _
      (v0Arith2 (.eq t1 (.var zt)) (.eq t2 zt1) (.eq t2 (.add t1 .one)) rfl rfl rfl
        (fun ρ L h1 h2 => by dsimp only [zt1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)) ?_)
  have heqU : V0ExtProof [.eq u (.var zu)] [.eq (.var zu) u] :=
    v0Arith1 (.eq u (.var zu)) (.eq (.var zu) u) rfl rfl
      fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have heqV : V0ExtProof [.eq v (.var zv)] [.eq (.var zv) v] :=
    v0Arith1 (.eq v (.var zv)) (.eq (.var zv) v) rfl rfl
      fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  exact v0CutW _ heqU (by v0m) (v0CutW _ heqV (by v0m)
    (v0CutW _ (savReflEdge_eqL E aTerm (.var zu) u (.var zv)) (by v0m)
      (v0WL (savReflEdge_eqR E aTerm u (.var zv) v) (by v0m))))

private def savLayEdge_bwd (E EL idxVar : Nat) (aTerm sTerm t1 u t2 v : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    V0ExtProof [savDefEL E EL idxVar aTerm sTerm,
      .lt t1 sTerm, .lt u aTerm, .lt v aTerm, .eq t2 (.add t1 .one), savReflEdge E aTerm u v]
      [.mem (savIdx AL (savIdx aTerm t1 u) (savIdx aTerm t2 v)) EL] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x1 := savIdx aTerm t1 u
  let x2 := savIdx aTerm t2 v
  let cell := savIdx AL x1 x2
  let Pdef : BndParamPred b0 :=
    { atTerm := fun it => .iff (.mem it EL) (savLayEdgePsi E aTerm sTerm it)
      shape := fun hf hit => sameArithShapeEnv_iff ⟨rfl, hit⟩ (savLayEdgePsi_shape E aTerm sTerm hf hit) }
  have ht1_q : V0ExtProof [.lt t1 sTerm] [.lt t1 qTerm] :=
    v0Arith1 (.lt t1 sTerm) (.lt t1 qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have ht2_q : V0ExtProof [.lt t1 sTerm, .eq t2 (.add t1 .one)] [.lt t2 qTerm] :=
    v0Arith2 (.lt t1 sTerm) (.eq t2 (.add t1 .one)) (.lt t2 qTerm) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
  have hcell_lt : V0ExtProof [.lt t1 sTerm, .lt u aTerm, .lt v aTerm, .eq t2 (.add t1 .one)]
      [.lt cell (.mul AL AL)] :=
    v0CutW _ ht1_q (by v0m) (v0CutW _ ht2_q (by v0m)
      (v0CutW (.lt x1 AL) (v0_pair_lt t1 u qTerm aTerm) (by v0m)
        (v0CutW (.lt x2 AL) (v0_pair_lt t2 v qTerm aTerm) (by v0m)
          (v0WL (v0_pair_lt x1 x2 AL AL) (by v0m)))))
  let bCell := max b0 cell.maxVar
  let t1v := bCell + 1; let uv := t1v + 1; let vv := uv + 1
  let bT := max bCell t1.maxVar
  let bTU := max bT u.maxVar
  let u1 := bT + 1; let v1 := bTU + 1
  have ha_bC : aTerm.maxVar ≤ bCell :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hAL_bC : AL.maxVar ≤ bCell := by
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let Pt1 : BndParamPred bCell :=
    { atTerm := fun tt =>
        let uy := max bCell tt.maxVar + 1; let vy := uy + 1
        .bEx uy aTerm (.bEx vy aTerm
          (.and (.eq cell (savIdx AL (savIdx aTerm tt (.var uy))
              (savIdx aTerm (.add tt .one) (.var vy))))
            (savReflEdge E aTerm (.var uy) (.var vy))))
      shape := fun {_ _ _ tt1 tt2} hf htt => by
        let u_1 := max bCell tt1.maxVar + 1; let v_1 := u_1 + 1
        let u_2 := max bCell tt2.maxVar + 1; let v_2 := u_2 + 1
        exact shape_bEx_fresh bCell u_1 u_2 (by dsimp only [u_1]; omega) (by dsimp only [u_2]; omega)
          aTerm aTerm _ _ hf (evalSub_term_of_le aTerm ha_bC hf) fun su hf1 huy =>
            shape_bEx_fresh bCell v_1 v_2 (by dsimp only [v_1, u_1]; omega) (by dsimp only [v_2, u_2]; omega)
              aTerm aTerm _ _ hf1 (evalSub_term_of_le aTerm ha_bC hf1) fun sv hf2 hvy => by
                have ha2 := evalSub_term_of_le aTerm ha_bC hf2
                have hAL2 := evalSub_term_of_le AL hAL_bC hf2
                have hc2 := evalSub_term_of_le cell (Nat.le_max_right _ _) hf2
                have htt2 := evalSub_lift_upd v_1 v_2 sv
                  (evalSub_lift_upd u_1 u_2 su htt (by dsimp only [u_1]; omega) (by dsimp only [u_2]; omega))
                  (by dsimp only [v_1, u_1]; omega) (by dsimp only [v_2, u_2]; omega)
                have huy2 := evalSub_lift_upd v_1 v_2 sv huy (by dsimp only [v_1, NumTerm.maxVar]; omega)
                  (by dsimp only [v_2, NumTerm.maxVar]; omega)
                exact ⟨fun ρ L hC => by
                    have e1 := hc2 ρ L hC; have e2 := htt2 ρ L hC; have e3 := huy2 ρ L hC
                    have e4 := hvy ρ L hC; have e5 := ha2 ρ L hC; have e6 := hAL2 ρ L hC
                    dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
                    rw [e1, e2, e3, e4, e5, e6],
                  savReflEdge_shape E ha2 huy2 hvy⟩ }
  let Pu : BndParamPred bT :=
    { atTerm := fun ut =>
        let vy := max bT ut.maxVar + 1
        .bEx vy aTerm
          (.and (.eq cell (savIdx AL (savIdx aTerm t1 ut)
              (savIdx aTerm (.add t1 .one) (.var vy))))
            (savReflEdge E aTerm ut (.var vy)))
      shape := fun {_ _ _ ut1 ut2} hf hut => by
        let v_1 := max bT ut1.maxVar + 1; let v_2 := max bT ut2.maxVar + 1
        exact shape_bEx_fresh bT v_1 v_2 (by dsimp only [v_1]; omega) (by dsimp only [v_2]; omega)
          aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_trans ha_bC (Nat.le_max_left _ _)) hf)
          fun sv hf1 hvy => by
            have ha1 := evalSub_term_of_le aTerm (Nat.le_trans ha_bC (Nat.le_max_left _ _)) hf1
            have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_bC (Nat.le_max_left _ _)) hf1
            have hc1 := evalSub_term_of_le cell
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf1
            have ht1_1 := evalSub_term_of_le t1 (Nat.le_max_right _ _) hf1
            have hut1 := evalSub_lift_upd v_1 v_2 sv hut (by dsimp only [v_1]; omega)
              (by dsimp only [v_2]; omega)
            exact ⟨fun ρ L hC => by
                have e1 := hc1 ρ L hC; have e2 := ht1_1 ρ L hC; have e3 := hut1 ρ L hC
                have e4 := hvy ρ L hC; have e5 := ha1 ρ L hC; have e6 := hAL1 ρ L hC
                dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
                rw [e1, e2, e3, e4, e5, e6],
              savReflEdge_shape E ha1 hut1 hvy⟩ }
  let Pv : BndParamPred bTU :=
    { atTerm := fun vt =>
        .and (.eq cell (savIdx AL (savIdx aTerm t1 u) (savIdx aTerm (.add t1 .one) vt)))
          (savReflEdge E aTerm u vt)
      shape := fun hf hvt => by
        have ha1 := evalSub_term_of_le aTerm
          (Nat.le_trans ha_bC (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hAL1 := evalSub_term_of_le AL
          (Nat.le_trans hAL_bC (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hc1 := evalSub_term_of_le cell
          (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have ht1_1 := evalSub_term_of_le t1
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf
        have hu1_1 := evalSub_term_of_le u (Nat.le_max_right _ _) hf
        exact ⟨fun ρ L hC => by
            have e1 := hc1 ρ L hC; have e2 := ht1_1 ρ L hC; have e3 := hu1_1 ρ L hC
            have e4 := hvt ρ L hC; have e5 := ha1 ρ L hC; have e6 := hAL1 ρ L hC
            dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
            rw [e1, e2, e3, e4, e5, e6],
          savReflEdge_shape E ha1 hu1_1 hvt⟩ }
  have hPt1_eq : Pt1.atTerm (.var t1v) =
      .bEx uv aTerm (.bEx vv aTerm
        (.and (.eq cell (savIdx AL (savIdx aTerm (.var t1v) (.var uv))
            (savIdx aTerm (.add (.var t1v) .one) (.var vv))))
          (savReflEdge E aTerm (.var uv) (.var vv)))) := by
    have huv_eq : max bCell (NumTerm.var t1v).maxVar + 1 = uv := by
      dsimp only [uv, t1v, NumTerm.maxVar]; omega
    dsimp only [Pt1]; rw [huv_eq]
  have hPu_eq : Pt1.atTerm t1 = .bEx u1 aTerm (Pu.atTerm (.var u1)) := by
    have hv_eq : max bT (NumTerm.var u1).maxVar + 1 = u1 + 1 := by
      dsimp only [u1, NumTerm.maxVar]; omega
    dsimp only [Pt1, Pu, u1]; rw [hv_eq]
  have hPsi : V0ExtProof [.lt t1 sTerm, .lt u aTerm, .lt v aTerm,
      .eq t2 (.add t1 .one), savReflEdge E aTerm u v] [savLayEdgePsi E aTerm sTerm cell] := by
    change V0ExtProof _ [.bEx t1v sTerm _]
    rw [← hPt1_eq]
    refine bExR_p t1v (by dsimp only [t1v]; omega) sTerm t1 Pt1 (v0Hyp (.lt t1 sTerm)) ?_
    rw [hPu_eq]
    refine bExR_p u1 (by dsimp only [u1]; omega) aTerm u Pu (v0Hyp (.lt u aTerm)) ?_
    exact bExR_p v1 (by dsimp only [v1]; omega) aTerm v Pv (v0Hyp (.lt v aTerm))
      (.andR _ _
        (v0Arith1 (.eq t2 (.add t1 .one))
          (.eq cell (savIdx AL (savIdx aTerm t1 u) (savIdx aTerm (.add t1 .one) v))) rfl rfl
          fun ρ L h1 => by
            dsimp only [cell, x1, x2, savIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0Hyp (savReflEdge E aTerm u v)))
  exact bAllL_p idxVar hidx (.mul AL AL) cell Pdef (v0W hcell_lt (by v0m) (by v0m))
    (v0IffMPR _ _ (v0Hyp (Pdef.atTerm cell)) (v0W hPsi (by v0m) (by v0m)))

/-- Base-layer characterization for `M(pTerm, (t1, u), (t2, v))` (`sTerm + 1 ≤ pTerm < 2 * (sTerm + 1)`):
holds iff `(t1 = t2 ∧ u = v)` or `(t1 < sTerm ∧ t2 = t1 + 1 ∧ savReflEdge E aTerm u v)`. -/
def savMP_base (E EL M idxVar : Nat) (aTerm sTerm pTerm t1 u t2 v : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [matPowForm EL M AL qTerm, savDefEL E EL idxVar aTerm sTerm,
      .lt pTerm twoQ, .le qTerm pTerm,
      .lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm]
      [SigmaB0Form.iff (savCell M aTerm sTerm pTerm t1 u t2 v)
        (.or (.and (.eq t1 t2) (.eq u v))
          (.and (.lt t1 sTerm) (.and (.eq t2 (.add t1 .one)) (savReflEdge E aTerm u v))))] := by
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x1 := savIdx aTerm t1 u
  let x2 := savIdx aTerm t2 v
  refine v0CutW (.lt x1 AL) (v0_pair_lt t1 u qTerm aTerm) (by v0m) ?_
  refine v0CutW (.lt x2 AL) (v0_pair_lt t2 v qTerm aTerm) (by v0m) ?_
  refine v0CutW _ (v0_matPow_base EL M AL qTerm pTerm x1 x2) (by v0m) ?_
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 (.or (.eq x1 x2) (.mem (savIdx AL x1 x2) EL))
      (v0IffMP (savCell M aTerm sTerm pTerm t1 u t2 v)
        (.or (.eq x1 x2) (.mem (savIdx AL x1 x2) EL)) (v0Hyp _) (v0Hyp _))
      (.orL _ _
        (.orR₁ _ _ (v0WL (v0_pair_inj t1 u t2 v aTerm) (by v0m)))
        (.orR₂ _ _ (v0WL (savLayEdge_fwd E EL idxVar aTerm sTerm t1 u t2 v hidx) (by v0m))))
  · refine v0Cut1 (.or (.eq x1 x2) (.mem (savIdx AL x1 x2) EL))
      (.orL _ _
        (v0AndL _ _ (.orR₁ _ _ (v0Arith2 (.eq t1 t2) (.eq u v) (.eq x1 x2) rfl rfl rfl
          fun ρ L h1 h2 => by
            dsimp only [x1, x2, savIdx, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])))
        (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
          (.orR₂ _ _ (v0WL (savLayEdge_bwd E EL idxVar aTerm sTerm t1 u t2 v hidx) (by v0m)))))))
      (v0IffMPR (savCell M aTerm sTerm pTerm t1 u t2 v)
        (.or (.eq x1 x2) (.mem (savIdx AL x1 x2) EL)) (v0Hyp _) (v0Hyp _))

/-- Eliminates an internal-layer entry `savCell M aTerm sTerm pTerm t1 u t2 v` (`0 < pTerm < sTerm + 1`)
into a fresh midpoint pair `(tm, zw)` (`tm < sTerm + 1`, `zw < aTerm`) at child layer `2 * pTerm`. -/
def savMP_step_elim {Γ Δ : List SigmaB0Form} (EL M : Nat)
    (aTerm sTerm pTerm t1 u t2 v : NumTerm) (bnd : Nat)
    (hMPIn : matPowForm EL M (pathLenTerm aTerm sTerm) (.add sTerm .one) ∈ Γ)
    (hpTwoQ : V0ExtProof Γ (.lt pTerm (.add (.add sTerm .one) (.add sTerm .one)) :: Δ))
    (hpPos : V0ExtProof Γ (.lt .zero pTerm :: Δ))
    (hpLtQ : V0ExtProof Γ (.lt pTerm (.add sTerm .one) :: Δ))
    (ht1 : V0ExtProof Γ (.lt t1 (.add sTerm .one) :: Δ))
    (hu : V0ExtProof Γ (.lt u aTerm :: Δ))
    (ht2 : V0ExtProof Γ (.lt t2 (.add sTerm .one) :: Δ))
    (hv : V0ExtProof Γ (.lt v aTerm :: Δ))
    (hCell : V0ExtProof Γ (savCell M aTerm sTerm pTerm t1 u t2 v :: Δ))
    (hBody : ∀ tm zw : Nat, bnd < tm → tm < zw →
      V0ExtProof (.lt (.var tm) (.add sTerm .one) :: .lt (.var zw) aTerm ::
        savCell M aTerm sTerm (.add pTerm pTerm) t1 u (.var tm) (.var zw) ::
        savCell M aTerm sTerm (.add pTerm pTerm) (.var tm) (.var zw) t2 v :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  let twoP := NumTerm.add pTerm pTerm
  let x1 := savIdx aTerm t1 u
  let x2 := savIdx aTerm t2 v
  let bMax := max (max AL.maxVar qTerm.maxVar) (max pTerm.maxVar (max x1.maxVar x2.maxVar))
  let wVar := bMax + 1
  let Pw : BndParamPred bMax :=
    { atTerm := fun wt =>
        .and (.mem (matPowIdx AL twoP x1 wt) M) (.mem (matPowIdx AL twoP wt x2) M)
      shape := fun hf hwt => by
        have hAL1 := evalSub_term_of_le AL
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf
        have hp1 := evalSub_term_of_le pTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
        have hx1_1 := evalSub_term_of_le x1
          (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf
        have hx2_1 := evalSub_term_of_le x2
          (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf
        exact ⟨⟨rfl, fun ρ L hC => by
            have e1 := hp1 ρ L hC; have e2 := hAL1 ρ L hC
            have e3 := hx1_1 ρ L hC; have e4 := hwt ρ L hC
            dsimp only [matPowIdx, twoP, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
            rw [e1, e2, e3, e4]⟩,
          ⟨rfl, fun ρ L hC => by
            have e1 := hp1 ρ L hC; have e2 := hAL1 ρ L hC
            have e3 := hwt ρ L hC; have e4 := hx2_1 ρ L hC
            dsimp only [matPowIdx, twoP, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
            rw [e1, e2, e3, e4]⟩⟩ }
  refine .cut (.lt pTerm twoQ) hpTwoQ
    (.cut (.lt .zero pTerm) (v0W hpPos (by v0m) (by v0m))
      (.cut (.lt pTerm qTerm) (v0W hpLtQ (by v0m) (by v0m))
        (.cut (.lt t1 qTerm) (v0W ht1 (by v0m) (by v0m))
          (.cut (.lt u aTerm) (v0W hu (by v0m) (by v0m))
            (.cut (.lt t2 qTerm) (v0W ht2 (by v0m) (by v0m))
              (.cut (.lt v aTerm) (v0W hv (by v0m) (by v0m))
                (.cut (savCell M aTerm sTerm pTerm t1 u t2 v) (v0W hCell (by v0m) (by v0m)) ?_)))))))
  refine v0CutW (.lt x1 AL) (v0_pair_lt t1 u qTerm aTerm) (by v0m) ?_
  refine v0CutW (.lt x2 AL) (v0_pair_lt t2 v qTerm aTerm) (by v0m) ?_
  refine v0CutW _ (v0_matPow_step EL M AL qTerm pTerm x1 x2) (by v0m) ?_
  refine v0Cut1 (.bEx wVar AL (Pw.atTerm (.var wVar)))
    (v0IffMP (savCell M aTerm sTerm pTerm t1 u t2 v)
      (.bEx wVar AL (Pw.atTerm (.var wVar))) (v0Hyp _) (v0Hyp _)) ?_
  refine bExL_p wVar (by dsimp only [wVar]; omega) AL Pw (max bnd bMax + 2) fun y _ => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  exact savPairDecodeElim (.var y) qTerm aTerm (y + 2) (v0Hyp (.lt (.var y) AL)) fun tm zw _ _ => by
    have hL1 : V0ExtProof [.eq (.var y) (savIdx aTerm (.var tm) (.var zw)),
        .mem (matPowIdx AL twoP x1 (.var y)) M]
        [savCell M aTerm sTerm twoP t1 u (.var tm) (.var zw)] :=
      v0Cut1 (.eq (matPowIdx AL twoP x1 (.var y))
          (matPowIdx AL twoP x1 (savIdx aTerm (.var tm) (.var zw))))
        (v0Arith1 (.eq (.var y) (savIdx aTerm (.var tm) (.var zw)))
          (.eq (matPowIdx AL twoP x1 (.var y))
            (matPowIdx AL twoP x1 (savIdx aTerm (.var tm) (.var zw)))) rfl rfl
          fun ρ L h1 => by dsimp only [matPowIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0WL (v0MemEq _ _ M) (by v0m))
    have hL2 : V0ExtProof [.eq (.var y) (savIdx aTerm (.var tm) (.var zw)),
        .mem (matPowIdx AL twoP (.var y) x2) M]
        [savCell M aTerm sTerm twoP (.var tm) (.var zw) t2 v] :=
      v0Cut1 (.eq (matPowIdx AL twoP (.var y) x2)
          (matPowIdx AL twoP (savIdx aTerm (.var tm) (.var zw)) x2))
        (v0Arith1 (.eq (.var y) (savIdx aTerm (.var tm) (.var zw)))
          (.eq (matPowIdx AL twoP (.var y) x2)
            (matPowIdx AL twoP (savIdx aTerm (.var tm) (.var zw)) x2)) rfl rfl
          fun ρ L h1 => by dsimp only [matPowIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0WL (v0MemEq _ _ M) (by v0m))
    exact v0CutW _ hL1 (by v0m) (v0CutW _ hL2 (by v0m)
      (v0WL (hBody tm zw (by omega) (by omega)) (by v0m)))

/-- Introduces an internal-layer entry `savCell M aTerm sTerm pTerm t1 u t2 v` (`0 < pTerm < sTerm + 1`)
from a midpoint pair `(tm, w)` at child layer `2 * pTerm`. -/
def savMP_step_intro (EL M : Nat) (aTerm sTerm pTerm t1 u t2 v tm w : NumTerm) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    let twoP := NumTerm.add pTerm pTerm
    V0ExtProof [matPowForm EL M AL qTerm, .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm,
      .lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm, .lt tm qTerm, .lt w aTerm,
      savCell M aTerm sTerm twoP t1 u tm w, savCell M aTerm sTerm twoP tm w t2 v]
      [savCell M aTerm sTerm pTerm t1 u t2 v] := by
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let twoP := NumTerm.add pTerm pTerm
  let x1 := savIdx aTerm t1 u
  let x2 := savIdx aTerm t2 v
  let xm := savIdx aTerm tm w
  let bMax := max (max AL.maxVar qTerm.maxVar) (max pTerm.maxVar (max x1.maxVar x2.maxVar))
  let wVar := bMax + 1
  let Pw : BndParamPred bMax :=
    { atTerm := fun wt =>
        .and (.mem (matPowIdx AL twoP x1 wt) M) (.mem (matPowIdx AL twoP wt x2) M)
      shape := fun hf hwt => by
        have hAL1 := evalSub_term_of_le AL
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf
        have hp1 := evalSub_term_of_le pTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
        have hx1_1 := evalSub_term_of_le x1
          (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf
        have hx2_1 := evalSub_term_of_le x2
          (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf
        exact ⟨⟨rfl, fun ρ L hC => by
            have e1 := hp1 ρ L hC; have e2 := hAL1 ρ L hC
            have e3 := hx1_1 ρ L hC; have e4 := hwt ρ L hC
            dsimp only [matPowIdx, twoP, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
            rw [e1, e2, e3, e4]⟩,
          ⟨rfl, fun ρ L hC => by
            have e1 := hp1 ρ L hC; have e2 := hAL1 ρ L hC
            have e3 := hwt ρ L hC; have e4 := hx2_1 ρ L hC
            dsimp only [matPowIdx, twoP, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
            rw [e1, e2, e3, e4]⟩⟩ }
  refine v0CutW (.lt x1 AL) (v0_pair_lt t1 u qTerm aTerm) (by v0m) ?_
  refine v0CutW (.lt x2 AL) (v0_pair_lt t2 v qTerm aTerm) (by v0m) ?_
  refine v0CutW (.lt xm AL) (v0_pair_lt tm w qTerm aTerm) (by v0m) ?_
  refine v0CutW _ (v0_matPow_step EL M AL qTerm pTerm x1 x2) (by v0m) ?_
  have hwit : V0ExtProof [.lt xm AL, savCell M aTerm sTerm twoP t1 u tm w,
      savCell M aTerm sTerm twoP tm w t2 v] [.bEx wVar AL (Pw.atTerm (.var wVar))] :=
    bExR_p wVar (by dsimp only [wVar]; omega) AL xm Pw (v0Hyp (.lt xm AL))
      (.andR _ _ (v0Hyp _) (v0Hyp _))
  exact v0CutW _ hwit (by v0m)
    (v0IffMPR (savCell M aTerm sTerm pTerm t1 u t2 v)
      (.bEx wVar AL (Pw.atTerm (.var wVar))) (v0Hyp _) (v0Hyp _))

end VNLToVNC2GraphCore

end PNP.VLVNLSecondOrder
