/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNLToVNC2Savitch

/-!
# Cook–Nguyen Ch. IX Upper Syntactic Inclusions (`VL ⊆ VNL ⊆ VNC² ⊆ V¹`)

This module establishes the upper chain of syntactic theory inclusions in the 7-tier Cook–Nguyen
(2010, Chapter IX, *Logical Foundations of Proof Complexity*) second-order bounded-arithmetic
lattice:

1. **`VL ⊆ VNL` (`vl_derives_path_in_vnl`, `vl_sub_vnl`):**
   Embeds deterministic totalized path tracing `PATH(E, P, a, s)` into directed reachability
   `CONN(E_L, R, (s + 1) * a, s)` over the time-layered functional DAG `E_L` whose edges advance
   `(t, u) → (t + 1, v)` iff `detEdgeForm E a u v`, proving by `Σ^B_0`-induction on `d ≤ s` that
   `R(d, (t, v)) → t ≤ d` and `R(d, (t, v)) ↔ R(t, (t, v))` for `t ≤ d`.
2. **`VNL ⊆ VNC²` (`vnc2_derives_conn`, `vnl_sub_vnc2`):**
   Embeds `CONN(E, R, a, s)` into Savitch repeated Boolean matrix squaring
   `MATPOW(E_L, M, (s + 1) * a, s + 1)` over the reflexive time-layered DAG `E_L`, proving by
   downward `Σ^B_0`-induction across heap scales `1 ≤ p < 2 * (s + 1)` that each layer `M(p, ·, ·)`
   satisfies span-bound, zero-step identity, and left/right single-step transition characterizations
   whenever `s + 1 ≤ p * C < 2 * (s + 1)` for a power of two `C`.
3. **`VNC² ⊆ V¹` (`v1_derives_matPow`, `vnc2_sub_v1`, `vnc2_to_v1Proof`):**
   Derives `MATPOW(E, Y, a, q)` inside `V¹` via a single bottom-up `Σ^B_1`-induction (`indSigmaB1`)
   over `k ≤ 2 * q`, filling heap layers `p ≥ 2 * q - k` from their already-computed child layer
   `2 * p`.

All definitions and proofs are computable and use only standard Lean axioms (0 sorry).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 0: Parametric `V⁰` Quantifier Combinators & `CONN` Extractors -/

private theorem mNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h
private theorem mCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'
private theorem mHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem mTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l :=
  .tail b h

local macro "v0step" : tactic => `(tactic| (first
  | rfl
  | exact mHead
  | assumption
  | refine mTail ?_))
local macro "v0lhs1" : tactic => `(tactic| first | exact mNil | refine mCons ?_ ?_)
local macro "v0lhs6" : tactic => `(tactic| (
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1))
local macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step))
local macro "v0m" : tactic => `(tactic| (
  v0lhs6; v0lhs6; v0lhs6; v0lhs6; v0lhs6
  all_goals (try intro _ _)
  v0step6; v0step6; v0step6; v0step6; v0step6))

private def v0Hyp {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hR : φ ∈ Δ := by v0m) (hL : φ ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0W (.ax φ) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hL)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hR)

private structure BndParamPred (base : Nat) where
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

private def bAllR_p {base : Nat} {Γ Δ : List SigmaB0Form} (x : Nat) (hx : base < x) (b : NumTerm)
    (P : BndParamPred base) (bnd : Nat)
    (hbody : ∀ z, bnd < z → V0ExtProof (.lt (.var z) b :: Γ) (P.atTerm (.var z) :: Δ)) :
    V0ExtProof Γ (.bAll x b (P.atTerm (.var x)) :: Δ) :=
  v0BAllIntroBnd x b (P.atTerm (.var x)) bnd (fun z => P.atTerm (.var z))
    (fun z _ => bndParam_subst P x hx (.var z)) hbody

private def bExL_p {base : Nat} {Γ Δ : List SigmaB0Form} (x : Nat) (hx : base < x) (b : NumTerm)
    (P : BndParamPred base) (bnd : Nat)
    (hbody : ∀ z, bnd < z → V0ExtProof (.lt (.var z) b :: P.atTerm (.var z) :: Γ) Δ) :
    V0ExtProof (.bEx x b (P.atTerm (.var x)) :: Γ) Δ :=
  v0BExElimBnd x b (P.atTerm (.var x)) bnd (fun z => P.atTerm (.var z))
    (fun z _ => bndParam_subst P x hx (.var z)) hbody

private def bAllL_p {base : Nat} {Γ Δ : List SigmaB0Form} (x : Nat) (hx : base < x) (b s : NumTerm)
    (P : BndParamPred base) (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hcont : V0ExtProof (P.atTerm s :: Γ) Δ) :
    V0ExtProof (.bAll x b (P.atTerm (.var x)) :: Γ) Δ :=
  v0BAllUse x b s (P.atTerm (.var x)) (P.atTerm s) (bndParam_subst P x hx s) hlt hcont

private def bExR_p {base : Nat} {Γ Δ : List SigmaB0Form} (x : Nat) (hx : base < x) (b s : NumTerm)
    (P : BndParamPred base) (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hwit : V0ExtProof Γ (P.atTerm s :: Δ)) :
    V0ExtProof Γ (.bEx x b (P.atTerm (.var x)) :: Δ) :=
  v0BExWit x b s (P.atTerm (.var x)) (P.atTerm s) (bndParam_subst P x hx s) hlt hwit

private theorem shape_bAll_fresh {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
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

private theorem shape_bEx_fresh {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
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

private theorem evalSub_term_of_le {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {base : Nat} (t : NumTerm) (ht : t.maxVar ≤ base)
    (hf : ∀ x ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
    evalSub s₁ ρ L t = evalSub s₂ ρ L t :=
  evalSub_congr_maxVar s₁ s₂ ρ L t fun y hy => hf y (Nat.le_trans hy ht) ρ L hC

private theorem evalSub_upd_lt {s : Nat → NumTerm} {y : Nat} (t : NumTerm) (ht : t.maxVar < y)
    (sy : NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv s y sy) ρ L t = evalSub s ρ L t :=
  evalSub_congr_maxVar _ _ ρ L t fun _ hz => by rw [updateEnv_ne _ _ (by omega)]

private theorem evalSub_lift_upd {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {t₁ t₂ : NumTerm} (y₁ y₂ : Nat) (sy : NumTerm)
    (h : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂)
    (ht₁ : t₁.maxVar < y₁) (ht₂ : t₂.maxVar < y₂) :
    ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ y₁ sy) ρ L t₁ = evalSub (updateEnv s₂ y₂ sy) ρ L t₂ :=
  fun ρ L hC => by rw [evalSub_upd_lt t₁ ht₁, evalSub_upd_lt t₂ ht₂]; exact h ρ L hC

/-- Eliminates Euclidean pair decoding `y < aTerm * bTerm` in `V⁰` into fresh `(zq, zr)` with
`zq < aTerm`, `zr < bTerm`, and `y = zq * bTerm + zr`. -/
def v0_pair_decode_elim {Γ Δ : List SigmaB0Form} (yTerm aTerm bTerm : NumTerm) (bnd : Nat)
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
  have hPq0 : Pq.atTerm (.var q0) = .bEx r0 bTerm (.eq yTerm (.add (.mul (.var q0) bTerm) (.var r0))) := by
    have hr_eq : max b0 (NumTerm.var q0).maxVar + 1 = r0 := by
      dsimp only [r0, q0, NumTerm.maxVar]; omega
    dsimp only [Pq]; rw [hr_eq]
  refine .cut (.lt yTerm (.mul aTerm bTerm)) hLt ?_
  refine v0CutW _ (v0_pair_decode yTerm aTerm bTerm) (by v0m) ?_
  change V0ExtProof (.bEx q0 aTerm _ :: _) Δ
  rw [← hPq0]
  refine bExL_p q0 (by dsimp only [q0]; omega) aTerm Pq (max bnd b0 + 2) fun zq hzq => ?_
  let bZq := max b0 zq
  let r1 := max b0 (NumTerm.var zq).maxVar + 1
  let Pr : BndParamPred bZq :=
    { atTerm := fun rt => .eq yTerm (.add (.mul (.var zq) bTerm) rt)
      shape := fun hf hrt ρ L hC => by
        have hy1 := evalSub_term_of_le yTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf ρ L hC
        have hb1 := evalSub_term_of_le bTerm
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
          hf ρ L hC
        have hzq1 := evalSub_term_of_le (.var zq)
          (by dsimp only [NumTerm.maxVar, bZq]; exact Nat.le_max_right _ _) hf ρ L hC
        have hr1 := hrt ρ L hC
        dsimp only [evalSub, NumTerm.evalLen] at hy1 hb1 hzq1 hr1 ⊢
        rw [hy1, hzq1, hb1, hr1] }
  exact v0SwapL _ _ (bExL_p r1 (by dsimp only [r1, bZq, NumTerm.maxVar]; omega) bTerm Pr
    (zq + 2) fun zr hzr => v0WL (hBody zq zr (by omega) (by omega)) (by v0m))

/-- Flat row-major pair index `q * bTerm + r`. -/
def layIdx (bTerm q r : NumTerm) : NumTerm :=
  .add (.mul q bTerm) r

/-- Base-step extractor for `connForm E Y aTerm sTerm`: `v < aTerm` entails `Y[v] ↔ v = 0`. -/
def v0_conn_base (E Y : Nat) (aTerm sTerm vTerm : NumTerm) :
    V0ExtProof [connForm E Y aTerm sTerm, .lt vTerm aTerm]
      [SigmaB0Form.iff (.mem vTerm Y) (.eq vTerm .zero)] := by
  dsimp only [connForm]
  let d := max aTerm.maxVar sTerm.maxVar + 1
  let v := d + 1
  let P : BndParamPred (max aTerm.maxVar sTerm.maxVar) :=
    { atTerm := fun vt => SigmaB0Form.iff (.mem vt Y) (.eq vt .zero)
      shape := fun _ hvt => sameArithShapeEnv_iff ⟨rfl, hvt⟩
        fun ρ L hC => by show evalSub _ ρ L _ = 0 ↔ evalSub _ ρ L _ = 0; rw [hvt ρ L hC] }
  refine v0AndL _ _ ?_
  refine v0WL (Γ := [.bAll v aTerm (P.atTerm (.var v)), .lt vTerm aTerm]) ?_ (by v0m)
  exact bAllL_p v (by dsimp only [v, d]; omega) aTerm vTerm P (v0Hyp (.lt vTerm aTerm))
    (v0Hyp (P.atTerm vTerm))

/-- Transition-step extractor for `connForm E Y aTerm sTerm` at arbitrary terms `(dTerm, vTerm)`. -/
def v0_conn_step (E Y : Nat) (aTerm sTerm dTerm vTerm : NumTerm) :
    let u := max (max aTerm.maxVar sTerm.maxVar) (max dTerm.maxVar vTerm.maxVar) + 1
    V0ExtProof [connForm E Y aTerm sTerm, .lt dTerm sTerm, .lt vTerm aTerm]
      [SigmaB0Form.iff (.mem (layIdx aTerm (.add dTerm .one) vTerm) Y)
        (.or (.mem (layIdx aTerm dTerm vTerm) Y)
          (.bEx u aTerm
            (.and (.mem (layIdx aTerm dTerm (.var u)) Y)
              (.mem (layIdx aTerm (.var u) vTerm) E))))] := by
  dsimp only [connForm]
  let base := max aTerm.maxVar sTerm.maxVar
  let d0 := base + 1; let v0 := d0 + 1; let u0 := v0 + 1
  let baseDV := max base dTerm.maxVar
  let mkStep (dt vt : NumTerm) : SigmaB0Form :=
    let u := max base (max dt.maxVar vt.maxVar) + 1
    SigmaB0Form.iff (.mem (layIdx aTerm (.add dt .one) vt) Y)
      (.or (.mem (layIdx aTerm dt vt) Y)
        (.bEx u aTerm
          (.and (.mem (layIdx aTerm dt (.var u)) Y)
            (.mem (layIdx aTerm (.var u) vt) E))))
  have hStepShape : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {dt₁ dt₂ vt₁ vt₂ : NumTerm},
      (∀ x ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L dt₁ = evalSub s₂ ρ L dt₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vt₁ = evalSub s₂ ρ L vt₂) →
      SameArithShapeEnv C s₁ s₂ (mkStep dt₁ vt₁) (mkStep dt₂ vt₂) := by
    intro C s₁ s₂ dt₁ dt₂ vt₁ vt₂ hf hdt hvt
    let u1 := max base (max dt₁.maxVar vt₁.maxVar) + 1
    let u2 := max base (max dt₂.maxVar vt₂.maxVar) + 1
    have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
      evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf
    dsimp only [mkStep]
    refine sameArithShapeEnv_iff
      ⟨rfl, fun ρ L hC => by
        show (evalSub s₁ ρ L dt₁ + 1) * evalSub s₁ ρ L aTerm + evalSub s₁ ρ L vt₁ =
          (evalSub s₂ ρ L dt₂ + 1) * evalSub s₂ ρ L aTerm + evalSub s₂ ρ L vt₂
        rw [hdt ρ L hC, ha ρ L hC, hvt ρ L hC]⟩
      ⟨⟨rfl, fun ρ L hC => by
          show evalSub s₁ ρ L dt₁ * evalSub s₁ ρ L aTerm + evalSub s₁ ρ L vt₁ =
            evalSub s₂ ρ L dt₂ * evalSub s₂ ρ L aTerm + evalSub s₂ ρ L vt₂
          rw [hdt ρ L hC, ha ρ L hC, hvt ρ L hC]⟩,
       shape_bEx_fresh base u1 u2 (by dsimp only [u1]; omega) (by dsimp only [u2]; omega)
         aTerm aTerm _ _ hf ha fun su hf1 hsu => by
           have ha1 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1
           have hdt1 := evalSub_lift_upd u1 u2 su hdt (by dsimp only [u1]; omega)
             (by dsimp only [u2]; omega)
           have hvt1 := evalSub_lift_upd u1 u2 su hvt (by dsimp only [u1]; omega)
             (by dsimp only [u2]; omega)
           exact ⟨⟨rfl, fun ρ L hC => by
               have e1 := hdt1 ρ L hC; have e2 := ha1 ρ L hC; have e3 := hsu ρ L hC
               dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢
               rw [e1, e2, e3]⟩,
             ⟨rfl, fun ρ L hC => by
               have e1 := hsu ρ L hC; have e2 := ha1 ρ L hC; have e3 := hvt1 ρ L hC
               dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢
               rw [e1, e2, e3]⟩⟩⟩
  let v1 := baseDV + 1
  have hu0_eq : max base (max (NumTerm.var d0).maxVar (NumTerm.var v0).maxVar) + 1 = u0 := by
    dsimp only [u0, v0, d0, NumTerm.maxVar]; omega
  let Pd : BndParamPred base :=
    { atTerm := fun dt =>
        let vy := max base dt.maxVar + 1
        .bAll vy aTerm (mkStep dt (.var vy))
      shape := fun {_ _ _ dt₁ dt₂} hf hdt => by
        let vy1 := max base dt₁.maxVar + 1
        let vy2 := max base dt₂.maxVar + 1
        exact shape_bAll_fresh base vy1 vy2 (by dsimp only [vy1]; omega)
          (by dsimp only [vy2]; omega) aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf)
          fun sy hf' hvt => hStepShape hf'
            (evalSub_lift_upd vy1 vy2 sy hdt (by dsimp only [vy1]; omega)
              (by dsimp only [vy2]; omega))
            hvt }
  let Pv : BndParamPred baseDV :=
    { atTerm := fun vt => mkStep dTerm vt
      shape := fun hf hvt => hStepShape
        (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
        (evalSub_term_of_le dTerm (Nat.le_max_right _ _) hf) hvt }
  have hd0_eq : Pd.atTerm (.var d0) =
      .bAll v0 aTerm
        (.iff (.mem (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) Y)
          (.or (.mem (.add (.mul (.var d0) aTerm) (.var v0)) Y)
            (.bEx u0 aTerm
              (.and (.mem (.add (.mul (.var d0) aTerm) (.var u0)) Y)
                (.mem (.add (.mul (.var u0) aTerm) (.var v0)) E))))) := by
    have hv0_eq : max base (NumTerm.var d0).maxVar + 1 = v0 := by
      dsimp only [v0, d0, NumTerm.maxVar]; omega
    dsimp only [Pd, mkStep, layIdx]; rw [hv0_eq, hu0_eq]
  refine v0AndL _ _ (v0SwapL _ _ ?_)
  rw [← hd0_eq]
  refine v0WL (Γ := [.bAll d0 sTerm (Pd.atTerm (.var d0)), .lt dTerm sTerm, .lt vTerm aTerm]) ?_ (by v0m)
  exact bAllL_p d0 (by dsimp only [d0]; omega) sTerm dTerm Pd (v0Hyp (.lt dTerm sTerm))
    (bAllL_p v1 (by dsimp only [v1]; omega) aTerm vTerm Pv (v0Hyp (.lt vTerm aTerm))
      (v0Hyp (Pv.atTerm vTerm)))

/-! ## Section 1: Syntactic Inclusion `VL ⊆ VNL` via Time-Layered Functional DAG -/

private def vlLayEdgePsi (E : Nat) (aTerm sTerm idxTerm : NumTerm) : SigmaB0Form :=
  let base := max (max aTerm.maxVar sTerm.maxVar) idxTerm.maxVar
  let t1 := base + 1; let u := t1 + 1; let v := u + 1
  let AL := pathLenTerm aTerm sTerm
  .bEx t1 sTerm (.bEx u aTerm (.bEx v aTerm
    (.and
      (.eq idxTerm (layIdx AL (layIdx aTerm (.var t1) (.var u))
        (layIdx aTerm (.add (.var t1) .one) (.var v))))
      (detEdgeForm E aTerm (.var u) (.var v)))))

private theorem vlLayEdgePsi_hasStrVar (E Z : Nat) (aTerm sTerm idxTerm : NumTerm)
    (hZE : Z ≠ E) (hZa : aTerm.hasStrVar Z = false)
    (hZs : sTerm.hasStrVar Z = false) (hZi : idxTerm.hasStrVar Z = false) :
    (vlLayEdgePsi E aTerm sTerm idxTerm).hasStrVar Z = false := by
  dsimp only [vlLayEdgePsi, pathLenTerm, layIdx, detEdgeForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZs, hZi, Ne.symm hZE]

private theorem vlLayEdgePsi_shape {C : List SigmaB0Form} (E : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {i₁ i₂ : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hi : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂) :
    SameArithShapeEnv C s₁ s₂ (vlLayEdgePsi E aTerm sTerm i₁) (vlLayEdgePsi E aTerm sTerm i₂) := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  have hAL_max : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let t1_1 := max b0 i₁.maxVar + 1; let u_1 := t1_1 + 1; let v_1 := u_1 + 1
  let t1_2 := max b0 i₂.maxVar + 1; let u_2 := t1_2 + 1; let v_2 := u_2 + 1
  dsimp only [vlLayEdgePsi]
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
  refine ⟨fun ρ L hC => ?_, sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha3 hu3 hv⟩
  have e1 := hi3 ρ L hC; have e2 := ht3 ρ L hC; have e3 := hu3 ρ L hC
  have e4 := hv ρ L hC; have e5 := ha3 ρ L hC; have e6 := hAL3 ρ L hC
  dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
  rw [e1, e2, e3, e4, e5, e6]

private abbrev vlDefEL (E EL idxVar : Nat) (aTerm sTerm : NumTerm) : SigmaB0Form :=
  let AL := pathLenTerm aTerm sTerm
  .bAll idxVar (.mul AL AL) (.iff (.mem (.var idxVar) EL) (vlLayEdgePsi E aTerm sTerm (.var idxVar)))

private def vlLayEdge_fwd (E EL idxVar : Nat) (aTerm sTerm t1 u t2 v : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [.mem (layIdx AL (layIdx aTerm t1 u) (layIdx aTerm t2 v)) EL,
      vlDefEL E EL idxVar aTerm sTerm, .lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm]
      [.and (.lt t1 sTerm) (.and (.eq t2 (.add t1 .one)) (detEdgeForm E aTerm u v))] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x1 := layIdx aTerm t1 u
  let x2 := layIdx aTerm t2 v
  let cell := layIdx AL x1 x2
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  have hx1_lt := v0_pair_lt t1 u qTerm aTerm
  have hx2_lt := v0_pair_lt t2 v qTerm aTerm
  have hcell_lt : V0ExtProof [.lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm]
      [.lt cell (.mul AL AL)] :=
    v0CutW (.lt x1 AL) hx1_lt (by v0m)
      (v0CutW (.lt x2 AL) hx2_lt (by v0m) (v0WL (v0_pair_lt x1 x2 AL AL) (by v0m)))
  let Pdef : BndParamPred b0 :=
    { atTerm := fun it => SigmaB0Form.iff (.mem it EL) (vlLayEdgePsi E aTerm sTerm it)
      shape := fun hf hi => sameArithShapeEnv_iff ⟨rfl, hi⟩ (vlLayEdgePsi_shape E aTerm sTerm hf hi) }
  have hInst : V0ExtProof [vlDefEL E EL idxVar aTerm sTerm, .mem cell EL,
      .lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm]
      [vlLayEdgePsi E aTerm sTerm cell] :=
    bAllL_p idxVar hidx (.mul AL AL) cell Pdef (v0W hcell_lt (by v0m) (by v0m))
      (v0IffMP _ _ (v0Hyp (Pdef.atTerm cell)) (v0Hyp (.mem cell EL)))
  let bCell := max b0 cell.maxVar
  have ha_bC : aTerm.maxVar ≤ bCell := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hAL_bC : AL.maxVar ≤ bCell := Nat.le_trans hAL_le (Nat.le_max_left _ _)
  let t1v := bCell + 1; let uv := t1v + 1; let vv := uv + 1
  let Pt1 : BndParamPred bCell :=
    { atTerm := fun tt =>
        let uy := max bCell tt.maxVar + 1; let vy := uy + 1
        .bEx uy aTerm (.bEx vy aTerm
          (.and (.eq cell (layIdx AL (layIdx aTerm tt (.var uy))
              (layIdx aTerm (.add tt .one) (.var vy))))
            (detEdgeForm E aTerm (.var uy) (.var vy))))
      shape := fun {_ _ _ tt1 tt2} hf htt => by
        let u1 := max bCell tt1.maxVar + 1; let v1 := u1 + 1
        let u2 := max bCell tt2.maxVar + 1; let v2 := u2 + 1
        exact shape_bEx_fresh bCell u1 u2 (by dsimp only [u1]; omega) (by dsimp only [u2]; omega)
          aTerm aTerm _ _ hf (evalSub_term_of_le aTerm ha_bC hf) fun su hf1 huy => by
            have htt1 := evalSub_lift_upd u1 u2 su htt (by dsimp only [u1]; omega)
              (by dsimp only [u2]; omega)
            exact shape_bEx_fresh bCell v1 v2 (by dsimp only [v1, u1]; omega)
              (by dsimp only [v2, u2]; omega) aTerm aTerm _ _ hf1
              (evalSub_term_of_le aTerm ha_bC hf1) fun sv hf2 hvy => by
                have ha2 := evalSub_term_of_le aTerm ha_bC hf2
                have hAL2 := evalSub_term_of_le AL hAL_bC hf2
                have hc2 := evalSub_term_of_le cell (Nat.le_max_right _ _) hf2
                have htt2 := evalSub_lift_upd v1 v2 sv htt1 (by dsimp only [v1, u1]; omega)
                  (by dsimp only [v2, u2]; omega)
                have huy2 := evalSub_lift_upd v1 v2 sv huy (by dsimp only [v1, NumTerm.maxVar]; omega)
                  (by dsimp only [v2, NumTerm.maxVar]; omega)
                exact ⟨fun ρ L hC => by
                    have e1 := hc2 ρ L hC; have e2 := htt2 ρ L hC; have e3 := huy2 ρ L hC
                    have e4 := hvy ρ L hC; have e5 := ha2 ρ L hC; have e6 := hAL2 ρ L hC
                    dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
                    rw [e1, e2, e3, e4, e5, e6],
                  sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha2 huy2 hvy⟩ }
  have hPt1_eq : Pt1.atTerm (.var t1v) =
      .bEx uv aTerm (.bEx vv aTerm
        (.and (.eq cell (layIdx AL (layIdx aTerm (.var t1v) (.var uv))
            (layIdx aTerm (.add (.var t1v) .one) (.var vv))))
          (detEdgeForm E aTerm (.var uv) (.var vv)))) := by
    have huv_eq : max bCell (NumTerm.var t1v).maxVar + 1 = uv := by
      dsimp only [uv, t1v, NumTerm.maxVar]; omega
    dsimp only [Pt1]; rw [huv_eq]
  refine v0CutW _ hInst (by v0m) ?_
  change V0ExtProof (.bEx t1v sTerm _ :: _) _
  rw [← hPt1_eq]
  refine bExL_p t1v (by dsimp only [t1v]; omega) sTerm Pt1 (max bCell idxVar + 2) fun zt hzt => ?_
  let bZ1 := max bCell zt
  let uz1 := max bCell (NumTerm.var zt).maxVar + 1
  let Pu : BndParamPred bZ1 :=
    { atTerm := fun ut =>
        let vy := max bZ1 ut.maxVar + 1
        .bEx vy aTerm
          (.and (.eq cell (layIdx AL (layIdx aTerm (.var zt) ut)
              (layIdx aTerm (.add (.var zt) .one) (.var vy))))
            (detEdgeForm E aTerm ut (.var vy)))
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
                dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
                rw [e1, e2, e3, e4, e5, e6],
              sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha1 hut1 hvy⟩ }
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
        .and (.eq cell (layIdx AL (layIdx aTerm (.var zt) (.var zu))
            (layIdx aTerm (.add (.var zt) .one) vt)))
          (detEdgeForm E aTerm (.var zu) vt)
      shape := fun hf hvt => by
        have ha1 := evalSub_term_of_le aTerm
          (Nat.le_trans ha_bC (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hAL1 := evalSub_term_of_le AL
          (Nat.le_trans hAL_bC (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hc1 := evalSub_term_of_le cell
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hzt1 := evalSub_term_of_le (.var zt)
          (Nat.le_trans (Nat.le_max_right bCell zt) (Nat.le_max_left bZ1 zu)) hf
        have hzu1 := evalSub_term_of_le (.var zu) (Nat.le_max_right bZ1 zu) hf
        exact ⟨fun ρ L hC => by
            have e1 := hc1 ρ L hC; have e2 := hzt1 ρ L hC; have e3 := hzu1 ρ L hC
            have e4 := hvt ρ L hC; have e5 := ha1 ρ L hC; have e6 := hAL1 ρ L hC
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
            rw [e1, e2, e3, e4, e5, e6],
          sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha1 hzu1 hvt⟩ }
  refine v0SwapL _ _ (bExL_p vz1 (by dsimp only [vz1, bZ2, NumTerm.maxVar]; omega) aTerm Pv
    (zu + 2) fun zv _ => ?_)
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  let y1 := layIdx aTerm (.var zt) (.var zu)
  let y2 := layIdx aTerm (.add (.var zt) .one) (.var zv)
  have hy2_lt : V0ExtProof [.lt (.var zt) sTerm, .lt (.var zv) aTerm] [.lt y2 AL] :=
    v0Cut1 (.lt (.add (.var zt) .one) qTerm)
      (v0Arith1 (.lt (.var zt) sTerm) (.lt (.add (.var zt) .one) qTerm) rfl rfl
        fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (v0WL (v0_pair_lt (.add (.var zt) .one) (.var zv) qTerm aTerm) (by v0m))
  exact v0CutW (.lt x2 AL) hx2_lt (by v0m)
    (v0CutW (.lt y2 AL) hy2_lt (by v0m)
      (v0CutW (.and (.eq x1 y1) (.eq x2 y2)) (v0_pair_inj x1 x2 y1 y2 AL) (by v0m)
        (v0AndL _ _
          (v0CutW (.and (.eq t1 (.var zt)) (.eq u (.var zu)))
            (v0_pair_inj t1 u (.var zt) (.var zu) aTerm) (by v0m)
            (v0AndL _ _
              (v0CutW (.and (.eq t2 (.add (.var zt) .one)) (.eq v (.var zv)))
                (v0_pair_inj t2 v (.add (.var zt) .one) (.var zv) aTerm) (by v0m)
                (v0AndL _ _
                  (.andR _ _
                    (v0Arith2 (.eq t1 (.var zt)) (.lt (.var zt) sTerm) (.lt t1 sTerm)
                      rfl rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                    (.andR _ _
                      (v0Arith2 (.eq t2 (.add (.var zt) .one)) (.eq t1 (.var zt))
                        (.eq t2 (.add t1 .one)) rfl rfl rfl fun ρ L h1 h2 => by
                          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                      (v0WL (v0ShapeEqCond [.eq u (.var zu), .eq v (.var zv)]
                        (fun φ hφ => by
                          rcases List.mem_cons.mp hφ with rfl | h2; · rfl
                          · rcases List.mem_singleton.mp h2 with rfl; rfl)
                        (detEdgeForm E aTerm (.var zu) (.var zv)) (detEdgeForm E aTerm u v)
                        (sameArithShapeEnv_detEdge E _ _ aTerm aTerm (.var zu) u (.var zv) v
                          (fun _ _ _ => rfl)
                          (fun ρ L hC => by
                            have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
                            dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢
                            exact h1.symm)
                          (fun ρ L hC => by
                            have h2 := of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self))
                            dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h2 ⊢
                            exact h2.symm))).1 (by v0m)))))))))))

private def vlLayEdge_bwd (E EL idxVar : Nat) (aTerm sTerm t1 u t2 v : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [vlDefEL E EL idxVar aTerm sTerm,
      .lt t1 sTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm,
      .eq t2 (.add t1 .one), detEdgeForm E aTerm u v]
      [.mem (layIdx AL (layIdx aTerm t1 u) (layIdx aTerm t2 v)) EL] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x1 := layIdx aTerm t1 u
  let x2 := layIdx aTerm t2 v
  let cell := layIdx AL x1 x2
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  have ht1_q : V0ExtProof [.lt t1 sTerm] [.lt t1 qTerm] :=
    v0Arith1 (.lt t1 sTerm) (.lt t1 qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have hcell_lt : V0ExtProof [.lt t1 sTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm]
      [.lt cell (.mul AL AL)] :=
    v0CutW _ ht1_q (by v0m)
      (v0CutW (.lt x1 AL) (v0_pair_lt t1 u qTerm aTerm) (by v0m)
        (v0CutW (.lt x2 AL) (v0_pair_lt t2 v qTerm aTerm) (by v0m)
          (v0WL (v0_pair_lt x1 x2 AL AL) (by v0m))))
  let Pdef : BndParamPred b0 :=
    { atTerm := fun it => SigmaB0Form.iff (.mem it EL) (vlLayEdgePsi E aTerm sTerm it)
      shape := fun hf hi => sameArithShapeEnv_iff ⟨rfl, hi⟩ (vlLayEdgePsi_shape E aTerm sTerm hf hi) }
  let bCell := max b0 cell.maxVar
  have ha_bC : aTerm.maxVar ≤ bCell := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hAL_bC : AL.maxVar ≤ bCell := Nat.le_trans hAL_le (Nat.le_max_left _ _)
  let bT := max bCell t1.maxVar
  let bTU := max bT u.maxVar
  let t1v := bCell + 1; let uv := t1v + 1; let vv := uv + 1
  let u1 := bT + 1; let v1 := bTU + 1
  let Pt1 : BndParamPred bCell :=
    { atTerm := fun tt =>
        let uy := max bCell tt.maxVar + 1; let vy := uy + 1
        .bEx uy aTerm (.bEx vy aTerm
          (.and (.eq cell (layIdx AL (layIdx aTerm tt (.var uy))
              (layIdx aTerm (.add tt .one) (.var vy))))
            (detEdgeForm E aTerm (.var uy) (.var vy))))
      shape := fun {_ _ _ tt1 tt2} hf htt => by
        let u_1 := max bCell tt1.maxVar + 1; let v_1 := u_1 + 1
        let u_2 := max bCell tt2.maxVar + 1; let v_2 := u_2 + 1
        exact shape_bEx_fresh bCell u_1 u_2 (by dsimp only [u_1]; omega) (by dsimp only [u_2]; omega)
          aTerm aTerm _ _ hf (evalSub_term_of_le aTerm ha_bC hf) fun su hf1 huy => by
            have htt1 := evalSub_lift_upd u_1 u_2 su htt (by dsimp only [u_1]; omega)
              (by dsimp only [u_2]; omega)
            exact shape_bEx_fresh bCell v_1 v_2 (by dsimp only [v_1, u_1]; omega)
              (by dsimp only [v_2, u_2]; omega) aTerm aTerm _ _ hf1
              (evalSub_term_of_le aTerm ha_bC hf1) fun sv hf2 hvy => by
                have ha2 := evalSub_term_of_le aTerm ha_bC hf2
                have hAL2 := evalSub_term_of_le AL hAL_bC hf2
                have hc2 := evalSub_term_of_le cell (Nat.le_max_right _ _) hf2
                have htt2 := evalSub_lift_upd v_1 v_2 sv htt1 (by dsimp only [v_1, u_1]; omega)
                  (by dsimp only [v_2, u_2]; omega)
                have huy2 := evalSub_lift_upd v_1 v_2 sv huy (by dsimp only [v_1, NumTerm.maxVar]; omega)
                  (by dsimp only [v_2, NumTerm.maxVar]; omega)
                exact ⟨fun ρ L hC => by
                    have e1 := hc2 ρ L hC; have e2 := htt2 ρ L hC; have e3 := huy2 ρ L hC
                    have e4 := hvy ρ L hC; have e5 := ha2 ρ L hC; have e6 := hAL2 ρ L hC
                    dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
                    rw [e1, e2, e3, e4, e5, e6],
                  sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha2 huy2 hvy⟩ }
  let Pu : BndParamPred bT :=
    { atTerm := fun ut =>
        let vy := max bT ut.maxVar + 1
        .bEx vy aTerm
          (.and (.eq cell (layIdx AL (layIdx aTerm t1 ut) (layIdx aTerm (.add t1 .one) (.var vy))))
            (detEdgeForm E aTerm ut (.var vy)))
      shape := fun {_ _ _ ut1 ut2} hf hut => by
        let vy1 := max bT ut1.maxVar + 1; let vy2 := max bT ut2.maxVar + 1
        exact shape_bEx_fresh bT vy1 vy2 (by dsimp only [vy1]; omega) (by dsimp only [vy2]; omega)
          aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (Nat.le_trans ha_bC (Nat.le_max_left _ _)) hf)
          fun sv hf1 hvy => by
            have ha1 := evalSub_term_of_le aTerm (Nat.le_trans ha_bC (Nat.le_max_left _ _)) hf1
            have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_bC (Nat.le_max_left _ _)) hf1
            have hc1 := evalSub_term_of_le cell
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf1
            have ht1_1 := evalSub_term_of_le t1 (Nat.le_max_right _ _) hf1
            have hut1 := evalSub_lift_upd vy1 vy2 sv hut (by dsimp only [vy1]; omega)
              (by dsimp only [vy2]; omega)
            exact ⟨fun ρ L hC => by
                have e1 := hc1 ρ L hC; have e2 := ht1_1 ρ L hC; have e3 := hut1 ρ L hC
                have e4 := hvy ρ L hC; have e5 := ha1 ρ L hC; have e6 := hAL1 ρ L hC
                dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
                rw [e1, e2, e3, e4, e5, e6],
              sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha1 hut1 hvy⟩ }
  let Pv : BndParamPred bTU :=
    { atTerm := fun vt =>
        .and (.eq cell (layIdx AL (layIdx aTerm t1 u) (layIdx aTerm (.add t1 .one) vt)))
          (detEdgeForm E aTerm u vt)
      shape := fun hf hvt => by
        have ha1 := evalSub_term_of_le aTerm
          (Nat.le_trans ha_bC (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hAL1 := evalSub_term_of_le AL
          (Nat.le_trans hAL_bC (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hc1 := evalSub_term_of_le cell
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have ht1_1 := evalSub_term_of_le t1
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf
        have hu1_1 := evalSub_term_of_le u (Nat.le_max_right _ _) hf
        exact ⟨fun ρ L hC => by
            have e1 := hc1 ρ L hC; have e2 := ht1_1 ρ L hC; have e3 := hu1_1 ρ L hC
            have e4 := hvt ρ L hC; have e5 := ha1 ρ L hC; have e6 := hAL1 ρ L hC
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 e6 ⊢
            rw [e1, e2, e3, e4, e5, e6],
          sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha1 hu1_1 hvt⟩ }
  have hPt1_eq : Pt1.atTerm (.var t1v) =
      .bEx uv aTerm (.bEx vv aTerm
        (.and (.eq cell (layIdx AL (layIdx aTerm (.var t1v) (.var uv))
            (layIdx aTerm (.add (.var t1v) .one) (.var vv))))
          (detEdgeForm E aTerm (.var uv) (.var vv)))) := by
    have huv_eq : max bCell (NumTerm.var t1v).maxVar + 1 = uv := by
      dsimp only [uv, t1v, NumTerm.maxVar]; omega
    dsimp only [Pt1]; rw [huv_eq]
  have hPu_eq : Pt1.atTerm t1 = .bEx u1 aTerm (Pu.atTerm (.var u1)) := by
    have hv_eq : max bT (NumTerm.var u1).maxVar + 1 = u1 + 1 := by
      dsimp only [u1, NumTerm.maxVar]; omega
    dsimp only [Pt1, Pu, u1]; rw [hv_eq]
  have hPsi : V0ExtProof [.lt t1 sTerm, .lt u aTerm, .lt v aTerm,
      .eq t2 (.add t1 .one), detEdgeForm E aTerm u v] [vlLayEdgePsi E aTerm sTerm cell] := by
    change V0ExtProof _ [.bEx t1v sTerm _]
    rw [← hPt1_eq]
    refine bExR_p t1v (by dsimp only [t1v]; omega) sTerm t1 Pt1 (v0Hyp (.lt t1 sTerm)) ?_
    rw [hPu_eq]
    refine bExR_p u1 (by dsimp only [u1]; omega) aTerm u Pu (v0Hyp (.lt u aTerm)) ?_
    exact bExR_p v1 (by dsimp only [v1]; omega) aTerm v Pv (v0Hyp (.lt v aTerm))
      (.andR _ _
        (v0Arith1 (.eq t2 (.add t1 .one))
          (.eq cell (layIdx AL (layIdx aTerm t1 u) (layIdx aTerm (.add t1 .one) v))) rfl rfl
          fun ρ L h1 => by dsimp only [cell, x1, x2, layIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0Hyp (detEdgeForm E aTerm u v)))
  exact bAllL_p idxVar hidx (.mul AL AL) cell Pdef (v0W hcell_lt (by v0m) (by v0m))
    (v0IffMPR _ _ (v0Hyp (Pdef.atTerm cell)) (v0W hPsi (by v0m) (by v0m)))

private def vlConnLay_elim {Γ Δ : List SigmaB0Form} (E EL R idxVar : Nat)
    (aTerm sTerm dTerm tTerm vTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) (bnd : Nat)
    (hConnIn : connForm EL R (pathLenTerm aTerm sTerm) sTerm ∈ Γ)
    (hDefIn : vlDefEL E EL idxVar aTerm sTerm ∈ Γ)
    (hdLt : V0ExtProof Γ (.lt dTerm sTerm :: Δ))
    (htLt : V0ExtProof Γ (.lt tTerm (.add sTerm .one) :: Δ))
    (hvLt : V0ExtProof Γ (.lt vTerm aTerm :: Δ))
    (hMem : V0ExtProof Γ (.mem (layIdx (pathLenTerm aTerm sTerm) (.add dTerm .one)
      (layIdx aTerm tTerm vTerm)) R :: Δ))
    (hStay : V0ExtProof (.mem (layIdx (pathLenTerm aTerm sTerm) dTerm
      (layIdx aTerm tTerm vTerm)) R :: Γ) Δ)
    (hStep : ∀ wt wu : Nat, bnd < wt → wt < wu →
      V0ExtProof (.lt (.var wt) sTerm :: .lt (.var wu) aTerm ::
        .eq tTerm (.add (.var wt) .one) ::
        .mem (layIdx (pathLenTerm aTerm sTerm) dTerm (layIdx aTerm (.var wt) (.var wu))) R ::
        detEdgeForm E aTerm (.var wu) vTerm :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x := layIdx aTerm tTerm vTerm
  let bAll := max b0 (max dTerm.maxVar (max tTerm.maxVar vTerm.maxVar))
  let yVar := max (max AL.maxVar sTerm.maxVar) (max dTerm.maxVar x.maxVar) + 1
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let Py : BndParamPred bAll :=
    { atTerm := fun yt => .and (.mem (layIdx AL dTerm yt) R) (.mem (layIdx AL yt x) EL)
      shape := fun hf hyt => by
        have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_le (Nat.le_max_left _ _)) hf
        have hd1 := evalSub_term_of_le dTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
        have hx1 := evalSub_term_of_le x (by
            dsimp only [x, layIdx, NumTerm.maxVar, bAll, b0]
            exact Nat.max_le.mpr
              ⟨Nat.max_le.mpr
                ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
                 Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)⟩,
               Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩) hf
        exact ⟨⟨rfl, fun ρ L hC => by
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at hAL1 hd1 hyt ⊢
            rw [hd1 ρ L hC, hAL1 ρ L hC, hyt ρ L hC]⟩,
          ⟨rfl, fun ρ L hC => by
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at hAL1 hx1 hyt ⊢
            rw [hyt ρ L hC, hAL1 ρ L hC, hx1 ρ L hC]⟩⟩ }
  refine .cut (.lt dTerm sTerm) hdLt (.cut (.lt tTerm qTerm) (v0WeakL _ htLt)
    (.cut (.lt vTerm aTerm) (v0WeakL _ (v0WeakL _ hvLt))
      (.cut (.mem (layIdx AL (.add dTerm .one) x) R)
        (v0WeakL _ (v0WeakL _ (v0WeakL _ hMem))) ?_)))
  refine v0CutW (.lt x AL) (v0_pair_lt tTerm vTerm qTerm aTerm) (by v0m) ?_
  refine v0CutW _ (v0_conn_step EL R AL sTerm dTerm x)
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1
      · exact mTail (mTail (mTail (mTail (mTail hConnIn))))
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact mTail (mTail (mTail (mTail mHead)))
        · rcases List.mem_singleton.mp h2 with rfl; exact mHead) ?_
  refine v0Cut1 (.or (.mem (layIdx AL dTerm x) R) (.bEx yVar AL (Py.atTerm (.var yVar))))
    (v0IffMP _ _ (v0Hyp _) (v0Hyp (.mem (layIdx AL (.add dTerm .one) x) R))) ?_
  refine .orL _ _ (v0WL hStay (by v0m)) ?_
  refine bExL_p yVar (by
      dsimp only [yVar, bAll, b0, x, layIdx, AL, pathLenTerm, NumTerm.maxVar]; omega)
    AL Py (max bnd (max bAll idxVar) + 2) fun zy hzy => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0_pair_decode_elim (.var zy) qTerm aTerm (zy + 2) (v0Hyp (.lt (.var zy) AL))
    fun wt wu hwt hwu => ?_
  let yPair := layIdx aTerm (.var wt) (.var wu)
  have hMemR : V0ExtProof [.eq (.var zy) yPair, .mem (layIdx AL dTerm (.var zy)) R]
      [.mem (layIdx AL dTerm yPair) R] :=
    v0Cut1 (.eq (layIdx AL dTerm (.var zy)) (layIdx AL dTerm yPair))
      (v0Arith1 (.eq (.var zy) yPair) (.eq (layIdx AL dTerm (.var zy)) (layIdx AL dTerm yPair))
        rfl rfl fun ρ L h1 => by dsimp only [layIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
      (v0WL (v0MemEq _ _ R) (by v0m))
  have hMemEL : V0ExtProof [.eq (.var zy) yPair, .mem (layIdx AL (.var zy) x) EL]
      [.mem (layIdx AL yPair x) EL] :=
    v0Cut1 (.eq (layIdx AL (.var zy) x) (layIdx AL yPair x))
      (v0Arith1 (.eq (.var zy) yPair) (.eq (layIdx AL (.var zy) x) (layIdx AL yPair x))
        rfl rfl fun ρ L h1 => by dsimp only [layIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
      (v0WL (v0MemEq _ _ EL) (by v0m))
  refine v0CutW _ hMemR (by v0m) (v0CutW _ hMemEL (by v0m) ?_)
  refine v0CutW _ (vlLayEdge_fwd E EL idxVar aTerm sTerm (.var wt) (.var wu) tTerm vTerm hidx)
    (by v0m) ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
  exact v0WL (hStep wt wu (by omega) hwu) (by v0m)

private def vlConnLay_introL (EL R : Nat) (aTerm sTerm dTerm tTerm vTerm : NumTerm) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [connForm EL R AL sTerm, .lt dTerm sTerm, .lt tTerm qTerm, .lt vTerm aTerm,
      .mem (layIdx AL dTerm (layIdx aTerm tTerm vTerm)) R]
      [.mem (layIdx AL (.add dTerm .one) (layIdx aTerm tTerm vTerm)) R] := by
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x := layIdx aTerm tTerm vTerm
  exact v0CutW (.lt x AL) (v0_pair_lt tTerm vTerm qTerm aTerm) (by v0m)
    (v0CutW _ (v0_conn_step EL R AL sTerm dTerm x) (by v0m)
      (v0IffMPR _ _ (v0Hyp _) (.orR₁ _ _ (v0Hyp (.mem (layIdx AL dTerm x) R)))))

private def vlConnLay_introR (E EL R idxVar : Nat)
    (aTerm sTerm dTerm tTerm vTerm wtTerm wuTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [connForm EL R AL sTerm, vlDefEL E EL idxVar aTerm sTerm,
      .lt dTerm sTerm, .lt tTerm qTerm, .lt vTerm aTerm,
      .lt wtTerm sTerm, .lt wuTerm aTerm, .eq tTerm (.add wtTerm .one),
      .mem (layIdx AL dTerm (layIdx aTerm wtTerm wuTerm)) R,
      detEdgeForm E aTerm wuTerm vTerm]
      [.mem (layIdx AL (.add dTerm .one) (layIdx aTerm tTerm vTerm)) R] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x := layIdx aTerm tTerm vTerm
  let y0 := layIdx aTerm wtTerm wuTerm
  let bAll := max b0 (max dTerm.maxVar (max tTerm.maxVar vTerm.maxVar))
  let yVar := max (max AL.maxVar sTerm.maxVar) (max dTerm.maxVar x.maxVar) + 1
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let Py : BndParamPred bAll :=
    { atTerm := fun yt => .and (.mem (layIdx AL dTerm yt) R) (.mem (layIdx AL yt x) EL)
      shape := fun hf hyt => by
        have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_le (Nat.le_max_left _ _)) hf
        have hd1 := evalSub_term_of_le dTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
        have hx1 := evalSub_term_of_le x (by
            dsimp only [x, layIdx, NumTerm.maxVar, bAll, b0]
            exact Nat.max_le.mpr
              ⟨Nat.max_le.mpr
                ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
                 Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)⟩,
               Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩) hf
        exact ⟨⟨rfl, fun ρ L hC => by
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at hAL1 hd1 hyt ⊢
            rw [hd1 ρ L hC, hAL1 ρ L hC, hyt ρ L hC]⟩,
          ⟨rfl, fun ρ L hC => by
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at hAL1 hx1 hyt ⊢
            rw [hyt ρ L hC, hAL1 ρ L hC, hx1 ρ L hC]⟩⟩ }
  have hwt_q : V0ExtProof [.lt wtTerm sTerm] [.lt wtTerm qTerm] :=
    v0Arith1 (.lt wtTerm sTerm) (.lt wtTerm qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  refine v0CutW _ hwt_q (by v0m)
    (v0CutW (.lt x AL) (v0_pair_lt tTerm vTerm qTerm aTerm) (by v0m)
      (v0CutW (.lt y0 AL) (v0_pair_lt wtTerm wuTerm qTerm aTerm) (by v0m) ?_))
  refine v0CutW _ (vlLayEdge_bwd E EL idxVar aTerm sTerm wtTerm wuTerm tTerm vTerm hidx) (by v0m) ?_
  refine v0CutW _ (v0_conn_step EL R AL sTerm dTerm x) (by v0m) ?_
  refine v0IffMPR (.mem (layIdx AL (.add dTerm .one) x) R) _ (v0Hyp _) (.orR₂ _ _ ?_)
  exact bExR_p yVar (by
      dsimp only [yVar, bAll, b0, x, layIdx, AL, pathLenTerm, NumTerm.maxVar]; omega)
    AL y0 Py (v0Hyp (.lt y0 AL))
    (.andR _ _ (v0Hyp (.mem (layIdx AL dTerm y0) R)) (v0Hyp (.mem (layIdx AL y0 x) EL)))

private def vlReachInv (R : Nat) (aTerm sTerm dTerm : NumTerm) : SigmaB0Form :=
  let b0 := max aTerm.maxVar sTerm.maxVar
  let t := max b0 dTerm.maxVar + 1
  let v := t + 1
  let qTerm := NumTerm.add sTerm .one
  let AL := pathLenTerm aTerm sTerm
  .imp (.lt dTerm qTerm)
    (.and
      (.bAll t qTerm (.bAll v aTerm
        (.imp (.mem (layIdx AL dTerm (layIdx aTerm (.var t) (.var v))) R)
          (.le (.var t) dTerm))))
      (.bAll t (.add dTerm .one) (.bAll v aTerm
        (.iff (.mem (layIdx AL dTerm (layIdx aTerm (.var t) (.var v))) R)
          (.mem (layIdx AL (.var t) (layIdx aTerm (.var t) (.var v))) R)))))

private theorem vlReachInv_shape {C : List SigmaB0Form} (R : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {d₁ d₂ : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂) :
    SameArithShapeEnv C s₁ s₂ (vlReachInv R aTerm sTerm d₁) (vlReachInv R aTerm sTerm d₂) := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let qTerm := NumTerm.add sTerm .one
  let AL := pathLenTerm aTerm sTerm
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  have hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L qTerm = evalSub s₂ ρ L qTerm :=
    evalSub_term_of_le qTerm (Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩) hf
  let t1 := max b0 d₁.maxVar + 1; let v1 := t1 + 1
  let t2 := max b0 d₂.maxVar + 1; let v2 := t2 + 1
  dsimp only [vlReachInv]
  refine sameArithShapeEnv_imp (fun ρ L hC => by
      show evalSub s₁ ρ L d₁ < evalSub s₁ ρ L qTerm ↔ evalSub s₂ ρ L d₂ < evalSub s₂ ρ L qTerm
      rw [hd ρ L hC, hq ρ L hC])
    ⟨shape_bAll_fresh b0 t1 t2 (by dsimp only [t1]; omega) (by dsimp only [t2]; omega)
       qTerm qTerm _ _ hf hq fun st hf1 ht => ?_,
     shape_bAll_fresh b0 t1 t2 (by dsimp only [t1]; omega) (by dsimp only [t2]; omega)
       (.add d₁ .one) (.add d₂ .one) _ _ hf
       (fun ρ L hC => by show evalSub s₁ ρ L d₁ + 1 = evalSub s₂ ρ L d₂ + 1; rw [hd ρ L hC])
       fun st hf1 ht => ?_⟩
  · have hd1 := evalSub_lift_upd t1 t2 st hd (by dsimp only [t1]; omega) (by dsimp only [t2]; omega)
    refine shape_bAll_fresh b0 v1 v2 (by dsimp only [v1, t1]; omega) (by dsimp only [v2, t2]; omega)
      aTerm aTerm _ _ hf1 (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1) fun sv hf2 hv => ?_
    have ha2 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf2
    have hAL2 := evalSub_term_of_le AL hAL_le hf2
    have hd2 := evalSub_lift_upd v1 v2 sv hd1 (by dsimp only [v1, t1]; omega) (by dsimp only [v2, t2]; omega)
    have ht2 := evalSub_lift_upd v1 v2 sv ht (by dsimp only [v1, NumTerm.maxVar]; omega)
      (by dsimp only [v2, NumTerm.maxVar]; omega)
    exact sameArithShapeEnv_imp
      ⟨rfl, fun ρ L hC => by
        have e1 := hd2 ρ L hC; have e2 := hAL2 ρ L hC; have e3 := ht2 ρ L hC
        have e4 := ha2 ρ L hC; have e5 := hv ρ L hC
        dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
        rw [e1, e2, e3, e4, e5]⟩
      (fun ρ L hC => by
        have e1 := ht2 ρ L hC; have e2 := hd2 ρ L hC
        dsimp only [evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2])
  · have hd1 := evalSub_lift_upd t1 t2 st hd (by dsimp only [t1]; omega) (by dsimp only [t2]; omega)
    refine shape_bAll_fresh b0 v1 v2 (by dsimp only [v1, t1]; omega) (by dsimp only [v2, t2]; omega)
      aTerm aTerm _ _ hf1 (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1) fun sv hf2 hv => ?_
    have ha2 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf2
    have hAL2 := evalSub_term_of_le AL hAL_le hf2
    have hd2 := evalSub_lift_upd v1 v2 sv hd1 (by dsimp only [v1, t1]; omega) (by dsimp only [v2, t2]; omega)
    have ht2 := evalSub_lift_upd v1 v2 sv ht (by dsimp only [v1, NumTerm.maxVar]; omega)
      (by dsimp only [v2, NumTerm.maxVar]; omega)
    exact sameArithShapeEnv_iff
      ⟨rfl, fun ρ L hC => by
        have e1 := hd2 ρ L hC; have e2 := hAL2 ρ L hC; have e3 := ht2 ρ L hC
        have e4 := ha2 ρ L hC; have e5 := hv ρ L hC
        dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
        rw [e1, e2, e3, e4, e5]⟩
      ⟨rfl, fun ρ L hC => by
        have e1 := ht2 ρ L hC; have e2 := hAL2 ρ L hC; have e3 := ha2 ρ L hC; have e4 := hv ρ L hC
        dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
        rw [e1, e2, e3, e4]⟩

private def vlReachInv_useA (R : Nat) (aTerm sTerm dTerm tTerm vTerm : NumTerm) :
    let qTerm := NumTerm.add sTerm .one
    let AL := pathLenTerm aTerm sTerm
    V0ExtProof [vlReachInv R aTerm sTerm dTerm, .lt dTerm qTerm, .lt tTerm qTerm, .lt vTerm aTerm,
      .mem (layIdx AL dTerm (layIdx aTerm tTerm vTerm)) R] [.le tTerm dTerm] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let bD := max b0 dTerm.maxVar
  let bDT := max bD tTerm.maxVar
  let t0 := bD + 1; let v0 := t0 + 1; let v1 := bDT + 1
  let qTerm := NumTerm.add sTerm .one
  let AL := pathLenTerm aTerm sTerm
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let Pt : BndParamPred bD :=
    { atTerm := fun tt =>
        let vy := max bD tt.maxVar + 1
        .bAll vy aTerm (.imp (.mem (layIdx AL dTerm (layIdx aTerm tt (.var vy))) R) (.le tt dTerm))
      shape := fun {_ _ _ tt1 tt2} hf htt => by
        let vy1 := max bD tt1.maxVar + 1; let vy2 := max bD tt2.maxVar + 1
        exact shape_bAll_fresh bD vy1 vy2 (by dsimp only [vy1]; omega) (by dsimp only [vy2]; omega)
          aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
          fun sv hf1 hvy => by
            have ha1 := evalSub_term_of_le aTerm
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf1
            have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_le (Nat.le_max_left _ _)) hf1
            have hd1 := evalSub_term_of_le dTerm (Nat.le_max_right _ _) hf1
            have htt1 := evalSub_lift_upd vy1 vy2 sv htt (by dsimp only [vy1]; omega)
              (by dsimp only [vy2]; omega)
            exact sameArithShapeEnv_imp
              ⟨rfl, fun ρ L hC => by
                have e1 := hd1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := htt1 ρ L hC
                have e4 := ha1 ρ L hC; have e5 := hvy ρ L hC
                dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
                rw [e1, e2, e3, e4, e5]⟩
              (fun ρ L hC => by
                have e1 := htt1 ρ L hC; have e2 := hd1 ρ L hC
                dsimp only [evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2]) }
  let Pv : BndParamPred bDT :=
    { atTerm := fun vt => .imp (.mem (layIdx AL dTerm (layIdx aTerm tTerm vt)) R) (.le tTerm dTerm)
      shape := fun hf hvt => by
        have ha1 := evalSub_term_of_le aTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hAL1 := evalSub_term_of_le AL
          (Nat.le_trans hAL_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hd1 := evalSub_term_of_le dTerm
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf
        have ht1 := evalSub_term_of_le tTerm (Nat.le_max_right _ _) hf
        exact sameArithShapeEnv_imp
          ⟨rfl, fun ρ L hC => by
            have e1 := hd1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := ht1 ρ L hC
            have e4 := ha1 ρ L hC; have e5 := hvt ρ L hC
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
            rw [e1, e2, e3, e4, e5]⟩
          (fun ρ L hC => by
            have e1 := ht1 ρ L hC; have e2 := hd1 ρ L hC
            dsimp only [evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2]) }
  have hPt0 : Pt.atTerm (.var t0) =
      .bAll v0 aTerm (.imp (.mem (layIdx AL dTerm (layIdx aTerm (.var t0) (.var v0))) R)
        (.le (.var t0) dTerm)) := by
    have hv_eq : max bD (NumTerm.var t0).maxVar + 1 = v0 := by
      dsimp only [v0, t0, NumTerm.maxVar]; omega
    dsimp only [Pt]; rw [hv_eq]
  dsimp only [vlReachInv]
  refine v0ImpL _ _ (v0Hyp (.lt dTerm qTerm)) (v0AndL _ _ ?_)
  rw [← hPt0]
  exact bAllL_p t0 (by dsimp only [t0]; omega) qTerm tTerm Pt (v0Hyp (.lt tTerm qTerm))
    (bAllL_p v1 (by dsimp only [v1]; omega) aTerm vTerm Pv (v0Hyp (.lt vTerm aTerm))
      (v0ImpL _ _ (v0Hyp (.mem (layIdx AL dTerm (layIdx aTerm tTerm vTerm)) R))
        (v0Hyp (.le tTerm dTerm))))

private def vlReachInv_useB (R : Nat) (aTerm sTerm dTerm tTerm vTerm : NumTerm) :
    let qTerm := NumTerm.add sTerm .one
    let AL := pathLenTerm aTerm sTerm
    V0ExtProof [vlReachInv R aTerm sTerm dTerm, .lt dTerm qTerm, .lt tTerm (.add dTerm .one),
      .lt vTerm aTerm]
      [SigmaB0Form.iff (.mem (layIdx AL dTerm (layIdx aTerm tTerm vTerm)) R)
        (.mem (layIdx AL tTerm (layIdx aTerm tTerm vTerm)) R)] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let bD := max b0 dTerm.maxVar
  let bDT := max bD tTerm.maxVar
  let t0 := bD + 1; let v0 := t0 + 1; let v1 := bDT + 1
  let qTerm := NumTerm.add sTerm .one
  let AL := pathLenTerm aTerm sTerm
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let Pt : BndParamPred bD :=
    { atTerm := fun tt =>
        let vy := max bD tt.maxVar + 1
        .bAll vy aTerm (.iff (.mem (layIdx AL dTerm (layIdx aTerm tt (.var vy))) R)
          (.mem (layIdx AL tt (layIdx aTerm tt (.var vy))) R))
      shape := fun {_ _ _ tt1 tt2} hf htt => by
        let vy1 := max bD tt1.maxVar + 1; let vy2 := max bD tt2.maxVar + 1
        exact shape_bAll_fresh bD vy1 vy2 (by dsimp only [vy1]; omega) (by dsimp only [vy2]; omega)
          aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
          fun sv hf1 hvy => by
            have ha1 := evalSub_term_of_le aTerm
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf1
            have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_le (Nat.le_max_left _ _)) hf1
            have hd1 := evalSub_term_of_le dTerm (Nat.le_max_right _ _) hf1
            have htt1 := evalSub_lift_upd vy1 vy2 sv htt (by dsimp only [vy1]; omega)
              (by dsimp only [vy2]; omega)
            exact sameArithShapeEnv_iff
              ⟨rfl, fun ρ L hC => by
                have e1 := hd1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := htt1 ρ L hC
                have e4 := ha1 ρ L hC; have e5 := hvy ρ L hC
                dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
                rw [e1, e2, e3, e4, e5]⟩
              ⟨rfl, fun ρ L hC => by
                have e1 := htt1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := ha1 ρ L hC; have e4 := hvy ρ L hC
                dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
                rw [e1, e2, e3, e4]⟩ }
  let Pv : BndParamPred bDT :=
    { atTerm := fun vt =>
        .iff (.mem (layIdx AL dTerm (layIdx aTerm tTerm vt)) R)
          (.mem (layIdx AL tTerm (layIdx aTerm tTerm vt)) R)
      shape := fun hf hvt => by
        have ha1 := evalSub_term_of_le aTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hAL1 := evalSub_term_of_le AL
          (Nat.le_trans hAL_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
        have hd1 := evalSub_term_of_le dTerm
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf
        have ht1 := evalSub_term_of_le tTerm (Nat.le_max_right _ _) hf
        exact sameArithShapeEnv_iff
          ⟨rfl, fun ρ L hC => by
            have e1 := hd1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := ht1 ρ L hC
            have e4 := ha1 ρ L hC; have e5 := hvt ρ L hC
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
            rw [e1, e2, e3, e4, e5]⟩
          ⟨rfl, fun ρ L hC => by
            have e1 := ht1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := ha1 ρ L hC; have e4 := hvt ρ L hC
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
            rw [e1, e2, e3, e4]⟩ }
  have hPt0 : Pt.atTerm (.var t0) =
      .bAll v0 aTerm (.iff (.mem (layIdx AL dTerm (layIdx aTerm (.var t0) (.var v0))) R)
        (.mem (layIdx AL (.var t0) (layIdx aTerm (.var t0) (.var v0))) R)) := by
    have hv_eq : max bD (NumTerm.var t0).maxVar + 1 = v0 := by
      dsimp only [v0, t0, NumTerm.maxVar]; omega
    dsimp only [Pt]; rw [hv_eq]
  dsimp only [vlReachInv]
  refine v0ImpL _ _ (v0Hyp (.lt dTerm qTerm)) (v0AndL _ _ (v0SwapL _ _ ?_))
  rw [← hPt0]
  exact bAllL_p t0 (by dsimp only [t0]; omega) (.add dTerm .one) tTerm Pt
    (v0Hyp (.lt tTerm (.add dTerm .one)))
    (bAllL_p v1 (by dsimp only [v1]; omega) aTerm vTerm Pv (v0Hyp (.lt vTerm aTerm))
      (v0Hyp (Pv.atTerm vTerm)))

private def vlReachInv_intro {Γ : List SigmaB0Form} (R : Nat) (aTerm sTerm dTerm : NumTerm)
    (bnd : Nat)
    (hA : ∀ zt zv, bnd < zt → zt < zv →
      V0ExtProof (.mem (layIdx (pathLenTerm aTerm sTerm) dTerm (layIdx aTerm (.var zt) (.var zv))) R ::
        .lt (.var zv) aTerm :: .lt (.var zt) (.add sTerm .one) :: .lt dTerm (.add sTerm .one) :: Γ)
        [.le (.var zt) dTerm])
    (hB : ∀ zt zv, bnd < zt → zt < zv →
      V0ExtProof (.lt (.var zv) aTerm :: .lt (.var zt) (.add dTerm .one) ::
        .lt dTerm (.add sTerm .one) :: Γ)
        [SigmaB0Form.iff (.mem (layIdx (pathLenTerm aTerm sTerm) dTerm (layIdx aTerm (.var zt) (.var zv))) R)
          (.mem (layIdx (pathLenTerm aTerm sTerm) (.var zt) (layIdx aTerm (.var zt) (.var zv))) R)]) :
    V0ExtProof Γ [vlReachInv R aTerm sTerm dTerm] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let bD := max b0 dTerm.maxVar
  let t0 := bD + 1; let v0 := t0 + 1
  let qTerm := NumTerm.add sTerm .one
  let AL := pathLenTerm aTerm sTerm
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let PtA : BndParamPred bD :=
    { atTerm := fun tt =>
        let vy := max bD tt.maxVar + 1
        .bAll vy aTerm (.imp (.mem (layIdx AL dTerm (layIdx aTerm tt (.var vy))) R) (.le tt dTerm))
      shape := fun {_ _ _ tt1 tt2} hf htt => by
        let vy1 := max bD tt1.maxVar + 1; let vy2 := max bD tt2.maxVar + 1
        exact shape_bAll_fresh bD vy1 vy2 (by dsimp only [vy1]; omega) (by dsimp only [vy2]; omega)
          aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
          fun sv hf1 hvy => by
            have ha1 := evalSub_term_of_le aTerm
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf1
            have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_le (Nat.le_max_left _ _)) hf1
            have hd1 := evalSub_term_of_le dTerm (Nat.le_max_right _ _) hf1
            have htt1 := evalSub_lift_upd vy1 vy2 sv htt (by dsimp only [vy1]; omega)
              (by dsimp only [vy2]; omega)
            exact sameArithShapeEnv_imp
              ⟨rfl, fun ρ L hC => by
                have e1 := hd1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := htt1 ρ L hC
                have e4 := ha1 ρ L hC; have e5 := hvy ρ L hC
                dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
                rw [e1, e2, e3, e4, e5]⟩
              (fun ρ L hC => by
                have e1 := htt1 ρ L hC; have e2 := hd1 ρ L hC
                dsimp only [evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2]) }
  let PtB : BndParamPred bD :=
    { atTerm := fun tt =>
        let vy := max bD tt.maxVar + 1
        .bAll vy aTerm (.iff (.mem (layIdx AL dTerm (layIdx aTerm tt (.var vy))) R)
          (.mem (layIdx AL tt (layIdx aTerm tt (.var vy))) R))
      shape := fun {_ _ _ tt1 tt2} hf htt => by
        let vy1 := max bD tt1.maxVar + 1; let vy2 := max bD tt2.maxVar + 1
        exact shape_bAll_fresh bD vy1 vy2 (by dsimp only [vy1]; omega) (by dsimp only [vy2]; omega)
          aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
          fun sv hf1 hvy => by
            have ha1 := evalSub_term_of_le aTerm
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf1
            have hAL1 := evalSub_term_of_le AL (Nat.le_trans hAL_le (Nat.le_max_left _ _)) hf1
            have hd1 := evalSub_term_of_le dTerm (Nat.le_max_right _ _) hf1
            have htt1 := evalSub_lift_upd vy1 vy2 sv htt (by dsimp only [vy1]; omega)
              (by dsimp only [vy2]; omega)
            exact sameArithShapeEnv_iff
              ⟨rfl, fun ρ L hC => by
                have e1 := hd1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := htt1 ρ L hC
                have e4 := ha1 ρ L hC; have e5 := hvy ρ L hC
                dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
                rw [e1, e2, e3, e4, e5]⟩
              ⟨rfl, fun ρ L hC => by
                have e1 := htt1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := ha1 ρ L hC; have e4 := hvy ρ L hC
                dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
                rw [e1, e2, e3, e4]⟩ }
  have hPtA0 : PtA.atTerm (.var t0) =
      .bAll v0 aTerm (.imp (.mem (layIdx AL dTerm (layIdx aTerm (.var t0) (.var v0))) R)
        (.le (.var t0) dTerm)) := by
    have hv_eq : max bD (NumTerm.var t0).maxVar + 1 = v0 := by
      dsimp only [v0, t0, NumTerm.maxVar]; omega
    dsimp only [PtA]; rw [hv_eq]
  have hPtB0 : PtB.atTerm (.var t0) =
      .bAll v0 aTerm (.iff (.mem (layIdx AL dTerm (layIdx aTerm (.var t0) (.var v0))) R)
        (.mem (layIdx AL (.var t0) (layIdx aTerm (.var t0) (.var v0))) R)) := by
    have hv_eq : max bD (NumTerm.var t0).maxVar + 1 = v0 := by
      dsimp only [v0, t0, NumTerm.maxVar]; omega
    dsimp only [PtB]; rw [hv_eq]
  dsimp only [vlReachInv]
  refine v0ImpR _ _ (.andR _ _ ?_ ?_)
  · rw [← hPtA0]
    refine bAllR_p t0 (by dsimp only [t0]; omega) qTerm PtA (max bnd bD + 2) fun zt hzt => ?_
    let v1 := max bD (NumTerm.var zt).maxVar + 1
    let PvA : BndParamPred (max bD zt) :=
      { atTerm := fun vt => .imp (.mem (layIdx AL dTerm (layIdx aTerm (.var zt) vt)) R) (.le (.var zt) dTerm)
        shape := fun hf hvt => by
          have ha1 := evalSub_term_of_le aTerm
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
          have hAL1 := evalSub_term_of_le AL
            (Nat.le_trans hAL_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
          have hd1 := evalSub_term_of_le dTerm
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf
          have hzt1 := evalSub_term_of_le (.var zt) (Nat.le_max_right _ _) hf
          exact sameArithShapeEnv_imp
            ⟨rfl, fun ρ L hC => by
              have e1 := hd1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := hzt1 ρ L hC
              have e4 := ha1 ρ L hC; have e5 := hvt ρ L hC
              dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
              rw [e1, e2, e3, e4, e5]⟩
            (fun ρ L hC => by
              have e1 := hzt1 ρ L hC; have e2 := hd1 ρ L hC
              dsimp only [evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2]) }
    exact bAllR_p v1 (by dsimp only [v1, NumTerm.maxVar]; omega) aTerm PvA (zt + 2) fun zv hzv =>
      v0ImpR _ _ (hA zt zv (by omega) (by omega))
  · rw [← hPtB0]
    refine bAllR_p t0 (by dsimp only [t0]; omega) (.add dTerm .one) PtB (max bnd bD + 2) fun zt hzt => ?_
    let v1 := max bD (NumTerm.var zt).maxVar + 1
    let PvB : BndParamPred (max bD zt) :=
      { atTerm := fun vt =>
          .iff (.mem (layIdx AL dTerm (layIdx aTerm (.var zt) vt)) R)
            (.mem (layIdx AL (.var zt) (layIdx aTerm (.var zt) vt)) R)
        shape := fun hf hvt => by
          have ha1 := evalSub_term_of_le aTerm
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
          have hAL1 := evalSub_term_of_le AL
            (Nat.le_trans hAL_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf
          have hd1 := evalSub_term_of_le dTerm
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf
          have hzt1 := evalSub_term_of_le (.var zt) (Nat.le_max_right _ _) hf
          exact sameArithShapeEnv_iff
            ⟨rfl, fun ρ L hC => by
              have e1 := hd1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := hzt1 ρ L hC
              have e4 := ha1 ρ L hC; have e5 := hvt ρ L hC
              dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 e5 ⊢
              rw [e1, e2, e3, e4, e5]⟩
            ⟨rfl, fun ρ L hC => by
              have e1 := hzt1 ρ L hC; have e2 := hAL1 ρ L hC; have e3 := ha1 ρ L hC; have e4 := hvt ρ L hC
              dsimp only [layIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
              rw [e1, e2, e3, e4]⟩ }
    exact bAllR_p v1 (by dsimp only [v1, NumTerm.maxVar]; omega) aTerm PvB (zt + 2) fun zv hzv =>
      hB zt zv (by omega) (by omega)

private def vlReachInv_base (E EL R idxVar : Nat) (aTerm sTerm : NumTerm) :
    let AL := pathLenTerm aTerm sTerm
    V0ExtProof [connForm EL R AL sTerm, vlDefEL E EL idxVar aTerm sTerm]
      [vlReachInv R aTerm sTerm .zero] := by
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  refine vlReachInv_intro R aTerm sTerm .zero idxVar (fun zt zv _ _ => ?_) (fun zt zv _ _ => ?_)
  · let x := layIdx aTerm (.var zt) (.var zv)
    have hEqX : V0ExtProof [.mem (layIdx AL .zero x) R] [.mem x R] :=
      v0Cut0 (.eq (layIdx AL .zero x) x)
        (v0ArithTrue (.eq (layIdx AL .zero x) x) rfl fun _ _ => by simp [layIdx, satArithAtom, NumTerm.evalLen])
        (v0WL (v0MemEq _ _ R) (by v0m))
    exact v0CutW (.lt x AL) (v0_pair_lt (.var zt) (.var zv) qTerm aTerm) (by v0m)
      (v0CutW (.mem x R) hEqX (by v0m)
        (v0CutW _ (v0_conn_base EL R AL sTerm x) (by v0m)
          (v0Cut1 (.eq x .zero) (v0IffMP _ _ (v0Hyp _) (v0Hyp (.mem x R)))
            (v0Arith2 (.lt (.var zv) aTerm) (.eq x .zero) (.le (.var zt) .zero) rfl rfl rfl
              fun ρ L h1 h2 => by
                dsimp only [x, layIdx, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                rcases Decidable.em (ρ zt = 0) with h0 | h0
                · omega
                · have hge : 1 * 1 ≤ ρ zt * aTerm.evalLen ρ L := Nat.mul_le_mul (by omega) (by omega)
                  omega))))
  · let x := layIdx aTerm (.var zt) (.var zv)
    exact v0Cut1 (.eq (layIdx AL .zero x) (layIdx AL (.var zt) x))
      (v0Arith1 (.lt (.var zt) (.add .zero .one))
        (.eq (layIdx AL .zero x) (layIdx AL (.var zt) x)) rfl rfl
        fun ρ L h1 => by
          dsimp only [layIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢
          have hz0 : ρ zt = 0 := by omega
          rw [hz0])
      (v0WL (v0MemIffEq _ _ R) (by v0m))

private def vlReachInv_step (E EL R idxVar z : Nat) (aTerm sTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    V0ExtProof [vlReachInv R aTerm sTerm (.var z), connForm EL R AL sTerm,
      vlDefEL E EL idxVar aTerm sTerm]
      [vlReachInv R aTerm sTerm (.add (.var z) .one)] := by
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let z1 := NumTerm.add (.var z) .one
  have hz_s : V0ExtProof [.lt z1 qTerm] [.lt (.var z) sTerm] :=
    v0Arith1 (.lt z1 qTerm) (.lt (.var z) sTerm) rfl rfl
      fun ρ L h1 => by dsimp only [z1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have hz_q : V0ExtProof [.lt z1 qTerm] [.lt (.var z) qTerm] :=
    v0Arith1 (.lt z1 qTerm) (.lt (.var z) qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [z1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  refine vlReachInv_intro R aTerm sTerm z1 (max idxVar z + 2)
    (fun zt zv _ _ => ?_) (fun zt zv _ _ => ?_)
  · refine v0CutW _ hz_s (by v0m) (v0CutW _ hz_q (by v0m) ?_)
    exact vlConnLay_elim E EL R idxVar aTerm sTerm (.var z) (.var zt) (.var zv) hidx (zv + 2)
      (by v0m) (by v0m) (v0Hyp (.lt (.var z) sTerm)) (v0Hyp (.lt (.var zt) qTerm))
      (v0Hyp (.lt (.var zv) aTerm)) (v0Hyp (.mem (layIdx AL z1 (layIdx aTerm (.var zt) (.var zv))) R))
      (v0CutW (.le (.var zt) (.var z)) (vlReachInv_useA R aTerm sTerm (.var z) (.var zt) (.var zv))
        (by v0m)
        (v0Arith1 (.le (.var zt) (.var z)) (.le (.var zt) z1) rfl rfl
          fun ρ L h1 => by dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega))
      (fun wt wu _ _ =>
        v0Cut1 (.lt (.var wt) qTerm)
          (v0Arith1 (.lt (.var wt) sTerm) (.lt (.var wt) qTerm) rfl rfl
            fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0CutW (.le (.var wt) (.var z)) (vlReachInv_useA R aTerm sTerm (.var z) (.var wt) (.var wu))
            (by v0m)
            (v0Arith2 (.eq (.var zt) (.add (.var wt) .one)) (.le (.var wt) (.var z))
              (.le (.var zt) z1) rfl rfl rfl
              fun ρ L h1 h2 => by dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)))
  · let x := layIdx aTerm (.var zt) (.var zv)
    refine v0ArithOr (.le z1 (.var zt)) (.lt (.var zt) z1) rfl rfl
      (fun ρ _ => by
        dsimp only [z1, satArithAtom, NumTerm.evalLen]
        exact (Nat.lt_or_ge (ρ zt) (ρ z + 1)).symm.imp decide_eq_true decide_eq_true) ?_ ?_
    · exact v0Cut1 (.eq (layIdx AL z1 x) (layIdx AL (.var zt) x))
        (v0Arith2 (.le z1 (.var zt)) (.lt (.var zt) (.add z1 .one))
          (.eq (layIdx AL z1 x) (layIdx AL (.var zt) x)) rfl rfl rfl
          fun ρ L h1 h2 => by
            dsimp only [z1, layIdx, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
            have heq : ρ z + 1 = ρ zt := by omega
            rw [heq])
        (v0WL (v0MemIffEq _ _ R) (by v0m))
    · have hzt_q : V0ExtProof [.lt (.var zt) z1, .lt z1 qTerm] [.lt (.var zt) qTerm] :=
        v0Arith2 (.lt (.var zt) z1) (.lt z1 qTerm) (.lt (.var zt) qTerm) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      refine v0CutW _ hz_s (by v0m) (v0CutW _ hz_q (by v0m) (v0CutW _ hzt_q (by v0m) ?_))
      refine v0CutW _ (vlReachInv_useB R aTerm sTerm (.var z) (.var zt) (.var zv)) (by v0m) ?_
      have hStepIff : V0ExtProof [vlReachInv R aTerm sTerm (.var z), connForm EL R AL sTerm,
          vlDefEL E EL idxVar aTerm sTerm, .lt (.var z) sTerm, .lt (.var z) qTerm,
          .lt (.var zt) z1, .lt (.var zt) qTerm, .lt (.var zv) aTerm,
          (SigmaB0Form.mem (layIdx AL (.var z) x) R).iff (.mem (layIdx AL (.var zt) x) R)]
          [(SigmaB0Form.mem (layIdx AL z1 x) R).iff (.mem (layIdx AL (.var z) x) R)] :=
        v0IffR _ _
          (vlConnLay_elim E EL R idxVar aTerm sTerm (.var z) (.var zt) (.var zv) hidx (zv + 2)
            (by v0m) (by v0m) (v0Hyp (.lt (.var z) sTerm)) (v0Hyp (.lt (.var zt) qTerm))
            (v0Hyp (.lt (.var zv) aTerm)) (v0Hyp (.mem (layIdx AL z1 x) R))
            (v0Hyp (.mem (layIdx AL (.var z) x) R))
            (fun wt wu _ _ => by
              have hwt_z1 : V0ExtProof [.eq (.var zt) (.add (.var wt) .one), .lt (.var zt) z1]
                  [.lt (.var wt) z1] :=
                v0Arith2 (.eq (.var zt) (.add (.var wt) .one)) (.lt (.var zt) z1) (.lt (.var wt) z1)
                  rfl rfl rfl fun ρ L h1 h2 => by
                    dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
              refine v0CutW _ hwt_z1 (by v0m) ?_
              refine v0CutW _ (vlReachInv_useB R aTerm sTerm (.var z) (.var wt) (.var wu)) (by v0m) ?_
              refine v0Cut1 (.mem (layIdx AL (.var wt) (layIdx aTerm (.var wt) (.var wu))) R)
                (v0IffMP _ _ (v0Hyp _) (v0Hyp _)) ?_
              refine v0CutW (.mem (layIdx AL (.add (.var wt) .one) x) R)
                (vlConnLay_introR E EL R idxVar aTerm sTerm (.var wt) (.var zt) (.var zv)
                  (.var wt) (.var wu) hidx) (by v0m) ?_
              refine v0Cut1 (.eq (layIdx AL (.add (.var wt) .one) x) (layIdx AL (.var zt) x))
                (v0Arith1 (.eq (.var zt) (.add (.var wt) .one))
                  (.eq (layIdx AL (.add (.var wt) .one) x) (layIdx AL (.var zt) x)) rfl rfl
                  fun ρ L h1 => by dsimp only [layIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
                (v0CutW (.mem (layIdx AL (.var zt) x) R) (v0MemEq _ _ R) (by v0m)
                  (v0IffMPR _ _ (v0Hyp ((SigmaB0Form.mem (layIdx AL (.var z) x) R).iff
                    (.mem (layIdx AL (.var zt) x) R))) (v0Hyp (.mem (layIdx AL (.var zt) x) R))))))
          (v0WL (vlConnLay_introL EL R aTerm sTerm (.var z) (.var zt) (.var zv)) (by v0m))
      exact v0CutW _ hStepIff (by v0m)
        (v0WL (v0IffTrans (.mem (layIdx AL z1 x) R) (.mem (layIdx AL (.var z) x) R)
          (.mem (layIdx AL (.var zt) x) R)) (by v0m))

private def vlReachInv_at (E EL R idxVar : Nat) (aTerm sTerm dTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    V0ExtProof [connForm EL R AL sTerm, vlDefEL E EL idxVar aTerm sTerm]
      [vlReachInv R aTerm sTerm dTerm] := by
  let AL := pathLenTerm aTerm sTerm
  let Γ0 : List SigmaB0Form := [connForm EL R AL sTerm, vlDefEL E EL idxVar aTerm sTerm]
  let P : TermPredForm :=
    { boundVar := idxVar + 4
      pred := vlReachInv R aTerm sTerm
      pred_maxVar := fun t => by
        dsimp only [vlReachInv, pathLenTerm, layIdx, SigmaB0Form.iff, SigmaB0Form.imp,
          SigmaB0Form.maxVar, NumTerm.maxVar]
        repeat first | apply Nat.max_le.mpr; constructor | omega
      pred_shape := fun C s₁ s₂ t₁ t₂ hf ht =>
        vlReachInv_shape R aTerm sTerm (fun x hx => hf x (by omega)) ht }
  exact v0IndPred P Γ0 [] dTerm (vlReachInv_base E EL R idxVar aTerm sTerm) fun z hz => by
    clear hz
    exact vlReachInv_step E EL R idxVar z aTerm sTerm hidx

private abbrev vlDefW (W R idxVar : Nat) (aTerm sTerm : NumTerm) : SigmaB0Form :=
  let AL := pathLenTerm aTerm sTerm
  .bAll idxVar AL (.iff (.mem (.var idxVar) W) (.mem (layIdx AL sTerm (.var idxVar)) R))

private def vlW_iff_diag (W R idxVar : Nat) (aTerm sTerm tTerm vTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [vlDefW W R idxVar aTerm sTerm, vlReachInv R aTerm sTerm sTerm,
      .lt tTerm qTerm, .lt vTerm aTerm]
      [SigmaB0Form.iff (.mem (layIdx aTerm tTerm vTerm) W)
        (.mem (layIdx AL tTerm (layIdx aTerm tTerm vTerm)) R)] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x := layIdx aTerm tTerm vTerm
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let Pw : BndParamPred b0 :=
    { atTerm := fun it => .iff (.mem it W) (.mem (layIdx AL sTerm it) R)
      shape := fun hf hit => by
        have hAL1 := evalSub_term_of_le AL hAL_le hf
        have hs1 := evalSub_term_of_le sTerm (Nat.le_max_right _ _) hf
        exact sameArithShapeEnv_iff ⟨rfl, hit⟩
          ⟨rfl, fun ρ L hC => by
            dsimp only [layIdx, evalSub, NumTerm.evalLen] at hAL1 hs1 hit ⊢
            rw [hs1 ρ L hC, hAL1 ρ L hC, hit ρ L hC]⟩ }
  have hs_q : V0ExtProof [] [.lt sTerm qTerm] :=
    v0ArithTrue (.lt sTerm qTerm) rfl fun _ _ => by
      dsimp only [qTerm, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)
  refine v0Cut0 _ hs_q (v0CutW (.lt x AL) (v0_pair_lt tTerm vTerm qTerm aTerm) (by v0m) ?_)
  refine v0CutW _ (vlReachInv_useB R aTerm sTerm sTerm tTerm vTerm) (by v0m) ?_
  have huse : V0ExtProof [vlDefW W R idxVar aTerm sTerm, .lt x AL,
      .iff (.mem (layIdx AL sTerm x) R) (.mem (layIdx AL tTerm x) R)]
      [SigmaB0Form.iff (.mem x W) (.mem (layIdx AL tTerm x) R)] :=
    bAllL_p idxVar hidx AL x Pw (v0Hyp (.lt x AL))
      (v0WL (v0IffTrans (.mem x W) (.mem (layIdx AL sTerm x) R) (.mem (layIdx AL tTerm x) R))
        (by v0m))
  exact v0WL huse (by v0m)

private def vlDerivePathV0 (E EL R W idxVar : Nat) (aTerm sTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    V0ExtProof [vlDefW W R idxVar aTerm sTerm, connForm EL R AL sTerm,
      vlDefEL E EL idxVar aTerm sTerm]
      [pathForm E W aTerm sTerm] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let t0 := b0 + 1; let v0 := t0 + 1; let u0 := v0 + 1
  refine v0CutW _ (vlReachInv_at E EL R idxVar aTerm sTerm sTerm hidx) (by v0m) ?_
  dsimp only [pathForm]
  refine .andR _ _ ?_ ?_
  · let Pv0 : BndParamPred b0 :=
      { atTerm := fun vt => .iff (.mem vt W) (.eq vt .zero)
        shape := fun _ hvt => sameArithShapeEnv_iff ⟨rfl, hvt⟩
          fun ρ L hC => by show evalSub _ ρ L _ = 0 ↔ evalSub _ ρ L _ = 0; rw [hvt ρ L hC] }
    refine bAllR_p v0 (by dsimp only [v0, t0]; omega) aTerm Pv0 (idxVar + 2) fun zv _ => ?_
    let x0 := layIdx aTerm .zero (.var zv)
    have h0_q : V0ExtProof [] [.lt .zero qTerm] :=
      v0ArithTrue (.lt .zero qTerm) rfl fun _ _ => by
        dsimp only [qTerm, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)
    have hx0_lt : V0ExtProof [.lt .zero qTerm, .lt (.var zv) aTerm] [.lt x0 AL] :=
      v0_pair_lt .zero (.var zv) qTerm aTerm
    have hMemW : V0ExtProof [] [SigmaB0Form.iff (.mem (.var zv) W) (.mem x0 W)] :=
      v0Cut0 (.eq (.var zv) x0)
        (v0ArithTrue (.eq (.var zv) x0) rfl fun _ _ => by simp [x0, layIdx, satArithAtom, NumTerm.evalLen])
        (v0WL (v0MemIffEq _ _ W) (by v0m))
    have hMemR0 : V0ExtProof [] [SigmaB0Form.iff (.mem (layIdx AL .zero x0) R) (.mem x0 R)] :=
      v0Cut0 (.eq (layIdx AL .zero x0) x0)
        (v0ArithTrue (.eq (layIdx AL .zero x0) x0) rfl fun _ _ => by
          simp [layIdx, satArithAtom, NumTerm.evalLen])
        (v0WL (v0MemIffEq _ _ R) (by v0m))
    have hEq0 : V0ExtProof [] [SigmaB0Form.iff (.eq x0 .zero) (.eq (.var zv) .zero)] :=
      v0IffR _ _
        (v0Arith1 (.eq x0 .zero) (.eq (.var zv) .zero) rfl rfl
          fun ρ L h1 => by dsimp only [x0, layIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (v0Arith1 (.eq (.var zv) .zero) (.eq x0 .zero) rfl rfl
          fun ρ L h1 => by dsimp only [x0, layIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
    exact v0Cut0 _ h0_q (v0CutW _ hx0_lt (by v0m) (v0Cut0 _ hMemW (v0Cut0 _ hMemR0 (v0Cut0 _ hEq0
      (v0CutW _ (vlW_iff_diag W R idxVar aTerm sTerm .zero (.var zv) hidx) (by v0m)
        (v0CutW _ (v0_conn_base EL R AL sTerm x0) (by v0m)
          (v0WL (buildV0ExtTT
            (v0EnvOf [.mem (.var zv) W, .mem x0 W, .mem (layIdx AL .zero x0) R,
              .mem x0 R, .eq x0 .zero, .eq (.var zv) .zero]) 6
            [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 2) (.atom 3),
             .iff (.atom 3) (.atom 4), .iff (.atom 4) (.atom 5)]
            [.iff (.atom 0) (.atom 5)] rfl) (by v0m))))))))
  · let mkStep (tt vt : NumTerm) : SigmaB0Form :=
      let u := max b0 (max tt.maxVar vt.maxVar) + 1
      .iff (.mem (.add (.mul (.add tt .one) aTerm) vt) W)
        (.bEx u aTerm
          (.and (.mem (.add (.mul tt aTerm) (.var u)) W)
            (detEdgeForm E aTerm (.var u) vt)))
    have hStepShape : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {tt1 tt2 vt1 vt2 : NumTerm},
        (∀ x ≤ b0, ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
        (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L tt1 = evalSub s₂ ρ L tt2) →
        (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vt1 = evalSub s₂ ρ L vt2) →
        SameArithShapeEnv C s₁ s₂ (mkStep tt1 vt1) (mkStep tt2 vt2) := by
      intro C s₁ s₂ tt1 tt2 vt1 vt2 hf htt hvt
      let u1 := max b0 (max tt1.maxVar vt1.maxVar) + 1
      let u2 := max b0 (max tt2.maxVar vt2.maxVar) + 1
      have ha := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf
      dsimp only [mkStep]
      refine sameArithShapeEnv_iff
        ⟨rfl, fun ρ L hC => by
          dsimp only [evalSub, NumTerm.evalLen] at ha htt hvt ⊢
          rw [htt ρ L hC, ha ρ L hC, hvt ρ L hC]⟩
        (shape_bEx_fresh b0 u1 u2 (by dsimp only [u1]; omega) (by dsimp only [u2]; omega)
          aTerm aTerm _ _ hf ha fun su hf1 huy => by
            have ha1 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1
            have htt1 := evalSub_lift_upd u1 u2 su htt (by dsimp only [u1]; omega)
              (by dsimp only [u2]; omega)
            have hvt1 := evalSub_lift_upd u1 u2 su hvt (by dsimp only [u1]; omega)
              (by dsimp only [u2]; omega)
            exact ⟨⟨rfl, fun ρ L hC => by
                have e1 := htt1 ρ L hC; have e2 := ha1 ρ L hC; have e3 := huy ρ L hC
                dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢
                rw [e1, e2, e3]⟩,
              sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha1 huy hvt1⟩)
    let Pt : BndParamPred b0 :=
      { atTerm := fun tt =>
          let vy := max b0 tt.maxVar + 1
          .bAll vy aTerm (mkStep tt (.var vy))
        shape := fun {_ _ _ tt1 tt2} hf htt => by
          let vy1 := max b0 tt1.maxVar + 1; let vy2 := max b0 tt2.maxVar + 1
          exact shape_bAll_fresh b0 vy1 vy2 (by dsimp only [vy1]; omega) (by dsimp only [vy2]; omega)
            aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf)
            fun sy hf1 hvt => hStepShape hf1
              (evalSub_lift_upd vy1 vy2 sy htt (by dsimp only [vy1]; omega)
                (by dsimp only [vy2]; omega))
              hvt }
    have hPt0 : Pt.atTerm (.var t0) =
        .bAll v0 aTerm
          (.iff (.mem (.add (.mul (.add (.var t0) .one) aTerm) (.var v0)) W)
            (.bEx u0 aTerm
              (.and (.mem (.add (.mul (.var t0) aTerm) (.var u0)) W)
                (detEdgeForm E aTerm (.var u0) (.var v0))))) := by
      have hv_eq : max b0 (NumTerm.var t0).maxVar + 1 = v0 := by
        dsimp only [v0, t0, NumTerm.maxVar]; omega
      have hu_eq : max b0 (max (NumTerm.var t0).maxVar (NumTerm.var v0).maxVar) + 1 = u0 := by
        dsimp only [u0, v0, t0, NumTerm.maxVar]; omega
      dsimp only [Pt, mkStep]; rw [hv_eq, hu_eq]
    rw [← hPt0]
    refine bAllR_p t0 (by dsimp only [t0]; omega) sTerm Pt (idxVar + 2) fun zt hzt => ?_
    let v1 := max b0 (NumTerm.var zt).maxVar + 1
    let Pv : BndParamPred (max b0 zt) :=
      { atTerm := fun vt => mkStep (.var zt) vt
        shape := fun hf hvt => hStepShape
          (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
          (evalSub_term_of_le (.var zt) (Nat.le_max_right _ _) hf) hvt }
    refine bAllR_p v1 (by dsimp only [v1, NumTerm.maxVar]; omega) aTerm Pv (zt + 2) fun zv hzv => ?_
    let t1_s := NumTerm.add (.var zt) .one
    let u1 := max b0 (max (NumTerm.var zt).maxVar (NumTerm.var zv).maxVar) + 1
    let bTV := max b0 (max zt zv)
    let Pu : BndParamPred bTV :=
      { atTerm := fun ut =>
          .and (.mem (layIdx aTerm (.var zt) ut) W) (detEdgeForm E aTerm ut (.var zv))
        shape := fun hf hut => by
          have ha1 := evalSub_term_of_le aTerm
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf
          have hzt1 := evalSub_term_of_le (.var zt)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
          have hzv1 := evalSub_term_of_le (.var zv)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf
          exact ⟨⟨rfl, fun ρ L hC => by
              dsimp only [layIdx, evalSub, NumTerm.evalLen] at ha1 hzt1 hut ⊢
              rw [hzt1 ρ L hC, ha1 ρ L hC, hut ρ L hC]⟩,
            sameArithShapeEnv_detEdge E _ _ aTerm aTerm _ _ _ _ ha1 hut hzv1⟩ }
    have hzt_q : V0ExtProof [.lt (.var zt) sTerm] [.lt (.var zt) qTerm] :=
      v0Arith1 (.lt (.var zt) sTerm) (.lt (.var zt) qTerm) rfl rfl
        fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
    have ht1_q : V0ExtProof [.lt (.var zt) sTerm] [.lt t1_s qTerm] :=
      v0Arith1 (.lt (.var zt) sTerm) (.lt t1_s qTerm) rfl rfl
        fun ρ L h1 => by dsimp only [t1_s, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
    refine v0CutW _ hzt_q (by v0m) (v0CutW _ ht1_q (by v0m) ?_)
    refine v0CutW _ (vlReachInv_at E EL R idxVar aTerm sTerm (.var zt) hidx) (by v0m) ?_
    refine v0CutW _ (vlW_iff_diag W R idxVar aTerm sTerm t1_s (.var zv) hidx) (by v0m) ?_
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 (.mem (layIdx AL t1_s (layIdx aTerm t1_s (.var zv))) R)
        (v0IffMP (.mem (layIdx aTerm t1_s (.var zv)) W)
          (.mem (layIdx AL t1_s (layIdx aTerm t1_s (.var zv))) R) (v0Hyp _) (v0Hyp _)) ?_
      exact vlConnLay_elim E EL R idxVar aTerm sTerm (.var zt) t1_s (.var zv) hidx (zv + 4)
        (by v0m) (by v0m) (v0Hyp (.lt (.var zt) sTerm)) (v0Hyp (.lt t1_s qTerm))
        (v0Hyp (.lt (.var zv) aTerm)) (v0Hyp _)
        (v0CutW (.le t1_s (.var zt)) (vlReachInv_useA R aTerm sTerm (.var zt) t1_s (.var zv))
          (by v0m)
          (v0W (v0ArithFalse (.le t1_s (.var zt)) rfl fun ρ _ => by
            dsimp only [t1_s, satArithAtom, NumTerm.evalLen]; exact decide_eq_false (by omega))
            (by v0m) (by v0m)))
        (fun wt wu _ _ => by
          have hwt_eq : V0ExtProof [.eq t1_s (.add (.var wt) .one)] [.eq (.var wt) (.var zt)] :=
            v0Arith1 (.eq t1_s (.add (.var wt) .one)) (.eq (.var wt) (.var zt)) rfl rfl
              fun ρ L h1 => by dsimp only [t1_s, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hMemZ : V0ExtProof [.eq (.var wt) (.var zt),
              .mem (layIdx AL (.var zt) (layIdx aTerm (.var wt) (.var wu))) R]
              [.mem (layIdx AL (.var zt) (layIdx aTerm (.var zt) (.var wu))) R] :=
            v0Cut1 (.eq (layIdx AL (.var zt) (layIdx aTerm (.var wt) (.var wu)))
                (layIdx AL (.var zt) (layIdx aTerm (.var zt) (.var wu))))
              (v0Arith1 (.eq (.var wt) (.var zt))
                (.eq (layIdx AL (.var zt) (layIdx aTerm (.var wt) (.var wu)))
                  (layIdx AL (.var zt) (layIdx aTerm (.var zt) (.var wu)))) rfl rfl
                fun ρ L h1 => by dsimp only [layIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
              (v0WL (v0MemEq _ _ R) (by v0m))
          refine v0CutW _ hwt_eq (by v0m) (v0CutW _ hMemZ (by v0m) ?_)
          refine v0CutW _ (vlW_iff_diag W R idxVar aTerm sTerm (.var zt) (.var wu) hidx) (by v0m) ?_
          exact bExR_p u1 (by dsimp only [u1, bTV, NumTerm.maxVar]; omega) aTerm (.var wu) Pu
            (v0Hyp (.lt (.var wu) aTerm))
            (.andR _ _ (v0IffMPR (.mem (layIdx aTerm (.var zt) (.var wu)) W)
                (.mem (layIdx AL (.var zt) (layIdx aTerm (.var zt) (.var wu))) R) (v0Hyp _) (v0Hyp _))
              (v0Hyp (detEdgeForm E aTerm (.var wu) (.var zv)))))
    · change V0ExtProof (.bEx u1 aTerm (Pu.atTerm (.var u1)) :: _) _
      refine bExL_p u1 (by dsimp only [u1, bTV, NumTerm.maxVar]; omega) aTerm Pu (zv + 4) fun zu _ => ?_
      refine v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0CutW _ (vlW_iff_diag W R idxVar aTerm sTerm (.var zt) (.var zu) hidx) (by v0m) ?_
      refine v0Cut1 (.mem (layIdx AL (.var zt) (layIdx aTerm (.var zt) (.var zu))) R)
        (v0IffMP (.mem (layIdx aTerm (.var zt) (.var zu)) W)
          (.mem (layIdx AL (.var zt) (layIdx aTerm (.var zt) (.var zu))) R) (v0Hyp _) (v0Hyp _)) ?_
      have ht1_refl : V0ExtProof [] [.eq t1_s (.add (.var zt) .one)] :=
        v0ArithTrue (.eq t1_s (.add (.var zt) .one)) rfl fun _ _ => by
          simp [t1_s, satArithAtom, NumTerm.evalLen]
      refine v0Cut0 _ ht1_refl ?_
      refine v0CutW _ (vlConnLay_introR E EL R idxVar aTerm sTerm (.var zt) t1_s (.var zv)
          (.var zt) (.var zu) hidx) (by v0m) ?_
      exact v0IffMPR (.mem (layIdx aTerm t1_s (.var zv)) W)
        (.mem (layIdx AL t1_s (layIdx aTerm t1_s (.var zv))) R) (v0Hyp _) (v0Hyp _)

/-- **Syntactic Derivation of `PATH` inside `VNL` (`vl_derives_path_in_vnl`):**
Derives `∃ P ≤ (s + 1) * a, pathForm E P a s` inside `VNL` via `CONN` on the `(s + 1) * a`-vertex
time-layered functional DAG of `detEdgeForm E a`. -/
def vl_derives_path_in_vnl (E P : Nat) (aTerm sTerm : NumTerm) (hEP : E ≠ P)
    (hPa : aTerm.hasStrVar P = false) (hPs : sTerm.hasStrVar P = false) :
    VNLProof [] [] [.bExStr P (pathLenTerm aTerm sTerm) (pathForm E P aTerm sTerm)] := by
  let bStr := max (max E P) (max (numTermMaxStrVar aTerm) (numTermMaxStrVar sTerm))
  let EL := bStr + 1; let R := EL + 1; let W := R + 1
  let AL := pathLenTerm aTerm sTerm
  let idxVar := max aTerm.maxVar sTerm.maxVar + 1
  have hEL_a : aTerm.hasStrVar EL = false := numTerm_hasStrVar_of_gt aTerm (by dsimp only [EL, bStr]; omega)
  have hEL_s : sTerm.hasStrVar EL = false := numTerm_hasStrVar_of_gt sTerm (by dsimp only [EL, bStr]; omega)
  have hR_a : aTerm.hasStrVar R = false := numTerm_hasStrVar_of_gt aTerm (by dsimp only [R, EL, bStr]; omega)
  have hR_s : sTerm.hasStrVar R = false := numTerm_hasStrVar_of_gt sTerm (by dsimp only [R, EL, bStr]; omega)
  have hW_a : aTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt aTerm (by dsimp only [W, R, EL, bStr]; omega)
  have hW_s : sTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt sTerm (by dsimp only [W, R, EL, bStr]; omega)
  have hAL_EL : (pathLenTerm aTerm sTerm).hasStrVar EL = false := by
    dsimp only [pathLenTerm, NumTerm.hasStrVar]; simp [hEL_a, hEL_s]
  have hAL_R : (pathLenTerm aTerm sTerm).hasStrVar R = false := by
    dsimp only [pathLenTerm, NumTerm.hasStrVar]; simp [hR_a, hR_s]
  have hAL_W : (pathLenTerm aTerm sTerm).hasStrVar W = false := by
    dsimp only [pathLenTerm, NumTerm.hasStrVar]; simp [hW_a, hW_s]
  have hMulAL_EL : (NumTerm.mul AL AL).hasStrVar EL = false := by
    dsimp only [AL, NumTerm.hasStrVar]; simp [hAL_EL]
  have hMulAL_R : (NumTerm.mul AL AL).hasStrVar R = false := by
    dsimp only [AL, NumTerm.hasStrVar]; simp [hAL_R]
  have hMulAL_W : (NumTerm.mul AL AL).hasStrVar W = false := by
    dsimp only [AL, NumTerm.hasStrVar]; simp [hAL_W]
  have hRLen_R : (pathLenTerm AL sTerm).hasStrVar R = false := by
    dsimp only [AL, pathLenTerm, NumTerm.hasStrVar]; simp [hR_a, hR_s]
  have hRLen_W : (pathLenTerm AL sTerm).hasStrVar W = false := by
    dsimp only [AL, pathLenTerm, NumTerm.hasStrVar]; simp [hW_a, hW_s]
  have hidx_mul : (NumTerm.mul AL AL).maxVar < idxVar := by
    dsimp only [idxVar, AL, pathLenTerm, NumTerm.maxVar]; omega
  have hidx_AL : AL.maxVar < idxVar := by
    dsimp only [idxVar, AL, pathLenTerm, NumTerm.maxVar]; omega
  refine cnCompCut EL (.mul AL AL) (vlLayEdgePsi E aTerm sTerm (.var idxVar)) idxVar
    hidx_mul hMulAL_EL
    (vlLayEdgePsi_hasStrVar E EL aTerm sTerm (.var idxVar) (by dsimp only [EL, bStr]; omega)
      hEL_a hEL_s rfl)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show P ≠ EL by dsimp only [EL, bStr]; omega, hAL_EL,
        pathForm_hasStrVar E P EL aTerm sTerm (by dsimp only [EL, bStr]; omega)
          (by dsimp only [EL, bStr]; omega) hEL_a hEL_s]) ?_
  refine .cutSigmaB1 R R (pathLenTerm AL sTerm) (connForm EL R AL sTerm)
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨by dsimp only [R, EL]; omega, hMulAL_R⟩)
    hRLen_R
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      dsimp only [vlDefEL, AL, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [hAL_R, show EL ≠ R by dsimp only [R]; omega,
        vlLayEdgePsi_hasStrVar E R aTerm sTerm (.var idxVar)
          (by dsimp only [R, EL, bStr]; omega) hR_a hR_s rfl])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show P ≠ R by dsimp only [R, EL, bStr]; omega, hAL_R,
        pathForm_hasStrVar E P R aTerm sTerm (by dsimp only [R, EL, bStr]; omega)
          (by dsimp only [R, EL, bStr]; omega) hR_a hR_s])
    (Or.inl rfl)
    (.connAx rfl EL R AL sTerm (by dsimp only [R]; omega) hAL_R hR_s) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCompCut W AL (.mem (layIdx AL sTerm (.var idxVar)) R) idxVar
    hidx_AL hAL_W
    (by
      dsimp only [AL, layIdx, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [hW_s, hAL_W, show R ≠ W by dsimp only [W]; omega])
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp2
      · exact ⟨by dsimp only [W]; omega, hRLen_W⟩
      · rcases List.mem_singleton.mp hp2 with rfl
        exact ⟨by dsimp only [W, R]; omega, hMulAL_W⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ2
      · exact connForm_hasStrVar EL R W AL sTerm
          (by dsimp only [W, R]; omega) (by dsimp only [W]; omega) hAL_W hW_s
      · rcases List.mem_singleton.mp hγ2 with rfl
        dsimp only [vlDefEL, AL, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [hAL_W, show EL ≠ W by dsimp only [W, R]; omega,
          vlLayEdgePsi_hasStrVar E W aTerm sTerm (.var idxVar)
            (by dsimp only [W, R, EL, bStr]; omega) hW_a hW_s rfl])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show P ≠ W by dsimp only [W, R, EL, bStr]; omega, hAL_W,
        pathForm_hasStrVar E P W aTerm sTerm (by dsimp only [W, R, EL, bStr]; omega)
          (by dsimp only [W, R, EL, bStr]; omega) hW_a hW_s]) ?_
  refine .exStrRename P W AL (pathForm E P aTerm sTerm) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_pathForm E P W aTerm sTerm (Ne.symm hEP) hPa hPs]
  exact cnV0ExtSingle (vlDerivePathV0 E EL R W idxVar aTerm sTerm (by dsimp only [idxVar]; omega))

/-- **Syntactic Inclusion `VL ⊆ VNL`:** translates every `VLProof` into a `VNLProof` by replacing
each `pathAx` axiom instance with `vl_derives_path_in_vnl`. -/
def vl_sub_vnl {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    VLProof L Γ Δ → VNLProof L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (vl_sub_vnl π)
  | .weakL φ π => .weakL φ (vl_sub_vnl π)
  | .weakR δ π => .weakR δ (vl_sub_vnl π)
  | .contrL φ π => .contrL φ (vl_sub_vnl π)
  | .contrR δ π => .contrR δ (vl_sub_vnl π)
  | .exchL φ ψ π => .exchL φ ψ (vl_sub_vnl π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vl_sub_vnl π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vl_sub_vnl π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (vl_sub_vnl π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vl_sub_vnl p1) (vl_sub_vnl p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ (vl_sub_vnl p1) (vl_sub_vnl p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx hT .. => by cases hT
  | .pathAx _ E Y aTerm sTerm hYE hYa hYs =>
      cnLiftSingleton _ _ _ (vl_derives_path_in_vnl E Y aTerm sTerm (Ne.symm hYE) hYa hYs)
  | .connAx hT .. => by cases hT
  | .matPowAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

/-! ## Section 3: Syntactic Inclusion `VNC² ⊆ V¹` via Bottom-Up `Σ^B_1`-Induction -/

private def mpClause (E U : Nat) (aTerm qTerm pTerm uTerm vTerm : NumTerm) : SigmaB0Form :=
  let b0 := max aTerm.maxVar qTerm.maxVar
  let w := max b0 (max pTerm.maxVar (max uTerm.maxVar vTerm.maxVar)) + 1
  let twoP := NumTerm.add pTerm pTerm
  .and
    (.imp (.le qTerm pTerm)
      (.iff (.mem (matPowIdx aTerm pTerm uTerm vTerm) U)
        (.or (.eq uTerm vTerm) (.mem (.add (.mul uTerm aTerm) vTerm) E))))
    (.imp (.and (.lt .zero pTerm) (.lt pTerm qTerm))
      (.iff (.mem (matPowIdx aTerm pTerm uTerm vTerm) U)
        (.bEx w aTerm
          (.and (.mem (matPowIdx aTerm twoP uTerm (.var w)) U)
            (.mem (matPowIdx aTerm twoP (.var w) vTerm) U)))))

private theorem mpClause_shape (E U : Nat) (aTerm qTerm : NumTerm)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {p₁ p₂ u₁ u₂ v₁ v₂ : NumTerm}
    (hf : ∀ y ≤ max aTerm.maxVar qTerm.maxVar, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂
      (mpClause E U aTerm qTerm p₁ u₁ v₁) (mpClause E U aTerm qTerm p₂ u₂ v₂) := by
  let b0 := max aTerm.maxVar qTerm.maxVar
  let w1 := max b0 (max p₁.maxVar (max u₁.maxVar v₁.maxVar)) + 1
  let w2 := max b0 (max p₂.maxVar (max u₂.maxVar v₂.maxVar)) + 1
  have ha := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf
  have hq := evalSub_term_of_le qTerm (Nat.le_max_right _ _) hf
  have hcell : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (matPowIdx aTerm p₁ u₁ v₁) = evalSub s₂ ρ L (matPowIdx aTerm p₂ u₂ v₂) :=
    fun ρ L hC => by
      dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at ha hp hu hv ⊢
      rw [hp ρ L hC, ha ρ L hC, hu ρ L hC, hv ρ L hC]
  dsimp only [mpClause]
  refine ⟨⟨fun ρ L hC => by
      show evalSub s₁ ρ L qTerm ≤ evalSub s₁ ρ L p₁ ↔ evalSub s₂ ρ L qTerm ≤ evalSub s₂ ρ L p₂
      rw [hq ρ L hC, hp ρ L hC],
    sameArithShapeEnv_iff ⟨rfl, hcell⟩
      ⟨fun ρ L hC => by
        show evalSub s₁ ρ L u₁ = evalSub s₁ ρ L v₁ ↔ evalSub s₂ ρ L u₂ = evalSub s₂ ρ L v₂
        rw [hu ρ L hC, hv ρ L hC],
       ⟨rfl, fun ρ L hC => by
        dsimp only [evalSub, NumTerm.evalLen] at ha hu hv ⊢
        rw [hu ρ L hC, ha ρ L hC, hv ρ L hC]⟩⟩⟩,
    ⟨⟨fun ρ L hC => by
        show 0 < evalSub s₁ ρ L p₁ ↔ 0 < evalSub s₂ ρ L p₂
        rw [hp ρ L hC],
      fun ρ L hC => by
        show evalSub s₁ ρ L p₁ < evalSub s₁ ρ L qTerm ↔ evalSub s₂ ρ L p₂ < evalSub s₂ ρ L qTerm
        rw [hp ρ L hC, hq ρ L hC]⟩,
     sameArithShapeEnv_iff ⟨rfl, hcell⟩
       (shape_bEx_fresh b0 w1 w2 (by dsimp only [w1]; omega) (by dsimp only [w2]; omega)
         aTerm aTerm _ _ hf ha fun sw hf1 hsw => by
           have ha1 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1
           have hp1 := evalSub_lift_upd w1 w2 sw hp (by dsimp only [w1]; omega)
             (by dsimp only [w2]; omega)
           have hu1 := evalSub_lift_upd w1 w2 sw hu (by dsimp only [w1]; omega)
             (by dsimp only [w2]; omega)
           have hv1 := evalSub_lift_upd w1 w2 sw hv (by dsimp only [w1]; omega)
             (by dsimp only [w2]; omega)
           exact ⟨⟨rfl, fun ρ L hC => by
               have e1 := hp1 ρ L hC; have e2 := ha1 ρ L hC
               have e3 := hu1 ρ L hC; have e4 := hsw ρ L hC
               dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
               rw [e1, e2, e3, e4]⟩,
             ⟨rfl, fun ρ L hC => by
               have e1 := hp1 ρ L hC; have e2 := ha1 ρ L hC
               have e3 := hsw ρ L hC; have e4 := hv1 ρ L hC
               dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
               rw [e1, e2, e3, e4]⟩⟩)⟩⟩

private def mpBody3 (E U : Nat) (aTerm qTerm kTerm pTerm uTerm vTerm : NumTerm) : SigmaB0Form :=
  .imp (.le (.add qTerm qTerm) (.add pTerm kTerm))
    (mpClause E U aTerm qTerm pTerm uTerm vTerm)

private def mpBody2 (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm pTerm uTerm : NumTerm) :
    SigmaB0Form :=
  let vy := max x (max pTerm.maxVar uTerm.maxVar) + 1
  .bAll vy aTerm (mpBody3 E U aTerm qTerm kTerm pTerm uTerm (.var vy))

private def mpBody1 (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm pTerm : NumTerm) :
    SigmaB0Form :=
  let uy := max x pTerm.maxVar + 1
  .bAll uy aTerm (mpBody2 E U aTerm qTerm x kTerm pTerm (.var uy))

private def mpPref (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm : NumTerm) :
    SigmaB0Form :=
  let p0 := x + 2; let u0 := x + 3; let v0 := x + 4
  let twoQ := NumTerm.add qTerm qTerm
  .bAll p0 twoQ (.bAll u0 aTerm (.bAll v0 aTerm
    (.imp (.le twoQ (.add (.var p0) kTerm))
      (mpClause E U aTerm qTerm (.var p0) (.var u0) (.var v0)))))

private theorem mpPref_eq_bAll (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm : NumTerm) :
    mpPref E U aTerm qTerm x kTerm =
      .bAll (x + 2) (.add qTerm qTerm) (mpBody1 E U aTerm qTerm x kTerm (.var (x + 2))) := by
  have hu : max x (NumTerm.var (x + 2)).maxVar + 1 = x + 3 := by
    dsimp only [NumTerm.maxVar]; omega
  have hv : max x (max (NumTerm.var (x + 2)).maxVar (NumTerm.var (x + 3)).maxVar) + 1 = x + 4 := by
    dsimp only [NumTerm.maxVar]; omega
  dsimp only [mpPref, mpBody1, mpBody2, mpBody3]
  rw [hu, hv]

private theorem mpPref_hasStrVar (E U Z : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm : NumTerm)
    (hZE : Z ≠ E) (hZU : Z ≠ U)
    (hZa : aTerm.hasStrVar Z = false) (hZq : qTerm.hasStrVar Z = false)
    (hZk : kTerm.hasStrVar Z = false) :
    (mpPref E U aTerm qTerm x kTerm).hasStrVar Z = false := by
  dsimp only [mpPref, mpClause, matPowIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZq, hZk, Ne.symm hZE, Ne.symm hZU]

private theorem mpPref_renameStr (E Y Z : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm : NumTerm)
    (hYE : Y ≠ E) (hYa : aTerm.hasStrVar Y = false) (hYq : qTerm.hasStrVar Y = false)
    (hYk : kTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (mpPref E Y aTerm qTerm x kTerm) = mpPref E Z aTerm qTerm x kTerm := by
  have ha := numTermRenameStr_unused Y Z aTerm hYa
  have hq := numTermRenameStr_unused Y Z qTerm hYq
  have hk := numTermRenameStr_unused Y Z kTerm hYk
  dsimp only [mpPref, mpClause, matPowIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [ha, hq, hk, Ne.symm hYE]

private theorem mpPref_subst_shape (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm : NumTerm)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hk : kTerm.maxVar ≤ x + 1) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x kTerm) NumTerm.var
      (mpPref E U aTerm qTerm x (.var x)) (mpPref E U aTerm qTerm x kTerm) := by
  let b0 := max aTerm.maxVar qTerm.maxVar
  let p0 := x + 2; let u0 := x + 3; let v0 := x + 4
  let twoQ := NumTerm.add qTerm qTerm
  have htwoQ_lt : twoQ.maxVar < x := by dsimp only [twoQ, NumTerm.maxVar]; omega
  have ha_lt : aTerm.maxVar < x := by omega
  dsimp only [mpPref]
  refine ⟨fun ρ L _ => by rw [evalSub_upd_lt twoQ htwoQ_lt], fun sp => ?_⟩
  refine ⟨fun ρ L _ => by
      rw [evalSub_upd_lt aTerm (by omega),
          evalSub_upd_lt aTerm ha_lt,
          evalSub_upd_lt aTerm (by omega)],
    fun su => ?_⟩
  refine ⟨fun ρ L _ => by
      rw [evalSub_upd_lt aTerm (by omega),
          evalSub_upd_lt aTerm (by omega),
          evalSub_upd_lt aTerm ha_lt,
          evalSub_upd_lt aTerm (by omega),
          evalSub_upd_lt aTerm (by omega)],
    fun sv => ?_⟩
  let sL := updateEnv (updateEnv (updateEnv (updateEnv NumTerm.var x kTerm) p0 sp) u0 su) v0 sv
  let sR := updateEnv (updateEnv (updateEnv NumTerm.var p0 sp) u0 su) v0 sv
  have hf : ∀ y ≤ b0, ∀ ρ L, satArithList [] ρ L → (sL y).evalLen ρ L = (sR y).evalLen ρ L :=
    fun y hy _ _ _ => by
      dsimp only [sL, sR]
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
          updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
          updateEnv_ne _ _ (by omega)]
  have hp : ∀ ρ L, satArithList [] ρ L → evalSub sL ρ L (.var p0) = evalSub sR ρ L (.var p0) :=
    fun _ _ _ => by
      dsimp only [evalSub, NumTerm.evalLen, sL, sR]
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same,
          updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
  have hu : ∀ ρ L, satArithList [] ρ L → evalSub sL ρ L (.var u0) = evalSub sR ρ L (.var u0) :=
    fun _ _ _ => by
      dsimp only [evalSub, NumTerm.evalLen, sL, sR]
      rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same]
  have hv : ∀ ρ L, satArithList [] ρ L → evalSub sL ρ L (.var v0) = evalSub sR ρ L (.var v0) :=
    fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen, sL, sR]; rw [updateEnv_same, updateEnv_same]
  refine ⟨fun ρ L hC => ?_, mpClause_shape E U aTerm qTerm hf hp hu hv⟩
  have hqL : evalSub sL ρ L twoQ = twoQ.evalLen ρ L := by
    dsimp only [sL]
    rw [evalSub_upd_lt twoQ (by dsimp only [v0]; omega),
        evalSub_upd_lt twoQ (by dsimp only [u0]; omega),
        evalSub_upd_lt twoQ (by dsimp only [p0]; omega),
        evalSub_upd_lt twoQ htwoQ_lt]; rfl
  have hqR : evalSub sR ρ L twoQ = twoQ.evalLen ρ L := by
    dsimp only [sR]
    rw [evalSub_upd_lt twoQ (by dsimp only [v0]; omega),
        evalSub_upd_lt twoQ (by dsimp only [u0]; omega),
        evalSub_upd_lt twoQ (by dsimp only [p0]; omega)]; rfl
  have hxL : evalSub sL ρ L (.var x) = kTerm.evalLen ρ L := by
    dsimp only [evalSub, NumTerm.evalLen, sL]
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
        updateEnv_ne _ _ (by omega), updateEnv_same]
  have hkR : evalSub sR ρ L kTerm = kTerm.evalLen ρ L := by
    dsimp only [sR]
    rw [evalSub_upd_lt kTerm (by dsimp only [v0]; omega),
        evalSub_upd_lt kTerm (by dsimp only [u0]; omega),
        evalSub_upd_lt kTerm (by dsimp only [p0]; omega)]; rfl
  have hp0 := hp ρ L hC
  show evalSub sL ρ L twoQ ≤ evalSub sL ρ L (.var p0) + evalSub sL ρ L (.var x) ↔
    evalSub sR ρ L twoQ ≤ evalSub sR ρ L (.var p0) + evalSub sR ρ L kTerm
  rw [hqL, hqR, hxL, hkR, hp0]

private theorem mpBody3_shape (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm : NumTerm)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hk : kTerm.maxVar ≤ x)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {p₁ p₂ u₁ u₂ v₁ v₂ : NumTerm}
    (hf : ∀ y ≤ x, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂
      (mpBody3 E U aTerm qTerm kTerm p₁ u₁ v₁) (mpBody3 E U aTerm qTerm kTerm p₂ u₂ v₂) := by
  have hq := evalSub_term_of_le qTerm (by omega) hf
  have hk' := evalSub_term_of_le kTerm hk hf
  exact ⟨fun ρ L hC => by
      show evalSub s₁ ρ L qTerm + evalSub s₁ ρ L qTerm ≤ evalSub s₁ ρ L p₁ + evalSub s₁ ρ L kTerm ↔
        evalSub s₂ ρ L qTerm + evalSub s₂ ρ L qTerm ≤ evalSub s₂ ρ L p₂ + evalSub s₂ ρ L kTerm
      rw [hq ρ L hC, hp ρ L hC, hk' ρ L hC],
    mpClause_shape E U aTerm qTerm (fun y hy => hf y (by omega)) hp hu hv⟩

private theorem mpBody2_shape (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm : NumTerm)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hk : kTerm.maxVar ≤ x)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {p₁ p₂ u₁ u₂ : NumTerm}
    (hf : ∀ y ≤ x, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) :
    SameArithShapeEnv C s₁ s₂
      (mpBody2 E U aTerm qTerm x kTerm p₁ u₁) (mpBody2 E U aTerm qTerm x kTerm p₂ u₂) := by
  let v1 := max x (max p₁.maxVar u₁.maxVar) + 1
  let v2 := max x (max p₂.maxVar u₂.maxVar) + 1
  exact shape_bAll_fresh x v1 v2 (by dsimp only [v1]; omega) (by dsimp only [v2]; omega)
    aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (by omega) hf) fun sv hf1 hsv =>
      mpBody3_shape E U aTerm qTerm x kTerm hx hk hf1
        (evalSub_lift_upd v1 v2 sv hp (by dsimp only [v1]; omega) (by dsimp only [v2]; omega))
        (evalSub_lift_upd v1 v2 sv hu (by dsimp only [v1]; omega) (by dsimp only [v2]; omega))
        hsv

private theorem mpBody1_shape (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat) (kTerm : NumTerm)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hk : kTerm.maxVar ≤ x)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {p₁ p₂ : NumTerm}
    (hf : ∀ y ≤ x, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂) :
    SameArithShapeEnv C s₁ s₂
      (mpBody1 E U aTerm qTerm x kTerm p₁) (mpBody1 E U aTerm qTerm x kTerm p₂) := by
  let u1 := max x p₁.maxVar + 1
  let u2 := max x p₂.maxVar + 1
  exact shape_bAll_fresh x u1 u2 (by dsimp only [u1]; omega) (by dsimp only [u2]; omega)
    aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (by omega) hf) fun su hf1 hsu =>
      mpBody2_shape E U aTerm qTerm x kTerm hx hk hf1
        (evalSub_lift_upd u1 u2 su hp (by dsimp only [u1]; omega) (by dsimp only [u2]; omega))
        hsu

private def mpIntroPref {Γ : List SigmaB0Form} (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (kTerm : NumTerm) (hx : max aTerm.maxVar qTerm.maxVar < x) (hk : kTerm.maxVar ≤ x) (bnd : Nat)
    (hBody : ∀ zp zu zv : Nat, bnd < zp → zp < zu → zu < zv →
      V0ExtProof (.lt (.var zp) (.add qTerm qTerm) :: .lt (.var zu) aTerm ::
        .lt (.var zv) aTerm :: .le (.add qTerm qTerm) (.add (.var zp) kTerm) :: Γ)
        [mpClause E U aTerm qTerm (.var zp) (.var zu) (.var zv)]) :
    V0ExtProof Γ [mpPref E U aTerm qTerm x kTerm] := by
  let twoQ := NumTerm.add qTerm qTerm
  let Pp : BndParamPred x :=
    { atTerm := fun pt => mpBody1 E U aTerm qTerm x kTerm pt
      shape := mpBody1_shape E U aTerm qTerm x kTerm hx hk }
  rw [mpPref_eq_bAll]
  refine bAllR_p (x + 2) (by omega) twoQ Pp (max bnd x + 2) fun zp hzp => ?_
  let u1 := max x (NumTerm.var zp).maxVar + 1
  let Pu : BndParamPred (max x zp) :=
    { atTerm := fun ut => mpBody2 E U aTerm qTerm x kTerm (.var zp) ut
      shape := fun hf hut => mpBody2_shape E U aTerm qTerm x kTerm hx hk
        (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (evalSub_term_of_le (.var zp) (Nat.le_max_right _ _) hf) hut }
  refine bAllR_p u1 (by dsimp only [u1, NumTerm.maxVar]; omega) aTerm Pu (zp + 2) fun zu hzu => ?_
  let v1 := max x (max (NumTerm.var zp).maxVar (NumTerm.var zu).maxVar) + 1
  let Pv : BndParamPred (max x (max zp zu)) :=
    { atTerm := fun vt => mpBody3 E U aTerm qTerm kTerm (.var zp) (.var zu) vt
      shape := fun hf hvt => mpBody3_shape E U aTerm qTerm x kTerm hx hk
        (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (evalSub_term_of_le (.var zp)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
        (evalSub_term_of_le (.var zu)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf) hvt }
  refine bAllR_p v1 (by dsimp only [v1, NumTerm.maxVar]; omega) aTerm Pv (zu + 2) fun zv hzv => ?_
  exact v0ImpR _ _ (v0WL (hBody zp zu zv (by omega) (by omega) (by omega)) (by v0m))

private def mpUsePref (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (kTerm pTerm uTerm vTerm : NumTerm)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hk : kTerm.maxVar ≤ x) :
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [mpPref E U aTerm qTerm x kTerm, .lt pTerm twoQ, .lt uTerm aTerm,
      .lt vTerm aTerm, .le twoQ (.add pTerm kTerm)]
      [mpClause E U aTerm qTerm pTerm uTerm vTerm] := by
  let twoQ := NumTerm.add qTerm qTerm
  let Pp : BndParamPred x :=
    { atTerm := fun pt => mpBody1 E U aTerm qTerm x kTerm pt
      shape := mpBody1_shape E U aTerm qTerm x kTerm hx hk }
  let u1 := max x pTerm.maxVar + 1
  let Pu : BndParamPred (max x pTerm.maxVar) :=
    { atTerm := fun ut => mpBody2 E U aTerm qTerm x kTerm pTerm ut
      shape := fun hf hut => mpBody2_shape E U aTerm qTerm x kTerm hx hk
        (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (evalSub_term_of_le pTerm (Nat.le_max_right _ _) hf) hut }
  let v1 := max x (max pTerm.maxVar uTerm.maxVar) + 1
  let Pv : BndParamPred (max x (max pTerm.maxVar uTerm.maxVar)) :=
    { atTerm := fun vt => mpBody3 E U aTerm qTerm kTerm pTerm uTerm vt
      shape := fun hf hvt => mpBody3_shape E U aTerm qTerm x kTerm hx hk
        (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (evalSub_term_of_le pTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
        (evalSub_term_of_le uTerm
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf) hvt }
  rw [mpPref_eq_bAll]
  exact bAllL_p (x + 2) (by omega) twoQ pTerm Pp (v0Hyp (.lt pTerm twoQ))
    (bAllL_p u1 (by dsimp only [u1]; omega) aTerm uTerm Pu (v0Hyp (.lt uTerm aTerm))
      (bAllL_p v1 (by dsimp only [v1]; omega) aTerm vTerm Pv (v0Hyp (.lt vTerm aTerm))
        (v0ImpElim (.le twoQ (.add pTerm kTerm)) _ (v0Hyp _)
          (v0Hyp (.le twoQ (.add pTerm kTerm))))))

private def mpVal (E Z : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (pTerm uTerm vTerm : NumTerm) : SigmaB0Form :=
  let b0 := max aTerm.maxVar qTerm.maxVar
  let w := max b0 (max pTerm.maxVar (max uTerm.maxVar vTerm.maxVar)) + 1
  let twoQ := NumTerm.add qTerm qTerm
  let twoP := NumTerm.add pTerm pTerm
  .or (.and (.le twoQ (.add pTerm (.var x))) (.mem (matPowIdx aTerm pTerm uTerm vTerm) Z))
    (.and (.eq (.add (.add pTerm (.var x)) .one) twoQ)
      (.or (.and (.le qTerm pTerm)
            (.or (.eq uTerm vTerm) (.mem (.add (.mul uTerm aTerm) vTerm) E)))
        (.and (.and (.lt .zero pTerm) (.lt pTerm qTerm))
          (.bEx w aTerm
            (.and (.mem (matPowIdx aTerm twoP uTerm (.var w)) Z)
              (.mem (matPowIdx aTerm twoP (.var w) vTerm) Z))))))

private theorem mpVal_shape (E Z : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (hx : max aTerm.maxVar qTerm.maxVar < x)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {p₁ p₂ u₁ u₂ v₁ v₂ : NumTerm}
    (hf : ∀ y ≤ x, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂
      (mpVal E Z aTerm qTerm x p₁ u₁ v₁) (mpVal E Z aTerm qTerm x p₂ u₂ v₂) := by
  let b0 := max aTerm.maxVar qTerm.maxVar
  let w1 := max b0 (max p₁.maxVar (max u₁.maxVar v₁.maxVar)) + 1
  let w2 := max b0 (max p₂.maxVar (max u₂.maxVar v₂.maxVar)) + 1
  have ha := evalSub_term_of_le aTerm (by omega) hf
  have hq := evalSub_term_of_le qTerm (by omega) hf
  have hx' := evalSub_term_of_le (.var x) (by dsimp only [NumTerm.maxVar]; omega) hf
  have hcell : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (matPowIdx aTerm p₁ u₁ v₁) = evalSub s₂ ρ L (matPowIdx aTerm p₂ u₂ v₂) :=
    fun ρ L hC => by
      dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at ha hp hu hv ⊢
      rw [hp ρ L hC, ha ρ L hC, hu ρ L hC, hv ρ L hC]
  dsimp only [mpVal]
  refine ⟨⟨fun ρ L hC => by
      show evalSub s₁ ρ L qTerm + evalSub s₁ ρ L qTerm ≤
          evalSub s₁ ρ L p₁ + evalSub s₁ ρ L (.var x) ↔
        evalSub s₂ ρ L qTerm + evalSub s₂ ρ L qTerm ≤
          evalSub s₂ ρ L p₂ + evalSub s₂ ρ L (.var x)
      rw [hq ρ L hC, hp ρ L hC, hx' ρ L hC],
    ⟨rfl, hcell⟩⟩,
    ⟨fun ρ L hC => by
      show (evalSub s₁ ρ L p₁ + evalSub s₁ ρ L (.var x)) + 1 =
          evalSub s₁ ρ L qTerm + evalSub s₁ ρ L qTerm ↔
        (evalSub s₂ ρ L p₂ + evalSub s₂ ρ L (.var x)) + 1 =
          evalSub s₂ ρ L qTerm + evalSub s₂ ρ L qTerm
      rw [hp ρ L hC, hx' ρ L hC, hq ρ L hC],
     ⟨⟨fun ρ L hC => by
         show evalSub s₁ ρ L qTerm ≤ evalSub s₁ ρ L p₁ ↔ evalSub s₂ ρ L qTerm ≤ evalSub s₂ ρ L p₂
         rw [hq ρ L hC, hp ρ L hC],
       ⟨fun ρ L hC => by
         show evalSub s₁ ρ L u₁ = evalSub s₁ ρ L v₁ ↔ evalSub s₂ ρ L u₂ = evalSub s₂ ρ L v₂
         rw [hu ρ L hC, hv ρ L hC],
        ⟨rfl, fun ρ L hC => by
         dsimp only [evalSub, NumTerm.evalLen] at ha hu hv ⊢
         rw [hu ρ L hC, ha ρ L hC, hv ρ L hC]⟩⟩⟩,
      ⟨⟨fun ρ L hC => by
          show 0 < evalSub s₁ ρ L p₁ ↔ 0 < evalSub s₂ ρ L p₂
          rw [hp ρ L hC],
        fun ρ L hC => by
          show evalSub s₁ ρ L p₁ < evalSub s₁ ρ L qTerm ↔ evalSub s₂ ρ L p₂ < evalSub s₂ ρ L qTerm
          rw [hp ρ L hC, hq ρ L hC]⟩,
       shape_bEx_fresh b0 w1 w2 (by dsimp only [w1]; omega) (by dsimp only [w2]; omega)
         aTerm aTerm _ _ (fun y hy => hf y (by omega)) ha fun sw hf1 hsw => by
           have ha1 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1
           have hp1 := evalSub_lift_upd w1 w2 sw hp (by dsimp only [w1]; omega)
             (by dsimp only [w2]; omega)
           have hu1 := evalSub_lift_upd w1 w2 sw hu (by dsimp only [w1]; omega)
             (by dsimp only [w2]; omega)
           have hv1 := evalSub_lift_upd w1 w2 sw hv (by dsimp only [w1]; omega)
             (by dsimp only [w2]; omega)
           exact ⟨⟨rfl, fun ρ L hC => by
               have e1 := hp1 ρ L hC; have e2 := ha1 ρ L hC
               have e3 := hu1 ρ L hC; have e4 := hsw ρ L hC
               dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
               rw [e1, e2, e3, e4]⟩,
             ⟨rfl, fun ρ L hC => by
               have e1 := hp1 ρ L hC; have e2 := ha1 ρ L hC
               have e3 := hsw ρ L hC; have e4 := hv1 ρ L hC
               dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 e4 ⊢
               rw [e1, e2, e3, e4]⟩⟩⟩⟩⟩⟩

private def mpPsi3 (E Z : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (cellTerm pTerm uTerm vTerm : NumTerm) : SigmaB0Form :=
  .and (.eq cellTerm (matPowIdx aTerm pTerm uTerm vTerm))
    (mpVal E Z aTerm qTerm x pTerm uTerm vTerm)

private def mpPsi2 (E Z : Nat) (aTerm qTerm : NumTerm) (x bCell : Nat)
    (cellTerm pTerm uTerm : NumTerm) : SigmaB0Form :=
  let vy := max bCell (max pTerm.maxVar uTerm.maxVar) + 1
  .bEx vy aTerm (mpPsi3 E Z aTerm qTerm x cellTerm pTerm uTerm (.var vy))

private def mpPsi1 (E Z : Nat) (aTerm qTerm : NumTerm) (x bCell : Nat)
    (cellTerm pTerm : NumTerm) : SigmaB0Form :=
  let uy := max bCell pTerm.maxVar + 1
  .bEx uy aTerm (mpPsi2 E Z aTerm qTerm x bCell cellTerm pTerm (.var uy))

private def mpPsiW (E Z : Nat) (aTerm qTerm : NumTerm) (x : Nat) (cellTerm : NumTerm) :
    SigmaB0Form :=
  let bCell := max x cellTerm.maxVar
  let p := bCell + 1; let u := p + 1; let v := u + 1
  .bEx p (.add qTerm qTerm) (.bEx u aTerm (.bEx v aTerm
    (.and (.eq cellTerm (matPowIdx aTerm (.var p) (.var u) (.var v)))
      (mpVal E Z aTerm qTerm x (.var p) (.var u) (.var v)))))

private theorem mpPsiW_eq_bEx (E Z : Nat) (aTerm qTerm : NumTerm) (x : Nat) (cellTerm : NumTerm) :
    let bCell := max x cellTerm.maxVar
    mpPsiW E Z aTerm qTerm x cellTerm =
      .bEx (bCell + 1) (.add qTerm qTerm)
        (mpPsi1 E Z aTerm qTerm x bCell cellTerm (.var (bCell + 1))) := by
  intro bCell
  have hu : max bCell (NumTerm.var (bCell + 1)).maxVar + 1 = bCell + 2 := by
    dsimp only [NumTerm.maxVar]; omega
  have hv : max bCell (max (NumTerm.var (bCell + 1)).maxVar
      (NumTerm.var (bCell + 2)).maxVar) + 1 = bCell + 3 := by
    dsimp only [NumTerm.maxVar]; omega
  dsimp only [mpPsiW, mpPsi1, mpPsi2, mpPsi3]
  rw [hu, hv]

private theorem mpPsiW_hasStrVar (E Z W : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (cellTerm : NumTerm) (hWE : W ≠ E) (hWZ : W ≠ Z)
    (hWa : aTerm.hasStrVar W = false) (hWq : qTerm.hasStrVar W = false)
    (hWc : cellTerm.hasStrVar W = false) :
    (mpPsiW E Z aTerm qTerm x cellTerm).hasStrVar W = false := by
  dsimp only [mpPsiW, mpVal, matPowIdx, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hWa, hWq, hWc, Ne.symm hWE, Ne.symm hWZ]

private theorem mpPsi3_shape (E Z : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (hx : max aTerm.maxVar qTerm.maxVar < x)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {c₁ c₂ p₁ p₂ u₁ u₂ v₁ v₂ : NumTerm}
    (hf : ∀ y ≤ x, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂
      (mpPsi3 E Z aTerm qTerm x c₁ p₁ u₁ v₁) (mpPsi3 E Z aTerm qTerm x c₂ p₂ u₂ v₂) := by
  have ha := evalSub_term_of_le aTerm (by omega) hf
  exact ⟨fun ρ L hC => by
      have e0 := hc ρ L hC; have e1 := hp ρ L hC; have e2 := ha ρ L hC
      have e3 := hu ρ L hC; have e4 := hv ρ L hC
      dsimp only [matPowIdx, evalSub, NumTerm.evalLen] at e0 e1 e2 e3 e4 ⊢
      rw [e0, e1, e2, e3, e4],
    mpVal_shape E Z aTerm qTerm x hx hf hp hu hv⟩

private theorem mpPsi2_shape (E Z : Nat) (aTerm qTerm : NumTerm) (x b1 b2 : Nat)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hb1 : x ≤ b1) (hb2 : x ≤ b2)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {c₁ c₂ p₁ p₂ u₁ u₂ : NumTerm}
    (hc1 : c₁.maxVar ≤ b1) (hc2 : c₂.maxVar ≤ b2)
    (hf : ∀ y ≤ x, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) :
    SameArithShapeEnv C s₁ s₂
      (mpPsi2 E Z aTerm qTerm x b1 c₁ p₁ u₁) (mpPsi2 E Z aTerm qTerm x b2 c₂ p₂ u₂) := by
  let v1 := max b1 (max p₁.maxVar u₁.maxVar) + 1
  let v2 := max b2 (max p₂.maxVar u₂.maxVar) + 1
  exact shape_bEx_fresh x v1 v2 (by dsimp only [v1]; omega) (by dsimp only [v2]; omega)
    aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (by omega) hf) fun sv hf1 hsv =>
      mpPsi3_shape E Z aTerm qTerm x hx hf1
        (evalSub_lift_upd v1 v2 sv hc (by dsimp only [v1]; omega) (by dsimp only [v2]; omega))
        (evalSub_lift_upd v1 v2 sv hp (by dsimp only [v1]; omega) (by dsimp only [v2]; omega))
        (evalSub_lift_upd v1 v2 sv hu (by dsimp only [v1]; omega) (by dsimp only [v2]; omega))
        hsv

private theorem mpPsi1_shape (E Z : Nat) (aTerm qTerm : NumTerm) (x b1 b2 : Nat)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hb1 : x ≤ b1) (hb2 : x ≤ b2)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {c₁ c₂ p₁ p₂ : NumTerm}
    (hc1 : c₁.maxVar ≤ b1) (hc2 : c₂.maxVar ≤ b2)
    (hf : ∀ y ≤ x, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂) :
    SameArithShapeEnv C s₁ s₂
      (mpPsi1 E Z aTerm qTerm x b1 c₁ p₁) (mpPsi1 E Z aTerm qTerm x b2 c₂ p₂) := by
  let u1 := max b1 p₁.maxVar + 1
  let u2 := max b2 p₂.maxVar + 1
  exact shape_bEx_fresh x u1 u2 (by dsimp only [u1]; omega) (by dsimp only [u2]; omega)
    aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (by omega) hf) fun su hf1 hsu =>
      mpPsi2_shape E Z aTerm qTerm x b1 b2 hx hb1 hb2 hc1 hc2 hf1
        (evalSub_lift_upd u1 u2 su hc (by dsimp only [u1]; omega) (by dsimp only [u2]; omega))
        (evalSub_lift_upd u1 u2 su hp (by dsimp only [u1]; omega) (by dsimp only [u2]; omega))
        hsu

private theorem mpPsiW_shape (E Z : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (hx : max aTerm.maxVar qTerm.maxVar < x)
    {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {c₁ c₂ : NumTerm}
    (hf : ∀ y ≤ x, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    SameArithShapeEnv C s₁ s₂
      (mpPsiW E Z aTerm qTerm x c₁) (mpPsiW E Z aTerm qTerm x c₂) := by
  let b1 := max x c₁.maxVar
  let b2 := max x c₂.maxVar
  have hq := evalSub_term_of_le qTerm (by omega) hf
  rw [mpPsiW_eq_bEx E Z aTerm qTerm x c₁, mpPsiW_eq_bEx E Z aTerm qTerm x c₂]
  exact shape_bEx_fresh x (b1 + 1) (b2 + 1) (by dsimp only [b1]; omega)
    (by dsimp only [b2]; omega) (.add qTerm qTerm) (.add qTerm qTerm) _ _ hf
    (fun ρ L hC => by
      dsimp only [evalSub, NumTerm.evalLen] at hq ⊢; rw [hq ρ L hC])
    fun sp hf1 hsp =>
      mpPsi1_shape E Z aTerm qTerm x b1 b2 hx (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        (Nat.le_max_right _ _) (Nat.le_max_right _ _) hf1
        (evalSub_lift_upd (b1 + 1) (b2 + 1) sp hc (by dsimp only [b1]; omega)
          (by dsimp only [b2]; omega))
        hsp

private abbrev mpDefW (E W Z : Nat) (aTerm qTerm : NumTerm) (x idxVar : Nat) : SigmaB0Form :=
  .bAll idxVar (matPowLenTerm aTerm qTerm)
    (.iff (.mem (.var idxVar) W) (mpPsiW E Z aTerm qTerm x (.var idxVar)))

private def mpWAt (E W Z : Nat) (aTerm qTerm : NumTerm) (x idxVar : Nat)
    (pTerm uTerm vTerm : NumTerm)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hidx : x < idxVar) :
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [mpDefW E W Z aTerm qTerm x idxVar, .lt pTerm twoQ,
      .lt uTerm aTerm, .lt vTerm aTerm]
      [SigmaB0Form.iff (.mem (matPowIdx aTerm pTerm uTerm vTerm) W)
        (mpVal E Z aTerm qTerm x pTerm uTerm vTerm)] := by
  let twoQ := NumTerm.add qTerm qTerm
  let mLen := matPowLenTerm aTerm qTerm
  let cell := matPowIdx aTerm pTerm uTerm vTerm
  let bCell := max x cell.maxVar
  let Pidx : BndParamPred x :=
    { atTerm := fun it => .iff (.mem it W) (mpPsiW E Z aTerm qTerm x it)
      shape := fun hf hit => sameArithShapeEnv_iff ⟨rfl, hit⟩
        (mpPsiW_shape E Z aTerm qTerm x hx hf hit) }
  let Pp : BndParamPred bCell :=
    { atTerm := fun pt => mpPsi1 E Z aTerm qTerm x bCell cell pt
      shape := fun hf hpt => mpPsi1_shape E Z aTerm qTerm x bCell bCell hx
        (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (evalSub_term_of_le cell (Nat.le_max_right _ _) hf) hpt }
  have hlt1 : V0ExtProof [.lt pTerm twoQ, .lt uTerm aTerm]
      [.lt (layIdx aTerm pTerm uTerm) (.mul twoQ aTerm)] :=
    v0_pair_lt pTerm uTerm twoQ aTerm
  have hlt2 : V0ExtProof [.lt (layIdx aTerm pTerm uTerm) (.mul twoQ aTerm), .lt vTerm aTerm]
      [.lt cell mLen] :=
    v0_pair_lt (layIdx aTerm pTerm uTerm) vTerm (.mul twoQ aTerm) aTerm
  have hPsiIff : V0ExtProof [.lt pTerm twoQ, .lt uTerm aTerm, .lt vTerm aTerm]
      [SigmaB0Form.iff (mpPsiW E Z aTerm qTerm x cell)
        (mpVal E Z aTerm qTerm x pTerm uTerm vTerm)] := by
    rw [mpPsiW_eq_bEx]
    refine v0IffR _ _ ?_ ?_
    · refine bExL_p (bCell + 1) (by omega) twoQ Pp (max bCell idxVar + 2) fun zp hzp => ?_
      let u1 := max bCell (NumTerm.var zp).maxVar + 1
      let Pu : BndParamPred (max bCell zp) :=
        { atTerm := fun ut => mpPsi2 E Z aTerm qTerm x bCell cell (.var zp) ut
          shape := fun hf hut => mpPsi2_shape E Z aTerm qTerm x bCell bCell hx
            (Nat.le_max_left _ _) (Nat.le_max_left _ _)
            (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            (fun y hy => hf y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_max_left _ _))))
            (evalSub_term_of_le cell
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf)
            (evalSub_term_of_le (.var zp) (Nat.le_max_right _ _) hf) hut }
      refine v0SwapL _ _ (bExL_p u1 (by dsimp only [u1, NumTerm.maxVar]; omega) aTerm Pu
        (zp + 2) fun zu hzu => ?_)
      let v1 := max bCell (max (NumTerm.var zp).maxVar (NumTerm.var zu).maxVar) + 1
      let Pv : BndParamPred (max bCell (max zp zu)) :=
        { atTerm := fun vt => mpPsi3 E Z aTerm qTerm x cell (.var zp) (.var zu) vt
          shape := fun hf hvt => mpPsi3_shape E Z aTerm qTerm x hx
            (fun y hy => hf y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_max_left _ _))))
            (evalSub_term_of_le cell
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf)
            (evalSub_term_of_le (.var zp)
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
            (evalSub_term_of_le (.var zu)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf) hvt }
      refine v0SwapL _ _ (bExL_p v1 (by dsimp only [v1, NumTerm.maxVar]; omega) aTerm Pv
        (zu + 2) fun zv hzv => ?_)
      refine v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0CutW _ (v0_pair_inj (layIdx aTerm pTerm uTerm) vTerm
        (layIdx aTerm (.var zp) (.var zu)) (.var zv) aTerm) (by v0m) (v0AndL _ _ ?_)
      refine v0CutW _ (v0_pair_inj pTerm uTerm (.var zp) (.var zu) aTerm) (by v0m) (v0AndL _ _ ?_)
      let A : List SigmaB0Form := [.eq pTerm (.var zp), .eq uTerm (.var zu), .eq vTerm (.var zv)]
      have hsh : SameArithShapeEnv A NumTerm.var NumTerm.var
          (mpVal E Z aTerm qTerm x (.var zp) (.var zu) (.var zv))
          (mpVal E Z aTerm qTerm x pTerm uTerm vTerm) :=
        mpVal_shape E Z aTerm qTerm x hx (fun _ _ _ _ _ => rfl)
          (fun ρ L hA => (of_decide_eq_true (hA _ List.mem_cons_self)).symm)
          (fun ρ L hA => (of_decide_eq_true
            (hA _ (List.mem_cons_of_mem _ List.mem_cons_self))).symm)
          (fun ρ L hA => (of_decide_eq_true
            (hA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).symm)
      exact v0WL (v0ShapeEqCond A
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · rfl
          · rcases List.mem_cons.mp h1 with rfl | h2
            · rfl
            · rcases List.mem_singleton.mp h2 with rfl; rfl)
        (mpVal E Z aTerm qTerm x (.var zp) (.var zu) (.var zv))
        (mpVal E Z aTerm qTerm x pTerm uTerm vTerm) hsh).1 (by dsimp only [A]; v0m)
    · let u1 := max bCell pTerm.maxVar + 1
      let Pu : BndParamPred (max bCell pTerm.maxVar) :=
        { atTerm := fun ut => mpPsi2 E Z aTerm qTerm x bCell cell pTerm ut
          shape := fun hf hut => mpPsi2_shape E Z aTerm qTerm x bCell bCell hx
            (Nat.le_max_left _ _) (Nat.le_max_left _ _)
            (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            (fun y hy => hf y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_max_left _ _))))
            (evalSub_term_of_le cell
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf)
            (evalSub_term_of_le pTerm (Nat.le_max_right _ _) hf) hut }
      let v1 := max bCell (max pTerm.maxVar uTerm.maxVar) + 1
      let Pv : BndParamPred (max bCell (max pTerm.maxVar uTerm.maxVar)) :=
        { atTerm := fun vt => mpPsi3 E Z aTerm qTerm x cell pTerm uTerm vt
          shape := fun hf hvt => mpPsi3_shape E Z aTerm qTerm x hx
            (fun y hy => hf y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_max_left _ _))))
            (evalSub_term_of_le cell
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf)
            (evalSub_term_of_le pTerm
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
            (evalSub_term_of_le uTerm
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf) hvt }
      exact bExR_p (bCell + 1) (by omega) twoQ pTerm Pp (v0Hyp (.lt pTerm twoQ))
        (bExR_p u1 (by dsimp only [u1]; omega) aTerm uTerm Pu (v0Hyp (.lt uTerm aTerm))
          (bExR_p v1 (by dsimp only [v1]; omega) aTerm vTerm Pv (v0Hyp (.lt vTerm aTerm))
            (.andR _ _
              (v0W (v0ArithTrue (.eq cell cell) rfl fun _ _ => by simp [satArithAtom])
                (by v0m) (by v0m))
              (v0Hyp (mpVal E Z aTerm qTerm x pTerm uTerm vTerm)))))
  refine v0CutW _ hlt1 (by v0m) (v0CutW _ hlt2 (by v0m) (v0CutW _ hPsiIff (by v0m) ?_))
  have huse : V0ExtProof [mpDefW E W Z aTerm qTerm x idxVar, .lt cell mLen,
      .iff (mpPsiW E Z aTerm qTerm x cell) (mpVal E Z aTerm qTerm x pTerm uTerm vTerm)]
      [SigmaB0Form.iff (.mem cell W) (mpVal E Z aTerm qTerm x pTerm uTerm vTerm)] :=
    bAllL_p idxVar hidx mLen cell Pidx (v0Hyp (.lt cell mLen))
      (v0WL (v0IffTrans (.mem cell W) (mpPsiW E Z aTerm qTerm x cell)
        (mpVal E Z aTerm qTerm x pTerm uTerm vTerm)) (by v0m))
  exact v0WL huse (by v0m)

private def mpAgreeOld (E W Z : Nat) (aTerm qTerm : NumTerm) (x idxVar : Nat)
    (pTerm uTerm vTerm : NumTerm)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hidx : x < idxVar) :
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [mpDefW E W Z aTerm qTerm x idxVar, .lt pTerm twoQ,
      .lt uTerm aTerm, .lt vTerm aTerm, .le twoQ (.add pTerm (.var x))]
      [SigmaB0Form.iff (.mem (matPowIdx aTerm pTerm uTerm vTerm) W)
        (.mem (matPowIdx aTerm pTerm uTerm vTerm) Z)] := by
  let twoQ := NumTerm.add qTerm qTerm
  let b0 := max aTerm.maxVar qTerm.maxVar
  let w := max b0 (max pTerm.maxVar (max uTerm.maxVar vTerm.maxVar)) + 1
  let twoP := NumTerm.add pTerm pTerm
  let rhsNew : SigmaB0Form :=
    .or (.and (.le qTerm pTerm)
          (.or (.eq uTerm vTerm) (.mem (.add (.mul uTerm aTerm) vTerm) E)))
      (.and (.and (.lt .zero pTerm) (.lt pTerm qTerm))
        (.bEx w aTerm
          (.and (.mem (matPowIdx aTerm twoP uTerm (.var w)) Z)
            (.mem (matPowIdx aTerm twoP (.var w) vTerm) Z))))
  have hNotEq : V0ExtProof [.le twoQ (.add pTerm (.var x))]
      [.neg (.eq (.add (.add pTerm (.var x)) .one) twoQ)] :=
    .negR _ (v0ArithBot2 (.le twoQ (.add pTerm (.var x)))
      (.eq (.add (.add pTerm (.var x)) .one) twoQ) rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
  refine v0CutW _ (mpWAt E W Z aTerm qTerm x idxVar pTerm uTerm vTerm hx hidx) (by v0m)
    (v0CutW _ hNotEq (by v0m) ?_)
  exact v0WL (buildV0ExtTT
    (v0EnvOf [.mem (matPowIdx aTerm pTerm uTerm vTerm) W, .le twoQ (.add pTerm (.var x)),
      .mem (matPowIdx aTerm pTerm uTerm vTerm) Z,
      .eq (.add (.add pTerm (.var x)) .one) twoQ, rhsNew]) 5
    [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.and (.atom 3) (.atom 4))),
     .atom 1, .neg (.atom 3)]
    [.iff (.atom 0) (.atom 2)] rfl) (by v0m)

private def mpChildCong (E W Z : Nat) (aTerm qTerm : NumTerm) (x idxVar zp zu zv : Nat)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hidx : x < idxVar) :
    let b0 := max aTerm.maxVar qTerm.maxVar
    let w := max b0 (max (NumTerm.var zp).maxVar
      (max (NumTerm.var zu).maxVar (NumTerm.var zv).maxVar)) + 1
    let twoQ := NumTerm.add qTerm qTerm
    let twoP := NumTerm.add (.var zp) (.var zp)
    V0ExtProof [mpDefW E W Z aTerm qTerm x idxVar, .lt .zero (.var zp), .lt (.var zp) qTerm,
      .lt (.var zu) aTerm, .lt (.var zv) aTerm, .le twoQ (.add (.var zp) (.add (.var x) .one))]
      [SigmaB0Form.iff
        (.bEx w aTerm (.and (.mem (matPowIdx aTerm twoP (.var zu) (.var w)) W)
          (.mem (matPowIdx aTerm twoP (.var w) (.var zv)) W)))
        (.bEx w aTerm (.and (.mem (matPowIdx aTerm twoP (.var zu) (.var w)) Z)
          (.mem (matPowIdx aTerm twoP (.var w) (.var zv)) Z)))] := by
  let b0 := max aTerm.maxVar qTerm.maxVar
  let w := max b0 (max (NumTerm.var zp).maxVar
    (max (NumTerm.var zu).maxVar (NumTerm.var zv).maxVar)) + 1
  let twoQ := NumTerm.add qTerm qTerm
  let twoP := NumTerm.add (.var zp) (.var zp)
  let bPUV := max b0 (max zp (max zu zv))
  let mkPw (U : Nat) : BndParamPred bPUV :=
    { atTerm := fun wt => .and (.mem (matPowIdx aTerm twoP (.var zu) wt) U)
        (.mem (matPowIdx aTerm twoP wt (.var zv)) U)
      shape := fun hf hwt => by
        have ha := evalSub_term_of_le aTerm
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf
        have hzp := evalSub_term_of_le (.var zp)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
        have hzu := evalSub_term_of_le (.var zu)
          (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf
        have hzv := evalSub_term_of_le (.var zv)
          (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf
        exact ⟨⟨rfl, fun ρ L hC => by
            dsimp only [matPowIdx, twoP, evalSub, NumTerm.evalLen] at ha hzp hzu hwt ⊢
            rw [hzp ρ L hC, ha ρ L hC, hzu ρ L hC, hwt ρ L hC]⟩,
          ⟨rfl, fun ρ L hC => by
            dsimp only [matPowIdx, twoP, evalSub, NumTerm.evalLen] at ha hzp hzv hwt ⊢
            rw [hzp ρ L hC, ha ρ L hC, hwt ρ L hC, hzv ρ L hC]⟩⟩ }
  have h2p_lt : V0ExtProof [.lt (.var zp) qTerm] [.lt twoP twoQ] :=
    v0Arith1 (.lt (.var zp) qTerm) (.lt twoP twoQ) rfl rfl
      fun ρ L h1 => by dsimp only [twoP, twoQ, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have h2p_le : V0ExtProof [.lt .zero (.var zp), .le twoQ (.add (.var zp) (.add (.var x) .one))]
      [.le twoQ (.add twoP (.var x))] :=
    v0Arith2 (.lt .zero (.var zp)) (.le twoQ (.add (.var zp) (.add (.var x) .one)))
      (.le twoQ (.add twoP (.var x))) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [twoP, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
  have hw_gt : bPUV < w := by dsimp only [w, bPUV, NumTerm.maxVar]; omega
  refine v0CutW _ h2p_lt (by v0m) (v0CutW _ h2p_le (by v0m) (v0IffR _ _ ?_ ?_))
  · change V0ExtProof (.bEx w aTerm ((mkPw W).atTerm (.var w)) :: _) _
    refine bExL_p w hw_gt aTerm (mkPw W) (max idxVar bPUV + 2) fun zw _ => ?_
    refine v0SwapL _ _ (v0AndL _ _ ?_)
    refine v0CutW _ (mpAgreeOld E W Z aTerm qTerm x idxVar twoP (.var zu) (.var zw) hx hidx)
      (by v0m) ?_
    refine v0CutW _ (mpAgreeOld E W Z aTerm qTerm x idxVar twoP (.var zw) (.var zv) hx hidx)
      (by v0m) ?_
    exact bExR_p w hw_gt aTerm (.var zw) (mkPw Z) (v0Hyp (.lt (.var zw) aTerm))
      (v0WL (buildV0ExtTT
        (v0EnvOf [.mem (matPowIdx aTerm twoP (.var zu) (.var zw)) W,
          .mem (matPowIdx aTerm twoP (.var zw) (.var zv)) W,
          .mem (matPowIdx aTerm twoP (.var zu) (.var zw)) Z,
          .mem (matPowIdx aTerm twoP (.var zw) (.var zv)) Z]) 4
        [.atom 0, .atom 1, .iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3)]
        [.and (.atom 2) (.atom 3)] rfl) (by v0m))
  · change V0ExtProof (.bEx w aTerm ((mkPw Z).atTerm (.var w)) :: _) _
    refine bExL_p w hw_gt aTerm (mkPw Z) (max idxVar bPUV + 2) fun zw _ => ?_
    refine v0SwapL _ _ (v0AndL _ _ ?_)
    refine v0CutW _ (mpAgreeOld E W Z aTerm qTerm x idxVar twoP (.var zu) (.var zw) hx hidx)
      (by v0m) ?_
    refine v0CutW _ (mpAgreeOld E W Z aTerm qTerm x idxVar twoP (.var zw) (.var zv) hx hidx)
      (by v0m) ?_
    exact bExR_p w hw_gt aTerm (.var zw) (mkPw W) (v0Hyp (.lt (.var zw) aTerm))
      (v0WL (buildV0ExtTT
        (v0EnvOf [.mem (matPowIdx aTerm twoP (.var zu) (.var zw)) W,
          .mem (matPowIdx aTerm twoP (.var zw) (.var zv)) W,
          .mem (matPowIdx aTerm twoP (.var zu) (.var zw)) Z,
          .mem (matPowIdx aTerm twoP (.var zw) (.var zv)) Z]) 4
        [.atom 2, .atom 3, .iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3)]
        [.and (.atom 0) (.atom 1)] rfl) (by v0m))

private def mpStepV0 (E W Z : Nat) (aTerm qTerm : NumTerm) (x idxVar : Nat)
    (hx : max aTerm.maxVar qTerm.maxVar < x) (hidx : x < idxVar) :
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [mpDefW E W Z aTerm qTerm x idxVar, .lt (.var x) twoQ,
      mpPref E Z aTerm qTerm x (.var x)]
      [mpPref E W aTerm qTerm x (.add (.var x) .one)] := by
  let b0 := max aTerm.maxVar qTerm.maxVar
  let twoQ := NumTerm.add qTerm qTerm
  refine mpIntroPref E W aTerm qTerm x (.add (.var x) .one) hx
    (by dsimp only [NumTerm.maxVar]; omega) (idxVar + 2) fun zp zu zv _ _ _ => ?_
  let w := max b0 (max (NumTerm.var zp).maxVar
    (max (NumTerm.var zu).maxVar (NumTerm.var zv).maxVar)) + 1
  let twoP := NumTerm.add (.var zp) (.var zp)
  let baseRhs : SigmaB0Form :=
    .or (.eq (.var zu) (.var zv)) (.mem (.add (.mul (.var zu) aTerm) (.var zv)) E)
  let exW : SigmaB0Form :=
    .bEx w aTerm (.and (.mem (matPowIdx aTerm twoP (.var zu) (.var w)) W)
      (.mem (matPowIdx aTerm twoP (.var w) (.var zv)) W))
  let exZ : SigmaB0Form :=
    .bEx w aTerm (.and (.mem (matPowIdx aTerm twoP (.var zu) (.var w)) Z)
      (.mem (matPowIdx aTerm twoP (.var w) (.var zv)) Z))
  have hImpChild : V0ExtProof [mpDefW E W Z aTerm qTerm x idxVar, .lt (.var zu) aTerm,
      .lt (.var zv) aTerm, .le twoQ (.add (.var zp) (.add (.var x) .one))]
      [.imp (.and (.lt .zero (.var zp)) (.lt (.var zp) qTerm)) (.iff exW exZ)] :=
    v0ImpR _ _ (v0AndL _ _ (v0WL (mpChildCong E W Z aTerm qTerm x idxVar zp zu zv hx hidx)
      (by v0m)))
  refine v0CutW _ (mpWAt E W Z aTerm qTerm x idxVar (.var zp) (.var zu) (.var zv) hx hidx)
    (by v0m) (v0CutW _ hImpChild (by v0m) ?_)
  refine v0ArithOr (.le twoQ (.add (.var zp) (.var x)))
    (.lt (.add (.var zp) (.var x)) twoQ) rfl rfl
    (fun ρ L => by
      dsimp only [twoQ, satArithAtom, NumTerm.evalLen]
      by_cases h : qTerm.evalLen ρ L + qTerm.evalLen ρ L ≤ ρ zp + ρ x
      · left; exact decide_eq_true h
      · right; exact decide_eq_true (by omega))
    (v0CutW _ (mpUsePref E Z aTerm qTerm x (.var x) (.var zp) (.var zu) (.var zv) hx
        (by dsimp only [NumTerm.maxVar]; omega)) (by v0m)
      (v0CutW _ (mpAgreeOld E W Z aTerm qTerm x idxVar (.var zp) (.var zu) (.var zv) hx hidx)
        (by v0m)
        (v0WL (buildV0ExtTT
          (v0EnvOf [.le qTerm (.var zp), .and (.lt .zero (.var zp)) (.lt (.var zp) qTerm),
            .mem (matPowIdx aTerm (.var zp) (.var zu) (.var zv)) W,
            .mem (matPowIdx aTerm (.var zp) (.var zu) (.var zv)) Z,
            baseRhs, exW, exZ]) 7
          [.and (.imp (.atom 0) (.iff (.atom 3) (.atom 4)))
                (.imp (.atom 1) (.iff (.atom 3) (.atom 6))),
           .iff (.atom 2) (.atom 3),
           .imp (.atom 1) (.iff (.atom 5) (.atom 6))]
          [.and (.imp (.atom 0) (.iff (.atom 2) (.atom 4)))
                (.imp (.atom 1) (.iff (.atom 2) (.atom 5)))] rfl) (by v0m))))
    (v0Cut1 (.eq (.add (.add (.var zp) (.var x)) .one) twoQ)
      (v0Arith2 (.lt (.add (.var zp) (.var x)) twoQ)
        (.le (.add qTerm qTerm) (.add (.var zp) (.add (.var x) .one)))
        (.eq (.add (.add (.var zp) (.var x)) .one) twoQ) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [twoQ, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (v0Cut1 (.neg (.le twoQ (.add (.var zp) (.var x))))
        (.negR _ (v0ArithBot2 (.lt (.add (.var zp) (.var x)) twoQ)
          (.le twoQ (.add (.var zp) (.var x))) rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
        (v0Cut1 (.neg (.and (.le qTerm (.var zp))
            (.and (.lt .zero (.var zp)) (.lt (.var zp) qTerm))))
          (.negR _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
            (v0ArithBot2 (.le qTerm (.var zp)) (.lt (.var zp) qTerm) rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)))))
          (v0WL (buildV0ExtTT
            (v0EnvOf [.mem (matPowIdx aTerm (.var zp) (.var zu) (.var zv)) W,
              .le twoQ (.add (.var zp) (.var x)),
              .mem (matPowIdx aTerm (.var zp) (.var zu) (.var zv)) Z,
              .eq (.add (.add (.var zp) (.var x)) .one) twoQ,
              .le qTerm (.var zp), baseRhs,
              .and (.lt .zero (.var zp)) (.lt (.var zp) qTerm), exZ, exW]) 9
            [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2))
              (.and (.atom 3) (.or (.and (.atom 4) (.atom 5)) (.and (.atom 6) (.atom 7))))),
             .neg (.atom 1), .atom 3, .neg (.and (.atom 4) (.atom 6)),
             .imp (.atom 6) (.iff (.atom 8) (.atom 7))]
            [.and (.imp (.atom 4) (.iff (.atom 0) (.atom 5)))
                  (.imp (.atom 6) (.iff (.atom 0) (.atom 8)))] rfl) (by v0m)))))

private def mpPref_to_matPowForm (E U : Nat) (aTerm qTerm : NumTerm) (x : Nat)
    (hx : max aTerm.maxVar qTerm.maxVar < x) :
    V0ExtProof [mpPref E U aTerm qTerm x (.add qTerm qTerm)] [matPowForm E U aTerm qTerm] := by
  let b0 := max aTerm.maxVar qTerm.maxVar
  let twoQ := NumTerm.add qTerm qTerm
  let p1 := b0 + 1; let u1 := p1 + 1; let v1 := u1 + 1; let w1 := v1 + 1
  have htwoQ_le : twoQ.maxVar ≤ x := by dsimp only [twoQ, NumTerm.maxVar]; omega
  let mkU (pt : NumTerm) : SigmaB0Form :=
    let uy := max b0 pt.maxVar + 1
    .bAll uy aTerm
      (let vy := max b0 (max pt.maxVar (NumTerm.var uy).maxVar) + 1
       .bAll vy aTerm (mpClause E U aTerm qTerm pt (.var uy) (.var vy)))
  let Pp : BndParamPred b0 :=
    { atTerm := mkU
      shape := fun {_ _ _ pt1 pt2} hf hpt => by
        let uy1 := max b0 pt1.maxVar + 1; let uy2 := max b0 pt2.maxVar + 1
        exact shape_bAll_fresh b0 uy1 uy2 (by dsimp only [uy1]; omega)
          (by dsimp only [uy2]; omega) aTerm aTerm _ _ hf
          (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf) fun su hf1 hsu => by
            let vy1 := max b0 (max pt1.maxVar (NumTerm.var uy1).maxVar) + 1
            let vy2 := max b0 (max pt2.maxVar (NumTerm.var uy2).maxVar) + 1
            have hpt1 := evalSub_lift_upd uy1 uy2 su hpt (by dsimp only [uy1]; omega)
              (by dsimp only [uy2]; omega)
            exact shape_bAll_fresh b0 vy1 vy2 (by dsimp only [vy1]; omega)
              (by dsimp only [vy2]; omega) aTerm aTerm _ _ hf1
              (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1) fun sv hf2 hsv =>
                mpClause_shape E U aTerm qTerm hf2
                  (evalSub_lift_upd vy1 vy2 sv hpt1 (by dsimp only [vy1]; omega)
                    (by dsimp only [vy2]; omega))
                  (evalSub_lift_upd vy1 vy2 sv hsu (by dsimp only [vy1, uy1, NumTerm.maxVar]; omega)
                    (by dsimp only [vy2, uy2, NumTerm.maxVar]; omega))
                  hsv }
  have hMatEq : matPowForm E U aTerm qTerm = .bAll p1 twoQ (Pp.atTerm (.var p1)) := by
    have hu_eq : max b0 (NumTerm.var p1).maxVar + 1 = u1 := by
      dsimp only [u1, p1, NumTerm.maxVar]; omega
    have hv_eq : max b0 (max (NumTerm.var p1).maxVar (NumTerm.var u1).maxVar) + 1 = v1 := by
      dsimp only [v1, u1, p1, NumTerm.maxVar]; omega
    have hw_eq : max b0 (max (NumTerm.var p1).maxVar
        (max (NumTerm.var u1).maxVar (NumTerm.var v1).maxVar)) + 1 = w1 := by
      dsimp only [w1, v1, u1, p1, NumTerm.maxVar]; omega
    dsimp only [matPowForm, Pp, mkU, mpClause]
    rw [hu_eq, hv_eq, hw_eq]
  rw [hMatEq]
  refine bAllR_p p1 (by dsimp only [p1]; omega) twoQ Pp (x + 6) fun zp hzp => ?_
  let uy := max b0 (NumTerm.var zp).maxVar + 1
  let Pu : BndParamPred (max b0 zp) :=
    { atTerm := fun ut =>
        let vy := max b0 (max (NumTerm.var zp).maxVar ut.maxVar) + 1
        .bAll vy aTerm (mpClause E U aTerm qTerm (.var zp) ut (.var vy))
      shape := fun {_ _ _ ut1 ut2} hf hut => by
        let vy1 := max b0 (max (NumTerm.var zp).maxVar ut1.maxVar) + 1
        let vy2 := max b0 (max (NumTerm.var zp).maxVar ut2.maxVar) + 1
        have hf0 : ∀ y ≤ b0, ∀ ρ L, satArithList _ ρ L → _ = _ :=
          fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _))
        have hzp0 := evalSub_term_of_le (.var zp) (Nat.le_max_right _ _) hf
        exact shape_bAll_fresh b0 vy1 vy2 (by dsimp only [vy1]; omega)
          (by dsimp only [vy2]; omega) aTerm aTerm _ _ hf0
          (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf0) fun sv hf1 hsv =>
            mpClause_shape E U aTerm qTerm hf1
              (evalSub_lift_upd vy1 vy2 sv hzp0 (by dsimp only [vy1, NumTerm.maxVar]; omega)
                (by dsimp only [vy2, NumTerm.maxVar]; omega))
              (evalSub_lift_upd vy1 vy2 sv hut (by dsimp only [vy1]; omega)
                (by dsimp only [vy2]; omega))
              hsv }
  refine bAllR_p uy (by dsimp only [uy, NumTerm.maxVar]; omega) aTerm Pu (zp + 2) fun zu hzu => ?_
  let vy := max b0 (max (NumTerm.var zp).maxVar (NumTerm.var zu).maxVar) + 1
  let Pv : BndParamPred (max b0 (max zp zu)) :=
    { atTerm := fun vt => mpClause E U aTerm qTerm (.var zp) (.var zu) vt
      shape := fun hf hvt => mpClause_shape E U aTerm qTerm
        (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (evalSub_term_of_le (.var zp)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
        (evalSub_term_of_le (.var zu)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf) hvt }
  refine bAllR_p vy (by dsimp only [vy, NumTerm.maxVar]; omega) aTerm Pv (zu + 2) fun zv _ => ?_
  have hle2Q : V0ExtProof [] [.le twoQ (.add (.var zp) twoQ)] :=
    v0ArithTrue (.le twoQ (.add (.var zp) twoQ)) rfl fun _ _ => by
      dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)
  exact v0Cut0 _ hle2Q
    (v0WL (mpUsePref E U aTerm qTerm x twoQ (.var zp) (.var zu) (.var zv) hx htwoQ_le) (by v0m))

/-- **Syntactic Derivation of `MATPOW` inside `V¹` (`v1_derives_matPow`):**
Derives `∃ Y ≤ (2 * q) * a * a, matPowForm E Y a q` inside `CookNguyenProof .v1` via a single
bottom-up `Σ^B_1`-induction (`indSigmaB1`) across `k ≤ 2 * q`, populating heap layers
`p ≥ 2 * q - k` from their already-computed child layer `2 * p`. -/
def v1_derives_matPow (E Y : Nat) (aTerm qTerm : NumTerm) (hEY : E ≠ Y)
    (hYa : aTerm.hasStrVar Y = false) (hYq : qTerm.hasStrVar Y = false) :
    CookNguyenProof .v1 [] [] [.bExStr Y (matPowLenTerm aTerm qTerm) (matPowForm E Y aTerm qTerm)] := by
  let bStr := max (max E Y) (max (numTermMaxStrVar aTerm) (numTermMaxStrVar qTerm))
  let Z := bStr + 1; let W := Z + 1
  let b0 := max aTerm.maxVar qTerm.maxVar
  let x := b0 + 1; let idxVar := x + 1
  let twoQ := NumTerm.add qTerm qTerm
  let mLen := matPowLenTerm aTerm qTerm
  let φ := mpPref E Y aTerm qTerm x (.var x)
  have hx : b0 < x := by dsimp only [x]; omega
  have hZE : Z ≠ E := by dsimp only [Z, bStr]; omega
  have hZY : Z ≠ Y := by dsimp only [Z, bStr]; omega
  have hWE : W ≠ E := by dsimp only [W, Z, bStr]; omega
  have hWY : W ≠ Y := by dsimp only [W, Z, bStr]; omega
  have hWZ : W ≠ Z := by dsimp only [W, Z]; omega
  have hZ_a : aTerm.hasStrVar Z = false := numTerm_hasStrVar_of_gt aTerm (by dsimp only [Z, bStr]; omega)
  have hZ_q : qTerm.hasStrVar Z = false := numTerm_hasStrVar_of_gt qTerm (by dsimp only [Z, bStr]; omega)
  have hW_a : aTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt aTerm (by dsimp only [W, Z, bStr]; omega)
  have hW_q : qTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt qTerm (by dsimp only [W, Z, bStr]; omega)
  have hY_twoQ : twoQ.hasStrVar Y = false := by dsimp only [twoQ, NumTerm.hasStrVar]; simp [hYq]
  have hZ_twoQ : twoQ.hasStrVar Z = false := by dsimp only [twoQ, NumTerm.hasStrVar]; simp [hZ_q]
  have hW_twoQ : twoQ.hasStrVar W = false := by dsimp only [twoQ, NumTerm.hasStrVar]; simp [hW_q]
  have hZ_mLen : (matPowLenTerm aTerm qTerm).hasStrVar Z = false := by
    dsimp only [matPowLenTerm, NumTerm.hasStrVar]; simp [hZ_a, hZ_q]
  have hW_mLen : (matPowLenTerm aTerm qTerm).hasStrVar W = false := by
    dsimp only [matPowLenTerm, NumTerm.hasStrVar]; simp [hW_a, hW_q]
  have hind : CookNguyenProof .v1 [] [] [.bExStr Y mLen (φ.substNum x twoQ)] := by
    refine .indSigmaB1 rfl x twoQ mLen Y Z φ
      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (by dsimp only [twoQ, x, b0, NumTerm.maxVar]; omega)
      (by dsimp only [mLen, matPowLenTerm, x, b0, NumTerm.maxVar]; omega)
      (fun _ h => nomatch h) hZ_twoQ hZ_mLen
      (fun _ h => nomatch h) (fun _ h => nomatch h)
      (Or.inr (mpPref_hasStrVar E Y Z aTerm qTerm x (.var x) hZE hZY hZ_a hZ_q rfl))
      hY_twoQ ?_ ?_
    · refine cnCompCut W mLen (.const false) idxVar
        (by dsimp only [mLen, matPowLenTerm, idxVar, x, b0, NumTerm.maxVar]; omega)
        hW_mLen rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          have hsubW := sigmaB0_hasStrVar_substNum W x .zero rfl φ
            (mpPref_hasStrVar E Y W aTerm qTerm x (.var x) hWE hWY hW_a hW_q rfl)
          dsimp only [SigmaB1Form.hasStrVar, mLen]; simp [Ne.symm hWY, hW_mLen, hsubW]) ?_
      refine .exStrRename Y W mLen (φ.substNum x .zero) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_substNum,
          mpPref_renameStr E Y W aTerm qTerm x (.var x) (Ne.symm hEY) hYa hYq rfl]
      dsimp only [numTermRenameStr]
      refine cnV0ExtSingle (v0Cut1 (mpPref E W aTerm qTerm x .zero) ?_
        (v0WL (v0SubstShape x .zero (mpPref E W aTerm qTerm x (.var x))
          (mpPref E W aTerm qTerm x .zero)
          (mpPref_subst_shape E W aTerm qTerm x .zero hx (Nat.zero_le _))).2 (by v0m)))
      exact mpIntroPref E W aTerm qTerm x .zero hx (Nat.zero_le _) idxVar fun zp _ _ _ _ _ =>
        v0ArithBot2 (.lt (.var zp) (.add qTerm qTerm))
          (.le (.add qTerm qTerm) (.add (.var zp) .zero)) rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega
    · rw [mpPref_renameStr E Y Z aTerm qTerm x (.var x) (Ne.symm hEY) hYa hYq rfl]
      refine cnCompCut W mLen (mpPsiW E Z aTerm qTerm x (.var idxVar)) idxVar
        (by dsimp only [mLen, matPowLenTerm, idxVar, x, b0, NumTerm.maxVar]; omega)
        hW_mLen
        (mpPsiW_hasStrVar E Z W aTerm qTerm x (.var idxVar) hWE hWZ hW_a hW_q rfl)
        (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨Ne.symm hWZ, hW_mLen⟩)
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; exact hW_twoQ
          · rcases List.mem_singleton.mp h1 with rfl
            exact mpPref_hasStrVar E Z W aTerm qTerm x (.var x) hWE hWZ hW_a hW_q rfl)
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          have hsubW := sigmaB0_hasStrVar_substNum W x (.add (.var x) .one) rfl φ
            (mpPref_hasStrVar E Y W aTerm qTerm x (.var x) hWE hWY hW_a hW_q rfl)
          dsimp only [SigmaB1Form.hasStrVar, mLen]; simp [Ne.symm hWY, hW_mLen, hsubW]) ?_
      refine .exStrRename Y W mLen (φ.substNum x (.add (.var x) .one)) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_substNum,
          mpPref_renameStr E Y W aTerm qTerm x (.var x) (Ne.symm hEY) hYa hYq rfl]
      dsimp only [numTermRenameStr]
      exact cnV0ExtSingle (v0Cut1 (mpPref E W aTerm qTerm x (.add (.var x) .one))
        (mpStepV0 E W Z aTerm qTerm x idxVar hx (by dsimp only [idxVar]; omega))
        (v0WL (v0SubstShape x (.add (.var x) .one) (mpPref E W aTerm qTerm x (.var x))
          (mpPref E W aTerm qTerm x (.add (.var x) .one))
          (mpPref_subst_shape E W aTerm qTerm x (.add (.var x) .one) hx
            (by dsimp only [NumTerm.maxVar]; omega))).2 (by v0m)))
  refine .cutSigmaB1 Y Z mLen (φ.substNum x twoQ)
    (fun _ h => nomatch h) hZ_mLen (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [Ne.symm hZY, hZ_mLen, matPowForm_hasStrVar E Y Z aTerm qTerm hZE hZY hZ_a hZ_q])
    (Or.inr (sigmaB0_hasStrVar_substNum Z x twoQ hZ_twoQ φ
      (mpPref_hasStrVar E Y Z aTerm qTerm x (.var x) hZE hZY hZ_a hZ_q rfl)))
    (.exchR (Δ₁ := []) _ _ (.weakR _ hind)) ?_
  rw [sigmaB0RenameStr_substNum,
      mpPref_renameStr E Y Z aTerm qTerm x (.var x) (Ne.symm hEY) hYa hYq rfl,
      numTermRenameStr_unused Y Z twoQ hY_twoQ]
  refine .exStrRename Y Z mLen (matPowForm E Y aTerm qTerm) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_matPowForm E Y Z aTerm qTerm (Ne.symm hEY) hYa hYq]
  exact cnV0ExtSingle (v0Cut1 (mpPref E Z aTerm qTerm x twoQ)
    (v0SubstShape x twoQ (mpPref E Z aTerm qTerm x (.var x)) (mpPref E Z aTerm qTerm x twoQ)
      (mpPref_subst_shape E Z aTerm qTerm x twoQ hx
        (by dsimp only [twoQ, x, b0, NumTerm.maxVar]; omega))).1
    (v0WL (mpPref_to_matPowForm E Z aTerm qTerm x hx) (by v0m)))

/-- **Syntactic Inclusion `VNC² ⊆ V¹` (`CookNguyenProof`):** translates every `VNC2Proof` into a
`CookNguyenProof .v1` by replacing each `matPowAx` axiom instance with `v1_derives_matPow`. -/
def vnc2_sub_v1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    VNC2Proof L Γ Δ → CookNguyenProof .v1 L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (vnc2_sub_v1 π)
  | .weakL φ π => .weakL φ (vnc2_sub_v1 π)
  | .weakR δ π => .weakR δ (vnc2_sub_v1 π)
  | .contrL φ π => .contrL φ (vnc2_sub_v1 π)
  | .contrR δ π => .contrR δ (vnc2_sub_v1 π)
  | .exchL φ ψ π => .exchL φ ψ (vnc2_sub_v1 π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vnc2_sub_v1 π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vnc2_sub_v1 π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (vnc2_sub_v1 π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vnc2_sub_v1 p1) (vnc2_sub_v1 p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ (vnc2_sub_v1 p1) (vnc2_sub_v1 p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx hT .. => by cases hT
  | .pathAx hT .. => by cases hT
  | .connAx hT .. => by cases hT
  | .matPowAx _ E Y aTerm qTerm hYE hYa hYq =>
      cnLiftSingleton _ _ _ (v1_derives_matPow E Y aTerm qTerm (Ne.symm hYE) hYa hYq)
  | .indSigmaB1 hT .. => by cases hT

/-- **Syntactic Inclusion `VNC² ⊆ V¹` (`V1Proof = SecondOrderProof .v1`):** translates every
`VNC2Proof` directly into a `V1Proof` via `vnc2_sub_v1` and `cookNguyen_to_secondOrder`. -/
def vnc2_to_v1Proof {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VNC2Proof L Γ Δ) : V1Proof L Γ Δ :=
  cookNguyen_to_secondOrder (vnc2_sub_v1 π)

end PNP.VLVNLSecondOrder
