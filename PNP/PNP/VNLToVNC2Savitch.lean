/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNLToVNC2GraphCore

/-!
# Savitch Repeated Matrix Squaring Inclusion (`VNL ⊆ VNC²`)

This module establishes the syntactic inclusion `VNL ⊆ VNC²` in the Cook–Nguyen (2010, Chapter IX,
*Logical Foundations of Proof Complexity*) second-order bounded-arithmetic hierarchy:

- **`vnc2_derives_conn`:** Syntactic derivation of `∃ R ≤ (s + 1) * a, connForm E R a s` inside
  `VNC²` by applying `MATPOW` on the `(s + 1) * a`-vertex reflexive time-layered DAG of `E` with
  scale parameter `q = s + 1`, followed by downward `Σ^B_0`-induction across heap layers
  `1 ≤ p < 2 * q` establishing span-bound, zero-step identity, and left/right single-step transition
  equivalences whenever `q ≤ p * C < 2 * q` for a power of two `C`.
- **`vnl_sub_vnc2`:** Structural sequent translation `VNLProof L Γ Δ → VNC2Proof L Γ Δ`.

All definitions and proofs are computable and use only standard Lean axioms (`0` `sorry`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open VNLToVNC2GraphCore

/-! ## Section 2: 4-Tuple Quantifier Combinator & Savitch Scale-Layer Invariants -/

private structure BndParamPred4 (base : Nat) where
  -- 4-argument formula with ambient free variables `≤ base`.
  atTerm : NumTerm → NumTerm → NumTerm → NumTerm → SigmaB0Form
  -- Shape invariance requiring environment agreement only on variables `≤ base`.
  shape : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : NumTerm},
    (∀ v ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ v).evalLen ρ L = (s₂ v).evalLen ρ L) →
    (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
    (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
    (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L z₁ = evalSub s₂ ρ L z₂) →
    (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L w₁ = evalSub s₂ ρ L w₂) →
    SameArithShapeEnv C s₁ s₂ (atTerm x₁ y₁ z₁ w₁) (atTerm x₂ y₂ z₂ w₂)

private def mkBAll4 {base : Nat} (b₁ b₂ b₃ b₄ : NumTerm) (P : BndParamPred4 base) : SigmaB0Form :=
  let v₁ := base + 1; let v₂ := v₁ + 1; let v₃ := v₂ + 1; let v₄ := v₃ + 1
  .bAll v₁ b₁ (.bAll v₂ b₂ (.bAll v₃ b₃ (.bAll v₄ b₄
    (P.atTerm (.var v₁) (.var v₂) (.var v₃) (.var v₄)))))

private theorem shape_mkBAll4 {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {baseA baseB : Nat} (base0 : Nat) (hA : base0 ≤ baseA) (hB : base0 ≤ baseB)
    {b1a b1b b2a b2b b3a b3b b4a b4b : NumTerm}
    (PA : BndParamPred4 baseA) (PB : BndParamPred4 baseB)
    (hf : ∀ v ≤ base0, ∀ ρ L, satArithList C ρ L → (s₁ v).evalLen ρ L = (s₂ v).evalLen ρ L)
    (hb1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L b1a = evalSub s₂ ρ L b1b)
    (hb2 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L b2a = evalSub s₂ ρ L b2b)
    (hb3 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L b3a = evalSub s₂ ρ L b3b)
    (hb4 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L b4a = evalSub s₂ ρ L b4b)
    (hb2A : b2a.maxVar ≤ baseA) (hb2B : b2b.maxVar ≤ baseB)
    (hb3A : b3a.maxVar ≤ baseA) (hb3B : b3b.maxVar ≤ baseB)
    (hb4A : b4a.maxVar ≤ baseA) (hb4B : b4b.maxVar ≤ baseB)
    (hBody : ∀ {r₁ r₂ : Nat → NumTerm} {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : NumTerm},
      (∀ v ≤ base0, ∀ ρ L, satArithList C ρ L → (r₁ v).evalLen ρ L = (r₂ v).evalLen ρ L) →
      (∀ {u₁ u₂ : NumTerm}, u₁.maxVar ≤ baseA → u₂.maxVar ≤ baseB →
        (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) →
        ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L u₁ = evalSub r₂ ρ L u₂) →
      (∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L x₁ = evalSub r₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L y₁ = evalSub r₂ ρ L y₂) →
      (∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L z₁ = evalSub r₂ ρ L z₂) →
      (∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L w₁ = evalSub r₂ ρ L w₂) →
      SameArithShapeEnv C r₁ r₂ (PA.atTerm x₁ y₁ z₁ w₁) (PB.atTerm x₂ y₂ z₂ w₂)) :
    SameArithShapeEnv C s₁ s₂ (mkBAll4 b1a b2a b3a b4a PA) (mkBAll4 b1b b2b b3b b4b PB) := by
  let v1a := baseA + 1; let v2a := v1a + 1; let v3a := v2a + 1; let v4a := v3a + 1
  let v1b := baseB + 1; let v2b := v1b + 1; let v3b := v2b + 1; let v4b := v3b + 1
  dsimp only [mkBAll4]
  refine shape_bAll_fresh base0 v1a v1b (by dsimp only [v1a]; omega) (by dsimp only [v1b]; omega)
    b1a b1b _ _ hf hb1 fun sx hf1 hx => ?_
  have hb2_1 := evalSub_lift_upd v1a v1b sx hb2 (by dsimp only [v1a]; omega) (by dsimp only [v1b]; omega)
  have hb3_1 := evalSub_lift_upd v1a v1b sx hb3 (by dsimp only [v1a]; omega) (by dsimp only [v1b]; omega)
  have hb4_1 := evalSub_lift_upd v1a v1b sx hb4 (by dsimp only [v1a]; omega) (by dsimp only [v1b]; omega)
  refine shape_bAll_fresh base0 v2a v2b (by dsimp only [v2a, v1a]; omega) (by dsimp only [v2b, v1b]; omega)
    b2a b2b _ _ hf1 hb2_1 fun sy hf2 hy => ?_
  have hx2 := evalSub_lift_upd v2a v2b sy hx (by dsimp only [v2a, NumTerm.maxVar]; omega)
    (by dsimp only [v2b, NumTerm.maxVar]; omega)
  have hb3_2 := evalSub_lift_upd v2a v2b sy hb3_1 (by dsimp only [v2a, v1a]; omega)
    (by dsimp only [v2b, v1b]; omega)
  have hb4_2 := evalSub_lift_upd v2a v2b sy hb4_1 (by dsimp only [v2a, v1a]; omega)
    (by dsimp only [v2b, v1b]; omega)
  refine shape_bAll_fresh base0 v3a v3b (by dsimp only [v3a, v2a, v1a]; omega)
    (by dsimp only [v3b, v2b, v1b]; omega) b3a b3b _ _ hf2 hb3_2 fun sz hf3 hz => ?_
  have hx3 := evalSub_lift_upd v3a v3b sz hx2 (by dsimp only [v3a, v2a, NumTerm.maxVar]; omega)
    (by dsimp only [v3b, v2b, NumTerm.maxVar]; omega)
  have hy3 := evalSub_lift_upd v3a v3b sz hy (by dsimp only [v3a, NumTerm.maxVar]; omega)
    (by dsimp only [v3b, NumTerm.maxVar]; omega)
  have hb4_3 := evalSub_lift_upd v3a v3b sz hb4_2 (by dsimp only [v3a, v2a, v1a]; omega)
    (by dsimp only [v3b, v2b, v1b]; omega)
  refine shape_bAll_fresh base0 v4a v4b (by dsimp only [v4a, v3a, v2a, v1a]; omega)
    (by dsimp only [v4b, v3b, v2b, v1b]; omega) b4a b4b _ _ hf3 hb4_3 fun sw hf4 hw => ?_
  have hx4 := evalSub_lift_upd v4a v4b sw hx3 (by dsimp only [v4a, v3a, v2a, NumTerm.maxVar]; omega)
    (by dsimp only [v4b, v3b, v2b, NumTerm.maxVar]; omega)
  have hy4 := evalSub_lift_upd v4a v4b sw hy3 (by dsimp only [v4a, v3a, NumTerm.maxVar]; omega)
    (by dsimp only [v4b, v3b, NumTerm.maxVar]; omega)
  have hz4 := evalSub_lift_upd v4a v4b sw hz (by dsimp only [v4a, NumTerm.maxVar]; omega)
    (by dsimp only [v4b, NumTerm.maxVar]; omega)
  exact hBody hf4
    (fun {u₁ u₂} hu1 hu2 hu =>
      evalSub_lift_upd v4a v4b sw
        (evalSub_lift_upd v3a v3b sz
          (evalSub_lift_upd v2a v2b sy
            (evalSub_lift_upd v1a v1b sx hu (by dsimp only [v1a]; omega) (by dsimp only [v1b]; omega))
            (by dsimp only [v2a, v1a]; omega) (by dsimp only [v2b, v1b]; omega))
          (by dsimp only [v3a, v2a, v1a]; omega) (by dsimp only [v3b, v2b, v1b]; omega))
        (by dsimp only [v4a, v3a, v2a, v1a]; omega) (by dsimp only [v4b, v3b, v2b, v1b]; omega))
    hx4 hy4 hz4 hw

private def mkBAll4_p1 {base : Nat} (b₂ b₃ b₄ : NumTerm) (hb₂ : b₂.maxVar ≤ base)
    (hb₃ : b₃.maxVar ≤ base) (hb₄ : b₄.maxVar ≤ base) (P : BndParamPred4 base) :
    BndParamPred base where
  atTerm xt :=
    let v2 := max base xt.maxVar + 1; let v3 := v2 + 1; let v4 := v3 + 1
    .bAll v2 b₂ (.bAll v3 b₃ (.bAll v4 b₄ (P.atTerm xt (.var v2) (.var v3) (.var v4))))
  shape {_ _ _ xt1 xt2} hf hxt := by
    let v2a := max base xt1.maxVar + 1; let v3a := v2a + 1; let v4a := v3a + 1
    let v2b := max base xt2.maxVar + 1; let v3b := v2b + 1; let v4b := v3b + 1
    refine shape_bAll_fresh base v2a v2b (by dsimp only [v2a]; omega) (by dsimp only [v2b]; omega)
      b₂ b₂ _ _ hf (evalSub_term_of_le b₂ hb₂ hf) fun sy hf1 hy => ?_
    have hxt1 := evalSub_lift_upd v2a v2b sy hxt (by dsimp only [v2a]; omega) (by dsimp only [v2b]; omega)
    refine shape_bAll_fresh base v3a v3b (by dsimp only [v3a, v2a]; omega) (by dsimp only [v3b, v2b]; omega)
      b₃ b₃ _ _ hf1 (evalSub_term_of_le b₃ hb₃ hf1) fun sz hf2 hz => ?_
    have hxt2 := evalSub_lift_upd v3a v3b sz hxt1 (by dsimp only [v3a, v2a]; omega)
      (by dsimp only [v3b, v2b]; omega)
    have hy2 := evalSub_lift_upd v3a v3b sz hy (by dsimp only [v3a, NumTerm.maxVar]; omega)
      (by dsimp only [v3b, NumTerm.maxVar]; omega)
    refine shape_bAll_fresh base v4a v4b (by dsimp only [v4a, v3a, v2a]; omega)
      (by dsimp only [v4b, v3b, v2b]; omega) b₄ b₄ _ _ hf2 (evalSub_term_of_le b₄ hb₄ hf2)
      fun sw hf3 hw => P.shape hf3
        (evalSub_lift_upd v4a v4b sw hxt2 (by dsimp only [v4a, v3a, v2a]; omega)
          (by dsimp only [v4b, v3b, v2b]; omega))
        (evalSub_lift_upd v4a v4b sw hy2 (by dsimp only [v4a, v3a, NumTerm.maxVar]; omega)
          (by dsimp only [v4b, v3b, NumTerm.maxVar]; omega))
        (evalSub_lift_upd v4a v4b sw hz (by dsimp only [v4a, NumTerm.maxVar]; omega)
          (by dsimp only [v4b, NumTerm.maxVar]; omega)) hw

private def mkBAll4_p2 {base : Nat} (b₃ b₄ xt : NumTerm)
    (hb₃ : b₃.maxVar ≤ base) (hb₄ : b₄.maxVar ≤ base) (P : BndParamPred4 base) :
    BndParamPred (max base xt.maxVar) where
  atTerm yt :=
    let bX := max base xt.maxVar
    let v3 := max bX yt.maxVar + 1; let v4 := v3 + 1
    .bAll v3 b₃ (.bAll v4 b₄ (P.atTerm xt yt (.var v3) (.var v4)))
  shape {_ _ _ yt1 yt2} hf hyt := by
    let bX := max base xt.maxVar
    let v3a := max bX yt1.maxVar + 1; let v4a := v3a + 1
    let v3b := max bX yt2.maxVar + 1; let v4b := v3b + 1
    refine shape_bAll_fresh bX v3a v3b (by dsimp only [v3a]; omega) (by dsimp only [v3b]; omega)
      b₃ b₃ _ _ hf (evalSub_term_of_le b₃ (Nat.le_trans hb₃ (Nat.le_max_left _ _)) hf) fun sz hf1 hz => ?_
    have hyt1 := evalSub_lift_upd v3a v3b sz hyt (by dsimp only [v3a]; omega) (by dsimp only [v3b]; omega)
    refine shape_bAll_fresh bX v4a v4b (by dsimp only [v4a, v3a]; omega) (by dsimp only [v4b, v3b]; omega)
      b₄ b₄ _ _ hf1 (evalSub_term_of_le b₄ (Nat.le_trans hb₄ (Nat.le_max_left _ _)) hf1)
      fun sw hf2 hw => P.shape
        (fun v hv => hf2 v (Nat.le_trans hv (Nat.le_max_left _ _)))
        (evalSub_term_of_le xt (Nat.le_max_right _ _) hf2)
        (evalSub_lift_upd v4a v4b sw hyt1 (by dsimp only [v4a, v3a]; omega) (by dsimp only [v4b, v3b]; omega))
        (evalSub_lift_upd v4a v4b sw hz (by dsimp only [v4a, NumTerm.maxVar]; omega)
          (by dsimp only [v4b, NumTerm.maxVar]; omega)) hw

private def mkBAll4_p3 {base : Nat} (b₄ xt yt : NumTerm)
    (hb₄ : b₄.maxVar ≤ base) (P : BndParamPred4 base) :
    BndParamPred (max (max base xt.maxVar) yt.maxVar) where
  atTerm zt :=
    let bXY := max (max base xt.maxVar) yt.maxVar
    let v4 := max bXY zt.maxVar + 1
    .bAll v4 b₄ (P.atTerm xt yt zt (.var v4))
  shape {_ _ _ zt1 zt2} hf hzt := by
    let bXY := max (max base xt.maxVar) yt.maxVar
    let v4a := max bXY zt1.maxVar + 1; let v4b := max bXY zt2.maxVar + 1
    exact shape_bAll_fresh bXY v4a v4b (by dsimp only [v4a]; omega) (by dsimp only [v4b]; omega)
      b₄ b₄ _ _ hf
      (evalSub_term_of_le b₄ (Nat.le_trans hb₄ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf)
      fun sw hf1 hw => P.shape
        (fun v hv => hf1 v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
        (evalSub_term_of_le xt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf1)
        (evalSub_term_of_le yt (Nat.le_max_right _ _) hf1)
        (evalSub_lift_upd v4a v4b sw hzt (by dsimp only [v4a]; omega) (by dsimp only [v4b]; omega)) hw

private def mkBAll4_p4 {base : Nat} (xt yt zt : NumTerm) (P : BndParamPred4 base) :
    BndParamPred (max (max (max base xt.maxVar) yt.maxVar) zt.maxVar) where
  atTerm wt := P.atTerm xt yt zt wt
  shape hf hwt := P.shape
    (fun v hv => hf v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))))
    (evalSub_term_of_le xt (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hf)
    (evalSub_term_of_le yt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hf)
    (evalSub_term_of_le zt (Nat.le_max_right _ _) hf) hwt

private def bAll4R {base : Nat} {Γ Δ : List SigmaB0Form} (b₁ b₂ b₃ b₄ : NumTerm)
    (hb₂ : b₂.maxVar ≤ base) (hb₃ : b₃.maxVar ≤ base) (hb₄ : b₄.maxVar ≤ base)
    (P : BndParamPred4 base) (bnd : Nat)
    (hBody : ∀ z₁ z₂ z₃ z₄ : Nat, bnd < z₁ → z₁ < z₂ → z₂ < z₃ → z₃ < z₄ →
      V0ExtProof (.lt (.var z₁) b₁ :: .lt (.var z₂) b₂ :: .lt (.var z₃) b₃ :: .lt (.var z₄) b₄ :: Γ)
        (P.atTerm (.var z₁) (.var z₂) (.var z₃) (.var z₄) :: Δ)) :
    V0ExtProof Γ (mkBAll4 b₁ b₂ b₃ b₄ P :: Δ) := by
  let v1 := base + 1
  let P1 := mkBAll4_p1 b₂ b₃ b₄ hb₂ hb₃ hb₄ P
  have h1 : mkBAll4 b₁ b₂ b₃ b₄ P = .bAll v1 b₁ (P1.atTerm (.var v1)) := by
    have hv2 : max base (NumTerm.var v1).maxVar + 1 = v1 + 1 := by
      dsimp only [v1, NumTerm.maxVar]; omega
    dsimp only [mkBAll4, P1, mkBAll4_p1]; rw [hv2]
  rw [h1]
  refine bAllR_p v1 (by dsimp only [v1]; omega) b₁ P1 (max bnd base + 2) fun z₁ _ => ?_
  let v2 := max base (NumTerm.var z₁).maxVar + 1
  let P2 := mkBAll4_p2 b₃ b₄ (.var z₁) hb₃ hb₄ P
  have h2 : P1.atTerm (.var z₁) = .bAll v2 b₂ (P2.atTerm (.var v2)) := by
    have hv3 : max (max base (NumTerm.var z₁).maxVar) (NumTerm.var v2).maxVar + 1 = v2 + 1 := by
      dsimp only [v2, NumTerm.maxVar]; omega
    dsimp only [P1, mkBAll4_p1, P2, mkBAll4_p2]; rw [hv3]
  rw [h2]
  refine bAllR_p v2 (by dsimp only [v2, NumTerm.maxVar]; omega) b₂ P2 (z₁ + 2) fun z₂ _ => ?_
  let v3 := max (max base (NumTerm.var z₁).maxVar) (NumTerm.var z₂).maxVar + 1
  let P3 := mkBAll4_p3 b₄ (.var z₁) (.var z₂) hb₄ P
  have h3 : P2.atTerm (.var z₂) = .bAll v3 b₃ (P3.atTerm (.var v3)) := by
    have hv4 : max (max (max base (NumTerm.var z₁).maxVar) (NumTerm.var z₂).maxVar)
        (NumTerm.var v3).maxVar + 1 = v3 + 1 := by
      dsimp only [v3, NumTerm.maxVar]; omega
    dsimp only [P2, mkBAll4_p2, P3, mkBAll4_p3]; rw [hv4]
  rw [h3]
  refine bAllR_p v3 (by dsimp only [v3, NumTerm.maxVar]; omega) b₃ P3 (z₂ + 2) fun z₃ _ => ?_
  let v4 := max (max (max base (NumTerm.var z₁).maxVar) (NumTerm.var z₂).maxVar)
    (NumTerm.var z₃).maxVar + 1
  let P4 := mkBAll4_p4 (.var z₁) (.var z₂) (.var z₃) P
  exact bAllR_p v4 (by dsimp only [v4, NumTerm.maxVar]; omega) b₄ P4 (z₃ + 2) fun z₄ _ =>
    v0WL (hBody z₁ z₂ z₃ z₄ (by omega) (by omega) (by omega) (by omega)) (by v0m)

private def bAll4L {base : Nat} {Γ Δ : List SigmaB0Form} (b₁ b₂ b₃ b₄ t₁ t₂ t₃ t₄ : NumTerm)
    (hb₂ : b₂.maxVar ≤ base) (hb₃ : b₃.maxVar ≤ base) (hb₄ : b₄.maxVar ≤ base)
    (P : BndParamPred4 base)
    (hIn : mkBAll4 b₁ b₂ b₃ b₄ P ∈ Γ)
    (ht₁ : V0ExtProof Γ (.lt t₁ b₁ :: Δ))
    (ht₂ : V0ExtProof Γ (.lt t₂ b₂ :: Δ))
    (ht₃ : V0ExtProof Γ (.lt t₃ b₃ :: Δ))
    (ht₄ : V0ExtProof Γ (.lt t₄ b₄ :: Δ))
    (hCont : V0ExtProof (P.atTerm t₁ t₂ t₃ t₄ :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let v1 := base + 1
  let v2 := max base t₁.maxVar + 1
  let v3 := max (max base t₁.maxVar) t₂.maxVar + 1
  let v4 := max (max (max base t₁.maxVar) t₂.maxVar) t₃.maxVar + 1
  let P1 := mkBAll4_p1 b₂ b₃ b₄ hb₂ hb₃ hb₄ P
  let P2 := mkBAll4_p2 b₃ b₄ t₁ hb₃ hb₄ P
  let P3 := mkBAll4_p3 b₄ t₁ t₂ hb₄ P
  let P4 := mkBAll4_p4 t₁ t₂ t₃ P
  have h1 : mkBAll4 b₁ b₂ b₃ b₄ P = .bAll v1 b₁ (P1.atTerm (.var v1)) := by
    have hv2 : max base (NumTerm.var v1).maxVar + 1 = v1 + 1 := by
      dsimp only [v1, NumTerm.maxVar]; omega
    dsimp only [mkBAll4, P1, mkBAll4_p1]; rw [hv2]
  have h2 : P1.atTerm t₁ = .bAll v2 b₂ (P2.atTerm (.var v2)) := by
    have hv3 : max (max base t₁.maxVar) (NumTerm.var v2).maxVar + 1 = v2 + 1 := by
      dsimp only [v2, NumTerm.maxVar]; omega
    dsimp only [P1, mkBAll4_p1, P2, mkBAll4_p2]; rw [hv3]
  have h3 : P2.atTerm t₂ = .bAll v3 b₃ (P3.atTerm (.var v3)) := by
    have hv4 : max (max (max base t₁.maxVar) t₂.maxVar) (NumTerm.var v3).maxVar + 1 = v3 + 1 := by
      dsimp only [v3, NumTerm.maxVar]; omega
    dsimp only [P2, mkBAll4_p2, P3, mkBAll4_p3]; rw [hv4]
  refine .cut (.lt t₁ b₁) ht₁ (.cut (.lt t₂ b₂) (v0W ht₂ (by v0m) (by v0m))
    (.cut (.lt t₃ b₃) (v0W ht₃ (by v0m) (by v0m))
      (.cut (.lt t₄ b₄) (v0W ht₄ (by v0m) (by v0m)) ?_)))
  have hInst : V0ExtProof [mkBAll4 b₁ b₂ b₃ b₄ P, .lt t₁ b₁, .lt t₂ b₂, .lt t₃ b₃, .lt t₄ b₄]
      [P.atTerm t₁ t₂ t₃ t₄] := by
    rw [h1]
    refine bAllL_p v1 (by dsimp only [v1]; omega) b₁ t₁ P1 (v0Hyp (.lt t₁ b₁)) ?_
    rw [h2]
    refine bAllL_p v2 (by dsimp only [v2]; omega) b₂ t₂ P2 (v0Hyp (.lt t₂ b₂)) ?_
    rw [h3]
    refine bAllL_p v3 (by dsimp only [v3]; omega) b₃ t₃ P3 (v0Hyp (.lt t₃ b₃)) ?_
    exact bAllL_p v4 (by dsimp only [v4]; omega) b₄ t₄ P4 (v0Hyp (.lt t₄ b₄)) (v0Hyp _)
  exact v0CutW (P.atTerm t₁ t₂ t₃ t₄) hInst
    (mCons (mTail (mTail (mTail (mTail hIn))))
      (mCons (mTail (mTail (mTail mHead)))
        (mCons (mTail (mTail mHead)) (mCons (mTail mHead) (mCons mHead mNil)))))
    (v0W hCont (by v0m) (by v0m))

private def savProp1Pred (M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) :
    BndParamPred4 (max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar)) where
  atTerm t1 u t2 v :=
    .imp (savCell M aTerm sTerm pTerm t1 u t2 v) (.and (.le t1 t2) (.le t2 (.add t1 cTerm)))
  shape hf ht1 hu ht2 hv := by
    have hp := evalSub_term_of_le pTerm
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
    have hc := evalSub_term_of_le cTerm
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf
    exact sameArithShapeEnv_imp
      (savCell_shape M aTerm sTerm (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
        hp ht1 hu ht2 hv)
      ⟨fun ρ L hC => by show evalSub _ ρ L _ ≤ evalSub _ ρ L _ ↔ _; rw [ht1 ρ L hC, ht2 ρ L hC],
       fun ρ L hC => by
         have e1 := ht1 ρ L hC; have e2 := ht2 ρ L hC; have e3 := hc ρ L hC
         dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩

private def savProp1 (M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) : SigmaB0Form :=
  let qTerm := NumTerm.add sTerm .one
  mkBAll4 qTerm aTerm qTerm aTerm (savProp1Pred M aTerm sTerm pTerm cTerm)

private def savProp2Pred (M : Nat) (aTerm sTerm pTerm : NumTerm) :
    BndParamPred4 (max (max aTerm.maxVar sTerm.maxVar) pTerm.maxVar) where
  atTerm t u v _ := .iff (savCell M aTerm sTerm pTerm t u t v) (.eq u v)
  shape hf ht hu hv _ :=
    sameArithShapeEnv_iff
      (savCell_shape M aTerm sTerm (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
        (evalSub_term_of_le pTerm (Nat.le_max_right _ _) hf) ht hu ht hv)
      (fun ρ L hC => by show evalSub _ ρ L _ = evalSub _ ρ L _ ↔ _; rw [hu ρ L hC, hv ρ L hC])

private def savProp2 (M : Nat) (aTerm sTerm pTerm : NumTerm) : SigmaB0Form :=
  let qTerm := NumTerm.add sTerm .one
  mkBAll4 qTerm aTerm aTerm .one (savProp2Pred M aTerm sTerm pTerm)

private def savEx3 (E M : Nat) (aTerm sTerm pTerm t1 u t' v : NumTerm) : SigmaB0Form :=
  let b := max (max aTerm.maxVar sTerm.maxVar)
    (max pTerm.maxVar (max t1.maxVar (max u.maxVar (max t'.maxVar v.maxVar))))
  let w := b + 1
  .bEx w aTerm (.and (savCell M aTerm sTerm pTerm t1 u t' (.var w)) (savReflEdge E aTerm (.var w) v))

private theorem savEx3_shape {C : List SigmaB0Form} (E M : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {p1 p2 t1a t1b u1 u2 t'a t'b v1 v2 : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p1 = evalSub s₂ ρ L p2)
    (ht1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t1a = evalSub s₂ ρ L t1b)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u1 = evalSub s₂ ρ L u2)
    (ht' : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t'a = evalSub s₂ ρ L t'b)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v1 = evalSub s₂ ρ L v2) :
    SameArithShapeEnv C s₁ s₂
      (savEx3 E M aTerm sTerm p1 t1a u1 t'a v1)
      (savEx3 E M aTerm sTerm p2 t1b u2 t'b v2) := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let w1 := max b0 (max p1.maxVar (max t1a.maxVar (max u1.maxVar (max t'a.maxVar v1.maxVar)))) + 1
  let w2 := max b0 (max p2.maxVar (max t1b.maxVar (max u2.maxVar (max t'b.maxVar v2.maxVar)))) + 1
  dsimp only [savEx3]
  refine shape_bEx_fresh b0 w1 w2 (by dsimp only [w1]; omega) (by dsimp only [w2]; omega)
    aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf) fun sw hf1 hw =>
    ⟨savCell_shape M aTerm sTerm hf1
        (evalSub_lift_upd w1 w2 sw hp (by dsimp only [w1]; omega) (by dsimp only [w2]; omega))
        (evalSub_lift_upd w1 w2 sw ht1 (by dsimp only [w1]; omega) (by dsimp only [w2]; omega))
        (evalSub_lift_upd w1 w2 sw hu (by dsimp only [w1]; omega) (by dsimp only [w2]; omega))
        (evalSub_lift_upd w1 w2 sw ht' (by dsimp only [w1]; omega) (by dsimp only [w2]; omega)) hw,
      savReflEdge_shape E (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1) hw
        (evalSub_lift_upd w1 w2 sw hv (by dsimp only [w1]; omega) (by dsimp only [w2]; omega))⟩

private def savWit3 (E M : Nat) (aTerm sTerm pTerm t1 u t' v wTerm : NumTerm) :
    V0ExtProof [.lt wTerm aTerm, savCell M aTerm sTerm pTerm t1 u t' wTerm,
      savReflEdge E aTerm wTerm v]
      [savEx3 E M aTerm sTerm pTerm t1 u t' v] := by
  let b := max (max aTerm.maxVar sTerm.maxVar)
    (max pTerm.maxVar (max t1.maxVar (max u.maxVar (max t'.maxVar v.maxVar))))
  let w := b + 1
  let Pw : BndParamPred b :=
    { atTerm := fun wt =>
        .and (savCell M aTerm sTerm pTerm t1 u t' wt) (savReflEdge E aTerm wt v)
      shape := fun hf hwt =>
        ⟨savCell_shape M aTerm sTerm
            (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
            (evalSub_term_of_le pTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
            (evalSub_term_of_le t1 (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf)
            (evalSub_term_of_le u (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hf)
            (evalSub_term_of_le t' (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hf) hwt,
          savReflEdge_shape E
            (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
            hwt
            (evalSub_term_of_le v (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hf)⟩ }
  exact bExR_p w (by dsimp only [w]; omega) aTerm wTerm Pw (v0Hyp (.lt wTerm aTerm))
    (.andR _ _ (v0Hyp _) (v0Hyp _))

private def savElim3 {Γ Δ : List SigmaB0Form} (E M : Nat) (aTerm sTerm pTerm t1 u t' v : NumTerm)
    (bnd : Nat) (hBody : ∀ zw : Nat, bnd < zw →
      V0ExtProof (.lt (.var zw) aTerm :: savCell M aTerm sTerm pTerm t1 u t' (.var zw) ::
        savReflEdge E aTerm (.var zw) v :: Γ) Δ) :
    V0ExtProof (savEx3 E M aTerm sTerm pTerm t1 u t' v :: Γ) Δ := by
  let b := max (max aTerm.maxVar sTerm.maxVar)
    (max pTerm.maxVar (max t1.maxVar (max u.maxVar (max t'.maxVar v.maxVar))))
  let w := b + 1
  let Pw : BndParamPred b :=
    { atTerm := fun wt =>
        .and (savCell M aTerm sTerm pTerm t1 u t' wt) (savReflEdge E aTerm wt v)
      shape := fun hf hwt =>
        ⟨savCell_shape M aTerm sTerm
            (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
            (evalSub_term_of_le pTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
            (evalSub_term_of_le t1 (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf)
            (evalSub_term_of_le u (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hf)
            (evalSub_term_of_le t' (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hf) hwt,
          savReflEdge_shape E
            (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
            hwt
            (evalSub_term_of_le v (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hf)⟩ }
  exact bExL_p w (by dsimp only [w]; omega) aTerm Pw (max bnd b + 2) fun zw _ =>
    v0SwapL _ _ (v0AndL _ _ (v0WL (hBody zw (by omega)) (by v0m)))

private def savProp3Pred (E M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) :
    BndParamPred4 (max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar)) where
  atTerm t1 u t' v :=
    .imp (.and (.le t1 t') (.le (.add t' .one) (.add t1 cTerm)))
      (.iff (savCell M aTerm sTerm pTerm t1 u (.add t' .one) v)
        (savEx3 E M aTerm sTerm pTerm t1 u t' v))
  shape hf ht1 hu ht' hv := by
    have hp := evalSub_term_of_le pTerm
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
    have hc := evalSub_term_of_le cTerm
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf
    exact sameArithShapeEnv_imp
      ⟨fun ρ L hC => by show evalSub _ ρ L _ ≤ evalSub _ ρ L _ ↔ _; rw [ht1 ρ L hC, ht' ρ L hC],
       fun ρ L hC => by
         have e1 := ht' ρ L hC; have e2 := ht1 ρ L hC; have e3 := hc ρ L hC
         dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩
      (sameArithShapeEnv_iff
        (savCell_shape M aTerm sTerm (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
          hp ht1 hu
          (fun ρ L hC => by
            have e1 := ht' ρ L hC; dsimp only [evalSub, NumTerm.evalLen] at e1 ⊢; rw [e1])
          hv)
        (savEx3_shape E M aTerm sTerm (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
          hp ht1 hu ht' hv))

private def savProp3 (E M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) : SigmaB0Form :=
  let qTerm := NumTerm.add sTerm .one
  mkBAll4 qTerm aTerm sTerm aTerm (savProp3Pred E M aTerm sTerm pTerm cTerm)

private def savEx4 (E M : Nat) (aTerm sTerm pTerm t1 u t2 v : NumTerm) : SigmaB0Form :=
  let b := max (max aTerm.maxVar sTerm.maxVar)
    (max pTerm.maxVar (max t1.maxVar (max u.maxVar (max t2.maxVar v.maxVar))))
  let z := b + 1
  .bEx z aTerm
    (.and (savReflEdge E aTerm u (.var z))
      (savCell M aTerm sTerm pTerm (.add t1 .one) (.var z) t2 v))

private theorem savEx4_shape {C : List SigmaB0Form} (E M : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {p1 p2 t1a t1b u1 u2 t2a t2b v1 v2 : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p1 = evalSub s₂ ρ L p2)
    (ht1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t1a = evalSub s₂ ρ L t1b)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u1 = evalSub s₂ ρ L u2)
    (ht2 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t2a = evalSub s₂ ρ L t2b)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v1 = evalSub s₂ ρ L v2) :
    SameArithShapeEnv C s₁ s₂
      (savEx4 E M aTerm sTerm p1 t1a u1 t2a v1)
      (savEx4 E M aTerm sTerm p2 t1b u2 t2b v2) := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let z1 := max b0 (max p1.maxVar (max t1a.maxVar (max u1.maxVar (max t2a.maxVar v1.maxVar)))) + 1
  let z2 := max b0 (max p2.maxVar (max t1b.maxVar (max u2.maxVar (max t2b.maxVar v2.maxVar)))) + 1
  dsimp only [savEx4]
  refine shape_bEx_fresh b0 z1 z2 (by dsimp only [z1]; omega) (by dsimp only [z2]; omega)
    aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf) fun sz hf1 hz =>
    ⟨savReflEdge_shape E (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1)
        (evalSub_lift_upd z1 z2 sz hu (by dsimp only [z1]; omega) (by dsimp only [z2]; omega)) hz,
      savCell_shape M aTerm sTerm hf1
        (evalSub_lift_upd z1 z2 sz hp (by dsimp only [z1]; omega) (by dsimp only [z2]; omega))
        (fun ρ L hC => by
          have e1 := evalSub_lift_upd z1 z2 sz ht1 (by dsimp only [z1]; omega)
            (by dsimp only [z2]; omega) ρ L hC
          dsimp only [evalSub, NumTerm.evalLen] at e1 ⊢; rw [e1])
        hz
        (evalSub_lift_upd z1 z2 sz ht2 (by dsimp only [z1]; omega) (by dsimp only [z2]; omega))
        (evalSub_lift_upd z1 z2 sz hv (by dsimp only [z1]; omega) (by dsimp only [z2]; omega))⟩

private def savWit4 (E M : Nat) (aTerm sTerm pTerm t1 u t2 v zTerm : NumTerm) :
    V0ExtProof [.lt zTerm aTerm, savReflEdge E aTerm u zTerm,
      savCell M aTerm sTerm pTerm (.add t1 .one) zTerm t2 v]
      [savEx4 E M aTerm sTerm pTerm t1 u t2 v] := by
  let b := max (max aTerm.maxVar sTerm.maxVar)
    (max pTerm.maxVar (max t1.maxVar (max u.maxVar (max t2.maxVar v.maxVar))))
  let z := b + 1
  let Pz : BndParamPred b :=
    { atTerm := fun zt =>
        .and (savReflEdge E aTerm u zt) (savCell M aTerm sTerm pTerm (.add t1 .one) zt t2 v)
      shape := fun hf hzt =>
        ⟨savReflEdge_shape E
            (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
            (evalSub_term_of_le u (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hf) hzt,
          savCell_shape M aTerm sTerm
            (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
            (evalSub_term_of_le pTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
            (fun ρ L hC => by
              have e1 := evalSub_term_of_le t1 (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf ρ L hC
              dsimp only [evalSub, NumTerm.evalLen] at e1 ⊢; rw [e1])
            hzt
            (evalSub_term_of_le t2 (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hf)
            (evalSub_term_of_le v (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hf)⟩ }
  exact bExR_p z (by dsimp only [z]; omega) aTerm zTerm Pz (v0Hyp (.lt zTerm aTerm))
    (.andR _ _ (v0Hyp _) (v0Hyp _))

private def savElim4 {Γ Δ : List SigmaB0Form} (E M : Nat) (aTerm sTerm pTerm t1 u t2 v : NumTerm)
    (bnd : Nat) (hBody : ∀ zz : Nat, bnd < zz →
      V0ExtProof (.lt (.var zz) aTerm :: savReflEdge E aTerm u (.var zz) ::
        savCell M aTerm sTerm pTerm (.add t1 .one) (.var zz) t2 v :: Γ) Δ) :
    V0ExtProof (savEx4 E M aTerm sTerm pTerm t1 u t2 v :: Γ) Δ := by
  let b := max (max aTerm.maxVar sTerm.maxVar)
    (max pTerm.maxVar (max t1.maxVar (max u.maxVar (max t2.maxVar v.maxVar))))
  let z := b + 1
  let Pz : BndParamPred b :=
    { atTerm := fun zt =>
        .and (savReflEdge E aTerm u zt) (savCell M aTerm sTerm pTerm (.add t1 .one) zt t2 v)
      shape := fun hf hzt =>
        ⟨savReflEdge_shape E
            (evalSub_term_of_le aTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf)
            (evalSub_term_of_le u (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hf) hzt,
          savCell_shape M aTerm sTerm
            (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
            (evalSub_term_of_le pTerm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf)
            (fun ρ L hC => by
              have e1 := evalSub_term_of_le t1 (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hf ρ L hC
              dsimp only [evalSub, NumTerm.evalLen] at e1 ⊢; rw [e1])
            hzt
            (evalSub_term_of_le t2 (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hf)
            (evalSub_term_of_le v (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) hf)⟩ }
  exact bExL_p z (by dsimp only [z]; omega) aTerm Pz (max bnd b + 2) fun zz _ =>
    v0SwapL _ _ (v0AndL _ _ (v0WL (hBody zz (by omega)) (by v0m)))

private def savProp4Pred (E M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) :
    BndParamPred4 (max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar)) where
  atTerm t1 u t2 v :=
    .imp (.and (.le (.add t1 .one) t2) (.le t2 (.add t1 cTerm)))
      (.iff (savCell M aTerm sTerm pTerm t1 u t2 v)
        (savEx4 E M aTerm sTerm pTerm t1 u t2 v))
  shape hf ht1 hu ht2 hv := by
    have hp := evalSub_term_of_le pTerm
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
    have hc := evalSub_term_of_le cTerm
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf
    exact sameArithShapeEnv_imp
      ⟨fun ρ L hC => by
         have e1 := ht1 ρ L hC; have e2 := ht2 ρ L hC
         dsimp only [evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2],
       fun ρ L hC => by
         have e1 := ht2 ρ L hC; have e2 := ht1 ρ L hC; have e3 := hc ρ L hC
         dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩
      (sameArithShapeEnv_iff
        (savCell_shape M aTerm sTerm (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
          hp ht1 hu ht2 hv)
        (savEx4_shape E M aTerm sTerm (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
          hp ht1 hu ht2 hv))

private def savProp4 (E M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) : SigmaB0Form :=
  let qTerm := NumTerm.add sTerm .one
  mkBAll4 sTerm aTerm qTerm aTerm (savProp4Pred E M aTerm sTerm pTerm cTerm)

private def savLayerProp (E M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) : SigmaB0Form :=
  .and (savProp1 M aTerm sTerm pTerm cTerm)
    (.and (savProp2 M aTerm sTerm pTerm)
      (.and (savProp3 E M aTerm sTerm pTerm cTerm) (savProp4 E M aTerm sTerm pTerm cTerm)))

private theorem savLayerProp_shape {C : List SigmaB0Form} (E M : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {p1 p2 c1 c2 : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p1 = evalSub s₂ ρ L p2)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c1 = evalSub s₂ ρ L c2) :
    SameArithShapeEnv C s₁ s₂
      (savLayerProp E M aTerm sTerm p1 c1)
      (savLayerProp E M aTerm sTerm p2 c2) := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let qTerm := NumTerm.add sTerm .one
  have ha := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf
  have hs := evalSub_term_of_le sTerm (Nat.le_max_right _ _) hf
  have hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L qTerm = evalSub s₂ ρ L qTerm :=
    evalSub_term_of_le qTerm (Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩) hf
  have haL1 : aTerm.maxVar ≤ max b0 (max p1.maxVar c1.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have haL2 : aTerm.maxVar ≤ max b0 (max p2.maxVar c2.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hsL1 : sTerm.maxVar ≤ max b0 (max p1.maxVar c1.maxVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hsL2 : sTerm.maxVar ≤ max b0 (max p2.maxVar c2.maxVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hqL1 : qTerm.maxVar ≤ max b0 (max p1.maxVar c1.maxVar) :=
    Nat.max_le.mpr ⟨hsL1, Nat.zero_le _⟩
  have hqL2 : qTerm.maxVar ≤ max b0 (max p2.maxVar c2.maxVar) :=
    Nat.max_le.mpr ⟨hsL2, Nat.zero_le _⟩
  have hpL1 : p1.maxVar ≤ max b0 (max p1.maxVar c1.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hpL2 : p2.maxVar ≤ max b0 (max p2.maxVar c2.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hcL1 : c1.maxVar ≤ max b0 (max p1.maxVar c1.maxVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hcL2 : c2.maxVar ≤ max b0 (max p2.maxVar c2.maxVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  dsimp only [savLayerProp, savProp1, savProp2, savProp3, savProp4]
  refine ⟨shape_mkBAll4 b0 (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      (savProp1Pred M aTerm sTerm p1 c1) (savProp1Pred M aTerm sTerm p2 c2)
      hf hq ha hq ha haL1 haL2 hqL1 hqL2 haL1 haL2 ?_,
    ⟨shape_mkBAll4 b0 (Nat.le_max_left _ _) (Nat.le_max_left _ _)
       (savProp2Pred M aTerm sTerm p1) (savProp2Pred M aTerm sTerm p2)
       hf hq ha ha (fun _ _ _ => rfl)
       (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
       (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
       (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
       (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
       (Nat.zero_le _) (Nat.zero_le _) ?_,
     ⟨shape_mkBAll4 b0 (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        (savProp3Pred E M aTerm sTerm p1 c1) (savProp3Pred E M aTerm sTerm p2 c2)
        hf hq ha hs ha haL1 haL2 hsL1 hsL2 haL1 haL2 ?_,
      shape_mkBAll4 b0 (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        (savProp4Pred E M aTerm sTerm p1 c1) (savProp4Pred E M aTerm sTerm p2 c2)
        hf hs ha hq ha haL1 haL2 hqL1 hqL2 haL1 haL2 ?_⟩⟩⟩
  · intro r₁ r₂ x1 x2 y1 y2 z1 z2 w1 w2 hf' hlift hx hy hz hw
    have hp' := hlift hpL1 hpL2 hp
    have hc' := hlift hcL1 hcL2 hc
    exact sameArithShapeEnv_imp
      (savCell_shape M aTerm sTerm hf' hp' hx hy hz hw)
      ⟨fun ρ L hC => by show evalSub _ ρ L _ ≤ evalSub _ ρ L _ ↔ _; rw [hx ρ L hC, hz ρ L hC],
       fun ρ L hC => by
         have e1 := hz ρ L hC; have e2 := hx ρ L hC; have e3 := hc' ρ L hC
         dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩
  · intro r₁ r₂ x1 x2 y1 y2 z1 z2 _ _ hf' hlift hx hy hz _
    exact sameArithShapeEnv_iff
      (savCell_shape M aTerm sTerm hf' (hlift (Nat.le_max_right _ _) (Nat.le_max_right _ _) hp)
        hx hy hx hz)
      (fun ρ L hC => by show evalSub _ ρ L _ = evalSub _ ρ L _ ↔ _; rw [hy ρ L hC, hz ρ L hC])
  · intro r₁ r₂ x1 x2 y1 y2 z1 z2 w1 w2 hf' hlift hx hy hz hw
    have hp' := hlift hpL1 hpL2 hp
    have hc' := hlift hcL1 hcL2 hc
    have hz1 : ∀ ρ L, satArithList C ρ L →
        evalSub r₁ ρ L (.add z1 .one) = evalSub r₂ ρ L (.add z2 .one) := fun ρ L hC => by
      have e1 := hz ρ L hC; dsimp only [evalSub, NumTerm.evalLen] at e1 ⊢; rw [e1]
    exact sameArithShapeEnv_imp
      ⟨fun ρ L hC => by show evalSub _ ρ L _ ≤ evalSub _ ρ L _ ↔ _; rw [hx ρ L hC, hz ρ L hC],
       fun ρ L hC => by
         have e1 := hz ρ L hC; have e2 := hx ρ L hC; have e3 := hc' ρ L hC
         dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩
      (sameArithShapeEnv_iff
        (savCell_shape M aTerm sTerm hf' hp' hx hy hz1 hw)
        (savEx3_shape E M aTerm sTerm hf' hp' hx hy hz hw))
  · intro r₁ r₂ x1 x2 y1 y2 z1 z2 w1 w2 hf' hlift hx hy hz hw
    have hp' := hlift hpL1 hpL2 hp
    have hc' := hlift hcL1 hcL2 hc
    exact sameArithShapeEnv_imp
      ⟨fun ρ L hC => by
         have e1 := hx ρ L hC; have e2 := hz ρ L hC
         dsimp only [evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2],
       fun ρ L hC => by
         have e1 := hz ρ L hC; have e2 := hx ρ L hC; have e3 := hc' ρ L hC
         dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩
      (sameArithShapeEnv_iff
        (savCell_shape M aTerm sTerm hf' hp' hx hy hz hw)
        (savEx4_shape E M aTerm sTerm hf' hp' hx hy hz hw))

private def savProp1_use (E M : Nat) (aTerm sTerm pTerm cTerm t1 u t2 v : NumTerm) :
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [savLayerProp E M aTerm sTerm pTerm cTerm,
      .lt t1 qTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm,
      savCell M aTerm sTerm pTerm t1 u t2 v]
      [.and (.le t1 t2) (.le t2 (.add t1 cTerm))] := by
  let qTerm := NumTerm.add sTerm .one
  have haL : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hqL : qTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩
  dsimp only [savLayerProp]
  exact v0AndL _ _ (bAll4L qTerm aTerm qTerm aTerm t1 u t2 v haL hqL haL
    (savProp1Pred M aTerm sTerm pTerm cTerm) (by v0m)
    (v0Hyp (.lt t1 qTerm)) (v0Hyp (.lt u aTerm)) (v0Hyp (.lt t2 qTerm)) (v0Hyp (.lt v aTerm))
    (v0ImpL _ _ (v0Hyp _) (v0Hyp _)))

private def savProp2_use (E M : Nat) (aTerm sTerm pTerm cTerm t u v : NumTerm) :
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [savLayerProp E M aTerm sTerm pTerm cTerm,
      .lt t qTerm, .lt u aTerm, .lt v aTerm]
      [SigmaB0Form.iff (savCell M aTerm sTerm pTerm t u t v) (.eq u v)] := by
  let qTerm := NumTerm.add sTerm .one
  have haL : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) pTerm.maxVar :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  dsimp only [savLayerProp]
  exact v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
    (bAll4L qTerm aTerm aTerm .one t u v .zero haL haL (Nat.zero_le _)
      (savProp2Pred M aTerm sTerm pTerm) (by v0m)
      (v0Hyp (.lt t qTerm)) (v0Hyp (.lt u aTerm)) (v0Hyp (.lt v aTerm))
      (v0W (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
        (by v0m) (by v0m))
      (v0Hyp _))))

private def savProp3_elimFwd {Γ Δ : List SigmaB0Form} (E M : Nat)
    (aTerm sTerm pTerm cTerm t1 u t' v : NumTerm) (bnd : Nat)
    (hLP : savLayerProp E M aTerm sTerm pTerm cTerm ∈ Γ)
    (ht1 : V0ExtProof Γ (.lt t1 (.add sTerm .one) :: Δ))
    (hu : V0ExtProof Γ (.lt u aTerm :: Δ))
    (ht' : V0ExtProof Γ (.lt t' sTerm :: Δ))
    (hv : V0ExtProof Γ (.lt v aTerm :: Δ))
    (hLe1 : V0ExtProof Γ (.le t1 t' :: Δ))
    (hLe2 : V0ExtProof Γ (.le (.add t' .one) (.add t1 cTerm) :: Δ))
    (hCell : V0ExtProof Γ (savCell M aTerm sTerm pTerm t1 u (.add t' .one) v :: Δ))
    (hBody : ∀ zw : Nat, bnd < zw →
      V0ExtProof (.lt (.var zw) aTerm :: savCell M aTerm sTerm pTerm t1 u t' (.var zw) ::
        savReflEdge E aTerm (.var zw) v :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let qTerm := NumTerm.add sTerm .one
  have haL : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hsL : sTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  refine .cut (.lt t1 qTerm) ht1 (.cut (.lt u aTerm) (v0W hu (by v0m) (by v0m))
    (.cut (.lt t' sTerm) (v0W ht' (by v0m) (by v0m)) (.cut (.lt v aTerm) (v0W hv (by v0m) (by v0m))
      (.cut (.le t1 t') (v0W hLe1 (by v0m) (by v0m))
        (.cut (.le (.add t' .one) (.add t1 cTerm)) (v0W hLe2 (by v0m) (by v0m))
          (.cut (savCell M aTerm sTerm pTerm t1 u (.add t' .one) v) (v0W hCell (by v0m) (by v0m))
            ?_))))))
  have hUse : V0ExtProof [savLayerProp E M aTerm sTerm pTerm cTerm,
      .lt t1 qTerm, .lt u aTerm, .lt t' sTerm, .lt v aTerm,
      .le t1 t', .le (.add t' .one) (.add t1 cTerm),
      savCell M aTerm sTerm pTerm t1 u (.add t' .one) v]
      [savEx3 E M aTerm sTerm pTerm t1 u t' v] := by
    dsimp only [savLayerProp]
    exact v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
      (bAll4L qTerm aTerm sTerm aTerm t1 u t' v haL hsL haL
        (savProp3Pred E M aTerm sTerm pTerm cTerm) (by v0m)
        (v0Hyp (.lt t1 qTerm)) (v0Hyp (.lt u aTerm)) (v0Hyp (.lt t' sTerm)) (v0Hyp (.lt v aTerm))
        (v0ImpL _ _ (.andR _ _ (v0Hyp _) (v0Hyp _))
          (v0IffMP (savCell M aTerm sTerm pTerm t1 u (.add t' .one) v)
            (savEx3 E M aTerm sTerm pTerm t1 u t' v) (v0Hyp _) (v0Hyp _))))))))
  refine v0CutW _ hUse
    (mCons (mTail (mTail (mTail (mTail (mTail (mTail (mTail hLP))))))) (by v0m)) ?_
  exact savElim3 E M aTerm sTerm pTerm t1 u t' v bnd fun zw hzw =>
    v0WL (hBody zw hzw) (by v0m)

private def savProp3_useBwd (E M : Nat) (aTerm sTerm pTerm cTerm t1 u t' v wTerm : NumTerm) :
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [savLayerProp E M aTerm sTerm pTerm cTerm,
      .lt t1 qTerm, .lt u aTerm, .lt t' sTerm, .lt v aTerm,
      .le t1 t', .le (.add t' .one) (.add t1 cTerm),
      .lt wTerm aTerm, savCell M aTerm sTerm pTerm t1 u t' wTerm,
      savReflEdge E aTerm wTerm v]
      [savCell M aTerm sTerm pTerm t1 u (.add t' .one) v] := by
  let qTerm := NumTerm.add sTerm .one
  have haL : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hsL : sTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  refine v0CutW _ (savWit3 E M aTerm sTerm pTerm t1 u t' v wTerm) (by v0m) ?_
  dsimp only [savLayerProp]
  exact v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
    (bAll4L qTerm aTerm sTerm aTerm t1 u t' v haL hsL haL
      (savProp3Pred E M aTerm sTerm pTerm cTerm) (by v0m)
      (v0Hyp (.lt t1 qTerm)) (v0Hyp (.lt u aTerm)) (v0Hyp (.lt t' sTerm)) (v0Hyp (.lt v aTerm))
      (v0ImpL _ _ (.andR _ _ (v0Hyp _) (v0Hyp _))
        (v0IffMPR (savCell M aTerm sTerm pTerm t1 u (.add t' .one) v)
          (savEx3 E M aTerm sTerm pTerm t1 u t' v) (v0Hyp _) (v0Hyp _)))))))))

private def savProp3_intro {Γ Δ : List SigmaB0Form} (E M : Nat)
    (aTerm sTerm pTerm cTerm : NumTerm) (bnd : Nat)
    (hFwd : ∀ zt1 zu zt' zv : Nat, bnd < zt1 → zt1 < zu → zu < zt' → zt' < zv →
      V0ExtProof (.lt (.var zt1) (.add sTerm .one) :: .lt (.var zu) aTerm ::
        .lt (.var zt') sTerm :: .lt (.var zv) aTerm ::
        .le (.var zt1) (.var zt') :: .le (.add (.var zt') .one) (.add (.var zt1) cTerm) ::
        savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.add (.var zt') .one) (.var zv) :: Γ)
        (savEx3 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zv) :: Δ))
    (hBwd : ∀ zt1 zu zt' zv zw : Nat, bnd < zt1 → zt1 < zu → zu < zt' → zt' < zv → zv < zw →
      V0ExtProof (.lt (.var zt1) (.add sTerm .one) :: .lt (.var zu) aTerm ::
        .lt (.var zt') sTerm :: .lt (.var zv) aTerm ::
        .le (.var zt1) (.var zt') :: .le (.add (.var zt') .one) (.add (.var zt1) cTerm) ::
        .lt (.var zw) aTerm ::
        savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zw) ::
        savReflEdge E aTerm (.var zw) (.var zv) :: Γ)
        (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.add (.var zt') .one) (.var zv) :: Δ)) :
    V0ExtProof Γ (savProp3 E M aTerm sTerm pTerm cTerm :: Δ) := by
  let qTerm := NumTerm.add sTerm .one
  have haL : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hsL : sTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  dsimp only [savProp3]
  refine bAll4R qTerm aTerm sTerm aTerm haL hsL haL
    (savProp3Pred E M aTerm sTerm pTerm cTerm) bnd fun zt1 zu zt' zv h1 h2 h3 h4 => ?_
  dsimp only [savProp3Pred]
  refine v0ImpR _ _ (v0AndL _ _ (v0IffR _ _ ?_ ?_))
  · exact v0WL (hFwd zt1 zu zt' zv h1 h2 h3 h4) (by v0m)
  · exact savElim3 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zv) (zv + 2)
      fun zw hzw => v0WL (hBwd zt1 zu zt' zv zw h1 h2 h3 h4 (by omega)) (by v0m)

private def savProp4_elimFwd {Γ Δ : List SigmaB0Form} (E M : Nat)
    (aTerm sTerm pTerm cTerm t1 u t2 v : NumTerm) (bnd : Nat)
    (hLP : savLayerProp E M aTerm sTerm pTerm cTerm ∈ Γ)
    (ht1 : V0ExtProof Γ (.lt t1 sTerm :: Δ))
    (hu : V0ExtProof Γ (.lt u aTerm :: Δ))
    (ht2 : V0ExtProof Γ (.lt t2 (.add sTerm .one) :: Δ))
    (hv : V0ExtProof Γ (.lt v aTerm :: Δ))
    (hLe1 : V0ExtProof Γ (.le (.add t1 .one) t2 :: Δ))
    (hLe2 : V0ExtProof Γ (.le t2 (.add t1 cTerm) :: Δ))
    (hCell : V0ExtProof Γ (savCell M aTerm sTerm pTerm t1 u t2 v :: Δ))
    (hBody : ∀ zz : Nat, bnd < zz →
      V0ExtProof (.lt (.var zz) aTerm :: savReflEdge E aTerm u (.var zz) ::
        savCell M aTerm sTerm pTerm (.add t1 .one) (.var zz) t2 v :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let qTerm := NumTerm.add sTerm .one
  have haL : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hqL : qTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩
  refine .cut (.lt t1 sTerm) ht1 (.cut (.lt u aTerm) (v0W hu (by v0m) (by v0m))
    (.cut (.lt t2 qTerm) (v0W ht2 (by v0m) (by v0m)) (.cut (.lt v aTerm) (v0W hv (by v0m) (by v0m))
      (.cut (.le (.add t1 .one) t2) (v0W hLe1 (by v0m) (by v0m))
        (.cut (.le t2 (.add t1 cTerm)) (v0W hLe2 (by v0m) (by v0m))
          (.cut (savCell M aTerm sTerm pTerm t1 u t2 v) (v0W hCell (by v0m) (by v0m))
            ?_))))))
  have hUse : V0ExtProof [savLayerProp E M aTerm sTerm pTerm cTerm,
      .lt t1 sTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm,
      .le (.add t1 .one) t2, .le t2 (.add t1 cTerm),
      savCell M aTerm sTerm pTerm t1 u t2 v]
      [savEx4 E M aTerm sTerm pTerm t1 u t2 v] := by
    dsimp only [savLayerProp]
    exact v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
      (bAll4L sTerm aTerm qTerm aTerm t1 u t2 v haL hqL haL
        (savProp4Pred E M aTerm sTerm pTerm cTerm) (by v0m)
        (v0Hyp (.lt t1 sTerm)) (v0Hyp (.lt u aTerm)) (v0Hyp (.lt t2 qTerm)) (v0Hyp (.lt v aTerm))
        (v0ImpL _ _ (.andR _ _ (v0Hyp _) (v0Hyp _))
          (v0IffMP (savCell M aTerm sTerm pTerm t1 u t2 v)
            (savEx4 E M aTerm sTerm pTerm t1 u t2 v) (v0Hyp _) (v0Hyp _)))))))))
  refine v0CutW _ hUse
    (mCons (mTail (mTail (mTail (mTail (mTail (mTail (mTail hLP))))))) (by v0m)) ?_
  exact savElim4 E M aTerm sTerm pTerm t1 u t2 v bnd fun zz hzz =>
    v0WL (hBody zz hzz) (by v0m)

private def savProp4_useBwd (E M : Nat) (aTerm sTerm pTerm cTerm t1 u t2 v zTerm : NumTerm) :
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [savLayerProp E M aTerm sTerm pTerm cTerm,
      .lt t1 sTerm, .lt u aTerm, .lt t2 qTerm, .lt v aTerm,
      .le (.add t1 .one) t2, .le t2 (.add t1 cTerm),
      .lt zTerm aTerm, savReflEdge E aTerm u zTerm,
      savCell M aTerm sTerm pTerm (.add t1 .one) zTerm t2 v]
      [savCell M aTerm sTerm pTerm t1 u t2 v] := by
  let qTerm := NumTerm.add sTerm .one
  have haL : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hqL : qTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩
  refine v0CutW _ (savWit4 E M aTerm sTerm pTerm t1 u t2 v zTerm) (by v0m) ?_
  dsimp only [savLayerProp]
  exact v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
    (bAll4L sTerm aTerm qTerm aTerm t1 u t2 v haL hqL haL
      (savProp4Pred E M aTerm sTerm pTerm cTerm) (by v0m)
      (v0Hyp (.lt t1 sTerm)) (v0Hyp (.lt u aTerm)) (v0Hyp (.lt t2 qTerm)) (v0Hyp (.lt v aTerm))
      (v0ImpL _ _ (.andR _ _ (v0Hyp _) (v0Hyp _))
        (v0IffMPR (savCell M aTerm sTerm pTerm t1 u t2 v)
          (savEx4 E M aTerm sTerm pTerm t1 u t2 v) (v0Hyp _) (v0Hyp _))))))))))

private def savProp4_intro {Γ Δ : List SigmaB0Form} (E M : Nat)
    (aTerm sTerm pTerm cTerm : NumTerm) (bnd : Nat)
    (hFwd : ∀ zt1 zu zt2 zv : Nat, bnd < zt1 → zt1 < zu → zu < zt2 → zt2 < zv →
      V0ExtProof (.lt (.var zt1) sTerm :: .lt (.var zu) aTerm ::
        .lt (.var zt2) (.add sTerm .one) :: .lt (.var zv) aTerm ::
        .le (.add (.var zt1) .one) (.var zt2) :: .le (.var zt2) (.add (.var zt1) cTerm) ::
        savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv) :: Γ)
        (savEx4 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv) :: Δ))
    (hBwd : ∀ zt1 zu zt2 zv zz : Nat, bnd < zt1 → zt1 < zu → zu < zt2 → zt2 < zv → zv < zz →
      V0ExtProof (.lt (.var zt1) sTerm :: .lt (.var zu) aTerm ::
        .lt (.var zt2) (.add sTerm .one) :: .lt (.var zv) aTerm ::
        .le (.add (.var zt1) .one) (.var zt2) :: .le (.var zt2) (.add (.var zt1) cTerm) ::
        .lt (.var zz) aTerm ::
        savReflEdge E aTerm (.var zu) (.var zz) ::
        savCell M aTerm sTerm pTerm (.add (.var zt1) .one) (.var zz) (.var zt2) (.var zv) :: Γ)
        (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv) :: Δ)) :
    V0ExtProof Γ (savProp4 E M aTerm sTerm pTerm cTerm :: Δ) := by
  let qTerm := NumTerm.add sTerm .one
  have haL : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hqL : qTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩
  dsimp only [savProp4]
  refine bAll4R sTerm aTerm qTerm aTerm haL hqL haL
    (savProp4Pred E M aTerm sTerm pTerm cTerm) bnd fun zt1 zu zt2 zv h1 h2 h3 h4 => ?_
  dsimp only [savProp4Pred]
  refine v0ImpR _ _ (v0AndL _ _ (v0IffR _ _ ?_ ?_))
  · exact v0WL (hFwd zt1 zu zt2 zv h1 h2 h3 h4) (by v0m)
  · exact savElim4 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv) (zv + 2)
      fun zz hzz => v0WL (hBwd zt1 zu zt2 zv zz h1 h2 h3 h4 (by omega)) (by v0m)

private def savBase_prop1_2 (E EL M idxVar : Nat) (aTerm sTerm pTerm cTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [matPowForm EL M AL qTerm, savDefEL E EL idxVar aTerm sTerm,
      .lt pTerm twoQ, .le qTerm pTerm, .eq cTerm .one]
      [.and (savProp1 M aTerm sTerm pTerm cTerm) (savProp2 M aTerm sTerm pTerm)] := by
  let qTerm := NumTerm.add sTerm .one
  have haL1 : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hqL1 : qTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩
  have haL2 : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) pTerm.maxVar :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  refine .andR _ _ ?_ ?_
  · dsimp only [savProp1]
    refine bAll4R qTerm aTerm qTerm aTerm haL1 hqL1 haL1
      (savProp1Pred M aTerm sTerm pTerm cTerm) (idxVar + 2) fun zt1 zu zt2 zv _ _ _ _ => ?_
    dsimp only [savProp1Pred]
    refine v0ImpR _ _ ?_
    refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
        (.var zt1) (.var zu) (.var zt2) (.var zv) hidx) (by v0m) ?_
    refine v0Cut1 _ (v0IffMP (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv))
        _ (v0Hyp _) (v0Hyp _))
      (.orL _ _
        (v0AndL _ _ (.andR _ _
          (v0Arith1 (.eq (.var zt1) (.var zt2)) (.le (.var zt1) (.var zt2)) rfl rfl
            (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (by v0m) (by v0m))
          (v0Arith2 (.eq (.var zt1) (.var zt2)) (.eq cTerm .one)
            (.le (.var zt2) (.add (.var zt1) cTerm)) rfl rfl rfl
            (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (by v0m) (by v0m) (by v0m))))
        (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (.andR _ _
          (v0Arith1 (.eq (.var zt2) (.add (.var zt1) .one)) (.le (.var zt1) (.var zt2)) rfl rfl
            (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (by v0m) (by v0m))
          (v0Arith2 (.eq (.var zt2) (.add (.var zt1) .one)) (.eq cTerm .one)
            (.le (.var zt2) (.add (.var zt1) cTerm)) rfl rfl rfl
            (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (by v0m) (by v0m) (by v0m)))))))
  · dsimp only [savProp2]
    refine bAll4R qTerm aTerm aTerm .one haL2 haL2 (Nat.zero_le _)
      (savProp2Pred M aTerm sTerm pTerm) (idxVar + 2) fun zt zu zv _ _ _ _ _ => ?_
    dsimp only [savProp2Pred]
    refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
        (.var zt) (.var zu) (.var zt) (.var zv) hidx) (by v0m) ?_
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 _ (v0IffMP (savCell M aTerm sTerm pTerm (.var zt) (.var zu) (.var zt) (.var zv))
          _ (v0Hyp _) (v0Hyp _))
        (.orL _ _ (v0AndL _ _ (v0Hyp (.eq (.var zu) (.var zv))))
          (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
            (v0W (v0ArithFalse (.eq (.var zt) (.add (.var zt) .one)) rfl fun ρ _ => by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_false (by omega))
              (by v0m) (by v0m))))))
    · refine v0Cut0 (.eq (.var zt) (.var zt))
        (v0ArithTrue (.eq (.var zt) (.var zt)) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) ?_
      exact v0IffMPR (savCell M aTerm sTerm pTerm (.var zt) (.var zu) (.var zt) (.var zv))
        _ (v0Hyp _) (.orR₁ _ _ (.andR _ _ (v0Hyp _) (v0Hyp _)))

private def savBase_prop3_4 (E EL M idxVar : Nat) (aTerm sTerm pTerm cTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [matPowForm EL M AL qTerm, savDefEL E EL idxVar aTerm sTerm,
      .lt pTerm twoQ, .le qTerm pTerm, .eq cTerm .one]
      [.and (savProp3 E M aTerm sTerm pTerm cTerm) (savProp4 E M aTerm sTerm pTerm cTerm)] := by
  let qTerm := NumTerm.add sTerm .one
  refine .andR _ _ ?_ ?_
  · refine savProp3_intro E M aTerm sTerm pTerm cTerm (idxVar + 2)
      (fun zt1 zu zt' zv _ _ _ _ => ?_) (fun zt1 zu zt' zv zw _ _ _ _ _ => ?_)
    · let t'1 := NumTerm.add (.var zt') .one
      have hEqT : V0ExtProof [.le (.var zt1) (.var zt'),
          .le t'1 (.add (.var zt1) cTerm), .eq cTerm .one] [.eq (.var zt') (.var zt1)] :=
        v0Arith3 (.le (.var zt1) (.var zt')) (.le t'1 (.add (.var zt1) cTerm)) (.eq cTerm .one)
          (.eq (.var zt') (.var zt1)) rfl rfl rfl rfl
          fun ρ L h1 h2 h3 => by
            dsimp only [t'1, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
      have ht'1_q : V0ExtProof [.lt (.var zt') sTerm] [.lt t'1 qTerm] :=
        v0Arith1 (.lt (.var zt') sTerm) (.lt t'1 qTerm) rfl rfl
          fun ρ L h1 => by dsimp only [t'1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have ht'_q : V0ExtProof [.lt (.var zt') sTerm] [.lt (.var zt') qTerm] :=
        v0Arith1 (.lt (.var zt') sTerm) (.lt (.var zt') qTerm) rfl rfl
          fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      refine v0CutW _ hEqT (by v0m) (v0CutW _ ht'1_q (by v0m) (v0CutW _ ht'_q (by v0m) ?_))
      refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
          (.var zt1) (.var zu) t'1 (.var zv) hidx) (by v0m) ?_
      refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
          (.var zt1) (.var zu) (.var zt') (.var zu) hidx) (by v0m) ?_
      have hReflU : V0ExtProof [.eq (.var zt') (.var zt1)]
          [.and (.eq (.var zt1) (.var zt')) (.eq (.var zu) (.var zu))] :=
        .andR _ _
          (v0Arith1 (.eq (.var zt') (.var zt1)) (.eq (.var zt1) (.var zt')) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0W (v0ArithTrue (.eq (.var zu) (.var zu)) rfl fun _ _ => by
            simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
      refine v0CutW _ hReflU (by v0m) ?_
      refine v0Cut1 (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zu))
        (v0IffMPR (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zu))
          _ (v0Hyp _) (.orR₁ _ _ (v0Hyp _))) ?_
      exact v0Cut1 _ (v0IffMP (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) t'1 (.var zv))
          _ (v0Hyp _) (v0Hyp _))
        (.orL _ _
          (v0AndL _ _ (v0ArithBot2 (.eq (.var zt1) t'1) (.eq (.var zt') (.var zt1)) rfl rfl
            (fun ρ L h1 h2 => by dsimp only [t'1, satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
            (by v0m) (by v0m)))
          (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
            (v0WL (savWit3 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zv) (.var zu))
              (by v0m))))))
    · let t'1 := NumTerm.add (.var zt') .one
      have hEqT : V0ExtProof [.le (.var zt1) (.var zt'),
          .le t'1 (.add (.var zt1) cTerm), .eq cTerm .one] [.eq (.var zt') (.var zt1)] :=
        v0Arith3 (.le (.var zt1) (.var zt')) (.le t'1 (.add (.var zt1) cTerm)) (.eq cTerm .one)
          (.eq (.var zt') (.var zt1)) rfl rfl rfl rfl
          fun ρ L h1 h2 h3 => by
            dsimp only [t'1, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
      have ht'1_q : V0ExtProof [.lt (.var zt') sTerm] [.lt t'1 qTerm] :=
        v0Arith1 (.lt (.var zt') sTerm) (.lt t'1 qTerm) rfl rfl
          fun ρ L h1 => by dsimp only [t'1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have ht'_q : V0ExtProof [.lt (.var zt') sTerm] [.lt (.var zt') qTerm] :=
        v0Arith1 (.lt (.var zt') sTerm) (.lt (.var zt') qTerm) rfl rfl
          fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      refine v0CutW _ hEqT (by v0m) (v0CutW _ ht'1_q (by v0m) (v0CutW _ ht'_q (by v0m) ?_))
      refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
          (.var zt1) (.var zu) (.var zt') (.var zw) hidx) (by v0m) ?_
      refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
          (.var zt1) (.var zu) t'1 (.var zv) hidx) (by v0m) ?_
      refine v0Cut1 _ (v0IffMP (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zw))
          _ (v0Hyp _) (v0Hyp _))
        (.orL _ _
          (v0AndL _ _ (by
            have hzw_zu : V0ExtProof [.eq (.var zu) (.var zw)] [.eq (.var zw) (.var zu)] :=
              v0Arith1 (.eq (.var zu) (.var zw)) (.eq (.var zw) (.var zu)) rfl rfl
                fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            have hzt1_s : V0ExtProof [.eq (.var zt') (.var zt1), .lt (.var zt') sTerm]
                [.lt (.var zt1) sTerm] :=
              v0Arith2 (.eq (.var zt') (.var zt1)) (.lt (.var zt') sTerm) (.lt (.var zt1) sTerm)
                rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
            have ht'1_eq : V0ExtProof [.eq (.var zt') (.var zt1)] [.eq t'1 (.add (.var zt1) .one)] :=
              v0Arith1 (.eq (.var zt') (.var zt1)) (.eq t'1 (.add (.var zt1) .one)) rfl rfl
                fun ρ L h1 => by dsimp only [t'1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            refine v0CutW _ hzw_zu (by v0m) (v0CutW _ hzt1_s (by v0m) (v0CutW _ ht'1_eq (by v0m) ?_))
            refine v0CutW _ (savReflEdge_eqL E aTerm (.var zw) (.var zu) (.var zv)) (by v0m) ?_
            exact v0IffMPR (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) t'1 (.var zv))
              _ (v0Hyp _) (.orR₂ _ _ (.andR _ _ (v0Hyp _) (.andR _ _ (v0Hyp _) (v0Hyp _))))))
          (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
            (v0ArithBot2 (.eq (.var zt') (.add (.var zt1) .one)) (.eq (.var zt') (.var zt1)) rfl rfl
              (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0m) (by v0m))))))
  · refine savProp4_intro E M aTerm sTerm pTerm cTerm (idxVar + 2)
      (fun zt1 zu zt2 zv _ _ _ _ => ?_) (fun zt1 zu zt2 zv zz _ _ _ _ _ => ?_)
    · let t1_1 := NumTerm.add (.var zt1) .one
      have hEqT : V0ExtProof [.le t1_1 (.var zt2), .le (.var zt2) (.add (.var zt1) cTerm), .eq cTerm .one]
          [.eq (.var zt2) t1_1] :=
        v0Arith3 (.le t1_1 (.var zt2)) (.le (.var zt2) (.add (.var zt1) cTerm)) (.eq cTerm .one)
          (.eq (.var zt2) t1_1) rfl rfl rfl rfl
          fun ρ L h1 h2 h3 => by
            dsimp only [t1_1, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
      have ht1_q : V0ExtProof [.lt (.var zt1) sTerm] [.lt (.var zt1) qTerm] :=
        v0Arith1 (.lt (.var zt1) sTerm) (.lt (.var zt1) qTerm) rfl rfl
          fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have ht1_1_q : V0ExtProof [.lt (.var zt1) sTerm] [.lt t1_1 qTerm] :=
        v0Arith1 (.lt (.var zt1) sTerm) (.lt t1_1 qTerm) rfl rfl
          fun ρ L h1 => by dsimp only [t1_1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      refine v0CutW _ hEqT (by v0m) (v0CutW _ ht1_q (by v0m) (v0CutW _ ht1_1_q (by v0m) ?_))
      refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
          (.var zt1) (.var zu) (.var zt2) (.var zv) hidx) (by v0m) ?_
      refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
          t1_1 (.var zv) (.var zt2) (.var zv) hidx) (by v0m) ?_
      have hReflV : V0ExtProof [.eq (.var zt2) t1_1]
          [.and (.eq t1_1 (.var zt2)) (.eq (.var zv) (.var zv))] :=
        .andR _ _
          (v0Arith1 (.eq (.var zt2) t1_1) (.eq t1_1 (.var zt2)) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0W (v0ArithTrue (.eq (.var zv) (.var zv)) rfl fun _ _ => by
            simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
      refine v0CutW _ hReflV (by v0m) ?_
      refine v0Cut1 (savCell M aTerm sTerm pTerm t1_1 (.var zv) (.var zt2) (.var zv))
        (v0IffMPR (savCell M aTerm sTerm pTerm t1_1 (.var zv) (.var zt2) (.var zv))
          _ (v0Hyp _) (.orR₁ _ _ (v0Hyp _))) ?_
      exact v0Cut1 _ (v0IffMP (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv))
          _ (v0Hyp _) (v0Hyp _))
        (.orL _ _
          (v0AndL _ _ (v0ArithBot2 (.eq (.var zt1) (.var zt2)) (.eq (.var zt2) t1_1) rfl rfl
            (fun ρ L h1 h2 => by dsimp only [t1_1, satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
            (by v0m) (by v0m)))
          (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
            (v0WL (savWit4 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv) (.var zv))
              (by v0m))))))
    · let t1_1 := NumTerm.add (.var zt1) .one
      have hEqT : V0ExtProof [.le t1_1 (.var zt2), .le (.var zt2) (.add (.var zt1) cTerm), .eq cTerm .one]
          [.eq (.var zt2) t1_1] :=
        v0Arith3 (.le t1_1 (.var zt2)) (.le (.var zt2) (.add (.var zt1) cTerm)) (.eq cTerm .one)
          (.eq (.var zt2) t1_1) rfl rfl rfl rfl
          fun ρ L h1 h2 h3 => by
            dsimp only [t1_1, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
      have ht1_q : V0ExtProof [.lt (.var zt1) sTerm] [.lt (.var zt1) qTerm] :=
        v0Arith1 (.lt (.var zt1) sTerm) (.lt (.var zt1) qTerm) rfl rfl
          fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have ht1_1_q : V0ExtProof [.lt (.var zt1) sTerm] [.lt t1_1 qTerm] :=
        v0Arith1 (.lt (.var zt1) sTerm) (.lt t1_1 qTerm) rfl rfl
          fun ρ L h1 => by dsimp only [t1_1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      refine v0CutW _ hEqT (by v0m) (v0CutW _ ht1_q (by v0m) (v0CutW _ ht1_1_q (by v0m) ?_))
      refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
          t1_1 (.var zz) (.var zt2) (.var zv) hidx) (by v0m) ?_
      refine v0CutW _ (savMP_base E EL M idxVar aTerm sTerm pTerm
          (.var zt1) (.var zu) (.var zt2) (.var zv) hidx) (by v0m) ?_
      refine v0Cut1 _ (v0IffMP (savCell M aTerm sTerm pTerm t1_1 (.var zz) (.var zt2) (.var zv))
          _ (v0Hyp _) (v0Hyp _))
        (.orL _ _
          (v0AndL _ _ (by
            refine v0CutW _ (savReflEdge_eqR E aTerm (.var zu) (.var zz) (.var zv)) (by v0m) ?_
            exact v0IffMPR (savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv))
              _ (v0Hyp _) (.orR₂ _ _ (.andR _ _ (v0Hyp _) (.andR _ _ (v0Hyp _) (v0Hyp _))))))
          (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
            (v0ArithBot2 (.eq (.var zt2) (.add t1_1 .one)) (.eq (.var zt2) t1_1) rfl rfl
              (fun ρ L h1 h2 => by dsimp only [t1_1, satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0m) (by v0m))))))

private def savBase_layer (E EL M idxVar : Nat) (aTerm sTerm pTerm cTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [matPowForm EL M AL qTerm, savDefEL E EL idxVar aTerm sTerm,
      .lt pTerm twoQ, .le qTerm pTerm, pow2PropForm cTerm, .lt (.mul pTerm cTerm) twoQ]
      [savLayerProp E M aTerm sTerm pTerm cTerm] := by
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  have hcPos : V0ExtProof [pow2PropForm cTerm] [.lt .zero cTerm] :=
    v0AndL _ _ (v0Hyp (.lt .zero cTerm))
  have hcEq1 : V0ExtProof [.lt .zero cTerm, .le qTerm pTerm, .lt (.mul pTerm cTerm) twoQ]
      [.eq cTerm .one] :=
    v0Arith3 (.lt .zero cTerm) (.le qTerm pTerm) (.lt (.mul pTerm cTerm) twoQ)
      (.eq cTerm .one) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
        dsimp only [twoQ, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
        by_cases hc : cTerm.evalLen ρ L ≤ 1
        · omega
        · have hge : pTerm.evalLen ρ L * 2 ≤ pTerm.evalLen ρ L * cTerm.evalLen ρ L :=
            Nat.mul_le_mul_left _ (by omega)
          omega
  refine v0CutW _ hcPos (by v0m) (v0CutW _ hcEq1 (by v0m) ?_)
  refine v0CutW _ (savBase_prop1_2 E EL M idxVar aTerm sTerm pTerm cTerm hidx) (by v0m)
    (v0AndL _ _ ?_)
  refine v0CutW _ (savBase_prop3_4 E EL M idxVar aTerm sTerm pTerm cTerm hidx) (by v0m)
    (v0SwapL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  exact .andR _ _ (v0Hyp _) (.andR _ _ (v0Hyp _) (.andR _ _ (v0Hyp _) (v0Hyp _)))

private def savInt_prop1_2 (E EL M : Nat) (aTerm sTerm pTerm cTerm cHalf : NumTerm) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    let twoP := NumTerm.add pTerm pTerm
    V0ExtProof [matPowForm EL M AL qTerm, .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm,
      .eq (.add cHalf cHalf) cTerm, savLayerProp E M aTerm sTerm twoP cHalf]
      [.and (savProp1 M aTerm sTerm pTerm cTerm) (savProp2 M aTerm sTerm pTerm)] := by
  let qTerm := NumTerm.add sTerm .one
  let twoP := NumTerm.add pTerm pTerm
  let bMax := max (max aTerm.maxVar sTerm.maxVar)
    (max pTerm.maxVar (max cTerm.maxVar cHalf.maxVar))
  have haL1 : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hqL1 : qTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar) :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩
  have haL2 : aTerm.maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) pTerm.maxVar :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  refine .andR _ _ ?_ ?_
  · dsimp only [savProp1]
    refine bAll4R qTerm aTerm qTerm aTerm haL1 hqL1 haL1
      (savProp1Pred M aTerm sTerm pTerm cTerm) (bMax + 2) fun zt1 zu zt2 zv _ _ _ _ => ?_
    dsimp only [savProp1Pred]
    refine v0ImpR _ _ ?_
    exact savMP_step_elim EL M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv) (zv + 2)
      (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
      fun tm zw _ _ => by
        refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
            (.var zt1) (.var zu) (.var tm) (.var zw)) (by v0m) (v0AndL _ _ ?_)
        refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
            (.var tm) (.var zw) (.var zt2) (.var zv)) (by v0m) (v0AndL _ _ ?_)
        exact .andR _ _
          (v0Arith2 (.le (.var zt1) (.var tm)) (.le (.var tm) (.var zt2))
            (.le (.var zt1) (.var zt2)) rfl rfl rfl
            (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (by v0m) (by v0m) (by v0m))
          (v0Arith3 (.le (.var tm) (.add (.var zt1) cHalf)) (.le (.var zt2) (.add (.var tm) cHalf))
            (.eq (.add cHalf cHalf) cTerm) (.le (.var zt2) (.add (.var zt1) cTerm)) rfl rfl rfl rfl
            (fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
            (by v0m) (by v0m) (by v0m) (by v0m))
  · dsimp only [savProp2]
    refine bAll4R qTerm aTerm aTerm .one haL2 haL2 (Nat.zero_le _)
      (savProp2Pred M aTerm sTerm pTerm) (bMax + 2) fun zt zu zv _ _ _ _ _ => ?_
    dsimp only [savProp2Pred]
    refine v0IffR _ _ ?_ ?_
    · exact savMP_step_elim EL M aTerm sTerm pTerm (.var zt) (.var zu) (.var zt) (.var zv) (zv + 2)
        (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
        fun tm zw _ _ => by
          refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
              (.var zt) (.var zu) (.var tm) (.var zw)) (by v0m) (v0AndL _ _ ?_)
          refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
              (.var tm) (.var zw) (.var zt) (.var zv)) (by v0m) (v0AndL _ _ ?_)
          have htm_eq : V0ExtProof [.le (.var zt) (.var tm), .le (.var tm) (.var zt)]
              [.eq (.var tm) (.var zt)] :=
            v0Arith2 (.le (.var zt) (.var tm)) (.le (.var tm) (.var zt))
              (.eq (.var tm) (.var zt)) rfl rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          have hzw_refl : V0ExtProof [] [.eq (.var zw) (.var zw)] :=
            v0ArithTrue (.eq (.var zw) (.var zw)) rfl fun _ _ => by
              simp [satArithAtom, NumTerm.evalLen]
          refine v0CutW _ htm_eq (by v0m) (v0Cut0 _ hzw_refl ?_)
          refine v0CutW _ (savCell_eqR M aTerm sTerm twoP (.var zt) (.var zu)
              (.var tm) (.var zw) (.var zt) (.var zw)) (by v0m) ?_
          refine v0CutW _ (savCell_eqL M aTerm sTerm twoP (.var tm) (.var zw)
              (.var zt) (.var zw) (.var zt) (.var zv)) (by v0m) ?_
          refine v0CutW _ (savProp2_use E M aTerm sTerm twoP cHalf (.var zt) (.var zu) (.var zw))
            (by v0m) ?_
          refine v0CutW _ (savProp2_use E M aTerm sTerm twoP cHalf (.var zt) (.var zw) (.var zv))
            (by v0m) ?_
          refine v0Cut1 (.eq (.var zu) (.var zw))
            (v0IffMP (savCell M aTerm sTerm twoP (.var zt) (.var zu) (.var zt) (.var zw))
              (.eq (.var zu) (.var zw)) (v0Hyp _) (v0Hyp _)) ?_
          refine v0Cut1 (.eq (.var zw) (.var zv))
            (v0IffMP (savCell M aTerm sTerm twoP (.var zt) (.var zw) (.var zt) (.var zv))
              (.eq (.var zw) (.var zv)) (v0Hyp _) (v0Hyp _)) ?_
          exact v0Arith2 (.eq (.var zu) (.var zw)) (.eq (.var zw) (.var zv))
            (.eq (.var zu) (.var zv)) rfl rfl rfl
            (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (by v0m) (by v0m) (by v0m)
    · have hzu_refl : V0ExtProof [] [.eq (.var zu) (.var zu)] :=
        v0ArithTrue (.eq (.var zu) (.var zu)) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]
      refine v0Cut0 _ hzu_refl ?_
      refine v0CutW _ (savProp2_use E M aTerm sTerm twoP cHalf (.var zt) (.var zu) (.var zu))
        (by v0m) ?_
      refine v0CutW _ (savProp2_use E M aTerm sTerm twoP cHalf (.var zt) (.var zu) (.var zv))
        (by v0m) ?_
      refine v0Cut1 (savCell M aTerm sTerm twoP (.var zt) (.var zu) (.var zt) (.var zu))
        (v0IffMPR (savCell M aTerm sTerm twoP (.var zt) (.var zu) (.var zt) (.var zu))
          (.eq (.var zu) (.var zu)) (v0Hyp _) (v0Hyp _)) ?_
      refine v0Cut1 (savCell M aTerm sTerm twoP (.var zt) (.var zu) (.var zt) (.var zv))
        (v0IffMPR (savCell M aTerm sTerm twoP (.var zt) (.var zu) (.var zt) (.var zv))
          (.eq (.var zu) (.var zv)) (v0Hyp _) (v0Hyp _)) ?_
      exact v0WL (savMP_step_intro EL M aTerm sTerm pTerm
        (.var zt) (.var zu) (.var zt) (.var zv) (.var zt) (.var zu)) (by v0m)

private def savInt_prop3_fwd (E EL M : Nat) (aTerm sTerm pTerm cTerm cHalf : NumTerm)
    (zt1 zu zt' zv : Nat) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    let twoP := NumTerm.add pTerm pTerm
    let t'1 := NumTerm.add (.var zt') .one
    V0ExtProof [.lt (.var zt1) qTerm, .lt (.var zu) aTerm, .lt (.var zt') sTerm, .lt (.var zv) aTerm,
      .le (.var zt1) (.var zt'), .le t'1 (.add (.var zt1) cTerm),
      savCell M aTerm sTerm pTerm (.var zt1) (.var zu) t'1 (.var zv),
      matPowForm EL M AL qTerm, .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm,
      .eq (.add cHalf cHalf) cTerm, savLayerProp E M aTerm sTerm twoP cHalf]
      [savEx3 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zv)] := by
  let qTerm := NumTerm.add sTerm .one
  let twoP := NumTerm.add pTerm pTerm
  let t'1 := NumTerm.add (.var zt') .one
  let bMax := max (max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar (max cTerm.maxVar cHalf.maxVar)))
    (max zt1 (max zu (max zt' zv)))
  have ht'1_q : V0ExtProof [.lt (.var zt') sTerm] [.lt t'1 qTerm] :=
    v0Arith1 (.lt (.var zt') sTerm) (.lt t'1 qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [t'1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have ht'_q : V0ExtProof [.lt (.var zt') sTerm] [.lt (.var zt') qTerm] :=
    v0Arith1 (.lt (.var zt') sTerm) (.lt (.var zt') qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  refine v0CutW _ ht'1_q (by v0m) (v0CutW _ ht'_q (by v0m) ?_)
  exact savMP_step_elim EL M aTerm sTerm pTerm (.var zt1) (.var zu) t'1 (.var zv) (bMax + 2)
    (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
    fun tm zm _ _ => by
      refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
          (.var zt1) (.var zu) (.var tm) (.var zm)) (by v0m) (v0AndL _ _ ?_)
      refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
          (.var tm) (.var zm) t'1 (.var zv)) (by v0m) (v0AndL _ _ ?_)
      exact v0ArithOr (.le (.var tm) (.var zt')) (.lt (.var zt') (.var tm)) rfl rfl
        (fun ρ _ => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h : ρ tm ≤ ρ zt'
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (savProp3_elimFwd E M aTerm sTerm twoP cHalf (.var tm) (.var zm) (.var zt') (.var zv)
          (zm + 2) (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
          fun zw _ =>
            v0CutW _ (savMP_step_intro EL M aTerm sTerm pTerm
              (.var zt1) (.var zu) (.var zt') (.var zw) (.var tm) (.var zm)) (by v0m)
              (v0WL (savWit3 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zv)
                (.var zw)) (by v0m)))
        (by
          have htm_eq : V0ExtProof [.lt (.var zt') (.var tm), .le (.var tm) t'1]
              [.eq (.var tm) t'1] :=
            v0Arith2 (.lt (.var zt') (.var tm)) (.le (.var tm) t'1) (.eq (.var tm) t'1)
              rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [t'1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          have hzm_refl : V0ExtProof [] [.eq (.var zm) (.var zm)] :=
            v0ArithTrue (.eq (.var zm) (.var zm)) rfl fun _ _ => by
              simp [satArithAtom, NumTerm.evalLen]
          have ht'1_le : V0ExtProof [.eq (.var tm) t'1, .le (.var tm) (.add (.var zt1) cHalf)]
              [.le t'1 (.add (.var zt1) cHalf)] :=
            v0Arith2 (.eq (.var tm) t'1) (.le (.var tm) (.add (.var zt1) cHalf))
              (.le t'1 (.add (.var zt1) cHalf)) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          refine v0CutW _ htm_eq (by v0m) (v0Cut0 _ hzm_refl (v0CutW _ ht'1_le (by v0m) ?_))
          refine v0CutW _ (savCell_eqL M aTerm sTerm twoP (.var tm) (.var zm)
              t'1 (.var zm) t'1 (.var zv)) (by v0m) ?_
          refine v0CutW _ (savProp2_use E M aTerm sTerm twoP cHalf t'1 (.var zm) (.var zv))
            (by v0m) ?_
          refine v0Cut1 (.eq (.var zm) (.var zv))
            (v0IffMP (savCell M aTerm sTerm twoP t'1 (.var zm) t'1 (.var zv))
              (.eq (.var zm) (.var zv)) (v0Hyp _) (v0Hyp _)) ?_
          refine v0CutW _ (savCell_eqR M aTerm sTerm twoP (.var zt1) (.var zu)
              (.var tm) (.var zm) t'1 (.var zv)) (by v0m) ?_
          exact savProp3_elimFwd E M aTerm sTerm twoP cHalf (.var zt1) (.var zu) (.var zt')
            (.var zv) (zm + 2) (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
            (v0Hyp _) (v0Hyp _) fun zw _ => by
              have hzw_refl : V0ExtProof [] [.eq (.var zw) (.var zw)] :=
                v0ArithTrue (.eq (.var zw) (.var zw)) rfl fun _ _ => by
                  simp [satArithAtom, NumTerm.evalLen]
              refine v0Cut0 _ hzw_refl ?_
              refine v0CutW _ (savProp2_use E M aTerm sTerm twoP cHalf (.var zt') (.var zw)
                  (.var zw)) (by v0m) ?_
              refine v0Cut1 (savCell M aTerm sTerm twoP (.var zt') (.var zw) (.var zt') (.var zw))
                (v0IffMPR (savCell M aTerm sTerm twoP (.var zt') (.var zw) (.var zt') (.var zw))
                  (.eq (.var zw) (.var zw)) (v0Hyp _) (v0Hyp _)) ?_
              exact v0CutW _ (savMP_step_intro EL M aTerm sTerm pTerm
                  (.var zt1) (.var zu) (.var zt') (.var zw) (.var zt') (.var zw)) (by v0m)
                (v0WL (savWit3 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zv)
                  (.var zw)) (by v0m)))

private def savInt_prop3_bwd (E EL M : Nat) (aTerm sTerm pTerm cTerm cHalf : NumTerm)
    (zt1 zu zt' zv zw : Nat) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    let twoP := NumTerm.add pTerm pTerm
    let t'1 := NumTerm.add (.var zt') .one
    V0ExtProof [.lt (.var zt1) qTerm, .lt (.var zu) aTerm, .lt (.var zt') sTerm, .lt (.var zv) aTerm,
      .le (.var zt1) (.var zt'), .le t'1 (.add (.var zt1) cTerm), .lt (.var zw) aTerm,
      savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zw),
      savReflEdge E aTerm (.var zw) (.var zv),
      matPowForm EL M AL qTerm, .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm,
      .lt .zero cHalf, .eq (.add cHalf cHalf) cTerm, savLayerProp E M aTerm sTerm twoP cHalf]
      [savCell M aTerm sTerm pTerm (.var zt1) (.var zu) t'1 (.var zv)] := by
  let qTerm := NumTerm.add sTerm .one
  let twoP := NumTerm.add pTerm pTerm
  let t'1 := NumTerm.add (.var zt') .one
  let bMax := max (max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar (max cTerm.maxVar cHalf.maxVar)))
    (max zt1 (max zu (max zt' (max zv zw))))
  have ht'1_q : V0ExtProof [.lt (.var zt') sTerm] [.lt t'1 qTerm] :=
    v0Arith1 (.lt (.var zt') sTerm) (.lt t'1 qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [t'1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have ht'_q : V0ExtProof [.lt (.var zt') sTerm] [.lt (.var zt') qTerm] :=
    v0Arith1 (.lt (.var zt') sTerm) (.lt (.var zt') qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  refine v0CutW _ ht'1_q (by v0m) (v0CutW _ ht'_q (by v0m) ?_)
  exact savMP_step_elim EL M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt') (.var zw) (bMax + 2)
    (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
    fun tm zm _ _ => by
      refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
          (.var zt1) (.var zu) (.var tm) (.var zm)) (by v0m) (v0AndL _ _ ?_)
      refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
          (.var tm) (.var zm) (.var zt') (.var zw)) (by v0m) (v0AndL _ _ ?_)
      exact v0ArithOr (.le t'1 (.add (.var tm) cHalf)) (.lt (.add (.var tm) cHalf) t'1) rfl rfl
        (fun ρ L => by
          dsimp only [t'1, satArithAtom, NumTerm.evalLen]
          by_cases h : ρ zt' + 1 ≤ ρ tm + cHalf.evalLen ρ L
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (v0CutW _ (savProp3_useBwd E M aTerm sTerm twoP cHalf
            (.var tm) (.var zm) (.var zt') (.var zv) (.var zw)) (by v0m)
          (v0WL (savMP_step_intro EL M aTerm sTerm pTerm
            (.var zt1) (.var zu) t'1 (.var zv) (.var tm) (.var zm)) (by v0m)))
        (by
          let tm1 := NumTerm.add (.var tm) .one
          have hzt'_eq : V0ExtProof [.lt (.add (.var tm) cHalf) t'1,
              .le (.var zt') (.add (.var tm) cHalf)] [.eq (.var zt') (.add (.var tm) cHalf)] :=
            v0Arith2 (.lt (.add (.var tm) cHalf) t'1) (.le (.var zt') (.add (.var tm) cHalf))
              (.eq (.var zt') (.add (.var tm) cHalf)) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [t'1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          have htm_s : V0ExtProof [.eq (.var zt') (.add (.var tm) cHalf),
              .lt .zero cHalf, .lt (.var zt') sTerm] [.lt (.var tm) sTerm] :=
            v0Arith3 (.eq (.var zt') (.add (.var tm) cHalf)) (.lt .zero cHalf) (.lt (.var zt') sTerm)
              (.lt (.var tm) sTerm) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
          have htm1_q : V0ExtProof [.lt (.var tm) sTerm] [.lt tm1 qTerm] :=
            v0Arith1 (.lt (.var tm) sTerm) (.lt tm1 qTerm) rfl rfl
              fun ρ L h1 => by dsimp only [tm1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have htm1_le_zt' : V0ExtProof [.eq (.var zt') (.add (.var tm) cHalf), .lt .zero cHalf]
              [.le tm1 (.var zt')] :=
            v0Arith2 (.eq (.var zt') (.add (.var tm) cHalf)) (.lt .zero cHalf) (.le tm1 (.var zt'))
              rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [tm1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          have htm1_le_L : V0ExtProof [.eq (.var zt') (.add (.var tm) cHalf),
              .le t'1 (.add (.var zt1) cTerm), .eq (.add cHalf cHalf) cTerm]
              [.le tm1 (.add (.var zt1) cHalf)] :=
            v0Arith3 (.eq (.var zt') (.add (.var tm) cHalf)) (.le t'1 (.add (.var zt1) cTerm))
              (.eq (.add cHalf cHalf) cTerm) (.le tm1 (.add (.var zt1) cHalf)) rfl rfl rfl rfl
              fun ρ L h1 h2 h3 => by
                dsimp only [tm1, t'1, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
          have ht'1_le_R : V0ExtProof [.eq (.var zt') (.add (.var tm) cHalf)]
              [.le t'1 (.add tm1 cHalf)] :=
            v0Arith1 (.eq (.var zt') (.add (.var tm) cHalf)) (.le t'1 (.add tm1 cHalf)) rfl rfl
              fun ρ L h1 => by dsimp only [tm1, t'1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          refine v0CutW _ hzt'_eq (by v0m) (v0CutW _ htm_s (by v0m) (v0CutW _ htm1_q (by v0m) ?_))
          refine v0CutW _ htm1_le_zt' (by v0m) (v0CutW _ htm1_le_L (by v0m)
            (v0CutW _ ht'1_le_R (by v0m) ?_))
          exact savProp4_elimFwd E M aTerm sTerm twoP cHalf (.var tm) (.var zm) (.var zt') (.var zw)
            (zm + 2) (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
            fun zz _ =>
              v0CutW _ (savProp3_useBwd E M aTerm sTerm twoP cHalf
                  (.var zt1) (.var zu) (.var tm) (.var zz) (.var zm)) (by v0m)
                (v0CutW _ (savProp3_useBwd E M aTerm sTerm twoP cHalf
                    tm1 (.var zz) (.var zt') (.var zv) (.var zw)) (by v0m)
                  (v0WL (savMP_step_intro EL M aTerm sTerm pTerm
                    (.var zt1) (.var zu) t'1 (.var zv) tm1 (.var zz)) (by v0m))))

private def savInt_prop4_fwd (E EL M : Nat) (aTerm sTerm pTerm cTerm cHalf : NumTerm)
    (zt1 zu zt2 zv : Nat) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    let twoP := NumTerm.add pTerm pTerm
    let t1_1 := NumTerm.add (.var zt1) .one
    V0ExtProof [.lt (.var zt1) sTerm, .lt (.var zu) aTerm, .lt (.var zt2) qTerm, .lt (.var zv) aTerm,
      .le t1_1 (.var zt2), .le (.var zt2) (.add (.var zt1) cTerm),
      savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv),
      matPowForm EL M AL qTerm, .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm,
      .eq (.add cHalf cHalf) cTerm, savLayerProp E M aTerm sTerm twoP cHalf]
      [savEx4 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv)] := by
  let qTerm := NumTerm.add sTerm .one
  let twoP := NumTerm.add pTerm pTerm
  let t1_1 := NumTerm.add (.var zt1) .one
  let bMax := max (max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar (max cTerm.maxVar cHalf.maxVar)))
    (max zt1 (max zu (max zt2 zv)))
  have ht1_q : V0ExtProof [.lt (.var zt1) sTerm] [.lt (.var zt1) qTerm] :=
    v0Arith1 (.lt (.var zt1) sTerm) (.lt (.var zt1) qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have ht1_1_q : V0ExtProof [.lt (.var zt1) sTerm] [.lt t1_1 qTerm] :=
    v0Arith1 (.lt (.var zt1) sTerm) (.lt t1_1 qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [t1_1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  refine v0CutW _ ht1_q (by v0m) (v0CutW _ ht1_1_q (by v0m) ?_)
  exact savMP_step_elim EL M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv) (bMax + 2)
    (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
    fun tm zm _ _ => by
      refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
          (.var zt1) (.var zu) (.var tm) (.var zm)) (by v0m) (v0AndL _ _ ?_)
      refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
          (.var tm) (.var zm) (.var zt2) (.var zv)) (by v0m) (v0AndL _ _ ?_)
      exact v0ArithOr (.le t1_1 (.var tm)) (.lt (.var tm) t1_1) rfl rfl
        (fun ρ _ => by
          dsimp only [t1_1, satArithAtom, NumTerm.evalLen]
          by_cases h : ρ zt1 + 1 ≤ ρ tm
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (savProp4_elimFwd E M aTerm sTerm twoP cHalf (.var zt1) (.var zu) (.var tm) (.var zm)
          (zm + 2) (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
          fun zz _ =>
            v0CutW _ (savMP_step_intro EL M aTerm sTerm pTerm
              t1_1 (.var zz) (.var zt2) (.var zv) (.var tm) (.var zm)) (by v0m)
              (v0WL (savWit4 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv)
                (.var zz)) (by v0m)))
        (by
          have htm_eq : V0ExtProof [.lt (.var tm) t1_1, .le (.var zt1) (.var tm)]
              [.eq (.var tm) (.var zt1)] :=
            v0Arith2 (.lt (.var tm) t1_1) (.le (.var zt1) (.var tm)) (.eq (.var tm) (.var zt1))
              rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [t1_1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          have hzm_refl : V0ExtProof [] [.eq (.var zm) (.var zm)] :=
            v0ArithTrue (.eq (.var zm) (.var zm)) rfl fun _ _ => by
              simp [satArithAtom, NumTerm.evalLen]
          refine v0CutW _ htm_eq (by v0m) (v0Cut0 _ hzm_refl ?_)
          refine v0CutW _ (savCell_eqR M aTerm sTerm twoP (.var zt1) (.var zu)
              (.var tm) (.var zm) (.var zt1) (.var zm)) (by v0m) ?_
          refine v0CutW _ (savProp2_use E M aTerm sTerm twoP cHalf (.var zt1) (.var zu) (.var zm))
            (by v0m) ?_
          refine v0Cut1 (.eq (.var zu) (.var zm))
            (v0IffMP (savCell M aTerm sTerm twoP (.var zt1) (.var zu) (.var zt1) (.var zm))
              (.eq (.var zu) (.var zm)) (v0Hyp _) (v0Hyp _)) ?_
          have hzm_zu : V0ExtProof [.eq (.var zu) (.var zm)] [.eq (.var zm) (.var zu)] :=
            v0Arith1 (.eq (.var zu) (.var zm)) (.eq (.var zm) (.var zu)) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hzt2_le : V0ExtProof [.eq (.var tm) (.var zt1), .le (.var zt2) (.add (.var tm) cHalf)]
              [.le (.var zt2) (.add (.var zt1) cHalf)] :=
            v0Arith2 (.eq (.var tm) (.var zt1)) (.le (.var zt2) (.add (.var tm) cHalf))
              (.le (.var zt2) (.add (.var zt1) cHalf)) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          refine v0CutW _ hzm_zu (by v0m) (v0CutW _ hzt2_le (by v0m) ?_)
          refine v0CutW _ (savCell_eqL M aTerm sTerm twoP (.var tm) (.var zm)
              (.var zt1) (.var zu) (.var zt2) (.var zv)) (by v0m) ?_
          exact savProp4_elimFwd E M aTerm sTerm twoP cHalf (.var zt1) (.var zu) (.var zt2)
            (.var zv) (zm + 2) (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
            (v0Hyp _) (v0Hyp _) fun zz _ => by
              have hzz_refl : V0ExtProof [] [.eq (.var zz) (.var zz)] :=
                v0ArithTrue (.eq (.var zz) (.var zz)) rfl fun _ _ => by
                  simp [satArithAtom, NumTerm.evalLen]
              refine v0Cut0 _ hzz_refl ?_
              refine v0CutW _ (savProp2_use E M aTerm sTerm twoP cHalf t1_1 (.var zz) (.var zz))
                (by v0m) ?_
              refine v0Cut1 (savCell M aTerm sTerm twoP t1_1 (.var zz) t1_1 (.var zz))
                (v0IffMPR (savCell M aTerm sTerm twoP t1_1 (.var zz) t1_1 (.var zz))
                  (.eq (.var zz) (.var zz)) (v0Hyp _) (v0Hyp _)) ?_
              exact v0CutW _ (savMP_step_intro EL M aTerm sTerm pTerm
                  t1_1 (.var zz) (.var zt2) (.var zv) t1_1 (.var zz)) (by v0m)
                (v0WL (savWit4 E M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv)
                  (.var zz)) (by v0m)))

private def savInt_prop4_bwd (E EL M : Nat) (aTerm sTerm pTerm cTerm cHalf : NumTerm)
    (zt1 zu zt2 zv zz : Nat) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    let twoP := NumTerm.add pTerm pTerm
    let t1_1 := NumTerm.add (.var zt1) .one
    V0ExtProof [.lt (.var zt1) sTerm, .lt (.var zu) aTerm, .lt (.var zt2) qTerm, .lt (.var zv) aTerm,
      .le t1_1 (.var zt2), .le (.var zt2) (.add (.var zt1) cTerm), .lt (.var zz) aTerm,
      savReflEdge E aTerm (.var zu) (.var zz),
      savCell M aTerm sTerm pTerm t1_1 (.var zz) (.var zt2) (.var zv),
      matPowForm EL M AL qTerm, .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm,
      .lt .zero cHalf, .eq (.add cHalf cHalf) cTerm, savLayerProp E M aTerm sTerm twoP cHalf]
      [savCell M aTerm sTerm pTerm (.var zt1) (.var zu) (.var zt2) (.var zv)] := by
  let qTerm := NumTerm.add sTerm .one
  let twoP := NumTerm.add pTerm pTerm
  let t1_1 := NumTerm.add (.var zt1) .one
  let bMax := max (max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar (max cTerm.maxVar cHalf.maxVar)))
    (max zt1 (max zu (max zt2 (max zv zz))))
  have ht1_q : V0ExtProof [.lt (.var zt1) sTerm] [.lt (.var zt1) qTerm] :=
    v0Arith1 (.lt (.var zt1) sTerm) (.lt (.var zt1) qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have ht1_1_q : V0ExtProof [.lt (.var zt1) sTerm] [.lt t1_1 qTerm] :=
    v0Arith1 (.lt (.var zt1) sTerm) (.lt t1_1 qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [t1_1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  refine v0CutW _ ht1_q (by v0m) (v0CutW _ ht1_1_q (by v0m) ?_)
  exact savMP_step_elim EL M aTerm sTerm pTerm t1_1 (.var zz) (.var zt2) (.var zv) (bMax + 2)
    (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
    fun tm zm _ _ => by
      refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
          t1_1 (.var zz) (.var tm) (.var zm)) (by v0m) (v0AndL _ _ ?_)
      refine v0CutW _ (savProp1_use E M aTerm sTerm twoP cHalf
          (.var tm) (.var zm) (.var zt2) (.var zv)) (by v0m) (v0AndL _ _ ?_)
      exact v0ArithOr (.le (.var tm) (.add (.var zt1) cHalf))
        (.lt (.add (.var zt1) cHalf) (.var tm)) rfl rfl
        (fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h : ρ tm ≤ ρ zt1 + cHalf.evalLen ρ L
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (v0CutW _ (savProp4_useBwd E M aTerm sTerm twoP cHalf
            (.var zt1) (.var zu) (.var tm) (.var zm) (.var zz)) (by v0m)
          (v0WL (savMP_step_intro EL M aTerm sTerm pTerm
            (.var zt1) (.var zu) (.var zt2) (.var zv) (.var tm) (.var zm)) (by v0m)))
        (by
          have htm_pos : V0ExtProof [.le t1_1 (.var tm)] [.lt .zero (.var tm)] :=
            v0Arith1 (.le t1_1 (.var tm)) (.lt .zero (.var tm)) rfl rfl
              fun ρ L h1 => by dsimp only [t1_1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          refine v0CutW _ htm_pos (by v0m) ?_
          exact savPredElim (.var tm) (zm + 2) (v0Hyp (.lt .zero (.var tm))) fun tm' _ => by
            let tm'1 := NumTerm.add (.var tm') .one
            have htm'_eq : V0ExtProof [.lt (.add (.var zt1) cHalf) (.var tm),
                .le (.var tm) (.add t1_1 cHalf), .eq (.var tm) tm'1]
                [.eq (.var tm') (.add (.var zt1) cHalf)] :=
              v0Arith3 (.lt (.add (.var zt1) cHalf) (.var tm)) (.le (.var tm) (.add t1_1 cHalf))
                (.eq (.var tm) tm'1) (.eq (.var tm') (.add (.var zt1) cHalf)) rfl rfl rfl rfl
                fun ρ L h1 h2 h3 => by
                  dsimp only [t1_1, tm'1, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
            have htm'_s : V0ExtProof [.lt (.var tm') (.var tm), .lt (.var tm) qTerm]
                [.lt (.var tm') sTerm] :=
              v0Arith2 (.lt (.var tm') (.var tm)) (.lt (.var tm) qTerm) (.lt (.var tm') sTerm)
                rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
            have htm'_q : V0ExtProof [.lt (.var tm') sTerm] [.lt (.var tm') qTerm] :=
              v0Arith1 (.lt (.var tm') sTerm) (.lt (.var tm') qTerm) rfl rfl
                fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            have ht1_1_le : V0ExtProof [.eq (.var tm') (.add (.var zt1) cHalf), .lt .zero cHalf]
                [.le t1_1 (.var tm')] :=
              v0Arith2 (.eq (.var tm') (.add (.var zt1) cHalf)) (.lt .zero cHalf)
                (.le t1_1 (.var tm')) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [t1_1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
            have htm'1_le_L : V0ExtProof [.eq (.var tm') (.add (.var zt1) cHalf)]
                [.le tm'1 (.add t1_1 cHalf)] :=
              v0Arith1 (.eq (.var tm') (.add (.var zt1) cHalf)) (.le tm'1 (.add t1_1 cHalf)) rfl rfl
                fun ρ L h1 => by
                  dsimp only [tm'1, t1_1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            have htm'_le_L : V0ExtProof [.eq (.var tm') (.add (.var zt1) cHalf)]
                [.le (.var tm') (.add (.var zt1) cHalf)] :=
              v0Arith1 (.eq (.var tm') (.add (.var zt1) cHalf))
                (.le (.var tm') (.add (.var zt1) cHalf)) rfl rfl
                fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            have htm'1_le_zt2 : V0ExtProof [.eq (.var tm) tm'1, .le (.var tm) (.var zt2)]
                [.le tm'1 (.var zt2)] :=
              v0Arith2 (.eq (.var tm) tm'1) (.le (.var tm) (.var zt2)) (.le tm'1 (.var zt2))
                rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
            have hzt2_le_R : V0ExtProof [.eq (.var tm') (.add (.var zt1) cHalf),
                .le (.var zt2) (.add (.var zt1) cTerm), .eq (.add cHalf cHalf) cTerm]
                [.le (.var zt2) (.add (.var tm') cHalf)] :=
              v0Arith3 (.eq (.var tm') (.add (.var zt1) cHalf))
                (.le (.var zt2) (.add (.var zt1) cTerm)) (.eq (.add cHalf cHalf) cTerm)
                (.le (.var zt2) (.add (.var tm') cHalf)) rfl rfl rfl rfl
                fun ρ L h1 h2 h3 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
            have hzm_refl : V0ExtProof [] [.eq (.var zm) (.var zm)] :=
              v0ArithTrue (.eq (.var zm) (.var zm)) rfl fun _ _ => by
                simp [satArithAtom, NumTerm.evalLen]
            refine v0CutW _ htm'_eq (by v0m) (v0CutW _ htm'_s (by v0m) (v0CutW _ htm'_q (by v0m) ?_))
            refine v0CutW _ ht1_1_le (by v0m) (v0CutW _ htm'1_le_L (by v0m)
              (v0CutW _ htm'_le_L (by v0m) ?_))
            refine v0CutW _ htm'1_le_zt2 (by v0m) (v0CutW _ hzt2_le_R (by v0m)
              (v0Cut0 _ hzm_refl ?_))
            refine v0CutW _ (savCell_eqR M aTerm sTerm twoP t1_1 (.var zz)
                (.var tm) (.var zm) tm'1 (.var zm)) (by v0m) ?_
            refine v0CutW _ (savCell_eqL M aTerm sTerm twoP (.var tm) (.var zm)
                tm'1 (.var zm) (.var zt2) (.var zv)) (by v0m) ?_
            exact savProp3_elimFwd E M aTerm sTerm twoP cHalf t1_1 (.var zz) (.var tm') (.var zm)
              (tm' + 2) (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
              (v0Hyp _) fun zw _ =>
                v0CutW _ (savProp4_useBwd E M aTerm sTerm twoP cHalf
                    (.var zt1) (.var zu) (.var tm') (.var zw) (.var zz)) (by v0m)
                  (v0CutW _ (savProp4_useBwd E M aTerm sTerm twoP cHalf
                      (.var tm') (.var zw) (.var zt2) (.var zv) (.var zm)) (by v0m)
                    (v0WL (savMP_step_intro EL M aTerm sTerm pTerm
                      (.var zt1) (.var zu) (.var zt2) (.var zv) (.var tm') (.var zw)) (by v0m))))

private def savScaleForall (E M : Nat) (aTerm sTerm pTerm : NumTerm) : SigmaB0Form :=
  let b := max (max aTerm.maxVar sTerm.maxVar) pTerm.maxVar
  let c := b + 1
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  .bAll c twoQ
    (.imp (.and (pow2PropForm (.var c))
        (.and (.le qTerm (.mul pTerm (.var c))) (.lt (.mul pTerm (.var c)) twoQ)))
      (savLayerProp E M aTerm sTerm pTerm (.var c)))

private theorem savScaleForall_shape {C : List SigmaB0Form} (E M : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {p1 p2 : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p1 = evalSub s₂ ρ L p2) :
    SameArithShapeEnv C s₁ s₂
      (savScaleForall E M aTerm sTerm p1)
      (savScaleForall E M aTerm sTerm p2) := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  let c1 := max b0 p1.maxVar + 1
  let c2 := max b0 p2.maxVar + 1
  have htwoQ : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L twoQ = evalSub s₂ ρ L twoQ :=
    evalSub_term_of_le twoQ
      (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩,
        Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩⟩) hf
  dsimp only [savScaleForall]
  refine shape_bAll_fresh b0 c1 c2 (by dsimp only [c1]; omega) (by dsimp only [c2]; omega)
    twoQ twoQ _ _ hf htwoQ fun sc hf1 hc => ?_
  have hp1 := evalSub_lift_upd c1 c2 sc hp (by dsimp only [c1]; omega) (by dsimp only [c2]; omega)
  have hq1 := evalSub_term_of_le qTerm
    (Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩) hf1
  have htwoQ1 := evalSub_term_of_le twoQ
    (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩,
      Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩⟩) hf1
  exact sameArithShapeEnv_imp
    ⟨sameArithShapeEnv_pow2 C _ _ (.var c1) (.var c2) hc,
     ⟨fun ρ L hC => by
        have e1 := hq1 ρ L hC; have e2 := hp1 ρ L hC; have e3 := hc ρ L hC
        dsimp only [qTerm, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3],
      fun ρ L hC => by
        have e1 := hp1 ρ L hC; have e2 := hc ρ L hC; have e3 := htwoQ1 ρ L hC
        dsimp only [twoQ, qTerm, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩⟩
    (savLayerProp_shape E M aTerm sTerm hf1 hp1 hc)

private def savScaleForall_use (E M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) :
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [savScaleForall E M aTerm sTerm pTerm,
      .lt cTerm twoQ, pow2PropForm cTerm,
      .le qTerm (.mul pTerm cTerm), .lt (.mul pTerm cTerm) twoQ]
      [savLayerProp E M aTerm sTerm pTerm cTerm] := by
  let b := max (max aTerm.maxVar sTerm.maxVar) pTerm.maxVar
  let c := b + 1
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  let Pc : BndParamPred b :=
    { atTerm := fun ct =>
        .imp (.and (pow2PropForm ct)
            (.and (.le qTerm (.mul pTerm ct)) (.lt (.mul pTerm ct) twoQ)))
          (savLayerProp E M aTerm sTerm pTerm ct)
      shape := fun hf hct => by
        have hp := evalSub_term_of_le pTerm (Nat.le_max_right _ _) hf
        have hq := evalSub_term_of_le qTerm
          (Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩) hf
        have h2q := evalSub_term_of_le twoQ
          (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩,
            Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩⟩) hf
        exact sameArithShapeEnv_imp
          ⟨sameArithShapeEnv_pow2 _ _ _ _ _ hct,
           ⟨fun ρ L hC => by
              have e1 := hq ρ L hC; have e2 := hp ρ L hC; have e3 := hct ρ L hC
              dsimp only [qTerm, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3],
            fun ρ L hC => by
              have e1 := hp ρ L hC; have e2 := hct ρ L hC; have e3 := h2q ρ L hC
              dsimp only [twoQ, qTerm, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩⟩
          (savLayerProp_shape E M aTerm sTerm
            (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _))) hp hct) }
  exact bAllL_p c (by dsimp only [c]; omega) twoQ cTerm Pc (v0Hyp (.lt cTerm twoQ))
    (v0ImpL _ _ (.andR _ _ (v0Hyp _) (.andR _ _ (v0Hyp _) (v0Hyp _))) (v0Hyp _))

private def savInt_layer (E EL M : Nat) (aTerm sTerm pTerm cTerm : NumTerm) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    let twoP := NumTerm.add pTerm pTerm
    V0ExtProof [matPowForm EL M AL qTerm, savScaleForall E M aTerm sTerm twoP,
      .lt pTerm qTerm, .lt cTerm twoQ, pow2PropForm cTerm,
      .le qTerm (.mul pTerm cTerm), .lt (.mul pTerm cTerm) twoQ]
      [savLayerProp E M aTerm sTerm pTerm cTerm] := by
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  let twoP := NumTerm.add pTerm pTerm
  let hVar := cTerm.maxVar + 1
  let bMax := max (max aTerm.maxVar sTerm.maxVar) (max pTerm.maxVar cTerm.maxVar)
  have hpTwoQ : V0ExtProof [.lt pTerm qTerm] [.lt pTerm twoQ] :=
    v0Arith1 (.lt pTerm qTerm) (.lt pTerm twoQ) rfl rfl
      fun ρ L h1 => by dsimp only [twoQ, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
  have hpPos : V0ExtProof [.le qTerm (.mul pTerm cTerm)] [.lt .zero pTerm] :=
    v0Arith1 (.le qTerm (.mul pTerm cTerm)) (.lt .zero pTerm) rfl rfl
      fun ρ L h1 => by
        dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢
        cases h0 : pTerm.evalLen ρ L with
        | zero => rw [h0, Nat.zero_mul] at h1; omega
        | succ _ => omega
  have hcGt1 : V0ExtProof [.lt pTerm qTerm, .le qTerm (.mul pTerm cTerm)] [.lt .one cTerm] :=
    v0Arith2 (.lt pTerm qTerm) (.le qTerm (.mul pTerm cTerm)) (.lt .one cTerm) rfl rfl rfl
      fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        cases h0 : cTerm.evalLen ρ L with
        | zero => rw [h0, Nat.mul_zero] at h2; omega
        | succ k =>
            cases k with
            | zero => rw [h0, Nat.mul_one] at h2; omega
            | succ _ => omega
  let Ph : BndParamPred cTerm.maxVar :=
    { atTerm := fun ht => .and (.eq (.add ht ht) cTerm) (pow2PropForm ht)
      shape := fun hf hht =>
        ⟨fun ρ L hC => by
           have e1 := hht ρ L hC; have e2 := evalSub_term_of_le cTerm (Nat.le_refl _) hf ρ L hC
           dsimp only [evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2],
         sameArithShapeEnv_pow2 _ _ _ _ _ hht⟩ }
  refine v0CutW _ hpTwoQ (by v0m) (v0CutW _ hpPos (by v0m) (v0CutW _ hcGt1 (by v0m) ?_))
  refine v0CutW _ (v0_pow2_self_even cTerm) (by v0m) ?_
  refine bExL_p hVar (by dsimp only [hVar]; omega) (.add cTerm .one) Ph (bMax + 2) fun zh _ => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  have hzhPos : V0ExtProof [pow2PropForm (.var zh)] [.lt .zero (.var zh)] :=
    v0AndL _ _ (v0Hyp (.lt .zero (.var zh)))
  have hzhLt : V0ExtProof [.eq (.add (.var zh) (.var zh)) cTerm, .lt cTerm twoQ]
      [.lt (.var zh) twoQ] :=
    v0Arith2 (.eq (.add (.var zh) (.var zh)) cTerm) (.lt cTerm twoQ) (.lt (.var zh) twoQ)
      rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
  have hMul1 : V0ExtProof [.eq (.add (.var zh) (.var zh)) cTerm, .le qTerm (.mul pTerm cTerm)]
      [.le qTerm (.mul twoP (.var zh))] :=
    v0Arith2 (.eq (.add (.var zh) (.var zh)) cTerm) (.le qTerm (.mul pTerm cTerm))
      (.le qTerm (.mul twoP (.var zh))) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [twoP, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        rw [← h1, Nat.mul_add] at h2; rw [Nat.add_mul]; exact h2
  have hMul2 : V0ExtProof [.eq (.add (.var zh) (.var zh)) cTerm, .lt (.mul pTerm cTerm) twoQ]
      [.lt (.mul twoP (.var zh)) twoQ] :=
    v0Arith2 (.eq (.add (.var zh) (.var zh)) cTerm) (.lt (.mul pTerm cTerm) twoQ)
      (.lt (.mul twoP (.var zh)) twoQ) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [twoP, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        rw [← h1, Nat.mul_add] at h2; rw [Nat.add_mul]; exact h2
  refine v0CutW _ hzhPos (by v0m) (v0CutW _ hzhLt (by v0m)
    (v0CutW _ hMul1 (by v0m) (v0CutW _ hMul2 (by v0m) ?_)))
  refine v0CutW _ (savScaleForall_use E M aTerm sTerm twoP (.var zh)) (by v0m) ?_
  refine v0CutW _ (savInt_prop1_2 E EL M aTerm sTerm pTerm cTerm (.var zh)) (by v0m) (v0AndL _ _ ?_)
  have hP3 : V0ExtProof [matPowForm EL (pathLenTerm aTerm sTerm |> fun _ => M)
      (pathLenTerm aTerm sTerm) qTerm,
      .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm, .lt .zero (.var zh),
      .eq (.add (.var zh) (.var zh)) cTerm, savLayerProp E M aTerm sTerm twoP (.var zh)]
      [savProp3 E M aTerm sTerm pTerm cTerm] :=
    savProp3_intro E M aTerm sTerm pTerm cTerm (zh + 2)
      (fun zt1 zu zt' zv _ _ _ _ =>
        v0WL (savInt_prop3_fwd E EL M aTerm sTerm pTerm cTerm (.var zh) zt1 zu zt' zv) (by v0m))
      (fun zt1 zu zt' zv zw _ _ _ _ _ =>
        v0WL (savInt_prop3_bwd E EL M aTerm sTerm pTerm cTerm (.var zh) zt1 zu zt' zv zw) (by v0m))
  have hP4 : V0ExtProof [matPowForm EL M (pathLenTerm aTerm sTerm) qTerm,
      .lt pTerm twoQ, .lt .zero pTerm, .lt pTerm qTerm, .lt .zero (.var zh),
      .eq (.add (.var zh) (.var zh)) cTerm, savLayerProp E M aTerm sTerm twoP (.var zh)]
      [savProp4 E M aTerm sTerm pTerm cTerm] :=
    savProp4_intro E M aTerm sTerm pTerm cTerm (zh + 2)
      (fun zt1 zu zt2 zv _ _ _ _ =>
        v0WL (savInt_prop4_fwd E EL M aTerm sTerm pTerm cTerm (.var zh) zt1 zu zt2 zv) (by v0m))
      (fun zt1 zu zt2 zv zz _ _ _ _ _ =>
        v0WL (savInt_prop4_bwd E EL M aTerm sTerm pTerm cTerm (.var zh) zt1 zu zt2 zv zz) (by v0m))
  exact v0CutW _ hP3 (by v0m) (v0CutW _ hP4 (by v0m)
    (.andR _ _ (v0Hyp _) (.andR _ _ (v0Hyp _) (.andR _ _ (v0Hyp _) (v0Hyp _)))))

private def savInv (E M : Nat) (aTerm sTerm kTerm : NumTerm) : SigmaB0Form :=
  let b := max (max aTerm.maxVar sTerm.maxVar) kTerm.maxVar
  let p := b + 1
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  .bAll p twoQ (.imp (.le twoQ (.add (.var p) kTerm)) (savScaleForall E M aTerm sTerm (.var p)))

private theorem savInv_shape {C : List SigmaB0Form} (E M : Nat) (aTerm sTerm : NumTerm)
    {s₁ s₂ : Nat → NumTerm} {k1 k2 : NumTerm}
    (hf : ∀ x ≤ max aTerm.maxVar sTerm.maxVar,
      ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k1 = evalSub s₂ ρ L k2) :
    SameArithShapeEnv C s₁ s₂ (savInv E M aTerm sTerm k1) (savInv E M aTerm sTerm k2) := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  let p1 := max b0 k1.maxVar + 1
  let p2 := max b0 k2.maxVar + 1
  have h2q : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L twoQ = evalSub s₂ ρ L twoQ :=
    evalSub_term_of_le twoQ
      (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩,
        Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩⟩) hf
  dsimp only [savInv]
  refine shape_bAll_fresh b0 p1 p2 (by dsimp only [p1]; omega) (by dsimp only [p2]; omega)
    twoQ twoQ _ _ hf h2q fun sp hf1 hp => ?_
  have hk1 := evalSub_lift_upd p1 p2 sp hk (by dsimp only [p1]; omega) (by dsimp only [p2]; omega)
  have h2q1 := evalSub_term_of_le twoQ
    (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩,
      Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩⟩) hf1
  exact sameArithShapeEnv_imp
    (fun ρ L hC => by
      have e1 := h2q1 ρ L hC; have e2 := hp ρ L hC; have e3 := hk1 ρ L hC
      dsimp only [twoQ, qTerm, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3])
    (savScaleForall_shape E M aTerm sTerm hf1 hp)

private def savInv_use (E M : Nat) (aTerm sTerm kTerm pTerm : NumTerm) :
    let twoQ := NumTerm.add (.add sTerm .one) (.add sTerm .one)
    V0ExtProof [savInv E M aTerm sTerm kTerm, .lt pTerm twoQ, .le twoQ (.add pTerm kTerm)]
      [savScaleForall E M aTerm sTerm pTerm] := by
  let b := max (max aTerm.maxVar sTerm.maxVar) kTerm.maxVar
  let p := b + 1
  let twoQ := NumTerm.add (.add sTerm .one) (.add sTerm .one)
  let Pp : BndParamPred b :=
    { atTerm := fun pt => .imp (.le twoQ (.add pt kTerm)) (savScaleForall E M aTerm sTerm pt)
      shape := fun hf hpt => by
        have hk := evalSub_term_of_le kTerm (Nat.le_max_right _ _) hf
        have h2q := evalSub_term_of_le twoQ
          (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩,
            Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩⟩) hf
        exact sameArithShapeEnv_imp
          (fun ρ L hC => by
            have e1 := h2q ρ L hC; have e2 := hpt ρ L hC; have e3 := hk ρ L hC
            dsimp only [twoQ, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3])
          (savScaleForall_shape E M aTerm sTerm
            (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _))) hpt) }
  exact bAllL_p p (by dsimp only [p]; omega) twoQ pTerm Pp (v0Hyp (.lt pTerm twoQ))
    (v0ImpL _ _ (v0Hyp _) (v0Hyp _))

private def savInv_step (E EL M idxVar z : Nat) (aTerm sTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [savInv E M aTerm sTerm (.var z), matPowForm EL M AL qTerm,
      savDefEL E EL idxVar aTerm sTerm]
      [savInv E M aTerm sTerm (.add (.var z) .one)] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  let z1 := NumTerm.add (.var z) .one
  let pVar := max b0 z1.maxVar + 1
  let Pp : BndParamPred (max b0 z) :=
    { atTerm := fun pt => .imp (.le twoQ (.add pt z1)) (savScaleForall E M aTerm sTerm pt)
      shape := fun hf hpt => by
        have hz_eq := evalSub_term_of_le (.var z)
          (by dsimp only [NumTerm.maxVar]; exact Nat.le_max_right _ _) hf
        have h2q := evalSub_term_of_le twoQ
          (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩,
            Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩⟩) hf
        exact sameArithShapeEnv_imp
          (fun ρ L hC => by
            have e1 := h2q ρ L hC; have e2 := hpt ρ L hC; have e3 := hz_eq ρ L hC
            dsimp only [twoQ, qTerm, z1, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3])
          (savScaleForall_shape E M aTerm sTerm
            (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _))) hpt) }
  dsimp only [savInv]
  refine bAllR_p pVar (by dsimp only [pVar, z1, NumTerm.maxVar]; omega) twoQ Pp
    (max idxVar z + 2) fun zp _ => ?_
  dsimp only [Pp]
  refine v0ImpR _ _ ?_
  exact v0ArithOr (.le twoQ (.add (.var zp) (.var z))) (.lt (.add (.var zp) (.var z)) twoQ) rfl rfl
    (fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]
      by_cases h : twoQ.evalLen ρ L ≤ ρ zp + ρ z
      · left; exact decide_eq_true h
      · right; exact decide_eq_true (by omega))
    (v0WL (savInv_use E M aTerm sTerm (.var z) (.var zp)) (by v0m))
    (by
      let bZP := max b0 zp
      let cVar := max b0 (NumTerm.var zp).maxVar + 1
      let Pc : BndParamPred bZP :=
        { atTerm := fun ct =>
            .imp (.and (pow2PropForm ct)
                (.and (.le qTerm (.mul (.var zp) ct)) (.lt (.mul (.var zp) ct) twoQ)))
              (savLayerProp E M aTerm sTerm (.var zp) ct)
          shape := fun hf hct => by
            have hp := evalSub_term_of_le (.var zp)
              (by dsimp only [NumTerm.maxVar, bZP]; exact Nat.le_max_right _ _) hf
            have hq := evalSub_term_of_le qTerm
              (Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩) hf
            have h2q := evalSub_term_of_le twoQ
              (Nat.max_le.mpr
                ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩,
                 Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), Nat.zero_le _⟩⟩) hf
            exact sameArithShapeEnv_imp
              ⟨sameArithShapeEnv_pow2 _ _ _ _ _ hct,
               ⟨fun ρ L hC => by
                  have e1 := hq ρ L hC; have e2 := hp ρ L hC; have e3 := hct ρ L hC
                  dsimp only [qTerm, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3],
                fun ρ L hC => by
                  have e1 := hp ρ L hC; have e2 := hct ρ L hC; have e3 := h2q ρ L hC
                  dsimp only [twoQ, qTerm, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩⟩
              (savLayerProp_shape E M aTerm sTerm
                (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _))) hp hct) }
      dsimp only [savScaleForall]
      refine bAllR_p cVar (by dsimp only [cVar, bZP, NumTerm.maxVar]; omega) twoQ Pc
        (zp + 2) fun zc _ => ?_
      dsimp only [Pc]
      refine v0ImpR _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
      exact v0ArithOr (.le qTerm (.var zp)) (.lt (.var zp) qTerm) rfl rfl
        (fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h : qTerm.evalLen ρ L ≤ ρ zp
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (v0WL (savBase_layer E EL M idxVar aTerm sTerm (.var zp) (.var zc) hidx) (by v0m))
        (by
          let twoZP := NumTerm.add (.var zp) (.var zp)
          have h2p_lt : V0ExtProof [.lt (.var zp) qTerm] [.lt twoZP twoQ] :=
            v0Arith1 (.lt (.var zp) qTerm) (.lt twoZP twoQ) rfl rfl
              fun ρ L h1 => by dsimp only [twoZP, twoQ, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have h2p_ge : V0ExtProof [.le qTerm (.mul (.var zp) (.var zc)),
              .le twoQ (.add (.var zp) z1)] [.le twoQ (.add twoZP (.var z))] :=
            v0Arith2 (.le qTerm (.mul (.var zp) (.var zc))) (.le twoQ (.add (.var zp) z1))
              (.le twoQ (.add twoZP (.var z))) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [qTerm, twoZP, z1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                have hp0 : 0 < ρ zp := by
                  cases h0 : ρ zp with
                  | zero => rw [h0, Nat.zero_mul] at h1; omega
                  | succ _ => omega
                omega
          refine v0CutW _ h2p_lt (by v0m) (v0CutW _ h2p_ge (by v0m) ?_)
          refine v0CutW _ (savInv_use E M aTerm sTerm (.var z) twoZP) (by v0m) ?_
          exact v0WL (savInt_layer E EL M aTerm sTerm (.var zp) (.var zc)) (by v0m)))

private theorem maxVar_imp_eq (φ ψ : SigmaB0Form) :
    (SigmaB0Form.imp φ ψ).maxVar = max φ.maxVar ψ.maxVar := rfl

private theorem maxVar_iff_eq (φ ψ : SigmaB0Form) :
    (SigmaB0Form.iff φ ψ).maxVar = max φ.maxVar ψ.maxVar := by
  dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar]; omega

private theorem mkBAll4_maxVar_le {base K : Nat} (b₁ b₂ b₃ b₄ : NumTerm)
    (P : BndParamPred4 base)
    (hb : base + 4 ≤ K) (h1 : b₁.maxVar ≤ K) (h2 : b₂.maxVar ≤ K)
    (h3 : b₃.maxVar ≤ K) (h4 : b₄.maxVar ≤ K)
    (hP : (P.atTerm (.var (base + 1)) (.var (base + 2)) (.var (base + 3)) (.var (base + 4))).maxVar ≤ K) :
    (mkBAll4 b₁ b₂ b₃ b₄ P).maxVar ≤ K := by
  dsimp only [mkBAll4, SigmaB0Form.maxVar]
  exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨h1,
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨h2,
      Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨h3,
        Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨h4, hP⟩⟩⟩⟩⟩⟩⟩⟩

private theorem savCell_maxVar_le {K : Nat} (M : Nat) (aTerm sTerm p t1 u t2 v : NumTerm)
    (ha : aTerm.maxVar ≤ K) (hs : sTerm.maxVar ≤ K) (hp : p.maxVar ≤ K)
    (ht1 : t1.maxVar ≤ K) (hu : u.maxVar ≤ K) (ht2 : t2.maxVar ≤ K) (hv : v.maxVar ≤ K) :
    (savCell M aTerm sTerm p t1 u t2 v).maxVar ≤ K := by
  dsimp only [savCell, matPowIdx, pathLenTerm, savIdx, SigmaB0Form.maxVar, NumTerm.maxVar]
  repeat first | apply Nat.max_le.mpr; constructor | omega

private theorem savLayerProp_maxVar_le (E M : Nat) (aTerm sTerm p c : NumTerm) :
    (savLayerProp E M aTerm sTerm p c).maxVar ≤
      max (max aTerm.maxVar sTerm.maxVar) (max p.maxVar c.maxVar) + 6 := by
  let B := max (max aTerm.maxVar sTerm.maxVar) (max p.maxVar c.maxVar)
  let K := B + 6
  have ha : aTerm.maxVar ≤ K := by dsimp only [K, B]; omega
  have hs : sTerm.maxVar ≤ K := by dsimp only [K, B]; omega
  have hp : p.maxVar ≤ K := by dsimp only [K, B]; omega
  have hc : c.maxVar ≤ K := by dsimp only [K, B]; omega
  have hq : (NumTerm.add sTerm .one).maxVar ≤ K := by dsimp only [NumTerm.maxVar]; omega
  have hp1 : (savProp1 M aTerm sTerm p c).maxVar ≤ K := by
    refine mkBAll4_maxVar_le _ _ _ _ _ (by dsimp only [K]; omega) hq ha hq ha ?_
    dsimp only [savProp1Pred]; rw [maxVar_imp_eq]
    refine Nat.max_le.mpr ⟨savCell_maxVar_le M aTerm sTerm p _ _ _ _ ha hs hp
      (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K]; omega)
      (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K]; omega), ?_⟩
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hp2 : (savProp2 M aTerm sTerm p).maxVar ≤ K := by
    refine mkBAll4_maxVar_le _ _ _ _ _ (by dsimp only [K, B]; omega) hq ha ha (Nat.zero_le _) ?_
    dsimp only [savProp2Pred]; rw [maxVar_iff_eq]
    refine Nat.max_le.mpr ⟨savCell_maxVar_le M aTerm sTerm p _ _ _ _ ha hs hp
      (by dsimp only [NumTerm.maxVar, K, B]; omega) (by dsimp only [NumTerm.maxVar, K, B]; omega)
      (by dsimp only [NumTerm.maxVar, K, B]; omega) (by dsimp only [NumTerm.maxVar, K, B]; omega), ?_⟩
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, K, B]; omega
  have hp3 : (savProp3 E M aTerm sTerm p c).maxVar ≤ K := by
    refine mkBAll4_maxVar_le _ _ _ _ _ (by dsimp only [K]; omega) hq ha hs ha ?_
    dsimp only [savProp3Pred]; rw [maxVar_imp_eq, maxVar_iff_eq]
    refine Nat.max_le.mpr ⟨by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, K]; omega,
      Nat.max_le.mpr ⟨savCell_maxVar_le M aTerm sTerm p _ _ _ _ ha hs hp
        (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K]; omega)
        (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K]; omega), ?_⟩⟩
    dsimp only [savEx3, savReflEdge, savIdx, SigmaB0Form.maxVar, NumTerm.maxVar]
    refine Nat.max_le.mpr ⟨by dsimp only [K, B]; omega, Nat.max_le.mpr ⟨ha,
      Nat.max_le.mpr ⟨savCell_maxVar_le M aTerm sTerm p _ _ _ _ ha hs hp
        (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K]; omega)
        (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K, B]; omega), ?_⟩⟩⟩
    repeat first | apply Nat.max_le.mpr; constructor | (dsimp only [K, B]; omega)
  have hp4 : (savProp4 E M aTerm sTerm p c).maxVar ≤ K := by
    refine mkBAll4_maxVar_le _ _ _ _ _ (by dsimp only [K]; omega) hs ha hq ha ?_
    dsimp only [savProp4Pred]; rw [maxVar_imp_eq, maxVar_iff_eq]
    refine Nat.max_le.mpr ⟨by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, K]; omega,
      Nat.max_le.mpr ⟨savCell_maxVar_le M aTerm sTerm p _ _ _ _ ha hs hp
        (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K]; omega)
        (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K]; omega), ?_⟩⟩
    dsimp only [savEx4, savReflEdge, savIdx, SigmaB0Form.maxVar, NumTerm.maxVar]
    refine Nat.max_le.mpr ⟨by dsimp only [K, B]; omega, Nat.max_le.mpr ⟨ha,
      Nat.max_le.mpr ⟨by repeat first | apply Nat.max_le.mpr; constructor | (dsimp only [K, B]; omega),
        savCell_maxVar_le M aTerm sTerm p _ _ _ _ ha hs hp
          (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K, B]; omega)
          (by dsimp only [NumTerm.maxVar, K]; omega) (by dsimp only [NumTerm.maxVar, K]; omega)⟩⟩⟩
  dsimp only [savLayerProp, SigmaB0Form.maxVar]
  exact Nat.max_le.mpr ⟨hp1, Nat.max_le.mpr ⟨hp2, Nat.max_le.mpr ⟨hp3, hp4⟩⟩⟩

private theorem savScaleForall_maxVar_le (E M : Nat) (aTerm sTerm pt : NumTerm) :
    (savScaleForall E M aTerm sTerm pt).maxVar ≤
      max (max aTerm.maxVar sTerm.maxVar) pt.maxVar + 8 := by
  let bp := max (max aTerm.maxVar sTerm.maxVar) pt.maxVar
  let c := bp + 1
  have hpow : (pow2PropForm (.var c)).maxVar ≤ bp + 8 := by
    have := pow2PropForm_maxVar_le (.var c)
    dsimp only [NumTerm.maxVar, c] at this ⊢; omega
  have hlay : (savLayerProp E M aTerm sTerm pt (.var c)).maxVar ≤ bp + 8 := by
    have := savLayerProp_maxVar_le E M aTerm sTerm pt (.var c)
    dsimp only [NumTerm.maxVar, c, bp] at this ⊢; omega
  have h2q : (NumTerm.add (sTerm.add .one) (sTerm.add .one)).maxVar ≤ bp + 8 := by
    dsimp only [NumTerm.maxVar, bp]; omega
  dsimp only [savScaleForall, SigmaB0Form.maxVar]
  rw [maxVar_imp_eq]
  refine Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨h2q, Nat.max_le.mpr ⟨?_, hlay⟩⟩⟩
  dsimp only [SigmaB0Form.maxVar]
  refine Nat.max_le.mpr ⟨hpow, ?_⟩
  dsimp only [NumTerm.maxVar, bp]; omega

private theorem savInv_maxVar_le (E M : Nat) (aTerm sTerm t : NumTerm) :
    (savInv E M aTerm sTerm t).maxVar ≤ max (max aTerm.maxVar sTerm.maxVar) t.maxVar + 9 := by
  let bt := max (max aTerm.maxVar sTerm.maxVar) t.maxVar
  let p := bt + 1
  have hsf : (savScaleForall E M aTerm sTerm (.var p)).maxVar ≤ bt + 9 := by
    have := savScaleForall_maxVar_le E M aTerm sTerm (.var p)
    dsimp only [NumTerm.maxVar, p, bt] at this ⊢; omega
  have h2q : (NumTerm.add (sTerm.add .one) (sTerm.add .one)).maxVar ≤ bt + 9 := by
    dsimp only [NumTerm.maxVar, bt]; omega
  dsimp only [savInv, SigmaB0Form.maxVar]
  rw [maxVar_imp_eq]
  refine Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨h2q, Nat.max_le.mpr ⟨?_, hsf⟩⟩⟩
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, bt]; omega

private def savInv_at_twoQ (E EL M idxVar : Nat) (aTerm sTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    let twoQ := NumTerm.add qTerm qTerm
    V0ExtProof [matPowForm EL M AL qTerm, savDefEL E EL idxVar aTerm sTerm]
      [savInv E M aTerm sTerm twoQ] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  let Γ0 : List SigmaB0Form := [matPowForm EL M AL qTerm, savDefEL E EL idxVar aTerm sTerm]
  let P : TermPredForm :=
    { boundVar := idxVar + 10
      pred := savInv E M aTerm sTerm
      pred_maxVar := fun t => by
        have := savInv_maxVar_le E M aTerm sTerm t
        omega
      pred_shape := fun C s₁ s₂ t₁ t₂ hf ht =>
        savInv_shape E M aTerm sTerm (fun x hx => hf x (by omega)) ht }
  have hBase : V0ExtProof Γ0 [savInv E M aTerm sTerm .zero] := by
    let p0 := max b0 NumTerm.zero.maxVar + 1
    let Pp0 : BndParamPred b0 :=
      { atTerm := fun pt => .imp (.le twoQ (.add pt .zero)) (savScaleForall E M aTerm sTerm pt)
        shape := fun hf hpt => by
          have h2q := evalSub_term_of_le twoQ
            (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩,
              Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩⟩) hf
          exact sameArithShapeEnv_imp
            (fun ρ L hC => by
              have e1 := h2q ρ L hC; have e2 := hpt ρ L hC
              dsimp only [twoQ, qTerm, evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2])
            (savScaleForall_shape E M aTerm sTerm hf hpt) }
    dsimp only [savInv]
    refine bAllR_p p0 (by dsimp only [p0, NumTerm.maxVar]; omega) twoQ Pp0 (idxVar + 2)
      fun zp _ => v0ImpR _ _
        (v0ArithBot2 (.lt (.var zp) twoQ) (.le twoQ (.add (.var zp) .zero)) rfl rfl
          (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
          (by v0m) (by v0m))
  exact v0IndPred P Γ0 [] twoQ hBase fun z hz => by
    clear hz
    exact savInv_step E EL M idxVar z aTerm sTerm hidx

private abbrev savDefR (R M idxVar : Nat) (aTerm sTerm : NumTerm) : SigmaB0Form :=
  let AL := pathLenTerm aTerm sTerm
  .bAll idxVar AL (.iff (.mem (.var idxVar) R) (.mem (matPowIdx AL .one .zero (.var idxVar)) M))

private def savR_iff_cell (R M idxVar : Nat) (aTerm sTerm dTerm vTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [savDefR R M idxVar aTerm sTerm, .lt dTerm qTerm, .lt vTerm aTerm]
      [SigmaB0Form.iff (.mem (savIdx aTerm dTerm vTerm) R)
        (savCell M aTerm sTerm .one .zero .zero dTerm vTerm)] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let x := savIdx aTerm dTerm vTerm
  have hAL_le : AL.maxVar ≤ b0 := by
    dsimp only [AL, pathLenTerm, NumTerm.maxVar, b0]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩, Nat.le_max_left _ _⟩
  let Pr : BndParamPred b0 :=
    { atTerm := fun it => .iff (.mem it R) (.mem (matPowIdx AL .one .zero it) M)
      shape := fun hf hit => by
        have hAL1 := evalSub_term_of_le AL hAL_le hf
        exact sameArithShapeEnv_iff ⟨rfl, hit⟩
          ⟨rfl, fun ρ L hC => by
            have e1 := hAL1 ρ L hC; have e2 := hit ρ L hC
            dsimp only [AL, pathLenTerm, matPowIdx, evalSub, NumTerm.evalLen] at e1 e2 ⊢
            rw [e1, e2]⟩ }
  have hIdxEq : V0ExtProof []
      [.eq (matPowIdx AL .one .zero x)
        (matPowIdx AL .one (savIdx aTerm .zero .zero) x)] :=
    v0ArithTrue _ rfl fun _ _ => by simp [matPowIdx, savIdx, satArithAtom, NumTerm.evalLen]
  refine v0CutW (.lt x AL) (v0_pair_lt dTerm vTerm qTerm aTerm) (by v0m) ?_
  refine v0Cut0 _ hIdxEq ?_
  refine v0Cut1 (SigmaB0Form.iff (.mem (matPowIdx AL .one .zero x) M)
      (savCell M aTerm sTerm .one .zero .zero dTerm vTerm))
    (v0WL (v0MemIffEq _ _ M) (by v0m)) ?_
  have huse : V0ExtProof [savDefR R M idxVar aTerm sTerm, .lt x AL,
      .iff (.mem (matPowIdx AL .one .zero x) M)
        (savCell M aTerm sTerm .one .zero .zero dTerm vTerm)]
      [SigmaB0Form.iff (.mem x R) (savCell M aTerm sTerm .one .zero .zero dTerm vTerm)] :=
    bAllL_p idxVar hidx AL x Pr (v0Hyp (.lt x AL))
      (v0WL (v0IffTrans (.mem x R) (.mem (matPowIdx AL .one .zero x) M)
        (savCell M aTerm sTerm .one .zero .zero dTerm vTerm)) (by v0m))
  exact v0WL huse (by v0m)

private def savDeriveConnV0 (E EL M R idxVar : Nat) (aTerm sTerm : NumTerm)
    (hidx : max aTerm.maxVar sTerm.maxVar < idxVar) :
    let AL := pathLenTerm aTerm sTerm
    let qTerm := NumTerm.add sTerm .one
    V0ExtProof [savDefR R M idxVar aTerm sTerm, matPowForm EL M AL qTerm,
      savDefEL E EL idxVar aTerm sTerm]
      [connForm E R aTerm sTerm] := by
  let b0 := max aTerm.maxVar sTerm.maxVar
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let twoQ := NumTerm.add qTerm qTerm
  let dBrk := qTerm.maxVar + 1
  let cEx := idxVar + 2
  have hqPos : V0ExtProof [] [.lt .zero qTerm] :=
    v0ArithTrue (.lt .zero qTerm) rfl fun _ _ => by
      dsimp only [qTerm, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)
  have h1_lt_2q : V0ExtProof [] [.lt .one twoQ] :=
    v0ArithTrue (.lt .one twoQ) rfl fun _ _ => by
      dsimp only [twoQ, qTerm, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)
  have h2q_le : V0ExtProof [] [.le twoQ (.add .one twoQ)] :=
    v0ArithTrue (.le twoQ (.add .one twoQ)) rfl fun _ _ => by
      dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)
  let PdBrk : BndParamPred qTerm.maxVar :=
    { atTerm := fun dt =>
        .and (pow2PropForm dt) (.and (.le dt qTerm) (.lt qTerm (.add dt dt)))
      shape := fun hf hdt => by
        have hq := evalSub_term_of_le qTerm (Nat.le_refl _) hf
        exact ⟨sameArithShapeEnv_pow2 _ _ _ _ _ hdt,
          ⟨fun ρ L hC => by show evalSub _ ρ L _ ≤ evalSub _ ρ L _ ↔ _; rw [hdt ρ L hC, hq ρ L hC],
           fun ρ L hC => by
             have e1 := hq ρ L hC; have e2 := hdt ρ L hC
             dsimp only [qTerm, evalSub, NumTerm.evalLen] at e1 e2 ⊢; rw [e1, e2]⟩⟩ }
  let PcEx : BndParamPred b0 :=
    { atTerm := fun ct => .and (.le qTerm ct) (savLayerProp E M aTerm sTerm .one ct)
      shape := fun hf hct =>
        ⟨fun ρ L hC => by
           have e1 := evalSub_term_of_le qTerm
             (Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.zero_le _⟩) hf ρ L hC
           show evalSub _ ρ L qTerm ≤ evalSub _ ρ L _ ↔ evalSub _ ρ L qTerm ≤ evalSub _ ρ L _
           rw [e1, hct ρ L hC],
         savLayerProp_shape E M aTerm sTerm hf (fun _ _ _ => rfl) hct⟩ }
  refine v0CutW _ (savInv_at_twoQ E EL M idxVar aTerm sTerm hidx) (by v0m) ?_
  refine v0Cut0 _ hqPos (v0Cut0 _ h1_lt_2q (v0Cut0 _ h2q_le ?_))
  refine v0CutW _ (savInv_use E M aTerm sTerm twoQ .one) (by v0m) ?_
  refine v0CutW _ (v0_pow2_bracket qTerm) (by v0m) ?_
  have hGetC : V0ExtProof [.bEx dBrk (.add qTerm .one) (PdBrk.atTerm (.var dBrk)),
      savScaleForall E M aTerm sTerm .one] [.bEx cEx twoQ (PcEx.atTerm (.var cEx))] :=
    bExL_p dBrk (by dsimp only [dBrk]; omega) (.add qTerm .one) PdBrk (cEx + 2) fun zd _ =>
      v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
        (v0ArithOr (.le qTerm (.var zd)) (.lt (.var zd) qTerm) rfl rfl
          (fun ρ L => by
            dsimp only [satArithAtom, NumTerm.evalLen]
            by_cases h : qTerm.evalLen ρ L ≤ ρ zd
            · left; exact decide_eq_true h
            · right; exact decide_eq_true (by omega))
          (by
            have hlt2q : V0ExtProof [.le (.var zd) qTerm] [.lt (.var zd) twoQ] :=
              v0Arith1 (.le (.var zd) qTerm) (.lt (.var zd) twoQ) rfl rfl
                fun ρ L h1 => by
                  dsimp only [twoQ, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            have hmul1 : V0ExtProof [.le qTerm (.var zd)] [.le qTerm (.mul .one (.var zd))] :=
              v0Arith1 (.le qTerm (.var zd)) (.le qTerm (.mul .one (.var zd))) rfl rfl
                fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            have hmul2 : V0ExtProof [.lt (.var zd) twoQ] [.lt (.mul .one (.var zd)) twoQ] :=
              v0Arith1 (.lt (.var zd) twoQ) (.lt (.mul .one (.var zd)) twoQ) rfl rfl
                fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            refine v0CutW _ hlt2q (by v0m) (v0CutW _ hmul1 (by v0m) (v0CutW _ hmul2 (by v0m) ?_))
            refine v0CutW _ (savScaleForall_use E M aTerm sTerm .one (.var zd)) (by v0m) ?_
            exact bExR_p cEx (by dsimp only [cEx, b0]; omega) twoQ (.var zd) PcEx
              (v0Hyp (.lt (.var zd) twoQ)) (.andR _ _ (v0Hyp _) (v0Hyp _)))
          (by
            let zd2 := NumTerm.add (.var zd) (.var zd)
            have hlt2q : V0ExtProof [.lt (.var zd) qTerm] [.lt zd2 twoQ] :=
              v0Arith1 (.lt (.var zd) qTerm) (.lt zd2 twoQ) rfl rfl
                fun ρ L h1 => by dsimp only [zd2, twoQ, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            have hmul1 : V0ExtProof [.lt qTerm zd2] [.le qTerm (.mul .one zd2)] :=
              v0Arith1 (.lt qTerm zd2) (.le qTerm (.mul .one zd2)) rfl rfl
                fun ρ L h1 => by dsimp only [zd2, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            have hmul2 : V0ExtProof [.lt zd2 twoQ] [.lt (.mul .one zd2) twoQ] :=
              v0Arith1 (.lt zd2 twoQ) (.lt (.mul .one zd2) twoQ) rfl rfl
                fun ρ L h1 => by dsimp only [zd2, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
            refine v0CutW _ (v0_pow2_double (.var zd)) (by v0m) ?_
            refine v0CutW _ hlt2q (by v0m) (v0CutW _ hmul1 (by v0m) (v0CutW _ hmul2 (by v0m) ?_))
            refine v0CutW _ (savScaleForall_use E M aTerm sTerm .one zd2) (by v0m) ?_
            exact bExR_p cEx (by dsimp only [cEx, b0]; omega) twoQ zd2 PcEx
              (v0Hyp (.lt zd2 twoQ))
              (.andR _ _
                (v0Arith1 (.lt qTerm zd2) (.le qTerm zd2) rfl rfl
                  (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                  (by v0m) (by v0m))
                (v0Hyp _)))))))
  refine v0CutW _ hGetC (by v0m) ?_
  refine bExL_p cEx (by dsimp only [cEx, b0]; omega) twoQ PcEx (cEx + 4) fun zc _ => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  dsimp only [connForm]
  let d0 := b0 + 1; let v0 := d0 + 1; let u0 := v0 + 1
  refine .andR _ _ ?_ ?_
  · let Pv0 : BndParamPred b0 :=
      { atTerm := fun vt => .iff (.mem vt R) (.eq vt .zero)
        shape := fun _ hvt => sameArithShapeEnv_iff ⟨rfl, hvt⟩
          fun ρ L hC => by show evalSub _ ρ L _ = 0 ↔ evalSub _ ρ L _ = 0; rw [hvt ρ L hC] }
    refine bAllR_p v0 (by dsimp only [v0, d0]; omega) aTerm Pv0 (zc + 2) fun zv _ => ?_
    let x0 := savIdx aTerm .zero (.var zv)
    have haPos : V0ExtProof [.lt (.var zv) aTerm] [.lt .zero aTerm] :=
      v0Arith1 (.lt (.var zv) aTerm) (.lt .zero aTerm) rfl rfl
        fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
    have hMemR : V0ExtProof [] [SigmaB0Form.iff (.mem (.var zv) R) (.mem x0 R)] :=
      v0Cut0 (.eq (.var zv) x0)
        (v0ArithTrue (.eq (.var zv) x0) rfl fun _ _ => by simp [x0, satArithAtom, NumTerm.evalLen])
        (v0WL (v0MemIffEq _ _ R) (by v0m))
    have hEqSym : V0ExtProof [] [SigmaB0Form.iff (.eq .zero (.var zv)) (.eq (.var zv) .zero)] :=
      v0IffR _ _
        (v0Arith1 (.eq .zero (.var zv)) (.eq (.var zv) .zero) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (v0Arith1 (.eq (.var zv) .zero) (.eq .zero (.var zv)) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
    exact v0CutW _ haPos (by v0m) (v0Cut0 _ hMemR (v0Cut0 _ hEqSym
      (v0CutW _ (savR_iff_cell R M idxVar aTerm sTerm .zero (.var zv) hidx) (by v0m)
        (v0CutW _ (savProp2_use E M aTerm sTerm .one (.var zc) .zero .zero (.var zv)) (by v0m)
          (v0WL (buildV0ExtTT
            (v0EnvOf [.mem (.var zv) R, .mem x0 R,
              savCell M aTerm sTerm .one .zero .zero .zero (.var zv),
              .eq .zero (.var zv), .eq (.var zv) .zero]) 5
            [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2),
             .iff (.atom 2) (.atom 3), .iff (.atom 3) (.atom 4)]
            [.iff (.atom 0) (.atom 4)] rfl) (by v0m))))))
  · let mkStep (dt vt : NumTerm) : SigmaB0Form :=
      let u := max b0 (max dt.maxVar vt.maxVar) + 1
      .iff (.mem (.add (.mul (.add dt .one) aTerm) vt) R)
        (.or (.mem (.add (.mul dt aTerm) vt) R)
          (.bEx u aTerm
            (.and (.mem (.add (.mul dt aTerm) (.var u)) R)
              (.mem (.add (.mul (.var u) aTerm) vt) E))))
    have hStepShape : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {dt1 dt2 vt1 vt2 : NumTerm},
        (∀ x ≤ b0, ∀ ρ L, satArithList C ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
        (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L dt1 = evalSub s₂ ρ L dt2) →
        (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vt1 = evalSub s₂ ρ L vt2) →
        SameArithShapeEnv C s₁ s₂ (mkStep dt1 vt1) (mkStep dt2 vt2) := by
      intro C s₁ s₂ dt1 dt2 vt1 vt2 hf hdt hvt
      let u1 := max b0 (max dt1.maxVar vt1.maxVar) + 1
      let u2 := max b0 (max dt2.maxVar vt2.maxVar) + 1
      have ha := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf
      dsimp only [mkStep]
      refine sameArithShapeEnv_iff
        ⟨rfl, fun ρ L hC => by
          have e1 := hdt ρ L hC; have e2 := ha ρ L hC; have e3 := hvt ρ L hC
          dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩
        ⟨⟨rfl, fun ρ L hC => by
            have e1 := hdt ρ L hC; have e2 := ha ρ L hC; have e3 := hvt ρ L hC
            dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩,
         shape_bEx_fresh b0 u1 u2 (by dsimp only [u1]; omega) (by dsimp only [u2]; omega)
           aTerm aTerm _ _ hf ha fun su hf1 huy => by
             have ha1 := evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf1
             have hdt1 := evalSub_lift_upd u1 u2 su hdt (by dsimp only [u1]; omega)
               (by dsimp only [u2]; omega)
             have hvt1 := evalSub_lift_upd u1 u2 su hvt (by dsimp only [u1]; omega)
               (by dsimp only [u2]; omega)
             exact ⟨⟨rfl, fun ρ L hC => by
                 have e1 := hdt1 ρ L hC; have e2 := ha1 ρ L hC; have e3 := huy ρ L hC
                 dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩,
               ⟨rfl, fun ρ L hC => by
                 have e1 := huy ρ L hC; have e2 := ha1 ρ L hC; have e3 := hvt1 ρ L hC
                 dsimp only [evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩⟩⟩
    let Pd : BndParamPred b0 :=
      { atTerm := fun dt =>
          let vy := max b0 dt.maxVar + 1
          .bAll vy aTerm (mkStep dt (.var vy))
        shape := fun {_ _ _ dt1 dt2} hf hdt => by
          let vy1 := max b0 dt1.maxVar + 1; let vy2 := max b0 dt2.maxVar + 1
          exact shape_bAll_fresh b0 vy1 vy2 (by dsimp only [vy1]; omega) (by dsimp only [vy2]; omega)
            aTerm aTerm _ _ hf (evalSub_term_of_le aTerm (Nat.le_max_left _ _) hf)
            fun sy hf1 hvt => hStepShape hf1
              (evalSub_lift_upd vy1 vy2 sy hdt (by dsimp only [vy1]; omega) (by dsimp only [vy2]; omega))
              hvt }
    have hPd0 : Pd.atTerm (.var d0) =
        .bAll v0 aTerm
          (.iff (.mem (.add (.mul (.add (.var d0) .one) aTerm) (.var v0)) R)
            (.or (.mem (.add (.mul (.var d0) aTerm) (.var v0)) R)
              (.bEx u0 aTerm
                (.and (.mem (.add (.mul (.var d0) aTerm) (.var u0)) R)
                  (.mem (.add (.mul (.var u0) aTerm) (.var v0)) E))))) := by
      have hv_eq : max b0 (NumTerm.var d0).maxVar + 1 = v0 := by
        dsimp only [v0, d0, NumTerm.maxVar]; omega
      have hu_eq : max b0 (max (NumTerm.var d0).maxVar (NumTerm.var v0).maxVar) + 1 = u0 := by
        dsimp only [u0, v0, d0, NumTerm.maxVar]; omega
      dsimp only [Pd, mkStep]; rw [hv_eq, hu_eq]
    rw [← hPd0]
    refine bAllR_p d0 (by dsimp only [d0]; omega) sTerm Pd (zc + 2) fun zd _ => ?_
    let v1 := max b0 (NumTerm.var zd).maxVar + 1
    let Pv : BndParamPred (max b0 zd) :=
      { atTerm := fun vt => mkStep (.var zd) vt
        shape := fun hf hvt => hStepShape
          (fun x hx => hf x (Nat.le_trans hx (Nat.le_max_left _ _)))
          (evalSub_term_of_le (.var zd) (Nat.le_max_right _ _) hf) hvt }
    refine bAllR_p v1 (by dsimp only [v1, NumTerm.maxVar]; omega) aTerm Pv (zd + 2) fun zv _ => ?_
    let d1 := NumTerm.add (.var zd) .one
    let u1 := max b0 (max (NumTerm.var zd).maxVar (NumTerm.var zv).maxVar) + 1
    let bDV := max b0 (max zd zv)
    let Pu : BndParamPred bDV :=
      { atTerm := fun ut =>
          .and (.mem (savIdx aTerm (.var zd) ut) R) (.mem (savIdx aTerm ut (.var zv)) E)
        shape := fun hf hut => by
          have ha1 := evalSub_term_of_le aTerm
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hf
          have hzd1 := evalSub_term_of_le (.var zd)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hf
          have hzv1 := evalSub_term_of_le (.var zv)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hf
          exact ⟨⟨rfl, fun ρ L hC => by
              have e1 := hzd1 ρ L hC; have e2 := ha1 ρ L hC; have e3 := hut ρ L hC
              dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩,
            ⟨rfl, fun ρ L hC => by
              have e1 := hut ρ L hC; have e2 := ha1 ρ L hC; have e3 := hzv1 ρ L hC
              dsimp only [savIdx, evalSub, NumTerm.evalLen] at e1 e2 e3 ⊢; rw [e1, e2, e3]⟩⟩ }
    have haPos : V0ExtProof [.lt (.var zv) aTerm] [.lt .zero aTerm] :=
      v0Arith1 (.lt (.var zv) aTerm) (.lt .zero aTerm) rfl rfl
        fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
    have hzd_q : V0ExtProof [.lt (.var zd) sTerm] [.lt (.var zd) qTerm] :=
      v0Arith1 (.lt (.var zd) sTerm) (.lt (.var zd) qTerm) rfl rfl
        fun ρ L h1 => by dsimp only [qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
    have hd1_q : V0ExtProof [.lt (.var zd) sTerm] [.lt d1 qTerm] :=
      v0Arith1 (.lt (.var zd) sTerm) (.lt d1 qTerm) rfl rfl
        fun ρ L h1 => by dsimp only [d1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
    have h0_le : V0ExtProof [] [.le .zero (.var zd)] :=
      v0ArithTrue (.le .zero (.var zd)) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]
    have hd1_le_c : V0ExtProof [.lt (.var zd) sTerm, .le qTerm (.var zc)]
        [.le d1 (.add .zero (.var zc))] :=
      v0Arith2 (.lt (.var zd) sTerm) (.le qTerm (.var zc)) (.le d1 (.add .zero (.var zc)))
        rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [d1, qTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
    refine v0CutW _ haPos (by v0m) (v0CutW _ hzd_q (by v0m) (v0CutW _ hd1_q (by v0m) ?_))
    refine v0Cut0 _ h0_le (v0CutW _ hd1_le_c (by v0m) ?_)
    refine v0CutW _ (savR_iff_cell R M idxVar aTerm sTerm d1 (.var zv) hidx) (by v0m) ?_
    refine v0CutW _ (savR_iff_cell R M idxVar aTerm sTerm (.var zd) (.var zv) hidx) (by v0m) ?_
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 (savCell M aTerm sTerm .one .zero .zero d1 (.var zv))
        (v0IffMP (.mem (savIdx aTerm d1 (.var zv)) R)
          (savCell M aTerm sTerm .one .zero .zero d1 (.var zv)) (v0Hyp _) (v0Hyp _)) ?_
      exact savProp3_elimFwd E M aTerm sTerm .one (.var zc) .zero .zero (.var zd) (.var zv)
        (zv + 4) (by v0m) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _) (v0Hyp _)
        fun zw _ => by
          refine v0CutW _ (savR_iff_cell R M idxVar aTerm sTerm (.var zd) (.var zw) hidx)
            (by v0m) ?_
          refine v0Cut1 (.mem (savIdx aTerm (.var zd) (.var zw)) R)
            (v0IffMPR (.mem (savIdx aTerm (.var zd) (.var zw)) R)
              (savCell M aTerm sTerm .one .zero .zero (.var zd) (.var zw)) (v0Hyp _) (v0Hyp _)) ?_
          exact v0WL (Γ := savReflEdge E aTerm (.var zw) (.var zv) ::
              [.lt (.var zw) aTerm, .mem (savIdx aTerm (.var zd) (.var zw)) R])
            (.orL _ _
              (.orR₁ _ _ (v0Cut1 (.eq (savIdx aTerm (.var zd) (.var zw))
                  (savIdx aTerm (.var zd) (.var zv)))
                (v0Arith1 (.eq (.var zw) (.var zv))
                  (.eq (savIdx aTerm (.var zd) (.var zw)) (savIdx aTerm (.var zd) (.var zv)))
                  rfl rfl fun ρ L h1 => by
                    dsimp only [savIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
                (v0WL (v0MemEq _ _ R) (by v0m))))
              (.orR₂ _ _ (bExR_p u1 (by dsimp only [u1, bDV, NumTerm.maxVar]; omega)
                aTerm (.var zw) Pu (v0Hyp (.lt (.var zw) aTerm))
                (.andR _ _ (v0Hyp _) (v0Hyp _)))))
            (by v0m)
    · refine .orL _ _ ?_ ?_
      · refine v0Cut1 (savCell M aTerm sTerm .one .zero .zero (.var zd) (.var zv))
          (v0IffMP (.mem (savIdx aTerm (.var zd) (.var zv)) R)
            (savCell M aTerm sTerm .one .zero .zero (.var zd) (.var zv)) (v0Hyp _) (v0Hyp _)) ?_
        have hReflZv : V0ExtProof [] [savReflEdge E aTerm (.var zv) (.var zv)] :=
          .orR₁ _ _ (v0ArithTrue (.eq (.var zv) (.var zv)) rfl fun _ _ => by
            simp [satArithAtom, NumTerm.evalLen])
        refine v0Cut0 _ hReflZv ?_
        refine v0CutW _ (savProp3_useBwd E M aTerm sTerm .one (.var zc)
            .zero .zero (.var zd) (.var zv) (.var zv)) (by v0m) ?_
        exact v0IffMPR (.mem (savIdx aTerm d1 (.var zv)) R)
          (savCell M aTerm sTerm .one .zero .zero d1 (.var zv)) (v0Hyp _) (v0Hyp _)
      · change V0ExtProof (.bEx u1 aTerm (Pu.atTerm (.var u1)) :: _) _
        refine bExL_p u1 (by dsimp only [u1, bDV, NumTerm.maxVar]; omega) aTerm Pu (zv + 4)
          fun zu _ => ?_
        refine v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0CutW _ (savR_iff_cell R M idxVar aTerm sTerm (.var zd) (.var zu) hidx)
          (by v0m) ?_
        refine v0Cut1 (savCell M aTerm sTerm .one .zero .zero (.var zd) (.var zu))
          (v0IffMP (.mem (savIdx aTerm (.var zd) (.var zu)) R)
            (savCell M aTerm sTerm .one .zero .zero (.var zd) (.var zu)) (v0Hyp _) (v0Hyp _)) ?_
        have hEdgeZu : V0ExtProof [.mem (savIdx aTerm (.var zu) (.var zv)) E]
            [savReflEdge E aTerm (.var zu) (.var zv)] :=
          .orR₂ _ _ (v0Hyp _)
        refine v0CutW _ hEdgeZu (by v0m) ?_
        refine v0CutW _ (savProp3_useBwd E M aTerm sTerm .one (.var zc)
            .zero .zero (.var zd) (.var zv) (.var zu)) (by v0m) ?_
        exact v0IffMPR (.mem (savIdx aTerm d1 (.var zv)) R)
          (savCell M aTerm sTerm .one .zero .zero d1 (.var zv)) (v0Hyp _) (v0Hyp _)

/-- **Syntactic Derivation of `CONN` inside `VNC²` (`vnc2_derives_conn`):**
Derives `∃ R ≤ (s + 1) * a, connForm E R a s` inside `VNC²` via Savitch repeated matrix squaring
(`MATPOW`) on the `(s + 1) * a`-vertex reflexive time-layered DAG of `E` with scale `s + 1`. -/
def vnc2_derives_conn (E R : Nat) (aTerm sTerm : NumTerm) (hER : E ≠ R)
    (hRa : aTerm.hasStrVar R = false) (hRs : sTerm.hasStrVar R = false) :
    VNC2Proof [] [] [.bExStr R (pathLenTerm aTerm sTerm) (connForm E R aTerm sTerm)] := by
  let bStr := max (max E R) (max (numTermMaxStrVar aTerm) (numTermMaxStrVar sTerm))
  let EL := bStr + 1; let M := EL + 1; let W := M + 1
  let AL := pathLenTerm aTerm sTerm
  let qTerm := NumTerm.add sTerm .one
  let mLen := matPowLenTerm AL qTerm
  let idxVar := max aTerm.maxVar sTerm.maxVar + 1
  have hEL_a : aTerm.hasStrVar EL = false := numTerm_hasStrVar_of_gt aTerm (by dsimp only [EL, bStr]; omega)
  have hEL_s : sTerm.hasStrVar EL = false := numTerm_hasStrVar_of_gt sTerm (by dsimp only [EL, bStr]; omega)
  have hM_a : aTerm.hasStrVar M = false := numTerm_hasStrVar_of_gt aTerm (by dsimp only [M, EL, bStr]; omega)
  have hM_s : sTerm.hasStrVar M = false := numTerm_hasStrVar_of_gt sTerm (by dsimp only [M, EL, bStr]; omega)
  have hW_a : aTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt aTerm (by dsimp only [W, M, EL, bStr]; omega)
  have hW_s : sTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt sTerm (by dsimp only [W, M, EL, bStr]; omega)
  have hAL_EL : (pathLenTerm aTerm sTerm).hasStrVar EL = false := by
    dsimp only [pathLenTerm, NumTerm.hasStrVar]; simp [hEL_a, hEL_s]
  have hAL_M : (pathLenTerm aTerm sTerm).hasStrVar M = false := by
    dsimp only [pathLenTerm, NumTerm.hasStrVar]; simp [hM_a, hM_s]
  have hAL_W : (pathLenTerm aTerm sTerm).hasStrVar W = false := by
    dsimp only [pathLenTerm, NumTerm.hasStrVar]; simp [hW_a, hW_s]
  have hq_M : qTerm.hasStrVar M = false := by dsimp only [qTerm, NumTerm.hasStrVar]; simp [hM_s]
  have hq_W : qTerm.hasStrVar W = false := by dsimp only [qTerm, NumTerm.hasStrVar]; simp [hW_s]
  have hMulAL_EL : (NumTerm.mul AL AL).hasStrVar EL = false := by
    dsimp only [AL, NumTerm.hasStrVar]; simp [hAL_EL]
  have hMulAL_M : (NumTerm.mul AL AL).hasStrVar M = false := by
    dsimp only [AL, NumTerm.hasStrVar]; simp [hAL_M]
  have hMulAL_W : (NumTerm.mul AL AL).hasStrVar W = false := by
    dsimp only [AL, NumTerm.hasStrVar]; simp [hAL_W]
  have hmLen_M : mLen.hasStrVar M = false := by
    dsimp only [mLen, AL, matPowLenTerm, NumTerm.hasStrVar]; simp [hAL_M, hq_M]
  have hmLen_W : mLen.hasStrVar W = false := by
    dsimp only [mLen, AL, matPowLenTerm, NumTerm.hasStrVar]; simp [hAL_W, hq_W]
  have hidx_mul : (NumTerm.mul AL AL).maxVar < idxVar := by
    dsimp only [idxVar, AL, pathLenTerm, NumTerm.maxVar]; omega
  have hidx_AL : AL.maxVar < idxVar := by
    dsimp only [idxVar, AL, pathLenTerm, NumTerm.maxVar]; omega
  refine cnCompCut EL (.mul AL AL) (savLayEdgePsi E aTerm sTerm (.var idxVar)) idxVar
    hidx_mul hMulAL_EL
    (savLayEdgePsi_hasStrVar E EL aTerm sTerm (.var idxVar) (by dsimp only [EL, bStr]; omega)
      hEL_a hEL_s rfl)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show R ≠ EL by dsimp only [EL, bStr]; omega, hAL_EL,
        connForm_hasStrVar E R EL aTerm sTerm (by dsimp only [EL, bStr]; omega)
          (by dsimp only [EL, bStr]; omega) hEL_a hEL_s]) ?_
  refine .cutSigmaB1 M M mLen (matPowForm EL M AL qTerm)
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨by dsimp only [M, EL]; omega, hMulAL_M⟩)
    hmLen_M
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      dsimp only [savDefEL, AL, SigmaB0Form.iff, SigmaB0Form.imp,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [hAL_M, show EL ≠ M by dsimp only [M]; omega,
        savLayEdgePsi_hasStrVar E M aTerm sTerm (.var idxVar)
          (by dsimp only [M, EL, bStr]; omega) hM_a hM_s rfl])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show R ≠ M by dsimp only [M, EL, bStr]; omega, hAL_M,
        connForm_hasStrVar E R M aTerm sTerm (by dsimp only [M, EL, bStr]; omega)
          (by dsimp only [M, EL, bStr]; omega) hM_a hM_s])
    (Or.inl rfl)
    (.matPowAx rfl EL M AL qTerm (by dsimp only [M]; omega) hAL_M hq_M) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCompCut W AL (.mem (matPowIdx AL .one .zero (.var idxVar)) M) idxVar
    hidx_AL hAL_W
    (by
      dsimp only [AL, matPowIdx, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [hAL_W, show M ≠ W by dsimp only [W]; omega])
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨by dsimp only [W]; omega, hmLen_W⟩
      · rcases List.mem_singleton.mp hp' with rfl
        exact ⟨by dsimp only [W, M]; omega, hMulAL_W⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact matPowForm_hasStrVar EL M W AL qTerm
          (by dsimp only [W, M]; omega) (by dsimp only [W]; omega) hAL_W hq_W
      · rcases List.mem_singleton.mp hγ' with rfl
        dsimp only [savDefEL, AL, SigmaB0Form.iff, SigmaB0Form.imp,
          SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [hAL_W, show EL ≠ W by dsimp only [W, M]; omega,
          savLayEdgePsi_hasStrVar E W aTerm sTerm (.var idxVar)
            (by dsimp only [W, M, EL, bStr]; omega) hW_a hW_s rfl])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show R ≠ W by dsimp only [W, M, EL, bStr]; omega, hAL_W,
        connForm_hasStrVar E R W aTerm sTerm (by dsimp only [W, M, EL, bStr]; omega)
          (by dsimp only [W, M, EL, bStr]; omega) hW_a hW_s]) ?_
  refine .exStrRename R W AL (connForm E R aTerm sTerm) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_connForm E R W aTerm sTerm (Ne.symm hER) hRa hRs]
  exact cnV0ExtSingle (savDeriveConnV0 E EL M W idxVar aTerm sTerm (by dsimp only [idxVar]; omega))

/-- **Syntactic Inclusion `VNL ⊆ VNC²`:** translates every `VNLProof` into a `VNC2Proof` by
replacing each `connAx` axiom instance with `vnc2_derives_conn`. -/
def vnl_sub_vnc2 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    VNLProof L Γ Δ → VNC2Proof L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (vnl_sub_vnc2 π)
  | .weakL φ π => .weakL φ (vnl_sub_vnc2 π)
  | .weakR δ π => .weakR δ (vnl_sub_vnc2 π)
  | .contrL φ π => .contrL φ (vnl_sub_vnc2 π)
  | .contrR δ π => .contrR δ (vnl_sub_vnc2 π)
  | .exchL φ ψ π => .exchL φ ψ (vnl_sub_vnc2 π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vnl_sub_vnc2 π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vnl_sub_vnc2 π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (vnl_sub_vnc2 π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vnl_sub_vnc2 p1) (vnl_sub_vnc2 p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ (vnl_sub_vnc2 p1) (vnl_sub_vnc2 p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx hT .. => by cases hT
  | .pathAx hT .. => by cases hT
  | .connAx _ E Y aTerm sTerm hYE hYa hYs =>
      cnLiftSingleton _ _ _ (vnc2_derives_conn E Y aTerm sTerm (Ne.symm hYE) hYa hYs)
  | .matPowAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

end PNP.VLVNLSecondOrder
