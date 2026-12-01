/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LiTzameretWangCertVerify
import PNP.LiTzameretWangEABP

/-!
# Li–Tzameret–Wang Non-Commutative Formula to Homogeneous EABP Bridge (`𝔽₂`)

Constructs the polynomial-size boolean circuit witness state and core extended-Frege (`EF`)
linearization bridges connecting a non-commutative formula `F : NCFormula (ZMod 2) n` to
`ltwEABP F` and its homogeneous slices `ltwToHomogSlice F k`:
1. **`circNCFormula`** constructs a transparent Boolean wire circuit (`Const0`, `Const1`, `And`,
   `Xor`, with `.neg f` sharing `f`'s wire since `-1 = 1` in `ZMod 2`) of size `≤ F.size`.
2. **`CircLayerState` & `circLayerState`** computes ONCE the shared `V`-layer state trajectory `s_k`
   (`k ≤ V = ltwVerts F`), slice accept dot products, vertex sums `sigma`/`sigmaPlus`, inverse-series
   transformed vector `z = sigma · C₀`, epsilon/linear `WireGrid`s (`gmEps`, `gmEpsDiff`, `zSingle`,
   `mvSigmaLin`, `gmLinC0`, `gmLinBasis`, `gridPlus`, `colUnscaled`, `gridLin`, `linDot`, `accSum`,
   `accGrid`) in `O((n + 1) * V³)` gates (`cLayerStateGates_poly_le`).
3. **`efAllLayersZeroLoop`, `efLineA`, `efTailShift`, & `efLineB`** prove inside `EF` (`WireCtx`)
   layer-`V` vanishing (`s_V[v] ↔ w0`), `z[v] ↔ sigma[v] ⊕ gmEpsDiff[v]`, tail-shifted
   `sigma[v] ↔ s₀[v] ⊕ sigmaPlus[v]`, and `sigmaPlus[v] ↔ linDot[v]` with explicit polynomial
   step and symbol bounds, supplying the algebraic bridge for formula zero verification.
-/

namespace PNP.LiTzameretWang

section EABPBridge

open Classical
open scoped BigOperators
open PNP.BoundedDepthFregeAndInterpolation
open PNP.PigeonholeTreeResolution
open PNP.ExtendedFregeTFNPWitnessing
open PNP.ExtendedResAndPR
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.ProofComplexityGenerators

/-! ## Section 1: Uniform `EqvRes` Wire and Formula Algebra Wrappers -/

/- Single-schema `stepDelta` equality helper. -/
/- Formula size ≤ 41 helpers so `Type`-returning `def`s avoid inline `simp`. -/
private lemma varAt_sz {N : Nat} (w : Nat) : (@varAt N w).formSize ≤ 41 := by simp
private lemma bot_sz {N : Nat} : (FregeFormula.falsum (n := N)).formSize ≤ 41 := by simp
private lemma efXor_sz {N : Nat} (a b : Nat) :
    (efXor (@varAt N a) (@varAt N b)).formSize ≤ 41 := by
  simp [efXor, FregeFormula.neg, FregeFormula.formSize]
private lemma efAnd_sz {N : Nat} (a b : Nat) :
    (efAnd (@varAt N a) (@varAt N b)).formSize ≤ 41 := by
  simp [efAnd, FregeFormula.neg, FregeFormula.formSize]
private lemma efAndBot_sz {N : Nat} (a : Nat) :
    (efAnd (@varAt N a) (.falsum : FregeFormula N)).formSize ≤ 41 := by
  simp [efAnd, FregeFormula.formSize]
private lemma efAndBotL_sz {N : Nat} (b : Nat) :
    (efAnd (.falsum : FregeFormula N) (@varAt N b)).formSize ≤ 41 := by
  simp [efAnd, FregeFormula.formSize]

private lemma cSchema_le_cLtw {k s : Nat} (hk : k ≤ 9) (hs : s ≤ k * cSchemaStep) :
    s ≤ cLtwStep :=
  le_trans hs (le_trans (Nat.mul_le_mul_right cSchemaStep hk)
    (le_trans (by dsimp only [cRuleStep]; omega : 9 * cSchemaStep ≤ cRuleStep) cRuleStep_le_cLtw))

private lemma cWire_le_cLtw {k s : Nat} (hk : k ≤ 9) (hs : s ≤ k * cWireSym) :
    s ≤ cLtwSymM 41 :=
  le_trans hs (le_trans (Nat.mul_le_mul_right cWireSym hk)
    (le_trans (by dsimp only [cRuleSym]; omega : 9 * cWireSym ≤ cRuleSym) cRuleSym_le_cLtw))

private lemma cSchema_le_two_cLtw {k s : Nat} (hk : k ≤ 18) (hs : s ≤ k * cSchemaStep) :
    s ≤ 2 * cLtwStep := by
  have h9 := cSchema_le_cLtw (k := 9) (s := 9 * cSchemaStep) le_rfl le_rfl
  have h18 : k * cSchemaStep ≤ 18 * cSchemaStep := Nat.mul_le_mul_right _ hk
  omega

private lemma cWire_le_two_cLtw {k s : Nat} (hk : k ≤ 18) (hs : s ≤ k * cWireSym) :
    s ≤ 2 * cLtwSymM 41 := by
  have h9 := cWire_le_cLtw (k := 9) (s := 9 * cWireSym) le_rfl le_rfl
  have h18 : k * cWireSym ≤ 18 * cWireSym := Nat.mul_le_mul_right _ hk
  omega

private lemma efFormXorSelf_deltas' {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    (efFormXorSelf ctx φ hφ).stepDelta = cSchemaStep ∧
      (efFormXorSelf ctx φ hφ).symDelta = cWireSym := by
  dsimp only [efFormXorSelf, efWireApply0, efWireApply0M, WirePushed.weaken, cWireSym]
  exact ⟨rfl, rfl⟩

private lemma efFormAndZeroRight_deltas' {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    (efFormAndZeroRight ctx φ hφ).stepDelta = cSchemaStep ∧
      (efFormAndZeroRight ctx φ hφ).symDelta = cWireSym := by
  dsimp only [efFormAndZeroRight, efWireApply0, efWireApply0M, WirePushed.weaken, cWireSym]
  exact ⟨rfl, rfl⟩

private lemma efFormAndZeroLeft_deltas' {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (hφ : φ.formSize ≤ 41) :
    (efFormAndZeroLeft ctx φ hφ).stepDelta = cSchemaStep ∧
      (efFormAndZeroLeft ctx φ hφ).symDelta = cWireSym := by
  dsimp only [efFormAndZeroLeft, efWireApply0, efWireApply0M, WirePushed.weaken, cWireSym]
  exact ⟨rfl, rfl⟩

private lemma efFormXorCongr_deltas' {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ₁ ψ₁ φ₂ ψ₂ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ₁ φ₂)) (h2 : ctx.b.HasLine i2 (efIff ψ₁ ψ₂))
    (hφ₁ : φ₁.formSize ≤ 41) (hψ₁ : ψ₁.formSize ≤ 41)
    (hφ₂ : φ₂.formSize ≤ 41) (hψ₂ : ψ₂.formSize ≤ 41) :
    (efFormXorCongr ctx h1 h2 hφ₁ hψ₁ hφ₂ hψ₂).stepDelta = cSchemaStep ∧
      (efFormXorCongr ctx h1 h2 hφ₁ hψ₁ hφ₂ hψ₂).symDelta = cWireSym := by
  dsimp only [efFormXorCongr, efWireApply2, efWireApply2M, WirePushed.weaken, cWireSym]
  exact ⟨rfl, rfl⟩

/-- `efWireXorZeroLeft` lifted to `EqvRes`. -/
noncomputable def efWireXorZeroLeft_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.xor w0 a)) :
    EqvRes ctx (efIff (varAt w) (varAt a)) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efWireXorZeroLeft ctx gw0 gw)
    (le_trans (by dsimp only [efWireXorZeroLeft]; simp) cRuleStep_le_cLtw)
    (le_trans (by dsimp only [efWireXorZeroLeft]; simp) cRuleSym_le_cLtw)

/-- `efWireXorZeroRight` lifted to `EqvRes`. -/
noncomputable def efWireXorZeroRight_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.xor a w0)) :
    EqvRes ctx (efIff (varAt w) (varAt a)) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efWireXorZeroRight ctx gw0 gw)
    (le_trans (by dsimp only [efWireXorZeroRight]; simp) cRuleStep_le_cLtw)
    (le_trans (by dsimp only [efWireXorZeroRight]; simp) cRuleSym_le_cLtw)

/-- `efWireAndOneRight` lifted to `EqvRes`. -/
noncomputable def efWireAndOneRight_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 w a : Nat}
    (gw1 : IsGateAt c w1 .const1) (gw : IsGateAt c w (.and a w1)) :
    EqvRes ctx (efIff (varAt w) (varAt a)) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efWireAndOneRight ctx gw1 gw)
    (le_trans (by dsimp only [efWireAndOneRight]; simp) cRuleStep_le_cLtw)
    (le_trans (by dsimp only [efWireAndOneRight]; simp) cRuleSym_le_cLtw)

/-- `efWireAndOneLeft` lifted to `EqvRes`. -/
noncomputable def efWireAndOneLeft_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 w a : Nat}
    (gw1 : IsGateAt c w1 .const1) (gw : IsGateAt c w (.and w1 a)) :
    EqvRes ctx (efIff (varAt w) (varAt a)) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efWireAndOneLeft ctx gw1 gw)
    (le_trans (by dsimp only [efWireAndOneLeft]; simp) cRuleStep_le_cLtw)
    (le_trans (by dsimp only [efWireAndOneLeft]; simp) cRuleSym_le_cLtw)

/-- `efWireAndZeroRight` lifted to `EqvRes`. -/
noncomputable def efWireAndZeroRight_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.and a w0)) :
    EqvRes ctx (efIff (varAt w) (varAt w0)) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efWireAndZeroRight ctx gw0 gw)
    (le_trans (by dsimp only [efWireAndZeroRight]; simp) cRuleStep_le_cLtw)
    (le_trans (by dsimp only [efWireAndZeroRight]; simp) cRuleSym_le_cLtw)

/-- `efWireAndZeroLeft` lifted to `EqvRes`. -/
noncomputable def efWireAndZeroLeft_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.and w0 a)) :
    EqvRes ctx (efIff (varAt w) (varAt w0)) cLtwStep (cLtwSymM 41) :=
  EqvRes.ofWP (efWireAndZeroLeft ctx gw0 gw)
    (le_trans (by dsimp only [efWireAndZeroLeft]; simp) cRuleStep_le_cLtw)
    (le_trans (by dsimp only [efWireAndZeroLeft]; simp) cRuleSym_le_cLtw)

/- From `wXor = a ⊕ b` and `a ↔ b`, derive `wXor ↔ w0` (`1 * cLtwStep`). -/
private noncomputable def eqvXorSelfPairZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 wXor a b iAB : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c wXor (.xor a b))
    (hAB : ctx.b.HasLine iAB (efIff (varAt a) (varAt b))) :
    EqvRes ctx (efIff (varAt wXor) (varAt w0)) cLtwStep (cLtwSymM 41) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rRb := efWireRefl rUw.out b
  let rCg := efFormXorCongr rRb.out (rRb.preserve (rUw.preserve (rU0.preserve hAB)))
    rRb.hasTarget (varAt_sz a) (varAt_sz b) (varAt_sz b) (varAt_sz b)
  let rSelf := efFormXorSelf rCg.out (varAt b) (varAt_sz b)
  let rT1 := efFormIffTrans rSelf.out (rSelf.preserve (rCg.preserve (rRb.preserve rUw.hasTarget)))
    (rSelf.preserve rCg.hasTarget) (varAt_sz wXor) (efXor_sz a b) (efXor_sz b b)
  let rT2 := efFormIffTrans rT1.out rT1.hasTarget (rT1.preserve rSelf.hasTarget)
    (varAt_sz wXor) (efXor_sz b b) bot_sz
  let rRfBot := efFormIffRefl rT2.out .falsum bot_sz
  let rB := efWireBridge rRfBot.out (rRfBot.preserve rT2.hasTarget) rRfBot.hasTarget
    (rRfBot.preserve (rT2.preserve (rT1.preserve (rSelf.preserve (rCg.preserve
      (rRb.preserve (rUw.preserve rU0.hasTarget))))))) bot_sz bot_sz
  let rAll := rU0.bind (rUw.bind (rRb.bind (rCg.bind (rSelf.bind (rT1.bind (rT2.bind
    (rRfBot.bind rB)))))))
  EqvRes.ofWP rAll
    (cSchema_le_cLtw (k := 9) (by omega) (by
      have h1 : rU0.stepDelta = 0 := rfl
      have h2 : rUw.stepDelta = 0 := rfl
      have h3 : rRb.stepDelta = cSchemaStep := rfl
      have h4 : rCg.stepDelta = cSchemaStep := (efFormXorCongr_deltas' _ _ _ _ _ _ _).1
      have h5 : rSelf.stepDelta = cSchemaStep := (efFormXorSelf_deltas' _ _ _).1
      have h6 : rT1.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h7 : rT2.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h8 : rRfBot.stepDelta = cSchemaStep := rfl
      have h9 : rB.stepDelta = 3 * cSchemaStep := rfl
      dsimp only [rAll]; simp only [WirePushed.stepDelta_bind]
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega))
    (cWire_le_cLtw (k := 9) (by omega) (by
      have h1 : rU0.symDelta = 0 := rfl
      have h2 : rUw.symDelta = 0 := rfl
      have h3 : rRb.symDelta = cWireSym := rfl
      have h4 : rCg.symDelta = cWireSym := (efFormXorCongr_deltas' _ _ _ _ _ _ _).2
      have h5 : rSelf.symDelta = cWireSym := (efFormXorSelf_deltas' _ _ _).2
      have h6 : rT1.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h7 : rT2.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h8 : rRfBot.symDelta = cWireSym := rfl
      have h9 : rB.symDelta = 3 * cWireSym := rfl
      dsimp only [rAll]; simp only [WirePushed.symDelta_bind]
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega))

/-- Uniform bound `9 * cSchemaStep ≤ cLtwStep`. -/
theorem nine_cSchemaStep_le_cLtw : 9 * cSchemaStep ≤ cLtwStep :=
  cSchema_le_cLtw le_rfl le_rfl

/-- Uniform bound `9 * cWireSym ≤ cLtwSymM 41`. -/
theorem nine_cWireSym_le_cLtw : 9 * cWireSym ≤ cLtwSymM 41 :=
  cWire_le_cLtw le_rfl le_rfl

/-- From `wXor = a ⊕ b` and `b ↔ w0`, derive `wXor ↔ a` (`2 * cLtwStep`). -/
noncomputable def eqvXorRightZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 wXor a b iB : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c wXor (.xor a b))
    (hB : ctx.b.HasLine iB (efIff (varAt b) (varAt w0))) :
    EqvRes ctx (efIff (varAt wXor) (varAt a)) (2 * cLtwStep) (2 * cLtwSymM 41) :=
  let rUw := efUnfoldGate ctx gw
  let rRa := efWireRefl rUw.out a
  let rCg := efFormXorCongr rRa.out rRa.hasTarget (rRa.preserve (rUw.preserve hB))
    (varAt_sz a) (varAt_sz b) (varAt_sz a) (varAt_sz w0)
  let rT := efFormIffTrans rCg.out (rCg.preserve (rRa.preserve rUw.hasTarget))
    rCg.hasTarget (varAt_sz wXor) (efXor_sz a b) (efXor_sz a w0)
  let e1 := rUw.bind (rRa.bind (rCg.bind rT))
  let rCan := efWireCancelXorRightZero e1.out gw0 e1.hasTarget
  EqvRes.ofWP (e1.bind rCan)
    (by
      have h5 : rCan.stepDelta ≤ cLtwStep := by
        dsimp only [rCan, efWireCancelXorRightZero, WirePushed.cast, WirePushed.weaken]; exact le_rfl
      have h1 : rUw.stepDelta = 0 := rfl
      have h2 : rRa.stepDelta = cSchemaStep := rfl
      have h3 : rCg.stepDelta = cSchemaStep := (efFormXorCongr_deltas' _ _ _ _ _ _ _).1
      have h4 : rT.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have he1 : e1.stepDelta ≤ cLtwStep := cSchema_le_cLtw (k := 3) (by omega) (by
        dsimp only [e1]; simp only [WirePushed.stepDelta_bind]; rw [h1, h2, h3, h4]; omega)
      dsimp only [WirePushed.bind]; omega)
    (by
      have h5 : rCan.symDelta ≤ cLtwSymM 41 := le_trans (by
        dsimp only [rCan, efWireCancelXorRightZero, WirePushed.cast, WirePushed.weaken]
        exact le_rfl) (cLtwSymM_mono (by omega))
      have h1 : rUw.symDelta = 0 := rfl
      have h2 : rRa.symDelta = cWireSym := rfl
      have h3 : rCg.symDelta = cWireSym := (efFormXorCongr_deltas' _ _ _ _ _ _ _).2
      have h4 : rT.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have he1 : e1.symDelta ≤ cLtwSymM 41 := cWire_le_cLtw (k := 3) (by omega) (by
        dsimp only [e1]; simp only [WirePushed.symDelta_bind]; rw [h1, h2, h3, h4]; omega)
      dsimp only [WirePushed.bind]; omega)

/-- From `wXor = a ⊕ b` and `a ↔ w0`, derive `wXor ↔ b` (`2 * cLtwStep`). -/
noncomputable def eqvXorLeftZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 wXor a b iA : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c wXor (.xor a b))
    (hA : ctx.b.HasLine iA (efIff (varAt a) (varAt w0))) :
    EqvRes ctx (efIff (varAt wXor) (varAt b)) (2 * cLtwStep) (2 * cLtwSymM 41) :=
  let rUw := efUnfoldGate ctx gw
  let rRb := efWireRefl rUw.out b
  let rCg := efFormXorCongr rRb.out (rRb.preserve (rUw.preserve hA)) rRb.hasTarget
    (varAt_sz a) (varAt_sz b) (varAt_sz w0) (varAt_sz b)
  let rT := efFormIffTrans rCg.out (rCg.preserve (rRb.preserve rUw.hasTarget))
    rCg.hasTarget (varAt_sz wXor) (efXor_sz a b) (efXor_sz w0 b)
  let e1 := rUw.bind (rRb.bind (rCg.bind rT))
  let rCan := efWireCancelXorLeftZeroForm e1.out gw0 (varAt b) e1.hasTarget 41 (by decide) (varAt_sz b)
  EqvRes.ofWP (e1.bind rCan)
    (by
      have h5 : rCan.stepDelta ≤ cLtwStep := by
        dsimp only [rCan, efWireCancelXorLeftZeroForm, WirePushed.cast, WirePushed.weaken]; exact le_rfl
      have h1 : rUw.stepDelta = 0 := rfl
      have h2 : rRb.stepDelta = cSchemaStep := rfl
      have h3 : rCg.stepDelta = cSchemaStep := (efFormXorCongr_deltas' _ _ _ _ _ _ _).1
      have h4 : rT.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have he1 : e1.stepDelta ≤ cLtwStep := cSchema_le_cLtw (k := 3) (by omega) (by
        dsimp only [e1]; simp only [WirePushed.stepDelta_bind]; rw [h1, h2, h3, h4]; omega)
      dsimp only [WirePushed.bind]; omega)
    (by
      have h5 : rCan.symDelta ≤ cLtwSymM 41 := by
        dsimp only [rCan, efWireCancelXorLeftZeroForm, WirePushed.cast, WirePushed.weaken]; exact le_rfl
      have h1 : rUw.symDelta = 0 := rfl
      have h2 : rRb.symDelta = cWireSym := rfl
      have h3 : rCg.symDelta = cWireSym := (efFormXorCongr_deltas' _ _ _ _ _ _ _).2
      have h4 : rT.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have he1 : e1.symDelta ≤ cLtwSymM 41 := cWire_le_cLtw (k := 3) (by omega) (by
        dsimp only [e1]; simp only [WirePushed.symDelta_bind]; rw [h1, h2, h3, h4]; omega)
      dsimp only [WirePushed.bind]; omega)

/-- From `w = a ∧ b` and `b ↔ w0`, derive `w ↔ w0` (`1 * cLtwStep`). -/
noncomputable def eqvAndRightZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a b iB : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.and a b))
    (hB : ctx.b.HasLine iB (efIff (varAt b) (varAt w0))) :
    EqvRes ctx (efIff (varAt w) (varAt w0)) (2 * cLtwStep) (2 * cLtwSymM 41) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rRa := efWireRefl rUw.out a
  let rT0 := efFormIffTrans rRa.out (rRa.preserve (rUw.preserve (rU0.preserve hB)))
    (rRa.preserve (rUw.preserve rU0.hasTarget)) (varAt_sz b) (varAt_sz w0) bot_sz
  let rCg := efFormAndCongr rT0.out (rT0.preserve rRa.hasTarget) rT0.hasTarget
    (varAt_sz a) (varAt_sz b) (varAt_sz a) bot_sz
  let rAZ := efFormAndZeroRight rCg.out (varAt a) (varAt_sz a)
  let rT1 := efFormIffTrans rAZ.out
    (rAZ.preserve (rCg.preserve (rT0.preserve (rRa.preserve rUw.hasTarget))))
    (rAZ.preserve rCg.hasTarget) (varAt_sz w) (efAnd_sz a b) (efAndBot_sz a)
  let rT2 := efFormIffTrans rT1.out rT1.hasTarget (rT1.preserve rAZ.hasTarget)
    (varAt_sz w) (efAndBot_sz a) bot_sz
  let rRfBot := efFormIffRefl rT2.out .falsum bot_sz
  let rBr := efWireBridge rRfBot.out (rRfBot.preserve rT2.hasTarget) rRfBot.hasTarget
    (rRfBot.preserve (rT2.preserve (rT1.preserve (rAZ.preserve (rCg.preserve
      (rT0.preserve (rRa.preserve (rUw.preserve rU0.hasTarget)))))))) bot_sz bot_sz
  let rAll := rU0.bind (rUw.bind (rRa.bind (rT0.bind (rCg.bind (rAZ.bind
    (rT1.bind (rT2.bind (rRfBot.bind rBr))))))))
  EqvRes.ofWP rAll
    (cSchema_le_two_cLtw (k := 10) (by omega) (by
      have h1 : rU0.stepDelta = 0 := rfl
      have h2 : rUw.stepDelta = 0 := rfl
      have h3 : rRa.stepDelta = cSchemaStep := rfl
      have h4 : rT0.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h5 : rCg.stepDelta = cSchemaStep := (efFormAndCongr_deltas _ _ _ _ _ _ _).1
      have h6 : rAZ.stepDelta = cSchemaStep := (efFormAndZeroRight_deltas' _ _ _).1
      have h7 : rT1.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h8 : rT2.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h9 : rRfBot.stepDelta = cSchemaStep := rfl
      have h10 : rBr.stepDelta = 3 * cSchemaStep := rfl
      dsimp only [rAll]; simp only [WirePushed.stepDelta_bind]
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; omega))
    (cWire_le_two_cLtw (k := 10) (by omega) (by
      have h1 : rU0.symDelta = 0 := rfl
      have h2 : rUw.symDelta = 0 := rfl
      have h3 : rRa.symDelta = cWireSym := rfl
      have h4 : rT0.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h5 : rCg.symDelta = cWireSym := (efFormAndCongr_deltas _ _ _ _ _ _ _).2
      have h6 : rAZ.symDelta = cWireSym := (efFormAndZeroRight_deltas' _ _ _).2
      have h7 : rT1.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h8 : rT2.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h9 : rRfBot.symDelta = cWireSym := rfl
      have h10 : rBr.symDelta = 3 * cWireSym := rfl
      dsimp only [rAll]; simp only [WirePushed.symDelta_bind]
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; omega))

/-- From `w = a ∧ b` and `a ↔ w0`, derive `w ↔ w0` (`2 * cLtwStep`). -/
noncomputable def eqvAndLeftZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w a b iA : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.and a b))
    (hA : ctx.b.HasLine iA (efIff (varAt a) (varAt w0))) :
    EqvRes ctx (efIff (varAt w) (varAt w0)) (2 * cLtwStep) (2 * cLtwSymM 41) :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rRb := efWireRefl rUw.out b
  let rT0 := efFormIffTrans rRb.out (rRb.preserve (rUw.preserve (rU0.preserve hA)))
    (rRb.preserve (rUw.preserve rU0.hasTarget)) (varAt_sz a) (varAt_sz w0) bot_sz
  let rCg := efFormAndCongr rT0.out rT0.hasTarget (rT0.preserve rRb.hasTarget)
    (varAt_sz a) (varAt_sz b) bot_sz (varAt_sz b)
  let rAZ := efFormAndZeroLeft rCg.out (varAt b) (varAt_sz b)
  let rT1 := efFormIffTrans rAZ.out
    (rAZ.preserve (rCg.preserve (rT0.preserve (rRb.preserve rUw.hasTarget))))
    (rAZ.preserve rCg.hasTarget) (varAt_sz w) (efAnd_sz a b) (efAndBotL_sz b)
  let rT2 := efFormIffTrans rT1.out rT1.hasTarget (rT1.preserve rAZ.hasTarget)
    (varAt_sz w) (efAndBotL_sz b) bot_sz
  let rRfBot := efFormIffRefl rT2.out .falsum bot_sz
  let rBr := efWireBridge rRfBot.out (rRfBot.preserve rT2.hasTarget) rRfBot.hasTarget
    (rRfBot.preserve (rT2.preserve (rT1.preserve (rAZ.preserve (rCg.preserve
      (rT0.preserve (rRb.preserve (rUw.preserve rU0.hasTarget)))))))) bot_sz bot_sz
  let rAll := rU0.bind (rUw.bind (rRb.bind (rT0.bind (rCg.bind (rAZ.bind
    (rT1.bind (rT2.bind (rRfBot.bind rBr))))))))
  EqvRes.ofWP rAll
    (cSchema_le_two_cLtw (k := 10) (by omega) (by
      have h1 : rU0.stepDelta = 0 := rfl
      have h2 : rUw.stepDelta = 0 := rfl
      have h3 : rRb.stepDelta = cSchemaStep := rfl
      have h4 : rT0.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h5 : rCg.stepDelta = cSchemaStep := (efFormAndCongr_deltas _ _ _ _ _ _ _).1
      have h6 : rAZ.stepDelta = cSchemaStep := (efFormAndZeroLeft_deltas' _ _ _).1
      have h7 : rT1.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h8 : rT2.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h9 : rRfBot.stepDelta = cSchemaStep := rfl
      have h10 : rBr.stepDelta = 3 * cSchemaStep := rfl
      dsimp only [rAll]; simp only [WirePushed.stepDelta_bind]
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; omega))
    (cWire_le_two_cLtw (k := 10) (by omega) (by
      have h1 : rU0.symDelta = 0 := rfl
      have h2 : rUw.symDelta = 0 := rfl
      have h3 : rRb.symDelta = cWireSym := rfl
      have h4 : rT0.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h5 : rCg.symDelta = cWireSym := (efFormAndCongr_deltas _ _ _ _ _ _ _).2
      have h6 : rAZ.symDelta = cWireSym := (efFormAndZeroLeft_deltas' _ _ _).2
      have h7 : rT1.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h8 : rT2.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h9 : rRfBot.symDelta = cWireSym := rfl
      have h10 : rBr.symDelta = 3 * cWireSym := rfl
      dsimp only [rAll]; simp only [WirePushed.symDelta_bind]
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; omega))

/-- From `w = a ∧ b` and `a ↔ w1`, derive `w ↔ b` (`2 * cLtwStep`). -/
noncomputable def eqvAndLeftOne {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 w a b iA : Nat}
    (gw1 : IsGateAt c w1 .const1) (gw : IsGateAt c w (.and a b))
    (hA : ctx.b.HasLine iA (efIff (varAt a) (varAt w1))) :
    EqvRes ctx (efIff (varAt w) (varAt b)) (2 * cLtwStep) (2 * cLtwSymM 41) :=
  let rUw := efUnfoldGate ctx gw
  let rRb := efWireRefl rUw.out b
  let rCg := efFormAndCongr rRb.out (rRb.preserve (rUw.preserve hA)) rRb.hasTarget
    (varAt_sz a) (varAt_sz b) (varAt_sz w1) (varAt_sz b)
  let rT := efFormIffTrans rCg.out (rCg.preserve (rRb.preserve rUw.hasTarget))
    rCg.hasTarget (varAt_sz w) (efAnd_sz a b) (efAnd_sz w1 b)
  let rA1 := efFormAndConst1Left rT.out gw1 (varAt b) 41 (by decide) (varAt_sz b)
  let rT2 := efFormIffTrans rA1.out (rA1.preserve rT.hasTarget) rA1.hasTarget
    (varAt_sz w) (efAnd_sz w1 b) (varAt_sz b)
  let rAll := rUw.bind (rRb.bind (rCg.bind (rT.bind (rA1.bind rT2))))
  EqvRes.ofWP rAll
    (by
      have hA1 : rA1.stepDelta ≤ cLtwStep := (efFormAndConst1Left_bounds _ _ _ _ _ _).1
      have h1 : rUw.stepDelta = 0 := rfl
      have h2 : rRb.stepDelta = cSchemaStep := rfl
      have h3 : rCg.stepDelta = cSchemaStep := (efFormAndCongr_deltas _ _ _ _ _ _ _).1
      have h4 : rT.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h5 : rT2.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h4c := cSchema_le_cLtw (k := 4) (s := 4 * cSchemaStep) (by omega) le_rfl
      dsimp only [rAll]; simp only [WirePushed.stepDelta_bind]
      rw [h1, h2, h3, h4, h5]; omega)
    (by
      have hA1 : rA1.symDelta ≤ cLtwSymM 41 := (efFormAndConst1Left_bounds _ _ _ _ _ _).2
      have h1 : rUw.symDelta = 0 := rfl
      have h2 : rRb.symDelta = cWireSym := rfl
      have h3 : rCg.symDelta = cWireSym := (efFormAndCongr_deltas _ _ _ _ _ _ _).2
      have h4 : rT.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h5 : rT2.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h4c := cWire_le_cLtw (k := 4) (s := 4 * cWireSym) (by omega) le_rfl
      dsimp only [rAll]; simp only [WirePushed.symDelta_bind]
      rw [h1, h2, h3, h4, h5]; omega)

/-! ## Section 2: Transparent `NCFormula` Evaluation Circuits over `ZMod 2` -/

/-- Circuit realization predicate for `G : NCFormula (ZMod 2) n` at wire `w` inside `c`. Since
`-a = a` over `ZMod 2`, `.neg f` shares `f`'s wire directly. -/
def NCFormulaWireAt {N₀ n : Nat} (c : CircBuilder N₀) (w0 w1 : Nat) (xWires : Fin n → Nat) :
    NCFormula (ZMod 2) n → Nat → Prop
  | .const k, w => w = z2Wire w0 w1 k
  | .var i, w => w = xWires i
  | .neg f, w => NCFormulaWireAt c w0 w1 xWires f w
  | .mul f g, w =>
      ∃ wf wg, NCFormulaWireAt c w0 w1 xWires f wf ∧
        NCFormulaWireAt c w0 w1 xWires g wg ∧ IsGateAt c w (.and wf wg)
  | .add f g, w =>
      ∃ wf wg, NCFormulaWireAt c w0 w1 xWires f wf ∧
        NCFormulaWireAt c w0 w1 xWires g wg ∧ IsGateAt c w (.xor wf wg)

/-- Monotonicity of `NCFormulaWireAt` under `CircExtends`. -/
theorem NCFormulaWireAt.mono {N₀ n : Nat} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    {w0 w1 : Nat} {xWires : Fin n → Nat} :
    ∀ {G : NCFormula (ZMod 2) n} {w : Nat},
      NCFormulaWireAt c w0 w1 xWires G w → NCFormulaWireAt c' w0 w1 xWires G w
  | .const _, _, h => h
  | .var _, _, h => h
  | .neg f, _, h => NCFormulaWireAt.mono hc (G := f) h
  | .mul f g, _, ⟨wf, wg, hf, hg, hgate⟩ =>
      ⟨wf, wg, NCFormulaWireAt.mono hc (G := f) hf, NCFormulaWireAt.mono hc (G := g) hg, hgate.mono hc⟩
  | .add f g, _, ⟨wf, wg, hf, hg, hgate⟩ =>
      ⟨wf, wg, NCFormulaWireAt.mono hc (G := f) hf, NCFormulaWireAt.mono hc (G := g) hg, hgate.mono hc⟩

/-- Output bundle of `circNCFormula`, tracking `outWire`, `NCFormulaWireAt`, and gate bound. -/
structure CircNCFormulaRes {N₀ n : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (G : NCFormula (ZMod 2) n) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  outWire : Nat
  outLt : outWire < cOut.numWires
  wireAt : NCFormulaWireAt cOut w0 w1 xWires G outWire
  gatesBound : cOut.gates.length ≤ cInit.gates.length + G.size

private def circNCFormulaMulStep {N₀ n : Nat} (w0 w1 : Nat) (xWires : Fin n → Nat)
    {cInit : CircBuilder N₀} {f g : NCFormula (ZMod 2) n}
    (rf : CircNCFormulaRes cInit w0 w1 xWires f)
    (rg : CircNCFormulaRes rf.cOut w0 w1 xWires g) :
    CircNCFormulaRes cInit w0 w1 xWires (.mul f g) :=
  let st := circAnd rg.cOut rf.outWire rg.outWire (rg.ext.lt_numWires rf.outLt) rg.outLt
  have hext : CircExtends rg.cOut st.1 := CircBuilder.addGate_extends rg.cOut _ _
  have hg : IsGateAt st.1 st.2 (.and rf.outWire rg.outWire) := addGate_isGateAt rg.cOut _ _
  have hglen : st.1.gates.length = rg.cOut.gates.length + 1 := addGate_gate_count rg.cOut _ _
  { cOut := st.1
    ext := (rf.ext.trans rg.ext).trans hext
    outWire := st.2
    outLt := hg.lt
    wireAt := ⟨rf.outWire, rg.outWire,
      rf.wireAt.mono (rg.ext.trans hext), rg.wireAt.mono hext, hg⟩
    gatesBound := by
      have h1 := rf.gatesBound
      have h2 := rg.gatesBound
      simp only [NCFormula.size]
      omega }

private def circNCFormulaAddStep {N₀ n : Nat} (w0 w1 : Nat) (xWires : Fin n → Nat)
    {cInit : CircBuilder N₀} {f g : NCFormula (ZMod 2) n}
    (rf : CircNCFormulaRes cInit w0 w1 xWires f)
    (rg : CircNCFormulaRes rf.cOut w0 w1 xWires g) :
    CircNCFormulaRes cInit w0 w1 xWires (.add f g) :=
  let st := circXor rg.cOut rf.outWire rg.outWire (rg.ext.lt_numWires rf.outLt) rg.outLt
  have hext : CircExtends rg.cOut st.1 := CircBuilder.addGate_extends rg.cOut _ _
  have hg : IsGateAt st.1 st.2 (.xor rf.outWire rg.outWire) := addGate_isGateAt rg.cOut _ _
  have hglen : st.1.gates.length = rg.cOut.gates.length + 1 := addGate_gate_count rg.cOut _ _
  { cOut := st.1
    ext := (rf.ext.trans rg.ext).trans hext
    outWire := st.2
    outLt := hg.lt
    wireAt := ⟨rf.outWire, rg.outWire,
      rf.wireAt.mono (rg.ext.trans hext), rg.wireAt.mono hext, hg⟩
    gatesBound := by
      have h1 := rf.gatesBound
      have h2 := rg.gatesBound
      simp only [NCFormula.size]
      omega }

private def circNCFormulaAux {N₀ n : Nat} (w0 w1 : Nat) (xWires : Fin n → Nat)
    (G : NCFormula (ZMod 2) n) (cInit : CircBuilder N₀)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (hxW : ∀ i, xWires i < cInit.numWires) :
    CircNCFormulaRes cInit w0 w1 xWires G :=
  match G with
  | .const k =>
      { cOut := cInit
        ext := CircExtends.refl cInit
        outWire := z2Wire w0 w1 k
        outLt := z2Wire_lt hw0 hw1 k
        wireAt := rfl
        gatesBound := by simp [NCFormula.size] }
  | .var i =>
      { cOut := cInit
        ext := CircExtends.refl cInit
        outWire := xWires i
        outLt := hxW i
        wireAt := rfl
        gatesBound := by simp [NCFormula.size] }
  | .neg f =>
      let rf := circNCFormulaAux w0 w1 xWires f cInit hw0 hw1 hxW
      { cOut := rf.cOut
        ext := rf.ext
        outWire := rf.outWire
        outLt := rf.outLt
        wireAt := rf.wireAt
        gatesBound := by have := rf.gatesBound; simp only [NCFormula.size]; omega }
  | .mul f g =>
      let rf := circNCFormulaAux w0 w1 xWires f cInit hw0 hw1 hxW
      let rg := circNCFormulaAux w0 w1 xWires g rf.cOut
        (rf.ext.lt_numWires hw0) (rf.ext.lt_numWires hw1)
        (fun i => rf.ext.lt_numWires (hxW i))
      circNCFormulaMulStep w0 w1 xWires rf rg
  | .add f g =>
      let rf := circNCFormulaAux w0 w1 xWires f cInit hw0 hw1 hxW
      let rg := circNCFormulaAux w0 w1 xWires g rf.cOut
        (rf.ext.lt_numWires hw0) (rf.ext.lt_numWires hw1)
        (fun i => rf.ext.lt_numWires (hxW i))
      circNCFormulaAddStep w0 w1 xWires rf rg
termination_by G.size
decreasing_by all_goals (simp [NCFormula.size]; try omega)

/-- Compile `G : NCFormula (ZMod 2) n` into Boolean `Const/And/Xor` gates atop `cInit`. -/
def circNCFormula {N₀ n : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (G : NCFormula (ZMod 2) n) : CircNCFormulaRes cInit w0 w1 xWires G :=
  circNCFormulaAux w0 w1 xWires G cInit hw0 hw1 hxW

/-! ## Section 3: Shared Layer State `CircLayerState` and Polynomial Gate Bound -/

/-- Result bundle for pointwise XOR gates between two equal-length wire lists. -/
private structure PairXorRes {N₀ : Nat} (c : CircBuilder N₀) (xs ys : List Nat) where
  cOut : CircBuilder N₀
  xors : List Nat
  extendsC : CircExtends c cOut
  lenEq : xors.length = xs.length
  gatesOk : ∀ (j : Nat) (hj : j < xors.length),
    IsGateAt cOut (xors[j]'hj) (.xor (xs.getD j 0) (ys.getD j 0))
  xorsLt : ∀ w ∈ xors, w < cOut.numWires
  gatesBound : cOut.gates.length ≤ c.gates.length + xs.length

private def circPairXor {N₀ : Nat} (c : CircBuilder N₀) :
    (xs ys : List Nat) → xs.length = ys.length →
    (∀ w ∈ xs, w < c.numWires) → (∀ w ∈ ys, w < c.numWires) →
    PairXorRes c xs ys
  | [], [], _, _, _ =>
      { cOut := c
        xors := []
        extendsC := CircExtends.refl c
        lenEq := rfl
        gatesOk := fun _ hj => by simp at hj
        xorsLt := fun _ hw => by cases hw
        gatesBound := le_rfl }
  | x :: xs', y :: ys', hlen, hx, hy =>
      let hlen' : xs'.length = ys'.length := by simp at hlen; omega
      let rTail := circPairXor c xs' ys' hlen'
        (fun w hw => hx w (List.mem_cons_of_mem _ hw))
        (fun w hw => hy w (List.mem_cons_of_mem _ hw))
      let hx0 : x < rTail.cOut.numWires := rTail.extendsC.lt_numWires (hx x List.mem_cons_self)
      let hy0 : y < rTail.cOut.numWires := rTail.extendsC.lt_numWires (hy y List.mem_cons_self)
      let step := circXor rTail.cOut x y hx0 hy0
      let hext : CircExtends rTail.cOut step.1 := CircBuilder.addGate_extends rTail.cOut _ _
      let hg : IsGateAt step.1 step.2 (.xor x y) := addGate_isGateAt rTail.cOut _ _
      let hgc : step.1.gates.length = rTail.cOut.gates.length + 1 := addGate_gate_count rTail.cOut _ _
      { cOut := step.1
        xors := step.2 :: rTail.xors
        extendsC := rTail.extendsC.trans hext
        lenEq := by simp [rTail.lenEq]
        gatesOk := fun j hj => by
          rcases j with _ | j
          · simpa using hg
          · have hj' : j < rTail.xors.length := by simpa using hj
            exact (rTail.gatesOk j hj').mono hext
        xorsLt := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact hg.lt
          · exact hext.lt_numWires (rTail.xorsLt w hmem)
        gatesBound := by
          have := rTail.gatesBound
          simp only [List.length_cons] at hgc ⊢
          omega }
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

/- Slice output dot-products loop (`k < m ≤ V`). -/
private structure SliceDotsLoopRes {N₀ V : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (s : Fin V → Fin V → Nat) (acceptVec : Fin V → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  dots : ∀ k : Fin V, k.val < m →
    DotVecAt cOut w0 (finList (s k)) (finList fun v => z2Wire w0 w1 (acceptVec v))
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (3 * V + 1)

private def circSliceDotsLoop {N₀ V : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (s : Fin V → Fin V → Nat) (hs : ∀ k v, s k v < cInit.numWires)
    (acceptVec : Fin V → ZMod 2) :
    ∀ (m : Nat), m ≤ V → SliceDotsLoopRes cInit w0 w1 s acceptVec m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        dots := fun _ hk => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circSliceDotsLoop cInit w0 w1 hw0 hw1 s hs acceptVec k (Nat.le_of_succ_le hm)
      let kk : Fin V := ⟨k, hm⟩
      let d := circDotVec ih.cOut w0 (ih.ext.lt_numWires hw0)
        (finList (s kk)) (finList fun v => z2Wire w0 w1 (acceptVec v))
        (by simp)
        (finList_mem_lt _ fun v => ih.ext.lt_numWires (hs kk v))
        (finList_mem_lt _ fun v => ih.ext.lt_numWires (z2Wire_lt hw0 hw1 _))
      { cOut := d.cOut
        ext := ih.ext.trans d.extendsC
        dots := fun u hu => by
          by_cases huk : u = kk
          · subst huk; exact d.toAt
          · have hne : u.val ≠ k := fun h => huk (Fin.ext h)
            exact (ih.dots u (by omega)).mono d.extendsC
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := d.gatesBound
          simp only [finList_length] at h2
          rw [Nat.succ_mul]; omega }

/- Array of `WireSum`s built over `[vec r v | r < R]` for each `v < m ≤ C`. -/
private structure WireSumArrayLoopRes {N₀ R C : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (vec : Fin C → Fin R → Nat) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  sums : ∀ v : Fin C, v.val < m → WireSum
  valid : ∀ v hv, (sums v hv).Valid cOut w0
  elemsEq : ∀ v hv, (sums v hv).elems = finList (vec v)
  outLt : ∀ v hv, (sums v hv).out < cOut.numWires
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * R

private def circWireSumArrayLoop {N₀ R C : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (hw0 : w0 < cInit.numWires) (vec : Fin C → Fin R → Nat)
    (hvec : ∀ v r, vec v r < cInit.numWires) :
    ∀ (m : Nat), m ≤ C → WireSumArrayLoopRes cInit w0 vec m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        sums := fun _ hv => by omega
        valid := fun _ hv => by omega
        elemsEq := fun _ hv => by omega
        outLt := fun _ hv => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circWireSumArrayLoop cInit w0 hw0 vec hvec k (Nat.le_of_succ_le hm)
      let kv : Fin C := ⟨k, hm⟩
      let sr := circSumList ih.cOut w0 (ih.ext.lt_numWires hw0) (finList (vec kv))
        (finList_mem_lt _ fun r => ih.ext.lt_numWires (hvec kv r))
      { cOut := sr.1.1
        ext := ih.ext.trans sr.2.1
        sums := fun v hv => if hvk : v.val = k then sr.1.2 else ih.sums v (by omega)
        valid := fun v hv => by
          by_cases hvk : v.val = k
          · simp only [hvk, ↓reduceDIte]; exact sr.2.2.1
          · simp only [hvk, ↓reduceDIte]; exact WireSum.mono sr.2.1 (ih.valid v (by omega))
        elemsEq := fun v hv => by
          by_cases hvk : v.val = k
          · simp only [hvk, ↓reduceDIte]
            have heq : v = kv := Fin.ext hvk
            rw [heq]; exact sr.2.2.2.1
          · simp only [hvk, ↓reduceDIte]; exact ih.elemsEq v (by omega)
        outLt := fun v hv => by
          by_cases hvk : v.val = k
          · simp only [hvk, ↓reduceDIte]; exact sr.2.2.2.2.1
          · simp only [hvk, ↓reduceDIte]; exact sr.2.1.lt_numWires (ih.outLt v (by omega))
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := sr.2.2.2.2.2
          simp only [finList_length] at h2
          rw [Nat.succ_mul]; omega }

/-- Bundle holding a `Z2MatVecRes` together with a `Z2GridMulRes` over `cOut`. -/
structure GmEntry {N₀ R C : Nat} (w0 w1 : Nat) (a : Fin R → Nat)
    (X : Fin R → Fin C → ZMod 2) (y : Fin C → ZMod 2) (z : Fin C → Nat)
    (cOut : CircBuilder N₀) where
  cMV : CircBuilder N₀
  mv : Z2MatVecRes cMV w0 w1 a X
  mvColOut : ∀ u : Fin C, (mv.cols u).sum.out = z u
  gm : Z2GridMulRes cMV w0 w1 mv y
  ext : CircExtends gm.cOut cOut

/-- Monotonicity of `GmEntry` along `CircExtends`. -/
def GmEntry.mono {N₀ R C : Nat} {w0 w1 : Nat} {a : Fin R → Nat}
    {X : Fin R → Fin C → ZMod 2} {y : Fin C → ZMod 2} {z : Fin C → Nat}
    {c c' : CircBuilder N₀} (hc : CircExtends c c') (e : GmEntry w0 w1 a X y z c) :
    GmEntry w0 w1 a X y z c' :=
  ⟨e.cMV, e.mv, e.mvColOut, e.gm, e.ext.trans hc⟩

/- Loop building `C` `Z2GridMulRes` entries over columns of `Y : Fin C → Fin D → ZMod 2`. -/
private structure GmVecLoopRes {N₀ R C K : Nat} (cBase : CircBuilder N₀) (w0 w1 : Nat)
    (a : Fin R → Nat) (X : Fin R → Fin C → ZMod 2) (z : Fin C → Nat)
    (ys : Fin K → Fin C → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cBase cOut
  entries : ∀ j : Fin K, j.val < m → GmEntry w0 w1 a X (ys j) z cOut
  gatesBound : cOut.gates.length ≤ cBase.gates.length + m * (C * (4 * R + 5) + 3 * R + 2)

private def circGmVecLoop {N₀ R C K : Nat} {cInit : CircBuilder N₀} (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    (mv : Z2MatVecRes cInit w0 w1 a X) (ys : Fin K → Fin C → ZMod 2) :
    ∀ (m : Nat), m ≤ K →
      GmVecLoopRes mv.cOut w0 w1 a X (fun u => (mv.cols u).sum.out) ys m
  | 0, _ =>
      { cOut := mv.cOut
        ext := CircExtends.refl _
        entries := fun _ hj => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circGmVecLoop w0 w1 hw0 hw1 mv ys k (Nat.le_of_succ_le hm)
      let jk : Fin K := ⟨k, hm⟩
      let mvL := mv.liftTo ih.cOut ih.ext
      let hw0' : w0 < ih.cOut.numWires := ih.ext.lt_numWires (mv.ext.lt_numWires hw0)
      let hw1' : w1 < ih.cOut.numWires := ih.ext.lt_numWires (mv.ext.lt_numWires hw1)
      let gm := circZ2GridMul ih.cOut w0 w1 hw0' hw1' mvL (ys jk)
      { cOut := gm.cOut
        ext := ih.ext.trans gm.ext
        entries := fun j hj => by
          by_cases hjk : j = jk
          · subst hjk
            exact ⟨ih.cOut, mvL, fun _ => rfl, gm, CircExtends.refl _⟩
          · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
            exact (ih.entries j (by omega)).mono gm.ext
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := gm.gatesBound
          have hmv : mvL.cOut = ih.cOut := rfl
          rw [hmv] at h2
          rw [Nat.succ_mul]; omega }

/- Loop building `K` dot products `DotVecAt` of length `R` (`vec` with `Y : Fin K → Fin R → ZMod 2`). -/
private structure DotsZ2LoopRes {N₀ R K : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (a : Fin R → Nat) (Y : Fin K → Fin R → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  dots : ∀ j : Fin K, j.val < m →
    DotVecAt cOut w0 (finList a) (finList fun r => z2Wire w0 w1 (Y j r))
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (3 * R + 1)

private def circDotsZ2Loop {N₀ R K : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (a : Fin R → Nat) (ha : ∀ r, a r < cInit.numWires) (Y : Fin K → Fin R → ZMod 2) :
    ∀ (m : Nat), m ≤ K → DotsZ2LoopRes cInit w0 w1 a Y m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        dots := fun _ hj => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circDotsZ2Loop cInit w0 w1 hw0 hw1 a ha Y k (Nat.le_of_succ_le hm)
      let jk : Fin K := ⟨k, hm⟩
      let d := circDotVec ih.cOut w0 (ih.ext.lt_numWires hw0)
        (finList a) (finList fun r => z2Wire w0 w1 (Y jk r))
        (by simp)
        (finList_mem_lt _ fun r => ih.ext.lt_numWires (ha r))
        (finList_mem_lt _ fun r => ih.ext.lt_numWires (z2Wire_lt hw0 hw1 _))
      { cOut := d.cOut
        ext := ih.ext.trans d.extendsC
        dots := fun j hj => by
          by_cases hjk : j = jk
          · subst hjk; exact d.toAt
          · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
            exact (ih.dots j (by omega)).mono d.extendsC
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := d.gatesBound
          simp only [finList_length] at h2
          rw [Nat.succ_mul]; omega }

/- Loop building `zSingle[v]` = `circPairXor` + `circSumList` for each `v < m ≤ V`. -/
private structure ZSingleLoopRes {N₀ V : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (p1 p2 : Fin V → List Nat) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  xors : ∀ v : Fin V, v.val < m → List Nat
  xorsLen : ∀ v hv, (xors v hv).length = V
  gatesOk : ∀ (v : Fin V) (hv : v.val < m) (u : Fin V),
    IsGateAt cOut ((xors v hv).getD u.val 0)
      (.xor ((p1 v).getD u.val 0) ((p2 v).getD u.val 0))
  sums : ∀ v : Fin V, v.val < m → WireSum
  sumsValid : ∀ v hv, (sums v hv).Valid cOut w0
  sumsElems : ∀ v hv, (sums v hv).elems = xors v hv
  outLt : ∀ v hv, (sums v hv).out < cOut.numWires
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (2 * V)

private def circZSingleLoop {N₀ V : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (hw0 : w0 < cInit.numWires) (p1 p2 : Fin V → List Nat)
    (h1Len : ∀ v, (p1 v).length = V) (h2Len : ∀ v, (p2 v).length = V)
    (h1Lt : ∀ v, ∀ w ∈ p1 v, w < cInit.numWires)
    (h2Lt : ∀ v, ∀ w ∈ p2 v, w < cInit.numWires) :
    ∀ (m : Nat), m ≤ V → ZSingleLoopRes cInit w0 p1 p2 m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        xors := fun _ hv => by omega
        xorsLen := fun _ hv => by omega
        gatesOk := fun _ hv => by omega
        sums := fun _ hv => by omega
        sumsValid := fun _ hv => by omega
        sumsElems := fun _ hv => by omega
        outLt := fun _ hv => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circZSingleLoop cInit w0 hw0 p1 p2 h1Len h2Len h1Lt h2Lt k (Nat.le_of_succ_le hm)
      let kv : Fin V := ⟨k, hm⟩
      let px := circPairXor ih.cOut (p1 kv) (p2 kv) (by rw [h1Len, h2Len])
        (fun w hw => ih.ext.lt_numWires (h1Lt kv w hw))
        (fun w hw => ih.ext.lt_numWires (h2Lt kv w hw))
      let sr := circSumList px.cOut w0 ((ih.ext.trans px.extendsC).lt_numWires hw0)
        px.xors px.xorsLt
      { cOut := sr.1.1
        ext := (ih.ext.trans px.extendsC).trans sr.2.1
        xors := fun v hv => if hvk : v.val = k then px.xors else ih.xors v (by omega)
        xorsLen := fun v hv => by
          by_cases hvk : v.val = k
          · simp only [hvk, ↓reduceDIte]; rw [px.lenEq, h1Len]
          · simp only [hvk, ↓reduceDIte]; exact ih.xorsLen v (by omega)
        gatesOk := fun v hv u => by
          by_cases hvk : v.val = k
          · simp only [hvk, ↓reduceDIte]
            have heq : v = kv := Fin.ext hvk
            rw [heq]
            have hu' : u.val < px.xors.length := by rw [px.lenEq, h1Len]; exact u.isLt
            have hg := (px.gatesOk u.val hu').mono sr.2.1
            have hgd : px.xors.getD u.val 0 = px.xors[u.val]'hu' := by
              simp [List.getD_eq_getElem?_getD, hu']
            rw [hgd]
            exact hg
          · simp only [hvk, ↓reduceDIte]
            exact (ih.gatesOk v (by omega) u).mono (px.extendsC.trans sr.2.1)
        sums := fun v hv => if hvk : v.val = k then sr.1.2 else ih.sums v (by omega)
        sumsValid := fun v hv => by
          by_cases hvk : v.val = k
          · simp only [hvk, ↓reduceDIte]; exact sr.2.2.1
          · simp only [hvk, ↓reduceDIte]
            exact WireSum.mono (px.extendsC.trans sr.2.1) (ih.sumsValid v (by omega))
        sumsElems := fun v hv => by
          by_cases hvk : v.val = k
          · simp only [hvk, ↓reduceDIte]; exact sr.2.2.2.1
          · simp only [hvk, ↓reduceDIte]; exact ih.sumsElems v (by omega)
        outLt := fun v hv => by
          by_cases hvk : v.val = k
          · simp only [hvk, ↓reduceDIte]; exact sr.2.2.2.2.1
          · simp only [hvk, ↓reduceDIte]
            exact (px.extendsC.trans sr.2.1).lt_numWires (ih.outLt v (by omega))
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := px.gatesBound; have h3 := sr.2.2.2.2.2
          have hp1 : (p1 kv).length = V := h1Len kv
          have hpx : px.xors.length = V := px.lenEq.trans hp1
          have h2' : px.cOut.gates.length ≤ ih.cOut.gates.length + V := by
            calc px.cOut.gates.length ≤ ih.cOut.gates.length + (p1 kv).length := h2
              _ = ih.cOut.gates.length + V := by rw [hp1]
          have h3' : sr.1.1.gates.length ≤ px.cOut.gates.length + V := by
            calc sr.1.1.gates.length ≤ px.cOut.gates.length + px.xors.length := h3
              _ = px.cOut.gates.length + V := by rw [hpx]
          rw [Nat.succ_mul]; omega }

/-- Matrix-vector product circuit entry for one input symbol matrix `M` over `cOut`. -/
structure MvLinEntry {N₀ V : Nat} (w0 w1 : Nat) (a : Fin V → Nat)
    (M : Fin V → Fin V → ZMod 2) (cOut : CircBuilder N₀) where
  cInit : CircBuilder N₀
  mv : Z2MatVecRes cInit w0 w1 a M
  ext : CircExtends mv.cOut cOut

/-- Monotonicity of `MvLinEntry` along `CircExtends`. -/
def MvLinEntry.mono {N₀ V : Nat} {w0 w1 : Nat} {a : Fin V → Nat}
    {M : Fin V → Fin V → ZMod 2} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    (e : MvLinEntry w0 w1 a M c) : MvLinEntry w0 w1 a M c' :=
  ⟨e.cInit, e.mv, e.ext.trans hc⟩

private structure MvLinLoopRes {N₀ n V : Nat} (cBase : CircBuilder N₀) (w0 w1 : Nat)
    (a : Fin V → Nat) (Ms : Fin n → Fin V → Fin V → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cBase cOut
  entries : ∀ i : Fin n, i.val < m → MvLinEntry w0 w1 a (Ms i) cOut
  gatesBound : cOut.gates.length ≤ cBase.gates.length + m * (V * (3 * V + 1))

private def circMvLinLoop {N₀ n V : Nat} (cBase : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cBase.numWires) (hw1 : w1 < cBase.numWires)
    (a : Fin V → Nat) (ha : ∀ u, a u < cBase.numWires)
    (Ms : Fin n → Fin V → Fin V → ZMod 2) :
    ∀ (m : Nat), m ≤ n → MvLinLoopRes cBase w0 w1 a Ms m
  | 0, _ =>
      { cOut := cBase
        ext := CircExtends.refl _
        entries := fun _ hi => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circMvLinLoop cBase w0 w1 hw0 hw1 a ha Ms k (Nat.le_of_succ_le hm)
      let ik : Fin n := ⟨k, hm⟩
      let mv := circZ2MatVec ih.cOut w0 w1 (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1)
        a (fun u => ih.ext.lt_numWires (ha u)) (Ms ik)
      { cOut := mv.cOut
        ext := ih.ext.trans mv.ext
        entries := fun i hi => by
          by_cases hik : i = ik
          · subst hik; exact ⟨ih.cOut, mv, CircExtends.refl _⟩
          · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
            exact (ih.entries i (by omega)).mono mv.ext
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := mv.gatesBound
          rw [Nat.succ_mul]; omega }

/- Inner loop building `m ≤ V` `Z2GridMulRes` entries `(mv, col_v)` on a fixed `mv`. -/
private structure GmInnerLoopRes {N₀ V : Nat} (cBase : CircBuilder N₀) (w0 w1 : Nat)
    (a : Fin V → Nat) (X : Fin V → Fin V → ZMod 2) (z : Fin V → Nat)
    (Ycols : Fin V → Fin V → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cBase cOut
  entries : ∀ v : Fin V, v.val < m → GmEntry w0 w1 a X (Ycols v) z cOut
  gatesBound : cOut.gates.length ≤ cBase.gates.length + m * (V * (4 * V + 5) + 3 * V + 2)

private def circGmInnerLoop {N₀ V : Nat} (cBase : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cBase.numWires) (hw1 : w1 < cBase.numWires)
    {a : Fin V → Nat} {X : Fin V → Fin V → ZMod 2} {z : Fin V → Nat}
    (mvOrig : MvLinEntry w0 w1 a X cBase)
    (hz : ∀ u, (mvOrig.mv.cols u).sum.out = z u)
    (Ycols : Fin V → Fin V → ZMod 2) :
    ∀ (m : Nat), m ≤ V → GmInnerLoopRes cBase w0 w1 a X z Ycols m
  | 0, _ =>
      { cOut := cBase
        ext := CircExtends.refl _
        entries := fun _ hv => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circGmInnerLoop cBase w0 w1 hw0 hw1 mvOrig hz Ycols k (Nat.le_of_succ_le hm)
      let kv : Fin V := ⟨k, hm⟩
      let mvL := mvOrig.mv.liftTo ih.cOut (mvOrig.ext.trans ih.ext)
      let hw0' : w0 < ih.cOut.numWires := ih.ext.lt_numWires hw0
      let hw1' : w1 < ih.cOut.numWires := ih.ext.lt_numWires hw1
      let gm := circZ2GridMul ih.cOut w0 w1 hw0' hw1' mvL (Ycols kv)
      { cOut := gm.cOut
        ext := ih.ext.trans gm.ext
        entries := fun v hv => by
          by_cases hvk : v = kv
          · subst hvk
            exact ⟨ih.cOut, mvL, fun u => (Z2MatVecRes.liftTo_col_out _ _ _ _).trans (hz u),
              gm, CircExtends.refl _⟩
          · have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
            exact (ih.entries v (by omega)).mono gm.ext
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := gm.gatesBound
          have hmv : mvL.cOut = ih.cOut := rfl
          rw [hmv] at h2
          rw [Nat.succ_mul]; omega }

/- Outer `n × V` loop building `Z2GridMulRes` entries for `(i < m ≤ n, v < V)`. -/
private structure GmNVLoopRes {N₀ n V : Nat} (cBase : CircBuilder N₀) (w0 w1 : Nat)
    (a : Fin V → Nat) (Xs : Fin n → Fin V → Fin V → ZMod 2) (zs : Fin n → Fin V → Nat)
    (Ycols : Fin n → Fin V → Fin V → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cBase cOut
  entries : ∀ (i : Fin n) (v : Fin V), i.val < m →
    GmEntry w0 w1 a (Xs i) (Ycols i v) (zs i) cOut
  gatesBound : cOut.gates.length ≤
    cBase.gates.length + m * (V * (V * (4 * V + 5) + 3 * V + 2))

private def circGmNVLoop {N₀ n V : Nat} (cBase : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cBase.numWires) (hw1 : w1 < cBase.numWires)
    {a : Fin V → Nat} {Xs : Fin n → Fin V → Fin V → ZMod 2} {zs : Fin n → Fin V → Nat}
    (mvs : ∀ i : Fin n, MvLinEntry w0 w1 a (Xs i) cBase)
    (hzs : ∀ i u, ((mvs i).mv.cols u).sum.out = zs i u)
    (Ycols : Fin n → Fin V → Fin V → ZMod 2) :
    ∀ (m : Nat), m ≤ n → GmNVLoopRes cBase w0 w1 a Xs zs Ycols m
  | 0, _ =>
      { cOut := cBase
        ext := CircExtends.refl _
        entries := fun _ _ hi => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circGmNVLoop cBase w0 w1 hw0 hw1 mvs hzs Ycols k (Nat.le_of_succ_le hm)
      let ik : Fin n := ⟨k, hm⟩
      let mvIk := (mvs ik).mono ih.ext
      let hw0' : w0 < ih.cOut.numWires := ih.ext.lt_numWires hw0
      let hw1' : w1 < ih.cOut.numWires := ih.ext.lt_numWires hw1
      let inn := circGmInnerLoop ih.cOut w0 w1 hw0' hw1' mvIk (hzs ik) (Ycols ik) V le_rfl
      { cOut := inn.cOut
        ext := ih.ext.trans inn.ext
        entries := fun i v hi => by
          by_cases hik : i = ik
          · subst hik; exact inn.entries v v.isLt
          · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
            exact (ih.entries i v (by omega)).mono inn.ext
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := inn.gatesBound
          rw [Nat.succ_mul]; omega }

/-- Single `WireGridRes` array entry embedded into `cOut`. -/
structure WireGridArrayEntry {N₀ : Nat} (w0 C : Nat) (rows : List (List Nat))
    (cOut : CircBuilder N₀) where
  cBase : CircBuilder N₀
  gr : WireGridRes cBase w0 C rows
  ext : CircExtends gr.cb cOut

/-- Monotonicity of `WireGridArrayEntry` along `CircExtends`. -/
def WireGridArrayEntry.mono {N₀ : Nat} {w0 C : Nat} {rows : List (List Nat)}
    {c c' : CircBuilder N₀} (hc : CircExtends c c') (e : WireGridArrayEntry w0 C rows c) :
    WireGridArrayEntry w0 C rows c' :=
  ⟨e.cBase, e.gr, e.ext.trans hc⟩

private structure WireGridArrayLoopRes {N₀ R C K : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (rowsArr : Fin K → List (List Nat)) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  entries : ∀ j : Fin K, j.val < m → WireGridArrayEntry w0 C (rowsArr j) cOut
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * ((R + 1) * (3 * C + 1))

private def circWireGridArrayLoop {N₀ R C K : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (hw0 : w0 < cInit.numWires) (rowsArr : Fin K → List (List Nat))
    (hLen : ∀ j, (rowsArr j).length = R) (hRect : ∀ j, ∀ r ∈ rowsArr j, r.length = C)
    (hW : ∀ j, ∀ r ∈ rowsArr j, ∀ w ∈ r, w < cInit.numWires) :
    ∀ (m : Nat), m ≤ K → WireGridArrayLoopRes (R := R) (C := C) cInit w0 rowsArr m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        entries := fun _ hj => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circWireGridArrayLoop cInit w0 hw0 rowsArr hLen hRect hW k (Nat.le_of_succ_le hm)
      let jk : Fin K := ⟨k, hm⟩
      let gr := circWireGrid ih.cOut w0 (ih.ext.lt_numWires hw0) C (rowsArr jk)
        (hRect jk) (fun r hr w hw => ih.ext.lt_numWires (hW jk r hr w hw))
      { cOut := gr.cb
        ext := ih.ext.trans gr.ext
        entries := fun j hj => by
          by_cases hjk : j = jk
          · subst hjk; exact ⟨ih.cOut, gr, CircExtends.refl _⟩
          · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
            exact (ih.entries j (by omega)).mono gr.ext
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := gr.gatesLe
          rw [hLen jk] at h2
          rw [Nat.succ_mul]; omega }

/- Loop building `n × V` `WireSum`s (`colUnscaled`) of length `V`. -/
private structure ColUnscaledLoopRes {N₀ n V : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (vec : Fin n → Fin V → Fin V → Nat) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  sums : ∀ (i : Fin n) (_v : Fin V), i.val < m → WireSum
  valid : ∀ i v hi, (sums i v hi).Valid cOut w0
  elemsEq : ∀ i v hi, (sums i v hi).elems = finList (vec i v)
  outLt : ∀ i v hi, (sums i v hi).out < cOut.numWires
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (V * V)

private def circColUnscaledLoop {N₀ n V : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (hw0 : w0 < cInit.numWires) (vec : Fin n → Fin V → Fin V → Nat)
    (hvec : ∀ i v k, vec i v k < cInit.numWires) :
    ∀ (m : Nat), m ≤ n → ColUnscaledLoopRes cInit w0 vec m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        sums := fun _ _ hi => by omega
        valid := fun _ _ hi => by omega
        elemsEq := fun _ _ hi => by omega
        outLt := fun _ _ hi => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circColUnscaledLoop cInit w0 hw0 vec hvec k (Nat.le_of_succ_le hm)
      let ik : Fin n := ⟨k, hm⟩
      let arr := circWireSumArrayLoop ih.cOut w0 (ih.ext.lt_numWires hw0) (vec ik)
        (fun v r => ih.ext.lt_numWires (hvec ik v r)) V le_rfl
      { cOut := arr.cOut
        ext := ih.ext.trans arr.ext
        sums := fun i v hi => if hik : i.val = k then arr.sums v v.isLt else ih.sums i v (by omega)
        valid := fun i v hi => by
          by_cases hik : i.val = k
          · simp only [hik, ↓reduceDIte]; exact arr.valid v v.isLt
          · simp only [hik, ↓reduceDIte]; exact WireSum.mono arr.ext (ih.valid i v (by omega))
        elemsEq := fun i v hi => by
          by_cases hik : i.val = k
          · simp only [hik, ↓reduceDIte]
            have heq : i = ik := Fin.ext hik
            rw [heq]; exact arr.elemsEq v v.isLt
          · simp only [hik, ↓reduceDIte]; exact ih.elemsEq i v (by omega)
        outLt := fun i v hi => by
          by_cases hik : i.val = k
          · simp only [hik, ↓reduceDIte]; exact arr.outLt v v.isLt
          · simp only [hik, ↓reduceDIte]; exact arr.ext.lt_numWires (ih.outLt i v (by omega))
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := arr.gatesBound
          rw [Nat.succ_mul]; omega }

/- Loop building `n × V` `WireGridRes`s (`gridLin`), each `V × V`. -/
private structure GridLinNVLoopRes {N₀ n V : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (rowsArr : Fin n → Fin V → List (List Nat)) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  entries : ∀ (i : Fin n) (v : Fin V), i.val < m →
    WireGridArrayEntry w0 V (rowsArr i v) cOut
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (V * ((V + 1) * (3 * V + 1)))

private def circGridLinNVLoop {N₀ n V : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (hw0 : w0 < cInit.numWires) (rowsArr : Fin n → Fin V → List (List Nat))
    (hLen : ∀ i v, (rowsArr i v).length = V)
    (hRect : ∀ i v, ∀ r ∈ rowsArr i v, r.length = V)
    (hW : ∀ i v, ∀ r ∈ rowsArr i v, ∀ w ∈ r, w < cInit.numWires) :
    ∀ (m : Nat), m ≤ n → GridLinNVLoopRes cInit w0 rowsArr m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        entries := fun _ _ hi => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circGridLinNVLoop cInit w0 hw0 rowsArr hLen hRect hW k (Nat.le_of_succ_le hm)
      let ik : Fin n := ⟨k, hm⟩
      let arr := circWireGridArrayLoop (R := V) (C := V) ih.cOut w0 (ih.ext.lt_numWires hw0)
        (rowsArr ik) (hLen ik) (hRect ik) (fun v r hr w hw => ih.ext.lt_numWires (hW ik v r hr w hw))
        V le_rfl
      { cOut := arr.cOut
        ext := ih.ext.trans arr.ext
        entries := fun i v hi => by
          by_cases hik : i = ik
          · subst hik; exact arr.entries v v.isLt
          · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
            exact (ih.entries i v (by omega)).mono arr.ext
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := arr.gatesBound
          rw [Nat.succ_mul]; omega }

/- Loop building `V` dot products `linDot v` of `(fun i => a v i)` with `xWires` (`DotVecAt`). -/
private structure LinDotLoopRes {N₀ n V : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (a : Fin V → Fin n → Nat) (xWires : Fin n → Nat) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  dots : ∀ v : Fin V, v.val < m → DotVecAt cOut w0 (finList (a v)) (finList xWires)
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (3 * n + 1)

private def circLinDotLoop {N₀ n V : Nat} (cInit : CircBuilder N₀) (w0 : Nat)
    (hw0 : w0 < cInit.numWires) (a : Fin V → Fin n → Nat) (ha : ∀ v i, a v i < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires) :
    ∀ (m : Nat), m ≤ V → LinDotLoopRes cInit w0 a xWires m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        dots := fun _ hv => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      let ih := circLinDotLoop cInit w0 hw0 a ha xWires hxW k (Nat.le_of_succ_le hm)
      let kv : Fin V := ⟨k, hm⟩
      let d := circDotVec ih.cOut w0 (ih.ext.lt_numWires hw0) (finList (a kv)) (finList xWires)
        (by simp) (finList_mem_lt _ fun i => ih.ext.lt_numWires (ha kv i))
        (finList_mem_lt _ fun i => ih.ext.lt_numWires (hxW i))
      { cOut := d.cOut
        ext := ih.ext.trans d.extendsC
        dots := fun v hv => by
          by_cases hvk : v = kv
          · subst hvk; exact d.toAt
          · have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
            exact (ih.dots v (by omega)).mono d.extendsC
        gatesBound := by
          have h1 := ih.gatesBound; have h2 := d.gatesBound
          simp only [finList_length] at h2
          rw [Nat.succ_mul]; omega }

/-- Shared state trajectory, slice dot products, vertex DP grids, and acceptance accumulator
for `ltwEABP F` built once in `O((n + 1) * V³)` circuit gates atop `cInit`. -/
structure CircLayerState {N₀ n : Nat} (F : NCFormula (ZMod 2) n)
    (cInit : CircBuilder N₀) (w0 w1 : Nat) (xWires : Fin n → Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  shared : HomogABPLayersLoopRes (ltwToHomogSlice F (ltwVerts F)) cInit w0 w1 xWires (ltwVerts F)
  sharedExt : CircExtends shared.cOut cOut
  sliceDots : ∀ k : Fin (ltwVerts F),
    DotVecAt cOut w0
      (finList (shared.sWires k.val (Nat.le_of_lt k.isLt)))
      (finList fun v => z2Wire w0 w1 ((ltwToHomogSlice F (ltwVerts F)).acceptVec v))
  sigma : Fin (ltwVerts F) → WireSum
  sigmaValid : ∀ u, (sigma u).Valid cOut w0
  sigmaElems : ∀ u, (sigma u).elems =
    finList (fun k : Fin (ltwVerts F) => shared.sWires k.val (Nat.le_of_lt k.isLt) u)
  sigmaOutLt : ∀ u, (sigma u).out < cOut.numWires
  sigmaPlus : Fin (ltwVerts F) → WireSum
  sigmaPlusValid : ∀ v, (sigmaPlus v).Valid cOut w0
  sigmaPlusElems : ∀ v, (sigmaPlus v).elems =
    finList (fun k : Fin (ltwVerts F) => shared.sWires (k.val + 1) k.isLt v)
  sigmaPlusOutLt : ∀ v, (sigmaPlus v).out < cOut.numWires
  cAfterSigma : CircBuilder N₀
  mvZ : Z2MatVecRes cAfterSigma w0 w1 (fun u => (sigma u).out)
    (EABP.invSeries (ltwEABP F).epsMat)
  mvZExt : CircExtends mvZ.cOut cOut
  gmEps : ∀ v : Fin (ltwVerts F),
    GmEntry w0 w1 (fun u => (sigma u).out) (EABP.invSeries (ltwEABP F).epsMat)
      (fun u => (1 - (ltwEABP F).epsMat) u v) (fun u => (mvZ.cols u).sum.out) cOut
  gmEpsDiff : ∀ v : Fin (ltwVerts F),
    DotVecAt cOut w0 (finList fun u => (mvZ.cols u).sum.out)
      (finList fun u => z2Wire w0 w1 ((ltwEABP F).eps u v))
  zSingle : Fin (ltwVerts F) → WireSum
  zSingleXors : Fin (ltwVerts F) → List Nat
  zSingleValid : ∀ v, (zSingle v).Valid cOut w0
  zSingleElems : ∀ v, (zSingle v).elems = zSingleXors v
  zSingleLen : ∀ v, (zSingleXors v).length = ltwVerts F
  zSingleGates : ∀ (v u : Fin (ltwVerts F)),
    IsGateAt cOut ((zSingleXors v).getD u.val 0)
      (.xor ((gmEps v).gm.finalDot.prods.getD u.val 0) ((gmEpsDiff v).prods.getD u.val 0))
  mvSigmaLin : ∀ i : Fin n,
    MvLinEntry w0 w1 (fun u => (sigma u).out)
      (EABP.invSeries (ltwEABP F).epsMat * Matrix.of ((ltwEABP F).lin i)) cOut
  gmLinC0 : ∀ (i : Fin n) (v : Fin (ltwVerts F)),
    GmEntry w0 w1 (fun u => (sigma u).out) (EABP.invSeries (ltwEABP F).epsMat)
      (fun u => (ltwEABP F).lin i u v) (fun u => (mvZ.cols u).sum.out) cOut
  gmLinBasis : ∀ (i : Fin n) (v : Fin (ltwVerts F)),
    GmEntry w0 w1 (fun u => (sigma u).out)
      (EABP.invSeries (ltwEABP F).epsMat * Matrix.of ((ltwEABP F).lin i))
      (fun u => if u = v then 1 else 0)
      (fun u => ((mvSigmaLin i).mv.cols u).sum.out) cOut
  gridPlus : ∀ v : Fin (ltwVerts F),
    WireGridArrayEntry w0 n
      (List.ofFn fun k : Fin (ltwVerts F) => ((shared.steps k.val k.isLt k.isLt).dots v).prods) cOut
  colUnscaled : Fin n → Fin (ltwVerts F) → WireSum
  colUnscaledValid : ∀ i v, (colUnscaled i v).Valid cOut w0
  colUnscaledElems : ∀ i v, (colUnscaled i v).elems =
    finList (fun k : Fin (ltwVerts F) =>
      (((shared.steps k.val k.isLt k.isLt).mv i).cols v).sum.out)
  gridLin : ∀ (i : Fin n) (v : Fin (ltwVerts F)),
    WireGridArrayEntry w0 (ltwVerts F)
      (List.ofFn fun k : Fin (ltwVerts F) =>
        (((shared.steps k.val k.isLt k.isLt).mv i).cols v).prods) cOut
  linDot : ∀ v : Fin (ltwVerts F),
    DotVecAt cOut w0 (finList fun i => (gmLinC0 i v).gm.finalDot.sum.out) (finList xWires)
  accSum : WireSum
  accSumValid : accSum.Valid cOut w0
  accSumElems : accSum.elems = finList (fun k : Fin (ltwVerts F) => (sliceDots k).sum.out)
  accSumOutLt : accSum.out < cOut.numWires
  accGrid : WireGrid (ltwVerts F)
  accGridValid : accGrid.Valid cOut w0
  accGridRowElems : accGrid.rowSums.map WireSum.elems =
    List.ofFn (fun k : Fin (ltwVerts F) => (sliceDots k).prods)
  accGridColsLen : accGrid.cols.length = ltwVerts F
  accGridColElems : ∀ (u : Nat) (hu : u < accGrid.cols.length),
    accGrid.cols[u].elems =
      (List.ofFn (fun k : Fin (ltwVerts F) => (sliceDots k).prods)).map (fun r => r.getD u w0)

/-- Wire index `z v` for vertex `v : Fin (ltwVerts F)` in `st : CircLayerState F`. -/
def CircLayerState.z {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (v : Fin (ltwVerts F)) : Nat :=
  (st.mvZ.cols v).sum.out

/-- Extract a `HomogABPWitness` for slice `k < ltwVerts F` from a shared `CircLayerState`. -/
def CircLayerState.sliceWitness {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (k : Fin (ltwVerts F)) :
    HomogABPWitness (ltwToHomogSlice F k.val) cInit w0 w1 xWires where
  cOut := st.cOut
  ext := st.ext
  sWires := fun t ht => st.shared.sWires t (by omega)
  sLt := fun t ht v => st.sharedExt.lt_numWires (st.shared.sLt t (by omega) v)
  sZero := fun v => st.shared.sZero v
  steps := fun t => (st.shared.steps t.val (by omega) (by omega)).mono st.sharedExt
  accDot := st.sliceDots k

/-- Gate-count upper bound constant for `circLayerState` in terms of `n` and `V = ltwVerts F`. -/
def cLayerStateGates (n V : Nat) : Nat :=
  V * (n * (V * (3 * V + 1)) + V * (3 * n + 1)) +
  V * (3 * V + 1) + V * V + V * V + V * (3 * V + 1) +
  V * (V * (4 * V + 5) + 3 * V + 2) + V * (3 * V + 1) + V * (2 * V) +
  n * (V * (3 * V + 1)) + n * (V * (V * (4 * V + 5) + 3 * V + 2)) +
  n * (V * (V * (4 * V + 5) + 3 * V + 2)) + V * ((V + 1) * (3 * n + 1)) +
  n * (V * V) + n * (V * ((V + 1) * (3 * V + 1))) + V * (3 * n + 1) + V + (V + 1) * (3 * V + 1)

/-- Cubic-in-width polynomial bound on `cLayerStateGates n V`. -/
theorem cLayerStateGates_poly_le (n V : Nat) :
    cLayerStateGates n V ≤ 50 * (n + 1) * (V + 1) ^ 3 := by
  dsimp only [cLayerStateGates]
  have h12 : V + 1 ≤ (V + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h23 : (V + 1) ^ 2 ≤ (V + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos V) (by decide)
  have hV2 : (V + 1) ^ 2 = V * V + 2 * V + 1 := by ring
  have hV3 : (V + 1) ^ 3 = V * V * V + 3 * V * V + 3 * V + 1 := by ring
  have h1a : V * (3 * V + 1) ≤ 4 * (V + 1) ^ 2 := by
    calc V * (3 * V + 1) ≤ (V + 1) * (4 * (V + 1)) := Nat.mul_le_mul (Nat.le_succ V) (by omega)
      _ = 4 * (V + 1) ^ 2 := by ring
  have h1 : n * (V * (3 * V + 1)) ≤ 4 * ((n + 1) * (V + 1) ^ 2) := by
    calc n * (V * (3 * V + 1))
        ≤ (n + 1) * (4 * (V + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ n) h1a
      _ = 4 * ((n + 1) * (V + 1) ^ 2) := by ring
  have h2 : V * (3 * n + 1) ≤ 3 * ((n + 1) * (V + 1) ^ 2) := by
    calc V * (3 * n + 1)
        ≤ (V + 1) * (3 * (n + 1)) := Nat.mul_le_mul (Nat.le_succ V) (by omega)
      _ = 3 * ((n + 1) * (V + 1)) := by ring
      _ ≤ 3 * ((n + 1) * (V + 1) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h12)
  have hsh0 : n * (V * (3 * V + 1)) + V * (3 * n + 1) ≤ 7 * ((n + 1) * (V + 1) ^ 2) := by
    omega
  have hsh : V * (n * (V * (3 * V + 1)) + V * (3 * n + 1)) ≤ 7 * ((n + 1) * (V + 1) ^ 3) := by
    calc V * (n * (V * (3 * V + 1)) + V * (3 * n + 1))
        ≤ (V + 1) * (7 * ((n + 1) * (V + 1) ^ 2)) := Nat.mul_le_mul (Nat.le_succ V) hsh0
      _ = 7 * ((n + 1) * (V + 1) ^ 3) := by ring
  have h1V3 : n * (V * (3 * V + 1)) ≤ 4 * ((n + 1) * (V + 1) ^ 3) :=
    le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h23))
  have h2V3 : V * (3 * n + 1) ≤ 3 * ((n + 1) * (V + 1) ^ 3) :=
    le_trans h2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h23))
  have hq3 : V * (4 * V + 5) + 3 * V + 2 ≤ 9 * (V + 1) ^ 2 := by
    have hq0 : V * (4 * V + 5) + 3 * V + 2 = 4 * (V * V) + 8 * V + 2 := by ring
    rw [hq0, hV2]; omega
  have hvq : V * (V * (4 * V + 5) + 3 * V + 2) ≤ 9 * (V + 1) ^ 3 := by
    calc V * (V * (4 * V + 5) + 3 * V + 2)
        ≤ (V + 1) * (9 * (V + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ V) hq3
      _ = 9 * (V + 1) ^ 3 := by ring
  have hnvq : n * (V * (V * (4 * V + 5) + 3 * V + 2)) ≤ 9 * ((n + 1) * (V + 1) ^ 3) := by
    calc n * (V * (V * (4 * V + 5) + 3 * V + 2))
        ≤ (n + 1) * (9 * (V + 1) ^ 3) := Nat.mul_le_mul (Nat.le_succ n) hvq
      _ = 9 * ((n + 1) * (V + 1) ^ 3) := by ring
  have hgl0 : (V + 1) * (3 * V + 1) ≤ 4 * (V + 1) ^ 2 := by
    calc (V + 1) * (3 * V + 1) ≤ (V + 1) * (4 * (V + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (V + 1) ^ 2 := by ring
  have hgl1 : V * ((V + 1) * (3 * V + 1)) ≤ 4 * (V + 1) ^ 3 := by
    calc V * ((V + 1) * (3 * V + 1))
        ≤ (V + 1) * (4 * (V + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ V) hgl0
      _ = 4 * (V + 1) ^ 3 := by ring
  have hgl : n * (V * ((V + 1) * (3 * V + 1))) ≤ 4 * ((n + 1) * (V + 1) ^ 3) := by
    calc n * (V * ((V + 1) * (3 * V + 1)))
        ≤ (n + 1) * (4 * (V + 1) ^ 3) := Nat.mul_le_mul (Nat.le_succ n) hgl1
      _ = 4 * ((n + 1) * (V + 1) ^ 3) := by ring
  have hgp0 : (V + 1) * (3 * n + 1) ≤ 3 * ((n + 1) * (V + 1)) := by
    calc (V + 1) * (3 * n + 1) ≤ (V + 1) * (3 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * ((n + 1) * (V + 1)) := by ring
  have hgp1 : V * ((V + 1) * (3 * n + 1)) ≤ 3 * ((n + 1) * (V + 1) ^ 3) := by
    calc V * ((V + 1) * (3 * n + 1))
        ≤ (V + 1) * (3 * ((n + 1) * (V + 1))) := Nat.mul_le_mul (Nat.le_succ V) hgp0
      _ = 3 * ((n + 1) * (V + 1) ^ 2) := by ring
      _ ≤ 3 * ((n + 1) * (V + 1) ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h23)
  have hcu : n * (V * V) ≤ 1 * ((n + 1) * (V + 1) ^ 3) := by
    have hvv : V * V ≤ (V + 1) ^ 3 := by
      calc V * V ≤ (V + 1) * (V + 1) := Nat.mul_le_mul (Nat.le_succ V) (Nat.le_succ V)
        _ = (V + 1) ^ 2 := by ring
        _ ≤ (V + 1) ^ 3 := h23
    calc n * (V * V) ≤ (n + 1) * (V + 1) ^ 3 := Nat.mul_le_mul (Nat.le_succ n) hvv
      _ = 1 * ((n + 1) * (V + 1) ^ 3) := by ring
  have hpure : V * (3 * V + 1) + V * V + V * V + V * (3 * V + 1) +
      V * (V * (4 * V + 5) + 3 * V + 2) + V * (3 * V + 1) + V * (2 * V) + V +
      (V + 1) * (3 * V + 1) ≤ 10 * ((n + 1) * (V + 1) ^ 3) := by
    have hp0 : V * (3 * V + 1) + V * V + V * V + V * (3 * V + 1) +
        V * (V * (4 * V + 5) + 3 * V + 2) + V * (3 * V + 1) + V * (2 * V) + V +
        (V + 1) * (3 * V + 1) ≤ 10 * (V + 1) ^ 3 := by
      calc V * (3 * V + 1) + V * V + V * V + V * (3 * V + 1) +
            V * (V * (4 * V + 5) + 3 * V + 2) + V * (3 * V + 1) + V * (2 * V) + V +
            (V + 1) * (3 * V + 1)
          = 4 * (V * V * V) + 24 * (V * V) + 10 * V + 1 := by ring
        _ ≤ 10 * (V * V * V) + 30 * (V * V) + 30 * V + 10 := by
            have hA : 4 * (V * V * V) ≤ 10 * (V * V * V) := Nat.mul_le_mul_right _ (by decide)
            have hB : 24 * (V * V) ≤ 30 * (V * V) := Nat.mul_le_mul_right _ (by decide)
            omega
        _ = 10 * (V + 1) ^ 3 := by ring
    have hpos : 10 * (V + 1) ^ 3 ≤ 10 * ((n + 1) * (V + 1) ^ 3) := by
      calc 10 * (V + 1) ^ 3 = 10 * (1 * (V + 1) ^ 3) := by ring
        _ ≤ 10 * ((n + 1) * (V + 1) ^ 3) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_pos n))
    exact le_trans hp0 hpos
  have hsum : cLayerStateGates n V ≤ 50 * ((n + 1) * (V + 1) ^ 3) := by
    unfold cLayerStateGates
    linarith only [hsh, h1V3, hnvq, hgp1, hcu, hgl, h2V3, hpure]
  calc cLayerStateGates n V
      ≤ 50 * ((n + 1) * (V + 1) ^ 3) := hsum
    _ = 50 * (n + 1) * (V + 1) ^ 3 := by ring

private lemma add3_le_trans {a0 a1 a2 a3 d1 d2 d3 : Nat}
    (h1 : a1 ≤ a0 + d1) (h2 : a2 ≤ a1 + d2) (h3 : a3 ≤ a2 + d3) :
    a3 ≤ a0 + (d1 + d2 + d3) := by omega

private lemma add4_le_trans {a0 a1 a2 a3 a4 d1 d2 d3 d4 : Nat}
    (h1 : a1 ≤ a0 + d1) (h2 : a2 ≤ a1 + d2) (h3 : a3 ≤ a2 + d3) (h4 : a4 ≤ a3 + d4) :
    a4 ≤ a0 + (d1 + d2 + d3 + d4) := by omega

private lemma clStage5_gates_le {g0 g1 g2 g3 d1 d2 d3 n V : Nat}
    (h1 : g1 ≤ g0 + d1) (h2 : g2 ≤ g1 + d2) (h3 : g3 ≤ g2 + d3)
    (hd2 : d2 = V) (he : d1 = V * (3 * n + 1)) (hf : d3 ≤ (V + 1) * (3 * V + 1)) :
    g3 ≤ g0 + (V * (3 * n + 1) + V + (V + 1) * (3 * V + 1)) := by
  subst hd2; subst he; omega

private lemma circLayerState_gates_le {g0 g1 g2 g3 g4 g5 d1 d2 d3 d4 d5 n V : Nat}
    (h1 : g1 ≤ g0 + d1) (h2 : g2 ≤ g1 + d2) (h3 : g3 ≤ g2 + d3)
    (h4 : g4 ≤ g3 + d4) (h5 : g5 ≤ g4 + d5)
    (hsum : d1 + d2 + d3 + d4 + d5 = cLayerStateGates n V) :
    g5 ≤ g0 + cLayerStateGates n V := by omega

/- Stage 1 of `circLayerState`: `shared`, `sd`, `sig`, `sigP`. -/
private structure CLStage1 {N₀ n : Nat} (F : NCFormula (ZMod 2) n)
    (cInit : CircBuilder N₀) (w0 w1 : Nat) (xWires : Fin n → Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  shared : HomogABPLayersLoopRes (ltwToHomogSlice F (ltwVerts F)) cInit w0 w1 xWires (ltwVerts F)
  sharedExt : CircExtends shared.cOut cOut
  sd : SliceDotsLoopRes (V := ltwVerts F) shared.cOut w0 w1
    (fun k => shared.sWires k.val (Nat.le_of_lt k.isLt)) (ltwToHomogSlice F (ltwVerts F)).acceptVec
    (ltwVerts F)
  sdExt : CircExtends sd.cOut cOut
  sig : WireSumArrayLoopRes (R := ltwVerts F) (C := ltwVerts F) sd.cOut w0
    (fun u k => shared.sWires k.val (Nat.le_of_lt k.isLt) u) (ltwVerts F)
  sigExt : CircExtends sig.cOut cOut
  sigP : WireSumArrayLoopRes (R := ltwVerts F) (C := ltwVerts F) sig.cOut w0
    (fun v k => shared.sWires (k.val + 1) k.isLt v) (ltwVerts F)
  gatesBound : cOut.gates.length ≤ cInit.gates.length +
    (ltwVerts F * (n * (ltwVerts F * (3 * ltwVerts F + 1)) + ltwVerts F * (3 * n + 1)) +
     ltwVerts F * (3 * ltwVerts F + 1) + ltwVerts F * ltwVerts F + ltwVerts F * ltwVerts F)

private def buildCLStage1 {N₀ n : Nat} (F : NCFormula (ZMod 2) n)
    (cInit : CircBuilder N₀) (w0 w1 : Nat) (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires) :
    CLStage1 F cInit w0 w1 xWires :=
  let V := ltwVerts F
  let A_V := ltwToHomogSlice F V
  let shared := circHomogABPLayersLoop A_V cInit w0 w1 hw0 hw1 xWires hxW V le_rfl
  let sd := circSliceDotsLoop shared.cOut w0 w1
    (shared.ext.lt_numWires hw0) (shared.ext.lt_numWires hw1)
    (fun k => shared.sWires k.val (Nat.le_of_lt k.isLt))
    (fun k v => shared.sLt k.val (Nat.le_of_lt k.isLt) v)
    A_V.acceptVec V le_rfl
  let sig := circWireSumArrayLoop sd.cOut w0 (sd.ext.lt_numWires (shared.ext.lt_numWires hw0))
    (fun u k => shared.sWires k.val (Nat.le_of_lt k.isLt) u)
    (fun u k => sd.ext.lt_numWires (shared.sLt k.val (Nat.le_of_lt k.isLt) u))
    V le_rfl
  let sigP := circWireSumArrayLoop sig.cOut w0
    (sig.ext.lt_numWires (sd.ext.lt_numWires (shared.ext.lt_numWires hw0)))
    (fun v k => shared.sWires (k.val + 1) k.isLt v)
    (fun v k => sig.ext.lt_numWires (sd.ext.lt_numWires (shared.sLt (k.val + 1) k.isLt v)))
    V le_rfl
  { cOut := sigP.cOut
    ext := shared.ext.trans (sd.ext.trans (sig.ext.trans sigP.ext))
    shared := shared
    sharedExt := sd.ext.trans (sig.ext.trans sigP.ext)
    sd := sd
    sdExt := sig.ext.trans sigP.ext
    sig := sig
    sigExt := sigP.ext
    sigP := sigP
    gatesBound := add4_le_trans shared.gatesBound sd.gatesBound sig.gatesBound sigP.gatesBound }

/- Stage 2 of `circLayerState`: `mvZ`, `gmE`, `gmED`, `zSing`. -/
private structure CLStage2 {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (s1 : CLStage1 F cInit w0 w1 xWires) where
  cOut : CircBuilder N₀
  ext : CircExtends s1.cOut cOut
  mvZ : Z2MatVecRes s1.cOut w0 w1 (fun u => (s1.sig.sums u u.isLt).out)
    (EABP.invSeries (ltwEABP F).epsMat)
  mvZExt : CircExtends mvZ.cOut cOut
  gmE : GmVecLoopRes (R := ltwVerts F) (C := ltwVerts F) (K := ltwVerts F) mvZ.cOut w0 w1
    (fun u => (s1.sig.sums u u.isLt).out)
    (EABP.invSeries (ltwEABP F).epsMat) (fun u => (mvZ.cols u).sum.out)
    (fun v u => (1 - (ltwEABP F).epsMat) u v) (ltwVerts F)
  gmEExt : CircExtends gmE.cOut cOut
  gmED : DotsZ2LoopRes (R := ltwVerts F) (K := ltwVerts F) gmE.cOut w0 w1
    (fun u => (mvZ.cols u).sum.out) (fun v u => (ltwEABP F).eps u v) (ltwVerts F)
  gmEDExt : CircExtends gmED.cOut cOut
  zSing : ZSingleLoopRes (V := ltwVerts F) gmED.cOut w0
    (fun v => (gmE.entries v v.isLt).gm.finalDot.prods)
    (fun v => (gmED.dots v v.isLt).prods) (ltwVerts F)
  gatesBound : cOut.gates.length ≤ s1.cOut.gates.length +
    (ltwVerts F * (3 * ltwVerts F + 1) +
     ltwVerts F * (ltwVerts F * (4 * ltwVerts F + 5) + 3 * ltwVerts F + 2) +
     ltwVerts F * (3 * ltwVerts F + 1) + ltwVerts F * (2 * ltwVerts F))

private def buildCLStage2 {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    {xWires : Fin n → Nat} (s1 : CLStage1 F cInit w0 w1 xWires) :
    CLStage2 s1 :=
  let V := ltwVerts F
  let E := ltwEABP F
  let C0 := EABP.invSeries E.epsMat
  let mvZ := circZ2MatVec s1.cOut w0 w1 (s1.ext.lt_numWires hw0) (s1.ext.lt_numWires hw1)
    (fun u => (s1.sig.sums u u.isLt).out)
    (fun u => s1.sigExt.lt_numWires (s1.sig.outLt u u.isLt))
    C0
  let gmE := circGmVecLoop w0 w1 (s1.ext.lt_numWires hw0) (s1.ext.lt_numWires hw1)
    mvZ (fun v u => (1 - E.epsMat) u v) V le_rfl
  let eGmE : CircExtends s1.cOut gmE.cOut := mvZ.ext.trans gmE.ext
  let gmED := circDotsZ2Loop gmE.cOut w0 w1
    (eGmE.lt_numWires (s1.ext.lt_numWires hw0))
    (eGmE.lt_numWires (s1.ext.lt_numWires hw1))
    (fun u => (mvZ.cols u).sum.out)
    (fun u => gmE.ext.lt_numWires (mvZ.cols u).outLt)
    (fun v u => E.eps u v) V le_rfl
  let p1Fn : Fin V → List Nat := fun v => (gmE.entries v v.isLt).gm.finalDot.prods
  let p2Fn : Fin V → List Nat := fun v => (gmED.dots v v.isLt).prods
  have hp1Len : ∀ v, (p1Fn v).length = V := fun v => by
    dsimp only [p1Fn]; rw [(gmE.entries v v.isLt).gm.finalDot.lenEq]; simp [V]
  have hp2Len : ∀ v, (p2Fn v).length = V := fun v => by
    dsimp only [p2Fn]; rw [(gmED.dots v v.isLt).lenEq]; simp [V]
  have hp1Lt : ∀ v, ∀ w ∈ p1Fn v, w < gmED.cOut.numWires := fun v w hw => by
    rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
    exact ((gmE.entries v v.isLt).gm.finalDot.gatesOk j hj).mono
      ((gmE.entries v v.isLt).ext.trans gmED.ext) |>.lt
  have hp2Lt : ∀ v, ∀ w ∈ p2Fn v, w < gmED.cOut.numWires := fun v w hw => by
    rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
    exact ((gmED.dots v v.isLt).gatesOk j hj).lt
  let zSing := circZSingleLoop gmED.cOut w0
    (gmED.ext.lt_numWires (eGmE.lt_numWires (s1.ext.lt_numWires hw0)))
    p1Fn p2Fn hp1Len hp2Len hp1Lt hp2Lt V le_rfl
  { cOut := zSing.cOut
    ext := eGmE.trans (gmED.ext.trans zSing.ext)
    mvZ := mvZ
    mvZExt := gmE.ext.trans (gmED.ext.trans zSing.ext)
    gmE := gmE
    gmEExt := gmED.ext.trans zSing.ext
    gmED := gmED
    gmEDExt := zSing.ext
    zSing := zSing
    gatesBound := add4_le_trans mvZ.gatesBound gmE.gatesBound gmED.gatesBound zSing.gatesBound }

/- Stage 3 of `circLayerState`: `mvSL`, `gmLC0`, `gmLB`. -/
private structure CLStage3 {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (s1 : CLStage1 F cInit w0 w1 xWires) (s2 : CLStage2 s1) where
  cOut : CircBuilder N₀
  ext : CircExtends s2.cOut cOut
  mvSL : MvLinLoopRes (n := n) (V := ltwVerts F) s2.cOut w0 w1
    (fun u => (s1.sig.sums u u.isLt).out)
    (fun i => EABP.invSeries (ltwEABP F).epsMat * Matrix.of ((ltwEABP F).lin i)) n
  mvSLExt : CircExtends mvSL.cOut cOut
  gmLC0 : GmNVLoopRes (n := n) (V := ltwVerts F) mvSL.cOut w0 w1
    (fun u => (s1.sig.sums u u.isLt).out)
    (fun _ => EABP.invSeries (ltwEABP F).epsMat)
    (fun _ u => (s2.mvZ.cols u).sum.out) (fun i v u => (ltwEABP F).lin i u v) n
  gmLC0Ext : CircExtends gmLC0.cOut cOut
  gmLB : GmNVLoopRes (n := n) (V := ltwVerts F) gmLC0.cOut w0 w1
    (fun u => (s1.sig.sums u u.isLt).out)
    (fun i => EABP.invSeries (ltwEABP F).epsMat * Matrix.of ((ltwEABP F).lin i))
    (fun i u => ((mvSL.entries i i.isLt).mv.cols u).sum.out)
    (fun _ v u => if u = v then 1 else 0) n
  gatesBound : cOut.gates.length ≤ s2.cOut.gates.length +
    (n * (ltwVerts F * (3 * ltwVerts F + 1)) +
     n * (ltwVerts F * (ltwVerts F * (4 * ltwVerts F + 5) + 3 * ltwVerts F + 2)) +
     n * (ltwVerts F * (ltwVerts F * (4 * ltwVerts F + 5) + 3 * ltwVerts F + 2)))

private def buildCLStage3 {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    {xWires : Fin n → Nat} (s1 : CLStage1 F cInit w0 w1 xWires) (s2 : CLStage2 s1) :
    CLStage3 s1 s2 :=
  let E := ltwEABP F
  let C0 := EABP.invSeries E.epsMat
  let e12 : CircExtends cInit s2.cOut := s1.ext.trans s2.ext
  let mvSL := circMvLinLoop s2.cOut w0 w1
    (e12.lt_numWires hw0) (e12.lt_numWires hw1)
    (fun u => (s1.sig.sums u u.isLt).out)
    (fun u => s2.ext.lt_numWires (s1.sigExt.lt_numWires (s1.sig.outLt u u.isLt)))
    (fun i => C0 * Matrix.of (E.lin i)) n le_rfl
  let eMvSL_fromZ : CircExtends s2.mvZ.cOut mvSL.cOut := s2.mvZExt.trans mvSL.ext
  let gmLC0 := circGmNVLoop mvSL.cOut w0 w1
    (mvSL.ext.lt_numWires (e12.lt_numWires hw0))
    (mvSL.ext.lt_numWires (e12.lt_numWires hw1))
    (Xs := fun _ : Fin n => C0) (zs := fun _ u => (s2.mvZ.cols u).sum.out)
    (fun _ => ⟨s1.cOut, s2.mvZ, eMvSL_fromZ⟩)
    (fun _ _ => rfl)
    (fun i v u => E.lin i u v) n le_rfl
  let gmLB := circGmNVLoop gmLC0.cOut w0 w1
    (gmLC0.ext.lt_numWires (mvSL.ext.lt_numWires (e12.lt_numWires hw0)))
    (gmLC0.ext.lt_numWires (mvSL.ext.lt_numWires (e12.lt_numWires hw1)))
    (Xs := fun i => C0 * Matrix.of (E.lin i))
    (zs := fun i u => ((mvSL.entries i i.isLt).mv.cols u).sum.out)
    (fun i => (mvSL.entries i i.isLt).mono gmLC0.ext)
    (fun _ _ => rfl)
    (fun _ v u => if u = v then 1 else 0) n le_rfl
  { cOut := gmLB.cOut
    ext := mvSL.ext.trans (gmLC0.ext.trans gmLB.ext)
    mvSL := mvSL
    mvSLExt := gmLC0.ext.trans gmLB.ext
    gmLC0 := gmLC0
    gmLC0Ext := gmLB.ext
    gmLB := gmLB
    gatesBound := add3_le_trans mvSL.gatesBound gmLC0.gatesBound gmLB.gatesBound }

/- Stage 4 of `circLayerState`: `grP`, `colU`, `grL`. -/
private structure CLStage4 {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (s1 : CLStage1 F cInit w0 w1 xWires) (s2 : CLStage2 s1) (s3 : CLStage3 s1 s2) where
  cOut : CircBuilder N₀
  ext : CircExtends s3.cOut cOut
  grP : WireGridArrayLoopRes (R := ltwVerts F) (C := n) (K := ltwVerts F) s3.cOut w0
    (fun v => List.ofFn fun k : Fin (ltwVerts F) =>
      ((s1.shared.steps k.val k.isLt k.isLt).dots v).prods) (ltwVerts F)
  grPExt : CircExtends grP.cOut cOut
  colU : ColUnscaledLoopRes (n := n) (V := ltwVerts F) grP.cOut w0
    (fun i v k => (((s1.shared.steps k.val k.isLt k.isLt).mv i).cols v).sum.out) n
  colUExt : CircExtends colU.cOut cOut
  grL : GridLinNVLoopRes (n := n) (V := ltwVerts F) colU.cOut w0
    (fun i v => List.ofFn fun k : Fin (ltwVerts F) =>
      (((s1.shared.steps k.val k.isLt k.isLt).mv i).cols v).prods) n
  gatesBound : cOut.gates.length ≤ s3.cOut.gates.length +
    (ltwVerts F * ((ltwVerts F + 1) * (3 * n + 1)) + n * (ltwVerts F * ltwVerts F) +
     n * (ltwVerts F * ((ltwVerts F + 1) * (3 * ltwVerts F + 1))))

private def buildCLStage4 {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} (hw0 : w0 < cInit.numWires)
    {xWires : Fin n → Nat} (s1 : CLStage1 F cInit w0 w1 xWires) (s2 : CLStage2 s1)
    (s3 : CLStage3 s1 s2) :
    CLStage4 s1 s2 s3 :=
  let V := ltwVerts F
  let eShared3 : CircExtends s1.shared.cOut s3.cOut := s1.sharedExt.trans (s2.ext.trans s3.ext)
  let rowsPlus : Fin V → List (List Nat) :=
    fun v => List.ofFn fun k : Fin V => ((s1.shared.steps k.val k.isLt k.isLt).dots v).prods
  have hrPLen : ∀ v, (rowsPlus v).length = V := fun v => by simp [rowsPlus]
  have hrPRect : ∀ v, ∀ r ∈ rowsPlus v, r.length = n := fun v r hr => by
    rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
    rw [((s1.shared.steps k.val k.isLt k.isLt).dots v).lenEq]; simp [V]
  have hrPW : ∀ v, ∀ r ∈ rowsPlus v, ∀ w ∈ r, w < s3.cOut.numWires := fun v r hr w hw => by
    rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
    rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
    exact eShared3.lt_numWires (((s1.shared.steps k.val k.isLt k.isLt).dots v).gatesOk j hj).lt
  let grP := circWireGridArrayLoop (R := V) (C := n) s3.cOut w0
    (eShared3.lt_numWires (s1.shared.ext.lt_numWires hw0)) rowsPlus hrPLen hrPRect hrPW V le_rfl
  let eSharedP : CircExtends s1.shared.cOut grP.cOut := eShared3.trans grP.ext
  let colU := circColUnscaledLoop grP.cOut w0
    (eSharedP.lt_numWires (s1.shared.ext.lt_numWires hw0))
    (fun i v k => (((s1.shared.steps k.val k.isLt k.isLt).mv i).cols v).sum.out)
    (fun i v k => eSharedP.lt_numWires ((s1.shared.steps k.val k.isLt k.isLt).mvExt i |>.lt_numWires
      ((((s1.shared.steps k.val k.isLt k.isLt).mv i).cols v).outLt)))
    n le_rfl
  let eSharedU : CircExtends s1.shared.cOut colU.cOut := eSharedP.trans colU.ext
  let rowsLin : Fin n → Fin V → List (List Nat) :=
    fun i v => List.ofFn fun k : Fin V => (((s1.shared.steps k.val k.isLt k.isLt).mv i).cols v).prods
  have hrLLen : ∀ i v, (rowsLin i v).length = V := fun i v => by simp [rowsLin]
  have hrLRect : ∀ i v, ∀ r ∈ rowsLin i v, r.length = V := fun i v r hr => by
    rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
    rw [(((s1.shared.steps k.val k.isLt k.isLt).mv i).cols v).lenEq]; simp [V]
  have hrLW : ∀ i v, ∀ r ∈ rowsLin i v, ∀ w ∈ r, w < colU.cOut.numWires := fun i v r hr w hw => by
    rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
    rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
    exact eSharedU.lt_numWires ((s1.shared.steps k.val k.isLt k.isLt).mvExt i |>.lt_numWires
      ((((s1.shared.steps k.val k.isLt k.isLt).mv i).cols v).gatesOk j hj).lt)
  let grL := circGridLinNVLoop colU.cOut w0
    (eSharedU.lt_numWires (s1.shared.ext.lt_numWires hw0)) rowsLin hrLLen hrLRect hrLW n le_rfl
  { cOut := grL.cOut
    ext := grP.ext.trans (colU.ext.trans grL.ext)
    grP := grP
    grPExt := colU.ext.trans grL.ext
    colU := colU
    colUExt := grL.ext
    grL := grL
    gatesBound := add3_le_trans grP.gatesBound colU.gatesBound grL.gatesBound }

/- Stage 5 of `circLayerState`: `lDot`, `accS`, `accG`. -/
private structure CLStage5 {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (s1 : CLStage1 F cInit w0 w1 xWires) (s2 : CLStage2 s1) (s3 : CLStage3 s1 s2)
    (s4 : CLStage4 s1 s2 s3) where
  cOut : CircBuilder N₀
  ext : CircExtends s4.cOut cOut
  lDot : LinDotLoopRes (n := n) (V := ltwVerts F) s4.cOut w0
    (fun v i => (s3.gmLC0.entries i v i.isLt).gm.finalDot.sum.out) xWires (ltwVerts F)
  lDotExt : CircExtends lDot.cOut cOut
  accS : WireSum
  accSExt : CircExtends lDot.cOut cOut
  accSCb : CircBuilder N₀
  accSOutExt : CircExtends lDot.cOut accSCb
  accSValid : accS.Valid accSCb w0
  accSElems : accS.elems = finList (fun k : Fin (ltwVerts F) => (s1.sd.dots k k.isLt).sum.out)
  accSOutLt : accS.out < accSCb.numWires
  accG : WireGridRes accSCb w0 (ltwVerts F)
    (List.ofFn fun k : Fin (ltwVerts F) => (s1.sd.dots k k.isLt).prods)
  accGExt : CircExtends accSCb cOut
  cOutEq : accG.cb = cOut
  gatesBound : cOut.gates.length ≤ s4.cOut.gates.length +
    (ltwVerts F * (3 * n + 1) + ltwVerts F + (ltwVerts F + 1) * (3 * ltwVerts F + 1))

private def buildCLStage5 {N₀ n : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} (hw0 : w0 < cInit.numWires)
    {xWires : Fin n → Nat} (hxW : ∀ i, xWires i < cInit.numWires)
    (s1 : CLStage1 F cInit w0 w1 xWires) (s2 : CLStage2 s1) (s3 : CLStage3 s1 s2)
    (s4 : CLStage4 s1 s2 s3) :
    CLStage5 s1 s2 s3 s4 :=
  let V := ltwVerts F
  let eInit4 : CircExtends cInit s4.cOut := s1.ext.trans (s2.ext.trans (s3.ext.trans s4.ext))
  let eLC0_4 : CircExtends s3.gmLC0.cOut s4.cOut := s3.gmLC0Ext.trans s4.ext
  let lDot := circLinDotLoop s4.cOut w0 (eInit4.lt_numWires hw0)
    (fun v i => (s3.gmLC0.entries i v i.isLt).gm.finalDot.sum.out)
    (fun v i => eLC0_4.lt_numWires
      ((s3.gmLC0.entries i v i.isLt).ext.lt_numWires
        (s3.gmLC0.entries i v i.isLt).gm.finalDot.outLt))
    xWires (fun i => eInit4.lt_numWires (hxW i)) V le_rfl
  let eSD_Dot : CircExtends s1.sd.cOut lDot.cOut :=
    s1.sdExt.trans (s2.ext.trans (s3.ext.trans (s4.ext.trans lDot.ext)))
  let accS := circSumList lDot.cOut w0 ((eInit4.trans lDot.ext).lt_numWires hw0)
    (finList fun k : Fin V => (s1.sd.dots k k.isLt).sum.out)
    (finList_mem_lt _ fun k => eSD_Dot.lt_numWires (s1.sd.dots k k.isLt).outLt)
  let eSD_AccS : CircExtends s1.sd.cOut accS.1.1 := eSD_Dot.trans accS.2.1
  let eInit_AccS : CircExtends cInit accS.1.1 := (eInit4.trans lDot.ext).trans accS.2.1
  let accRows : List (List Nat) := List.ofFn fun k : Fin V => (s1.sd.dots k k.isLt).prods
  let accG := circWireGrid accS.1.1 w0 (eInit_AccS.lt_numWires hw0) V accRows
    (fun r hr => by
      rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
      rw [(s1.sd.dots k k.isLt).lenEq]; simp [V])
    (fun r hr w hw => by
      rcases List.mem_ofFn.mp hr with ⟨k, rfl⟩
      rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
      exact eSD_AccS.lt_numWires ((s1.sd.dots k k.isLt).gatesOk j hj).lt)
  { cOut := accG.cb
    ext := lDot.ext.trans (accS.2.1.trans accG.ext)
    lDot := lDot
    lDotExt := accS.2.1.trans accG.ext
    accS := accS.1.2
    accSExt := accS.2.1.trans accG.ext
    accSCb := accS.1.1
    accSOutExt := accS.2.1
    accSValid := accS.2.2.1
    accSElems := accS.2.2.2.1
    accSOutLt := accS.2.2.2.2.1
    accG := accG
    accGExt := accG.ext
    cOutEq := rfl
    gatesBound := clStage5_gates_le lDot.gatesBound accS.2.2.2.2.2 accG.gatesLe
      (by simp only [finList_length]; rfl) rfl (by simp only [accRows, List.length_ofFn]; exact le_rfl) }

/-- Construct the full `CircLayerState F` atop `cInit` together with its `≤ cLayerStateGates` bound. -/
def circLayerState {N₀ n : Nat} (F : NCFormula (ZMod 2) n)
    (cInit : CircBuilder N₀) (w0 w1 : Nat) (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires) :
    Σ' st : CircLayerState F cInit w0 w1 xWires,
      st.cOut.gates.length ≤ cInit.gates.length + cLayerStateGates n (ltwVerts F) :=
  let s1 := buildCLStage1 F cInit w0 w1 hw0 hw1 xWires hxW
  let s2 := buildCLStage2 hw0 hw1 s1
  let s3 := buildCLStage3 hw0 hw1 s1 s2
  let s4 := buildCLStage4 hw0 s1 s2 s3
  let s5 := buildCLStage5 hw0 hxW s1 s2 s3 s4
  let e45 : CircExtends s4.cOut s5.cOut := s5.ext
  let e35 : CircExtends s3.cOut s5.cOut := s4.ext.trans e45
  let e25 : CircExtends s2.cOut s5.cOut := s3.ext.trans e35
  let e15 : CircExtends s1.cOut s5.cOut := s2.ext.trans e25
  ⟨ { cOut := s5.cOut
      ext := s1.ext.trans e15
      shared := s1.shared
      sharedExt := s1.sharedExt.trans e15
      sliceDots := fun k => (s1.sd.dots k k.isLt).mono (s1.sdExt.trans e15)
      sigma := fun u => s1.sig.sums u u.isLt
      sigmaValid := fun u => WireSum.mono (s1.sigExt.trans e15) (s1.sig.valid u u.isLt)
      sigmaElems := fun u => s1.sig.elemsEq u u.isLt
      sigmaOutLt := fun u => (s1.sigExt.trans e15).lt_numWires (s1.sig.outLt u u.isLt)
      sigmaPlus := fun v => s1.sigP.sums v v.isLt
      sigmaPlusValid := fun v => WireSum.mono e15 (s1.sigP.valid v v.isLt)
      sigmaPlusElems := fun v => s1.sigP.elemsEq v v.isLt
      sigmaPlusOutLt := fun v => e15.lt_numWires (s1.sigP.outLt v v.isLt)
      cAfterSigma := s1.cOut
      mvZ := s2.mvZ
      mvZExt := s2.mvZExt.trans e25
      gmEps := fun v => (s2.gmE.entries v v.isLt).mono (s2.gmEExt.trans e25)
      gmEpsDiff := fun v => (s2.gmED.dots v v.isLt).mono (s2.gmEDExt.trans e25)
      zSingle := fun v => s2.zSing.sums v v.isLt
      zSingleXors := fun v => s2.zSing.xors v v.isLt
      zSingleValid := fun v => WireSum.mono e25 (s2.zSing.sumsValid v v.isLt)
      zSingleElems := fun v => s2.zSing.sumsElems v v.isLt
      zSingleLen := fun v => s2.zSing.xorsLen v v.isLt
      zSingleGates := fun v u => (s2.zSing.gatesOk v v.isLt u).mono e25
      mvSigmaLin := fun i => (s3.mvSL.entries i i.isLt).mono (s3.mvSLExt.trans e35)
      gmLinC0 := fun i v => (s3.gmLC0.entries i v i.isLt).mono (s3.gmLC0Ext.trans e35)
      gmLinBasis := fun i v => (s3.gmLB.entries i v i.isLt).mono e35
      gridPlus := fun v => (s4.grP.entries v v.isLt).mono (s4.grPExt.trans e45)
      colUnscaled := fun i v => s4.colU.sums i v i.isLt
      colUnscaledValid := fun i v => WireSum.mono (s4.colUExt.trans e45) (s4.colU.valid i v i.isLt)
      colUnscaledElems := fun i v => s4.colU.elemsEq i v i.isLt
      gridLin := fun i v => (s4.grL.entries i v i.isLt).mono e45
      linDot := fun v => (s5.lDot.dots v v.isLt).mono s5.lDotExt
      accSum := s5.accS
      accSumValid := WireSum.mono s5.accGExt s5.accSValid
      accSumElems := s5.accSElems
      accSumOutLt := s5.accGExt.lt_numWires s5.accSOutLt
      accGrid := s5.accG.grid
      accGridValid := s5.cOutEq ▸ s5.accG.valid
      accGridRowElems := s5.accG.rowElems
      accGridColsLen := s5.accG.colsLen
      accGridColElems := s5.accG.colElems },
    circLayerState_gates_le s1.gatesBound s2.gatesBound s3.gatesBound s4.gatesBound s5.gatesBound
      (by dsimp only [cLayerStateGates]; ring)
  ⟩

/-! ## Section 4: Layer Vanishing, Vertex DP, Acceptance Grid, and Embedding Bridge -/

/-- Result of sequentially deriving `target k` for `k < m` with `(S, Y)` per-iteration budgets. -/
structure WireIdxSYRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (target : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (S Y m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Nat → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasLine : ∀ j, j < m → ctxOut.b.HasLine (idxOut j) (target j)
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * S
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * Y

private noncomputable def wireIdxLoopSYStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {target : Nat → FregeFormula (n + (ext0 + c.gates.length))}
    {M S Y : Nat}
    (mk : ∀ (ctx' : WireCtx hyps oldDefs c) (k : Nat), k < M →
      (∀ {i φ}, ctx.b.HasLine i φ → ctx'.b.HasLine i φ) → EqvRes ctx' (target k) S Y)
    (k : Nat) (hk : k + 1 ≤ M) (ih : WireIdxSYRes ctx target S Y k) :
    WireIdxSYRes ctx target S Y (k + 1) :=
  let r := mk ih.ctxOut k hk ih.preserve
  { ctxOut := r.w.out
    idxOut := fun j => if j = k then r.w.idx else ih.idxOut j
    preserve := fun h => r.w.preserve (ih.preserve h)
    hasLine := fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; exact r.w.hasTarget
      · simp only [hjk, ↓reduceIte]; exact r.w.preserve (ih.hasLine j (by omega))
    stepsBound := by
      have h1 := ih.stepsBound; have h2 := r.w.stepsBound; have h3 := r.hs
      rw [Nat.succ_mul]; omega
    symBound := by
      have h1 := ih.symBound; have h2 := r.w.symBound; have h3 := r.hy
      rw [Nat.succ_mul]; omega }

/-- Iteratively derive `target 0, ..., target (m - 1)` inside `WireCtx`. -/
noncomputable def wireIdxLoopSY {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (target : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (M S Y : Nat)
    (mk : ∀ (ctx' : WireCtx hyps oldDefs c) (k : Nat), k < M →
      (∀ {i φ}, ctx.b.HasLine i φ → ctx'.b.HasLine i φ) → EqvRes ctx' (target k) S Y) :
    (m : Nat) → m ≤ M → WireIdxSYRes ctx target S Y m
  | 0, _ =>
      { ctxOut := ctx
        idxOut := fun _ => 0
        preserve := fun h => h
        hasLine := fun _ hj => by omega
        stepsBound := by simp
        symBound := by simp }
  | k + 1, hm =>
      wireIdxLoopSYStep mk k hm (wireIdxLoopSY ctx target M S Y mk k (Nat.le_of_succ_le hm))

/-- Every `layerWeight` matrix of `ltwToHomogSlice F (ltwVerts F)` is strictly upper-triangular. -/
theorem layerWeight_strictUpper {n : Nat} (F : NCFormula (ZMod 2) n)
    (t : Fin (ltwVerts F)) (i : Fin n) (u v : Fin (ltwVerts F)) (hvu : v.val ≤ u.val) :
    (ltwToHomogSlice F (ltwVerts F)).layerWeight t i u v = 0 := by
  dsimp only [ltwToHomogSlice, EABP.toHomogSlice, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hru : r.val < u.val
  · rw [EABP.invSeries_eq_zero_of_lt (EABP.epsMat_strictUpper _) hru, zero_mul]
  · rw [(ltwEABP F).lin_upper i r v (by omega), mul_zero]

/- Single `(t, u)` step proving `s_{t+1}[u] ↔ w0` when `∀ r < t, s_t[r] ↔ w0` (`u.val ≤ t`). -/
/- Small `Prop` & combinator helpers eliminating inline `by` blocks inside `def`s. -/
private lemma list_getElem_getD {α : Type _} (l : List α) (d : α)
    {i : Nat} (hi : i < l.length) : l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma z2Wire_zero (w0 w1 : Nat) : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
private lemma z2Wire_one (w0 w1 : Nat) : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]

private lemma wireIdxLoopSY_hasLine_eq {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {S Y m len : Nat}
    {f : ∀ i, i < len → FregeFormula (n + (ext0 + c.gates.length))}
    (r : WireIdxSYRes ctx (fun i => if hi : i < len then f i hi else .falsum) S Y m)
    (hlen : len = m) {i : Nat} (hi : i < len) :
    r.ctxOut.b.HasLine (r.idxOut i) (f i hi) := by
  have h1 := r.hasLine i (hlen ▸ hi)
  simpa [hi] using h1

private lemma wireIdxSY_eqv_stepsBound {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {tgt : Nat → FregeFormula (n + (ext0 + c.gates.length))}
    {S1 Y1 m : Nat} (r1 : WireIdxSYRes ctx tgt S1 Y1 m)
    {φ : FregeFormula (n + (ext0 + c.gates.length))} {S2 Y2 S : Nat}
    (r2 : EqvRes r1.ctxOut φ S2 Y2) (hS : m * S1 + S2 ≤ S) :
    r2.w.out.b.steps.length ≤ ctx.b.steps.length + S := by
  have h1 := r1.stepsBound
  have h2 := r2.w.stepsBound
  have h3 := r2.hs
  omega

private lemma wireIdxSY_eqv_symBound {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {tgt : Nat → FregeFormula (n + (ext0 + c.gates.length))}
    {S1 Y1 m : Nat} (r1 : WireIdxSYRes ctx tgt S1 Y1 m)
    {φ : FregeFormula (n + (ext0 + c.gates.length))} {S2 Y2 Y : Nat}
    (r2 : EqvRes r1.ctxOut φ S2 Y2) (hY : m * Y1 + Y2 ≤ Y) :
    efLinesSymbolSum r2.w.out.b.lines ≤ efLinesSymbolSum ctx.b.lines + Y := by
  have h1 := r1.symBound
  have h2 := r2.w.symBound
  have h3 := r2.hy
  omega

private noncomputable def wireIdxSY_then_eqv {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {tgt : Nat → FregeFormula (n + (ext0 + c.gates.length))}
    {S1 Y1 m : Nat} (r1 : WireIdxSYRes ctx tgt S1 Y1 m)
    {φ : FregeFormula (n + (ext0 + c.gates.length))} {S2 Y2 S Y : Nat}
    (r2 : EqvRes r1.ctxOut φ S2 Y2) (hS : m * S1 + S2 ≤ S) (hY : m * Y1 + Y2 ≤ Y) :
    EqvRes ctx φ S Y :=
  EqvRes.ofWP
    { out := r2.w.out
      idx := r2.w.idx
      hasTarget := r2.w.hasTarget
      preserve := fun h => r2.w.preserve (r1.preserve h)
      stepDelta := S
      symDelta := Y
      stepsBound := wireIdxSY_eqv_stepsBound r1 r2 hS
      symBound := wireIdxSY_eqv_symBound r1 r2 hY }
    le_rfl le_rfl

private lemma efLayerZeroStepU_inner_bound (V c : Nat) :
    V * (2 * c) + (V + 1) * c ≤ (3 * V + 1) * c := by
  calc V * (2 * c) + (V + 1) * c = (3 * V + 1) * c := by ring
    _ ≤ (3 * V + 1) * c := le_rfl

private lemma efLayerZeroStepU_outer_bound (n V c : Nat) :
    n * ((3 * V + 1) * c) + (n * (2 * c) + (n + 1) * c) ≤ (n + 1) * (3 * V + 4) * c := by
  have hp : n * (3 * V + 1) + (n * 2 + (n + 1)) ≤ (n + 1) * (3 * V + 4) := by
    have hl : n * (3 * V + 1) + (n * 2 + (n + 1)) = 3 * (n * V) + 4 * n + 1 := by ring
    have hr : (n + 1) * (3 * V + 4) = 3 * (n * V) + 4 * n + 3 * V + 4 := by ring
    omega
  calc n * ((3 * V + 1) * c) + (n * (2 * c) + (n + 1) * c)
      = (n * (3 * V + 1) + (n * 2 + (n + 1))) * c := by ring
    _ ≤ (n + 1) * (3 * V + 4) * c := Nat.mul_le_mul_right c hp

/-- `EqvRes`-wrapped version of `efSumAllZero`. -/
noncomputable def eqvSumAllZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {s : WireSum} (hs : s.Valid c wZero) (zeroIdx : Nat → Nat)
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length),
      ctx.b.HasLine (zeroIdx j) (efIff (varAt (s.elems[j]'hj)) (varAt wZero))) :
    EqvRes ctx (efIff (varAt s.out) (varAt wZero))
      ((s.elems.length + 1) * cLtwStep) ((s.elems.length + 1) * cLtwSymM 41) :=
  let hb := efSumAllZero_bounds ctx gw0 hs zeroIdx hZ
  EqvRes.ofWP (efSumAllZero ctx gw0 hs zeroIdx hZ)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

private lemma efLayerZeroStepU_mv_gate {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    (hExt : CircExtends st.cOut c) (t u : Fin (ltwVerts F)) (i : Fin n)
    {j : Nat} (hj : j < ltwVerts F)
    (hjE : j < (((st.shared.steps t.val t.isLt t.isLt).mv i).cols u).sum.elems.length) :
    IsGateAt c
      ((((st.shared.steps t.val t.isLt t.isLt).mv i).cols u).sum.elems[j]'hjE)
      (.and (st.shared.sWires t.val (Nat.le_of_lt t.isLt) ⟨j, hj⟩)
        (z2Wire w0 w1 ((ltwToHomogSlice F (ltwVerts F)).layerWeight t i ⟨j, hj⟩ u))) := by
  let stepT := (st.shared.steps t.val t.isLt t.isLt).mono (st.sharedExt.trans hExt)
  let mvD := ((stepT.mv i).cols u).mono (stepT.mvExt i)
  have hjP : j < mvD.prods.length := by rw [← mvD.sumElems]; exact hjE
  have hg := mvD.gatesOk j hjP
  rw [finList_getD _ _ hj, finList_getD _ _ hj] at hg
  have hEl : (((st.shared.steps t.val t.isLt t.isLt).mv i).cols u).sum.elems[j]'hjE =
      mvD.prods[j]'hjP :=
    (List.getElem_of_eq mvD.sumElems.symm hjP).symm
  rw [hEl]
  exact hg

private lemma efLayerZeroStepU_zero_gate {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    {w : Nat} (t u : Fin (ltwVerts F)) (i : Fin n) (r : Fin (ltwVerts F))
    (hru : u.val ≤ r.val)
    (hg : IsGateAt c w (.and (st.shared.sWires t.val (Nat.le_of_lt t.isLt) r)
      (z2Wire w0 w1 ((ltwToHomogSlice F (ltwVerts F)).layerWeight t i r u)))) :
    IsGateAt c w (.and (st.shared.sWires t.val (Nat.le_of_lt t.isLt) r) w0) := by
  rw [layerWeight_strictUpper F t i r u hru, z2Wire_zero] at hg
  exact hg

private lemma efLayerZeroStepU_dot_gate {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    (hExt : CircExtends st.cOut c) (t u : Fin (ltwVerts F))
    {i : Nat} (hi : i < n)
    (hiE : i < ((st.shared.steps t.val t.isLt t.isLt).dots u).sum.elems.length) :
    IsGateAt c
      (((st.shared.steps t.val t.isLt t.isLt).dots u).sum.elems[i]'hiE)
      (.and (((st.shared.steps t.val t.isLt t.isLt).mv ⟨i, hi⟩).cols u).sum.out
        (xWires ⟨i, hi⟩)) := by
  let stepT := (st.shared.steps t.val t.isLt t.isLt).mono (st.sharedExt.trans hExt)
  let dotU := stepT.dots u
  have hiP : i < dotU.prods.length := by rw [← dotU.sumElems]; exact hiE
  have hg := dotU.gatesOk i hiP
  rw [finList_getD _ _ hi, finList_getD _ _ hi] at hg
  have hEl : (((st.shared.steps t.val t.isLt t.isLt).dots u).sum.elems[i]'hiE) =
      dotU.prods[i]'hiP :=
    (List.getElem_of_eq dotU.sumElems.symm hiP).symm
  rw [hEl]
  exact hg

/- Step proof for `efAllLayersZeroLoop`: `s_{t+1}[u] ↔ w0` from layer-`t` zero lines `< t`. -/
private noncomputable def efLayerZeroStepU {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (_gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (t u : Fin (ltwVerts F)) (hut : u.val < t.val + 1)
    (ihIdx : Fin (ltwVerts F) → Nat)
    (hIH : ∀ r : Fin (ltwVerts F), r.val < t.val →
      ctx.b.HasLine (ihIdx r) (efIff (varAt (st.shared.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt w0))) :
    EqvRes ctx (efIff (varAt (st.shared.sWires (t.val + 1) t.isLt u)) (varAt w0))
      ((n + 1) * (3 * ltwVerts F + 4) * cLtwStep)
      ((n + 1) * (3 * ltwVerts F + 4) * cLtwSymM 41) :=
  let V := ltwVerts F
  let stepT := st.shared.steps t.val t.isLt t.isLt
  let rMVs := wireIdxLoopSY ctx
    (fun i => if hi : i < n then efIff (varAt ((stepT.mv ⟨i, hi⟩).cols u).sum.out) (varAt w0) else .falsum)
    n ((3 * V + 1) * cLtwStep) ((3 * V + 1) * cLtwSymM 41)
    (fun ctx' i hi hPres =>
      let ik : Fin n := ⟨i, hi⟩
      let mvD := (stepT.mv ik).cols u
      let hLen : mvD.sum.elems.length = V := by
        rw [mvD.sumElems, mvD.lenEq, finList_length]
      let rEls := wireIdxLoopSY ctx'
        (fun j => if hj : j < mvD.sum.elems.length then
            efIff (varAt (mvD.sum.elems[j]'hj)) (varAt w0)
          else .falsum)
        V (2 * cLtwStep) (2 * cLtwSymM 41)
        (fun ctx'' j hj hPres' =>
          let hjE : j < mvD.sum.elems.length := hLen.symm ▸ hj
          let rj : Fin V := ⟨j, hj⟩
          let hg1 := efLayerZeroStepU_mv_gate hExt t u ik hj hjE
          let res : EqvRes ctx'' (efIff (varAt (mvD.sum.elems[j]'hjE)) (varAt w0))
              (2 * cLtwStep) (2 * cLtwSymM 41) :=
            if hrt : rj.val < t.val then
              eqvAndLeftZero ctx'' gw0 hg1 (hPres' (hPres (hIH rj hrt)))
            else
              let hg0 := efLayerZeroStepU_zero_gate t u ik rj
                (Nat.le_trans (Nat.lt_succ_iff.mp hut) (Nat.not_lt.mp hrt)) hg1
              (efWireAndZeroRight_ltw ctx'' gw0 hg0).widen
                (Nat.le_mul_of_pos_left _ (by omega))
                (Nat.le_mul_of_pos_left _ (by omega))
          res.cast (by rw [dite_eq_left hjE]))
        V le_rfl
      let rAll0 := eqvSumAllZero rEls.ctxOut gw0
        (WireSum.mono ((stepT.mvExt ik).trans (st.sharedExt.trans hExt)) mvD.sumValid)
        rEls.idxOut (fun j hj => wireIdxLoopSY_hasLine_eq rEls hLen hj)
      let res := wireIdxSY_then_eqv rEls
        (rAll0.widen (S' := (V + 1) * cLtwStep) (Y' := (V + 1) * cLtwSymM 41)
          (by rw [hLen]) (by rw [hLen]))
        (efLayerZeroStepU_inner_bound V cLtwStep) (efLayerZeroStepU_inner_bound V (cLtwSymM 41))
      res.cast (by rw [dite_eq_left hi]))
    n le_rfl
  let dotU := stepT.dots u
  let hDotLen : dotU.sum.elems.length = n := by
    rw [dotU.sumElems, dotU.lenEq, finList_length]
  let rDEls := wireIdxLoopSY rMVs.ctxOut
    (fun i => if hi : i < dotU.sum.elems.length then efIff (varAt (dotU.sum.elems[i]'hi)) (varAt w0) else .falsum)
    n (2 * cLtwStep) (2 * cLtwSymM 41)
    (fun ctx' i hi hPres =>
      let hiE : i < dotU.sum.elems.length := hDotLen.symm ▸ hi
      let hg1 := efLayerZeroStepU_dot_gate hExt t u hi hiE
      let hMV := hPres (wireIdxLoopSY_hasLine_eq rMVs rfl hi)
      (eqvAndLeftZero ctx' gw0 hg1 hMV).cast (by rw [dite_eq_left hiE]))
    n le_rfl
  let rDot0 := eqvSumAllZero rDEls.ctxOut gw0
    (WireSum.mono (st.sharedExt.trans hExt) dotU.sumValid)
    rDEls.idxOut (fun i hi => wireIdxLoopSY_hasLine_eq rDEls hDotLen hi)
  let rDot0C := (rDot0.cast (by rw [stepT.sNextEq u])).widen
    (S' := (n + 1) * cLtwStep) (Y' := (n + 1) * cLtwSymM 41)
    (by rw [hDotLen]) (by rw [hDotLen])
  let rTail := wireIdxSY_then_eqv rDEls rDot0C le_rfl le_rfl
  wireIdxSY_then_eqv rMVs rTail
    (efLayerZeroStepU_outer_bound n V cLtwStep)
    (efLayerZeroStepU_outer_bound n V (cLtwSymM 41))

/-- Result of proving layer-`t` zero-equivalences across `u < V` in `CircLayerState`. -/
structure AllLayersZeroRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} {F : NCFormula (ZMod 2) n}
    {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (t : Nat) (ht : t ≤ ltwVerts F) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Fin (ltwVerts F) → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasZero : ∀ u : Fin (ltwVerts F), u.val < t →
    ctxOut.b.HasLine (idxOut u) (efIff (varAt (st.shared.sWires t ht u)) (varAt w0))
  stepsBound : ctxOut.b.steps.length ≤
    ctx.b.steps.length + t * (ltwVerts F * ((n + 1) * (3 * ltwVerts F + 4) * cLtwStep))
  symBound : efLinesSymbolSum ctxOut.b.lines ≤
    efLinesSymbolSum ctx.b.lines + t * (ltwVerts F * ((n + 1) * (3 * ltwVerts F + 4) * cLtwSymM 41))

private lemma efAllLayersZero_bound {t V S a b c : Nat} (ht : t + 1 ≤ V)
    (hb : b ≤ a + t * (V * S)) (hc : c ≤ b + (t + 1) * S) :
    c ≤ a + (t + 1) * (V * S) := by
  have hle : (t + 1) * S ≤ V * S := Nat.mul_le_mul_right S ht
  rw [Nat.succ_mul]
  omega

/-- Prove `s_t[v] ↔ w0` across all `t ≤ V` inside `EF` (`WireCtx`). -/
noncomputable def efAllLayersZeroLoop {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c) :
    ∀ (t : Nat) (ht : t ≤ ltwVerts F), AllLayersZeroRes ctx st t ht
  | 0, _ =>
      { ctxOut := ctx
        idxOut := fun _ => 0
        preserve := fun h => h
        hasZero := fun _ hu => absurd hu (Nat.not_lt_zero _)
        stepsBound := by simp
        symBound := by simp }
  | t + 1, ht =>
      let ih := efAllLayersZeroLoop ctx gw0 gw1 st hExt t (Nat.le_of_succ_le ht)
      let V := ltwVerts F
      let tf : Fin V := ⟨t, ht⟩
      let S := (n + 1) * (3 * V + 4) * cLtwStep
      let Y := (n + 1) * (3 * V + 4) * cLtwSymM 41
      let rUs := wireIdxLoopSY ih.ctxOut
        (fun u => if hu : u < t + 1 then
            efIff (varAt (st.shared.sWires (t + 1) ht ⟨u, Nat.lt_of_lt_of_le hu ht⟩)) (varAt w0)
          else .falsum)
        (t + 1) S Y
        (fun ctx' u hu hPres =>
          let uf : Fin V := ⟨u, Nat.lt_of_lt_of_le hu ht⟩
          (efLayerZeroStepU ctx' gw0 gw1 st hExt tf uf hu ih.idxOut
            (fun r hr => hPres (ih.hasZero r hr))).cast (by rw [dite_eq_left hu]))
        (t + 1) le_rfl
      { ctxOut := rUs.ctxOut
        idxOut := fun u => rUs.idxOut u.val
        preserve := fun h => rUs.preserve (ih.preserve h)
        hasZero := fun u hu => wireIdxLoopSY_hasLine_eq rUs rfl hu
        stepsBound := efAllLayersZero_bound ht ih.stepsBound rUs.stepsBound
        symBound := efAllLayersZero_bound ht ih.symBound rUs.symBound }

/- Inverse-series basis identity for `ltwEABP F`. -/
private lemma ltwEpsBasis {n : Nat} (F : NCFormula (ZMod 2) n) (v r : Fin (ltwVerts F)) :
    (∑ u : Fin (ltwVerts F),
      (EABP.invSeries (ltwEABP F).epsMat) r u * (1 - (ltwEABP F).epsMat) u v) =
      if r = v then 1 else 0 := by
  rw [← Matrix.mul_apply, EABP.invSeries_mul_one_sub (EABP.epsMat_strictUpper _),
    Matrix.one_apply]

/-- `EqvRes`-wrapped version of `efZ2GridBasis`. -/
noncomputable def eqvZ2GridBasis {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c) (r0 : Fin R)
    (hBasis : ∀ r : Fin R, (∑ u : Fin C, X r u * y u) = if r = r0 then 1 else 0) :
    EqvRes ctx (efIff (varAt gm.finalDot.sum.out) (varAt (a r0)))
      ((6 * C * R + 7 * C + 3 * R + 7) * cLtwStep)
      ((6 * C * R + 7 * C + 3 * R + 7) * cLtwSymM 41) :=
  let hb := efZ2GridBasis_bounds ctx gw0 gw1 gm hExt r0 hBasis
  EqvRes.ofWP (efZ2GridBasis ctx gw0 gw1 gm hExt r0 hBasis)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

/-- `EqvRes`-wrapped version of `efSumAdd`. -/
noncomputable def eqvSumAdd {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {s1 s2 sSum : WireSum} (h1 : s1.Valid c wZero) (h2 : s2.Valid c wZero) (hS : sSum.Valid c wZero)
    (hlen12 : s1.elems.length = s2.elems.length)
    (hlenS : sSum.elems.length = s1.elems.length)
    (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < sSum.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (sSum.elems[j]'hj))
          (efXor (varAt (s1.elems[j]'(by omega))) (varAt (s2.elems[j]'(by omega)))))) :
    EqvRes ctx (efIff (varAt sSum.out) (efXor (varAt s1.out) (varAt s2.out)))
      ((s1.elems.length + 1) * cLtwStep) ((s1.elems.length + 1) * cLtwSymM 41) :=
  let hb := efSumAdd_bounds ctx gw0 h1 h2 hS hlen12 hlenS idx hEq
  EqvRes.ofWP (efSumAdd ctx gw0 h1 h2 hS hlen12 hlenS idx hEq)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

/-- `EqvRes`-wrapped version of `efSumSingleTerm`. -/
noncomputable def eqvSumSingleTerm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {s : WireSum} (hs : s.Valid c wZero) (k : Nat) (hk : k < s.elems.length)
    (tgt : Nat) (idx : Nat → Nat)
    (hT : ctx.b.HasLine (idx k) (efIff (varAt (s.elems[k]'hk)) (varAt tgt)))
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length), j ≠ k →
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt wZero))) :
    EqvRes ctx (efIff (varAt s.out) (varAt tgt))
      ((s.elems.length + 1) * cLtwStep) ((s.elems.length + 1) * cLtwSymM 41) :=
  let hb := efSumSingleTerm_bounds ctx gw0 hs k hk tgt idx hT hZ
  EqvRes.ofWP (efSumSingleTerm ctx gw0 hs k hk tgt idx hT hZ)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

/- Helper A1 for `efLineA`: `(zSingle v).out ↔ (gmEps v).gm.finalDot.sum.out ⊕ (gmEpsDiff v).sum.out`. -/
private noncomputable def efLineA_add {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat} {w1 : Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) :
    EqvRes ctx
      (efIff (varAt (st.zSingle v).out)
        (efXor (varAt (st.gmEps v).gm.finalDot.sum.out) (varAt (st.gmEpsDiff v).sum.out)))
      ((2 * ltwVerts F + 1) * cLtwStep) ((2 * ltwVerts F + 1) * cLtwSymM 41) :=
  let V := ltwVerts F
  let gmE := st.gmEps v
  let dDiff := st.gmEpsDiff v
  let zS := st.zSingle v
  have hLen12 : gmE.gm.finalDot.sum.elems.length = dDiff.sum.elems.length := by
    rw [gmE.gm.finalDot.sumElems, gmE.gm.finalDot.lenEq, dDiff.sumElems, dDiff.lenEq,
      finList_length, finList_length]
  have hLenS : zS.elems.length = gmE.gm.finalDot.sum.elems.length := by
    rw [st.zSingleElems, st.zSingleLen, gmE.gm.finalDot.sumElems, gmE.gm.finalDot.lenEq,
      finList_length]
  let addTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    if hj : j < zS.elems.length then
      efIff (varAt (zS.elems[j]'hj))
        (efXor (varAt (gmE.gm.finalDot.sum.elems[j]'(by omega)))
          (varAt (dDiff.sum.elems[j]'(by omega))))
    else .falsum
  let rAddEls := wireIdxLoopSY ctx addTgt V cLtwStep (cLtwSymM 41)
    (fun ctx' j hj _ => by
      have hjZ : j < zS.elems.length := by rw [st.zSingleElems, st.zSingleLen]; exact hj
      dsimp only [addTgt]; simp only [hjZ, ↓reduceDIte]
      let uj : Fin V := ⟨j, hj⟩
      have hg := (st.zSingleGates v uj).mono hExt
      have hX : (st.zSingleXors v).getD j 0 = zS.elems[j]'hjZ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [st.zSingleLen]; exact hj)]
        simp only [Option.getD_some, zS, st.zSingleElems]
      have hp1 : gmE.gm.finalDot.prods.getD j 0 = gmE.gm.finalDot.sum.elems[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [gmE.gm.finalDot.lenEq, finList_length]; exact hj)]
        simp only [Option.getD_some, gmE.gm.finalDot.sumElems]
      have hp2 : dDiff.prods.getD j 0 = dDiff.sum.elems[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [dDiff.lenEq, finList_length]; exact hj)]
        simp only [Option.getD_some, dDiff.sumElems]
      have hg' : IsGateAt c (zS.elems[j]'hjZ)
          (.xor (gmE.gm.finalDot.sum.elems[j]'(by omega)) (dDiff.sum.elems[j]'(by omega))) := by
        rw [← hX, ← hp1, ← hp2]; exact hg
      exact EqvRes.ofWP (efUnfoldGate ctx' hg') (Nat.zero_le _) (Nat.zero_le _))
    V le_rfl
  have hAddEq : ∀ (j : Nat) (hj : j < zS.elems.length),
      rAddEls.ctxOut.b.HasLine (rAddEls.idxOut j)
        (efIff (varAt (zS.elems[j]'hj))
          (efXor (varAt (gmE.gm.finalDot.sum.elems[j]'(by omega)))
            (varAt (dDiff.sum.elems[j]'(by omega))))) := fun j hj => by
    have hjV : j < V := by rw [st.zSingleElems, st.zSingleLen] at hj; exact hj
    have h1 := rAddEls.hasLine j hjV
    dsimp only [addTgt] at h1
    simpa [hj] using h1
  let rAdd := eqvSumAdd rAddEls.ctxOut gw0 (gmE.gm.finalDot.mono (gmE.ext.trans hExt)).sumValid
    (dDiff.mono hExt).sumValid (WireSum.mono hExt (st.zSingleValid v))
    hLen12 hLenS rAddEls.idxOut hAddEq
  let wp : WirePushed ctx
      (efIff (varAt zS.out) (efXor (varAt gmE.gm.finalDot.sum.out) (varAt dDiff.sum.out))) :=
    { out := rAdd.w.out
      idx := rAdd.w.idx
      hasTarget := rAdd.w.hasTarget
      preserve := fun h => rAdd.w.preserve (rAddEls.preserve h)
      stepDelta := (2 * V + 1) * cLtwStep
      symDelta := (2 * V + 1) * cLtwSymM 41
      stepsBound := by
        have h1 := rAddEls.stepsBound; have h2 := rAdd.w.stepsBound
        have h3 : rAdd.w.stepDelta ≤ (V + 1) * cLtwStep := by
          simpa [DotVecAt.sumElems, DotVecAt.lenEq, finList_length] using rAdd.hs
        have hid : V * cLtwStep + (V + 1) * cLtwStep = (2 * V + 1) * cLtwStep := by ring
        omega
      symBound := by
        have h1 := rAddEls.symBound; have h2 := rAdd.w.symBound
        have h3 : rAdd.w.symDelta ≤ (V + 1) * cLtwSymM 41 := by
          simpa [DotVecAt.sumElems, DotVecAt.lenEq, finList_length] using rAdd.hy
        have hid : V * cLtwSymM 41 + (V + 1) * cLtwSymM 41 = (2 * V + 1) * cLtwSymM 41 := by ring
        omega }
  EqvRes.ofWP wp le_rfl le_rfl

/- Helper A2 for `efLineA`: `(zSingle v).out ↔ st.z v`. -/
private noncomputable def efLineA_sing {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) :
    EqvRes ctx (efIff (varAt (st.zSingle v).out) (varAt (st.z v)))
      ((6 * ltwVerts F + 1) * cLtwStep) ((6 * ltwVerts F + 1) * cLtwSymM 41) :=
  let V := ltwVerts F
  let E := ltwEABP F
  let gmE := st.gmEps v
  let dDiff := st.gmEpsDiff v
  let zS := st.zSingle v
  let singTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    if hj : j < zS.elems.length then
      efIff (varAt (zS.elems[j]'hj)) (varAt (if j = v.val then st.z v else w0))
    else .falsum
  let rSingEls := wireIdxLoopSY ctx singTgt V (5 * cLtwStep) (5 * cLtwSymM 41)
    (fun ctx' j hj _ => by
      have hjZ : j < zS.elems.length := by rw [st.zSingleElems, st.zSingleLen]; exact hj
      dsimp only [singTgt]; simp only [hjZ, ↓reduceDIte]
      let uj : Fin V := ⟨j, hj⟩
      have hgXor := (st.zSingleGates v uj).mono hExt
      have hX : (st.zSingleXors v).getD j 0 = zS.elems[j]'hjZ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [st.zSingleLen]; exact hj)]
        simp only [Option.getD_some, zS, st.zSingleElems]
      have hP1Lt : j < gmE.gm.finalDot.prods.length := by
        rw [gmE.gm.finalDot.lenEq, finList_length]; exact hj
      have hP2Lt : j < dDiff.prods.length := by rw [dDiff.lenEq, finList_length]; exact hj
      have hg1 := ((gmE.gm.finalDot.mono (gmE.ext.trans hExt)).gatesOk j hP1Lt)
      have hg2 := (dDiff.mono hExt).gatesOk j hP2Lt
      have hx1 : (finList fun u => (gmE.mv.cols u).sum.out).getD j 0 = st.z uj := by
        simp [finList, List.getD_eq_getElem?_getD, V, hj, uj, gmE.mvColOut, CircLayerState.z]
      have hx2 : (finList fun u => (st.mvZ.cols u).sum.out).getD j 0 = st.z uj := by
        simp [finList, List.getD_eq_getElem?_getD, V, hj, uj, CircLayerState.z]
      have hy1 : (finList fun u => z2Wire w0 w1 ((1 - E.epsMat) u v)).getD j 0 =
          z2Wire w0 w1 ((1 - E.epsMat) uj v) := by
        simp [finList, List.getD_eq_getElem?_getD, V, E, hj, uj]
      have hy2 : (finList fun u => z2Wire w0 w1 (E.eps u v)).getD j 0 =
          z2Wire w0 w1 (E.eps uj v) := by
        simp [finList, List.getD_eq_getElem?_getD, V, E, hj, uj]
      rw [hx1, hy1] at hg1
      rw [hx2, hy2] at hg2
      have hp1 : gmE.gm.finalDot.prods.getD j 0 = gmE.gm.finalDot.prods[j]'hP1Lt := by
        simp [List.getD_eq_getElem?_getD, hP1Lt]
      have hp2 : dDiff.prods.getD j 0 = dDiff.prods[j]'hP2Lt := by
        simp [List.getD_eq_getElem?_getD, hP2Lt]
      rw [hX, hp1, hp2] at hgXor
      by_cases hjv : j = v.val
      · simp only [hjv, ↓reduceIte]
        have huv : uj = v := Fin.ext hjv
        subst huv
        have h1Mat : (1 - E.epsMat) uj uj = 1 := by
          simp [Matrix.sub_apply, EABP.epsMat, E.eps_upper uj uj le_rfl]
        have h0Mat : E.eps uj uj = 0 := E.eps_upper uj uj le_rfl
        rw [h1Mat] at hg1
        rw [h0Mat] at hg2
        have hzw1 : z2Wire w0 w1 (1 : ZMod 2) = w1 := by simp [z2Wire]
        have hzw0 : z2Wire w0 w1 (0 : ZMod 2) = w0 := by simp [z2Wire]
        rw [hzw1] at hg1
        rw [hzw0] at hg2
        let e1 := efWireAndOneRight_ltw ctx' gw1 hg1
        let e2 := efWireAndZeroRight_ltw e1.w.out gw0 hg2
        let rUn := eqvXorRightZero e2.w.out gw0 hgXor e2.w.hasTarget
        let eTr := eqvTrans rUn.w.out rUn.w.hasTarget (rUn.w.preserve (e2.w.preserve e1.w.hasTarget))
        exact ((e1.bind (e2.bind (rUn.bind eTr))).widen (by omega) (by omega))
      · simp only [hjv, ↓reduceIte]
        have hne : uj ≠ v := fun h => hjv (congrArg Fin.val h)
        have hEqMat : (1 - E.epsMat) uj v = E.eps uj v := by
          simp only [Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, zero_sub, EABP.epsMat,
            Matrix.of_apply]
          have hd : ∀ x : ZMod 2, -x = x := by decide
          exact hd _
        rw [hEqMat] at hg1
        let eRa := eqvRefl ctx' (st.z uj)
        let eRb := eqvRefl eRa.w.out (z2Wire w0 w1 (E.eps uj v))
        let eCong := eqvAndCongr eRb.w.out hg1 hg2 (eRb.w.preserve eRa.w.hasTarget) eRb.w.hasTarget
        let eZero := eqvXorSelfPairZero eCong.w.out gw0 hgXor eCong.w.hasTarget
        exact ((eRa.bind (eRb.bind (eCong.bind eZero))).widen (by omega) (by omega)))
    V le_rfl
  have hT : rSingEls.ctxOut.b.HasLine (rSingEls.idxOut v.val)
      (efIff (varAt (zS.elems[v.val]'(by rw [st.zSingleElems, st.zSingleLen]; exact v.isLt)))
        (varAt (st.z v))) := by
    have h1 := rSingEls.hasLine v.val v.isLt
    have hvZ : v.val < zS.elems.length := by rw [st.zSingleElems, st.zSingleLen]; exact v.isLt
    dsimp only [singTgt] at h1
    simp only [hvZ, ↓reduceDIte, ↓reduceIte] at h1
    exact h1
  have hZ : ∀ (j : Nat) (hj : j < zS.elems.length), j ≠ v.val →
      rSingEls.ctxOut.b.HasLine (rSingEls.idxOut j)
        (efIff (varAt (zS.elems[j]'hj)) (varAt w0)) := fun j hj hjne => by
    have hjV : j < V := by rw [st.zSingleElems, st.zSingleLen] at hj; exact hj
    have h1 := rSingEls.hasLine j hjV
    dsimp only [singTgt] at h1
    simp only [hj, ↓reduceDIte, hjne, ↓reduceIte] at h1
    exact h1
  let rSing := eqvSumSingleTerm rSingEls.ctxOut gw0 (WireSum.mono hExt (st.zSingleValid v))
    v.val (by rw [st.zSingleElems, st.zSingleLen]; exact v.isLt) (st.z v) rSingEls.idxOut hT hZ
  let wp : WirePushed ctx (efIff (varAt zS.out) (varAt (st.z v))) :=
    { out := rSing.w.out
      idx := rSing.w.idx
      hasTarget := rSing.w.hasTarget
      preserve := fun h => rSing.w.preserve (rSingEls.preserve h)
      stepDelta := (6 * V + 1) * cLtwStep
      symDelta := (6 * V + 1) * cLtwSymM 41
      stepsBound := by
        have h1 := rSingEls.stepsBound; have h2 := rSing.w.stepsBound
        have h3 : rSing.w.stepDelta ≤ (V + 1) * cLtwStep := by
          simpa [st.zSingleElems, st.zSingleLen] using rSing.hs
        have hid : V * (5 * cLtwStep) + (V + 1) * cLtwStep = (6 * V + 1) * cLtwStep := by ring
        omega
      symBound := by
        have h1 := rSingEls.symBound; have h2 := rSing.w.symBound
        have h3 : rSing.w.symDelta ≤ (V + 1) * cLtwSymM 41 := by
          simpa [st.zSingleElems, st.zSingleLen] using rSing.hy
        have hid : V * (5 * cLtwSymM 41) + (V + 1) * cLtwSymM 41 = (6 * V + 1) * cLtwSymM 41 := by
          ring
        omega }
  EqvRes.ofWP wp le_rfl le_rfl

/-- Prove `Line A`: `z[v] ↔ sigma[v] ⊕ (gmEpsDiff v).sum.out` inside `EF`. -/
noncomputable def efLineA {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) :
    EqvRes ctx
      (efIff (varAt (st.z v)) (efXor (varAt (st.sigma v).out) (varAt (st.gmEpsDiff v).sum.out)))
      (23 * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (23 * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  let rBas := eqvZ2GridBasis ctx gw0 gw1 (st.gmEps v).gm ((st.gmEps v).ext.trans hExt) v
    (ltwEpsBasis F v)
  let rAdd := efLineA_add rBas.w.out gw0 st hExt v
  let rSing := efLineA_sing rAdd.w.out gw0 gw1 st hExt v
  let rS1 := efFormIffSymm rSing.w.out rSing.w.hasTarget (by simp) (by simp)
  let rS2 := efFormIffTrans rS1.out rS1.hasTarget
    (rS1.preserve (rSing.w.preserve rAdd.w.hasTarget))
    (by simp) (by simp) (by simp [efXor, FregeFormula.neg, FregeFormula.formSize])
  let rRf := efWireRefl rS2.out (st.gmEpsDiff v).sum.out
  let hBasKeep := rRf.preserve (rS2.preserve (rS1.preserve (rSing.w.preserve
    (rAdd.w.preserve rBas.w.hasTarget))))
  let rCg := efFormXorCongr rRf.out hBasKeep rRf.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rEnd := efFormIffTrans rCg.out (rCg.preserve (rRf.preserve rS2.hasTarget)) rCg.hasTarget
    (by simp)
    (by simp [efXor, FregeFormula.neg, FregeFormula.formSize])
    (by simp [efXor, FregeFormula.neg, FregeFormula.formSize])
  let rTail := rS1.bind (rS2.bind (rRf.bind (rCg.bind rEnd)))
  have hTailS : rTail.stepDelta ≤ cLtwStep := by
    have hs : rTail.stepDelta = 5 * cSchemaStep := by
      dsimp only [rTail]; simp only [WirePushed.stepDelta_bind]
      have h1 : rS1.stepDelta = cSchemaStep := (efFormIffSymm_deltas _ _ _ _).1
      have h2 : rS2.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h3 : rRf.stepDelta = cSchemaStep := rfl
      have h4 : rCg.stepDelta = cSchemaStep := (efFormXorCongr_deltas' _ _ _ _ _ _ _).1
      have h5 : rEnd.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      rw [h1, h2, h3, h4, h5]; ring
    exact le_trans (by rw [hs]; omega : rTail.stepDelta ≤ 9 * cSchemaStep) nine_cSchemaStep_le_cLtw
  have hTailY : rTail.symDelta ≤ cLtwSymM 41 := by
    have hs : rTail.symDelta = 5 * cWireSym := by
      dsimp only [rTail]; simp only [WirePushed.symDelta_bind]
      have h1 : rS1.symDelta = cWireSym := (efFormIffSymm_deltas _ _ _ _).2
      have h2 : rS2.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h3 : rRf.symDelta = cWireSym := rfl
      have h4 : rCg.symDelta = cWireSym := (efFormXorCongr_deltas' _ _ _ _ _ _ _).2
      have h5 : rEnd.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      rw [h1, h2, h3, h4, h5]; ring
    exact le_trans (by rw [hs]; omega : rTail.symDelta ≤ 9 * cWireSym) nine_cWireSym_le_cLtw
  let eTail : EqvRes rSing.w.out
      (efIff (varAt (st.z v))
        (efXor (varAt (st.sigma v).out) (varAt (st.gmEpsDiff v).sum.out)))
      cLtwStep (cLtwSymM 41) :=
    EqvRes.ofWP rTail hTailS hTailY
  have hAllS : (6 * V * V + 7 * V + 3 * V + 7) + (2 * V + 1) + (6 * V + 1) + 1 ≤
      23 * (V + 1) ^ 2 := by
    have hlin : (6 * V * V + 7 * V + 3 * V + 7) + (2 * V + 1) + (6 * V + 1) + 1 =
        6 * (V * V) + 18 * V + 10 := by ring
    have hV2 : 23 * (V + 1) ^ 2 = 23 * (V * V) + 46 * V + 23 := by ring
    rw [hlin, hV2]; omega
  (rBas.bind (rAdd.bind (rSing.bind eTail))).widen
    (by
      calc (6 * V * V + 7 * V + 3 * V + 7) * cLtwStep +
            ((2 * V + 1) * cLtwStep + ((6 * V + 1) * cLtwStep + cLtwStep))
          = ((6 * V * V + 7 * V + 3 * V + 7) + (2 * V + 1) + (6 * V + 1) + 1) * cLtwStep := by
            ring
        _ ≤ 23 * (V + 1) ^ 2 * cLtwStep := Nat.mul_le_mul_right _ hAllS)
    (by
      calc (6 * V * V + 7 * V + 3 * V + 7) * cLtwSymM 41 +
            ((2 * V + 1) * cLtwSymM 41 + ((6 * V + 1) * cLtwSymM 41 + cLtwSymM 41))
          = ((6 * V * V + 7 * V + 3 * V + 7) + (2 * V + 1) + (6 * V + 1) + 1) *
              cLtwSymM 41 := by ring
        _ ≤ 23 * (V + 1) ^ 2 * cLtwSymM 41 := Nat.mul_le_mul_right _ hAllS)

/-! ### Section 4b: Tail Shift, Line B, Vertex DP, Acceptance Grid, and Embedding Bridge -/

/-- `EqvRes`-wrapped version of `efSumTailShift`. -/
noncomputable def eqvSumTailShift {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 headW lastW iZ : Nat} (gw0 : IsGateAt c w0 .const0)
    {s1 s2 : WireSum} (hs1 : s1.Valid c w0) (hs2 : s2.Valid c w0) (rest : List Nat)
    (he1 : s1.elems = headW :: rest) (he2 : s2.elems = rest ++ [lastW])
    (hZ : ctx.b.HasLine iZ (efIff (varAt lastW) (varAt w0))) :
    EqvRes ctx (efIff (varAt s1.out) (efXor (varAt headW) (varAt s2.out)))
      ((rest.length + 3) * cLtwStep) ((rest.length + 3) * cLtwSymM 41) :=
  let hb := efSumTailShift_bounds ctx gw0 hs1 hs2 rest he1 he2 hZ
  EqvRes.ofWP (efSumTailShift ctx gw0 hs1 hs2 rest he1 he2 hZ)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

/-- `EqvRes`-wrapped version of `efSumSameElems`. -/
noncomputable def eqvSumSameElems {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {s1 s2 : WireSum} (h1 : s1.Valid c wZero) (h2 : s2.Valid c wZero) (heq : s1.elems = s2.elems) :
    EqvRes ctx (efIff (varAt s1.out) (varAt s2.out))
      ((s1.elems.length + 1) * (2 * cLtwStep)) ((s1.elems.length + 1) * (2 * cLtwSymM 41)) :=
  let hb := efSumSameElems_bounds ctx h1 h2 heq
  EqvRes.ofWP (efSumSameElems ctx h1 h2 heq)
    (le_trans hb.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 cRuleStep_le_cLtw)))
    (le_trans hb.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 cRuleSym_le_cLtw)))

/-- `EqvRes`-wrapped version of `efSumScaleRight`. -/
noncomputable def eqvSumScaleRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (cWire : Nat) {sX sXC : WireSum} (hX : sX.Valid c wZero) (hXC : sXC.Valid c wZero)
    (hlen : sXC.elems.length = sX.elems.length) (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < sXC.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (sXC.elems[j]'hj)) (efAnd (varAt (sX.elems[j]'(by omega))) (varAt cWire)))) :
    EqvRes ctx (efIff (varAt sXC.out) (efAnd (varAt sX.out) (varAt cWire)))
      ((sXC.elems.length + 1) * cLtwStep) ((sXC.elems.length + 1) * cLtwSymM 41) :=
  let hb := efSumScaleRight_bounds ctx gw0 cWire hX hXC hlen idx hEq
  EqvRes.ofWP (efSumScaleRight ctx gw0 cWire hX hXC hlen idx hEq)
    (le_trans (by rw [hlen]; exact hb.1) (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans (by rw [hlen]; exact hb.2) (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

/-- `EqvRes`-wrapped version of `efSumCongr`. -/
noncomputable def eqvSumCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {s1 s2 : WireSum} (h1 : s1.Valid c wZero) (h2 : s2.Valid c wZero)
    (hlen : s1.elems.length = s2.elems.length) (eqIdx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < s1.elems.length),
      ctx.b.HasLine (eqIdx j)
        (efIff (varAt (s1.elems[j]'hj)) (varAt (s2.elems[j]'(by omega))))) :
    EqvRes ctx (efIff (varAt s1.out) (varAt s2.out))
      ((s1.elems.length + 1) * cLtwStep) ((s1.elems.length + 1) * cLtwSymM 41) :=
  let hb := efSumCongr_bounds ctx h1 h2 hlen eqIdx hEq
  EqvRes.ofWP (efSumCongr ctx h1 h2 hlen eqIdx hEq)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

/-- `EqvRes`-wrapped version of `efSumTwoTerms`. -/
noncomputable def eqvSumTwoTerms {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    (t1 t2 : Nat) {s : WireSum} (hs : s.Valid c w0)
    (k1 k2 : Nat) (h12 : k1 < k2) (hk2 : k2 < s.elems.length) (idx : Nat → Nat)
    (hEq1 : ctx.b.HasLine (idx k1) (efIff (varAt (s.elems[k1]'(by omega))) (varAt t1)))
    (hEq2 : ctx.b.HasLine (idx k2) (efIff (varAt (s.elems[k2]'(by omega))) (varAt t2)))
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length), j ≠ k1 → j ≠ k2 →
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt w0))) :
    EqvRes ctx (efIff (varAt s.out) (efXor (varAt t1) (varAt t2)))
      ((s.elems.length + 1) * cLtwStep) ((s.elems.length + 1) * cLtwSymM 41) :=
  let hb := efSumTwoTerms_bounds ctx gw0 t1 t2 hs k1 k2 h12 hk2 idx hEq1 hEq2 hZ
  EqvRes.ofWP (efSumTwoTerms ctx gw0 t1 t2 hs k1 k2 h12 hk2 idx hEq1 hEq2 hZ)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

/-- `EqvRes`-wrapped version of `efWireGridComm`. -/
noncomputable def eqvWireGridComm {n ext0 C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {g : WireGrid C} (hg : g.Valid c wZero) :
    EqvRes ctx (efIff (varAt g.rowTotOut) (varAt g.colTot.out))
      ((g.depth + 1) * ((C + 3) * cLtwStep)) ((g.depth + 1) * ((C + 3) * cLtwSymM 41)) :=
  let hb := efWireGridComm_bounds ctx gw0 hg
  EqvRes.ofWP (efWireGridComm ctx gw0 hg)
    (le_trans hb.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cRuleStep_le_cLtw)))
    (le_trans hb.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cRuleSym_le_cLtw)))

/-- `EqvRes`-wrapped version of `efZ2GridEq`. -/
noncomputable def eqvZ2GridEq {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X1 X2 : Fin R → Fin C → ZMod 2}
    {c1 c2 : CircBuilder (n + ext0)}
    {mv1 : Z2MatVecRes c1 w0 w1 a X1} {mv2 : Z2MatVecRes c2 w0 w1 a X2}
    {y1 y2 : Fin C → ZMod 2}
    (gm1 : Z2GridMulRes c1 w0 w1 mv1 y1) (gm2 : Z2GridMulRes c2 w0 w1 mv2 y2)
    (hExt1 : CircExtends gm1.cOut c) (hExt2 : CircExtends gm2.cOut c)
    (hMatEq : ∀ r : Fin R, (∑ u : Fin C, X1 r u * y1 u) = (∑ u : Fin C, X2 r u * y2 u)) :
    EqvRes ctx (efIff (varAt gm1.finalDot.sum.out) (varAt gm2.finalDot.sum.out))
      ((12 * C * R + 14 * C + 6 * R + 14) * cLtwStep)
      ((12 * C * R + 14 * C + 6 * R + 14) * cLtwSymM 41) :=
  let hb := efZ2GridEq_bounds ctx gw0 gw1 gm1 gm2 hExt1 hExt2 hMatEq
  EqvRes.ofWP (efZ2GridEq ctx gw0 gw1 gm1 gm2 hExt1 hExt2 hMatEq)
    (le_trans hb.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hb.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))

private lemma ltwLinBasis {n : Nat} (F : NCFormula (ZMod 2) n) (i : Fin n)
    (v r : Fin (ltwVerts F)) :
    (∑ u : Fin (ltwVerts F), (EABP.invSeries (ltwEABP F).epsMat) r u * (ltwEABP F).lin i u v) =
      ∑ u : Fin (ltwVerts F),
        ((EABP.invSeries (ltwEABP F).epsMat * Matrix.of ((ltwEABP F).lin i)) r u) *
          (if u = v then 1 else 0) := by
  simp only [mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.mul_apply, Matrix.of_apply]

private lemma wireGrid_depth_eq_rowSums_length {C : Nat} (g : WireGrid C) :
    g.depth = g.rowSums.length := by
  induction g <;> simp [WireGrid.depth, WireGrid.rowSums, *]

/-- Tail shift: `sigma[v] ↔ s₀[v] ⊕ sigmaPlus[v]` given `s_V[v] ↔ w0`. -/
noncomputable def efTailShift {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {w1 : Nat} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) {iV : Nat}
    (hV0 : ctx.b.HasLine iV (efIff (varAt (st.shared.sWires (ltwVerts F) le_rfl v)) (varAt w0))) :
    EqvRes ctx
      (efIff (varAt (st.sigma v).out)
        (efXor (varAt (st.shared.sWires 0 (Nat.zero_le _) v)) (varAt (st.sigmaPlus v).out)))
      (2 * (ltwVerts F + 1) * cLtwStep) (2 * (ltwVerts F + 1) * cLtwSymM 41) :=
  let V := ltwVerts F
  have h2V : 2 ≤ V := two_le_ltwVerts F
  let rest : List Nat := List.ofFn fun k : Fin (V - 1) =>
    st.shared.sWires (k.val + 1) (by omega) v
  have hRLen : rest.length = V - 1 := by simp [rest]
  have he1 : (st.sigma v).elems = st.shared.sWires 0 (Nat.zero_le V) v :: rest := by
    apply List.ext_getElem
    · simp [st.sigmaElems, finList_length, hRLen]; omega
    · intro i h1 h2
      rcases i with _ | j
      · simp [st.sigmaElems, finList]
      · simp [st.sigmaElems, finList, rest]
  have he2 : (st.sigmaPlus v).elems = rest ++ [st.shared.sWires V le_rfl v] := by
    apply List.ext_getElem
    · simp [st.sigmaPlusElems, finList_length, hRLen]; omega
    · intro i h1 h2
      have hiLt : i < V := by simp [st.sigmaPlusElems, finList_length] at h1; exact h1
      by_cases hi : i < V - 1
      · simp [st.sigmaPlusElems, finList, rest, List.getElem_append_left, hi]
      · have hiEq : i = V - 1 := by omega
        subst hiEq
        simp [st.sigmaPlusElems, finList, rest, List.getElem_append_right,
          show (V - 1) + 1 = V by omega]
  let rSh := eqvSumTailShift ctx gw0 (WireSum.mono hExt (st.sigmaValid v))
    (WireSum.mono hExt (st.sigmaPlusValid v)) rest he1 he2 hV0
  rSh.widen
    (by
      have h : rest.length + 3 ≤ 2 * (V + 1) := by rw [hRLen]; omega
      exact Nat.mul_le_mul_right _ h)
    (by
      have h : rest.length + 3 ≤ 2 * (V + 1) := by rw [hRLen]; omega
      exact Nat.mul_le_mul_right _ h)

private lemma eqvGridSumToColTot_bound (R C c : Nat) :
    R * (2 * (C + 1) * c) + ((R + 1) * c + ((R + 1) * (C + 3) * c + c)) ≤
      (R + 1) * (3 * C + 6) * c := by
  have hid : R * (2 * (C + 1)) + ((R + 1) + (R + 1) * (C + 3) + 1) ≤ (R + 1) * (3 * C + 6) := by
    have hl : R * (2 * (C + 1)) + ((R + 1) + (R + 1) * (C + 3) + 1) =
        3 * (R * C) + 6 * R + C + 5 := by ring
    have hr : (R + 1) * (3 * C + 6) = 3 * (R * C) + 6 * R + 3 * C + 6 := by ring
    omega
  calc R * (2 * (C + 1) * c) + ((R + 1) * c + ((R + 1) * (C + 3) * c + c))
      = (R * (2 * (C + 1)) + ((R + 1) + (R + 1) * (C + 3) + 1)) * c := by ring
    _ ≤ (R + 1) * (3 * C + 6) * c := Nat.mul_le_mul_right c hid

private lemma grid_toRowSum_getElem {C : Nat} (g : WireGrid C) {k : Nat}
    (hk : k < g.rowSums.length) (hkT : k < g.toRowSum.elems.length) :
    g.rowSums[k].out = g.toRowSum.elems[k]'hkT := by
  rw [List.getElem_of_eq (WireGrid.toRowSum_elems g)]; simp

/-- Generic `WireSum` to `WireGrid.colTot` bridge (`R` rows, `C` columns). -/
noncomputable def eqvGridSumToColTot {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    (sTarget : WireSum) (hsT : sTarget.Valid c w0) (hTLen : sTarget.elems.length = R)
    (g : WireGrid C) (hgV : g.Valid c w0) (hRowLen : g.rowSums.length = R)
    (rowOrig : Fin R → WireSum) (hOrigV : ∀ k, (rowOrig k).Valid c w0)
    (hOrigCLen : ∀ k, (rowOrig k).elems.length = C)
    (hTargetEl : ∀ (k : Nat) (hk : k < sTarget.elems.length),
      sTarget.elems[k]'hk = (rowOrig ⟨k, by omega⟩).out)
    (hGridEl : ∀ (k : Nat) (hk : k < g.rowSums.length),
      g.rowSums[k].elems = (rowOrig ⟨k, by omega⟩).elems) :
    EqvRes ctx (efIff (varAt sTarget.out) (varAt g.colTot.out))
      ((R + 1) * (3 * C + 6) * cLtwStep) ((R + 1) * (3 * C + 6) * cLtwSymM 41) :=
  let hToRowLen : g.toRowSum.elems.length = R := by
    rw [WireGrid.toRowSum_elems, List.length_map, hRowLen]
  let rRows := wireIdxLoopSY ctx
    (fun k => if hk : k < sTarget.elems.length then
        efIff (varAt (sTarget.elems[k]'hk)) (varAt (g.toRowSum.elems[k]'(by omega)))
      else .falsum)
    R (2 * (C + 1) * cLtwStep) (2 * (C + 1) * cLtwSymM 41)
    (fun ctx' k hk _ =>
      let hkT : k < sTarget.elems.length := hTLen.symm ▸ hk
      let hkRS : k < g.rowSums.length := hRowLen.symm ▸ hk
      let kf : Fin R := ⟨k, hk⟩
      let rS := eqvSumSameElems ctx' (hOrigV kf)
        (WireGrid.rowSums_valid_of_valid hgV (g.rowSums[k]'hkRS) (List.getElem_mem hkRS))
        (hGridEl k hkRS).symm
      let he1 : (rowOrig kf).out = sTarget.elems[k]'hkT := (hTargetEl k hkT).symm
      let he2 : g.rowSums[k].out = g.toRowSum.elems[k]'(hToRowLen.symm ▸ hk) :=
        grid_toRowSum_getElem g hkRS (hToRowLen.symm ▸ hk)
      let hl : (rowOrig kf).elems.length = C := hOrigCLen kf
      ((rS.cast (by rw [he1, he2])).widen
        (S' := 2 * (C + 1) * cLtwStep) (Y' := 2 * (C + 1) * cLtwSymM 41)
        (by rw [hl]; ring_nf; exact le_rfl)
        (by rw [hl]; ring_nf; exact le_rfl)).cast (dite_eq_left hkT).symm)
    R le_rfl
  let rCong := eqvSumCongr rRows.ctxOut hsT (WireGrid.toRowSum_valid hgV) (hTLen.trans hToRowLen.symm)
    rRows.idxOut (fun k hk => wireIdxLoopSY_hasLine_eq rRows hTLen hk)
  let rComm := eqvWireGridComm rCong.w.out gw0 hgV
  let hd : g.depth = R := (wireGrid_depth_eq_rowSums_length g).trans hRowLen
  let rCommC : EqvRes rCong.w.out (efIff (varAt g.toRowSum.out) (varAt g.colTot.out))
      ((R + 1) * (C + 3) * cLtwStep) ((R + 1) * (C + 3) * cLtwSymM 41) :=
    (rComm.cast (by rw [WireGrid.toRowSum_out])).widen
      (by rw [hd, Nat.mul_assoc]) (by rw [hd, Nat.mul_assoc])
  let rTR := eqvTrans rCommC.w.out (rCommC.w.preserve rCong.w.hasTarget) rCommC.w.hasTarget
  let rTail := (rCong.widen (S' := (R + 1) * cLtwStep) (Y' := (R + 1) * cLtwSymM 41)
    (by rw [hTLen]) (by rw [hTLen])).bind (rCommC.bind rTR)
  wireIdxSY_then_eqv rRows rTail
    (eqvGridSumToColTot_bound R C cLtwStep) (eqvGridSumToColTot_bound R C (cLtwSymM 41))

private lemma efLineB_colUnscaled_u_bound (V c : Nat) :
    V * c + ((V + 1) * c + (c + 5 * c)) ≤ (2 * V + 7) * c := by
  calc V * c + ((V + 1) * c + (c + 5 * c)) = (2 * V + 7) * c := by ring
    _ ≤ (2 * V + 7) * c := le_rfl

private lemma efLineB_colUnscaled_u_gates {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    (hExt : CircExtends st.cOut c) (v : Fin (ltwVerts F)) (i : Fin n)
    (u : Fin (ltwVerts F)) (huGL : u.val < (st.gridLin i v).gr.grid.cols.length)
    {k : Nat} (hk : k < ltwVerts F) (hkC : k < (st.gridLin i v).gr.grid.cols[u.val].elems.length)
    (hkS : k < (st.sigma u).elems.length) :
    IsGateAt c ((st.gridLin i v).gr.grid.cols[u.val].elems[k]'hkC)
      (.and ((st.sigma u).elems[k]'hkS)
        (z2Wire w0 w1 ((EABP.invSeries (ltwEABP F).epsMat * Matrix.of ((ltwEABP F).lin i)) u v))) := by
  let kf : Fin (ltwVerts F) := ⟨k, hk⟩
  let gL := (st.gridLin i v).gr
  have heEntry : gL.grid.cols[u.val].elems[k]'hkC =
      (((st.shared.steps k kf.isLt kf.isLt).mv i).cols v).prods.getD u.val w0 := by
    rw [List.getElem_of_eq (gL.colElems u.val huGL) hkC]
    simp [List.getElem_ofFn]
  have huP : u.val < (((st.shared.steps k kf.isLt kf.isLt).mv i).cols v).prods.length := by
    rw [(((st.shared.steps k kf.isLt kf.isLt).mv i).cols v).lenEq, finList_length]; exact u.isLt
  have hMvG := ((((st.shared.steps k kf.isLt kf.isLt).mv i).cols v).gatesOk u.val huP).mono
    (((st.shared.steps k kf.isLt kf.isLt).mvExt i).trans (st.sharedExt.trans hExt))
  have hX1 : (finList (st.shared.sWires k (Nat.le_of_lt kf.isLt))).getD u.val 0 =
      (st.sigma u).elems[k]'hkS := by
    rw [finList_getD _ _ u.isLt, List.getElem_of_eq (st.sigmaElems u) hkS]
    simp only [finList, List.getElem_ofFn]
  have hX2 : (finList fun r => z2Wire w0 w1
      ((ltwToHomogSlice F (ltwVerts F)).layerWeight ⟨k, kf.isLt⟩ i r v)).getD u.val 0 =
      z2Wire w0 w1 ((EABP.invSeries (ltwEABP F).epsMat * Matrix.of ((ltwEABP F).lin i)) u v) := by
    rw [finList_getD _ _ u.isLt]; rfl
  rw [hX1, hX2] at hMvG
  rw [heEntry, list_getElem_getD _ _ huP]
  exact hMvG

private lemma efLineB_colUnscaled_u_mvGate {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    (hExt : CircExtends st.cOut c) (v : Fin (ltwVerts F)) (i : Fin n)
    (u : Fin (ltwVerts F)) (huMv : u.val < ((st.mvSigmaLin i).mv.cols v).sum.elems.length) :
    IsGateAt c (((st.mvSigmaLin i).mv.cols v).sum.elems[u.val]'huMv)
      (.and (st.sigma u).out
        (z2Wire w0 w1 ((EABP.invSeries (ltwEABP F).epsMat * Matrix.of ((ltwEABP F).lin i)) u v))) := by
  let mvSL := st.mvSigmaLin i
  let mvCol := mvSL.mv.cols v
  have huMvP : u.val < mvCol.prods.length := by rw [mvCol.lenEq, finList_length]; exact u.isLt
  have hgMv := (mvCol.gatesOk u.val huMvP).mono (mvSL.ext.trans hExt)
  rw [finList_getD _ _ u.isLt, finList_getD _ _ u.isLt] at hgMv
  have hEl : (((st.mvSigmaLin i).mv.cols v).sum.elems[u.val]'huMv) = mvCol.prods[u.val]'huMvP :=
    (List.getElem_of_eq mvCol.sumElems.symm huMvP).symm
  rw [hEl]
  exact hgMv

/- Helper B0 for `efLineB`: per-vertex column bridge `gridLin.cols[u].out ↔ mvSigmaLin.prods[u]`. -/
private noncomputable def efLineB_colUnscaled_u {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (i : Fin n) (u : Fin (ltwVerts F))
    (huGL : u.val < (st.gridLin i v).gr.grid.cols.length)
    (huMv : u.val < ((st.mvSigmaLin i).mv.cols v).sum.elems.length) :
    EqvRes ctx
      (efIff (varAt ((st.gridLin i v).gr.grid.cols[u.val]'huGL).out)
        (varAt (((st.mvSigmaLin i).mv.cols v).sum.elems[u.val]'huMv)))
      ((2 * ltwVerts F + 7) * cLtwStep) ((2 * ltwVerts F + 7) * cLtwSymM 41) :=
  let V := ltwVerts F
  let E := ltwEABP F
  let C0 := EABP.invSeries E.epsMat
  let gL := (st.gridLin i v).gr
  let mvCol := (st.mvSigmaLin i).mv.cols v
  let hGLV : gL.grid.Valid c w0 := WireGrid.mono ((st.gridLin i v).ext.trans hExt) gL.valid
  let hGLColV : gL.grid.cols[u.val].Valid c w0 := WireGrid.cols_valid_of_valid hGLV u.val huGL
  let hGLColElems : gL.grid.cols[u.val].elems.length = V := by
    rw [gL.colElems u.val huGL, List.length_map, List.length_ofFn]
  let hSigLen : (st.sigma u).elems.length = V := by rw [st.sigmaElems, finList_length]
  let cW := z2Wire w0 w1 ((C0 * Matrix.of (E.lin i)) u v)
  let rScEls := wireIdxLoopSY ctx
    (fun k => if hk : k < gL.grid.cols[u.val].elems.length then
        efIff (varAt (gL.grid.cols[u.val].elems[k]'hk))
          (efAnd (varAt ((st.sigma u).elems[k]'(hSigLen.symm ▸ (hGLColElems ▸ hk)))) (varAt cW))
      else .falsum)
    V cLtwStep (cLtwSymM 41)
    (fun ctx' k hk _ =>
      let hkC : k < gL.grid.cols[u.val].elems.length := hGLColElems.symm ▸ hk
      let hgAnd := efLineB_colUnscaled_u_gates hExt v i u huGL hk hkC (hSigLen.symm ▸ hk)
      (EqvRes.ofWP (efUnfoldGate ctx' hgAnd) (Nat.zero_le _) (Nat.zero_le _)).cast
        (by rw [dite_eq_left hkC]; rfl))
    V le_rfl
  let rScale := eqvSumScaleRight rScEls.ctxOut gw0 cW (WireSum.mono hExt (st.sigmaValid u))
    hGLColV (hGLColElems.trans hSigLen.symm) rScEls.idxOut
    (fun k hk => wireIdxLoopSY_hasLine_eq rScEls hGLColElems hk)
  let rRef := eqvRefl rScale.w.out (st.sigma u).out
  let hgMv' := efLineB_colUnscaled_u_mvGate hExt v i u huMv
  let rBr := efWireAndRightBridge rRef.w.out hgMv' (rRef.w.preserve rScale.w.hasTarget)
    rRef.w.hasTarget
  let rTail := (rScale.widen (S' := (V + 1) * cLtwStep) (Y' := (V + 1) * cLtwSymM 41)
    (by rw [hGLColElems]) (by rw [hGLColElems])).bind (rRef.bind rBr)
  wireIdxSY_then_eqv rScEls rTail
    (efLineB_colUnscaled_u_bound V cLtwStep) (efLineB_colUnscaled_u_bound V (cLtwSymM 41))

private lemma efLineB_colUnscaled_grid_bound (V c : Nat) :
    (V + 1) * (3 * V + 6) * c + (V * ((2 * V + 7) * c) + ((V + 1) * c + c)) ≤
      10 * (V + 1) ^ 2 * c := by
  have h1 : (V + 1) * (3 * V + 6) + V * (2 * V + 7) + (V + 1) + 1 = 5 * (V * V) + 17 * V + 8 := by
    ring
  have h2 : 10 * (V + 1) ^ 2 = 10 * (V * V) + 20 * V + 10 := by ring
  calc _ = ((V + 1) * (3 * V + 6) + (V * (2 * V + 7) + ((V + 1) + 1))) * c := by ring
    _ ≤ _ := Nat.mul_le_mul_right c (by omega)

private lemma efLineB_colUnscaled_basis_bound (V c : Nat) :
    V * c + ((V + 1) * c + c) ≤ 3 * (V + 1) * c := by
  calc _ = (V + ((V + 1) + 1)) * c := by ring
    _ ≤ _ := Nat.mul_le_mul_right c (by omega)

private lemma efLineB_colUnscaled_bound (V c : Nat) :
    10 * (V + 1) ^ 2 * c + (3 * (V + 1) * c +
      ((12 * V * V + 14 * V + 6 * V + 14) * c + (c + (c + c)))) ≤ 40 * (V + 1) ^ 2 * c := by
  have h1 : 10 * (V + 1) ^ 2 + 3 * (V + 1) + (12 * V * V + 14 * V + 6 * V + 14) + 3 =
      22 * (V * V) + 43 * V + 30 := by ring
  have h2 : 40 * (V + 1) ^ 2 = 40 * (V * V) + 80 * V + 40 := by ring
  calc _ = (10 * (V + 1) ^ 2 + (3 * (V + 1) +
          ((12 * V * V + 14 * V + 6 * V + 14) + (1 + (1 + 1))))) * c := by ring
    _ ≤ _ := Nat.mul_le_mul_right c (by omega)

private lemma colTot_getElem_eq {N₀ C : Nat} {c : CircBuilder N₀} {w0 : Nat} {g : WireGrid C}
    (hgV : g.Valid c w0) {u : Nat} (huCT : u < g.colTot.elems.length) (huCol : u < g.cols.length) :
    g.colTot.elems[u]'huCT = (g.cols[u]'huCol).out := by
  rw [List.getElem_of_eq (ltwColTot_elems_of_valid hgV) huCT]; simp

/- Helper B1a for `efLineB`: `(st.colUnscaled i v).out ↔ ((st.mvSigmaLin i).mv.cols v).sum.out`. -/
private noncomputable def efLineB_colUnscaled_grid {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (i : Fin n) :
    EqvRes ctx
      (efIff (varAt (st.colUnscaled i v).out) (varAt ((st.mvSigmaLin i).mv.cols v).sum.out))
      (10 * (ltwVerts F + 1) ^ 2 * cLtwStep) (10 * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  let gL := (st.gridLin i v).gr
  let hGLV : gL.grid.Valid c w0 := WireGrid.mono ((st.gridLin i v).ext.trans hExt) gL.valid
  let hGLRowLen : gL.grid.rowSums.length = V := by simpa using congrArg List.length gL.rowElems
  let rGrid := eqvGridSumToColTot ctx gw0 (st.colUnscaled i v)
    (WireSum.mono hExt (st.colUnscaledValid i v))
    (by rw [st.colUnscaledElems, finList_length]) gL.grid hGLV hGLRowLen
    (fun k => ((st.shared.steps k.val k.isLt k.isLt).mv i).cols v |>.sum)
    (fun k => WireSum.mono
      (((st.shared.steps k.val k.isLt k.isLt).mvExt i).trans (st.sharedExt.trans hExt))
      (((st.shared.steps k.val k.isLt k.isLt).mv i).cols v).sumValid)
    (fun k => by rw [DotVecAt.sumElems, DotVecAt.lenEq, finList_length])
    (fun k hk => by
      rw [List.getElem_of_eq (st.colUnscaledElems i v) hk]
      simp [finList])
    (fun k hk => by
      have hkV : k < V := by rw [hGLRowLen] at hk; exact hk
      rw [← List.getElem_map (f := WireSum.elems) (h := by simpa using hk)]
      simp only [List.getElem_of_eq gL.rowElems _, List.getElem_ofFn, DotVecAt.sumElems])
  let mvSL := st.mvSigmaLin i
  let mvCol := mvSL.mv.cols v
  let hMvColV : mvCol.sum.Valid c w0 := WireSum.mono (mvSL.ext.trans hExt) mvCol.sumValid
  let hGLColTotV : gL.grid.colTot.Valid c w0 := ltwColTot_valid_of_valid hGLV
  let hColTotLen : gL.grid.colTot.elems.length = V := by
    rw [ltwColTot_elems_of_valid hGLV, List.length_map, gL.colsLen]
  let hMvColLen : mvCol.sum.elems.length = V := by rw [mvCol.sumElems, mvCol.lenEq, finList_length]
  let rColEls := wireIdxLoopSY rGrid.w.out
    (fun u => if hu : u < gL.grid.colTot.elems.length then
        efIff (varAt (gL.grid.colTot.elems[u]'hu))
          (varAt (mvCol.sum.elems[u]'(hMvColLen.symm ▸ (hColTotLen ▸ hu))))
      else .falsum)
    V ((2 * V + 7) * cLtwStep) ((2 * V + 7) * cLtwSymM 41)
    (fun ctx' u hu _ =>
      let huCT : u < gL.grid.colTot.elems.length := hColTotLen.symm ▸ hu
      let huGL : u < gL.grid.cols.length := gL.colsLen.symm ▸ hu
      let huMv : u < mvCol.sum.elems.length := hMvColLen.symm ▸ hu
      let heCT := colTot_getElem_eq hGLV huCT huGL
      ((efLineB_colUnscaled_u ctx' gw0 st hExt v i ⟨u, hu⟩ huGL huMv).cast
        (congrArg (fun w => efIff (varAt w) (varAt (mvCol.sum.elems[u]'huMv))) heCT.symm)).cast
        (by rw [dite_eq_left huCT]))
    V le_rfl
  let rColCong := eqvSumCongr rColEls.ctxOut hGLColTotV hMvColV (hColTotLen.trans hMvColLen.symm)
    rColEls.idxOut (fun u hu => wireIdxLoopSY_hasLine_eq rColEls hColTotLen hu)
  let rTr := eqvTrans rColCong.w.out (rColCong.w.preserve (rColEls.preserve rGrid.w.hasTarget))
    rColCong.w.hasTarget
  let rTail := wireIdxSY_then_eqv rColEls
    ((rColCong.widen (S' := (V + 1) * cLtwStep) (Y' := (V + 1) * cLtwSymM 41)
      (by rw [hColTotLen]) (by rw [hColTotLen])).bind rTr) le_rfl le_rfl
  (rGrid.bind rTail).widen
    (efLineB_colUnscaled_grid_bound V cLtwStep)
    (efLineB_colUnscaled_grid_bound V (cLtwSymM 41))

private lemma efLineB_colUnscaled_basis_gate {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    (hExt : CircExtends st.cOut c) (v : Fin (ltwVerts F)) (i : Fin n)
    {u : Nat} (hu : u < ltwVerts F)
    (huB : u < (st.gmLinBasis i v).gm.finalDot.sum.elems.length) :
    IsGateAt c ((st.gmLinBasis i v).gm.finalDot.sum.elems[u]'huB)
      (.and ((st.mvSigmaLin i).mv.cols ⟨u, hu⟩).sum.out
        (z2Wire w0 w1 (if u = v.val then 1 else 0))) := by
  let gmB := st.gmLinBasis i v
  let huP : u < gmB.gm.finalDot.prods.length := by rw [← gmB.gm.finalDot.sumElems]; exact huB
  have hgB := (gmB.gm.finalDot.gatesOk u huP).mono (gmB.ext.trans hExt)
  have hX1 : (finList fun q => (gmB.mv.cols q).sum.out).getD u 0 =
      ((st.mvSigmaLin i).mv.cols ⟨u, hu⟩).sum.out := by
    rw [finList_getD _ _ hu]; exact gmB.mvColOut ⟨u, hu⟩
  have hX2 : (finList fun q : Fin (ltwVerts F) => z2Wire w0 w1 (if q = v then 1 else 0)).getD u 0 =
      z2Wire w0 w1 (if u = v.val then 1 else 0) := by
    rw [finList_getD _ _ hu]; simp [Fin.ext_iff]
  rw [hX1, hX2] at hgB
  have hEl : ((st.gmLinBasis i v).gm.finalDot.sum.elems[u]'huB) = gmB.gm.finalDot.prods[u]'huP :=
    (List.getElem_of_eq gmB.gm.finalDot.sumElems.symm huP).symm
  rw [hEl]
  exact hgB

private lemma efLineB_basis_gate1 {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    {v : Fin (ltwVerts F)} (i : Fin n) {u : Nat} (hu : u < ltwVerts F) (huv : u = v.val)
    {huB : u < (st.gmLinBasis i v).gm.finalDot.sum.elems.length}
    (hg : IsGateAt c ((st.gmLinBasis i v).gm.finalDot.sum.elems[u]'huB)
      (.and ((st.mvSigmaLin i).mv.cols ⟨u, hu⟩).sum.out
        (z2Wire w0 w1 (if u = v.val then 1 else 0)))) :
    IsGateAt c ((st.gmLinBasis i v).gm.finalDot.sum.elems[u]'huB)
      (.and ((st.mvSigmaLin i).mv.cols v).sum.out w1) := by
  have hZ : z2Wire w0 w1 (if u = v.val then 1 else 0) = w1 := by simp [huv, z2Wire_one]
  have huf : (⟨u, hu⟩ : Fin (ltwVerts F)) = v := Fin.ext huv
  rw [huf, hZ] at hg
  exact hg

private lemma efLineB_basis_gate0 {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    {v : Fin (ltwVerts F)} (i : Fin n) {u : Nat} (hu : u < ltwVerts F) (huv : u ≠ v.val)
    {huB : u < (st.gmLinBasis i v).gm.finalDot.sum.elems.length}
    (hg : IsGateAt c ((st.gmLinBasis i v).gm.finalDot.sum.elems[u]'huB)
      (.and ((st.mvSigmaLin i).mv.cols ⟨u, hu⟩).sum.out
        (z2Wire w0 w1 (if u = v.val then 1 else 0)))) :
    IsGateAt c ((st.gmLinBasis i v).gm.finalDot.sum.elems[u]'huB)
      (.and ((st.mvSigmaLin i).mv.cols ⟨u, hu⟩).sum.out w0) := by
  have hZ : z2Wire w0 w1 (if u = v.val then 1 else 0) = w0 := by simp [huv, z2Wire_zero]
  rw [hZ] at hg
  exact hg

/- Helper B1b for `efLineB`: `((st.mvSigmaLin i).mv.cols v).sum.out ↔ (st.gmLinBasis i v).gm.finalDot.sum.out`. -/
private noncomputable def efLineB_colUnscaled_basis {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (i : Fin n) :
    EqvRes ctx
      (efIff (varAt ((st.mvSigmaLin i).mv.cols v).sum.out)
        (varAt (st.gmLinBasis i v).gm.finalDot.sum.out))
      (3 * (ltwVerts F + 1) * cLtwStep) (3 * (ltwVerts F + 1) * cLtwSymM 41) :=
  let V := ltwVerts F
  let mvSL := st.mvSigmaLin i
  let mvCol := mvSL.mv.cols v
  let gmB := st.gmLinBasis i v
  let hExtB : CircExtends gmB.gm.cOut c := gmB.ext.trans hExt
  let hBSumLen : gmB.gm.finalDot.sum.elems.length = V := by
    rw [gmB.gm.finalDot.sumElems, gmB.gm.finalDot.lenEq, finList_length]
  let rBEls := wireIdxLoopSY ctx
    (fun u => if hu : u < gmB.gm.finalDot.sum.elems.length then
        efIff (varAt (gmB.gm.finalDot.sum.elems[u]'hu)) (varAt (if u = v.val then mvCol.sum.out else w0))
      else .falsum)
    V cLtwStep (cLtwSymM 41)
    (fun ctx' u hu _ =>
      let huB : u < gmB.gm.finalDot.sum.elems.length := hBSumLen.symm ▸ hu
      let hgB := efLineB_colUnscaled_basis_gate hExt v i hu huB
      let res : EqvRes ctx'
          (efIff (varAt (gmB.gm.finalDot.sum.elems[u]'huB))
            (varAt (if u = v.val then mvCol.sum.out else w0)))
          cLtwStep (cLtwSymM 41) :=
        if huv : u = v.val then
          (efWireAndOneRight_ltw ctx' gw1 (efLineB_basis_gate1 i hu huv hgB)).cast
            (by simp [huv, gmB, mvCol, mvSL])
        else
          (efWireAndZeroRight_ltw ctx' gw0 (efLineB_basis_gate0 i hu huv hgB)).cast
            (by simp [huv, gmB])
      res.cast (by rw [dite_eq_left huB]))
    V le_rfl
  let rBSing := eqvSumSingleTerm rBEls.ctxOut gw0 (WireSum.mono hExtB gmB.gm.finalDot.sumValid)
    v.val (by rw [hBSumLen]; exact v.isLt) mvCol.sum.out rBEls.idxOut
    (by
      have h := wireIdxLoopSY_hasLine_eq rBEls hBSumLen (by rw [hBSumLen]; exact v.isLt)
      simpa using h)
    (fun u hu hune => by
      have h := wireIdxLoopSY_hasLine_eq rBEls hBSumLen hu
      simp [hune] at h
      exact h)
  let rBSym := eqvSymm rBSing.w.out rBSing.w.hasTarget
  let rTail := (rBSing.widen (S' := (V + 1) * cLtwStep) (Y' := (V + 1) * cLtwSymM 41)
    (by rw [hBSumLen]) (by rw [hBSumLen])).bind rBSym
  wireIdxSY_then_eqv rBEls rTail
    (efLineB_colUnscaled_basis_bound V cLtwStep)
    (efLineB_colUnscaled_basis_bound V (cLtwSymM 41))

private lemma efLineB_col_gates {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    (hExt : CircExtends st.cOut c) (v : Fin (ltwVerts F)) (i : Fin n)
    (hiG : i.val < (st.gridPlus v).gr.grid.cols.length)
    {k : Nat} (hk : k < ltwVerts F)
    (hkC : k < ((st.gridPlus v).gr.grid.cols[i.val]'hiG).elems.length)
    (hkCU : k < (st.colUnscaled i v).elems.length) :
    IsGateAt c (((st.gridPlus v).gr.grid.cols[i.val]'hiG).elems[k]'hkC)
      (.and ((st.colUnscaled i v).elems[k]'hkCU) (xWires i)) := by
  let gP := (st.gridPlus v).gr
  let kf : Fin (ltwVerts F) := ⟨k, hk⟩
  have heCol : gP.grid.cols[i.val].elems[k]'hkC =
      ((st.shared.steps k kf.isLt kf.isLt).dots v).prods.getD i.val w0 := by
    rw [List.getElem_of_eq (gP.colElems i.val hiG) hkC]
    simp [List.getElem_ofFn]
  have hiD : i.val < ((st.shared.steps k kf.isLt kf.isLt).dots v).prods.length := by
    rw [((st.shared.steps k kf.isLt kf.isLt).dots v).lenEq, finList_length]; exact i.isLt
  have hDotG := (((st.shared.steps k kf.isLt kf.isLt).dots v).gatesOk i.val hiD).mono
    (st.sharedExt.trans hExt)
  have hX1 : (finList fun j => (((st.shared.steps k kf.isLt kf.isLt).mv j).cols v).sum.out).getD
      i.val 0 = (((st.shared.steps k kf.isLt kf.isLt).mv i).cols v).sum.out :=
    finList_getD _ _ i.isLt
  have hX2 : (finList xWires).getD i.val 0 = xWires i := finList_getD _ _ i.isLt
  rw [hX1, hX2] at hDotG
  have hCUk : (st.colUnscaled i v).elems[k]'hkCU =
      (((st.shared.steps k kf.isLt kf.isLt).mv i).cols v).sum.out := by
    simp [List.getElem_of_eq (st.colUnscaledElems i v) _, finList]
  rw [heCol, list_getElem_getD _ _ hiD, hCUk]; exact hDotG

private lemma efLineB_col_ldGate {n ext0 : Nat} {c : CircBuilder (n + ext0)}
    {w0 w1 : Nat} {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)}
    {xWires : Fin n → Nat} {st : CircLayerState F cInit w0 w1 xWires}
    (hExt : CircExtends st.cOut c) (v : Fin (ltwVerts F)) (i : Fin n)
    (hiL : i.val < (st.linDot v).sum.elems.length) :
    IsGateAt c ((st.linDot v).sum.elems[i.val]'hiL)
      (.and (st.gmLinC0 i v).gm.finalDot.sum.out (xWires i)) := by
  have hiLP : i.val < (st.linDot v).prods.length := by
    rw [(st.linDot v).lenEq, finList_length]; exact i.isLt
  have hgLD := ((st.linDot v).gatesOk i.val hiLP).mono hExt
  have hL1 : (finList fun j => (st.gmLinC0 j v).gm.finalDot.sum.out).getD i.val 0 =
      (st.gmLinC0 i v).gm.finalDot.sum.out := finList_getD _ _ i.isLt
  have hL2 : (finList xWires).getD i.val 0 = xWires i := finList_getD _ _ i.isLt
  rw [hL1, hL2] at hgLD
  have hEl : (st.linDot v).sum.elems[i.val]'hiL = (st.linDot v).prods[i.val]'hiLP :=
    (List.getElem_of_eq (st.linDot v).sumElems.symm hiLP).symm
  rw [hEl]; exact hgLD

private lemma efLineB_col_bound (V c : Nat) :
    V * c + ((V + 1) * c + (40 * (V + 1) ^ 2 * c + 5 * c)) ≤ 50 * (V + 1) ^ 2 * c := by
  have h1 : V + ((V + 1) + (40 * (V + 1) ^ 2 + 5)) = 40 * (V * V) + 82 * V + 46 := by ring
  have h2 : 50 * (V + 1) ^ 2 = 50 * (V * V) + 100 * V + 50 := by ring
  calc _ = (V + ((V + 1) + (40 * (V + 1) ^ 2 + 5))) * c := by ring
    _ ≤ _ := Nat.mul_le_mul_right c (by omega)

/- Per-column bridge for `efLineB`: `(gridPlus v).cols[i].out ↔ (linDot v).elems[i]`. -/
private noncomputable def efLineB_col {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) (i : Fin n) (hiG : i.val < (st.gridPlus v).gr.grid.cols.length)
    (hiL : i.val < (st.linDot v).sum.elems.length) :
    EqvRes ctx
      (efIff (varAt ((st.gridPlus v).gr.grid.cols[i.val]'hiG).out)
        (varAt ((st.linDot v).sum.elems[i.val]'hiL)))
      (50 * (ltwVerts F + 1) ^ 2 * cLtwStep) (50 * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  let gP := (st.gridPlus v).gr
  let hGPV : gP.grid.Valid c w0 := WireGrid.mono ((st.gridPlus v).ext.trans hExt) gP.valid
  let hGPColV : gP.grid.cols[i.val].Valid c w0 := WireGrid.cols_valid_of_valid hGPV i.val hiG
  let hGPColElems : gP.grid.cols[i.val].elems.length = V := by
    rw [gP.colElems i.val hiG, List.length_map, List.length_ofFn]
  let hCULen : (st.colUnscaled i v).elems.length = V := by rw [st.colUnscaledElems, finList_length]
  let rScEls := wireIdxLoopSY ctx
    (fun k => if hk : k < gP.grid.cols[i.val].elems.length then
        efIff (varAt (gP.grid.cols[i.val].elems[k]'hk))
          (efAnd (varAt ((st.colUnscaled i v).elems[k]'(hCULen.symm ▸ (hGPColElems ▸ hk))))
            (varAt (xWires i)))
      else .falsum)
    V cLtwStep (cLtwSymM 41)
    (fun ctx' k hk _ =>
      let hkC : k < gP.grid.cols[i.val].elems.length := hGPColElems.symm ▸ hk
      let hgAnd := efLineB_col_gates hExt v i hiG hk hkC (hCULen.symm ▸ hk)
      (EqvRes.ofWP (efUnfoldGate ctx' hgAnd) (Nat.zero_le _) (Nat.zero_le _)).cast
        (by rw [dite_eq_left hkC]; rfl))
    V le_rfl
  let rScale := eqvSumScaleRight rScEls.ctxOut gw0 (xWires i)
    (WireSum.mono hExt (st.colUnscaledValid i v)) hGPColV (hGPColElems.trans hCULen.symm)
    rScEls.idxOut (fun k hk => wireIdxLoopSY_hasLine_eq rScEls hGPColElems hk)
  let rG := efLineB_colUnscaled_grid rScale.w.out gw0 st hExt v i
  let rB := efLineB_colUnscaled_basis rG.w.out gw0 gw1 st hExt v i
  let gmB := st.gmLinBasis i v
  let gmC0 := st.gmLinC0 i v
  let rEq := eqvZ2GridEq rB.w.out gw0 gw1 gmC0.gm gmB.gm (gmC0.ext.trans hExt) (gmB.ext.trans hExt)
    (ltwLinBasis F i v)
  let rEqSym := eqvSymm rEq.w.out rEq.w.hasTarget
  let rT1 := eqvTrans rEqSym.w.out (rEqSym.w.preserve (rEq.w.preserve (rB.w.preserve rG.w.hasTarget)))
    (rEqSym.w.preserve (rEq.w.preserve rB.w.hasTarget))
  let rT2 := eqvTrans rT1.w.out rT1.w.hasTarget (rT1.w.preserve rEqSym.w.hasTarget)
  let rCU := (rG.bind (rB.bind (rEq.bind (rEqSym.bind (rT1.bind rT2))))).widen
    (efLineB_colUnscaled_bound V cLtwStep) (efLineB_colUnscaled_bound V (cLtwSymM 41))
  let hgLD' := efLineB_col_ldGate hExt v i hiL
  let rBr := efWireAndRightBridge rCU.w.out hgLD' (rCU.w.preserve rScale.w.hasTarget) rCU.w.hasTarget
  let rTail := (rScale.widen (S' := (V + 1) * cLtwStep) (Y' := (V + 1) * cLtwSymM 41)
    (by rw [hGPColElems]) (by rw [hGPColElems])).bind (rCU.bind rBr)
  wireIdxSY_then_eqv rScEls rTail
    (efLineB_col_bound V cLtwStep) (efLineB_col_bound V (cLtwSymM 41))

private lemma efLineB_bound (n V : Nat) (hV : 2 ≤ V) (c : Nat) :
    (V + 1) * (3 * n + 6) * c + (n * (50 * (V + 1) ^ 2 * c) + ((n + 1) * c + c)) ≤
      57 * (n + 1) * (V + 1) ^ 2 * c := by
  have hV12 : V + 1 ≤ (V + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h3n6 : (V + 1) * (3 * n + 6) ≤ 6 * (n + 1) * (V + 1) ^ 2 := by
    calc (V + 1) * (3 * n + 6) ≤ (V + 1) * (6 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * (n + 1) * (V + 1) := by ring
      _ ≤ 6 * (n + 1) * (V + 1) ^ 2 := Nat.mul_le_mul_left _ hV12
  have h50 : n * (50 * (V + 1) ^ 2) ≤ 50 * (n + 1) * (V + 1) ^ 2 := by
    calc n * (50 * (V + 1) ^ 2) ≤ (n + 1) * (50 * (V + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.le_succ n)
      _ = 50 * (n + 1) * (V + 1) ^ 2 := by ring
  have hVpos : 2 ≤ (V + 1) ^ 2 := calc 2 ≤ V + 1 := by omega
    _ ≤ (V + 1) ^ 2 := hV12
  have hn1 : (n + 1) + 1 ≤ (n + 1) * (V + 1) ^ 2 := by
    calc (n + 1) + 1 ≤ (n + 1) * 2 := by omega
      _ ≤ (n + 1) * (V + 1) ^ 2 := Nat.mul_le_mul_left _ hVpos
  have hp : (V + 1) * (3 * n + 6) + (n * (50 * (V + 1) ^ 2) + ((n + 1) + 1)) ≤
      57 * (n + 1) * (V + 1) ^ 2 := by
    calc (V + 1) * (3 * n + 6) + (n * (50 * (V + 1) ^ 2) + ((n + 1) + 1))
        ≤ 6 * (n + 1) * (V + 1) ^ 2 + (50 * (n + 1) * (V + 1) ^ 2 + (n + 1) * (V + 1) ^ 2) :=
          Nat.add_le_add h3n6 (Nat.add_le_add h50 hn1)
      _ = 57 * (n + 1) * (V + 1) ^ 2 := by ring
  calc (V + 1) * (3 * n + 6) * c + (n * (50 * (V + 1) ^ 2 * c) + ((n + 1) * c + c))
      = ((V + 1) * (3 * n + 6) + (n * (50 * (V + 1) ^ 2) + ((n + 1) + 1))) * c := by ring
    _ ≤ 57 * (n + 1) * (V + 1) ^ 2 * c := Nat.mul_le_mul_right c hp

private lemma bound4_le {a0 a1 a2 a3 a4 d1 d2 d3 d4 B1 B2 B3 B4 T : Nat}
    (h4 : a4 ≤ a3 + d4) (h3 : a3 ≤ a2 + d3) (h2 : a2 ≤ a1 + d2) (h1 : a1 ≤ a0 + d1)
    (hd1 : d1 ≤ B1) (hd2 : d2 ≤ B2) (hd3 : d3 ≤ B3) (hd4 : d4 ≤ B4)
    (hm : B1 + B2 + B3 + B4 ≤ T) : a4 ≤ a0 + T := by omega


/-- Prove `Line B`: `(st.sigmaPlus v).out ↔ (st.linDot v).sum.out` inside `EF`. -/
noncomputable def efLineB {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {F : NCFormula (ZMod 2) n} {cInit : CircBuilder (n + ext0)} {xWires : Fin n → Nat}
    (st : CircLayerState F cInit w0 w1 xWires) (hExt : CircExtends st.cOut c)
    (v : Fin (ltwVerts F)) :
    EqvRes ctx (efIff (varAt (st.sigmaPlus v).out) (varAt (st.linDot v).sum.out))
      (57 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwStep)
      (57 * (n + 1) * (ltwVerts F + 1) ^ 2 * cLtwSymM 41) :=
  let V := ltwVerts F
  let gP := (st.gridPlus v).gr
  have hExtGP : CircExtends gP.cb c := (st.gridPlus v).ext.trans hExt
  have hGPV : gP.grid.Valid c w0 := WireGrid.mono hExtGP gP.valid
  have hGPRowLen : gP.grid.rowSums.length = V := by
    have h0 := congrArg List.length gP.rowElems
    simpa using h0
  let rGrid := eqvGridSumToColTot ctx gw0 (st.sigmaPlus v)
    (WireSum.mono hExt (st.sigmaPlusValid v))
    (by rw [st.sigmaPlusElems, finList_length]) gP.grid hGPV hGPRowLen
    (fun k => (st.shared.steps k.val k.isLt k.isLt).dots v |>.sum)
    (fun k => WireSum.mono (st.sharedExt.trans hExt)
      ((st.shared.steps k.val k.isLt k.isLt).dots v).sumValid)
    (fun k => by rw [DotVecAt.sumElems, DotVecAt.lenEq, finList_length])
    (fun k hk => by
      have hkV : k < V := by rw [st.sigmaPlusElems, finList_length] at hk; exact hk
      have hEq := (st.shared.steps k hkV hkV).sNextEq v
      simp [List.getElem_of_eq (st.sigmaPlusElems v) _, finList, hEq])
    (fun k hk => by
      have hkV : k < V := by rw [hGPRowLen] at hk; exact hk
      rw [← List.getElem_map (f := WireSum.elems) (h := by simpa using hk)]
      simp only [List.getElem_of_eq gP.rowElems _, List.getElem_ofFn, DotVecAt.sumElems])
  have hGPColTotV : gP.grid.colTot.Valid c w0 := ltwColTot_valid_of_valid hGPV
  have hLDV : (st.linDot v).sum.Valid c w0 := WireSum.mono hExt (st.linDot v).sumValid
  have hColTotLen : gP.grid.colTot.elems.length = n := by
    rw [ltwColTot_elems_of_valid hGPV, List.length_map, gP.colsLen]
  have hLDLen : (st.linDot v).sum.elems.length = n := by
    rw [(st.linDot v).sumElems, (st.linDot v).lenEq, finList_length]
  let colTgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun i =>
    if hi : i < gP.grid.colTot.elems.length then
      efIff (varAt (gP.grid.colTot.elems[i]'hi)) (varAt ((st.linDot v).sum.elems[i]'(by omega)))
    else .falsum
  let rColEls := wireIdxLoopSY rGrid.w.out colTgt n (50 * (V + 1) ^ 2 * cLtwStep)
    (50 * (V + 1) ^ 2 * cLtwSymM 41)
    (fun ctx' i hi _ => by
      have hiCT : i < gP.grid.colTot.elems.length := by rw [hColTotLen]; exact hi
      have hiG : i < gP.grid.cols.length := by rw [gP.colsLen]; exact hi
      have hiL : i < (st.linDot v).sum.elems.length := by rw [hLDLen]; exact hi
      dsimp only [colTgt]; simp only [hiCT, ↓reduceDIte]
      have heCT : gP.grid.colTot.elems[i]'hiCT = (gP.grid.cols[i]'hiG).out := by
        rw [List.getElem_of_eq (ltwColTot_elems_of_valid hGPV) hiCT]; simp
      exact (efLineB_col ctx' gw0 gw1 st hExt v ⟨i, hi⟩ hiG hiL).cast (by rw [heCT]))
    n le_rfl
  have hColEq : ∀ (i : Nat) (hi : i < gP.grid.colTot.elems.length),
      rColEls.ctxOut.b.HasLine (rColEls.idxOut i)
        (efIff (varAt (gP.grid.colTot.elems[i]'hi)) (varAt ((st.linDot v).sum.elems[i]'(by omega)))) :=
    fun i hi => by
      have hiN : i < n := by rw [hColTotLen] at hi; exact hi
      have h1 := rColEls.hasLine i hiN
      dsimp only [colTgt] at h1
      simp only [hi, ↓reduceDIte] at h1
      exact h1
  let rColCong := eqvSumCongr rColEls.ctxOut hGPColTotV hLDV (by omega) rColEls.idxOut hColEq
  let rEnd := eqvTrans rColCong.w.out (rColCong.w.preserve (rColEls.preserve rGrid.w.hasTarget))
    rColCong.w.hasTarget
  let wp : WirePushed ctx (efIff (varAt (st.sigmaPlus v).out) (varAt (st.linDot v).sum.out)) :=
    { out := rEnd.w.out
      idx := rEnd.w.idx
      hasTarget := rEnd.w.hasTarget
      preserve := fun h => rEnd.w.preserve (rColCong.w.preserve (rColEls.preserve (rGrid.w.preserve h)))
      stepDelta := 57 * (n + 1) * (V + 1) ^ 2 * cLtwStep
      symDelta := 57 * (n + 1) * (V + 1) ^ 2 * cLtwSymM 41
      stepsBound := bound4_le rEnd.w.stepsBound rColCong.w.stepsBound rColEls.stepsBound
        rGrid.w.stepsBound rGrid.hs le_rfl (by simpa [hColTotLen] using rColCong.hs) rEnd.hs
        (by have h := efLineB_bound n V (two_le_ltwVerts F) cLtwStep; omega)
      symBound := bound4_le rEnd.w.symBound rColCong.w.symBound rColEls.symBound
        rGrid.w.symBound rGrid.hy le_rfl (by simpa [hColTotLen] using rColCong.hy) rEnd.hy
        (by have h := efLineB_bound n V (two_le_ltwVerts F) (cLtwSymM 41); omega) }
  EqvRes.ofWP wp le_rfl le_rfl

end EABPBridge

end PNP.LiTzameretWang
