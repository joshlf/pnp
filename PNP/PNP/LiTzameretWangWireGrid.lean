/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LiTzameretWangEquivalenceAtlasCore

/-!
# Li-Tzameret-Wang `EF` Wire-Sum and Double-Sum Grid Engine

This module provides list-backed `𝔽₂` wire-sum algebra (`WireSum`, `efSumCongr`,
`efSumAllZero`, `efSumConstMult`, `efSumSameElems`, `efSumAdd`, `efSumScaleLeft`,
`efSumScaleRight`) and rectangular double-sum commutativity (`WireGrid`,
`circWireGrid`, `efWireGridComm`) built atop `PNP.LiTzameretWangEquivalenceAtlasCore`.
-/

noncomputable section

namespace PNP.LiTzameretWang

open Classical
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ExtendedFregeTFNPWitnessing
open PNP.ExtendedAndSubstitutionFrege

section WireGridAlgebra

/-- List-backed `WireSum` collecting intermediate XOR wires of a finite `𝔽₂` sum. -/
inductive WireSum where
  | nil (wZero : Nat)
  | cons (head tail out : Nat) (rest : WireSum)
  deriving Repr

/-- Output wire of a `WireSum`. -/
def WireSum.out : WireSum → Nat
  | .nil z => z
  | .cons _ _ o _ => o

/-- List of summand wires held by a `WireSum`. -/
def WireSum.elems : WireSum → List Nat
  | .nil _ => []
  | .cons h _ _ r => h :: r.elems

/-- Validity predicate asserting every step in a `WireSum` is realized as an XOR gate in `c`. -/
def WireSum.Valid {N₀ : Nat} (c : CircBuilder N₀) (wZero : Nat) : WireSum → Prop
  | .nil z => z = wZero
  | .cons h t o r => t = r.out ∧ IsGateAt c o (.xor h t) ∧ r.Valid c wZero

/-- `WireSum.Valid` is preserved under `CircExtends`. -/
theorem WireSum.mono {N₀ : Nat} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    {wZero : Nat} : {s : WireSum} → s.Valid c wZero → s.Valid c' wZero
  | .nil _, h => h
  | .cons _ _ _ _, ⟨ht, hg, hr⟩ => ⟨ht, hg.mono hc, WireSum.mono hc hr⟩

/-- Build a `WireSum` over a list of wires `ws` inside `CircBuilder`, adding `ws.length` XOR gates. -/
def circSumList {N₀ : Nat} (c : CircBuilder N₀) (wZero : Nat) (hz : wZero < c.numWires) :
    (ws : List Nat) → (∀ w ∈ ws, w < c.numWires) →
      Σ' p : CircBuilder N₀ × WireSum,
        CircExtends c p.1 ∧ p.2.Valid p.1 wZero ∧ p.2.elems = ws ∧
          p.2.out < p.1.numWires ∧ p.1.gates.length ≤ c.gates.length + ws.length
  | [], _ =>
      ⟨(c, .nil wZero), CircExtends.refl c, rfl, rfl, hz, by simp⟩
  | w :: rest, hws =>
      let hw : w < c.numWires := hws w List.mem_cons_self
      let hr := circSumList c wZero hz rest fun u hu => hws u (List.mem_cons_of_mem _ hu)
      let c1 := hr.1.1
      let rSum := hr.1.2
      have hw1 : w < c1.numWires := hr.2.1.lt_numWires hw
      have hout1 : rSum.out < c1.numWires := hr.2.2.2.2.1
      let step := circXor c1 w rSum.out hw1 hout1
      have hext : CircExtends c1 step.1 := CircBuilder.addGate_extends c1 _ _
      have hg : IsGateAt step.1 step.2 (.xor w rSum.out) := addGate_isGateAt c1 _ _
      have hglen : step.1.gates.length = c1.gates.length + 1 := addGate_gate_count c1 _ _
      ⟨ (step.1, .cons w rSum.out step.2 rSum),
        hr.2.1.trans hext,
        ⟨rfl, hg, WireSum.mono hext hr.2.2.1⟩,
        by dsimp only [rSum]; simp [WireSum.elems, hr.2.2.2.1],
        hg.lt,
        by dsimp only [c1] at hglen; have := hr.2.2.2.2.2; simp only [List.length_cons]; omega ⟩


private structure WireRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (S Y : Nat) where
  w : WirePushed ctx φ
  hs : w.stepDelta ≤ S
  hy : w.symDelta ≤ Y

private def WireRes.bind {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    {S1 Y1 S2 Y2 : Nat} (p : WireRes ctx φ S1 Y1) (q : WireRes p.w.out ψ S2 Y2)
    (S' Y' : Nat) (hS : S1 + S2 ≤ S') (hY : Y1 + Y2 ≤ Y') :
    WireRes ctx ψ S' Y' where
  w := p.w.bind q.w
  hs := by change p.w.stepDelta + q.w.stepDelta ≤ S'; have := p.hs; have := q.hs; omega
  hy := by change p.w.symDelta + q.w.symDelta ≤ Y'; have := p.hy; have := q.hy; omega

private def WireRes.widen {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    {S Y S' Y' : Nat} (p : WireRes ctx φ S Y) (hS : S ≤ S') (hY : Y ≤ Y') :
    WireRes ctx φ S' Y' where
  w := p.w
  hs := le_trans p.hs hS
  hy := le_trans p.hy hY

private def WireRes.toPushed {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    {S Y : Nat} (p : WireRes ctx φ S Y) : WirePushed ctx φ :=
  p.w.weaken S Y p.hs p.hy

private theorem efWireRefl_stepDelta_le {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (u : Nat) :
    (efWireRefl ctx u).stepDelta ≤ cRuleStep := by
  dsimp only [efWireRefl, efFormIffRefl, efWireApply0, efWireApply0M, WirePushed.weaken, cRuleStep]
  omega

private theorem efWireRefl_symDelta_le {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (u : Nat) :
    (efWireRefl ctx u).symDelta ≤ cRuleSym := by
  dsimp only [efWireRefl, efFormIffRefl, efWireApply0, efWireApply0M,
    WirePushed.weaken, cRuleSym, cWireSym]
  omega

private def efWireReflEq {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v : Nat} (h : u = v) :
    WireRes ctx (efIff (varAt u) (varAt v)) cRuleStep cRuleSym := by
  subst h
  exact ⟨efWireRefl ctx u, efWireRefl_stepDelta_le ctx u, efWireRefl_symDelta_le ctx u⟩

private def efWireSymmRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v i : Nat}
    (huv : ctx.b.HasLine i (efIff (varAt u) (varAt v))) :
    WireRes ctx (efIff (varAt v) (varAt u)) cRuleStep cRuleSym where
  w := efWireSymm ctx huv
  hs := by
    dsimp only [efWireSymm, efFormIffSymm, efWireApply1, efWireApply1M, WirePushed.weaken, cRuleStep]
    omega
  hy := by
    dsimp only [efWireSymm, efFormIffSymm, efWireApply1, efWireApply1M,
      WirePushed.weaken, cRuleSym, cWireSym]
    omega

private def efWireXorCongrRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w₁ w₂ a₁ b₁ a₂ b₂ i1 i2 : Nat}
    (gw1 : IsGateAt c w₁ (.xor a₁ b₁)) (gw2 : IsGateAt c w₂ (.xor a₂ b₂))
    (ha : ctx.b.HasLine i1 (efIff (varAt a₁) (varAt a₂)))
    (hb : ctx.b.HasLine i2 (efIff (varAt b₁) (varAt b₂))) :
    WireRes ctx (efIff (varAt w₁) (varAt w₂)) cRuleStep cRuleSym where
  w := efWireXorCongr ctx gw1 gw2 ha hb
  hs := le_rfl
  hy := le_rfl

private def efSumCongrAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} :
    (s1 s2 : WireSum) → s1.Valid c wZero → s2.Valid c wZero →
      (hlen : s1.elems.length = s2.elems.length) →
      (eqIdx : Nat → Nat) →
      (∀ (j : Nat) (hj : j < s1.elems.length),
        ctx.b.HasLine (eqIdx j)
          (efIff (varAt (s1.elems[j]'hj)) (varAt (s2.elems[j]'(by omega))))) →
      WireRes ctx (efIff (varAt s1.out) (varAt s2.out))
        ((s1.elems.length + 1) * cRuleStep) ((s1.elems.length + 1) * cRuleSym)
  | .nil z1, .nil z2, hz1, hz2, _, _, _ =>
      (efWireReflEq ctx (hz1.trans hz2.symm)).widen (by simp [WireSum.elems]) (by simp [WireSum.elems])
  | .nil _, .cons _ _ _ _, _, _, hlen, _, _ => by simp [WireSum.elems] at hlen
  | .cons _ _ _ _, .nil _, _, _, hlen, _, _ => by simp [WireSum.elems] at hlen
  | .cons h1 t1 o1 r1, .cons h2 t2 o2 r2, ⟨ht1, hg1, hr1⟩, ⟨ht2, hg2, hr2⟩, hlen, eqIdx, hEq =>
      let rTail := efSumCongrAux ctx r1 r2 hr1 hr2 (by simp [WireSum.elems] at hlen; exact hlen)
        (fun j => eqIdx (j + 1)) fun j hj => by
          have hj' : j + 1 < (WireSum.cons h1 t1 o1 r1).elems.length := by
            simp only [WireSum.elems, List.length_cons]; omega
          exact hEq (j + 1) hj'
      have hHead : rTail.w.out.b.HasLine (eqIdx 0) (efIff (varAt h1) (varAt h2)) :=
        rTail.w.preserve (hEq 0 (by simp [WireSum.elems]))
      have gw1 : IsGateAt c o1 (.xor h1 r1.out) := by simpa only [ht1] using hg1
      have gw2 : IsGateAt c o2 (.xor h2 r2.out) := by simpa only [ht2] using hg2
      let rStep := efWireXorCongrRes rTail.w.out gw1 gw2 hHead rTail.w.hasTarget
      rTail.bind rStep _ _
        (by simp [WireSum.elems]; nlinarith)
        (by simp [WireSum.elems]; nlinarith)

/-- Congruence across two `WireSum`s of equal length with pointwise equivalent summand wires. -/
def efSumCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {s1 s2 : WireSum} (h1 : s1.Valid c wZero) (h2 : s2.Valid c wZero)
    (hlen : s1.elems.length = s2.elems.length)
    (eqIdx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < s1.elems.length),
      ctx.b.HasLine (eqIdx j)
        (efIff (varAt (s1.elems[j]'hj)) (varAt (s2.elems[j]'(by omega))))) :
    WirePushed ctx (efIff (varAt s1.out) (varAt s2.out)) :=
  (efSumCongrAux ctx s1 s2 h1 h2 hlen eqIdx hEq).toPushed

/-- Step and symbol bounds for `efSumCongr`. -/
theorem efSumCongr_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {s1 s2 : WireSum} (h1 : s1.Valid c wZero) (h2 : s2.Valid c wZero)
    (hlen : s1.elems.length = s2.elems.length) (eqIdx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < s1.elems.length),
      ctx.b.HasLine (eqIdx j)
        (efIff (varAt (s1.elems[j]'hj)) (varAt (s2.elems[j]'(by omega))))) :
    (efSumCongr ctx h1 h2 hlen eqIdx hEq).stepDelta ≤ (s1.elems.length + 1) * cRuleStep ∧
      (efSumCongr ctx h1 h2 hlen eqIdx hEq).symDelta ≤ (s1.elems.length + 1) * cRuleSym :=
  ⟨le_rfl, le_rfl⟩

private def efIffTrans4 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {a b d e f : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 i3 i4 : Nat}
    (h1 : ctx.b.HasLine i1 (efIff a b)) (h2 : ctx.b.HasLine i2 (efIff b d))
    (h3 : ctx.b.HasLine i3 (efIff d e)) (h4 : ctx.b.HasLine i4 (efIff e f))
    (ha : a.formSize ≤ 41) (hb : b.formSize ≤ 41) (hd : d.formSize ≤ 41)
    (he : e.formSize ≤ 41) (hf : f.formSize ≤ 41) :
    WirePushed ctx (efIff a f) :=
  let r1 := efFormIffTrans ctx h1 h2 ha hb hd
  let r2 := efFormIffTrans r1.out r1.hasTarget (r1.preserve h3) ha hd he
  let r3 := efFormIffTrans r2.out r2.hasTarget (r2.preserve (r1.preserve h4)) ha he hf
  (r1.bind (r2.bind r3)).weaken (3 * cSchemaStep) (3 * cWireSym)
    (by change cSchemaStep + (cSchemaStep + cSchemaStep) ≤ _; omega)
    (by change cWireSym + (cWireSym + cWireSym) ≤ _; omega)

private def efFormXorPairZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 a b w i1 i2 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw : IsGateAt c w (.xor a b))
    (ha : ctx.b.HasLine i1 (efIff (varAt a) (varAt w0)))
    (hb : ctx.b.HasLine i2 (efIff (varAt b) (varAt w0))) :
    WireRes ctx (efIff (varAt w) (varAt w0)) cRuleStep cRuleSym :=
  let rU0 := efUnfoldGate ctx gw0
  let rUw := efUnfoldGate rU0.out gw
  let rA := efFormIffTrans rUw.out (rUw.preserve (rU0.preserve ha)) (rUw.preserve rU0.hasTarget)
    (by simp) (by simp) (by simp)
  let rB := efFormIffTrans rA.out (rA.preserve (rUw.preserve (rU0.preserve hb)))
    (rA.preserve (rUw.preserve rU0.hasTarget)) (by simp) (by simp) (by simp)
  let rCg := efFormXorCongr rB.out (rB.preserve rA.hasTarget) rB.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rSelf := efFormXorSelf rCg.out .falsum (by simp)
  let rT := efFormIffTrans rSelf.out (rSelf.preserve rCg.hasTarget) rSelf.hasTarget
    (by simp) (by simp) (by simp)
  let rBr := efWireBridge rT.out
    (rT.preserve (rSelf.preserve (rCg.preserve (rB.preserve (rA.preserve rUw.hasTarget)))))
    rT.hasTarget
    (rT.preserve (rSelf.preserve (rCg.preserve (rB.preserve (rA.preserve (rUw.preserve rU0.hasTarget))))))
    (by simp) (by simp)
  ⟨rU0.bind (rUw.bind (rA.bind (rB.bind (rCg.bind (rSelf.bind (rT.bind rBr)))))),
    by change 0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep +
         (cSchemaStep + 3 * cSchemaStep)))))) ≤ _; dsimp only [cRuleStep]; omega,
    by change 0 + (0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym +
         (cWireSym + 3 * cWireSym)))))) ≤ _; dsimp only [cRuleSym]; omega⟩

private def efSumAllZeroAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0) :
    (s : WireSum) → s.Valid c wZero →
      (idx : Nat → Nat) →
      (∀ (j : Nat) (hj : j < s.elems.length),
        ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt wZero))) →
      WireRes ctx (efIff (varAt s.out) (varAt wZero))
        ((s.elems.length + 1) * cRuleStep) ((s.elems.length + 1) * cRuleSym)
  | .nil z, hz, _, _ =>
      (efWireReflEq ctx hz).widen (by simp [WireSum.elems]) (by simp [WireSum.elems])
  | .cons h t o r, ⟨ht, hg, hr⟩, idx, hZ =>
      let rTail := efSumAllZeroAux ctx gw0 r hr (fun j => idx (j + 1)) fun j hj => by
        have hj' : j + 1 < (WireSum.cons h t o r).elems.length := by
          simp only [WireSum.elems, List.length_cons]; omega
        exact hZ (j + 1) hj'
      have hHead : rTail.w.out.b.HasLine (idx 0) (efIff (varAt h) (varAt wZero)) :=
        rTail.w.preserve (hZ 0 (by simp [WireSum.elems]))
      have gw : IsGateAt c o (.xor h r.out) := by simpa only [ht] using hg
      rTail.bind (efFormXorPairZero rTail.w.out gw0 gw hHead rTail.w.hasTarget) _ _
        (by simp [WireSum.elems]; nlinarith)
        (by simp [WireSum.elems]; nlinarith)

/-- If every summand of a `WireSum` is equivalent to `wZero`, then the sum is equivalent to `wZero`. -/
def efSumAllZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {s : WireSum} (hs : s.Valid c wZero) (idx : Nat → Nat)
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length),
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt wZero))) :
    WirePushed ctx (efIff (varAt s.out) (varAt wZero)) :=
  (efSumAllZeroAux ctx gw0 s hs idx hZ).toPushed

/-- Step and symbol bounds for `efSumAllZero`. -/
theorem efSumAllZero_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {s : WireSum} (hs : s.Valid c wZero) (idx : Nat → Nat)
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length),
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt wZero))) :
    (efSumAllZero ctx gw0 hs idx hZ).stepDelta ≤ (s.elems.length + 1) * cRuleStep ∧
      (efSumAllZero ctx gw0 hs idx hZ).symDelta ≤ (s.elems.length + 1) * cRuleSym :=
  ⟨le_rfl, le_rfl⟩

private def efWireXorBoolConst {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero wTarget h t o i1 i2 : Nat}
    (gw0 : IsGateAt c wZero .const0) (gw : IsGateAt c o (.xor h t))
    (bH bT : Bool)
    (hh : ctx.b.HasLine i1 (efIff (varAt h) (varAt (if bH then wTarget else wZero))))
    (ht : ctx.b.HasLine i2 (efIff (varAt t) (varAt (if bT then wTarget else wZero)))) :
    WireRes ctx (efIff (varAt o) (varAt (if xor bH bT then wTarget else wZero)))
      cRuleStep cRuleSym :=
  match bH, bT, hh, ht with
  | false, false, hh, ht =>
      efFormXorPairZero ctx gw0 gw hh ht
  | false, true, hh, ht =>
      let rU0 := efUnfoldGate ctx gw0
      let rUw := efUnfoldGate rU0.out gw
      let rH := efFormIffTrans rUw.out (rUw.preserve (rU0.preserve hh)) (rUw.preserve rU0.hasTarget)
        (by simp) (by simp) (by simp)
      let rCg := efFormXorCongr rH.out rH.hasTarget (rH.preserve (rUw.preserve (rU0.preserve ht)))
        (by simp) (by simp) (by simp) (by simp)
      let rZL := efFormXorZeroLeft rCg.out (varAt wTarget) (by simp)
      let rT1 := efFormIffTrans rZL.out (rZL.preserve rCg.hasTarget) rZL.hasTarget
        (by simp) (by simp) (by simp)
      let rOut := efFormIffTrans rT1.out
        (rT1.preserve (rZL.preserve (rCg.preserve (rH.preserve rUw.hasTarget))))
        rT1.hasTarget (by simp) (by simp) (by simp)
      let rAll := rU0.bind (rUw.bind (rH.bind (rCg.bind (rZL.bind (rT1.bind rOut)))))
      have hst : rAll.stepDelta ≤ cRuleStep := by
        have heq : rAll.stepDelta =
            0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep + cSchemaStep))))) := rfl
        rw [heq]; dsimp only [cRuleStep]; omega
      have hsy : rAll.symDelta ≤ cRuleSym := by
        have heq : rAll.symDelta =
            0 + (0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym + cWireSym))))) := rfl
        rw [heq]; dsimp only [cRuleSym]; omega
      ⟨rAll, hst, hsy⟩
  | true, false, hh, ht =>
      let rU0 := efUnfoldGate ctx gw0
      let rUw := efUnfoldGate rU0.out gw
      let rT := efFormIffTrans rUw.out (rUw.preserve (rU0.preserve ht)) (rUw.preserve rU0.hasTarget)
        (by simp) (by simp) (by simp)
      let rCg := efFormXorCongr rT.out (rT.preserve (rUw.preserve (rU0.preserve hh))) rT.hasTarget
        (by simp) (by simp) (by simp) (by simp)
      let rZR := efFormXorZeroRight rCg.out (varAt wTarget) (by simp)
      let rT1 := efFormIffTrans rZR.out (rZR.preserve rCg.hasTarget) rZR.hasTarget
        (by simp) (by simp) (by simp)
      let rOut := efFormIffTrans rT1.out
        (rT1.preserve (rZR.preserve (rCg.preserve (rT.preserve rUw.hasTarget))))
        rT1.hasTarget (by simp) (by simp) (by simp)
      let rAll := rU0.bind (rUw.bind (rT.bind (rCg.bind (rZR.bind (rT1.bind rOut)))))
      have hst : rAll.stepDelta ≤ cRuleStep := by
        have heq : rAll.stepDelta =
            0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep + cSchemaStep))))) := rfl
        rw [heq]; dsimp only [cRuleStep]; omega
      have hsy : rAll.symDelta ≤ cRuleSym := by
        have heq : rAll.symDelta =
            0 + (0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym + cWireSym))))) := rfl
        rw [heq]; dsimp only [cRuleSym]; omega
      ⟨rAll, hst, hsy⟩
  | true, true, hh, ht =>
      let rU0 := efUnfoldGate ctx gw0
      let rUw := efUnfoldGate rU0.out gw
      let rCg := efFormXorCongr rUw.out (rUw.preserve (rU0.preserve hh)) (rUw.preserve (rU0.preserve ht))
        (by simp) (by simp) (by simp) (by simp)
      let rSelf := efFormXorSelf rCg.out (varAt wTarget) (by simp)
      let rT1 := efFormIffTrans rSelf.out (rSelf.preserve rCg.hasTarget) rSelf.hasTarget
        (by simp) (by simp) (by simp)
      let rBr := efWireBridge rT1.out
        (rT1.preserve (rSelf.preserve (rCg.preserve rUw.hasTarget)))
        rT1.hasTarget
        (rT1.preserve (rSelf.preserve (rCg.preserve (rUw.preserve rU0.hasTarget))))
        (by simp) (by simp)
      let rAll := rU0.bind (rUw.bind (rCg.bind (rSelf.bind (rT1.bind rBr))))
      have hst : rAll.stepDelta ≤ cRuleStep := by
        have heq : rAll.stepDelta =
            0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + 3 * cSchemaStep)))) := rfl
        rw [heq]; dsimp only [cRuleStep]; omega
      have hsy : rAll.symDelta ≤ cRuleSym := by
        have heq : rAll.symDelta =
            0 + (0 + (cWireSym + (cWireSym + (cWireSym + 3 * cWireSym)))) := rfl
        rw [heq]; dsimp only [cRuleSym]; omega
      ⟨rAll, hst, hsy⟩

private def efSumConstMultAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (wTarget : Nat) :
    (s : WireSum) → s.Valid c wZero → (coeffs : List Bool) →
      (hlen : s.elems.length = coeffs.length) → (idx : Nat → Nat) →
      (∀ (j : Nat) (hj : j < s.elems.length),
        ctx.b.HasLine (idx j)
          (efIff (varAt (s.elems[j]'hj)) (varAt (if coeffs[j]'(by omega) then wTarget else wZero)))) →
      WireRes ctx (efIff (varAt s.out) (varAt (if coeffs.foldr xor false then wTarget else wZero)))
        ((s.elems.length + 1) * cRuleStep) ((s.elems.length + 1) * cRuleSym)
  | .nil z, hz, [], _, _, _ =>
      (efWireReflEq ctx hz).widen (by simp [WireSum.elems]) (by simp [WireSum.elems])
  | .nil _, _, _ :: _, hlen, _, _ => by simp [WireSum.elems] at hlen
  | .cons _ _ _ _, _, [], hlen, _, _ => by simp [WireSum.elems] at hlen
  | .cons h t o r, ⟨ht, hg, hr⟩, b :: restB, hlen, idx, hEq =>
      let rTail := efSumConstMultAux ctx gw0 wTarget r hr restB
        (by simp [WireSum.elems] at hlen; exact hlen)
        (fun j => idx (j + 1)) fun j hj => by
          have hj' : j + 1 < (WireSum.cons h t o r).elems.length := by
            simp only [WireSum.elems, List.length_cons]; omega
          exact hEq (j + 1) hj'
      have hHead : rTail.w.out.b.HasLine (idx 0)
          (efIff (varAt h) (varAt (if b then wTarget else wZero))) :=
        rTail.w.preserve (hEq 0 (by simp [WireSum.elems]))
      have gw : IsGateAt c o (.xor h r.out) := by simpa only [ht] using hg
      let rStep := efWireXorBoolConst rTail.w.out gw0 gw b (restB.foldr xor false) hHead rTail.w.hasTarget
      rTail.bind rStep _ _
        (by simp [WireSum.elems]; nlinarith)
        (by simp [WireSum.elems]; nlinarith)

/-- Evaluate a `WireSum` whose terms are Boolean multiples of a single wire `wTarget` in `EF`. -/
def efSumConstMult {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (wTarget : Nat) {s : WireSum} (hs : s.Valid c wZero) (coeffs : List Bool)
    (hlen : s.elems.length = coeffs.length) (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < s.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (s.elems[j]'hj)) (varAt (if coeffs[j]'(by omega) then wTarget else wZero)))) :
    WirePushed ctx (efIff (varAt s.out) (varAt (if coeffs.foldr xor false then wTarget else wZero))) :=
  (efSumConstMultAux ctx gw0 wTarget s hs coeffs hlen idx hEq).toPushed

/-- Step and symbol bounds for `efSumConstMult`. -/
theorem efSumConstMult_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (wTarget : Nat) {s : WireSum} (hs : s.Valid c wZero) (coeffs : List Bool)
    (hlen : s.elems.length = coeffs.length) (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < s.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (s.elems[j]'hj)) (varAt (if coeffs[j]'(by omega) then wTarget else wZero)))) :
    (efSumConstMult ctx gw0 wTarget hs coeffs hlen idx hEq).stepDelta ≤
        (s.elems.length + 1) * cRuleStep ∧
      (efSumConstMult ctx gw0 wTarget hs coeffs hlen idx hEq).symDelta ≤
        (s.elems.length + 1) * cRuleSym :=
  ⟨le_rfl, le_rfl⟩

private def efSumSameElemsAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} :
    (s1 s2 : WireSum) → s1.Valid c wZero → s2.Valid c wZero → s1.elems = s2.elems →
      WireRes ctx (efIff (varAt s1.out) (varAt s2.out))
        ((s1.elems.length + 1) * (2 * cRuleStep)) ((s1.elems.length + 1) * (2 * cRuleSym))
  | .nil z1, .nil z2, hz1, hz2, _ =>
      (efWireReflEq ctx (hz1.trans hz2.symm)).widen
        (by simp [WireSum.elems]; omega) (by simp [WireSum.elems]; omega)
  | .nil _, .cons _ _ _ _, _, _, heq => by simp [WireSum.elems] at heq
  | .cons _ _ _ _, .nil _, _, _, heq => by simp [WireSum.elems] at heq
  | .cons h1 t1 o1 r1, .cons h2 t2 o2 r2, ⟨ht1, hg1, hr1⟩, ⟨ht2, hg2, hr2⟩, heq =>
      let hheq : h1 = h2 ∧ r1.elems = r2.elems := by
        simpa only [WireSum.elems, List.cons.injEq] using heq
      let rTail := efSumSameElemsAux ctx r1 r2 hr1 hr2 hheq.2
      let rRefl : WireRes rTail.w.out (efIff (varAt h1) (varAt h2)) cRuleStep cRuleSym :=
        efWireReflEq rTail.w.out hheq.1
      have gw1 : IsGateAt c o1 (.xor h1 r1.out) := by simpa only [ht1] using hg1
      have gw2 : IsGateAt c o2 (.xor h2 r2.out) := by simpa only [ht2] using hg2
      let rMid := rTail.bind rRefl
        ((r1.elems.length + 1) * (2 * cRuleStep) + cRuleStep)
        ((r1.elems.length + 1) * (2 * cRuleSym) + cRuleSym)
        le_rfl le_rfl
      let rXor := efWireXorCongrRes rMid.w.out gw1 gw2
        (rRefl.w.hasTarget) (rRefl.w.preserve rTail.w.hasTarget)
      rMid.bind rXor _ _
        (by simp [WireSum.elems]; nlinarith)
        (by simp [WireSum.elems]; nlinarith)

/-- Reflexivity congruence across two `WireSum`s with identical element lists. -/
def efSumSameElems {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {s1 s2 : WireSum} (h1 : s1.Valid c wZero) (h2 : s2.Valid c wZero) (heq : s1.elems = s2.elems) :
    WirePushed ctx (efIff (varAt s1.out) (varAt s2.out)) :=
  (efSumSameElemsAux ctx s1 s2 h1 h2 heq).toPushed

/-- Step and symbol bounds for `efSumSameElems`. -/
theorem efSumSameElems_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {s1 s2 : WireSum} (h1 : s1.Valid c wZero) (h2 : s2.Valid c wZero) (heq : s1.elems = s2.elems) :
    (efSumSameElems ctx h1 h2 heq).stepDelta ≤ (s1.elems.length + 1) * (2 * cRuleStep) ∧
      (efSumSameElems ctx h1 h2 heq).symDelta ≤ (s1.elems.length + 1) * (2 * cRuleSym) :=
  ⟨le_rfl, le_rfl⟩

private def efXorSymPair {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {o1 o2 a b r1 r2 i1 i2 : Nat}
    (h1 : ctx.b.HasLine i1 (efIff (varAt o1) (efXor (varAt a) (varAt r1))))
    (h2 : ctx.b.HasLine i2 (efIff (varAt o2) (efXor (varAt b) (varAt r2)))) :
    WirePushed ctx
      (efIff (efXor (efXor (varAt a) (varAt r1)) (efXor (varAt b) (varAt r2)))
        (efXor (varAt o1) (varAt o2))) :=
  let rS1 := efFormIffSymm ctx h1 (by simp) (by simp)
  let rS2 := efFormIffSymm rS1.out (rS1.preserve h2) (by simp) (by simp)
  let rCg := efFormXorCongr rS2.out (rS2.preserve rS1.hasTarget) rS2.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  (rS1.bind (rS2.bind rCg)).weaken (3 * cSchemaStep) (3 * cWireSym)
    (by change cSchemaStep + (cSchemaStep + cSchemaStep) ≤ _; omega)
    (by change cWireSym + (cWireSym + cWireSym) ≤ _; omega)

private def efSumAddNilEq {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero z1 z2 zS : Nat}
    (gw0 : IsGateAt c wZero .const0) (h1 : z1 = wZero) (h2 : z2 = wZero) (hS : zS = wZero) :
    WireRes ctx (efIff (varAt zS) (efXor (varAt z1) (varAt z2))) cRuleStep cRuleSym := by
  rw [h1, h2, hS]
  let rU0 := efUnfoldGate ctx gw0
  let rSelf := efFormXorSelf rU0.out (varAt wZero) (by simp)
  let rS := efFormIffSymm rSelf.out rSelf.hasTarget (by simp) (by simp)
  let rT := efFormIffTrans rS.out (rS.preserve (rSelf.preserve rU0.hasTarget)) rS.hasTarget
    (by simp) (by simp) (by simp)
  exact ⟨rU0.bind (rSelf.bind (rS.bind rT)),
    by change 0 + (cSchemaStep + (cSchemaStep + cSchemaStep)) ≤ _; dsimp only [cRuleStep]; omega,
    by change 0 + (cWireSym + (cWireSym + cWireSym)) ≤ _; dsimp only [cRuleSym]; omega⟩

private def efSumAddStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {oSum o1 o2 ab a b rS r1 r2 iHead iTail : Nat}
    (gwSum : IsGateAt c oSum (.xor ab rS)) (gw1 : IsGateAt c o1 (.xor a r1))
    (gw2 : IsGateAt c o2 (.xor b r2))
    (hHead : ctx.b.HasLine iHead (efIff (varAt ab) (efXor (varAt a) (varAt b))))
    (hTail : ctx.b.HasLine iTail (efIff (varAt rS) (efXor (varAt r1) (varAt r2)))) :
    WireRes ctx (efIff (varAt oSum) (efXor (varAt o1) (varAt o2))) cRuleStep cRuleSym :=
  let rUsum := efUnfoldGate ctx gwSum
  let rU1 := efUnfoldGate rUsum.out gw1
  let rU2 := efUnfoldGate rU1.out gw2
  let rC1 := efFormXorCongr rU2.out
    (rU2.preserve (rU1.preserve (rUsum.preserve hHead)))
    (rU2.preserve (rU1.preserve (rUsum.preserve hTail)))
    (by simp) (by simp) (by simp) (by simp)
  let rSw := efFormXorSwapMiddle rC1.out (varAt a) (varAt b) (varAt r1) (varAt r2)
    (by simp) (by simp) (by simp) (by simp)
  let rSym := efXorSymPair rSw.out
    (rSw.preserve (rC1.preserve (rU2.preserve rU1.hasTarget)))
    (rSw.preserve (rC1.preserve rU2.hasTarget))
  let rCh := efIffTrans4 rSym.out
    (rSym.preserve (rSw.preserve (rC1.preserve (rU2.preserve (rU1.preserve rUsum.hasTarget)))))
    (rSym.preserve (rSw.preserve rC1.hasTarget))
    (rSym.preserve rSw.hasTarget)
    rSym.hasTarget
    (by simp) (by simp) (by simp) (by simp) (by simp)
  let rAll := rUsum.bind (rU1.bind (rU2.bind (rC1.bind (rSw.bind (rSym.bind rCh)))))
  have hst : rAll.stepDelta ≤ cRuleStep := by
    have heq : rAll.stepDelta =
        0 + (0 + (0 + (cSchemaStep + (cSchemaStep + (3 * cSchemaStep + 3 * cSchemaStep))))) := rfl
    rw [heq]; dsimp only [cRuleStep]; omega
  have hsy : rAll.symDelta ≤ cRuleSym := by
    have heq : rAll.symDelta =
        0 + (0 + (0 + (cWireSym + (cWireSym + (3 * cWireSym + 3 * cWireSym))))) := rfl
    rw [heq]; dsimp only [cRuleSym]; omega
  ⟨rAll, hst, hsy⟩

private def efSumAddAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0) :
    (s1 s2 sSum : WireSum) → s1.Valid c wZero → s2.Valid c wZero → sSum.Valid c wZero →
      (hlen12 : s1.elems.length = s2.elems.length) →
      (hlenS : sSum.elems.length = s1.elems.length) →
      (idx : Nat → Nat) →
      (∀ (j : Nat) (hj : j < sSum.elems.length),
        ctx.b.HasLine (idx j)
          (efIff (varAt (sSum.elems[j]'hj))
            (efXor (varAt (s1.elems[j]'(by omega))) (varAt (s2.elems[j]'(by omega)))))) →
      WireRes ctx (efIff (varAt sSum.out) (efXor (varAt s1.out) (varAt s2.out)))
        ((s1.elems.length + 1) * cRuleStep) ((s1.elems.length + 1) * cRuleSym)
  | .nil z1, .nil z2, .nil zS, hz1, hz2, hzS, _, _, _, _ =>
      (efSumAddNilEq ctx gw0 hz1 hz2 hzS).widen
        (by simp [WireSum.elems]) (by simp [WireSum.elems])
  | .cons a t1 o1 r1, .cons b t2 o2 r2, .cons ab tS oS rS,
      ⟨ht1, hg1, hr1⟩, ⟨ht2, hg2, hr2⟩, ⟨htS, hgS, hrS⟩, hlen12, hlenS, idx, hEq =>
      let rTail := efSumAddAux ctx gw0 r1 r2 rS hr1 hr2 hrS
        (by simp [WireSum.elems] at hlen12; exact hlen12)
        (by simp [WireSum.elems] at hlenS; exact hlenS)
        (fun j => idx (j + 1)) fun j hj => by
          have hj' : j + 1 < (WireSum.cons ab tS oS rS).elems.length := by
            simp only [WireSum.elems, List.length_cons]; omega
          exact hEq (j + 1) hj'
      have hHead : rTail.w.out.b.HasLine (idx 0) (efIff (varAt ab) (efXor (varAt a) (varAt b))) :=
        rTail.w.preserve (hEq 0 (by simp [WireSum.elems]))
      have gwS : IsGateAt c oS (.xor ab rS.out) := by simpa only [htS] using hgS
      have gw1 : IsGateAt c o1 (.xor a r1.out) := by simpa only [ht1] using hg1
      have gw2 : IsGateAt c o2 (.xor b r2.out) := by simpa only [ht2] using hg2
      rTail.bind (efSumAddStep rTail.w.out gwS gw1 gw2 hHead rTail.w.hasTarget) _ _
        (by simp [WireSum.elems]; nlinarith)
        (by simp [WireSum.elems]; nlinarith)
  | .nil _, .cons _ _ _ _, _, _, _, _, hlen12, _, _, _ => by simp [WireSum.elems] at hlen12
  | .cons _ _ _ _, .nil _, _, _, _, _, hlen12, _, _, _ => by simp [WireSum.elems] at hlen12
  | .nil _, .nil _, .cons _ _ _ _, _, _, _, _, hlenS, _, _ => by simp [WireSum.elems] at hlenS
  | .cons _ _ _ _, .cons _ _ _ _, .nil _, _, _, _, _, hlenS, _, _ => by simp [WireSum.elems] at hlenS

/-- Pointwise XOR addition of two `WireSum`s in `EF`: `sSum.out ↔ s1.out ⊕ s2.out`. -/
def efSumAdd {n ext0 : Nat} {hyps : List (FregeFormula n)}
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
    WirePushed ctx (efIff (varAt sSum.out) (efXor (varAt s1.out) (varAt s2.out))) :=
  (efSumAddAux ctx gw0 s1 s2 sSum h1 h2 hS hlen12 hlenS idx hEq).toPushed

/-- Step and symbol bounds for `efSumAdd`. -/
theorem efSumAdd_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {s1 s2 sSum : WireSum} (h1 : s1.Valid c wZero) (h2 : s2.Valid c wZero) (hS : sSum.Valid c wZero)
    (hlen12 : s1.elems.length = s2.elems.length) (hlenS : sSum.elems.length = s1.elems.length)
    (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < sSum.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (sSum.elems[j]'hj))
          (efXor (varAt (s1.elems[j]'(by omega))) (varAt (s2.elems[j]'(by omega)))))) :
    (efSumAdd ctx gw0 h1 h2 hS hlen12 hlenS idx hEq).stepDelta ≤ (s1.elems.length + 1) * cRuleStep ∧
      (efSumAdd ctx gw0 h1 h2 hS hlen12 hlenS idx hEq).symDelta ≤ (s1.elems.length + 1) * cRuleSym :=
  ⟨le_rfl, le_rfl⟩

private def efAndRightXorSym {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (cWire oX x rX : Nat) {iOx : Nat}
    (hOx : ctx.b.HasLine iOx (efIff (varAt oX) (efXor (varAt x) (varAt rX)))) :
    WirePushed ctx (efIff (efAnd (varAt cWire) (efXor (varAt x) (varAt rX)))
      (efAnd (varAt cWire) (varAt oX))) :=
  let rCw := efWireRefl ctx cWire
  let rSym := efFormIffSymm rCw.out (rCw.preserve hOx) (by simp) (by simp)
  let rCg := efFormAndCongr rSym.out (rSym.preserve rCw.hasTarget) rSym.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  have hst : (rCw.bind (rSym.bind rCg)).stepDelta ≤ 3 * cSchemaStep := by
    have heq : (rCw.bind (rSym.bind rCg)).stepDelta = cSchemaStep + (cSchemaStep + cSchemaStep) := rfl
    rw [heq]; omega
  have hsy : (rCw.bind (rSym.bind rCg)).symDelta ≤ 3 * cWireSym := by
    have heq : (rCw.bind (rSym.bind rCg)).symDelta = cWireSym + (cWireSym + cWireSym) := rfl
    rw [heq]; omega
  (rCw.bind (rSym.bind rCg)).weaken (3 * cSchemaStep) (3 * cWireSym) hst hsy

private def efAndLeftXorSym {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (cWire oX x rX : Nat) {iOx : Nat}
    (hOx : ctx.b.HasLine iOx (efIff (varAt oX) (efXor (varAt x) (varAt rX)))) :
    WirePushed ctx (efIff (efAnd (efXor (varAt x) (varAt rX)) (varAt cWire))
      (efAnd (varAt oX) (varAt cWire))) :=
  let rCw := efWireRefl ctx cWire
  let rSym := efFormIffSymm rCw.out (rCw.preserve hOx) (by simp) (by simp)
  let rCg := efFormAndCongr rSym.out rSym.hasTarget (rSym.preserve rCw.hasTarget)
    (by simp) (by simp) (by simp) (by simp)
  have hst : (rCw.bind (rSym.bind rCg)).stepDelta ≤ 3 * cSchemaStep := by
    have heq : (rCw.bind (rSym.bind rCg)).stepDelta = cSchemaStep + (cSchemaStep + cSchemaStep) := rfl
    rw [heq]; omega
  have hsy : (rCw.bind (rSym.bind rCg)).symDelta ≤ 3 * cWireSym := by
    have heq : (rCw.bind (rSym.bind rCg)).symDelta = cWireSym + (cWireSym + cWireSym) := rfl
    rw [heq]; omega
  (rCw.bind (rSym.bind rCg)).weaken (3 * cSchemaStep) (3 * cWireSym) hst hsy

private def efSumScaleLeftNilEq {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero zX zCX : Nat}
    (gw0 : IsGateAt c wZero .const0) (hX : zX = wZero) (hCX : zCX = wZero)
    (cWire : Nat) :
    WireRes ctx (efIff (varAt zCX) (efAnd (varAt cWire) (varAt zX))) cRuleStep cRuleSym := by
  rw [hX, hCX]
  let rU0 := efUnfoldGate ctx gw0
  let rAZ := efFormAndZeroRight rU0.out (varAt cWire) (by simp)
  let rAZs := efFormIffSymm rAZ.out rAZ.hasTarget (by simp) (by simp)
  let rCw := efWireRefl rAZs.out cWire
  let rU0s := efFormIffSymm rCw.out
    (rCw.preserve (rAZs.preserve (rAZ.preserve rU0.hasTarget))) (by simp) (by simp)
  let rCg := efFormAndCongr rU0s.out (rU0s.preserve rCw.hasTarget) rU0s.hasTarget
    (by simp) (by simp) (by simp) (by simp)
  let rT1 := efFormIffTrans rCg.out
    (rCg.preserve (rU0s.preserve (rCw.preserve (rAZs.preserve (rAZ.preserve rU0.hasTarget)))))
    (rCg.preserve (rU0s.preserve (rCw.preserve rAZs.hasTarget))) (by simp) (by simp) (by simp)
  let rT2 := efFormIffTrans rT1.out rT1.hasTarget (rT1.preserve rCg.hasTarget)
    (by simp) (by simp) (by simp)
  exact ⟨rU0.bind (rAZ.bind (rAZs.bind (rCw.bind (rU0s.bind (rCg.bind (rT1.bind rT2)))))),
    by change 0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep +
         (cSchemaStep + (cSchemaStep + cSchemaStep)))))) ≤ _; dsimp only [cRuleStep]; omega,
    by change 0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym +
         (cWireSym + (cWireSym + cWireSym)))))) ≤ _; dsimp only [cRuleSym]; omega⟩

private def efSumScaleLeftStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (cWire : Nat) {oCX oX cx x rCX rX iHead iTail : Nat}
    (gwCX : IsGateAt c oCX (.xor cx rCX)) (gwX : IsGateAt c oX (.xor x rX))
    (hHead : ctx.b.HasLine iHead (efIff (varAt cx) (efAnd (varAt cWire) (varAt x))))
    (hTail : ctx.b.HasLine iTail (efIff (varAt rCX) (efAnd (varAt cWire) (varAt rX)))) :
    WireRes ctx (efIff (varAt oCX) (efAnd (varAt cWire) (varAt oX))) cRuleStep cRuleSym :=
  let rUcx := efUnfoldGate ctx gwCX
  let rUx := efUnfoldGate rUcx.out gwX
  let rC1 := efFormXorCongr rUx.out
    (rUx.preserve (rUcx.preserve hHead)) (rUx.preserve (rUcx.preserve hTail))
    (by simp) (by simp) (by simp) (by simp)
  let rDist0 := efFormAndDistribXorLeft rC1.out (varAt cWire) (varAt x) (varAt rX)
    (by simp) (by simp) (by simp)
  let rDist := efFormIffSymm rDist0.out rDist0.hasTarget (by simp) (by simp)
  let rSym := efAndRightXorSym rDist.out cWire oX x rX
    (rDist.preserve (rDist0.preserve (rC1.preserve rUx.hasTarget)))
  let rCh := efIffTrans4 rSym.out
    (rSym.preserve (rDist.preserve (rDist0.preserve (rC1.preserve (rUx.preserve rUcx.hasTarget)))))
    (rSym.preserve (rDist.preserve (rDist0.preserve rC1.hasTarget)))
    (rSym.preserve rDist.hasTarget)
    rSym.hasTarget
    (by simp) (by simp) (by simp) (by simp) (by simp)
  ⟨rUcx.bind (rUx.bind (rC1.bind (rDist0.bind (rDist.bind (rSym.bind rCh))))),
    by change 0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep +
         (3 * cSchemaStep + 3 * cSchemaStep))))) ≤ _; dsimp only [cRuleStep]; omega,
    by change 0 + (0 + (cWireSym + (cWireSym + (cWireSym +
         (3 * cWireSym + 3 * cWireSym))))) ≤ _; dsimp only [cRuleSym]; omega⟩

private def efSumScaleLeftAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (cWire : Nat) :
    (sX sCX : WireSum) → sX.Valid c wZero → sCX.Valid c wZero →
      (hlen : sCX.elems.length = sX.elems.length) → (idx : Nat → Nat) →
      (∀ (j : Nat) (hj : j < sCX.elems.length),
        ctx.b.HasLine (idx j)
          (efIff (varAt (sCX.elems[j]'hj)) (efAnd (varAt cWire) (varAt (sX.elems[j]'(by omega)))))) →
      WireRes ctx (efIff (varAt sCX.out) (efAnd (varAt cWire) (varAt sX.out)))
        ((sX.elems.length + 1) * cRuleStep) ((sX.elems.length + 1) * cRuleSym)
  | .nil zX, .nil zCX, hzX, hzCX, _, _, _ =>
      (efSumScaleLeftNilEq ctx gw0 hzX hzCX cWire).widen
        (by simp [WireSum.elems]) (by simp [WireSum.elems])
  | .cons x tX oX rX, .cons cx tCX oCX rCX, ⟨htX, hgX, hrX⟩, ⟨htCX, hgCX, hrCX⟩, hlen, idx, hEq =>
      let rTail := efSumScaleLeftAux ctx gw0 cWire rX rCX hrX hrCX
        (by simp [WireSum.elems] at hlen; exact hlen)
        (fun j => idx (j + 1)) fun j hj => by
          have hj' : j + 1 < (WireSum.cons cx tCX oCX rCX).elems.length := by
            simp only [WireSum.elems, List.length_cons]; omega
          exact hEq (j + 1) hj'
      have hHead : rTail.w.out.b.HasLine (idx 0) (efIff (varAt cx) (efAnd (varAt cWire) (varAt x))) :=
        rTail.w.preserve (hEq 0 (by simp [WireSum.elems]))
      have gwCX : IsGateAt c oCX (.xor cx rCX.out) := by simpa only [htCX] using hgCX
      have gwX : IsGateAt c oX (.xor x rX.out) := by simpa only [htX] using hgX
      rTail.bind (efSumScaleLeftStep rTail.w.out cWire gwCX gwX hHead rTail.w.hasTarget) _ _
        (by simp [WireSum.elems]; nlinarith)
        (by simp [WireSum.elems]; nlinarith)
  | .nil _, .cons _ _ _ _, _, _, hlen, _, _ => by simp [WireSum.elems] at hlen
  | .cons _ _ _ _, .nil _, _, _, hlen, _, _ => by simp [WireSum.elems] at hlen

/-- Left-distributivity of conjunction across XOR `WireSum`: `sCX.out ↔ cWire ∧ sX.out`. -/
def efSumScaleLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (cWire : Nat) {sX sCX : WireSum} (hX : sX.Valid c wZero) (hCX : sCX.Valid c wZero)
    (hlen : sCX.elems.length = sX.elems.length) (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < sCX.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (sCX.elems[j]'hj)) (efAnd (varAt cWire) (varAt (sX.elems[j]'(by omega)))))) :
    WirePushed ctx (efIff (varAt sCX.out) (efAnd (varAt cWire) (varAt sX.out))) :=
  (efSumScaleLeftAux ctx gw0 cWire sX sCX hX hCX hlen idx hEq).toPushed

/-- Step and symbol bounds for `efSumScaleLeft`. -/
theorem efSumScaleLeft_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (cWire : Nat) {sX sCX : WireSum} (hX : sX.Valid c wZero) (hCX : sCX.Valid c wZero)
    (hlen : sCX.elems.length = sX.elems.length) (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < sCX.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (sCX.elems[j]'hj)) (efAnd (varAt cWire) (varAt (sX.elems[j]'(by omega)))))) :
    (efSumScaleLeft ctx gw0 cWire hX hCX hlen idx hEq).stepDelta ≤ (sX.elems.length + 1) * cRuleStep ∧
      (efSumScaleLeft ctx gw0 cWire hX hCX hlen idx hEq).symDelta ≤ (sX.elems.length + 1) * cRuleSym :=
  ⟨le_rfl, le_rfl⟩

private def efSumScaleRightNilEq {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero zX zXC : Nat}
    (gw0 : IsGateAt c wZero .const0) (hX : zX = wZero) (hXC : zXC = wZero)
    (cWire : Nat) :
    WireRes ctx (efIff (varAt zXC) (efAnd (varAt zX) (varAt cWire))) cRuleStep cRuleSym := by
  rw [hX, hXC]
  let rU0 := efUnfoldGate ctx gw0
  let rAZ := efFormAndZeroLeft rU0.out (varAt cWire) (by simp)
  let rAZs := efFormIffSymm rAZ.out rAZ.hasTarget (by simp) (by simp)
  let rCw := efWireRefl rAZs.out cWire
  let rU0s := efFormIffSymm rCw.out
    (rCw.preserve (rAZs.preserve (rAZ.preserve rU0.hasTarget))) (by simp) (by simp)
  let rCg := efFormAndCongr rU0s.out rU0s.hasTarget (rU0s.preserve rCw.hasTarget)
    (by simp) (by simp) (by simp) (by simp)
  let rT1 := efFormIffTrans rCg.out
    (rCg.preserve (rU0s.preserve (rCw.preserve (rAZs.preserve (rAZ.preserve rU0.hasTarget)))))
    (rCg.preserve (rU0s.preserve (rCw.preserve rAZs.hasTarget))) (by simp) (by simp) (by simp)
  let rT2 := efFormIffTrans rT1.out rT1.hasTarget (rT1.preserve rCg.hasTarget)
    (by simp) (by simp) (by simp)
  exact ⟨rU0.bind (rAZ.bind (rAZs.bind (rCw.bind (rU0s.bind (rCg.bind (rT1.bind rT2)))))),
    by change 0 + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep +
         (cSchemaStep + (cSchemaStep + cSchemaStep)))))) ≤ _; dsimp only [cRuleStep]; omega,
    by change 0 + (cWireSym + (cWireSym + (cWireSym + (cWireSym +
         (cWireSym + (cWireSym + cWireSym)))))) ≤ _; dsimp only [cRuleSym]; omega⟩

private def efSumScaleRightStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (cWire : Nat) {oXC oX xc x rXC rX iHead iTail : Nat}
    (gwXC : IsGateAt c oXC (.xor xc rXC)) (gwX : IsGateAt c oX (.xor x rX))
    (hHead : ctx.b.HasLine iHead (efIff (varAt xc) (efAnd (varAt x) (varAt cWire))))
    (hTail : ctx.b.HasLine iTail (efIff (varAt rXC) (efAnd (varAt rX) (varAt cWire)))) :
    WireRes ctx (efIff (varAt oXC) (efAnd (varAt oX) (varAt cWire))) cRuleStep cRuleSym :=
  let rUxc := efUnfoldGate ctx gwXC
  let rUx := efUnfoldGate rUxc.out gwX
  let rC1 := efFormXorCongr rUx.out
    (rUx.preserve (rUxc.preserve hHead)) (rUx.preserve (rUxc.preserve hTail))
    (by simp) (by simp) (by simp) (by simp)
  let rDist0 := efFormAndDistribXorRight rC1.out (varAt x) (varAt rX) (varAt cWire)
    (by simp) (by simp) (by simp)
  let rDist := efFormIffSymm rDist0.out rDist0.hasTarget (by simp) (by simp)
  let rSym := efAndLeftXorSym rDist.out cWire oX x rX
    (rDist.preserve (rDist0.preserve (rC1.preserve rUx.hasTarget)))
  let rCh := efIffTrans4 rSym.out
    (rSym.preserve (rDist.preserve (rDist0.preserve (rC1.preserve (rUx.preserve rUxc.hasTarget)))))
    (rSym.preserve (rDist.preserve (rDist0.preserve rC1.hasTarget)))
    (rSym.preserve rDist.hasTarget)
    rSym.hasTarget
    (by simp) (by simp) (by simp) (by simp) (by simp)
  ⟨rUxc.bind (rUx.bind (rC1.bind (rDist0.bind (rDist.bind (rSym.bind rCh))))),
    by change 0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep +
         (3 * cSchemaStep + 3 * cSchemaStep))))) ≤ _; dsimp only [cRuleStep]; omega,
    by change 0 + (0 + (cWireSym + (cWireSym + (cWireSym +
         (3 * cWireSym + 3 * cWireSym))))) ≤ _; dsimp only [cRuleSym]; omega⟩

private def efSumScaleRightAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (cWire : Nat) :
    (sX sXC : WireSum) → sX.Valid c wZero → sXC.Valid c wZero →
      (hlen : sXC.elems.length = sX.elems.length) → (idx : Nat → Nat) →
      (∀ (j : Nat) (hj : j < sXC.elems.length),
        ctx.b.HasLine (idx j)
          (efIff (varAt (sXC.elems[j]'hj)) (efAnd (varAt (sX.elems[j]'(by omega))) (varAt cWire)))) →
      WireRes ctx (efIff (varAt sXC.out) (efAnd (varAt sX.out) (varAt cWire)))
        ((sX.elems.length + 1) * cRuleStep) ((sX.elems.length + 1) * cRuleSym)
  | .nil zX, .nil zXC, hzX, hzXC, _, _, _ =>
      (efSumScaleRightNilEq ctx gw0 hzX hzXC cWire).widen
        (by simp [WireSum.elems]) (by simp [WireSum.elems])
  | .cons x tX oX rX, .cons xc tXC oXC rXC, ⟨htX, hgX, hrX⟩, ⟨htXC, hgXC, hrXC⟩, hlen, idx, hEq =>
      let rTail := efSumScaleRightAux ctx gw0 cWire rX rXC hrX hrXC
        (by simp [WireSum.elems] at hlen; exact hlen)
        (fun j => idx (j + 1)) fun j hj => by
          have hj' : j + 1 < (WireSum.cons xc tXC oXC rXC).elems.length := by
            simp only [WireSum.elems, List.length_cons]; omega
          exact hEq (j + 1) hj'
      have hHead : rTail.w.out.b.HasLine (idx 0) (efIff (varAt xc) (efAnd (varAt x) (varAt cWire))) :=
        rTail.w.preserve (hEq 0 (by simp [WireSum.elems]))
      have gwXC : IsGateAt c oXC (.xor xc rXC.out) := by simpa only [htXC] using hgXC
      have gwX : IsGateAt c oX (.xor x rX.out) := by simpa only [htX] using hgX
      rTail.bind (efSumScaleRightStep rTail.w.out cWire gwXC gwX hHead rTail.w.hasTarget) _ _
        (by simp [WireSum.elems]; nlinarith)
        (by simp [WireSum.elems]; nlinarith)
  | .nil _, .cons _ _ _ _, _, _, hlen, _, _ => by simp [WireSum.elems] at hlen
  | .cons _ _ _ _, .nil _, _, _, hlen, _, _ => by simp [WireSum.elems] at hlen

/-- Right-distributivity of conjunction across XOR `WireSum`: `sXC.out ↔ sX.out ∧ cWire`. -/
def efSumScaleRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (cWire : Nat) {sX sXC : WireSum} (hX : sX.Valid c wZero) (hXC : sXC.Valid c wZero)
    (hlen : sXC.elems.length = sX.elems.length) (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < sXC.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (sXC.elems[j]'hj)) (efAnd (varAt (sX.elems[j]'(by omega))) (varAt cWire)))) :
    WirePushed ctx (efIff (varAt sXC.out) (efAnd (varAt sX.out) (varAt cWire))) :=
  (efSumScaleRightAux ctx gw0 cWire sX sXC hX hXC hlen idx hEq).toPushed

/-- Step and symbol bounds for `efSumScaleRight`. -/
theorem efSumScaleRight_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    (cWire : Nat) {sX sXC : WireSum} (hX : sX.Valid c wZero) (hXC : sXC.Valid c wZero)
    (hlen : sXC.elems.length = sX.elems.length) (idx : Nat → Nat)
    (hEq : ∀ (j : Nat) (hj : j < sXC.elems.length),
      ctx.b.HasLine (idx j)
        (efIff (varAt (sXC.elems[j]'hj)) (efAnd (varAt (sX.elems[j]'(by omega))) (varAt cWire)))) :
    (efSumScaleRight ctx gw0 cWire hX hXC hlen idx hEq).stepDelta ≤ (sX.elems.length + 1) * cRuleStep ∧
      (efSumScaleRight ctx gw0 cWire hX hXC hlen idx hEq).symDelta ≤ (sX.elems.length + 1) * cRuleSym :=
  ⟨le_rfl, le_rfl⟩

/-- Rectangular grid of XOR `WireSum`s accumulating row sums and column sums over `C` columns. -/
inductive WireGrid (C : Nat) where
  | nil (wZero : Nat) (cols : List WireSum) (colTot : WireSum)
  | cons (row : WireSum) (oRow : Nat) (cols : List WireSum) (colTot : WireSum) (rest : WireGrid C)
  deriving Repr

/-- Output wire of the sum-of-rows accumulation in a `WireGrid`. -/
def WireGrid.rowTotOut {C : Nat} : WireGrid C → Nat
  | .nil z _ _ => z
  | .cons _ oRow _ _ _ => oRow

/-- Total column-sum `WireSum` in a `WireGrid`. -/
def WireGrid.colTot {C : Nat} : WireGrid C → WireSum
  | .nil _ _ ct => ct
  | .cons _ _ _ ct _ => ct

/-- Column `WireSum` list in a `WireGrid`. -/
def WireGrid.cols {C : Nat} : WireGrid C → List WireSum
  | .nil _ cs _ => cs
  | .cons _ _ cs _ _ => cs

/-- List of row `WireSum`s in a `WireGrid`. -/
def WireGrid.rowSums {C : Nat} : WireGrid C → List WireSum
  | .nil _ _ _ => []
  | .cons r _ _ _ rest => r :: rest.rowSums

/-- Number of rows in a `WireGrid`. -/
def WireGrid.depth {C : Nat} : WireGrid C → Nat
  | .nil _ _ _ => 0
  | .cons _ _ _ _ rest => rest.depth + 1

/-- Structural validity of a `WireGrid` in `CircBuilder c`. -/
def WireGrid.Valid {N₀ C : Nat} (c : CircBuilder N₀) (wZero : Nat) : WireGrid C → Prop
  | .nil z cols colTot =>
      z = wZero ∧ cols.length = C ∧
      (∀ (j : Nat) (hj : j < cols.length), cols[j] = .nil wZero) ∧
      colTot.Valid c wZero ∧ colTot.elems = cols.map WireSum.out
  | .cons row oRow cols colTot rest =>
      row.Valid c wZero ∧ row.elems.length = C ∧
      IsGateAt c oRow (.xor row.out rest.rowTotOut) ∧
      cols.length = C ∧ rest.cols.length = C ∧
      (∀ (j : Nat) (hj : j < C), ∃ (h1 : j < row.elems.length) (h2 : j < cols.length)
        (h3 : j < rest.cols.length) (oj : Nat),
        cols[j] = .cons (row.elems[j]) ((rest.cols[j]).out) oj (rest.cols[j]) ∧
        IsGateAt c oj (.xor (row.elems[j]) ((rest.cols[j]).out))) ∧
      colTot.Valid c wZero ∧ colTot.elems = cols.map WireSum.out ∧
      rest.Valid c wZero

/-- `WireGrid.Valid` is preserved under `CircExtends`. -/
theorem WireGrid.mono {N₀ C : Nat} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    {wZero : Nat} : {g : WireGrid C} → g.Valid c wZero → g.Valid c' wZero
  | .nil _ _ _, ⟨hz, hcl, hcs, hct, hce⟩ =>
      ⟨hz, hcl, hcs, WireSum.mono hc hct, hce⟩
  | .cons _ _ _ _ _, ⟨hrv, hrl, hrg, hcl, hrcl, hcs, hct, hce, hrest⟩ =>
      ⟨WireSum.mono hc hrv, hrl, hrg.mono hc, hcl, hrcl,
        fun j hj =>
          let ⟨h1, h2, h3, oj, heq, hg⟩ := hcs j hj
          ⟨h1, h2, h3, oj, heq, hg.mono hc⟩,
        WireSum.mono hc hct, hce, WireGrid.mono hc hrest⟩

private def circStepCols {N₀ : Nat} (c : CircBuilder N₀) (wZero : Nat) :
    (pairs : List (Nat × WireSum)) →
    (∀ p ∈ pairs, p.1 < c.numWires ∧ p.2.Valid c wZero ∧ p.2.out < c.numWires) →
    Σ' p : CircBuilder N₀ × List WireSum,
      CircExtends c p.1 ∧ p.2.length = pairs.length ∧
      (∀ (j : Nat) (hj : j < pairs.length),
        ∃ (h2 : j < p.2.length) (o : Nat),
          p.2[j] = .cons (pairs[j]'hj).1 (pairs[j]'hj).2.out o (pairs[j]'hj).2 ∧
          IsGateAt p.1 o (.xor (pairs[j]'hj).1 (pairs[j]'hj).2.out) ∧
          p.2[j].Valid p.1 wZero ∧ p.2[j].out < p.1.numWires) ∧
      p.1.gates.length ≤ c.gates.length + pairs.length
  | [], _ =>
      ⟨(c, []), CircExtends.refl c, rfl, fun j hj => by simp at hj, by simp⟩
  | (a, s) :: rest, h =>
      let hr := circStepCols c wZero rest fun p hp => h p (List.mem_cons_of_mem _ hp)
      let c1 := hr.1.1
      have hRestE : CircExtends c c1 := hr.2.1
      have h0 := h (a, s) List.mem_cons_self
      let step := circXor c1 a s.out (hRestE.lt_numWires h0.1) (hRestE.lt_numWires h0.2.2)
      have hext : CircExtends c1 step.1 := CircBuilder.addGate_extends c1 _ _
      have hg0 : IsGateAt step.1 step.2 (.xor a s.out) := addGate_isGateAt c1 _ _
      have hglen : step.1.gates.length = c1.gates.length + 1 := addGate_gate_count c1 _ _
      ⟨ (step.1, (.cons a s.out step.2 s) :: hr.1.2),
        hRestE.trans hext,
        by simp [hr.2.2.1],
        fun j hj => by
          cases j with
          | zero =>
              refine ⟨by simp, step.2, rfl, hg0,
                ⟨rfl, hg0, WireSum.mono (hRestE.trans hext) h0.2.1⟩, hg0.lt⟩
          | succ k =>
              have hk : k < rest.length := by simp only [List.length_cons] at hj; omega
              obtain ⟨h2, o, heq, hgo, hvo, hlt⟩ := hr.2.2.2.1 k hk
              exact ⟨Nat.succ_lt_succ h2, o, heq, hgo.mono hext,
                WireSum.mono hext hvo, hext.lt_numWires hlt⟩,
        by dsimp only [c1] at hglen; have := hr.2.2.2.2; simp only [List.length_cons]; omega ⟩

/-- Output bundle returned by `circWireGrid`, tracking `CircExtends`, validity, and gate-count bounds. -/
structure WireGridRes {N₀ : Nat} (c : CircBuilder N₀) (wZero C : Nat) (rows : List (List Nat)) where
  cb : CircBuilder N₀
  grid : WireGrid C
  ext : CircExtends c cb
  valid : grid.Valid cb wZero
  rowElems : grid.rowSums.map WireSum.elems = rows
  colsLen : grid.cols.length = C
  colElems : ∀ (j : Nat) (_hj : j < grid.cols.length),
    grid.cols[j].elems = rows.map (fun r => r.getD j wZero)
  rowTotLt : grid.rowTotOut < cb.numWires
  colsValid : ∀ (j : Nat) (_hj : j < grid.cols.length),
    grid.cols[j].Valid cb wZero ∧ grid.cols[j].out < cb.numWires
  gatesLe : cb.gates.length ≤ c.gates.length + (rows.length + 1) * (3 * C + 1)

private def circWireGridNil {N₀ : Nat} (c : CircBuilder N₀) (wZero : Nat) (hz : wZero < c.numWires)
    (C : Nat) : WireGridRes c wZero C [] :=
  let cols0 := List.replicate C (WireSum.nil wZero)
  let ctRes := circSumList c wZero hz (cols0.map WireSum.out) fun w hw => by
    simp only [List.mem_map] at hw
    rcases hw with ⟨s, hs, rfl⟩
    have hs' : s = .nil wZero := List.mem_replicate.mp hs |>.2
    simpa [hs', WireSum.out] using hz
  { cb := ctRes.1.1, grid := .nil wZero cols0 ctRes.1.2, ext := ctRes.2.1
    valid := ⟨rfl, by simp [cols0], fun j hj => by simp [cols0] at hj ⊢, ctRes.2.2.1, ctRes.2.2.2.1⟩
    rowElems := rfl, colsLen := by simp [WireGrid.cols, cols0]
    colElems := fun j hj => by
      simp only [WireGrid.cols, cols0, List.length_replicate] at hj
      simp [WireGrid.cols, cols0, WireSum.elems]
    rowTotLt := ctRes.2.1.lt_numWires hz
    colsValid := fun j hj => by
      simp only [WireGrid.cols, cols0, List.length_replicate] at hj
      simp [WireGrid.cols, cols0, WireSum.Valid, WireSum.out, ctRes.2.1.lt_numWires hz]
    gatesLe := by
      have hg := ctRes.2.2.2.2.2
      simp only [List.length_map, List.length_replicate, cols0] at hg
      simp only [List.length_nil]
      nlinarith }

private def circWireGridStep {N₀ : Nat} {c : CircBuilder N₀} {wZero C : Nat}
    (hz : wZero < c.numWires) (r : List Nat) (hrRect : r.length = C)
    (hrW : ∀ w ∈ r, w < c.numWires) (rest : List (List Nat))
    (gRest : WireGridRes c wZero C rest) : WireGridRes c wZero C (r :: rest) :=
  have hRowW : ∀ w ∈ r, w < gRest.cb.numWires := fun w hw =>
    gRest.ext.lt_numWires (hrW w hw)
  let rRes := circSumList gRest.cb wZero (gRest.ext.lt_numWires hz) r hRowW
  let stepRow := circXor rRes.1.1 rRes.1.2.out gRest.grid.rowTotOut rRes.2.2.2.2.1
    (rRes.2.1.lt_numWires gRest.rowTotLt)
  have hext23 : CircExtends rRes.1.1 stepRow.1 := CircBuilder.addGate_extends rRes.1.1 _ _
  have hgRow : IsGateAt stepRow.1 stepRow.2 (.xor rRes.1.2.out gRest.grid.rowTotOut) :=
    addGate_isGateAt rRes.1.1 _ _
  have hext13 : CircExtends gRest.cb stepRow.1 := rRes.2.1.trans hext23
  let pairs : List (Nat × WireSum) := List.ofFn fun (j : Fin C) =>
    (r[j.val]'(by rw [hrRect]; exact j.isLt),
      gRest.grid.cols[j.val]'(by rw [gRest.colsLen]; exact j.isLt))
  have hPairs : ∀ p ∈ pairs,
      p.1 < stepRow.1.numWires ∧ p.2.Valid stepRow.1 wZero ∧ p.2.out < stepRow.1.numWires := by
    intro p hp
    simp only [pairs, List.mem_ofFn] at hp
    rcases hp with ⟨j, rfl⟩
    have hjC : j.val < gRest.grid.cols.length := by rw [gRest.colsLen]; exact j.isLt
    have hcol := gRest.colsValid j.val hjC
    exact ⟨hext13.lt_numWires (hRowW _ (List.getElem_mem _)),
      WireSum.mono hext13 hcol.1, hext13.lt_numWires hcol.2⟩
  let colsRes := circStepCols stepRow.1 wZero pairs hPairs
  let ctRes := circSumList colsRes.1.1 wZero
    (colsRes.2.1.lt_numWires (hext13.lt_numWires (gRest.ext.lt_numWires hz)))
    (colsRes.1.2.map WireSum.out) fun w hw => by
      simp only [List.mem_map] at hw
      rcases hw with ⟨cs, hcs, rfl⟩
      rcases List.mem_iff_getElem.mp hcs with ⟨j, hj, rfl⟩
      have hj' : j < pairs.length := by rw [← colsRes.2.2.1]; exact hj
      obtain ⟨_, _, _, _, _, hlt⟩ := colsRes.2.2.2.1 j hj'
      exact hlt
  have hext15 : CircExtends gRest.cb ctRes.1.1 := hext13.trans (colsRes.2.1.trans ctRes.2.1)
  { cb := ctRes.1.1, grid := .cons rRes.1.2 stepRow.2 colsRes.1.2 ctRes.1.2 gRest.grid
    ext := gRest.ext.trans hext15
    valid :=
      ⟨ WireSum.mono (hext23.trans (colsRes.2.1.trans ctRes.2.1)) rRes.2.2.1,
        by rw [rRes.2.2.2.1]; exact hrRect,
        hgRow.mono (colsRes.2.1.trans ctRes.2.1),
        by rw [colsRes.2.2.1]; simp [pairs],
        gRest.colsLen,
        fun j hj => by
          have hjp : j < pairs.length := by simp [pairs, hj]
          have hjr : j < r.length := by rw [hrRect]; exact hj
          have hjg : j < gRest.grid.cols.length := by rw [gRest.colsLen]; exact hj
          obtain ⟨h2, oj, hcolEq, hgate, _, _⟩ := colsRes.2.2.2.1 j hjp
          have hpeq : (pairs[j]'hjp) = (r[j]'hjr, gRest.grid.cols[j]'hjg) := by simp [pairs]
          have hrelem : (rRes.1.2.elems[j]'(by rw [rRes.2.2.2.1]; exact hjr)) = r[j]'hjr := by
            simp [rRes.2.2.2.1]
          refine ⟨by rw [rRes.2.2.2.1]; exact hjr, h2, hjg, oj, ?_, ?_⟩
          · rw [hrelem]; simpa only [hpeq] using hcolEq
          · rw [hrelem]; simpa only [hpeq] using hgate.mono ctRes.2.1,
        ctRes.2.2.1, ctRes.2.2.2.1, WireGrid.mono hext15 gRest.valid ⟩
    rowElems := by
      simp only [WireGrid.rowSums, List.map_cons]
      exact congrArg₂ List.cons rRes.2.2.2.1 gRest.rowElems
    colsLen := by simp only [WireGrid.cols]; rw [colsRes.2.2.1]; simp [pairs]
    colElems := fun j hj => by
      dsimp only [WireGrid.cols] at hj ⊢
      have hjp : j < pairs.length := by rw [← colsRes.2.2.1]; exact hj
      have hjC : j < C := by simpa [pairs] using hjp
      have hjr : j < r.length := by rw [hrRect]; exact hjC
      have hjgR : j < gRest.grid.cols.length := by rw [gRest.colsLen]; exact hjC
      obtain ⟨_, _, hcolEq, _, _, _⟩ := colsRes.2.2.2.1 j hjp
      have hpeq : (pairs[j]'hjp) = (r[j]'hjr, gRest.grid.cols[j]'hjgR) := by simp [pairs]
      rw [hcolEq, hpeq]
      have hrestEl := gRest.colElems j hjgR
      simp only [WireSum.elems, List.map_cons, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hjr, Option.getD_some]
      exact congrArg (r[j]'hjr :: ·) hrestEl
    rowTotLt := ctRes.2.1.lt_numWires (colsRes.2.1.lt_numWires hgRow.lt)
    colsValid := fun j hj => by
      dsimp only [WireGrid.cols] at hj
      have hjp : j < pairs.length := by rw [← colsRes.2.2.1]; exact hj
      obtain ⟨_, _, _, _, hvo, hlt⟩ := colsRes.2.2.2.1 j hjp
      exact ⟨WireSum.mono ctRes.2.1 hvo, ctRes.2.1.lt_numWires hlt⟩
    gatesLe := by
      have hg0 := gRest.gatesLe
      have hg1 := rRes.2.2.2.2.2
      have hg2 : stepRow.1.gates.length = rRes.1.1.gates.length + 1 :=
        addGate_gate_count rRes.1.1 _ _
      have hg3 := colsRes.2.2.2.2
      have hg4 := ctRes.2.2.2.2.2
      have hpLen : pairs.length = C := by simp [pairs]
      have hncLen : (colsRes.1.2.map WireSum.out).length = C := by
        simp only [List.length_map]; rw [colsRes.2.2.1, hpLen]
      simp only [List.length_cons]
      nlinarith }

/-- Construct a `WireGrid` for `rows` of width `C`, adding `≤ (rows.length + 1) * (3 * C + 1)` gates. -/
def circWireGrid {N₀ : Nat} (c : CircBuilder N₀) (wZero : Nat) (hz : wZero < c.numWires)
    (C : Nat) :
    (rows : List (List Nat)) → (∀ r ∈ rows, r.length = C) →
    (∀ r ∈ rows, ∀ w ∈ r, w < c.numWires) →
    WireGridRes c wZero C rows
  | [], _, _ => circWireGridNil c wZero hz C
  | r :: rest, hrect, hws =>
      circWireGridStep hz r (hrect r List.mem_cons_self)
        (fun w hw => hws r List.mem_cons_self w hw)
        rest
        (circWireGrid c wZero hz C rest
          (fun x hx => hrect x (List.mem_cons_of_mem _ hx))
          (fun x hx => hws x (List.mem_cons_of_mem _ hx)))

private def efWireGridCommStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {rowOut oRow restTot newColTot restColTot : Nat}
    (gwRow : IsGateAt c oRow (.xor rowOut restTot)) {i1 i2 : Nat}
    (hAdd : ctx.b.HasLine i1 (efIff (varAt newColTot) (efXor (varAt rowOut) (varAt restColTot))))
    (hIH : ctx.b.HasLine i2 (efIff (varAt restTot) (varAt restColTot))) :
    WireRes ctx (efIff (varAt oRow) (varAt newColTot)) cRuleStep cRuleSym :=
  let rUw := efUnfoldGate ctx gwRow
  let rR := efWireRefl rUw.out rowOut
  let rCg := efFormXorCongr rR.out rR.hasTarget (rR.preserve (rUw.preserve hIH))
    (by simp) (by simp) (by simp) (by simp)
  let rBr := efWireBridge rCg.out (rCg.preserve (rR.preserve rUw.hasTarget))
    rCg.hasTarget (rCg.preserve (rR.preserve (rUw.preserve hAdd))) (by simp) (by simp)
  ⟨rUw.bind (rR.bind (rCg.bind rBr)),
    by change 0 + (cSchemaStep + (cSchemaStep + 3 * cSchemaStep)) ≤ _; dsimp only [cRuleStep]; omega,
    by change 0 + (cWireSym + (cWireSym + 3 * cWireSym)) ≤ _; dsimp only [cRuleSym]; omega⟩

private theorem WireGrid.colTot_valid_of_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    {g : WireGrid C} → g.Valid c wZero → g.colTot.Valid c wZero
  | .nil _ _ _, h => h.2.2.2.1
  | .cons _ _ _ _ _, h => h.2.2.2.2.2.2.1

private theorem WireGrid.colTot_elems_of_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    {g : WireGrid C} → g.Valid c wZero → g.colTot.elems = g.cols.map WireSum.out
  | .nil _ _ _, h => h.2.2.2.2
  | .cons _ _ _ _ _, h => h.2.2.2.2.2.2.2.1

private def efWireGridCommNilEq {n ext0 C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero z : Nat} (gw0 : IsGateAt c wZero .const0)
    (hz : z = wZero) (cols : List WireSum) (colTot : WireSum)
    (hcl : cols.length = C) (hcs : ∀ (j : Nat) (hj : j < cols.length), cols[j] = .nil wZero)
    (hct : colTot.Valid c wZero) (hce : colTot.elems = cols.map WireSum.out) :
    WireRes ctx (efIff (varAt z) (varAt colTot.out))
      ((0 + 1) * ((C + 3) * cRuleStep)) ((0 + 1) * ((C + 3) * cRuleSym)) := by
  rw [hz]
  let rRefl : WireRes ctx (efIff (varAt wZero) (varAt wZero)) cRuleStep cRuleSym :=
    efWireReflEq ctx rfl
  let hZ : ∀ (j : Nat) (hj : j < colTot.elems.length),
      rRefl.w.out.b.HasLine rRefl.w.idx (efIff (varAt (colTot.elems[j]'hj)) (varAt wZero)) :=
    fun j hj => by
      have hjC : j < cols.length := by rw [hce, List.length_map] at hj; exact hj
      have hcol := hcs j hjC
      have heq : colTot.elems[j]'hj = wZero := by rw [List.getElem_of_eq hce]; simp [hcol, WireSum.out]
      rw [heq]; exact rRefl.w.hasTarget
  let rSum := efSumAllZeroAux rRefl.w.out gw0 colTot hct (fun _ => rRefl.w.idx) hZ
  have hclen : colTot.elems.length = C := by rw [hce, List.length_map, hcl]
  let rSumW : WireRes rRefl.w.out (efIff (varAt colTot.out) (varAt wZero))
      ((C + 1) * cRuleStep) ((C + 1) * cRuleSym) :=
    rSum.widen (by rw [hclen]) (by rw [hclen])
  let rM1 := rRefl.bind rSumW ((C + 2) * cRuleStep) ((C + 2) * cRuleSym) (by nlinarith) (by nlinarith)
  let rSym := efWireSymmRes rM1.w.out rM1.w.hasTarget
  exact rM1.bind rSym _ _ (by nlinarith) (by nlinarith)

private def efWireGridCommAux {n ext0 C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0) :
    (g : WireGrid C) → g.Valid c wZero →
      WireRes ctx (efIff (varAt g.rowTotOut) (varAt g.colTot.out))
        ((g.depth + 1) * ((C + 3) * cRuleStep)) ((g.depth + 1) * ((C + 3) * cRuleSym))
  | .nil z cols colTot, ⟨hz, hcl, hcs, hct, hce⟩ =>
      efWireGridCommNilEq ctx gw0 hz cols colTot hcl hcs hct hce
  | .cons row oRow cols colTot rest,
      ⟨hRow, hRowLen, hgRow, hColsLen, hRestColsLen, hColsGate, hCT, hCTElems, hRest⟩ =>
      let rRest := efWireGridCommAux ctx gw0 rest hRest
      have hRestCT : rest.colTot.Valid c wZero := WireGrid.colTot_valid_of_valid hRest
      have hRestCTElems : rest.colTot.elems = rest.cols.map WireSum.out :=
        WireGrid.colTot_elems_of_valid hRest
      have hctLen : colTot.elems.length = C := by rw [hCTElems, List.length_map, hColsLen]
      have hrestLen : rest.colTot.elems.length = C := by
        rw [hRestCTElems, List.length_map, hRestColsLen]
      let hAddEq : ∀ (j : Nat) (hj : j < colTot.elems.length),
          rRest.w.out.b.HasLine (rRest.w.out.gateLine (colTot.elems.getD j 0 - (n + ext0)))
            (efIff (varAt (colTot.elems[j]'hj))
              (efXor (varAt (row.elems[j]'(by rw [hRowLen, ← hctLen]; exact hj)))
                (varAt (rest.colTot.elems[j]'(by rw [hrestLen, ← hctLen]; exact hj))))) :=
        fun j hj => by
          have hjC : j < C := by rw [← hctLen]; exact hj
          obtain ⟨h1, h2, h3, oj, hcolEq, hGate⟩ := hColsGate j hjC
          have hget : colTot.elems[j]'hj = (cols[j]'h2).out := by
            rw [List.getElem_of_eq hCTElems]; simp
          have hgetD : colTot.elems.getD j 0 = (cols[j]'h2).out := by
            simpa [List.getD_eq_getElem?_getD, hj] using hget
          have hrestE : rest.colTot.elems[j]'(by rw [hrestLen]; exact hjC) =
              (rest.cols[j]'h3).out := by
            rw [List.getElem_of_eq hRestCTElems]; simp
          have hoj : (cols[j]'h2).out = oj := by rw [hcolEq]; rfl
          rw [hgetD, hget, hoj, hrestE]
          exact (efUnfoldGate rRest.w.out hGate).hasTarget
      let rAdd0 := efSumAddAux rRest.w.out gw0 row rest.colTot colTot hRow hRestCT hCT
        (by rw [hRowLen, hrestLen]) (by rw [hctLen, hRowLen])
        (fun j => rRest.w.out.gateLine (colTot.elems.getD j 0 - (n + ext0)))
        hAddEq
      let rAdd := rAdd0.widen (by rw [hRowLen]) (by rw [hRowLen])
      let rM1 := rRest.bind rAdd
        ((rest.depth + 1) * ((C + 3) * cRuleStep) + (C + 1) * cRuleStep)
        ((rest.depth + 1) * ((C + 3) * cRuleSym) + (C + 1) * cRuleSym)
        le_rfl le_rfl
      let rStep := efWireGridCommStep rM1.w.out hgRow rAdd.w.hasTarget (rAdd.w.preserve rRest.w.hasTarget)
      rM1.bind rStep _ _
        (by simp [WireGrid.depth]; nlinarith)
        (by simp [WireGrid.depth]; nlinarith)

/-- Double-sum commutativity across any valid `WireGrid`: `rowTotOut ↔ colTot.out`. -/
def efWireGridComm {n ext0 C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {g : WireGrid C} (hg : g.Valid c wZero) :
    WirePushed ctx (efIff (varAt g.rowTotOut) (varAt g.colTot.out)) :=
  (efWireGridCommAux ctx gw0 g hg).toPushed

/-- Step and symbol bounds for `efWireGridComm`. -/
theorem efWireGridComm_bounds {n ext0 C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat} (gw0 : IsGateAt c wZero .const0)
    {g : WireGrid C} (hg : g.Valid c wZero) :
    (efWireGridComm ctx gw0 hg).stepDelta ≤ (g.depth + 1) * ((C + 3) * cRuleStep) ∧
      (efWireGridComm ctx gw0 hg).symDelta ≤ (g.depth + 1) * ((C + 3) * cRuleSym) :=
  ⟨le_rfl, le_rfl⟩

end WireGridAlgebra

end PNP.LiTzameretWang

end
