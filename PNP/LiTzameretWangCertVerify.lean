/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LiTzameretWangVerify

/-!
# Li–Tzameret–Wang Simulation & Equivalence Atlas (`NCFormula-ExtIPS_{𝔽₂} ≡ₚ EF`)

This module completes the constructive simulation and proof-complexity equivalence atlas for
Li–Tzameret–Wang (`NCFormula-IPS` and `NCFormula-ExtIPS` over `ZMod 2`):

1. **Raz–Shpilka Matrix-Certificate Verifier in `EF`:**
   - `CircCertVerifyRes` / `circCertVerify`: given any `A : HomogNCABP (ZMod 2) n d W`,
     circuit witness `hw : HomogABPWitness A cInit w0 w1 xWires`, and valid
     `cert : RazShpilkaZeroCert A`, constructs polynomial-size `alpha` basis-combination layers,
     matrix-vector products `α_t · B_t`, bilinear commutator grids `HomogCommGridRes`, and
     paired `Z2GridMulRes` checks.
   - `efVerifyHomogNCABPZero`: derives `hw.outWire ↔ w0` in `EF` with polynomial step and
     symbol bounds.
2. **Shared `EABP` Layer State & Formula–to–Slice Bridge:**
   - `CircLayerState` / `circLayerState`: builds one shared `(V + 1)`-layer circuit witness for
     `ltwEABP F` (`V := ltwVerts F`), reusing it across all homogeneous slices `k < V`.
   - `efBridgeEABP` & `efVerifyNCFormulaZero`: proves `zTot` vertex DP equations and embeds
     subformulas via `EABPEmbed` to derive `w_F ↔ w0` whenever `F.evalFormal = 0`.
3. **`NCFormula-ExtIPS_{𝔽₂}` and `NCFormula-IPS_{𝔽₂}` to `EF`:**
   - Derives `EF` vanishing for `clauseZeroPoly`, `extDefAxiomPoly`, `boolAxiomPoly`, and
     `commAxiomPoly`, yielding `ncFormulaExtIPS_f2_to_ef : EFProof cnf`,
     `ncFormulaExtIPS_f2_p_simulates_in_ef`, `ncFormulaIPS_f2_p_simulates_in_ef`,
     `li_tzameret_wang_ncFormulaIPS_equiv_ef`, `PolyBoundedOn`/`HardFor` transfers, and
     `algebraic_ips_and_ef_grand_atlas`.
-/

namespace PNP.LiTzameretWang

open PNP.BoundedDepthFregeAndInterpolation
open PNP.PigeonholeTreeResolution
open PNP.ExtendedFregeTFNPWitnessing
open PNP.ExtendedResAndPR
open PNP.BussFregePHP (PSimulates treeResSystem pkFregeSystem)
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.ProofComplexityGenerators

/-! ## Section 0: Modular `EqvRes` Combinators and Rule Bounds -/

section EqvHelpers

/-- Bundled `WirePushed` proof carrying explicit polynomial step and symbol upper bounds. -/
structure EqvRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (S Y : Nat) where
  w : WirePushed ctx φ
  hs : w.stepDelta ≤ S
  hy : w.symDelta ≤ Y

/-- Lift a `WirePushed` equivalence proof into `EqvRes` under explicit step/symbol bounds. -/
def EqvRes.ofWP {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    (w : WirePushed ctx φ) {S Y : Nat} (hs : w.stepDelta ≤ S) (hy : w.symDelta ≤ Y) :
    EqvRes ctx φ S Y :=
  ⟨w, hs, hy⟩

/-- Sequential composition of two `EqvRes` steps, accumulating their step and symbol bounds. -/
def EqvRes.bind {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    {S1 Y1 S2 Y2 : Nat} (p : EqvRes ctx φ S1 Y1) (q : EqvRes p.w.out ψ S2 Y2) :
    EqvRes ctx ψ (S1 + S2) (Y1 + Y2) where
  w := p.w.bind q.w
  hs := Nat.add_le_add p.hs q.hs
  hy := Nat.add_le_add p.hy q.hy

/-- Relax the step and symbol bounds of an `EqvRes` witness. -/
def EqvRes.widen {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    {S Y S' Y' : Nat} (p : EqvRes ctx φ S Y) (hS : S ≤ S') (hY : Y ≤ Y') :
    EqvRes ctx φ S' Y' where
  w := p.w
  hs := le_trans p.hs hS
  hy := le_trans p.hy hY

/-- Transport an `EqvRes` witness across a formula equality. -/
def EqvRes.cast {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    {S Y : Nat} (p : EqvRes ctx φ S Y) (h : φ = ψ) : EqvRes ctx ψ S Y where
  w := p.w.cast h
  hs := p.hs
  hy := p.hy

/-- Monotonicity of `cLtwSymM` in the size parameter `M`. -/
theorem cLtwSymM_mono {M₁ M₂ : Nat} (h : M₁ ≤ M₂) : cLtwSymM M₁ ≤ cLtwSymM M₂ := by
  dsimp only [cLtwSymM]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

/-- Uniform step bound domination `cRuleStep ≤ cLtwStep`. -/
theorem cRuleStep_le_cLtw : cRuleStep ≤ cLtwStep :=
  cRuleStep_le_cLtwStep

/-- Uniform symbol bound domination `cRuleSym ≤ cLtwSymM 41`. -/
theorem cRuleSym_le_cLtw : cRuleSym ≤ cLtwSymM 41 :=
  cRuleSym_le_cLtwSymM41

/-- Uniform step bound domination `cSchemaStep ≤ cLtwStep`. -/
theorem cSchemaStep_le_cLtw : cSchemaStep ≤ cLtwStep := by
  have h1 : cSchemaStep ≤ cRuleStep := by dsimp only [cRuleStep]; omega
  exact le_trans h1 cRuleStep_le_cLtwStep

/-- Uniform symbol bound domination `cWireSym ≤ cLtwSymM 41`. -/
theorem cWireSym_le_cLtw : cWireSym ≤ cLtwSymM 41 := by
  have h1 : cWireSym ≤ cRuleSym := by dsimp only [cRuleSym]; omega
  exact le_trans h1 cRuleSym_le_cLtwSymM41

/-- Uniform symbol bound domination `cRuleSymM M ≤ cLtwSymM M`. -/
theorem cRuleSymM_le_cLtwSymM (M : Nat) :
    16 * (cSchemaStep * cSchemaForm * M) ≤ cLtwSymM M := by
  dsimp only [cLtwSymM]
  exact Nat.mul_le_mul_left 16
    (Nat.mul_le_mul_right M (Nat.mul_le_mul cSchemaStep_le_cLtwSchemaStep cSchemaForm_le_cLtwSchemaForm))

private lemma efWireRefl_deltas {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (u : Nat) :
    (efWireRefl ctx u).stepDelta ≤ cLtwStep ∧
      (efWireRefl ctx u).symDelta ≤ cLtwSymM 41 := by
  have hs : (efWireRefl ctx u).stepDelta = cSchemaStep := by
    dsimp only [efWireRefl, efFormIffRefl, efWireApply0, efWireApply0M, WirePushed.weaken]
  have hy : (efWireRefl ctx u).symDelta = cWireSym := by
    dsimp only [efWireRefl, efFormIffRefl, efWireApply0, efWireApply0M, WirePushed.weaken,
      cWireSym]
  rw [hs, hy]
  exact ⟨cSchemaStep_le_cLtw, cWireSym_le_cLtw⟩

private lemma efWireSymm_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v i : Nat}
    (h : ctx.b.HasLine i (efIff (varAt u) (varAt v))) :
    (efWireSymm ctx h).stepDelta ≤ cLtwStep ∧ (efWireSymm ctx h).symDelta ≤ cLtwSymM 41 := by
  have hd := efFormIffSymm_deltas ctx h (by simp) (by simp)
  change (efFormIffSymm ctx h _ _).stepDelta ≤ _ ∧ (efFormIffSymm ctx h _ _).symDelta ≤ _
  rw [hd.1, hd.2]
  exact ⟨cSchemaStep_le_cLtw, cWireSym_le_cLtw⟩

private lemma efWireTrans_ltw {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v w i1 i2 : Nat}
    (h1 : ctx.b.HasLine i1 (efIff (varAt u) (varAt v)))
    (h2 : ctx.b.HasLine i2 (efIff (varAt v) (varAt w))) :
    (efWireTrans ctx h1 h2).stepDelta ≤ cLtwStep ∧ (efWireTrans ctx h1 h2).symDelta ≤ cLtwSymM 41 := by
  have hd := efFormIffTrans_deltas ctx h1 h2 (by simp) (by simp) (by simp)
  change (efFormIffTrans ctx h1 h2 _ _ _).stepDelta ≤ _ ∧
    (efFormIffTrans ctx h1 h2 _ _ _).symDelta ≤ _
  rw [hd.1, hd.2]
  exact ⟨cSchemaStep_le_cLtw, cWireSym_le_cLtw⟩

/-- Convert `cRuleStep`/`cRuleSym` delta equalities into `cLtwStep`/`cLtwSymM 41` bounds. -/
theorem efWireRule_ltw_of_eq {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    (p : WirePushed ctx φ) (hs : p.stepDelta = cRuleStep) (hy : p.symDelta = cRuleSym) :
    p.stepDelta ≤ cLtwStep ∧ p.symDelta ≤ cLtwSymM 41 := by
  rw [hs, hy]
  exact ⟨cRuleStep_le_cLtw, cRuleSym_le_cLtw⟩

/-- Reflexivity `varAt u ↔ varAt u` as an `EqvRes` witness. -/
noncomputable def eqvRefl {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (u : Nat) :
    EqvRes ctx (efIff (varAt u) (varAt u)) cLtwStep (cLtwSymM 41) :=
  ⟨efWireRefl ctx u, (efWireRefl_deltas ctx u).1, (efWireRefl_deltas ctx u).2⟩

/-- Symmetry `varAt u ↔ varAt v` from a line proving `varAt v ↔ varAt u`. -/
noncomputable def eqvSymm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v i : Nat}
    (h : ctx.b.HasLine i (efIff (varAt u) (varAt v))) :
    EqvRes ctx (efIff (varAt v) (varAt u)) cLtwStep (cLtwSymM 41) :=
  ⟨efWireSymm ctx h, (efWireSymm_ltw ctx h).1, (efWireSymm_ltw ctx h).2⟩

/-- Transitivity `varAt u ↔ varAt w` from lines proving `u ↔ v` and `v ↔ w`. -/
noncomputable def eqvTrans {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v w i1 i2 : Nat}
    (h1 : ctx.b.HasLine i1 (efIff (varAt u) (varAt v)))
    (h2 : ctx.b.HasLine i2 (efIff (varAt v) (varAt w))) :
    EqvRes ctx (efIff (varAt u) (varAt w)) cLtwStep (cLtwSymM 41) :=
  ⟨efWireTrans ctx h1 h2, (efWireTrans_ltw ctx h1 h2).1, (efWireTrans_ltw ctx h1 h2).2⟩

/-- Conjunction congruence `(a ∧ b) ↔ (a' ∧ b')` from component equivalences. -/
noncomputable def eqvAndCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w₁ w₂ a₁ b₁ a₂ b₂ i1 i2 : Nat}
    (gw1 : IsGateAt c w₁ (.and a₁ b₁)) (gw2 : IsGateAt c w₂ (.and a₂ b₂))
    (ha : ctx.b.HasLine i1 (efIff (varAt a₁) (varAt a₂)))
    (hb : ctx.b.HasLine i2 (efIff (varAt b₁) (varAt b₂))) :
    EqvRes ctx (efIff (varAt w₁) (varAt w₂)) cLtwStep (cLtwSymM 41) :=
  ⟨efWireAndCongr ctx gw1 gw2 ha hb,
    (efWireRule_ltw_of_eq _ (by dsimp only [efWireAndCongr, WirePushed.weaken])
      (by dsimp only [efWireAndCongr, WirePushed.weaken])).1,
    (efWireRule_ltw_of_eq _ (by dsimp only [efWireAndCongr, WirePushed.weaken])
      (by dsimp only [efWireAndCongr, WirePushed.weaken])).2⟩

/-- Exclusive-or congruence `(a ⊕ b) ↔ (a' ⊕ b')` from component equivalences. -/
noncomputable def eqvXorCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w₁ w₂ a₁ b₁ a₂ b₂ i1 i2 : Nat}
    (gw1 : IsGateAt c w₁ (.xor a₁ b₁)) (gw2 : IsGateAt c w₂ (.xor a₂ b₂))
    (ha : ctx.b.HasLine i1 (efIff (varAt a₁) (varAt a₂)))
    (hb : ctx.b.HasLine i2 (efIff (varAt b₁) (varAt b₂))) :
    EqvRes ctx (efIff (varAt w₁) (varAt w₂)) cLtwStep (cLtwSymM 41) :=
  ⟨efWireXorCongr ctx gw1 gw2 ha hb,
    (efWireRule_ltw_of_eq _ (by dsimp only [efWireXorCongr, WirePushed.weaken])
      (by dsimp only [efWireXorCongr, WirePushed.weaken])).1,
    (efWireRule_ltw_of_eq _ (by dsimp only [efWireXorCongr, WirePushed.weaken])
      (by dsimp only [efWireXorCongr, WirePushed.weaken])).2⟩

/-- Convert `z2ToBool (Fin.foldr)` / `List.foldr xor false` parity on `Fin W → ZMod 2`. -/
theorem list_foldr_xor_ofFn {W : Nat} (f : Fin W → ZMod 2) :
    (List.ofFn fun r : Fin W => z2ToBool (f r)).foldr xor false = z2ToBool (∑ r : Fin W, f r) := by
  induction W with
  | zero => simp [z2ToBool]
  | succ k ih =>
      rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ, z2ToBool_add]
      congr 1
      exact ih (fun j => f j.succ)

end EqvHelpers

/-! ## Section 1: Raz–Shpilka Matrix-Certificate Verifier in `EF` -/

section CertVerifier

/-- Layer transition bundle for `alpha_t` inside `circCertVerify`. -/
private structure CertAlphaEntry {N₀ n W : Nat} (cOut : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (trans : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat) where
  cStep : CircBuilder N₀
  step : HomogLayerStepAt cStep w0 w1 xWires trans alphaPrev alphaNext
  ext : CircExtends cStep cOut

private def CertAlphaEntry.mono {N₀ n W : Nat} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    {w0 w1 : Nat} {xWires : Fin n → Nat} {trans : Fin n → Fin W → Fin W → ZMod 2}
    {alphaPrev alphaNext : Fin W → Nat}
    (e : CertAlphaEntry c w0 w1 xWires trans alphaPrev alphaNext) :
    CertAlphaEntry c' w0 w1 xWires trans alphaPrev alphaNext :=
  ⟨e.cStep, e.step, e.ext.trans hc⟩

/-- Loop state building `alpha_0..alpha_m` (`m ≤ d`) along `cert.transCoeffs`. -/
private structure CertAlphaLoopRes {N₀ n d W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (alpha0 : Fin W → Nat)
    (trans : Fin d → Fin n → Fin W → Fin W → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  alphaWires : ∀ (t : Nat), t ≤ m → Fin W → Nat
  alphaLt : ∀ t ht v, alphaWires t ht v < cOut.numWires
  alphaZero : ∀ v, alphaWires 0 (Nat.zero_le m) v = alpha0 v
  steps : ∀ (t : Nat) (ht : t < m) (htd : t < d),
    HomogLayerStepAt cOut w0 w1 xWires (trans ⟨t, htd⟩)
      (alphaWires t (Nat.le_of_lt ht)) (alphaWires (t + 1) ht)
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (n * (W * (3 * W + 1)) + W * (3 * n + 1))

private def circCertAlphaLoopStep {N₀ n d W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (alpha0 : Fin W → Nat) (trans : Fin d → Fin n → Fin W → Fin W → ZMod 2)
    (k : Nat) (hm : k + 1 ≤ d)
    (ih : CertAlphaLoopRes cInit w0 w1 xWires alpha0 trans k) :
    CertAlphaLoopRes cInit w0 w1 xWires alpha0 trans (k + 1) :=
  let tk : Fin d := ⟨k, hm⟩
  let st := circHomogLayerStep ih.cOut w0 w1 (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1)
    xWires (fun i => ih.ext.lt_numWires (hxW i)) (ih.alphaWires k le_rfl)
    (fun v => ih.alphaLt k le_rfl v) (trans tk)
  { cOut := st.cOut
    ext := ih.ext.trans st.ext
    alphaWires := fun t ht => if htk : t ≤ k then ih.alphaWires t htk else st.sNext
    alphaLt := fun t ht v => by
      by_cases htk : t ≤ k
      · simp only [htk, ↓reduceDIte]; exact st.ext.lt_numWires (ih.alphaLt t htk v)
      · simp only [htk, ↓reduceDIte]; exact st.sNextLt v
    alphaZero := fun v => by
      have h0 : (0 : Nat) ≤ k := Nat.zero_le k
      simp only [h0, ↓reduceDIte]
      exact ih.alphaZero v
    steps := fun t ht htd => by
      by_cases htk : t < k
      · have htk1 : t ≤ k := Nat.le_of_lt htk
        have htk2 : t + 1 ≤ k := htk
        simp only [htk1, htk2, ↓reduceDIte]
        exact (ih.steps t htk (Nat.lt_of_lt_of_le htk (Nat.le_of_succ_le hm))).mono st.ext
      · have hteq : t = k := by omega
        subst hteq
        have hk1 : t ≤ t := le_rfl
        have hk2 : ¬ (t + 1 ≤ t) := by omega
        simp only [hk1, hk2, ↓reduceDIte]
        exact st.stepAt
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := st.gatesBound
      rw [Nat.succ_mul]; omega }

private def circCertAlphaLoop {N₀ n d W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (alpha0 : Fin W → Nat) (ha0 : ∀ v, alpha0 v < cInit.numWires)
    (trans : Fin d → Fin n → Fin W → Fin W → ZMod 2) :
    ∀ (m : Nat), m ≤ d → CertAlphaLoopRes cInit w0 w1 xWires alpha0 trans m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        alphaWires := fun _ _ => alpha0
        alphaLt := fun _ _ v => ha0 v
        alphaZero := fun _ => rfl
        steps := fun _ ht => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circCertAlphaLoopStep cInit w0 w1 hw0 hw1 xWires hxW alpha0 trans k hm
        (circCertAlphaLoop cInit w0 w1 hw0 hw1 xWires hxW alpha0 ha0 trans k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Bundled `Z2MatVecRes` entry for layer `t`'s basis combination `α_t · B_t`. -/
private structure CertMVEntry {N₀ W : Nat} (w0 w1 : Nat) (a : Fin W → Nat)
    (B : Fin W → Fin W → ZMod 2) (cOut : CircBuilder N₀) where
  cMV : CircBuilder N₀
  mv : Z2MatVecRes cMV w0 w1 a B
  ext : CircExtends mv.cOut cOut

private def CertMVEntry.mono {N₀ W : Nat} {w0 w1 : Nat} {a : Fin W → Nat}
    {B : Fin W → Fin W → ZMod 2} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    (e : CertMVEntry w0 w1 a B c) : CertMVEntry w0 w1 a B c' :=
  ⟨e.cMV, e.mv, e.ext.trans hc⟩

private structure CertMVLoopRes {N₀ d W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (alphaWires : ∀ (t : Nat), t ≤ d → Fin W → Nat)
    (basis : Fin (d + 1) → Fin W → Fin W → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  entries : ∀ (t : Nat), t < m → ∀ (htd : t ≤ d),
    CertMVEntry w0 w1 (alphaWires t htd) (basis ⟨t, Nat.lt_succ_of_le htd⟩) cOut
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (W * (3 * W + 1))

private def circCertMVLoopStep {N₀ d W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (alphaWires : ∀ (t : Nat), t ≤ d → Fin W → Nat)
    (haLt : ∀ t ht v, alphaWires t ht v < cInit.numWires)
    (basis : Fin (d + 1) → Fin W → Fin W → ZMod 2)
    (k : Nat) (hm : k + 1 ≤ d + 1)
    (ih : CertMVLoopRes cInit w0 w1 alphaWires basis k) :
    CertMVLoopRes cInit w0 w1 alphaWires basis (k + 1) :=
  have hkd : k ≤ d := by omega
  let mvNew := circZ2MatVec ih.cOut w0 w1 (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1)
    (alphaWires k hkd) (fun v => ih.ext.lt_numWires (haLt k hkd v)) (basis ⟨k, hm⟩)
  { cOut := mvNew.cOut
    ext := ih.ext.trans mvNew.ext
    entries := fun t ht htd => by
      by_cases htk : t < k
      · exact (ih.entries t htk htd).mono mvNew.ext
      · have hteq : t = k := by omega
        subst hteq
        exact ⟨ih.cOut, mvNew, CircExtends.refl _⟩
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := mvNew.gatesBound
      rw [Nat.succ_mul]; omega }

private def circCertMVLoop {N₀ d W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (alphaWires : ∀ (t : Nat), t ≤ d → Fin W → Nat)
    (haLt : ∀ t ht v, alphaWires t ht v < cInit.numWires)
    (basis : Fin (d + 1) → Fin W → Fin W → ZMod 2) :
    ∀ (m : Nat), m ≤ d + 1 → CertMVLoopRes cInit w0 w1 alphaWires basis m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        entries := fun _ ht => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circCertMVLoopStep cInit w0 w1 hw0 hw1 alphaWires haLt basis k hm
        (circCertMVLoop cInit w0 w1 hw0 hw1 alphaWires haLt basis k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Paired `Z2GridMulRes` entry comparing `(α_t · B_t) · W_{t,i}[:, v]` and
`(α_t · T_{t,i}) · B_{t+1}[:, v]`. -/
private structure CertPairGridEntry {N₀ W : Nat} (w0 w1 : Nat) (alpha : Fin W → Nat)
    (B T Wmat Bnext : Fin W → Fin W → ZMod 2) (v : Fin W) (cOut : CircBuilder N₀) where
  cL : CircBuilder N₀
  mvL : Z2MatVecRes cL w0 w1 alpha B
  bOut : Fin W → Nat
  mvLColOut : ∀ r : Fin W, (mvL.cols r).sum.out = bOut r
  gmL : Z2GridMulRes cL w0 w1 mvL (fun r => Wmat r v)
  extL : CircExtends gmL.cOut cOut
  cR : CircBuilder N₀
  mvR : Z2MatVecRes cR w0 w1 alpha T
  tOut : Fin W → Nat
  mvRColOut : ∀ q' : Fin W, (mvR.cols q').sum.out = tOut q'
  gmR : Z2GridMulRes cR w0 w1 mvR (fun q' => Bnext q' v)
  extR : CircExtends gmR.cOut cOut

private def CertPairGridEntry.mono {N₀ W : Nat} {w0 w1 : Nat} {alpha : Fin W → Nat}
    {B T Wmat Bnext : Fin W → Fin W → ZMod 2} {v : Fin W} {c c' : CircBuilder N₀}
    (hc : CircExtends c c') (e : CertPairGridEntry w0 w1 alpha B T Wmat Bnext v c) :
    CertPairGridEntry w0 w1 alpha B T Wmat Bnext v c' :=
  ⟨e.cL, e.mvL, e.bOut, e.mvLColOut, e.gmL, e.extL.trans hc,
    e.cR, e.mvR, e.tOut, e.mvRColOut, e.gmR, e.extR.trans hc⟩

/-- Loop over `v < m` (`m ≤ W`) building paired `Z2GridMulRes` checks for fixed `(t, i)`. -/
private structure CertColGridLoopRes {N₀ W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (alpha : Fin W → Nat) (B T Wmat Bnext : Fin W → Fin W → ZMod 2)
    (bOut tOut : Fin W → Nat) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  entries : ∀ (v : Fin W), v.val < m → CertPairGridEntry w0 w1 alpha B T Wmat Bnext v cOut
  entriesBOut : ∀ (v : Fin W) (hv : v.val < m) (r : Fin W), (entries v hv).bOut r = bOut r
  entriesTOut : ∀ (v : Fin W) (hv : v.val < m) (q' : Fin W), (entries v hv).tOut q' = tOut q'
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (2 * (W * (4 * W + 5) + 3 * W + 2))

private def circCertColGridLoopStep {N₀ W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (alpha : Fin W → Nat) (B T Wmat Bnext : Fin W → Fin W → ZMod 2)
    {cB0 cT0 : CircBuilder N₀}
    (mvB0 : Z2MatVecRes cB0 w0 w1 alpha B) (hExtB0 : CircExtends mvB0.cOut cInit)
    (mvT0 : Z2MatVecRes cT0 w0 w1 alpha T) (hExtT0 : CircExtends mvT0.cOut cInit)
    (k : Nat) (hm : k + 1 ≤ W)
    (ih : CertColGridLoopRes cInit w0 w1 alpha B T Wmat Bnext
      (fun r => (mvB0.cols r).sum.out) (fun q' => (mvT0.cols q').sum.out) k) :
    CertColGridLoopRes cInit w0 w1 alpha B T Wmat Bnext
      (fun r => (mvB0.cols r).sum.out) (fun q' => (mvT0.cols q').sum.out) (k + 1) :=
  let vk : Fin W := ⟨k, hm⟩
  let mvL := mvB0.liftTo ih.cOut (hExtB0.trans ih.ext)
  let gmL := circZ2GridMul ih.cOut w0 w1 (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1)
    mvL (fun r => Wmat r vk)
  let cMid := gmL.cOut
  let extMid := ih.ext.trans gmL.ext
  let mvR := mvT0.liftTo cMid (hExtT0.trans extMid)
  let gmR := circZ2GridMul cMid w0 w1 (extMid.lt_numWires hw0) (extMid.lt_numWires hw1)
    mvR (fun q' => Bnext q' vk)
  let entryVk : CertPairGridEntry w0 w1 alpha B T Wmat Bnext vk gmR.cOut :=
    ⟨ih.cOut, mvL, fun r => (mvB0.cols r).sum.out,
      fun r => Z2MatVecRes.liftTo_col_out mvB0 ih.cOut (hExtB0.trans ih.ext) r,
      gmL, gmR.ext, cMid, mvR, fun q' => (mvT0.cols q').sum.out,
      fun q' => Z2MatVecRes.liftTo_col_out mvT0 cMid (hExtT0.trans extMid) q',
      gmR, CircExtends.refl _⟩
  let entriesFn : ∀ (v : Fin W), v.val < k + 1 →
      CertPairGridEntry w0 w1 alpha B T Wmat Bnext v gmR.cOut := fun v hv =>
    if hvk : v = vk then hvk.symm ▸ entryVk
    else
      have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
      (ih.entries v (by omega)).mono (gmL.ext.trans gmR.ext)
  { cOut := gmR.cOut
    ext := extMid.trans gmR.ext
    entries := entriesFn
    entriesBOut := fun v hv r => by
      dsimp only [entriesFn]
      split
      · next h => subst h; rfl
      · next h =>
        have hne : v.val ≠ k := fun h0 => h (Fin.ext h0)
        exact ih.entriesBOut v (by omega) r
    entriesTOut := fun v hv q' => by
      dsimp only [entriesFn]
      split
      · next h => subst h; rfl
      · next h =>
        have hne : v.val ≠ k := fun h0 => h (Fin.ext h0)
        exact ih.entriesTOut v (by omega) q'
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := gmL.gatesBound
      have h3 := gmR.gatesBound
      change gmL.cOut.gates.length ≤ ih.cOut.gates.length + W * (4 * W + 5) + 3 * W + 2 at h2
      change gmR.cOut.gates.length ≤ gmL.cOut.gates.length + W * (4 * W + 5) + 3 * W + 2 at h3
      rw [Nat.succ_mul]; omega }

private def circCertColGridLoop {N₀ W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (alpha : Fin W → Nat) (B T Wmat Bnext : Fin W → Fin W → ZMod 2)
    {cB0 cT0 : CircBuilder N₀}
    (mvB0 : Z2MatVecRes cB0 w0 w1 alpha B) (hExtB0 : CircExtends mvB0.cOut cInit)
    (mvT0 : Z2MatVecRes cT0 w0 w1 alpha T) (hExtT0 : CircExtends mvT0.cOut cInit) :
    ∀ (m : Nat), m ≤ W → CertColGridLoopRes cInit w0 w1 alpha B T Wmat Bnext
      (fun r => (mvB0.cols r).sum.out) (fun q' => (mvT0.cols q').sum.out) m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        entries := fun _ hv => by omega
        entriesBOut := fun _ hv => by omega
        entriesTOut := fun _ hv => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circCertColGridLoopStep cInit w0 w1 hw0 hw1 alpha B T Wmat Bnext mvB0 hExtB0 mvT0 hExtT0 k hm
        (circCertColGridLoop cInit w0 w1 hw0 hw1 alpha B T Wmat Bnext mvB0 hExtB0 mvT0 hExtT0 k
          (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Loop over `i < m` (`m ≤ n`) building all column grids for fixed layer `t`. -/
private structure CertRowGridLoopRes {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (alpha : Fin W → Nat) (B Bnext : Fin W → Fin W → ZMod 2)
    (Ts Ws : Fin n → Fin W → Fin W → ZMod 2)
    (bOut : Fin W → Nat) (tOuts : Fin n → Fin W → Nat) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  entries : ∀ (i : Fin n), i.val < m → ∀ (v : Fin W),
    CertPairGridEntry w0 w1 alpha B (Ts i) (Ws i) Bnext v cOut
  entriesBOut : ∀ (i : Fin n) (hi : i.val < m) (v r : Fin W),
    (entries i hi v).bOut r = bOut r
  entriesTOut : ∀ (i : Fin n) (hi : i.val < m) (v q' : Fin W),
    (entries i hi v).tOut q' = tOuts i q'
  gatesBound :
    cOut.gates.length ≤ cInit.gates.length + m * (W * (2 * (W * (4 * W + 5) + 3 * W + 2)))

private def circCertRowGridLoopStep {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (alpha : Fin W → Nat) (B Bnext : Fin W → Fin W → ZMod 2)
    (Ts Ws : Fin n → Fin W → Fin W → ZMod 2)
    {cB0 : CircBuilder N₀} (mvB0 : Z2MatVecRes cB0 w0 w1 alpha B) (hExtB0 : CircExtends mvB0.cOut cInit)
    (cTs : Fin n → CircBuilder N₀) (mvTs : ∀ i : Fin n, Z2MatVecRes (cTs i) w0 w1 alpha (Ts i))
    (hExtTs : ∀ i : Fin n, CircExtends (mvTs i).cOut cInit)
    (k : Nat) (hm : k + 1 ≤ n)
    (ih : CertRowGridLoopRes cInit w0 w1 alpha B Bnext Ts Ws
      (fun r => (mvB0.cols r).sum.out) (fun i q' => ((mvTs i).cols q').sum.out) k) :
    CertRowGridLoopRes cInit w0 w1 alpha B Bnext Ts Ws
      (fun r => (mvB0.cols r).sum.out) (fun i q' => ((mvTs i).cols q').sum.out) (k + 1) :=
  let ik : Fin n := ⟨k, hm⟩
  let cols := circCertColGridLoop ih.cOut w0 w1 (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1)
    alpha B (Ts ik) (Ws ik) Bnext mvB0 (hExtB0.trans ih.ext)
    (mvTs ik) ((hExtTs ik).trans ih.ext) W le_rfl
  let entriesFn : ∀ (i : Fin n), i.val < k + 1 → ∀ (v : Fin W),
      CertPairGridEntry w0 w1 alpha B (Ts i) (Ws i) Bnext v cols.cOut := fun i hi v =>
    if hik : i = ik then hik.symm ▸ cols.entries v v.isLt
    else
      have hne : i.val ≠ k := fun h => hik (Fin.ext h)
      (ih.entries i (by omega) v).mono cols.ext
  { cOut := cols.cOut
    ext := ih.ext.trans cols.ext
    entries := entriesFn
    entriesBOut := fun i hi v r => by
      dsimp only [entriesFn]
      split
      · next h => subst h; exact cols.entriesBOut v v.isLt r
      · next h =>
        have hne : i.val ≠ k := fun h0 => h (Fin.ext h0)
        exact ih.entriesBOut i (by omega) v r
    entriesTOut := fun i hi v q' => by
      dsimp only [entriesFn]
      split
      · next h => subst h; exact cols.entriesTOut v v.isLt q'
      · next h =>
        have hne : i.val ≠ k := fun h0 => h (Fin.ext h0)
        exact ih.entriesTOut i (by omega) v q'
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := cols.gatesBound
      rw [Nat.succ_mul]; omega }

private def circCertRowGridLoop {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (alpha : Fin W → Nat) (B Bnext : Fin W → Fin W → ZMod 2)
    (Ts Ws : Fin n → Fin W → Fin W → ZMod 2)
    {cB0 : CircBuilder N₀} (mvB0 : Z2MatVecRes cB0 w0 w1 alpha B) (hExtB0 : CircExtends mvB0.cOut cInit)
    (cTs : Fin n → CircBuilder N₀) (mvTs : ∀ i : Fin n, Z2MatVecRes (cTs i) w0 w1 alpha (Ts i))
    (hExtTs : ∀ i : Fin n, CircExtends (mvTs i).cOut cInit) :
    ∀ (m : Nat), m ≤ n → CertRowGridLoopRes cInit w0 w1 alpha B Bnext Ts Ws
      (fun r => (mvB0.cols r).sum.out) (fun i q' => ((mvTs i).cols q').sum.out) m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        entries := fun _ hi => by omega
        entriesBOut := fun _ hi => by omega
        entriesTOut := fun _ hi => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circCertRowGridLoopStep cInit w0 w1 hw0 hw1 alpha B Bnext Ts Ws mvB0 hExtB0 cTs mvTs hExtTs k hm
        (circCertRowGridLoop cInit w0 w1 hw0 hw1 alpha B Bnext Ts Ws mvB0 hExtB0 cTs mvTs hExtTs k
          (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Bundled `HomogCommGridRes` entry lifted to `cOut`. -/
private structure CertCommGridEntry {N₀ n W : Nat} (cAlpha : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (colVec : Fin W → ZMod 2) (cOut : CircBuilder N₀) where
  cCur : CircBuilder N₀
  cg : HomogCommGridRes cAlpha cCur w0 w1 xWires weights alphaPrev alphaNext step colVec
  ext : CircExtends cg.cOut cOut

private def CertCommGridEntry.mono {N₀ n W : Nat} {cAlpha : CircBuilder N₀} {w0 w1 : Nat}
    {xWires : Fin n → Nat} {weights : Fin n → Fin W → Fin W → ZMod 2}
    {alphaPrev alphaNext : Fin W → Nat}
    {step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext}
    {colVec : Fin W → ZMod 2} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    (e : CertCommGridEntry cAlpha w0 w1 xWires weights alphaPrev alphaNext step colVec c) :
    CertCommGridEntry cAlpha w0 w1 xWires weights alphaPrev alphaNext step colVec c' :=
  ⟨e.cCur, e.cg, e.ext.trans hc⟩

/-- Loop over `v < m` (`m ≤ W`) building `HomogCommGridRes` for fixed layer `t`. -/
private structure CertCommLoopRes {N₀ n W : Nat} (cAlpha cInit : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (Bnext : Fin W → Fin W → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  entries : ∀ (v : Fin W), v.val < m →
    CertCommGridEntry cAlpha w0 w1 xWires weights alphaPrev alphaNext step (fun q' => Bnext q' v) cOut
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (n * W + (n + 1) * (3 * W + 1))

private def circCertCommLoopStep {N₀ n W : Nat} (cAlpha cInit : CircBuilder N₀)
    (hExtA : CircExtends cAlpha cInit) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (Bnext : Fin W → Fin W → ZMod 2) (k : Nat) (hm : k + 1 ≤ W)
    (ih : CertCommLoopRes cAlpha cInit w0 w1 xWires weights alphaPrev alphaNext step Bnext k) :
    CertCommLoopRes cAlpha cInit w0 w1 xWires weights alphaPrev alphaNext step Bnext (k + 1) :=
  let vk : Fin W := ⟨k, hm⟩
  let cg := circHomogCommGrid cAlpha ih.cOut (hExtA.trans ih.ext) w0 w1
    (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1) xWires weights alphaPrev alphaNext step
    (fun q' => Bnext q' vk)
  { cOut := cg.cOut
    ext := ih.ext.trans cg.ext
    entries := fun v hv => by
      by_cases hvk : v = vk
      · subst hvk; exact ⟨ih.cOut, cg, CircExtends.refl _⟩
      · have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
        exact (ih.entries v (by omega)).mono cg.ext
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := cg.gatesBound
      rw [Nat.succ_mul]; omega }

private def circCertCommLoop {N₀ n W : Nat} (cAlpha cInit : CircBuilder N₀)
    (hExtA : CircExtends cAlpha cInit) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (Bnext : Fin W → Fin W → ZMod 2) :
    ∀ (m : Nat), m ≤ W →
      CertCommLoopRes cAlpha cInit w0 w1 xWires weights alphaPrev alphaNext step Bnext m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        entries := fun _ hv => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circCertCommLoopStep cAlpha cInit hExtA w0 w1 hw0 hw1 xWires weights alphaPrev alphaNext
        step Bnext k hm
        (circCertCommLoop cAlpha cInit hExtA w0 w1 hw0 hw1 xWires weights alphaPrev alphaNext
          step Bnext k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Single-layer checking package for transition `t : Fin d`. -/
private structure CertTransEntry {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cert : RazShpilkaZeroCert A) (cAlpha : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (alphaPrev alphaNext : Fin W → Nat)
    (t : Fin d) (step : HomogLayerStepAt cAlpha w0 w1 xWires (cert.transCoeffs t) alphaPrev alphaNext)
    (cOut : CircBuilder N₀) where
  bCol : Fin W → Nat
  pairGrids : ∀ (i : Fin n) (v : Fin W),
    CertPairGridEntry w0 w1 alphaPrev (cert.basis t.castSucc) (cert.transCoeffs t i)
      (A.layerWeight t i) (cert.basis t.succ) v cOut
  pairMVLColOut : ∀ (i : Fin n) (v r : Fin W),
    ((pairGrids i v).mvL.cols r).sum.out = bCol r
  pairMVRColOut : ∀ (i : Fin n) (v q' : Fin W),
    ((pairGrids i v).mvR.cols q').sum.out = ((step.mv i).cols q').sum.out
  commGrids : ∀ (v : Fin W),
    CertCommGridEntry cAlpha w0 w1 xWires (cert.transCoeffs t) alphaPrev alphaNext step
      (fun q' => cert.basis t.succ q' v) cOut

private def CertTransEntry.mono {N₀ n d W : Nat} {A : HomogNCABP (ZMod 2) n d W}
    {cert : RazShpilkaZeroCert A} {cAlpha : CircBuilder N₀} {w0 w1 : Nat}
    {xWires : Fin n → Nat} {alphaPrev alphaNext : Fin W → Nat}
    {t : Fin d} {step : HomogLayerStepAt cAlpha w0 w1 xWires (cert.transCoeffs t) alphaPrev alphaNext}
    {c c' : CircBuilder N₀} (hc : CircExtends c c')
    (e : CertTransEntry A cert cAlpha w0 w1 xWires alphaPrev alphaNext t step c) :
    CertTransEntry A cert cAlpha w0 w1 xWires alphaPrev alphaNext t step c' where
  bCol := e.bCol
  pairGrids := fun i v => (e.pairGrids i v).mono hc
  pairMVLColOut := e.pairMVLColOut
  pairMVRColOut := e.pairMVRColOut
  commGrids := fun v => (e.commGrids v).mono hc

/-- Per-layer transition checking cost constant in gates. -/
private def certTransLayerGates (n W : Nat) : Nat :=
  n * (W * (2 * (W * (4 * W + 5) + 3 * W + 2))) + W * (n * W + (n + 1) * (3 * W + 1))

private structure CertTransLoopRes {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cert : RazShpilkaZeroCert A) (cInit cAlpha : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (alphaWires : ∀ t : Nat, t ≤ d → Fin W → Nat)
    (steps : ∀ t : Fin d, HomogLayerStepAt cAlpha w0 w1 xWires (cert.transCoeffs t)
      (alphaWires t.val (Nat.le_of_lt t.isLt)) (alphaWires (t.val + 1) t.isLt))
    (bCols : Fin d → Fin W → Nat) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  entries : ∀ (t : Fin d), t.val < m →
    CertTransEntry A cert cAlpha w0 w1 xWires
      (alphaWires t.val (Nat.le_of_lt t.isLt)) (alphaWires (t.val + 1) t.isLt)
      t (steps t) cOut
  entriesBCol : ∀ (t : Fin d) (ht : t.val < m) (r : Fin W),
    (entries t ht).bCol r = bCols t r
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * certTransLayerGates n W

private def circCertTransLoopStep {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cert : RazShpilkaZeroCert A) (cInit cAlpha : CircBuilder N₀)
    (hExtA : CircExtends cAlpha cInit) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (alphaWires : ∀ t : Nat, t ≤ d → Fin W → Nat)
    (steps : ∀ t : Fin d, HomogLayerStepAt cAlpha w0 w1 xWires (cert.transCoeffs t)
      (alphaWires t.val (Nat.le_of_lt t.isLt)) (alphaWires (t.val + 1) t.isLt))
    (mvs : ∀ (t : Nat) (htd : t ≤ d),
      CertMVEntry w0 w1 (alphaWires t htd) (cert.basis ⟨t, Nat.lt_succ_of_le htd⟩) cInit)
    (k : Nat) (hm : k + 1 ≤ d)
    (ih : CertTransLoopRes A cert cInit cAlpha w0 w1 xWires alphaWires steps
      (fun t r => ((mvs t.val (Nat.le_of_lt t.isLt)).mv.cols r).sum.out) k) :
    CertTransLoopRes A cert cInit cAlpha w0 w1 xWires alphaWires steps
      (fun t r => ((mvs t.val (Nat.le_of_lt t.isLt)).mv.cols r).sum.out) (k + 1) :=
  let tk : Fin d := ⟨k, hm⟩
  let mvB := mvs k (Nat.le_of_lt hm)
  let rows := circCertRowGridLoop ih.cOut w0 w1 (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1)
    (alphaWires k (Nat.le_of_lt hm)) (cert.basis tk.castSucc) (cert.basis tk.succ)
    (cert.transCoeffs tk) (A.layerWeight tk)
    mvB.mv (mvB.ext.trans ih.ext)
    (steps tk).cMV (fun i => ((steps tk).mv i)) (fun i => ((steps tk).mvExt i).trans (hExtA.trans ih.ext))
    n le_rfl
  let comms := circCertCommLoop cAlpha rows.cOut (hExtA.trans (ih.ext.trans rows.ext)) w0 w1
    ((ih.ext.trans rows.ext).lt_numWires hw0) ((ih.ext.trans rows.ext).lt_numWires hw1)
    xWires (cert.transCoeffs tk)
    (alphaWires k (Nat.le_of_lt hm)) (alphaWires (k + 1) hm)
    (steps tk) (cert.basis tk.succ) W le_rfl
  let entryTk : CertTransEntry A cert cAlpha w0 w1 xWires
      (alphaWires k (Nat.le_of_lt hm)) (alphaWires (k + 1) hm) tk (steps tk) comms.cOut :=
    { bCol := fun r => (mvB.mv.cols r).sum.out
      pairGrids := fun i v => (rows.entries i i.isLt v).mono comms.ext
      pairMVLColOut := fun i v r =>
        ((rows.entries i i.isLt v).mvLColOut r).trans (rows.entriesBOut i i.isLt v r)
      pairMVRColOut := fun i v q' =>
        ((rows.entries i i.isLt v).mvRColOut q').trans (rows.entriesTOut i i.isLt v q')
      commGrids := fun v => comms.entries v v.isLt }
  let entriesFn : ∀ (t : Fin d), t.val < k + 1 →
      CertTransEntry A cert cAlpha w0 w1 xWires
        (alphaWires t.val (Nat.le_of_lt t.isLt)) (alphaWires (t.val + 1) t.isLt)
        t (steps t) comms.cOut := fun t ht =>
    if htk : t = tk then htk.symm ▸ entryTk
    else
      have hne : t.val ≠ k := fun h => htk (Fin.ext h)
      (ih.entries t (by omega)).mono (rows.ext.trans comms.ext)
  { cOut := comms.cOut
    ext := ih.ext.trans (rows.ext.trans comms.ext)
    entries := entriesFn
    entriesBCol := fun t ht r => by
      dsimp only [entriesFn]
      split
      · next h => subst h; rfl
      · next h =>
        have hne : t.val ≠ k := fun h0 => h (Fin.ext h0)
        exact ih.entriesBCol t (by omega) r
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := rows.gatesBound
      have h3 := comms.gatesBound
      have hlayer : comms.cOut.gates.length ≤ ih.cOut.gates.length + certTransLayerGates n W := by
        dsimp only [certTransLayerGates]; omega
      rw [Nat.succ_mul]; omega }

private def circCertTransLoop {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cert : RazShpilkaZeroCert A) (cInit cAlpha : CircBuilder N₀)
    (hExtA : CircExtends cAlpha cInit) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (alphaWires : ∀ t : Nat, t ≤ d → Fin W → Nat)
    (steps : ∀ t : Fin d, HomogLayerStepAt cAlpha w0 w1 xWires (cert.transCoeffs t)
      (alphaWires t.val (Nat.le_of_lt t.isLt)) (alphaWires (t.val + 1) t.isLt))
    (mvs : ∀ (t : Nat) (htd : t ≤ d),
      CertMVEntry w0 w1 (alphaWires t htd) (cert.basis ⟨t, Nat.lt_succ_of_le htd⟩) cInit) :
    ∀ (m : Nat), m ≤ d → CertTransLoopRes A cert cInit cAlpha w0 w1 xWires alphaWires steps
      (fun t r => ((mvs t.val (Nat.le_of_lt t.isLt)).mv.cols r).sum.out) m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        entries := fun _ ht => by omega
        entriesBCol := fun _ ht => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circCertTransLoopStep A cert cInit cAlpha hExtA w0 w1 hw0 hw1 xWires alphaWires steps mvs k hm
        (circCertTransLoop A cert cInit cAlpha hExtA w0 w1 hw0 hw1 xWires alphaWires steps mvs k
          (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Complete Raz–Shpilka matrix-certificate verification circuit built atop `hw`. -/
structure CircCertVerifyRes {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cert : RazShpilkaZeroCert A) {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (hw : HomogABPWitness A cInit w0 w1 xWires) where
  cAlpha : CircBuilder N₀
  extAlpha : CircExtends hw.cOut cAlpha
  cMV : CircBuilder N₀
  extMV : CircExtends cAlpha cMV
  cOut : CircBuilder N₀
  extOut : CircExtends cMV cOut
  ext : CircExtends hw.cOut cOut
  alphaWires : ∀ (t : Nat), t ≤ d → Fin W → Nat
  alphaLt : ∀ t ht v, alphaWires t ht v < cOut.numWires
  alphaZero : ∀ v, alphaWires 0 (Nat.zero_le d) v = z2Wire w0 w1 (cert.startCoeffs v)
  alphaSteps : ∀ t : Fin d,
    HomogLayerStepAt cAlpha w0 w1 xWires (cert.transCoeffs t)
      (alphaWires t.val (Nat.le_of_lt t.isLt)) (alphaWires (t.val + 1) t.isLt)
  mvBasis : ∀ (t : Nat) (htd : t ≤ d),
    Z2MatVecRes cMV w0 w1 (alphaWires t htd) (cert.basis ⟨t, Nat.lt_succ_of_le htd⟩)
  mvBasisExt : ∀ (t : Nat) (htd : t ≤ d), CircExtends (mvBasis t htd).cOut cOut
  transEntries : ∀ (t : Fin d),
    CertTransEntry A cert cAlpha w0 w1 xWires
      (alphaWires t.val (Nat.le_of_lt t.isLt)) (alphaWires (t.val + 1) t.isLt)
      t (alphaSteps t) cOut
  transMVLColOut : ∀ (t : Fin d) (i : Fin n) (v r : Fin W),
    (((transEntries t).pairGrids i v).mvL.cols r).sum.out =
      ((mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out
  cEndIn : CircBuilder N₀
  mvEnd : Z2MatVecRes cEndIn w0 w1 (alphaWires d le_rfl) (cert.basis (Fin.last d))
  mvEndColOut : ∀ v : Fin W, (mvEnd.cols v).sum.out = ((mvBasis d le_rfl).cols v).sum.out
  gmEnd : Z2GridMulRes cEndIn w0 w1 mvEnd A.acceptVec
  extEnd : CircExtends gmEnd.cOut cOut
  gatesBound : cOut.gates.length ≤ hw.cOut.gates.length +
    d * (n * (W * (3 * W + 1)) + W * (3 * n + 1) + certTransLayerGates n W) +
    (d + 1) * (W * (3 * W + 1)) + (W * (4 * W + 5) + 3 * W + 2)

/-- Build the full Raz–Shpilka matrix-certificate checking circuit `CircCertVerifyRes`
atop `hw : HomogABPWitness A cInit w0 w1 xWires`. -/
def circCertVerify {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cert : RazShpilkaZeroCert A) {cInit : CircBuilder N₀} (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (hw : HomogABPWitness A cInit w0 w1 xWires) :
    CircCertVerifyRes A cert hw :=
  let hw0' : w0 < hw.cOut.numWires := hw.ext.lt_numWires hw0
  let hw1' : w1 < hw.cOut.numWires := hw.ext.lt_numWires hw1
  let hxW' : ∀ i, xWires i < hw.cOut.numWires := fun i => hw.ext.lt_numWires (hxW i)
  let alpha0 : Fin W → Nat := fun v => z2Wire w0 w1 (cert.startCoeffs v)
  let ha0 : ∀ v, alpha0 v < hw.cOut.numWires := fun v => z2Wire_lt hw0' hw1' _
  let lay := circCertAlphaLoop hw.cOut w0 w1 hw0' hw1' xWires hxW' alpha0 ha0 cert.transCoeffs d le_rfl
  let hw0A := lay.ext.lt_numWires hw0'
  let hw1A := lay.ext.lt_numWires hw1'
  let mvLoop := circCertMVLoop lay.cOut w0 w1 hw0A hw1A lay.alphaWires lay.alphaLt cert.basis (d + 1) le_rfl
  let alphaSteps : ∀ t : Fin d,
      HomogLayerStepAt lay.cOut w0 w1 xWires (cert.transCoeffs t)
        (lay.alphaWires t.val (Nat.le_of_lt t.isLt)) (lay.alphaWires (t.val + 1) t.isLt) :=
    fun t => lay.steps t.val t.isLt t.isLt
  let mvs0 : ∀ (t : Nat) (htd : t ≤ d),
      CertMVEntry w0 w1 (lay.alphaWires t htd) (cert.basis ⟨t, Nat.lt_succ_of_le htd⟩) mvLoop.cOut :=
    fun t htd => mvLoop.entries t (Nat.lt_succ_of_le htd) htd
  let hw0M := mvLoop.ext.lt_numWires hw0A
  let hw1M := mvLoop.ext.lt_numWires hw1A
  let transLoop := circCertTransLoop A cert mvLoop.cOut lay.cOut mvLoop.ext w0 w1 hw0M hw1M xWires
    lay.alphaWires alphaSteps mvs0 d le_rfl
  let mvBasisFin : ∀ (t : Nat) (htd : t ≤ d),
      Z2MatVecRes mvLoop.cOut w0 w1 (lay.alphaWires t htd) (cert.basis ⟨t, Nat.lt_succ_of_le htd⟩) :=
    fun t htd => (mvs0 t htd).mv.liftTo mvLoop.cOut (mvs0 t htd).ext
  let mvD := mvBasisFin d le_rfl
  let mvEnd := mvD.liftTo transLoop.cOut transLoop.ext
  let hw0T := transLoop.ext.lt_numWires hw0M
  let hw1T := transLoop.ext.lt_numWires hw1M
  let gmEnd := circZ2GridMul transLoop.cOut w0 w1 hw0T hw1T mvEnd A.acceptVec
  have hExtAll : CircExtends hw.cOut gmEnd.cOut :=
    lay.ext.trans (mvLoop.ext.trans (transLoop.ext.trans gmEnd.ext))
  { cAlpha := lay.cOut
    extAlpha := lay.ext
    cMV := mvLoop.cOut
    extMV := mvLoop.ext
    cOut := gmEnd.cOut
    extOut := transLoop.ext.trans gmEnd.ext
    ext := hExtAll
    alphaWires := lay.alphaWires
    alphaLt := fun t ht v => (mvLoop.ext.trans (transLoop.ext.trans gmEnd.ext)).lt_numWires
      (lay.alphaLt t ht v)
    alphaZero := lay.alphaZero
    alphaSteps := alphaSteps
    mvBasis := mvBasisFin
    mvBasisExt := fun _ _ => transLoop.ext.trans gmEnd.ext
    transEntries := fun t => (transLoop.entries t t.isLt).mono gmEnd.ext
    transMVLColOut := fun t i v r =>
      (((transLoop.entries t t.isLt).pairMVLColOut i v r).trans
        (transLoop.entriesBCol t t.isLt r)).trans
        (Z2MatVecRes.liftTo_col_out (mvs0 t.val (Nat.le_of_lt t.isLt)).mv mvLoop.cOut
          (mvs0 t.val (Nat.le_of_lt t.isLt)).ext r).symm
    cEndIn := transLoop.cOut
    mvEnd := mvEnd
    mvEndColOut := fun v => Z2MatVecRes.liftTo_col_out mvD transLoop.cOut transLoop.ext v
    gmEnd := gmEnd
    extEnd := CircExtends.refl _
    gatesBound := by
      have h1 := lay.gatesBound
      have h2 := mvLoop.gatesBound
      have h3 := transLoop.gatesBound
      have h4 := gmEnd.gatesBound
      have hmvEq : mvEnd.cOut = transLoop.cOut := rfl
      rw [hmvEq] at h4
      have hid1 : d * (n * (W * (3 * W + 1)) + W * (3 * n + 1) + certTransLayerGates n W) =
          d * (n * (W * (3 * W + 1)) + W * (3 * n + 1)) + d * certTransLayerGates n W := by ring
      omega }

private lemma z2Wire_mul_eq {w0 w1 : Nat} (x y : ZMod 2) :
    (if z2ToBool x = true then z2Wire w0 w1 y else w0) = z2Wire w0 w1 (x * y) := by
  cases hx : z2ToBool x <;> cases hy : z2ToBool y <;> simp [z2Wire, z2ToBool_mul, hx, hy]

private lemma z2Wire_eq_ite {w0 w1 : Nat} (x : ZMod 2) :
    z2Wire w0 w1 x = if z2ToBool x = true then w1 else w0 := rfl

/-- Bundled index-loop output for building `m` wire formulas sequentially. -/
structure WireIdxLoopRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (target : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Nat → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasLine : ∀ j, j < m → ctxOut.b.HasLine (idxOut j) (target j)
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * cLtwStep
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * cLtwSymM 41

private noncomputable def wireIdxLoopStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {target : Nat → FregeFormula (n + (ext0 + c.gates.length))}
    (mk : ∀ (ctx' : WireCtx hyps oldDefs c) (k : Nat), EqvRes ctx' (target k) cLtwStep (cLtwSymM 41))
    (k : Nat) (ih : WireIdxLoopRes ctx target k) : WireIdxLoopRes ctx target (k + 1) :=
  let r := mk ih.ctxOut k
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

/-- Sequentially derive `target j` for all `j < m` inside `WireCtx`. -/
noncomputable def wireIdxLoop {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (target : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (mk : ∀ (ctx' : WireCtx hyps oldDefs c) (k : Nat), EqvRes ctx' (target k) cLtwStep (cLtwSymM 41)) :
    (m : Nat) → WireIdxLoopRes ctx target m
  | 0 =>
      { ctxOut := ctx
        idxOut := fun _ => 0
        preserve := fun h => h
        hasLine := fun _ hj => by omega
        stepsBound := by simp
        symBound := by simp }
  | k + 1 => wireIdxLoopStep mk k (wireIdxLoop ctx target mk k)
termination_by m => m

/-- Derive `lhs ↔ dot` from `gDot : IsGateAt c dot (.and a x)`, `lhs ↔ (b ∧ x)`, and `b ↔ a`. -/
noncomputable def efWireAndRightBridge {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {lhs dot a b x iLhs iEq : Nat}
    (gDot : IsGateAt c dot (.and a x))
    (hLhs : ctx.b.HasLine iLhs (efIff (varAt lhs) (efAnd (varAt b) (varAt x))))
    (hEq : ctx.b.HasLine iEq (efIff (varAt b) (varAt a))) :
    EqvRes ctx (efIff (varAt lhs) (varAt dot)) (5 * cLtwStep) (5 * cLtwSymM 41) :=
  let rRx := eqvRefl ctx x
  let rUn := efUnfoldGate rRx.w.out gDot
  let rCg := efFormAndCongr rUn.out
    (rUn.preserve (rRx.w.preserve hEq)) (rUn.preserve rRx.w.hasTarget)
    (by simp) (by simp) (by simp) (by simp)
  let rSymUn := efFormIffSymm rCg.out (rCg.preserve rUn.hasTarget) (by simp) (by simp)
  let rTr1 := efFormIffTrans rSymUn.out
    (rSymUn.preserve (rCg.preserve (rUn.preserve (rRx.w.preserve hLhs))))
    (rSymUn.preserve rCg.hasTarget) (by simp) (by simp) (by simp)
  let rTr2 := efFormIffTrans rTr1.out rTr1.hasTarget (rTr1.preserve rSymUn.hasTarget)
    (by simp) (by simp) (by simp)
  { w :=
      { out := rTr2.out
        idx := rTr2.idx
        hasTarget := rTr2.hasTarget
        preserve := fun h => rTr2.preserve (rTr1.preserve (rSymUn.preserve (rCg.preserve
          (rUn.preserve (rRx.w.preserve h)))))
        stepDelta := 5 * cLtwStep
        symDelta := 5 * cLtwSymM 41
        stepsBound := by
          have h1 := rRx.w.stepsBound; have h1s := rRx.hs
          have h2 := rUn.stepsBound
          have h2d : rUn.stepDelta = 0 := (efUnfoldGate_deltas _ _).1
          have h3 := rCg.stepsBound
          have h3d : rCg.stepDelta = cSchemaStep := (efFormAndCongr_deltas _ _ _ _ _ _ _).1
          have h4 := rSymUn.stepsBound
          have h4d : rSymUn.stepDelta = cSchemaStep := (efFormIffSymm_deltas _ _ _ _).1
          have h5 := rTr1.stepsBound
          have h5d : rTr1.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
          have h6 := rTr2.stepsBound
          have h6d : rTr2.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
          have hsc := cSchemaStep_le_cLtw
          rw [h2d] at h2; rw [h3d] at h3; rw [h4d] at h4; rw [h5d] at h5; rw [h6d] at h6
          omega
        symBound := by
          have h1 := rRx.w.symBound; have h1y := rRx.hy
          have h2 := rUn.symBound
          have h2d : rUn.symDelta = 0 := (efUnfoldGate_deltas _ _).2
          have h3 := rCg.symBound
          have h3d : rCg.symDelta = cWireSym := (efFormAndCongr_deltas _ _ _ _ _ _ _).2
          have h4 := rSymUn.symBound
          have h4d : rSymUn.symDelta = cWireSym := (efFormIffSymm_deltas _ _ _ _).2
          have h5 := rTr1.symBound
          have h5d : rTr1.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
          have h6 := rTr2.symBound
          have h6d : rTr2.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
          have hwy := cWireSym_le_cLtw
          rw [h2d] at h2; rw [h3d] at h3; rw [h4d] at h4; rw [h5d] at h5; rw [h6d] at h6
          omega }
    hs := le_rfl
    hy := le_rfl }

/- Layer-`0` base equivalence `hw.sWires 0 _ v ↔ ((mvBasis 0 _).cols v).sum.out`. -/
private noncomputable def efCertBase {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c)
    (hStart : vecMatMul cert.startCoeffs (cert.basis 0) = A.startVec)
    (v : Fin W) :
    EqvRes ctx
      (efIff (varAt (hw.sWires 0 (Nat.zero_le d) v))
        (varAt ((cv.mvBasis 0 (Nat.zero_le d)).cols v).sum.out))
      ((2 * W + 3) * cLtwStep) ((2 * W + 3) * cLtwSymM 41) :=
  let mv0 := cv.mvBasis 0 (Nat.zero_le d)
  let colDot := mv0.cols v
  let hExtMV0 : CircExtends mv0.cOut c := (cv.mvBasisExt 0 (Nat.zero_le d)).trans hExtC
  let hSumV : colDot.sum.Valid c w0 := WireSum.mono hExtMV0 colDot.sumValid
  let hLenCol : colDot.sum.elems.length = W := by rw [colDot.sumElems, colDot.lenEq, finList_length]
  let coeffs : List Bool := List.ofFn fun u : Fin W => z2ToBool (cert.startCoeffs u * cert.basis 0 u v)
  let hCoeffsLen : colDot.sum.elems.length = coeffs.length := by simp [coeffs, hLenCol]
  let tgt : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    if hj : j < colDot.sum.elems.length then
      efIff (varAt (colDot.sum.elems[j]'hj))
        (varAt (if coeffs[j]'(by rw [← hCoeffsLen]; exact hj) = true then w1 else w0))
    else efIff (varAt w0) (varAt w0)
  let mk : ∀ (ctx' : WireCtx hyps oldDefs c) (j : Nat), EqvRes ctx' (tgt j) cLtwStep (cLtwSymM 41) :=
    fun ctx' j => by
      dsimp only [tgt]
      by_cases hj : j < colDot.sum.elems.length
      · simp only [hj, ↓reduceDIte]
        have hjW : j < W := by rw [← hLenCol]; exact hj
        let uj : Fin W := ⟨j, hjW⟩
        have hjP : j < colDot.prods.length := by rw [← colDot.sumElems]; exact hj
        have hElemEq : colDot.sum.elems[j]'hj = colDot.prods[j]'hjP := by
          simp only [List.getElem_of_eq colDot.sumElems hj]
        have hg : IsGateAt c (colDot.sum.elems[j]'hj)
            (.and (z2Wire w0 w1 (cert.startCoeffs uj)) (z2Wire w0 w1 (cert.basis 0 uj v))) := by
          rw [hElemEq]
          have hg0 := (colDot.gatesOk j hjP).mono hExtMV0
          have hx : (finList (cv.alphaWires 0 (Nat.zero_le d))).getD j 0 =
              z2Wire w0 w1 (cert.startCoeffs uj) := by
            rw [finList_getD _ j hjW, cv.alphaZero uj]
          have hy : (finList fun r => z2Wire w0 w1 (cert.basis ⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩ r v)).getD j 0 =
              z2Wire w0 w1 (cert.basis 0 uj v) := by
            rw [finList_getD _ j hjW]; rfl
          rw [hx, hy] at hg0
          exact hg0
        let hMul := efWireZ2MulLeft ctx' gw0 gw1 (cert.startCoeffs uj) hg
        let hb := efWireZ2MulLeft_bounds ctx' gw0 gw1 (cert.startCoeffs uj) hg
        have hEqW : (if z2ToBool (cert.startCoeffs uj) = true then z2Wire w0 w1 (cert.basis 0 uj v) else w0) =
            if coeffs[j]'(by rw [← hCoeffsLen]; exact hj) = true then w1 else w0 := by
          rw [z2Wire_mul_eq, z2Wire_eq_ite]; simp [coeffs, uj]
        exact ⟨hMul.cast (by rw [hEqW]), le_trans hb.1 cRuleStep_le_cLtw, le_trans hb.2 cRuleSym_le_cLtw⟩
      · simp only [hj, ↓reduceDIte]; exact eqvRefl ctx' w0
  let loop := wireIdxLoop ctx tgt mk colDot.sum.elems.length
  let hIdx : ∀ (j : Nat) (hj : j < colDot.sum.elems.length),
      loop.ctxOut.b.HasLine (loop.idxOut j)
        (efIff (varAt (colDot.sum.elems[j]'hj))
          (varAt (if coeffs[j]'(by rw [← hCoeffsLen]; exact hj) = true then w1 else w0))) :=
    fun j hj => by
      have hl := loop.hasLine j hj
      dsimp only [tgt] at hl
      simpa only [hj, ↓reduceDIte] using hl
  let rConst := efSumConstMult loop.ctxOut gw0 w1 hSumV coeffs hCoeffsLen loop.idxOut hIdx
  let hbConst := efSumConstMult_bounds loop.ctxOut gw0 w1 hSumV coeffs hCoeffsLen loop.idxOut hIdx
  have hFold : (if List.foldr xor false coeffs = true then w1 else w0) =
      hw.sWires 0 (Nat.zero_le d) v := by
    have hf : List.foldr xor false coeffs = z2ToBool (A.startVec v) := by
      have h0 : vecMatMul cert.startCoeffs (cert.basis 0) v = A.startVec v := congrFun hStart v
      rw [← h0, vecMatMul]
      exact list_foldr_xor_ofFn (fun u => cert.startCoeffs u * cert.basis 0 u v)
    rw [hf, ← z2Wire_eq_ite, hw.sZero v]
  let rSym := eqvSymm rConst.out (by rw [← hFold]; exact rConst.hasTarget)
  { w := { out := rSym.w.out
           idx := rSym.w.idx
           hasTarget := rSym.w.hasTarget
           preserve := fun h => rSym.w.preserve (rConst.preserve (loop.preserve h))
           stepDelta := colDot.sum.elems.length * cLtwStep + (colDot.sum.elems.length + 1) * cRuleStep + cLtwStep
           symDelta := colDot.sum.elems.length * cLtwSymM 41 + (colDot.sum.elems.length + 1) * cRuleSym + cLtwSymM 41
           stepsBound := by
             have h1 := loop.stepsBound; have h2 := rConst.stepsBound
             have h3 : rConst.stepDelta ≤ (colDot.sum.elems.length + 1) * cRuleStep := hbConst.1
             have h4 := rSym.w.stepsBound; have h5 := rSym.hs
             omega
           symBound := by
             have h1 := loop.symBound; have h2 := rConst.symBound
             have h3 : rConst.symDelta ≤ (colDot.sum.elems.length + 1) * cRuleSym := hbConst.2
             have h4 := rSym.w.symBound; have h5 := rSym.hy
             omega }
    hs := by
      change colDot.sum.elems.length * cLtwStep + (colDot.sum.elems.length + 1) * cRuleStep + cLtwStep ≤ _
      have hr : (colDot.sum.elems.length + 1) * cRuleStep ≤ (W + 1) * cLtwStep := by
        rw [hLenCol]; exact Nat.mul_le_mul_left _ cRuleStep_le_cLtw
      rw [hLenCol] at *
      have hid : W * cLtwStep + (W + 1) * cLtwStep + cLtwStep = (2 * W + 2) * cLtwStep := by ring
      have hle : (2 * W + 2) * cLtwStep ≤ (2 * W + 3) * cLtwStep :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    hy := by
      change colDot.sum.elems.length * cLtwSymM 41 + (colDot.sum.elems.length + 1) * cRuleSym + cLtwSymM 41 ≤ _
      have hr : (colDot.sum.elems.length + 1) * cRuleSym ≤ (W + 1) * cLtwSymM 41 := by
        rw [hLenCol]; exact Nat.mul_le_mul_left _ cRuleSym_le_cLtw
      rw [hLenCol] at *
      have hid :
          W * cLtwSymM 41 + (W + 1) * cLtwSymM 41 + cLtwSymM 41 = (2 * W + 2) * cLtwSymM 41 := by
        ring
      have hle : (2 * W + 2) * cLtwSymM 41 ≤ (2 * W + 3) * cLtwSymM 41 :=
        Nat.mul_le_mul_right _ (by omega)
      omega }

/- Compare `((hw.steps t).mv i).cols v` with `gmL.finalDot` via IH lines on `s_t ↔ α_t · B_t`. -/
private noncomputable def efCertMVCongr {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (idxIH : Fin W → Nat)
    (hIH : ∀ r : Fin W, ctx.b.HasLine (idxIH r)
      (efIff (varAt (hw.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out)))
    (i : Fin n) (v : Fin W) :
    EqvRes ctx
      (efIff (varAt (((hw.steps t).mv i).cols v).sum.out)
        (varAt ((cv.transEntries t).pairGrids i v).gmL.finalDot.sum.out))
      ((3 * W + 3) * cLtwStep) ((3 * W + 3) * cLtwSymM 41) :=
  let stepH := hw.steps t
  let d1At := (stepH.mv i).cols v
  let te := cv.transEntries t
  let pg := te.pairGrids i v
  let d2At := pg.gmL.finalDot
  have hExtMVH : CircExtends (stepH.mv i).cOut c := (stepH.mvExt i).trans (cv.ext.trans hExtC)
  have hExtGML : CircExtends pg.gmL.cOut c := pg.extL.trans hExtC
  let d1 : DotVecRes c w0 (finList (hw.sWires t.val (Nat.le_of_lt t.isLt)))
      (finList fun r => z2Wire w0 w1 (A.layerWeight t i r v)) :=
    (d1At.mono hExtMVH).toRes
  let d2 : DotVecRes c w0 (finList fun r => (pg.mvL.cols r).sum.out)
      (finList fun r => z2Wire w0 w1 (A.layerWeight t i r v)) :=
    (d2At.mono hExtGML).toRes
  have hLen : (finList (hw.sWires t.val (Nat.le_of_lt t.isLt))).length =
      (finList fun r => (pg.mvL.cols r).sum.out).length := by simp
  let tgtY : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    efIff (varAt ((finList fun r => z2Wire w0 w1 (A.layerWeight t i r v)).getD j 0))
      (varAt ((finList fun r => z2Wire w0 w1 (A.layerWeight t i r v)).getD j 0))
  let loopY := wireIdxLoop ctx tgtY (fun ctx' j => eqvRefl ctx' _) W
  let ix : Nat → Nat := fun j => if hj : j < W then idxIH ⟨j, hj⟩ else 0
  have hxEq : ∀ j < (finList (hw.sWires t.val (Nat.le_of_lt t.isLt))).length,
      loopY.ctxOut.b.HasLine (ix j)
        (efIff (varAt ((finList (hw.sWires t.val (Nat.le_of_lt t.isLt))).getD j 0))
          (varAt ((finList fun r => (pg.mvL.cols r).sum.out).getD j 0))) := fun j hj => by
    rw [finList_length] at hj
    dsimp only [ix]
    simp only [hj, ↓reduceDIte]
    rw [finList_getD _ j hj, finList_getD _ j hj]
    have hEqOut : (pg.mvL.cols ⟨j, hj⟩).sum.out =
        ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols ⟨j, hj⟩).sum.out :=
      cv.transMVLColOut t i v ⟨j, hj⟩
    have hLine := loopY.preserve (hIH ⟨j, hj⟩)
    simpa [← hEqOut] using hLine
  have hyEq : ∀ j < (finList (hw.sWires t.val (Nat.le_of_lt t.isLt))).length,
      loopY.ctxOut.b.HasLine (loopY.idxOut j)
        (efIff (varAt ((finList fun r => z2Wire w0 w1 (A.layerWeight t i r v)).getD j 0))
          (varAt ((finList fun r => z2Wire w0 w1 (A.layerWeight t i r v)).getD j 0))) := fun j hj => by
    rw [finList_length] at hj
    exact loopY.hasLine j hj
  let rCong := efDotVecCongr loopY.ctxOut d1 d2 hLen ix loopY.idxOut hxEq hyEq
    (CircExtends.refl _) (CircExtends.refl _)
  let hb := efDotVecCongr_bounds loopY.ctxOut d1 d2 hLen ix loopY.idxOut hxEq hyEq
    (CircExtends.refl _) (CircExtends.refl _)
  { w :=
      { out := rCong.out
        idx := rCong.idx
        hasTarget := rCong.hasTarget
        preserve := fun h => rCong.preserve (loopY.preserve h)
        stepDelta := W * cLtwStep + (2 * W + 1) * cRuleStep
        symDelta := W * cLtwSymM 41 + (2 * W + 1) * cRuleSym
        stepsBound := by
          have h1 := loopY.stepsBound; have h2 := rCong.stepsBound
          have h3 : rCong.stepDelta ≤
              (2 * (finList (hw.sWires t.val (Nat.le_of_lt t.isLt))).length + 1) * cRuleStep := hb.1
          rw [finList_length] at h3; omega
        symBound := by
          have h1 := loopY.symBound; have h2 := rCong.symBound
          have h3 : rCong.symDelta ≤
              (2 * (finList (hw.sWires t.val (Nat.le_of_lt t.isLt))).length + 1) * cRuleSym := hb.2
          rw [finList_length] at h3; omega }
    hs := by
      change W * cLtwStep + (2 * W + 1) * cRuleStep ≤ (3 * W + 3) * cLtwStep
      have hr : (2 * W + 1) * cRuleStep ≤ (2 * W + 3) * cLtwStep := by
        calc (2 * W + 1) * cRuleStep ≤ (2 * W + 1) * cLtwStep := Nat.mul_le_mul_left _ cRuleStep_le_cLtw
          _ ≤ (2 * W + 3) * cLtwStep := Nat.mul_le_mul_right _ (by omega)
      have hid : W * cLtwStep + (2 * W + 3) * cLtwStep = (3 * W + 3) * cLtwStep := by ring
      omega
    hy := by
      change W * cLtwSymM 41 + (2 * W + 1) * cRuleSym ≤ (3 * W + 3) * cLtwSymM 41
      have hr : (2 * W + 1) * cRuleSym ≤ (2 * W + 3) * cLtwSymM 41 := by
        calc (2 * W + 1) * cRuleSym ≤ (2 * W + 1) * cLtwSymM 41 := Nat.mul_le_mul_left _ cRuleSym_le_cLtw
          _ ≤ (2 * W + 3) * cLtwSymM 41 := Nat.mul_le_mul_right _ (by omega)
      have hid : W * cLtwSymM 41 + (2 * W + 3) * cLtwSymM 41 = (3 * W + 3) * cLtwSymM 41 := by ring
      omega }

/- Per-`(t, i, v)` bridge `((hw.steps t).mv i).cols v.sum.out ↔ gmR.finalDot.sum.out`. -/
private noncomputable def efCertRowEqStep {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (hTrans : ∀ i : Fin n,
      matMul (cert.basis t.castSucc) (A.layerWeight t i) = matMul (cert.transCoeffs t i) (cert.basis t.succ))
    (idxIH : Fin W → Nat)
    (hIH : ∀ r : Fin W, ctx.b.HasLine (idxIH r)
      (efIff (varAt (hw.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out)))
    (i : Fin n) (v : Fin W) :
    EqvRes ctx
      (efIff (varAt (((hw.steps t).mv i).cols v).sum.out)
        (varAt ((cv.transEntries t).pairGrids i v).gmR.finalDot.sum.out))
      ((12 * W * W + 23 * W + 18) * cLtwStep) ((12 * W * W + 23 * W + 18) * cLtwSymM 41) :=
  let rMV := efCertMVCongr ctx cv hExtC t idxIH hIH i v
  let pg := (cv.transEntries t).pairGrids i v
  have hMat : ∀ u : Fin W, (∑ r : Fin W, cert.basis t.castSucc u r * A.layerWeight t i r v) =
      (∑ q' : Fin W, cert.transCoeffs t i u q' * cert.basis t.succ q' v) := fun u => by
    have h0 := congrFun (congrFun (hTrans i) u) v
    simpa only [matMul] using h0
  let rGrid := efZ2GridEq rMV.w.out gw0 gw1 pg.gmL pg.gmR (pg.extL.trans hExtC) (pg.extR.trans hExtC) hMat
  let hbG := efZ2GridEq_bounds rMV.w.out gw0 gw1 pg.gmL pg.gmR (pg.extL.trans hExtC) (pg.extR.trans hExtC) hMat
  let rTr := eqvTrans rGrid.out (rGrid.preserve rMV.w.hasTarget) rGrid.hasTarget
  let rAll := rMV.bind ((EqvRes.ofWP rGrid
    (le_trans hbG.1 (Nat.mul_le_mul_left _ cRuleStep_le_cLtw))
    (le_trans hbG.2 (Nat.mul_le_mul_left _ cRuleSym_le_cLtw))).bind rTr)
  rAll.widen
    (by
      have h1 : (3 * W + 3) * cLtwStep + (12 * W * W + 14 * W + 6 * W + 14) * cLtwStep + cLtwStep =
          (12 * W * W + 23 * W + 18) * cLtwStep := by ring
      omega)
    (by
      have h1 : (3 * W + 3) * cLtwSymM 41 + (12 * W * W + 14 * W + 6 * W + 14) * cLtwSymM 41 + cLtwSymM 41 =
          (12 * W * W + 23 * W + 18) * cLtwSymM 41 := by ring
      omega)

/-- Step and symbol cost per `(t, v, i)` commutator row alignment. -/
private def cCertCommRow (W : Nat) : Nat :=
  12 * W * W + 25 * W + 25

private lemma wireGrid_rowSum_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    {g : WireGrid C} → g.Valid c wZero → ∀ row ∈ g.rowSums, row.Valid c wZero
  | .nil _ _ _, _, _, hmem => by simp [WireGrid.rowSums] at hmem
  | .cons r _ _ _ rest, h, row, hmem => by
      simp only [WireGrid.rowSums, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact h.1
      · exact wireGrid_rowSum_valid h.2.2.2.2.2.2.2.2 row hrest

private lemma wireGrid_col_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    {g : WireGrid C} → g.Valid c wZero → ∀ (j : Nat) (hj : j < g.cols.length),
      (g.cols[j]'hj).Valid c wZero
  | .nil _ cols _, ⟨_, _, hcs, _, _⟩, j, hj => by
      dsimp only [WireGrid.cols] at hj ⊢
      rw [hcs j hj]; rfl
  | .cons _ _ cols _ rest, h, j, hj => by
      dsimp only [WireGrid.cols] at hj ⊢
      have hjC : j < C := by rw [← h.2.2.2.1]; exact hj
      obtain ⟨_, _, h3, oj, heq, hgo⟩ := h.2.2.2.2.2.1 j hjC
      rw [heq]
      exact ⟨rfl, hgo, wireGrid_col_valid h.2.2.2.2.2.2.2.2 j h3⟩

/- Derive `cg.grid.rowSums[i].out ↔ (hw.steps t.dots v).prods[i]` for fixed `(t, v, i)`. -/
private noncomputable def efCertCommRow {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (hTrans : ∀ i : Fin n,
      matMul (cert.basis t.castSucc) (A.layerWeight t i) = matMul (cert.transCoeffs t i) (cert.basis t.succ))
    (idxIH : Fin W → Nat)
    (hIH : ∀ r : Fin W, ctx.b.HasLine (idxIH r)
      (efIff (varAt (hw.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out)))
    (v : Fin W) (i : Fin n) :
    EqvRes ctx
      (efIff (varAt (((cv.transEntries t).commGrids v).cg.grid.rowSums[i.val]'(by
          have h0 := congrArg List.length ((cv.transEntries t).commGrids v).cg.gridRowElems
          rw [List.length_map, ((cv.transEntries t).commGrids v).cg.rowTermsLen] at h0; rw [h0]; exact i.isLt)).out)
        (varAt (((hw.steps t).dots v).prods[i.val]'(by
          rw [((hw.steps t).dots v).lenEq, finList_length]; exact i.isLt))))
      (cCertCommRow W * cLtwStep) (cCertCommRow W * cLtwSymM 41) :=
  let stepA := cv.alphaSteps t
  let stepH := hw.steps t
  let cgE := (cv.transEntries t).commGrids v
  let cg := cgE.cg
  let pg := (cv.transEntries t).pairGrids i v
  have hExtCg : CircExtends cg.cOut c := cgE.ext.trans hExtC
  have hExtA : CircExtends cv.cAlpha c := (cv.extMV.trans cv.extOut).trans hExtC
  have hExtH : CircExtends hw.cOut c := cv.ext.trans hExtC
  have hExtR : CircExtends pg.gmR.cOut c := pg.extR.trans hExtC
  have hiRow : i.val < cg.rowTerms.length := by rw [cg.rowTermsLen]; exact i.isLt
  have hiRS : i.val < cg.grid.rowSums.length := by
    have h0 := congrArg List.length cg.gridRowElems
    rw [List.length_map, cg.rowTermsLen] at h0
    exact Nat.lt_of_lt_of_eq i.isLt h0.symm
  let row := cg.grid.rowSums[i.val]'hiRS
  have hRowV : row.Valid c w0 := wireGrid_rowSum_valid (WireGrid.mono hExtCg cg.gridValid) row (List.getElem_mem hiRS)
  have hElemEq : row.elems = cg.rowTerms[i.val]'hiRow := by
    have h0 := congrArg (fun ls => ls.getD i.val []) cg.gridRowElems
    simpa [row, List.getD_eq_getElem?_getD, hiRS, hiRow] using h0
  have hRowLen : row.elems.length = W := by
    rw [hElemEq]; exact cg.rowTermsInnerLen _ (List.getElem_mem hiRow)
  have hDotLen : pg.gmR.finalDot.sum.elems.length = W := by
    rw [pg.gmR.finalDot.sumElems, pg.gmR.finalDot.lenEq, finList_length]
  have hLenEq : row.elems.length = pg.gmR.finalDot.sum.elems.length := by rw [hRowLen, hDotLen]
  let tgtSwap : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    if hj : j < row.elems.length then
      efIff (varAt (row.elems[j]'hj))
        (efAnd (varAt (pg.gmR.finalDot.sum.elems[j]'(by rw [← hLenEq]; exact hj))) (varAt (xWires i)))
    else efIff (varAt w0) (varAt w0)
  let mkSwap : ∀ (ctx' : WireCtx hyps oldDefs c) (j : Nat), EqvRes ctx' (tgtSwap j) cLtwStep (cLtwSymM 41) :=
    fun ctx' j => by
      dsimp only [tgtSwap]
      by_cases hj : j < row.elems.length
      · simp only [hj, ↓reduceDIte]
        have hjW : j < W := by rw [← hRowLen]; exact hj
        let q' : Fin W := ⟨j, hjW⟩
        let rt := cg.rowTerms[i.val]'hiRow
        have hjRT : j < rt.length := by dsimp only [rt]; rw [← hElemEq]; exact hj
        have hCellEq : row.elems[j]'hj = rt[j]'hjRT := by
          simp only [rt, List.getElem_of_eq hElemEq hj]
        have gCell : IsGateAt c (row.elems[j]'hj)
            (.and ((stepA.dots q').prods[i.val]'(by rw [(stepA.dots q').lenEq, finList_length]; exact i.isLt))
              (z2Wire w0 w1 (cert.basis t.succ q' v))) := by
          rw [hCellEq]
          exact (cg.rowTermsGate i q' hiRow hjRT).mono hExtCg
        have hiLhs : i.val < (stepA.dots q').prods.length := by
          rw [(stepA.dots q').lenEq, finList_length]; exact i.isLt
        have gLhs : IsGateAt c ((stepA.dots q').prods[i.val]'hiLhs)
            (.and (((stepA.mv i).cols q').sum.out) (xWires i)) := by
          have hg0 := ((stepA.dots q').gatesOk i.val hiLhs).mono hExtA
          have h1 : (finList fun i' => ((stepA.mv i').cols q').sum.out).getD i.val 0 =
              ((stepA.mv i).cols q').sum.out := by rw [finList_getD _ i.val i.isLt]
          have h2 : (finList xWires).getD i.val 0 = xWires i := by rw [finList_getD _ i.val i.isLt]
          rw [h1, h2] at hg0; exact hg0
        have hjRhs : j < pg.gmR.finalDot.prods.length := by
          rw [pg.gmR.finalDot.lenEq, finList_length]; exact hjW
        have hElemR : pg.gmR.finalDot.sum.elems[j]'(by rw [← hLenEq]; exact hj) =
            pg.gmR.finalDot.prods[j]'hjRhs := by
          simp only [List.getElem_of_eq pg.gmR.finalDot.sumElems (by rw [← hLenEq]; exact hj)]
        have gRhs : IsGateAt c (pg.gmR.finalDot.sum.elems[j]'(by rw [← hLenEq]; exact hj))
            (.and (((stepA.mv i).cols q').sum.out) (z2Wire w0 w1 (cert.basis t.succ q' v))) := by
          rw [hElemR]
          have hg0 := (pg.gmR.finalDot.gatesOk j hjRhs).mono hExtR
          have h1 : (finList fun r => (pg.mvR.cols r).sum.out).getD j 0 =
              ((stepA.mv i).cols q').sum.out := by
            rw [finList_getD _ j hjW]
            exact (cv.transEntries t).pairMVRColOut i v q'
          have h2 : (finList fun r => z2Wire w0 w1 (cert.basis t.succ r v)).getD j 0 =
              z2Wire w0 w1 (cert.basis t.succ q' v) := by
            rw [finList_getD _ j hjW]
          rw [h1, h2] at hg0; exact hg0
        let rSw := efWireAndSwap ctx' gCell gLhs gRhs
        let hbSw := efWireAndSwap_bounds ctx' gCell gLhs gRhs
        exact ⟨rSw, hbSw.1, hbSw.2⟩
      · simp only [hj, ↓reduceDIte]; exact eqvRefl ctx' w0
  let loopSw := wireIdxLoop ctx tgtSwap mkSwap row.elems.length
  have hIdxSw : ∀ (j : Nat) (hj : j < row.elems.length),
      loopSw.ctxOut.b.HasLine (loopSw.idxOut j)
        (efIff (varAt (row.elems[j]'hj))
          (efAnd (varAt (pg.gmR.finalDot.sum.elems[j]'(by rw [← hLenEq]; exact hj))) (varAt (xWires i)))) :=
    fun j hj => by
      have hl := loopSw.hasLine j hj
      dsimp only [tgtSwap] at hl
      simpa only [hj, ↓reduceDIte] using hl
  have hSumR : pg.gmR.finalDot.sum.Valid c w0 := WireSum.mono hExtR pg.gmR.finalDot.sumValid
  let rScale := efSumScaleRight loopSw.ctxOut gw0 (xWires i) hSumR hRowV hLenEq loopSw.idxOut hIdxSw
  let hbScale := efSumScaleRight_bounds loopSw.ctxOut gw0 (xWires i) hSumR hRowV hLenEq loopSw.idxOut hIdxSw
  let rRowEq := efCertRowEqStep rScale.out gw0 gw1 cv hExtC t hTrans
    (fun r => idxIH r)
    (fun r => rScale.preserve (loopSw.preserve (hIH r))) i v
  let rSymEq := eqvSymm rRowEq.w.out rRowEq.w.hasTarget
  have hiDot : i.val < (stepH.dots v).prods.length := by
    rw [(stepH.dots v).lenEq, finList_length]; exact i.isLt
  have gDot : IsGateAt c ((stepH.dots v).prods[i.val]'hiDot)
      (.and (((stepH.mv i).cols v).sum.out) (xWires i)) := by
    have hg0 := ((stepH.dots v).gatesOk i.val hiDot).mono hExtH
    have h1 : (finList fun i' => ((stepH.mv i').cols v).sum.out).getD i.val 0 =
        ((stepH.mv i).cols v).sum.out := by rw [finList_getD _ i.val i.isLt]
    have h2 : (finList xWires).getD i.val 0 = xWires i := by rw [finList_getD _ i.val i.isLt]
    rw [h1, h2] at hg0; exact hg0
  let rBr := efWireAndRightBridge rSymEq.w.out gDot
    (rSymEq.w.preserve (rRowEq.w.preserve rScale.hasTarget)) rSymEq.w.hasTarget
  { w :=
      { out := rBr.w.out
        idx := rBr.w.idx
        hasTarget := rBr.w.hasTarget
        preserve := fun h => rBr.w.preserve (rSymEq.w.preserve (rRowEq.w.preserve
          (rScale.preserve (loopSw.preserve h))))
        stepDelta := cCertCommRow W * cLtwStep
        symDelta := cCertCommRow W * cLtwSymM 41
        stepsBound := by
          have h1 : loopSw.ctxOut.b.steps.length ≤ ctx.b.steps.length + W * cLtwStep := by
            calc loopSw.ctxOut.b.steps.length ≤ ctx.b.steps.length + row.elems.length * cLtwStep :=
                  loopSw.stepsBound
              _ = ctx.b.steps.length + W * cLtwStep := by rw [hRowLen]
          have h2 := rScale.stepsBound
          have h3 : rScale.stepDelta ≤ (pg.gmR.finalDot.sum.elems.length + 1) * cRuleStep :=
            hbScale.1
          rw [hDotLen] at h3
          have h4 := rRowEq.w.stepsBound; have h5 := rRowEq.hs
          have h6 := rSymEq.w.stepsBound; have h7 := rSymEq.hs
          have h8 := rBr.w.stepsBound; have h9 := rBr.hs
          have hsc : (W + 1) * cRuleStep ≤ (W + 1) * cLtwStep :=
            Nat.mul_le_mul_left _ cRuleStep_le_cLtw
          dsimp only [cCertCommRow]
          have hid : W * cLtwStep + (W + 1) * cLtwStep +
              (12 * W * W + 23 * W + 18) * cLtwStep + cLtwStep + 5 * cLtwStep =
              (12 * W * W + 25 * W + 25) * cLtwStep := by ring
          omega
        symBound := by
          have h1 : efLinesSymbolSum loopSw.ctxOut.b.lines ≤
              efLinesSymbolSum ctx.b.lines + W * cLtwSymM 41 := by
            calc efLinesSymbolSum loopSw.ctxOut.b.lines
                ≤ efLinesSymbolSum ctx.b.lines + row.elems.length * cLtwSymM 41 := loopSw.symBound
              _ = efLinesSymbolSum ctx.b.lines + W * cLtwSymM 41 := by rw [hRowLen]
          have h2 := rScale.symBound
          have h3 : rScale.symDelta ≤ (pg.gmR.finalDot.sum.elems.length + 1) * cRuleSym :=
            hbScale.2
          rw [hDotLen] at h3
          have h4 := rRowEq.w.symBound; have h5 := rRowEq.hy
          have h6 := rSymEq.w.symBound; have h7 := rSymEq.hy
          have h8 := rBr.w.symBound; have h9 := rBr.hy
          have hwy : (W + 1) * cRuleSym ≤ (W + 1) * cLtwSymM 41 :=
            Nat.mul_le_mul_left _ cRuleSym_le_cLtw
          dsimp only [cCertCommRow]
          have hid : W * cLtwSymM 41 + (W + 1) * cLtwSymM 41 +
              (12 * W * W + 23 * W + 18) * cLtwSymM 41 + cLtwSymM 41 + 5 * cLtwSymM 41 =
              (12 * W * W + 25 * W + 25) * cLtwSymM 41 := by ring
          omega }
    hs := le_rfl
    hy := le_rfl }

/- Derive `cg.grid.cols[q'].out ↔ ((cv.mvBasis (t+1)).cols v).sum.elems[q']` for `(t, v, q')`. -/
private noncomputable def efCertCommCol {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (v q' : Fin W) :
    EqvRes ctx
      (efIff (varAt (((cv.transEntries t).commGrids v).cg.grid.cols[q'.val]'(by
          rw [((cv.transEntries t).commGrids v).cg.gridColsLen]; exact q'.isLt)).out)
        (varAt (((cv.mvBasis (t.val + 1) t.isLt).cols v).sum.elems[q'.val]'(by
          rw [((cv.mvBasis (t.val + 1) t.isLt).cols v).sumElems,
              ((cv.mvBasis (t.val + 1) t.isLt).cols v).lenEq, finList_length]; exact q'.isLt))))
      ((2 * n + 7) * cLtwStep) ((2 * n + 7) * cLtwSymM 41) :=
  let stepA := cv.alphaSteps t
  let cgE := (cv.transEntries t).commGrids v
  let cg := cgE.cg
  let mvNext := cv.mvBasis (t.val + 1) t.isLt
  have hExtCg : CircExtends cg.cOut c := cgE.ext.trans hExtC
  have hExtA : CircExtends cv.cAlpha c := (cv.extMV.trans cv.extOut).trans hExtC
  have hExtMVN : CircExtends mvNext.cOut c := (cv.mvBasisExt (t.val + 1) t.isLt).trans hExtC
  have hqCol : q'.val < cg.grid.cols.length := by rw [cg.gridColsLen]; exact q'.isLt
  let colSum := cg.grid.cols[q'.val]'hqCol
  have hColValid : colSum.Valid c w0 := wireGrid_col_valid (WireGrid.mono hExtCg cg.gridValid) q'.val hqCol
  have hColElems : colSum.elems = cg.rowTerms.map (fun r => r.getD q'.val w0) :=
    cg.gridColElems q'.val hqCol
  have hColLen : colSum.elems.length = n := by rw [hColElems, List.length_map, cg.rowTermsLen]
  let dotA := stepA.dots q'
  have hDotAValid : dotA.sum.Valid c w0 := WireSum.mono hExtA dotA.sumValid
  have hDotALen : dotA.sum.elems.length = n := by rw [dotA.sumElems, dotA.lenEq, finList_length]
  have hLenEq : colSum.elems.length = dotA.sum.elems.length := by rw [hColLen, hDotALen]
  let bWire := z2Wire w0 w1 (cert.basis t.succ q' v)
  let tgtUn : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    if hj : j < colSum.elems.length then
      efIff (varAt (colSum.elems[j]'hj))
        (efAnd (varAt (dotA.sum.elems[j]'(by rw [← hLenEq]; exact hj))) (varAt bWire))
    else efIff (varAt w0) (varAt w0)
  let mkUn : ∀ (ctx' : WireCtx hyps oldDefs c) (j : Nat), EqvRes ctx' (tgtUn j) cLtwStep (cLtwSymM 41) :=
    fun ctx' j => by
      dsimp only [tgtUn]
      by_cases hj : j < colSum.elems.length
      · simp only [hj, ↓reduceDIte]
        have hjN : j < n := by rw [← hColLen]; exact hj
        let ij : Fin n := ⟨j, hjN⟩
        have hjRT : j < cg.rowTerms.length := by rw [cg.rowTermsLen]; exact hjN
        let rt := cg.rowTerms[j]'hjRT
        have hqInner : q'.val < rt.length := by
          rw [cg.rowTermsInnerLen _ (List.getElem_mem hjRT)]; exact q'.isLt
        have hElemEq : colSum.elems[j]'hj = rt[q'.val]'hqInner := by
          let mapped := cg.rowTerms.map (fun r => r.getD q'.val w0)
          have h0 : colSum.elems[j]'hj = mapped[j]'(by dsimp only [mapped]; rw [← hColElems]; exact hj) := by
            simp only [mapped, List.getElem_of_eq hColElems hj]
          dsimp only [rt, mapped] at h0 ⊢
          rw [h0, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqInner,
            Option.getD_some]
        have hjDot : j < dotA.prods.length := by rw [dotA.lenEq, finList_length]; exact hjN
        have hDotEq : dotA.sum.elems[j]'(by rw [← hLenEq]; exact hj) = dotA.prods[j]'hjDot := by
          simp only [List.getElem_of_eq dotA.sumElems (by rw [← hLenEq]; exact hj)]
        have gCell : IsGateAt c (colSum.elems[j]'hj)
            (.and (dotA.sum.elems[j]'(by rw [← hLenEq]; exact hj)) bWire) := by
          rw [hElemEq, hDotEq]
          exact (cg.rowTermsGate ij q' hjRT hqInner).mono hExtCg
        let rU := efUnfoldGate ctx' gCell
        exact ⟨rU, (efUnfoldGate_deltas _ _).1 ▸ Nat.zero_le _,
          (efUnfoldGate_deltas _ _).2 ▸ Nat.zero_le _⟩
      · simp only [hj, ↓reduceDIte]; exact eqvRefl ctx' w0
  let loopUn := wireIdxLoop ctx tgtUn mkUn colSum.elems.length
  have hIdxUn : ∀ (j : Nat) (hj : j < colSum.elems.length),
      loopUn.ctxOut.b.HasLine (loopUn.idxOut j)
        (efIff (varAt (colSum.elems[j]'hj))
          (efAnd (varAt (dotA.sum.elems[j]'(by rw [← hLenEq]; exact hj))) (varAt bWire))) :=
    fun j hj => by
      have hl := loopUn.hasLine j hj
      dsimp only [tgtUn] at hl
      simpa only [hj, ↓reduceDIte] using hl
  let rScale := efSumScaleRight loopUn.ctxOut gw0 bWire hDotAValid hColValid hLenEq loopUn.idxOut hIdxUn
  let hbScale := efSumScaleRight_bounds loopUn.ctxOut gw0 bWire hDotAValid hColValid hLenEq loopUn.idxOut hIdxUn
  have hqProd : q'.val < (mvNext.cols v).prods.length := by
    rw [(mvNext.cols v).lenEq, finList_length]; exact q'.isLt
  have hqElemEq : (mvNext.cols v).sum.elems[q'.val]'(by
      rw [(mvNext.cols v).sumElems, (mvNext.cols v).lenEq, finList_length]; exact q'.isLt) =
      (mvNext.cols v).prods[q'.val]'hqProd := by
    simp only [List.getElem_of_eq (mvNext.cols v).sumElems _]
  have gNext : IsGateAt c ((mvNext.cols v).sum.elems[q'.val]'(by
      rw [(mvNext.cols v).sumElems, (mvNext.cols v).lenEq, finList_length]; exact q'.isLt))
      (.and dotA.sum.out bWire) := by
    rw [hqElemEq]
    have hg0 := ((mvNext.cols v).gatesOk q'.val hqProd).mono hExtMVN
    have h1 : (finList (cv.alphaWires (t.val + 1) t.isLt)).getD q'.val 0 = dotA.sum.out := by
      rw [finList_getD _ q'.val q'.isLt, stepA.sNextEq q']
    have h2 : (finList fun r => z2Wire w0 w1 (cert.basis ⟨t.val + 1, Nat.lt_succ_of_le t.isLt⟩ r v)).getD q'.val 0 =
        bWire := by
      rw [finList_getD _ q'.val q'.isLt]; dsimp only [bWire]; rfl
    rw [h1, h2] at hg0; exact hg0
  let rRefl := eqvRefl rScale.out dotA.sum.out
  let rBr := efWireAndRightBridge rRefl.w.out gNext
    (rRefl.w.preserve rScale.hasTarget) rRefl.w.hasTarget
  { w :=
      { out := rBr.w.out
        idx := rBr.w.idx
        hasTarget := rBr.w.hasTarget
        preserve := fun h => rBr.w.preserve (rRefl.w.preserve (rScale.preserve (loopUn.preserve h)))
        stepDelta := (2 * n + 7) * cLtwStep
        symDelta := (2 * n + 7) * cLtwSymM 41
        stepsBound := by
          have h1 : loopUn.ctxOut.b.steps.length ≤ ctx.b.steps.length + n * cLtwStep := by
            calc loopUn.ctxOut.b.steps.length ≤ ctx.b.steps.length + colSum.elems.length * cLtwStep :=
                  loopUn.stepsBound
              _ = ctx.b.steps.length + n * cLtwStep := by rw [hColLen]
          have h2 := rScale.stepsBound
          have h3 : rScale.stepDelta ≤ (dotA.sum.elems.length + 1) * cRuleStep := hbScale.1
          rw [hDotALen] at h3
          have h4 := rRefl.w.stepsBound; have h5 := rRefl.hs
          have h6 := rBr.w.stepsBound; have h7 := rBr.hs
          have hsc : (n + 1) * cRuleStep ≤ (n + 1) * cLtwStep :=
            Nat.mul_le_mul_left _ cRuleStep_le_cLtw
          have hid : n * cLtwStep + (n + 1) * cLtwStep + cLtwStep + 5 * cLtwStep =
              (2 * n + 7) * cLtwStep := by ring
          omega
        symBound := by
          have h1 : efLinesSymbolSum loopUn.ctxOut.b.lines ≤
              efLinesSymbolSum ctx.b.lines + n * cLtwSymM 41 := by
            calc efLinesSymbolSum loopUn.ctxOut.b.lines
                ≤ efLinesSymbolSum ctx.b.lines + colSum.elems.length * cLtwSymM 41 :=
                  loopUn.symBound
              _ = efLinesSymbolSum ctx.b.lines + n * cLtwSymM 41 := by rw [hColLen]
          have h2 := rScale.symBound
          have h3 : rScale.symDelta ≤ (dotA.sum.elems.length + 1) * cRuleSym := hbScale.2
          rw [hDotALen] at h3
          have h4 := rRefl.w.symBound; have h5 := rRefl.hy
          have h6 := rBr.w.symBound; have h7 := rBr.hy
          have hwy : (n + 1) * cRuleSym ≤ (n + 1) * cLtwSymM 41 :=
            Nat.mul_le_mul_left _ cRuleSym_le_cLtw
          have hid : n * cLtwSymM 41 + (n + 1) * cLtwSymM 41 + cLtwSymM 41 + 5 * cLtwSymM 41 =
              (2 * n + 7) * cLtwSymM 41 := by ring
          omega }
    hs := le_rfl
    hy := le_rfl }

/-- Helper collecting `m ≤ n` row equivalences `cg.grid.rowSums[i].out ↔ (stepH.dots v).prods[i]`. -/
private structure CertRowsEFRes {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (t : Fin d) (v : Fin W) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Nat → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasEq : ∀ (j : Nat) (hj : j < n), j < m →
    ctxOut.b.HasLine (idxOut j)
      (efIff (varAt (((cv.transEntries t).commGrids v).cg.grid.rowSums[j]'(by
          have h0 := congrArg List.length ((cv.transEntries t).commGrids v).cg.gridRowElems
          rw [List.length_map, ((cv.transEntries t).commGrids v).cg.rowTermsLen] at h0; rw [h0]; exact hj)).out)
        (varAt (((hw.steps t).dots v).prods[j]'(by
          rw [((hw.steps t).dots v).lenEq, finList_length]; exact hj))))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * (cCertCommRow W * cLtwStep)
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * (cCertCommRow W * cLtwSymM 41)

private noncomputable def efCertRowsLoopStep {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (hTrans : ∀ i : Fin n,
      matMul (cert.basis t.castSucc) (A.layerWeight t i) = matMul (cert.transCoeffs t i) (cert.basis t.succ))
    (idxIH : Fin W → Nat)
    (hIH : ∀ r : Fin W, ctx0.b.HasLine (idxIH r)
      (efIff (varAt (hw.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out)))
    (v : Fin W) (k : Nat) (hm : k + 1 ≤ n)
    (ih : CertRowsEFRes ctx0 cv t v k) : CertRowsEFRes ctx0 cv t v (k + 1) :=
  let ik : Fin n := ⟨k, hm⟩
  let r := efCertCommRow ih.ctxOut gw0 gw1 cv hExtC t hTrans idxIH
    (fun r' => ih.preserve (hIH r')) v ik
  { ctxOut := r.w.out
    idxOut := fun j => if j = k then r.w.idx else ih.idxOut j
    preserve := fun h => r.w.preserve (ih.preserve h)
    hasEq := fun j hj hjm => by
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; exact r.w.hasTarget
      · simp only [hjk, ↓reduceIte]; exact r.w.preserve (ih.hasEq j hj (by omega))
    stepsBound := by
      have h1 := ih.stepsBound; have h2 := r.w.stepsBound; have h3 := r.hs
      have hmul : (k + 1) * (cCertCommRow W * cLtwStep) = k * (cCertCommRow W * cLtwStep) +
          cCertCommRow W * cLtwStep := Nat.succ_mul k _
      omega
    symBound := by
      have h1 := ih.symBound; have h2 := r.w.symBound; have h3 := r.hy
      have hmul : (k + 1) * (cCertCommRow W * cLtwSymM 41) = k * (cCertCommRow W * cLtwSymM 41) +
          cCertCommRow W * cLtwSymM 41 := Nat.succ_mul k _
      omega }

private noncomputable def efCertRowsLoop {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (hTrans : ∀ i : Fin n,
      matMul (cert.basis t.castSucc) (A.layerWeight t i) = matMul (cert.transCoeffs t i) (cert.basis t.succ))
    (idxIH : Fin W → Nat)
    (hIH : ∀ r : Fin W, ctx0.b.HasLine (idxIH r)
      (efIff (varAt (hw.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out)))
    (v : Fin W) : (m : Nat) → m ≤ n → CertRowsEFRes ctx0 cv t v m
  | 0, _ =>
      { ctxOut := ctx0
        idxOut := fun _ => 0
        preserve := fun h => h
        hasEq := fun _ _ hj => by omega
        stepsBound := by simp
        symBound := by simp }
  | k + 1, hm =>
      efCertRowsLoopStep ctx0 gw0 gw1 cv hExtC t hTrans idxIH hIH v k hm
        (efCertRowsLoop ctx0 gw0 gw1 cv hExtC t hTrans idxIH hIH v k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Helper collecting `m ≤ W` column equivalences for `(t, v)`. -/
private structure CertColsEFRes {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (t : Fin d) (v : Fin W) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Nat → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasEq : ∀ (q' : Nat) (hq : q' < W), q' < m →
    ctxOut.b.HasLine (idxOut q')
      (efIff (varAt (((cv.transEntries t).commGrids v).cg.grid.cols[q']'(by
          rw [((cv.transEntries t).commGrids v).cg.gridColsLen]; exact hq)).out)
        (varAt (((cv.mvBasis (t.val + 1) t.isLt).cols v).sum.elems[q']'(by
          rw [((cv.mvBasis (t.val + 1) t.isLt).cols v).sumElems,
              ((cv.mvBasis (t.val + 1) t.isLt).cols v).lenEq, finList_length]; exact hq))))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * ((2 * n + 7) * cLtwStep)
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * ((2 * n + 7) * cLtwSymM 41)

private noncomputable def efCertColsLoopStep {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (v : Fin W) (k : Nat) (hm : k + 1 ≤ W)
    (ih : CertColsEFRes ctx0 cv t v k) : CertColsEFRes ctx0 cv t v (k + 1) :=
  let qk : Fin W := ⟨k, hm⟩
  let r := efCertCommCol ih.ctxOut gw0 cv hExtC t v qk
  { ctxOut := r.w.out
    idxOut := fun j => if j = k then r.w.idx else ih.idxOut j
    preserve := fun h => r.w.preserve (ih.preserve h)
    hasEq := fun j hj hjm => by
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; exact r.w.hasTarget
      · simp only [hjk, ↓reduceIte]; exact r.w.preserve (ih.hasEq j hj (by omega))
    stepsBound := by
      have h1 := ih.stepsBound; have h2 := r.w.stepsBound; have h3 := r.hs
      have hmul : (k + 1) * ((2 * n + 7) * cLtwStep) = k * ((2 * n + 7) * cLtwStep) +
          (2 * n + 7) * cLtwStep := Nat.succ_mul k _
      omega
    symBound := by
      have h1 := ih.symBound; have h2 := r.w.symBound; have h3 := r.hy
      have hmul : (k + 1) * ((2 * n + 7) * cLtwSymM 41) = k * ((2 * n + 7) * cLtwSymM 41) +
          (2 * n + 7) * cLtwSymM 41 := Nat.succ_mul k _
      omega }

private noncomputable def efCertColsLoop {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (v : Fin W) : (m : Nat) → m ≤ W → CertColsEFRes ctx0 cv t v m
  | 0, _ =>
      { ctxOut := ctx0
        idxOut := fun _ => 0
        preserve := fun h => h
        hasEq := fun _ _ hj => by omega
        stepsBound := by simp
        symBound := by simp }
  | k + 1, hm =>
      efCertColsLoopStep ctx0 gw0 cv hExtC t v k hm
        (efCertColsLoop ctx0 gw0 cv hExtC t v k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Per-`(t, v)` step/symbol budget for proving `s_{t+1}[v] ↔ (α_{t+1} · B_{t+1})[v]`. -/
private def cCertTransV (n W : Nat) : Nat :=
  n * cCertCommRow W + (n + 1) * (W + 3) + (n + 1) + W * (2 * n + 7) + (W + 1) + 4

/- Derive `hw.sWires (t+1) v ↔ ((cv.mvBasis (t+1)).cols v).sum.out` for `(t, v)`. -/
private noncomputable def efCertTransV {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (hTrans : ∀ i : Fin n,
      matMul (cert.basis t.castSucc) (A.layerWeight t i) = matMul (cert.transCoeffs t i) (cert.basis t.succ))
    (idxIH : Fin W → Nat)
    (hIH : ∀ r : Fin W, ctx.b.HasLine (idxIH r)
      (efIff (varAt (hw.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out)))
    (v : Fin W) :
    EqvRes ctx
      (efIff (varAt (hw.sWires (t.val + 1) t.isLt v))
        (varAt ((cv.mvBasis (t.val + 1) t.isLt).cols v).sum.out))
      (cCertTransV n W * cLtwStep) (cCertTransV n W * cLtwSymM 41) :=
  let stepH := hw.steps t
  let cgE := (cv.transEntries t).commGrids v
  let cg := cgE.cg
  let mvNext := cv.mvBasis (t.val + 1) t.isLt
  have hExtCg : CircExtends cg.cOut c := cgE.ext.trans hExtC
  have hExtH : CircExtends hw.cOut c := cv.ext.trans hExtC
  have hExtMVN : CircExtends mvNext.cOut c := (cv.mvBasisExt (t.val + 1) t.isLt).trans hExtC
  have hgv : cg.grid.Valid c w0 := WireGrid.mono hExtCg cg.gridValid
  have hRowSumV : cg.grid.toRowSum.Valid c w0 := WireGrid.toRowSum_valid hgv
  have hColTotV : cg.grid.colTot.Valid c w0 := ltwColTot_valid_of_valid hgv
  have hDotV : (stepH.dots v).sum.Valid c w0 := WireSum.mono hExtH (stepH.dots v).sumValid
  have hNextColV : (mvNext.cols v).sum.Valid c w0 := WireSum.mono hExtMVN (mvNext.cols v).sumValid
  have hRowLen : cg.grid.rowSums.length = n := by
    have h0 := congrArg List.length cg.gridRowElems
    simpa [cg.rowTermsLen] using h0
  have hDepth : cg.grid.depth = n := by
    have hgd : ∀ {C' : Nat} (g : WireGrid C'), g.depth = g.rowSums.length := by
      intro C' g; induction g <;> simp [WireGrid.depth, WireGrid.rowSums, *]
    rw [hgd cg.grid, hRowLen]
  have hRowToDotLen : cg.grid.toRowSum.elems.length = (stepH.dots v).sum.elems.length := by
    rw [WireGrid.toRowSum_elems, List.length_map, hRowLen, (stepH.dots v).sumElems,
      (stepH.dots v).lenEq, finList_length]
  have hColToNextLen : cg.grid.colTot.elems.length = (mvNext.cols v).sum.elems.length := by
    rw [ltwColTot_elems_of_valid hgv, List.length_map, cg.gridColsLen,
      (mvNext.cols v).sumElems, (mvNext.cols v).lenEq, finList_length]
  let rowsEF := efCertRowsLoop ctx gw0 gw1 cv hExtC t hTrans idxIH hIH v n le_rfl
  have hRowIdx : ∀ (j : Nat) (hj : j < cg.grid.toRowSum.elems.length),
      rowsEF.ctxOut.b.HasLine (rowsEF.idxOut j)
        (efIff (varAt (cg.grid.toRowSum.elems[j]'hj))
          (varAt ((stepH.dots v).sum.elems[j]'(by rw [← hRowToDotLen]; exact hj)))) :=
    fun j hj => by
      have hjN : j < n := by rw [WireGrid.toRowSum_elems, List.length_map, hRowLen] at hj; exact hj
      have hjRS : j < cg.grid.rowSums.length := by rw [hRowLen]; exact hjN
      have he1 : cg.grid.toRowSum.elems[j]'hj = (cg.grid.rowSums[j]'hjRS).out := by
        rw [List.getElem_of_eq (WireGrid.toRowSum_elems cg.grid) hj]; simp
      have hjP : j < (stepH.dots v).prods.length := by
        rw [(stepH.dots v).lenEq, finList_length]; exact hjN
      have he2 : (stepH.dots v).sum.elems[j]'(by rw [← hRowToDotLen]; exact hj) =
          (stepH.dots v).prods[j]'hjP := by
        simp only [List.getElem_of_eq (stepH.dots v).sumElems _]
      rw [he1, he2]
      exact rowsEF.hasEq j hjN hjN
  let rRowCong := efSumCongr rowsEF.ctxOut hRowSumV hDotV hRowToDotLen rowsEF.idxOut hRowIdx
  let hbRowCong := efSumCongr_bounds rowsEF.ctxOut hRowSumV hDotV hRowToDotLen rowsEF.idxOut hRowIdx
  let rComm := efWireGridComm rRowCong.out gw0 hgv
  let hbComm := efWireGridComm_bounds rRowCong.out gw0 hgv
  let colsEF := efCertColsLoop rComm.out gw0 cv hExtC t v W le_rfl
  have hColIdx : ∀ (j : Nat) (hj : j < cg.grid.colTot.elems.length),
      colsEF.ctxOut.b.HasLine (colsEF.idxOut j)
        (efIff (varAt (cg.grid.colTot.elems[j]'hj))
          (varAt ((mvNext.cols v).sum.elems[j]'(by rw [← hColToNextLen]; exact hj)))) :=
    fun j hj => by
      have hjW : j < W := by rw [ltwColTot_elems_of_valid hgv, List.length_map, cg.gridColsLen] at hj; exact hj
      have hjC : j < cg.grid.cols.length := by rw [cg.gridColsLen]; exact hjW
      have he1 : cg.grid.colTot.elems[j]'hj = (cg.grid.cols[j]'hjC).out := by
        rw [List.getElem_of_eq (ltwColTot_elems_of_valid hgv) hj]; simp
      rw [he1]
      exact colsEF.hasEq j hjW hjW
  let rColCong := efSumCongr colsEF.ctxOut hColTotV hNextColV hColToNextLen colsEF.idxOut hColIdx
  let hbColCong := efSumCongr_bounds colsEF.ctxOut hColTotV hNextColV hColToNextLen colsEF.idxOut hColIdx
  have hS_row : rColCong.out.b.HasLine rRowCong.idx
      (efIff (varAt cg.grid.toRowSum.out) (varAt (hw.sWires (t.val + 1) t.isLt v))) := by
    have h0 := rColCong.preserve (colsEF.preserve (rComm.preserve rRowCong.hasTarget))
    simpa only [stepH.sNextEq v] using h0
  have hToRowOut : cg.grid.toRowSum.out = cg.grid.rowTotOut := cg.grid.toRowSum_out
  let rSymRow := eqvSymm rColCong.out hS_row
  let rCommCast : rSymRow.w.out.b.HasLine rComm.idx
      (efIff (varAt cg.grid.toRowSum.out) (varAt cg.grid.colTot.out)) :=
    (congrArg (fun x => efIff (varAt x) (varAt cg.grid.colTot.out)) hToRowOut.symm) ▸
      rSymRow.w.preserve (rColCong.preserve (colsEF.preserve rComm.hasTarget))
  let rT1 := eqvTrans rSymRow.w.out rSymRow.w.hasTarget rCommCast
  let rT2 := eqvTrans rT1.w.out rT1.w.hasTarget
    (rT1.w.preserve (rSymRow.w.preserve rColCong.hasTarget))
  { w :=
      { out := rT2.w.out
        idx := rT2.w.idx
        hasTarget := rT2.w.hasTarget
        preserve := fun h => rT2.w.preserve (rT1.w.preserve (rSymRow.w.preserve
          (rColCong.preserve (colsEF.preserve (rComm.preserve (rRowCong.preserve (rowsEF.preserve h)))))))
        stepDelta := cCertTransV n W * cLtwStep
        symDelta := cCertTransV n W * cLtwSymM 41
        stepsBound := by
          have h1 := rowsEF.stepsBound
          have h2 := rRowCong.stepsBound
          have h2b : rRowCong.stepDelta ≤ (cg.grid.toRowSum.elems.length + 1) * cRuleStep := hbRowCong.1
          rw [WireGrid.toRowSum_elems, List.length_map, hRowLen] at h2b
          have h3 := rComm.stepsBound
          have h3b : rComm.stepDelta ≤ (cg.grid.depth + 1) * ((W + 3) * cRuleStep) := hbComm.1
          rw [hDepth] at h3b
          have h4 := colsEF.stepsBound
          have h5 := rColCong.stepsBound
          have h5b : rColCong.stepDelta ≤ (cg.grid.colTot.elems.length + 1) * cRuleStep := hbColCong.1
          rw [ltwColTot_elems_of_valid hgv, List.length_map, cg.gridColsLen] at h5b
          have h6 := rSymRow.w.stepsBound; have h6b := rSymRow.hs
          have h7 := rT1.w.stepsBound; have h7b := rT1.hs
          have h8 := rT2.w.stepsBound; have h8b := rT2.hs
          have ha : (n + 1) * cRuleStep ≤ (n + 1) * cLtwStep := Nat.mul_le_mul_left _ cRuleStep_le_cLtw
          have hb : (n + 1) * ((W + 3) * cRuleStep) ≤ (n + 1) * ((W + 3) * cLtwStep) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cRuleStep_le_cLtw)
          have hc : (W + 1) * cRuleStep ≤ (W + 1) * cLtwStep := Nat.mul_le_mul_left _ cRuleStep_le_cLtw
          have hmul : (n + 1) * ((W + 3) * cLtwStep) = (n + 1) * (W + 3) * cLtwStep := by ring
          dsimp only [cCertTransV]
          have hid : n * (cCertCommRow W * cLtwStep) + (n + 1) * cLtwStep +
              (n + 1) * (W + 3) * cLtwStep + W * ((2 * n + 7) * cLtwStep) +
              (W + 1) * cLtwStep + 3 * cLtwStep ≤
              (n * cCertCommRow W + (n + 1) * (W + 3) + (n + 1) + W * (2 * n + 7) + (W + 1) + 4) * cLtwStep := by
            have hd1 : n * (cCertCommRow W * cLtwStep) = (n * cCertCommRow W) * cLtwStep := by ring
            have hd2 : W * ((2 * n + 7) * cLtwStep) = (W * (2 * n + 7)) * cLtwStep := by ring
            rw [hd1, hd2]
            have hadd : (n * cCertCommRow W) * cLtwStep + (n + 1) * cLtwStep +
                (n + 1) * (W + 3) * cLtwStep + (W * (2 * n + 7)) * cLtwStep +
                (W + 1) * cLtwStep + 3 * cLtwStep =
                (n * cCertCommRow W + (n + 1) + (n + 1) * (W + 3) + W * (2 * n + 7) + (W + 1) + 3) * cLtwStep := by ring
            rw [hadd]
            exact Nat.mul_le_mul_right _ (by omega)
          have hmul1 :
              n * (cCertCommRow W * cLtwStep) = (n * cCertCommRow W) * cLtwStep := by
            rw [Nat.mul_assoc]
          have hmul2 :
              W * ((2 * n + 7) * cLtwStep) = (W * (2 * n + 7)) * cLtwStep := by
            rw [Nat.mul_assoc]
          have htot : (n * cCertCommRow W) * cLtwStep + (n + 1) * cLtwStep +
              ((n + 1) * (W + 3)) * cLtwStep + (W * (2 * n + 7)) * cLtwStep +
              (W + 1) * cLtwStep + 3 * cLtwStep + cLtwStep =
              (n * cCertCommRow W + (n + 1) * (W + 3) + (n + 1) +
                W * (2 * n + 7) + (W + 1) + 4) * cLtwStep := by ring
          omega
        symBound := by
          have h1 := rowsEF.symBound
          have h2 := rRowCong.symBound
          have h2b : rRowCong.symDelta ≤ (cg.grid.toRowSum.elems.length + 1) * cRuleSym := hbRowCong.2
          rw [WireGrid.toRowSum_elems, List.length_map, hRowLen] at h2b
          have h3 := rComm.symBound
          have h3b : rComm.symDelta ≤ (cg.grid.depth + 1) * ((W + 3) * cRuleSym) := hbComm.2
          rw [hDepth] at h3b
          have h4 := colsEF.symBound
          have h5 := rColCong.symBound
          have h5b : rColCong.symDelta ≤ (cg.grid.colTot.elems.length + 1) * cRuleSym := hbColCong.2
          rw [ltwColTot_elems_of_valid hgv, List.length_map, cg.gridColsLen] at h5b
          have h6 := rSymRow.w.symBound; have h6b := rSymRow.hy
          have h7 := rT1.w.symBound; have h7b := rT1.hy
          have h8 := rT2.w.symBound; have h8b := rT2.hy
          have ha : (n + 1) * cRuleSym ≤ (n + 1) * cLtwSymM 41 := Nat.mul_le_mul_left _ cRuleSym_le_cLtw
          have hb : (n + 1) * ((W + 3) * cRuleSym) ≤ (n + 1) * ((W + 3) * cLtwSymM 41) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cRuleSym_le_cLtw)
          have hc : (W + 1) * cRuleSym ≤ (W + 1) * cLtwSymM 41 := Nat.mul_le_mul_left _ cRuleSym_le_cLtw
          have hmul : (n + 1) * ((W + 3) * cLtwSymM 41) = (n + 1) * (W + 3) * cLtwSymM 41 := by ring
          dsimp only [cCertTransV]
          have hid : n * (cCertCommRow W * cLtwSymM 41) + (n + 1) * cLtwSymM 41 +
              (n + 1) * (W + 3) * cLtwSymM 41 + W * ((2 * n + 7) * cLtwSymM 41) +
              (W + 1) * cLtwSymM 41 + 3 * cLtwSymM 41 ≤
              (n * cCertCommRow W + (n + 1) * (W + 3) + (n + 1) + W * (2 * n + 7) + (W + 1) + 4) * cLtwSymM 41 := by
            have hd1 : n * (cCertCommRow W * cLtwSymM 41) = (n * cCertCommRow W) * cLtwSymM 41 := by ring
            have hd2 : W * ((2 * n + 7) * cLtwSymM 41) = (W * (2 * n + 7)) * cLtwSymM 41 := by ring
            rw [hd1, hd2]
            have hadd : (n * cCertCommRow W) * cLtwSymM 41 + (n + 1) * cLtwSymM 41 +
                (n + 1) * (W + 3) * cLtwSymM 41 + (W * (2 * n + 7)) * cLtwSymM 41 +
                (W + 1) * cLtwSymM 41 + 3 * cLtwSymM 41 =
                (n * cCertCommRow W + (n + 1) + (n + 1) * (W + 3) +
                  W * (2 * n + 7) + (W + 1) + 3) * cLtwSymM 41 := by ring
            rw [hadd]
            exact Nat.mul_le_mul_right _ (by omega)
          have hmul1 :
              n * (cCertCommRow W * cLtwSymM 41) = (n * cCertCommRow W) * cLtwSymM 41 := by
            rw [Nat.mul_assoc]
          have hmul2 :
              W * ((2 * n + 7) * cLtwSymM 41) = (W * (2 * n + 7)) * cLtwSymM 41 := by
            rw [Nat.mul_assoc]
          have htot : (n * cCertCommRow W) * cLtwSymM 41 + (n + 1) * cLtwSymM 41 +
              ((n + 1) * (W + 3)) * cLtwSymM 41 + (W * (2 * n + 7)) * cLtwSymM 41 +
              (W + 1) * cLtwSymM 41 + 3 * cLtwSymM 41 + cLtwSymM 41 =
              (n * cCertCommRow W + (n + 1) * (W + 3) + (n + 1) +
                W * (2 * n + 7) + (W + 1) + 4) * cLtwSymM 41 := by ring
          omega }
    hs := le_rfl
    hy := le_rfl }

/-- Loop building `s_t[v] ↔ (α_t · B_t)[v]` for all `v : Fin W` across `t = 0..m`. -/
private structure CertVecEFRes {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (t : Nat) (htd : t ≤ d) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Fin W → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasEq : ∀ v : Fin W, ctxOut.b.HasLine (idxOut v)
    (efIff (varAt (hw.sWires t htd v)) (varAt ((cv.mvBasis t htd).cols v).sum.out))
  stepsBound : ctxOut.b.steps.length ≤
    ctx.b.steps.length + (W * (2 * W + 3) + t * (W * cCertTransV n W)) * cLtwStep
  symBound : efLinesSymbolSum ctxOut.b.lines ≤
    efLinesSymbolSum ctx.b.lines + (W * (2 * W + 3) + t * (W * cCertTransV n W)) * cLtwSymM 41

private structure CertBaseLoopRes {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Fin W → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasEq : ∀ v : Fin W, v.val < m → ctxOut.b.HasLine (idxOut v)
    (efIff (varAt (hw.sWires 0 (Nat.zero_le d) v))
      (varAt ((cv.mvBasis 0 (Nat.zero_le d)).cols v).sum.out))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * ((2 * W + 3) * cLtwStep)
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * ((2 * W + 3) * cLtwSymM 41)

private noncomputable def efCertBaseLoopStep {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c)
    (hStart : vecMatMul cert.startCoeffs (cert.basis 0) = A.startVec)
    (k : Nat) (hm : k + 1 ≤ W) (ih : CertBaseLoopRes ctx0 cv k) : CertBaseLoopRes ctx0 cv (k + 1) :=
  let vk : Fin W := ⟨k, hm⟩
  let r := efCertBase ih.ctxOut gw0 gw1 cv hExtC hStart vk
  { ctxOut := r.w.out
    idxOut := fun v => if v = vk then r.w.idx else ih.idxOut v
    preserve := fun h => r.w.preserve (ih.preserve h)
    hasEq := fun v hv => by
      by_cases hvk : v = vk
      · subst hvk; simp only [↓reduceIte]; exact r.w.hasTarget
      · simp only [hvk, ↓reduceIte]
        have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
        exact r.w.preserve (ih.hasEq v (by omega))
    stepsBound := by
      have h1 := ih.stepsBound; have h2 := r.w.stepsBound; have h3 := r.hs
      have hmul : (k + 1) * ((2 * W + 3) * cLtwStep) = k * ((2 * W + 3) * cLtwStep) +
          (2 * W + 3) * cLtwStep := Nat.succ_mul k _
      omega
    symBound := by
      have h1 := ih.symBound; have h2 := r.w.symBound; have h3 := r.hy
      have hmul : (k + 1) * ((2 * W + 3) * cLtwSymM 41) = k * ((2 * W + 3) * cLtwSymM 41) +
          (2 * W + 3) * cLtwSymM 41 := Nat.succ_mul k _
      omega }

private noncomputable def efCertBaseLoop {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c)
    (hStart : vecMatMul cert.startCoeffs (cert.basis 0) = A.startVec) :
    (m : Nat) → m ≤ W → CertBaseLoopRes ctx0 cv m
  | 0, _ =>
      { ctxOut := ctx0, idxOut := fun _ => 0, preserve := fun h => h
        hasEq := fun _ hv => by omega, stepsBound := by simp, symBound := by simp }
  | k + 1, hm => efCertBaseLoopStep ctx0 gw0 gw1 cv hExtC hStart k hm
      (efCertBaseLoop ctx0 gw0 gw1 cv hExtC hStart k (Nat.le_of_succ_le hm))
termination_by m _ => m

private structure CertNextLoopRes {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (t : Fin d) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Fin W → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasEq : ∀ v : Fin W, v.val < m → ctxOut.b.HasLine (idxOut v)
    (efIff (varAt (hw.sWires (t.val + 1) t.isLt v))
      (varAt ((cv.mvBasis (t.val + 1) t.isLt).cols v).sum.out))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * (cCertTransV n W * cLtwStep)
  symBound : efLinesSymbolSum ctxOut.b.lines ≤
    efLinesSymbolSum ctx.b.lines + m * (cCertTransV n W * cLtwSymM 41)

private noncomputable def efCertNextLoopStep {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (hTrans : ∀ i : Fin n,
      matMul (cert.basis t.castSucc) (A.layerWeight t i) = matMul (cert.transCoeffs t i) (cert.basis t.succ))
    (idxIH : Fin W → Nat)
    (hIH : ∀ r : Fin W, ctx0.b.HasLine (idxIH r)
      (efIff (varAt (hw.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out)))
    (k : Nat) (hm : k + 1 ≤ W) (ih : CertNextLoopRes ctx0 cv t k) :
    CertNextLoopRes ctx0 cv t (k + 1) :=
  let vk : Fin W := ⟨k, hm⟩
  let r := efCertTransV ih.ctxOut gw0 gw1 cv hExtC t hTrans idxIH
    (fun r' => ih.preserve (hIH r')) vk
  { ctxOut := r.w.out
    idxOut := fun v => if v = vk then r.w.idx else ih.idxOut v
    preserve := fun h => r.w.preserve (ih.preserve h)
    hasEq := fun v hv => by
      by_cases hvk : v = vk
      · subst hvk; simp only [↓reduceIte]; exact r.w.hasTarget
      · simp only [hvk, ↓reduceIte]
        have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
        exact r.w.preserve (ih.hasEq v (by omega))
    stepsBound := by
      have h1 := ih.stepsBound; have h2 := r.w.stepsBound; have h3 := r.hs
      have hmul : (k + 1) * (cCertTransV n W * cLtwStep) = k * (cCertTransV n W * cLtwStep) +
          cCertTransV n W * cLtwStep := Nat.succ_mul k _
      omega
    symBound := by
      have h1 := ih.symBound; have h2 := r.w.symBound; have h3 := r.hy
      have hmul : (k + 1) * (cCertTransV n W * cLtwSymM 41) = k * (cCertTransV n W * cLtwSymM 41) +
          cCertTransV n W * cLtwSymM 41 := Nat.succ_mul k _
      omega }

private noncomputable def efCertNextLoop {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c) (t : Fin d)
    (hTrans : ∀ i : Fin n,
      matMul (cert.basis t.castSucc) (A.layerWeight t i) = matMul (cert.transCoeffs t i) (cert.basis t.succ))
    (idxIH : Fin W → Nat)
    (hIH : ∀ r : Fin W, ctx0.b.HasLine (idxIH r)
      (efIff (varAt (hw.sWires t.val (Nat.le_of_lt t.isLt) r))
        (varAt ((cv.mvBasis t.val (Nat.le_of_lt t.isLt)).cols r).sum.out))) :
    (m : Nat) → m ≤ W → CertNextLoopRes ctx0 cv t m
  | 0, _ =>
      { ctxOut := ctx0, idxOut := fun _ => 0, preserve := fun h => h
        hasEq := fun _ hv => by omega, stepsBound := by simp, symBound := by simp }
  | k + 1, hm => efCertNextLoopStep ctx0 gw0 gw1 cv hExtC t hTrans idxIH hIH k hm
      (efCertNextLoop ctx0 gw0 gw1 cv hExtC t hTrans idxIH hIH k (Nat.le_of_succ_le hm))
termination_by m _ => m

private noncomputable def efCertLayerLoopStep {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c)
    (hValid : cert.Valid) (k : Nat) (hkd : k + 1 ≤ d)
    (ih : CertVecEFRes ctx0 cv k (Nat.le_of_lt hkd)) : CertVecEFRes ctx0 cv (k + 1) hkd :=
  let tk : Fin d := ⟨k, hkd⟩
  let loop := efCertNextLoop ih.ctxOut gw0 gw1 cv hExtC tk (hValid.2.1 tk) ih.idxOut ih.hasEq W le_rfl
  { ctxOut := loop.ctxOut
    idxOut := loop.idxOut
    preserve := fun h => loop.preserve (ih.preserve h)
    hasEq := fun v => loop.hasEq v v.isLt
    stepsBound := by
      have h1 := ih.stepsBound; have h2 := loop.stepsBound
      have hmul : (W * (2 * W + 3) + (k + 1) * (W * cCertTransV n W)) * cLtwStep =
          (W * (2 * W + 3) + k * (W * cCertTransV n W)) * cLtwStep + W * (cCertTransV n W * cLtwStep) := by
        ring
      rw [hmul]; omega
    symBound := by
      have h1 := ih.symBound; have h2 := loop.symBound
      have hmul : (W * (2 * W + 3) + (k + 1) * (W * cCertTransV n W)) * cLtwSymM 41 =
          (W * (2 * W + 3) + k * (W * cCertTransV n W)) * cLtwSymM 41 + W * (cCertTransV n W * cLtwSymM 41) := by
        ring
      rw [hmul]; omega }

private noncomputable def efCertLayerLoop {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx0 : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c)
    (hValid : cert.Valid) : (t : Nat) → (htd : t ≤ d) → CertVecEFRes ctx0 cv t htd
  | 0, _ =>
      let b0 := efCertBaseLoop ctx0 gw0 gw1 cv hExtC hValid.1 W le_rfl
      { ctxOut := b0.ctxOut, idxOut := b0.idxOut, preserve := b0.preserve,
        hasEq := fun v => b0.hasEq v v.isLt,
        stepsBound := by simpa [Nat.zero_mul, Nat.add_zero, Nat.mul_assoc] using b0.stepsBound,
        symBound := by simpa [Nat.zero_mul, Nat.add_zero, Nat.mul_assoc] using b0.symBound }
  | k + 1, hkd =>
      efCertLayerLoopStep ctx0 gw0 gw1 cv hExtC hValid k hkd
        (efCertLayerLoop ctx0 gw0 gw1 cv hExtC hValid k (Nat.le_of_succ_le hkd))
termination_by t _ => t

/-- Uniform step/symbol bound multiplier for `efVerifyHomogNCABPZero`. -/
def cVerifyHomogNCABP (n d W : Nat) : Nat :=
  W * (2 * W + 3) + d * (W * cCertTransV n W) + (6 * W * W + 13 * W + 10)

/-- Verify `hw.outWire ↔ varAt w0` in `EF` from a valid `RazShpilkaZeroCert A`. -/
noncomputable def efVerifyHomogNCABPZero {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c)
    (hValid : cert.Valid) :
    WirePushed ctx (efIff (varAt hw.outWire) (varAt w0)) :=
  let loopD := efCertLayerLoop ctx gw0 gw1 cv hExtC hValid d le_rfl
  let tgtY : Nat → FregeFormula (n + (ext0 + c.gates.length)) := fun j =>
    efIff (varAt ((finList fun r => z2Wire w0 w1 (A.acceptVec r)).getD j 0))
      (varAt ((finList fun r => z2Wire w0 w1 (A.acceptVec r)).getD j 0))
  let loopY := wireIdxLoop loopD.ctxOut tgtY (fun ctx' j => eqvRefl ctx' _) W
  have hExtH : CircExtends hw.cOut c := cv.ext.trans hExtC
  have hExtEnd : CircExtends cv.gmEnd.cOut c := cv.extEnd.trans hExtC
  let d1 : DotVecRes c w0 (finList (hw.sWires d le_rfl))
      (finList fun v => z2Wire w0 w1 (A.acceptVec v)) :=
    (hw.accDot.mono hExtH).toRes
  let d2 : DotVecRes c w0 (finList fun v => (cv.mvEnd.cols v).sum.out)
      (finList fun v => z2Wire w0 w1 (A.acceptVec v)) :=
    (cv.gmEnd.finalDot.mono hExtEnd).toRes
  have hLen : (finList (hw.sWires d le_rfl)).length =
      (finList fun v => (cv.mvEnd.cols v).sum.out).length := by simp
  let ix : Nat → Nat := fun j => if hj : j < W then loopD.idxOut ⟨j, hj⟩ else 0
  have hxEq : ∀ j < (finList (hw.sWires d le_rfl)).length,
      loopY.ctxOut.b.HasLine (ix j)
        (efIff (varAt ((finList (hw.sWires d le_rfl)).getD j 0))
          (varAt ((finList fun v => (cv.mvEnd.cols v).sum.out).getD j 0))) := fun j hj => by
    rw [finList_length] at hj
    dsimp only [ix]; simp only [hj, ↓reduceDIte]
    rw [finList_getD _ j hj, finList_getD _ j hj]
    have hEqOut : (cv.mvEnd.cols ⟨j, hj⟩).sum.out =
        ((cv.mvBasis d le_rfl).cols ⟨j, hj⟩).sum.out :=
      cv.mvEndColOut ⟨j, hj⟩
    simpa [← hEqOut] using loopY.preserve (loopD.hasEq ⟨j, hj⟩)
  have hyEq : ∀ j < (finList (hw.sWires d le_rfl)).length,
      loopY.ctxOut.b.HasLine (loopY.idxOut j)
        (efIff (varAt ((finList fun v => z2Wire w0 w1 (A.acceptVec v)).getD j 0))
          (varAt ((finList fun v => z2Wire w0 w1 (A.acceptVec v)).getD j 0))) := fun j hj => by
    rw [finList_length] at hj
    exact loopY.hasLine j hj
  let rDot := efDotVecCongr loopY.ctxOut d1 d2 hLen ix loopY.idxOut hxEq hyEq
    (CircExtends.refl _) (CircExtends.refl _)
  let hbDot := efDotVecCongr_bounds loopY.ctxOut d1 d2 hLen ix loopY.idxOut hxEq hyEq
    (CircExtends.refl _) (CircExtends.refl _)
  have hZero : ∀ r : Fin W, (∑ u : Fin W, cert.basis (Fin.last d) r u * A.acceptVec u) = 0 := fun r => by
    have h0 := congrFun hValid.2.2 r
    simpa only [matVecMul, Pi.zero_apply] using h0
  let rZ := efZ2GridZero rDot.out gw0 gw1 cv.gmEnd hExtEnd hZero
  let hbZ := efZ2GridZero_bounds rDot.out gw0 gw1 cv.gmEnd hExtEnd hZero
  let rTr := eqvTrans rZ.out (rZ.preserve rDot.hasTarget) rZ.hasTarget
  { out := rTr.w.out
    idx := rTr.w.idx
    hasTarget := rTr.w.hasTarget
    preserve := fun h => rTr.w.preserve (rZ.preserve (rDot.preserve (loopY.preserve (loopD.preserve h))))
    stepDelta := cVerifyHomogNCABP n d W * cLtwStep
    symDelta := cVerifyHomogNCABP n d W * cLtwSymM 41
    stepsBound := by
      have h1 := loopD.stepsBound
      have h2 := loopY.stepsBound
      have h3 := rDot.stepsBound
      have h3b : rDot.stepDelta ≤ (2 * (finList (hw.sWires d le_rfl)).length + 1) * cRuleStep := hbDot.1
      rw [finList_length] at h3b
      have h4 := rZ.stepsBound
      have h4b : rZ.stepDelta ≤ (6 * W * W + 7 * W + 3 * W + 7) * cRuleStep := hbZ.1
      have h5 := rTr.w.stepsBound; have h5b := rTr.hs
      have hsc1 : (2 * W + 1) * cRuleStep ≤ (2 * W + 1) * cLtwStep := Nat.mul_le_mul_left _ cRuleStep_le_cLtw
      have hsc2 : (6 * W * W + 7 * W + 3 * W + 7) * cRuleStep ≤ (6 * W * W + 10 * W + 7) * cLtwStep := by
        calc (6 * W * W + 7 * W + 3 * W + 7) * cRuleStep = (6 * W * W + 10 * W + 7) * cRuleStep := by ring
          _ ≤ (6 * W * W + 10 * W + 7) * cLtwStep := Nat.mul_le_mul_left _ cRuleStep_le_cLtw
      dsimp only [cVerifyHomogNCABP]
      have hid : (W * (2 * W + 3) + d * (W * cCertTransV n W)) * cLtwStep + W * cLtwStep +
          (2 * W + 1) * cLtwStep + (6 * W * W + 10 * W + 7) * cLtwStep + cLtwStep ≤
          (W * (2 * W + 3) + d * (W * cCertTransV n W) + (6 * W * W + 13 * W + 10)) * cLtwStep := by
        have hsum : (W * (2 * W + 3) + d * (W * cCertTransV n W)) * cLtwStep + W * cLtwStep +
            (2 * W + 1) * cLtwStep + (6 * W * W + 10 * W + 7) * cLtwStep + cLtwStep =
            (W * (2 * W + 3) + d * (W * cCertTransV n W) + (6 * W * W + 13 * W + 9)) * cLtwStep := by ring
        rw [hsum]; exact Nat.mul_le_mul_right _ (by omega)
      have htot : (W * (2 * W + 3) + d * (W * cCertTransV n W)) * cLtwStep +
          W * cLtwStep + (2 * W + 1) * cLtwStep + (6 * W * W + 10 * W + 7) * cLtwStep +
          cLtwStep + cLtwStep =
          (W * (2 * W + 3) + d * (W * cCertTransV n W) +
            (6 * W * W + 13 * W + 10)) * cLtwStep := by ring
      omega
    symBound := by
      have h1 := loopD.symBound
      have h2 := loopY.symBound
      have h3 := rDot.symBound
      have h3b : rDot.symDelta ≤ (2 * (finList (hw.sWires d le_rfl)).length + 1) * cRuleSym := hbDot.2
      rw [finList_length] at h3b
      have h4 := rZ.symBound
      have h4b : rZ.symDelta ≤ (6 * W * W + 7 * W + 3 * W + 7) * cRuleSym := hbZ.2
      have h5 := rTr.w.symBound; have h5b := rTr.hy
      have hsc1 : (2 * W + 1) * cRuleSym ≤ (2 * W + 1) * cLtwSymM 41 := Nat.mul_le_mul_left _ cRuleSym_le_cLtw
      have hsc2 : (6 * W * W + 7 * W + 3 * W + 7) * cRuleSym ≤ (6 * W * W + 10 * W + 7) * cLtwSymM 41 := by
        calc (6 * W * W + 7 * W + 3 * W + 7) * cRuleSym = (6 * W * W + 10 * W + 7) * cRuleSym := by ring
          _ ≤ (6 * W * W + 10 * W + 7) * cLtwSymM 41 := Nat.mul_le_mul_left _ cRuleSym_le_cLtw
      dsimp only [cVerifyHomogNCABP]
      have hid : (W * (2 * W + 3) + d * (W * cCertTransV n W)) * cLtwSymM 41 + W * cLtwSymM 41 +
          (2 * W + 1) * cLtwSymM 41 + (6 * W * W + 10 * W + 7) * cLtwSymM 41 + cLtwSymM 41 ≤
          (W * (2 * W + 3) + d * (W * cCertTransV n W) + (6 * W * W + 13 * W + 10)) * cLtwSymM 41 := by
        have hsum : (W * (2 * W + 3) + d * (W * cCertTransV n W)) * cLtwSymM 41 + W * cLtwSymM 41 +
            (2 * W + 1) * cLtwSymM 41 + (6 * W * W + 10 * W + 7) * cLtwSymM 41 + cLtwSymM 41 =
            (W * (2 * W + 3) + d * (W * cCertTransV n W) + (6 * W * W + 13 * W + 9)) * cLtwSymM 41 := by ring
        rw [hsum]; exact Nat.mul_le_mul_right _ (by omega)
      have htot : (W * (2 * W + 3) + d * (W * cCertTransV n W)) * cLtwSymM 41 +
          W * cLtwSymM 41 + (2 * W + 1) * cLtwSymM 41 + (6 * W * W + 10 * W + 7) * cLtwSymM 41 +
          cLtwSymM 41 + cLtwSymM 41 =
          (W * (2 * W + 3) + d * (W * cCertTransV n W) +
            (6 * W * W + 13 * W + 10)) * cLtwSymM 41 := by ring
      omega }

/-- Step and symbol bounds for `efVerifyHomogNCABPZero`. -/
theorem efVerifyHomogNCABPZero_bounds {n d W ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder (n + ext0)} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (ctx : WireCtx hyps oldDefs c) (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) (hExtC : CircExtends cv.cOut c)
    (hValid : cert.Valid) :
    (efVerifyHomogNCABPZero ctx gw0 gw1 cv hExtC hValid).stepDelta ≤
        cVerifyHomogNCABP n d W * cLtwStep ∧
      (efVerifyHomogNCABPZero ctx gw0 gw1 cv hExtC hValid).symDelta ≤
        cVerifyHomogNCABP n d W * cLtwSymM 41 :=
  ⟨le_rfl, le_rfl⟩

/-- Monotonicity of `cVerifyHomogNCABP` in the depth parameter `d`. -/
theorem cVerifyHomogNCABP_mono_d {n d₁ d₂ W : Nat} (hd : d₁ ≤ d₂) :
    cVerifyHomogNCABP n d₁ W ≤ cVerifyHomogNCABP n d₂ W := by
  dsimp only [cVerifyHomogNCABP]
  have hm : d₁ * (W * cCertTransV n W) ≤ d₂ * (W * cCertTransV n W) :=
    Nat.mul_le_mul_right _ hd
  omega

/-- Cubic-in-width polynomial upper bound on `cVerifyHomogNCABP n d W`. -/
theorem cVerifyHomogNCABP_poly_le (n d W : Nat) :
    cVerifyHomogNCABP n d W ≤ 100 * (n + 1) * (d + 1) * (W + 1) ^ 3 := by
  dsimp only [cVerifyHomogNCABP, cCertTransV, cCertCommRow]
  have hW2 : (W + 1) ^ 2 = W * W + 2 * W + 1 := by ring
  have hW3 : (W + 1) ^ 3 = W * W * W + 3 * W * W + 3 * W + 1 := by ring
  have h1a : W * (2 * W + 3) + (6 * W * W + 13 * W + 10) ≤ 10 * (W + 1) ^ 3 := by
    rw [hW3]; nlinarith
  have hnd : 1 ≤ (n + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos d)
  have h1b : W * (2 * W + 3) + (6 * W * W + 13 * W + 10) ≤
      10 * (n + 1) * (d + 1) * (W + 1) ^ 3 := by
    calc W * (2 * W + 3) + (6 * W * W + 13 * W + 10)
        ≤ 10 * (W + 1) ^ 3 := h1a
      _ = 10 * (W + 1) ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ 10 * (W + 1) ^ 3 * ((n + 1) * (d + 1)) := Nat.mul_le_mul_left _ hnd
      _ = 10 * (n + 1) * (d + 1) * (W + 1) ^ 3 := by ring
  have ha : 12 * W * W + 25 * W + 25 ≤ 25 * (W + 1) ^ 2 := by rw [hW2]; nlinarith
  have han : n * (12 * W * W + 25 * W + 25) ≤ 25 * (n + 1) * (W + 1) ^ 2 := by
    calc n * (12 * W * W + 25 * W + 25)
        ≤ (n + 1) * (25 * (W + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ n) ha
      _ = 25 * (n + 1) * (W + 1) ^ 2 := by ring
  have hb : (n + 1) * (W + 3) + (n + 1) + W * (2 * n + 7) + (W + 1) + 4 ≤
      15 * (n + 1) * (W + 1) ^ 2 := by rw [hW2]; nlinarith
  have hc : n * (12 * W * W + 25 * W + 25) + (n + 1) * (W + 3) + (n + 1) +
      W * (2 * n + 7) + (W + 1) + 4 ≤ 40 * (n + 1) * (W + 1) ^ 2 := by linarith
  have hd0 : W * (n * (12 * W * W + 25 * W + 25) + (n + 1) * (W + 3) + (n + 1) +
      W * (2 * n + 7) + (W + 1) + 4) ≤ 40 * (n + 1) * (W + 1) ^ 3 := by
    calc W * (n * (12 * W * W + 25 * W + 25) + (n + 1) * (W + 3) + (n + 1) +
          W * (2 * n + 7) + (W + 1) + 4)
        ≤ (W + 1) * (40 * (n + 1) * (W + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ W) hc
      _ = 40 * (n + 1) * (W + 1) ^ 3 := by ring
  have h2 : d * (W * (n * (12 * W * W + 25 * W + 25) + (n + 1) * (W + 3) + (n + 1) +
      W * (2 * n + 7) + (W + 1) + 4)) ≤ 40 * (n + 1) * (d + 1) * (W + 1) ^ 3 := by
    calc d * (W * (n * (12 * W * W + 25 * W + 25) + (n + 1) * (W + 3) + (n + 1) +
          W * (2 * n + 7) + (W + 1) + 4))
        ≤ (d + 1) * (40 * (n + 1) * (W + 1) ^ 3) := Nat.mul_le_mul (Nat.le_succ d) hd0
      _ = 40 * (n + 1) * (d + 1) * (W + 1) ^ 3 := by ring
  linarith

/-- Cubic-in-width polynomial gate bound for `CircCertVerifyRes`. -/
theorem circCertVerify_gates_poly_le {N₀ n d W : Nat}
    {A : HomogNCABP (ZMod 2) n d W} {cert : RazShpilkaZeroCert A}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    {hw : HomogABPWitness A cInit w0 w1 xWires}
    (cv : CircCertVerifyRes A cert hw) :
    cv.cOut.gates.length ≤ hw.cOut.gates.length + 50 * (n + 1) * (d + 1) * (W + 1) ^ 3 := by
  have hg := cv.gatesBound
  dsimp only [certTransLayerGates] at hg
  have hW2 : (W + 1) ^ 2 = W * W + 2 * W + 1 := by ring
  have hW3 : (W + 1) ^ 3 = W * W * W + 3 * W * W + 3 * W + 1 := by ring
  have hinner : 2 * (W * (4 * W + 5) + 3 * W + 2) ≤ 18 * (W + 1) ^ 2 := by rw [hW2]; nlinarith
  have h1a : W * (2 * (W * (4 * W + 5) + 3 * W + 2)) ≤ 18 * (W + 1) ^ 3 := by
    calc W * (2 * (W * (4 * W + 5) + 3 * W + 2))
        ≤ (W + 1) * (18 * (W + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ W) hinner
      _ = 18 * (W + 1) ^ 3 := by ring
  have h1b : n * (W * (2 * (W * (4 * W + 5) + 3 * W + 2))) ≤ 18 * (n + 1) * (W + 1) ^ 3 := by
    calc n * (W * (2 * (W * (4 * W + 5) + 3 * W + 2)))
        ≤ (n + 1) * (18 * (W + 1) ^ 3) := Nat.mul_le_mul (Nat.le_succ n) h1a
      _ = 18 * (n + 1) * (W + 1) ^ 3 := by ring
  have h1c : W * (n * W + (n + 1) * (3 * W + 1)) ≤ 4 * (n + 1) * (W + 1) ^ 3 := by
    have hnW : n * W + (n + 1) * (3 * W + 1) ≤ 4 * (n + 1) * (W + 1) ^ 2 := by rw [hW2]; nlinarith
    calc W * (n * W + (n + 1) * (3 * W + 1))
        ≤ (W + 1) * (4 * (n + 1) * (W + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ W) hnW
      _ = 4 * (n + 1) * (W + 1) ^ 3 := by ring
  have h2a : W * (3 * W + 1) ≤ 4 * (W + 1) ^ 3 := by rw [hW3]; nlinarith
  have h2b : n * (W * (3 * W + 1)) ≤ 4 * (n + 1) * (W + 1) ^ 3 := by
    calc n * (W * (3 * W + 1))
        ≤ (n + 1) * (4 * (W + 1) ^ 3) := Nat.mul_le_mul (Nat.le_succ n) h2a
      _ = 4 * (n + 1) * (W + 1) ^ 3 := by ring
  have h2c : W * (3 * n + 1) ≤ 3 * (n + 1) * (W + 1) ^ 3 := by
    calc W * (3 * n + 1)
        ≤ (W + 1) * (3 * (n + 1)) := Nat.mul_le_mul (Nat.le_succ W) (by omega)
      _ = 3 * (n + 1) * (W + 1) := by ring
      _ ≤ 3 * (n + 1) * (W + 1) ^ 3 :=
          Nat.mul_le_mul_left _ (by rw [hW3]; nlinarith)
  have hlayer : n * (W * (3 * W + 1)) + W * (3 * n + 1) +
      (n * (W * (2 * (W * (4 * W + 5) + 3 * W + 2))) + W * (n * W + (n + 1) * (3 * W + 1))) ≤
      29 * ((n + 1) * (W + 1) ^ 3) := by
    have h1b' : n * (W * (2 * (W * (4 * W + 5) + 3 * W + 2))) ≤ 18 * ((n + 1) * (W + 1) ^ 3) := by
      simpa only [mul_assoc] using h1b
    have h1c' : W * (n * W + (n + 1) * (3 * W + 1)) ≤ 4 * ((n + 1) * (W + 1) ^ 3) := by
      simpa only [mul_assoc] using h1c
    have h2b' : n * (W * (3 * W + 1)) ≤ 4 * ((n + 1) * (W + 1) ^ 3) := by
      simpa only [mul_assoc] using h2b
    have h2c' : W * (3 * n + 1) ≤ 3 * ((n + 1) * (W + 1) ^ 3) := by
      simpa only [mul_assoc] using h2c
    linarith
  have hdlayer : d * (n * (W * (3 * W + 1)) + W * (3 * n + 1) +
      (n * (W * (2 * (W * (4 * W + 5) + 3 * W + 2))) + W * (n * W + (n + 1) * (3 * W + 1)))) ≤
      29 * ((n + 1) * (d + 1) * (W + 1) ^ 3) := by
    calc d * (n * (W * (3 * W + 1)) + W * (3 * n + 1) +
          (n * (W * (2 * (W * (4 * W + 5) + 3 * W + 2))) + W * (n * W + (n + 1) * (3 * W + 1))))
        ≤ (d + 1) * (29 * ((n + 1) * (W + 1) ^ 3)) := Nat.mul_le_mul (Nat.le_succ d) hlayer
      _ = 29 * ((n + 1) * (d + 1) * (W + 1) ^ 3) := by ring
  have h3 : (d + 1) * (W * (3 * W + 1)) ≤ 4 * ((n + 1) * (d + 1) * (W + 1) ^ 3) := by
    calc (d + 1) * (W * (3 * W + 1))
        ≤ (d + 1) * (4 * (W + 1) ^ 3) := Nat.mul_le_mul_left _ h2a
      _ = (d + 1) * (4 * (W + 1) ^ 3) * 1 := (Nat.mul_one _).symm
      _ ≤ (d + 1) * (4 * (W + 1) ^ 3) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos n)
      _ = 4 * ((n + 1) * (d + 1) * (W + 1) ^ 3) := by ring
  have h4a : W * (4 * W + 5) + 3 * W + 2 ≤ 9 * (W + 1) ^ 3 := by rw [hW3]; nlinarith
  have hnd : 1 ≤ (n + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos d)
  have h4 : W * (4 * W + 5) + 3 * W + 2 ≤ 9 * ((n + 1) * (d + 1) * (W + 1) ^ 3) := by
    calc W * (4 * W + 5) + 3 * W + 2
        ≤ 9 * (W + 1) ^ 3 := h4a
      _ = 9 * (W + 1) ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ 9 * (W + 1) ^ 3 * ((n + 1) * (d + 1)) := Nat.mul_le_mul_left _ hnd
      _ = 9 * ((n + 1) * (d + 1) * (W + 1) ^ 3) := by ring
  calc cv.cOut.gates.length
      ≤ hw.cOut.gates.length + 42 * ((n + 1) * (d + 1) * (W + 1) ^ 3) := by linarith
    _ ≤ hw.cOut.gates.length + 50 * ((n + 1) * (d + 1) * (W + 1) ^ 3) := by omega
    _ = hw.cOut.gates.length + 50 * (n + 1) * (d + 1) * (W + 1) ^ 3 := by ring

end CertVerifier

end PNP.LiTzameretWang
