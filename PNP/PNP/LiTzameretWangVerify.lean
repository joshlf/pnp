/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LiTzameretWangWireGrid

/-!
# Matrix Wire Algebra, ZMod 2 Matrix-Grid Collapse, and Homogeneous NCABP Verification in EF

This module develops `ZMod 2` matrix-vector and grid-multiplication circuits (`circZ2MatVec`,
`circZ2GridMul`), proves `WireGrid`-backed matrix identity collapse rules (`efZ2GridEq`,
`efZ2GridZero`, `efZ2GridBasis`), and constructs Extended Frege (`EF`) verification of
Raz-Shpilka zero certificates for homogeneous non-commutative ABPs over `ZMod 2`.
-/

noncomputable section

namespace PNP.LiTzameretWang

open Classical
open scoped BigOperators
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ExtendedFregeTFNPWitnessing
open PNP.ExtendedAndSubstitutionFrege
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.ProofComplexityGenerators

section MatrixWireAlgebra

/-- Interpret a `ZMod 2` scalar as a `Bool` (`true` iff nonzero). -/
def z2ToBool (x : ZMod 2) : Bool :=
  decide (x ≠ 0)

/-- `z2ToBool 0 = false`. -/
@[simp] theorem z2ToBool_zero : z2ToBool 0 = false := rfl

/-- `z2ToBool 1 = true`. -/
@[simp] theorem z2ToBool_one : z2ToBool 1 = true := rfl

/-- `z2ToBool` respects `ZMod 2` negation. -/
@[simp] theorem z2ToBool_neg (x : ZMod 2) : z2ToBool (-x) = z2ToBool x := by
  revert x; decide

/-- `z2ToBool` maps `ZMod 2` addition to `Bool.xor`. -/
@[simp] theorem z2ToBool_add (x y : ZMod 2) :
    z2ToBool (x + y) = xor (z2ToBool x) (z2ToBool y) := by
  revert x y; decide

/-- `z2ToBool` maps `ZMod 2` multiplication to `Bool.and`. -/
@[simp] theorem z2ToBool_mul (x y : ZMod 2) :
    z2ToBool (x * y) = (z2ToBool x && z2ToBool y) := by
  revert x y; decide

/-- Sum of `(List.finRange K).map f` equals `∑ i : Fin K, f i`. -/
theorem sum_finRange_map {α : Type*} [AddCommMonoid α] :
    ∀ {K : Nat} (f : Fin K → α), ((List.finRange K).map f).sum = ∑ i : Fin K, f i
  | 0, _ => by simp
  | K + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (sum_finRange_map (fun i : Fin K => f i.succ))

/-- `z2ToBool` maps a `Fin K` sum in `ZMod 2` to `List.foldr xor false`. -/
theorem z2ToBool_fin_sum {K : Nat} (f : Fin K → ZMod 2) :
    z2ToBool (∑ i : Fin K, f i) = ((List.finRange K).map (fun i => z2ToBool (f i))).foldr xor false := by
  rw [← sum_finRange_map f]
  induction List.finRange K with
  | nil => rfl
  | cons a rest ih => simp [List.map_cons, List.sum_cons, z2ToBool_add, ih]

/-- Map a constant `ZMod 2` scalar to wire `w0` (`const0`) or `w1` (`const1`). -/
def z2Wire (w0 w1 : Nat) (x : ZMod 2) : Nat :=
  if z2ToBool x then w1 else w0

/-- Wire-level bound on `z2Wire`. -/
theorem z2Wire_lt {w0 w1 M : Nat} (h0 : w0 < M) (h1 : w1 < M) (x : ZMod 2) :
    z2Wire w0 w1 x < M := by
  dsimp only [z2Wire]
  split_ifs <;> assumption

/-- Reduce `w = (z2Wire w0 w1 x) ∧ b` to `if z2ToBool x then b else w0`. -/
def efWireZ2MulLeft {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 w b : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (x : ZMod 2) (gw : IsGateAt c w (.and (z2Wire w0 w1 x) b)) :
    WirePushed ctx (efIff (varAt w) (varAt (if z2ToBool x then b else w0))) :=
  if hx : z2ToBool x = true then
    (efWireAndOneLeft ctx gw1 (by simpa only [z2Wire, hx, ↓reduceIte] using gw)).cast
      (by simp [hx])
  else
    have hxf : z2ToBool x = false := Bool.eq_false_iff.mpr hx
    (efWireAndZeroLeft ctx gw0
      (by simpa only [z2Wire, hxf, Bool.false_eq_true, ↓reduceIte] using gw)).cast
      (by simp [hxf])

/-- Bounds for `efWireZ2MulLeft`. -/
theorem efWireZ2MulLeft_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 w b : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (x : ZMod 2) (gw : IsGateAt c w (.and (z2Wire w0 w1 x) b)) :
    (efWireZ2MulLeft ctx gw0 gw1 x gw).stepDelta ≤ cRuleStep ∧
      (efWireZ2MulLeft ctx gw0 gw1 x gw).symDelta ≤ cRuleSym := by
  dsimp only [efWireZ2MulLeft]
  split_ifs <;> exact ⟨le_rfl, le_rfl⟩

/-- Reduce `w = a ∧ (z2Wire w0 w1 x)` to `if z2ToBool x then a else w0`. -/
def efWireZ2MulRight {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (x : ZMod 2) (gw : IsGateAt c w (.and a (z2Wire w0 w1 x))) :
    WirePushed ctx (efIff (varAt w) (varAt (if z2ToBool x then a else w0))) :=
  if hx : z2ToBool x = true then
    (efWireAndOneRight ctx gw1 (by simpa only [z2Wire, hx, ↓reduceIte] using gw)).cast
      (by simp [hx])
  else
    have hxf : z2ToBool x = false := Bool.eq_false_iff.mpr hx
    (efWireAndZeroRight ctx gw0
      (by simpa only [z2Wire, hxf, Bool.false_eq_true, ↓reduceIte] using gw)).cast
      (by simp [hxf])

/-- Bounds for `efWireZ2MulRight`. -/
theorem efWireZ2MulRight_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 w a : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (x : ZMod 2) (gw : IsGateAt c w (.and a (z2Wire w0 w1 x))) :
    (efWireZ2MulRight ctx gw0 gw1 x gw).stepDelta ≤ cRuleStep ∧
      (efWireZ2MulRight ctx gw0 gw1 x gw).symDelta ≤ cRuleSym := by
  dsimp only [efWireZ2MulRight]
  split_ifs <;> exact ⟨le_rfl, le_rfl⟩

/-- Build pointwise AND gates `(xs[j] ∧ ys[j])` in `c`, preserving validity and gate bounds. -/
structure PairAndRes {N₀ : Nat} (c : CircBuilder N₀) (xs ys : List Nat) where
  cOut : CircBuilder N₀
  prods : List Nat
  extendsC : CircExtends c cOut
  lenEq : prods.length = xs.length
  gatesOk : ∀ (j : Nat) (hj : j < prods.length),
    IsGateAt cOut (prods[j]'hj) (.and (xs.getD j 0) (ys.getD j 0))
  prodsLt : ∀ w ∈ prods, w < cOut.numWires
  gatesBound : cOut.gates.length ≤ c.gates.length + xs.length

/-- Construct pointwise AND gates for two equal-length wire lists. -/
def circPairAnd {N₀ : Nat} (c : CircBuilder N₀) :
    (xs ys : List Nat) → xs.length = ys.length →
    (∀ w ∈ xs, w < c.numWires) → (∀ w ∈ ys, w < c.numWires) →
    PairAndRes c xs ys
  | [], [], _, _, _ =>
      { cOut := c
        prods := []
        extendsC := CircExtends.refl c
        lenEq := rfl
        gatesOk := fun _ hj => by simp at hj
        prodsLt := fun _ hw => by cases hw
        gatesBound := le_rfl }
  | x :: xs', y :: ys', hlen, hx, hy =>
      let hlen' : xs'.length = ys'.length := by simp at hlen; omega
      let rTail := circPairAnd c xs' ys' hlen'
        (fun w hw => hx w (List.mem_cons_of_mem _ hw))
        (fun w hw => hy w (List.mem_cons_of_mem _ hw))
      let hx0 : x < rTail.cOut.numWires := rTail.extendsC.lt_numWires (hx x List.mem_cons_self)
      let hy0 : y < rTail.cOut.numWires := rTail.extendsC.lt_numWires (hy y List.mem_cons_self)
      let step := circAnd rTail.cOut x y hx0 hy0
      let hext : CircExtends rTail.cOut step.1 := CircBuilder.addGate_extends rTail.cOut _ _
      let hg : IsGateAt step.1 step.2 (.and x y) := addGate_isGateAt rTail.cOut _ _
      let hgc : step.1.gates.length = rTail.cOut.gates.length + 1 := addGate_gate_count rTail.cOut _ _
      { cOut := step.1
        prods := step.2 :: rTail.prods
        extendsC := rTail.extendsC.trans hext
        lenEq := by simp [rTail.lenEq]
        gatesOk := fun j hj => by
          rcases j with _ | j
          · simpa using hg
          · have hj' : j < rTail.prods.length := by simpa using hj
            exact (rTail.gatesOk j hj').mono hext
        prodsLt := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact hg.lt
          · exact hext.lt_numWires (rTail.prodsLt w hmem)
        gatesBound := by
          have := rTail.gatesBound
          simp only [List.length_cons] at hgc ⊢
          omega }
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

/-- Inner product wire circuit `∑_j (xs[j] ∧ ys[j])` built atop `c`. -/
structure DotVecRes {N₀ : Nat} (c : CircBuilder N₀) (wZero : Nat) (xs ys : List Nat) where
  cOut : CircBuilder N₀
  prods : List Nat
  sum : WireSum
  extendsC : CircExtends c cOut
  lenEq : prods.length = xs.length
  gatesOk : ∀ (j : Nat) (hj : j < prods.length),
    IsGateAt cOut (prods[j]'hj) (.and (xs.getD j 0) (ys.getD j 0))
  sumValid : sum.Valid cOut wZero
  sumElems : sum.elems = prods
  outLt : sum.out < cOut.numWires
  gatesBound : cOut.gates.length ≤ c.gates.length + 3 * xs.length + 1

/-- Build the circuit dot product `∑_j (xs[j] ∧ ys[j])` in `c`, adding `≤ 3 * xs.length + 1` gates. -/
def circDotVec {N₀ : Nat} (c : CircBuilder N₀) (wZero : Nat) (hz : wZero < c.numWires)
    (xs ys : List Nat) (hlen : xs.length = ys.length)
    (hx : ∀ w ∈ xs, w < c.numWires) (hy : ∀ w ∈ ys, w < c.numWires) :
    DotVecRes c wZero xs ys :=
  let pa := circPairAnd c xs ys hlen hx hy
  let hz1 : wZero < pa.cOut.numWires := pa.extendsC.lt_numWires hz
  let sr := circSumList pa.cOut wZero hz1 pa.prods pa.prodsLt
  { cOut := sr.1.1
    prods := pa.prods
    sum := sr.1.2
    extendsC := pa.extendsC.trans sr.2.1
    lenEq := pa.lenEq
    gatesOk := fun j hj => (pa.gatesOk j hj).mono sr.2.1
    sumValid := sr.2.2.1
    sumElems := sr.2.2.2.1
    outLt := sr.2.2.2.2.1
    gatesBound := by
      have h1 : pa.cOut.gates.length ≤ c.gates.length + xs.length := pa.gatesBound
      have h2 : sr.1.1.gates.length ≤ pa.cOut.gates.length + pa.prods.length :=
        sr.2.2.2.2.2
      have hlenP : pa.prods.length = xs.length := pa.lenEq
      omega }

/-- Result record for `efDotVecPairLoop` avoiding deep nested `Σ'` elaboration. -/
private structure DotVecLoopRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (s1 s2 : WireSum) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Nat → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasEq : ∀ (j : Nat) (h1 : j < s1.elems.length) (h2 : j < s2.elems.length),
    j < m → ctxOut.b.HasLine (idxOut j)
      (efIff (varAt (s1.elems[j]'h1)) (varAt (s2.elems[j]'h2)))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * cRuleStep
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * cRuleSym

/-- Single coordinate step for `efDotVecPairLoop`. -/
private def efDotVecPairStep {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {xs1 ys1 xs2 ys2 : List Nat}
    (d1 : DotVecRes c wZero xs1 ys1) (d2 : DotVecRes c wZero xs2 ys2)
    (hL1 : d1.sum.elems.length = xs1.length) (hL2 : d2.sum.elems.length = xs1.length)
    (ix iy : Nat → Nat)
    (hxEq : ∀ (j : Nat), j < xs1.length →
      ctx.b.HasLine (ix j) (efIff (varAt (xs1.getD j 0)) (varAt (xs2.getD j 0))))
    (hyEq : ∀ (j : Nat), j < xs1.length →
      ctx.b.HasLine (iy j) (efIff (varAt (ys1.getD j 0)) (varAt (ys2.getD j 0))))
    (hc1 : CircExtends d1.cOut c) (hc2 : CircExtends d2.cOut c)
    (k : Nat) (hm : k + 1 ≤ xs1.length)
    (ih : DotVecLoopRes ctx d1.sum d2.sum k) :
    DotVecLoopRes ctx d1.sum d2.sum (k + 1) :=
  have hk1 : k < d1.prods.length := by rw [d1.lenEq]; omega
  have hk2 : k < d2.prods.length := by
    have hlen12 : d1.prods.length = d2.prods.length := by
      rw [← d1.sumElems, ← d2.sumElems, hL1, hL2]
    omega
  let g1 : IsGateAt c (d1.sum.elems[k]'(by rw [hL1]; omega)) (.and (xs1.getD k 0) (ys1.getD k 0)) := by
    simpa [d1.sumElems] using (d1.gatesOk k hk1).mono hc1
  let g2 : IsGateAt c (d2.sum.elems[k]'(by rw [hL2]; omega)) (.and (xs2.getD k 0) (ys2.getD k 0)) := by
    simpa [d2.sumElems] using (d2.gatesOk k hk2).mono hc2
  let rJ := efWireAndCongr ih.ctxOut g1 g2
    (ih.preserve (hxEq k (by omega)))
    (ih.preserve (hyEq k (by omega)))
  { ctxOut := rJ.out
    idxOut := fun j => if j = k then rJ.idx else ih.idxOut j
    preserve := fun h => rJ.preserve (ih.preserve h)
    hasEq := fun j h1 h2 hj => by
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        exact rJ.hasTarget
      · simp only [hjk, ↓reduceIte]
        exact rJ.preserve (ih.hasEq j h1 h2 (by omega))
    stepsBound := by
      have h1 : rJ.out.b.steps.length ≤ ih.ctxOut.b.steps.length + rJ.stepDelta := rJ.stepsBound
      have h2 : ih.ctxOut.b.steps.length ≤ ctx.b.steps.length + k * cRuleStep := ih.stepsBound
      have h3 : rJ.stepDelta = cRuleStep := rfl
      rw [h3] at h1
      rw [Nat.succ_mul]
      omega
    symBound := by
      have h1 : efLinesSymbolSum rJ.out.b.lines ≤ efLinesSymbolSum ih.ctxOut.b.lines + rJ.symDelta :=
        rJ.symBound
      have h2 : efLinesSymbolSum ih.ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + k * cRuleSym :=
        ih.symBound
      have h3 : rJ.symDelta = cRuleSym := rfl
      rw [h3] at h1
      rw [Nat.succ_mul]
      omega }

/-- Build pointwise `efWireAndCongr` equivalences for the first `m` coordinates. -/
private def efDotVecPairLoop {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {xs1 ys1 xs2 ys2 : List Nat}
    (d1 : DotVecRes c wZero xs1 ys1) (d2 : DotVecRes c wZero xs2 ys2)
    (hL1 : d1.sum.elems.length = xs1.length) (hL2 : d2.sum.elems.length = xs1.length)
    (ix iy : Nat → Nat)
    (hxEq : ∀ (j : Nat), j < xs1.length →
      ctx.b.HasLine (ix j) (efIff (varAt (xs1.getD j 0)) (varAt (xs2.getD j 0))))
    (hyEq : ∀ (j : Nat), j < xs1.length →
      ctx.b.HasLine (iy j) (efIff (varAt (ys1.getD j 0)) (varAt (ys2.getD j 0))))
    (hc1 : CircExtends d1.cOut c) (hc2 : CircExtends d2.cOut c) :
    (m : Nat) → m ≤ xs1.length → DotVecLoopRes ctx d1.sum d2.sum m
  | 0 => fun _ =>
      { ctxOut := ctx
        idxOut := fun _ => 0
        preserve := fun h => h
        hasEq := fun _ _ _ hj => by omega
        stepsBound := by simp
        symBound := by simp }
  | k + 1 => fun hm =>
      efDotVecPairStep ctx d1 d2 hL1 hL2 ix iy hxEq hyEq hc1 hc2 k hm
        (efDotVecPairLoop ctx d1 d2 hL1 hL2 ix iy hxEq hyEq hc1 hc2 k (Nat.le_of_succ_le hm))

/-- Congruence of two `WireSum`s whose pairwise elements satisfy `xs1[j] ∧ ys1[j]` and
`xs2[j] ∧ ys2[j]` with pointwise equivalent inputs. -/
def efDotVecCongr {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {xs1 ys1 xs2 ys2 : List Nat}
    (d1 : DotVecRes c wZero xs1 ys1) (d2 : DotVecRes c wZero xs2 ys2)
    (hLen : xs1.length = xs2.length)
    (ix iy : Nat → Nat)
    (hxEq : ∀ (j : Nat), j < xs1.length →
      ctx.b.HasLine (ix j) (efIff (varAt (xs1.getD j 0)) (varAt (xs2.getD j 0))))
    (hyEq : ∀ (j : Nat), j < xs1.length →
      ctx.b.HasLine (iy j) (efIff (varAt (ys1.getD j 0)) (varAt (ys2.getD j 0))))
    (hc1 : CircExtends d1.cOut c) (hc2 : CircExtends d2.cOut c) :
    WirePushed ctx (efIff (varAt d1.sum.out) (varAt d2.sum.out)) :=
  have hL1 : d1.sum.elems.length = xs1.length := by rw [d1.sumElems, d1.lenEq]
  have hL2 : d2.sum.elems.length = xs1.length := by rw [d2.sumElems, d2.lenEq, hLen]
  let rLoop := efDotVecPairLoop ctx d1 d2 hL1 hL2 ix iy hxEq hyEq hc1 hc2 xs1.length le_rfl
  let rCong := efSumCongr rLoop.ctxOut (WireSum.mono hc1 d1.sumValid) (WireSum.mono hc2 d2.sumValid)
    (by omega) rLoop.idxOut (fun j hj => rLoop.hasEq j hj (by rw [hL2, ← hL1]; omega) (by omega))
  let hb := efSumCongr_bounds rLoop.ctxOut (WireSum.mono hc1 d1.sumValid) (WireSum.mono hc2 d2.sumValid)
    (by omega) rLoop.idxOut (fun j hj => rLoop.hasEq j hj (by rw [hL2, ← hL1]; omega) (by omega))
  { out := rCong.out
    idx := rCong.idx
    hasTarget := rCong.hasTarget
    preserve := fun h => rCong.preserve (rLoop.preserve h)
    stepDelta := xs1.length * cRuleStep + (d1.sum.elems.length + 1) * cRuleStep
    symDelta := xs1.length * cRuleSym + (d1.sum.elems.length + 1) * cRuleSym
    stepsBound := by
      have h1 : rCong.out.b.steps.length ≤ rLoop.ctxOut.b.steps.length + rCong.stepDelta :=
        rCong.stepsBound
      have h2 : rLoop.ctxOut.b.steps.length ≤ ctx.b.steps.length + xs1.length * cRuleStep :=
        rLoop.stepsBound
      have h3 : rCong.stepDelta ≤ (d1.sum.elems.length + 1) * cRuleStep := hb.1
      omega
    symBound := by
      have h1 : efLinesSymbolSum rCong.out.b.lines ≤
          efLinesSymbolSum rLoop.ctxOut.b.lines + rCong.symDelta := rCong.symBound
      have h2 : efLinesSymbolSum rLoop.ctxOut.b.lines ≤
          efLinesSymbolSum ctx.b.lines + xs1.length * cRuleSym := rLoop.symBound
      have h3 : rCong.symDelta ≤ (d1.sum.elems.length + 1) * cRuleSym := hb.2
      omega }

/-- Step and symbol bounds for `efDotVecCongr`. -/
theorem efDotVecCongr_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {wZero : Nat}
    {xs1 ys1 xs2 ys2 : List Nat}
    (d1 : DotVecRes c wZero xs1 ys1) (d2 : DotVecRes c wZero xs2 ys2)
    (hLen : xs1.length = xs2.length)
    (ix iy : Nat → Nat)
    (hxEq : ∀ (j : Nat), j < xs1.length →
      ctx.b.HasLine (ix j) (efIff (varAt (xs1.getD j 0)) (varAt (xs2.getD j 0))))
    (hyEq : ∀ (j : Nat), j < xs1.length →
      ctx.b.HasLine (iy j) (efIff (varAt (ys1.getD j 0)) (varAt (ys2.getD j 0))))
    (hc1 : CircExtends d1.cOut c) (hc2 : CircExtends d2.cOut c) :
    (efDotVecCongr ctx d1 d2 hLen ix iy hxEq hyEq hc1 hc2).stepDelta ≤
        (2 * xs1.length + 1) * cRuleStep ∧
      (efDotVecCongr ctx d1 d2 hLen ix iy hxEq hyEq hc1 hc2).symDelta ≤
        (2 * xs1.length + 1) * cRuleSym := by
  have hL1 : d1.sum.elems.length = xs1.length := by rw [d1.sumElems, d1.lenEq]
  change xs1.length * cRuleStep + (d1.sum.elems.length + 1) * cRuleStep ≤ _ ∧
    xs1.length * cRuleSym + (d1.sum.elems.length + 1) * cRuleSym ≤ _
  rw [hL1]
  have hS : (2 * xs1.length + 1) * cRuleStep =
      xs1.length * cRuleStep + (xs1.length + 1) * cRuleStep := by ring
  have hY : (2 * xs1.length + 1) * cRuleSym =
      xs1.length * cRuleSym + (xs1.length + 1) * cRuleSym := by ring
  exact ⟨by omega, by omega⟩

/-- Reduce `(a ∧ z2Wire x) ∧ z2Wire y` to `if z2ToBool (x * y) then a else w0`. -/
def efWireAndZ2Pair {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 a ax axy : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (x y : ZMod 2)
    (gax : IsGateAt c ax (.and a (z2Wire w0 w1 x)))
    (gaxy : IsGateAt c axy (.and ax (z2Wire w0 w1 y))) :
    WirePushed ctx (efIff (varAt axy) (varAt (if z2ToBool (x * y) then a else w0))) :=
  if hy : z2ToBool y = true then
    let r1 : WirePushed ctx (efIff (varAt axy) (varAt ax)) :=
      (efWireZ2MulRight ctx gw0 gw1 y gaxy).cast (by simp [hy])
    let r2 : WirePushed r1.out (efIff (varAt ax) (varAt (if z2ToBool x then a else w0))) :=
      efWireZ2MulRight r1.out gw0 gw1 x gax
    let rT := efWireTrans r2.out (r2.preserve r1.hasTarget) r2.hasTarget
    let hb1 := efWireZ2MulRight_bounds ctx gw0 gw1 y gaxy
    let hb2 := efWireZ2MulRight_bounds r1.out gw0 gw1 x gax
    have h1 : r1.stepDelta ≤ cRuleStep ∧ r1.symDelta ≤ cRuleSym := hb1
    have h2 : r2.stepDelta ≤ cRuleStep ∧ r2.symDelta ≤ cRuleSym := hb2
    have hbT : rT.stepDelta ≤ cRuleStep ∧ rT.symDelta ≤ cRuleSym := by
      dsimp only [rT, efWireTrans, efFormIffTrans, efWireApply2, efWireApply2M,
        WirePushed.weaken, cRuleStep, cRuleSym, cWireSym]
      exact ⟨by omega, by omega⟩
    let res : WirePushed ctx (efIff (varAt axy) (varAt (if z2ToBool x then a else w0))) :=
      (r1.bind (r2.bind rT)).weaken (3 * cRuleStep) (3 * cRuleSym)
        (by change r1.stepDelta + (r2.stepDelta + rT.stepDelta) ≤ _; omega)
        (by change r1.symDelta + (r2.symDelta + rT.symDelta) ≤ _; omega)
    res.cast (by simp [z2ToBool_mul, hy])
  else
    let hyf : z2ToBool y = false := Bool.eq_false_iff.mpr hy
    let r1 : WirePushed ctx (efIff (varAt axy) (varAt (if z2ToBool y then ax else w0))) :=
      efWireZ2MulRight ctx gw0 gw1 y gaxy
    let hb1 := efWireZ2MulRight_bounds ctx gw0 gw1 y gaxy
    have h1 : r1.stepDelta ≤ cRuleStep ∧ r1.symDelta ≤ cRuleSym := hb1
    let res : WirePushed ctx (efIff (varAt axy) (varAt w0)) :=
      (r1.cast (by simp [hyf])).weaken (3 * cRuleStep) (3 * cRuleSym)
        (by dsimp only [WirePushed.cast]; omega)
        (by dsimp only [WirePushed.cast]; omega)
    res.cast (by simp [z2ToBool_mul, hyf])

/-- Bounds for `efWireAndZ2Pair`. -/
theorem efWireAndZ2Pair_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 a ax axy : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    (x y : ZMod 2)
    (gax : IsGateAt c ax (.and a (z2Wire w0 w1 x)))
    (gaxy : IsGateAt c axy (.and ax (z2Wire w0 w1 y))) :
    (efWireAndZ2Pair ctx gw0 gw1 x y gax gaxy).stepDelta ≤ 3 * cRuleStep ∧
      (efWireAndZ2Pair ctx gw0 gw1 x y gax gaxy).symDelta ≤ 3 * cRuleSym := by
  by_cases hy : z2ToBool y = true
  · simp only [efWireAndZ2Pair, hy, ↓reduceDIte, WirePushed.cast, WirePushed.weaken]
    exact ⟨le_rfl, le_rfl⟩
  · simp only [efWireAndZ2Pair, hy, Bool.false_eq_true, ↓reduceDIte, WirePushed.cast, WirePushed.weaken]
    exact ⟨le_rfl, le_rfl⟩

end MatrixWireAlgebra

section EFHomogAndFormulaVerify

private noncomputable def ltwClosedSchema (A : PForm)
    (hsem : ∀ ρ : Nat → Bool, A.eval ρ = true) : FDeriv [] A :=
  fDeriv_complete (fun ρ _ => hsem ρ)

private def pv0 : PForm := .var 0
private def pv1 : PForm := .var 1
private def pv2 : PForm := .var 2

private noncomputable def ltwSchAndAssoc :
    FDeriv [] (((pv0.and pv1).and pv2).iff (pv0.and (pv1.and pv2))) :=
  ltwClosedSchema _ fun ρ => by
    simp only [pv0, pv1, pv2, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private noncomputable def ltwSchAndTopLeft :
    FDeriv [] ((pv0.iff PForm.top).imp ((pv0.and pv1).iff pv1)) :=
  ltwClosedSchema _ fun ρ => by
    simp only [pv0, pv1, PForm.eval_iff, PForm.eval_and, PForm.eval_top, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private noncomputable def ltwSchXorComm :
    FDeriv [] ((pXor pv0 pv1).iff (pXor pv1 pv0)) :=
  ltwClosedSchema _ fun ρ => by
    simp only [pv0, pv1, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> rfl

private noncomputable def ltwSchXorAssoc :
    FDeriv [] ((pXor (pXor pv0 pv1) pv2).iff (pXor pv0 (pXor pv1 pv2))) :=
  ltwClosedSchema _ fun ρ => by
    simp only [pv0, pv1, pv2, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private noncomputable def ltwSchXorCancelRightZero :
    FDeriv [] ((pv0.iff (pXor pv1 pv2)).imp ((pv2.iff .bot).imp (pv0.iff pv1))) :=
  ltwClosedSchema _ fun ρ => by
    simp only [pv0, pv1, pv2, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private noncomputable def ltwSchXorCancelLeftZero :
    FDeriv [] ((pv0.iff (pXor pv1 pv2)).imp ((pv1.iff .bot).imp (pv0.iff pv2))) :=
  ltwClosedSchema _ fun ρ => by
    simp only [pv0, pv1, pv2, PForm.eval_iff, eval_pXor, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private noncomputable def ltwSchAndSwap :
    FDeriv [] (((pv0.and pv1).and pv2).iff ((pv0.and pv2).and pv1)) :=
  ltwClosedSchema _ fun ρ => by
    simp only [pv0, pv1, pv2, PForm.eval_iff, PForm.eval_and, PForm.eval]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private theorem ex_ltw_schema_bounds :
    ∃ (S F : Nat),
      (fderivStepsCount ltwSchAndAssoc + 3 ≤ S ∧ fderivMaxFormSize ltwSchAndAssoc ≤ F) ∧
      (fderivStepsCount ltwSchAndTopLeft + 3 ≤ S ∧ fderivMaxFormSize ltwSchAndTopLeft ≤ F) ∧
      (fderivStepsCount ltwSchXorComm + 3 ≤ S ∧ fderivMaxFormSize ltwSchXorComm ≤ F) ∧
      (fderivStepsCount ltwSchXorAssoc + 3 ≤ S ∧ fderivMaxFormSize ltwSchXorAssoc ≤ F) ∧
      (fderivStepsCount ltwSchXorCancelRightZero + 3 ≤ S ∧
        fderivMaxFormSize ltwSchXorCancelRightZero ≤ F) ∧
      (fderivStepsCount ltwSchXorCancelLeftZero + 3 ≤ S ∧
        fderivMaxFormSize ltwSchXorCancelLeftZero ≤ F) ∧
      (fderivStepsCount ltwSchAndSwap + 3 ≤ S ∧ fderivMaxFormSize ltwSchAndSwap ≤ F) := by
  refine ⟨3 + fderivStepsCount ltwSchAndAssoc + fderivStepsCount ltwSchAndTopLeft +
      fderivStepsCount ltwSchXorComm + fderivStepsCount ltwSchXorAssoc +
      fderivStepsCount ltwSchXorCancelRightZero + fderivStepsCount ltwSchXorCancelLeftZero +
      fderivStepsCount ltwSchAndSwap,
    1 + fderivMaxFormSize ltwSchAndAssoc + fderivMaxFormSize ltwSchAndTopLeft +
      fderivMaxFormSize ltwSchXorComm + fderivMaxFormSize ltwSchXorAssoc +
      fderivMaxFormSize ltwSchXorCancelRightZero + fderivMaxFormSize ltwSchXorCancelLeftZero +
      fderivMaxFormSize ltwSchAndSwap, ?_⟩
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Uniform per-schema step bound dominating `cSchemaStep` and Section 4C schemas. -/
noncomputable def cLtwSchemaStep : Nat :=
  cSchemaStep + Classical.choose ex_ltw_schema_bounds

/-- Uniform per-schema formula-size bound dominating `cSchemaForm` and Section 4C schemas. -/
noncomputable def cLtwSchemaForm : Nat :=
  cSchemaForm + Classical.choose (Classical.choose_spec ex_ltw_schema_bounds)

private theorem ltwSchAndAssoc_step : fderivStepsCount ltwSchAndAssoc + 3 ≤ cLtwSchemaStep := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).1.1
  dsimp only [cLtwSchemaStep]; omega

private theorem ltwSchAndAssoc_form : fderivMaxFormSize ltwSchAndAssoc ≤ cLtwSchemaForm := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).1.2
  dsimp only [cLtwSchemaForm]; omega

private theorem ltwSchAndTopLeft_step :
    fderivStepsCount ltwSchAndTopLeft + 3 ≤ cLtwSchemaStep := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.1.1
  dsimp only [cLtwSchemaStep]; omega

private theorem ltwSchAndTopLeft_form :
    fderivMaxFormSize ltwSchAndTopLeft ≤ cLtwSchemaForm := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.1.2
  dsimp only [cLtwSchemaForm]; omega

private theorem ltwSchXorComm_step : fderivStepsCount ltwSchXorComm + 3 ≤ cLtwSchemaStep := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.1.1
  dsimp only [cLtwSchemaStep]; omega

private theorem ltwSchXorComm_form : fderivMaxFormSize ltwSchXorComm ≤ cLtwSchemaForm := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.1.2
  dsimp only [cLtwSchemaForm]; omega

private theorem ltwSchXorAssoc_step : fderivStepsCount ltwSchXorAssoc + 3 ≤ cLtwSchemaStep := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.2.1.1
  dsimp only [cLtwSchemaStep]; omega

private theorem ltwSchXorAssoc_form : fderivMaxFormSize ltwSchXorAssoc ≤ cLtwSchemaForm := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.2.1.2
  dsimp only [cLtwSchemaForm]; omega

private theorem ltwSchXorCancelRightZero_step :
    fderivStepsCount ltwSchXorCancelRightZero + 3 ≤ cLtwSchemaStep := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.2.2.1.1
  dsimp only [cLtwSchemaStep]; omega

private theorem ltwSchXorCancelRightZero_form :
    fderivMaxFormSize ltwSchXorCancelRightZero ≤ cLtwSchemaForm := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.2.2.1.2
  dsimp only [cLtwSchemaForm]; omega

private theorem ltwSchXorCancelLeftZero_step :
    fderivStepsCount ltwSchXorCancelLeftZero + 3 ≤ cLtwSchemaStep := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.2.2.2.1.1
  dsimp only [cLtwSchemaStep]; omega

private theorem ltwSchXorCancelLeftZero_form :
    fderivMaxFormSize ltwSchXorCancelLeftZero ≤ cLtwSchemaForm := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.2.2.2.1.2
  dsimp only [cLtwSchemaForm]; omega

private theorem ltwSchAndSwap_step : fderivStepsCount ltwSchAndSwap + 3 ≤ cLtwSchemaStep := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.2.2.2.2.1
  dsimp only [cLtwSchemaStep]; omega

private theorem ltwSchAndSwap_form : fderivMaxFormSize ltwSchAndSwap ≤ cLtwSchemaForm := by
  have h := (Classical.choose_spec (Classical.choose_spec ex_ltw_schema_bounds)).2.2.2.2.2.2.2
  dsimp only [cLtwSchemaForm]; omega

/-- Uniform single-rule step bound for Section 4C schemas and `Core` rules. -/
noncomputable def cLtwStep : Nat :=
  16 * cLtwSchemaStep

/-- Fixed symbol bound `cLtwSymM M` for size-`≤ M` formula instantiations. -/
noncomputable def cLtwSymM (M : Nat) : Nat :=
  16 * (cLtwSchemaStep * cLtwSchemaForm * M)

/-- Push a closed `FDeriv [] φ` schema instantiated by `σ` into `WireCtx`, returning a `WirePushed`. -/
def ltwWireSchema0 {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ : PForm} (d : FDeriv [] φ)
    (hs : fderivStepsCount d + 3 ≤ cLtwSchemaStep) (hf : fderivMaxFormSize d ≤ cLtwSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M) :
    WirePushed ctx (pformToFrege σ φ) :=
  let y := cLtwSchemaStep * cLtwSchemaForm * M
  have h1 : (efPushFDeriv ctx.b σ d).stepDelta ≤ cLtwSchemaStep := by
    have := efPushFDeriv_stepDelta_le ctx.b σ d; omega
  have h2 : (efPushFDeriv ctx.b σ d).symDelta ≤ y := by
    have hy := efPushFDeriv_symDelta_le ctx.b σ M hM hσ d
    exact le_trans hy (Nat.mul_le_mul_right M (Nat.mul_le_mul (by omega) hf))
  ((efPushFDeriv ctx.b σ d).toWire ctx).weaken cLtwSchemaStep y h1 h2

/-- Apply a schema `FDeriv [] (A.imp B)` inside `WireCtx` using `efApply1`. -/
def ltwWireApply1M {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A B : PForm} (d : FDeriv [] (A.imp B))
    (hs : fderivStepsCount d + 3 ≤ cLtwSchemaStep) (hf : fderivMaxFormSize d ≤ cLtwSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    {iA : Nat} (hA : ctx.b.HasLine iA (pformToFrege σ A)) :
    WirePushed ctx (pformToFrege σ B) :=
  let y := cLtwSchemaStep * cLtwSchemaForm * M
  have h1 : (efApply1 ctx.b d σ hA).stepDelta ≤ cLtwSchemaStep := by
    have := efApply1_stepDelta_le ctx.b d σ hA; omega
  have h2 : (efApply1 ctx.b d σ hA).symDelta ≤ y := by
    have hy := efApply1_symDelta_le ctx.b d σ M hM hσ hA
    exact le_trans hy (Nat.mul_le_mul_right M (Nat.mul_le_mul (by omega) hf))
  ((efApply1 ctx.b d σ hA).toWire ctx).weaken cLtwSchemaStep y h1 h2

/-- Apply a schema `FDeriv [] (A.imp (B.imp C))` inside `WireCtx` using `efApply2`. -/
def ltwWireApply2M {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {A B C : PForm} (d : FDeriv [] (A.imp (B.imp C)))
    (hs : fderivStepsCount d + 3 ≤ cLtwSchemaStep) (hf : fderivMaxFormSize d ≤ cLtwSchemaForm)
    (σ : Nat → FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M)
    {iA iB : Nat} (hA : ctx.b.HasLine iA (pformToFrege σ A))
    (hB : ctx.b.HasLine iB (pformToFrege σ B)) :
    WirePushed ctx (pformToFrege σ C) :=
  let y := cLtwSchemaStep * cLtwSchemaForm * M
  have h1 : (efApply2 ctx.b d σ hA hB).stepDelta ≤ cLtwSchemaStep := by
    have := efApply2_stepDelta_le ctx.b d σ hA hB; omega
  have h2 : (efApply2 ctx.b d σ hA hB).symDelta ≤ y := by
    have hy := efApply2_symDelta_le ctx.b d σ M hM hσ hA hB
    exact le_trans hy (Nat.mul_le_mul_right M (Nat.mul_le_mul (by omega) hf))
  ((efApply2 ctx.b d σ hA hB).toWire ctx).weaken cLtwSchemaStep y h1 h2

/-- Derive `((a ∧ b) ∧ d) ↔ (a ∧ (b ∧ d))` in `WireCtx`. -/
def efFormAndAssoc {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    (a b d : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hd : d.formSize ≤ M) :
    WirePushed ctx (efIff (efAnd (efAnd a b) d) (efAnd a (efAnd b d))) :=
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => a
    | 1 => b
    | _ => d
  have hσ : ∀ v, (σ v).formSize ≤ M := fun v => by
    rcases v with _ | _ | _ <;> simp only [σ] <;> assumption
  let r := ltwWireSchema0 ctx ltwSchAndAssoc ltwSchAndAssoc_step ltwSchAndAssoc_form σ M hM hσ
  r.cast rfl

/-- Bounds for `efFormAndAssoc`. -/
theorem efFormAndAssoc_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    (a b d : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hd : d.formSize ≤ M) :
    (efFormAndAssoc ctx a b d M hM ha hb hd).stepDelta ≤ cLtwStep ∧
      (efFormAndAssoc ctx a b d M hM ha hb hd).symDelta ≤ cLtwSymM M := by
  dsimp only [efFormAndAssoc, WirePushed.cast, WirePushed.weaken, ltwWireSchema0, cLtwStep, cLtwSymM]
  exact ⟨by omega, Nat.le_mul_of_pos_left _ (by decide : 0 < 16)⟩

/-- Derive `(a ⊕ b) ↔ (b ⊕ a)` in `WireCtx`. -/
def efFormXorCommM {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    (a b : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) :
    WirePushed ctx (efIff (efXor a b) (efXor b a)) :=
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => a
    | _ => b
  have hσ : ∀ v, (σ v).formSize ≤ M := fun v => by
    rcases v with _ | _ <;> simp only [σ] <;> assumption
  let r := ltwWireSchema0 ctx ltwSchXorComm ltwSchXorComm_step ltwSchXorComm_form σ M hM hσ
  r.cast rfl

/-- Bounds for `efFormXorCommM`. -/
theorem efFormXorCommM_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    (a b : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) :
    (efFormXorCommM ctx a b M hM ha hb).stepDelta ≤ cLtwStep ∧
      (efFormXorCommM ctx a b M hM ha hb).symDelta ≤ cLtwSymM M := by
  dsimp only [efFormXorCommM, WirePushed.cast, WirePushed.weaken, ltwWireSchema0, cLtwStep, cLtwSymM]
  exact ⟨by omega, Nat.le_mul_of_pos_left _ (by decide : 0 < 16)⟩

/-- Derive `((a ⊕ b) ⊕ d) ↔ (a ⊕ (b ⊕ d))` in `WireCtx`. -/
def efFormXorAssocM {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    (a b d : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hd : d.formSize ≤ M) :
    WirePushed ctx (efIff (efXor (efXor a b) d) (efXor a (efXor b d))) :=
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => a
    | 1 => b
    | _ => d
  have hσ : ∀ v, (σ v).formSize ≤ M := fun v => by
    rcases v with _ | _ | _ <;> simp only [σ] <;> assumption
  let r := ltwWireSchema0 ctx ltwSchXorAssoc ltwSchXorAssoc_step ltwSchXorAssoc_form σ M hM hσ
  r.cast rfl

/-- Bounds for `efFormXorAssocM`. -/
theorem efFormXorAssocM_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c)
    (a b d : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hd : d.formSize ≤ M) :
    (efFormXorAssocM ctx a b d M hM ha hb hd).stepDelta ≤ cLtwStep ∧
      (efFormXorAssocM ctx a b d M hM ha hb hd).symDelta ≤ cLtwSymM M := by
  dsimp only [efFormXorAssocM, WirePushed.cast, WirePushed.weaken, ltwWireSchema0, cLtwStep, cLtwSymM]
  exact ⟨by omega, Nat.le_mul_of_pos_left _ (by decide : 0 < 16)⟩

/-- Derive `(varAt w1 ∧ a) ↔ a` when `gw1 : IsGateAt c w1 .const1`. -/
def efFormAndConst1Left {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 : Nat} (gw1 : IsGateAt c w1 .const1)
    (a : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (ha : a.formSize ≤ M) :
    WirePushed ctx (efIff (efAnd (varAt w1) a) a) :=
  let rU1 := efUnfoldGate ctx gw1
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => varAt w1
    | _ => a
  have hσ : ∀ v, (σ v).formSize ≤ M := fun v => by
    rcases v with _ | _ <;> simp only [σ, formSize_varAt] <;> omega
  let rOut := ltwWireApply1M rU1.out ltwSchAndTopLeft
    ltwSchAndTopLeft_step ltwSchAndTopLeft_form σ M hM hσ rU1.hasTarget
  have hst : (rU1.bind rOut).stepDelta ≤ cLtwStep := by
    have h1 : rU1.stepDelta = 0 := rfl
    have h2 : rOut.stepDelta = cLtwSchemaStep := rfl
    change rU1.stepDelta + rOut.stepDelta ≤ cLtwStep
    rw [h1, h2]; dsimp only [cLtwStep]; omega
  have hsy : (rU1.bind rOut).symDelta ≤ cLtwSymM M := by
    have h1 : rU1.symDelta = 0 := rfl
    have h2 : rOut.symDelta = cLtwSchemaStep * cLtwSchemaForm * M := rfl
    change rU1.symDelta + rOut.symDelta ≤ cLtwSymM M
    rw [h1, h2, Nat.zero_add]
    dsimp only [cLtwSymM]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 16)
  ((rU1.bind rOut).weaken cLtwStep (cLtwSymM M) hst hsy).cast rfl

/-- Bounds for `efFormAndConst1Left`. -/
theorem efFormAndConst1Left_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w1 : Nat} (gw1 : IsGateAt c w1 .const1)
    (a : FregeFormula (n + (ext0 + c.gates.length)))
    (M : Nat) (hM : 1 ≤ M) (ha : a.formSize ≤ M) :
    (efFormAndConst1Left ctx gw1 a M hM ha).stepDelta ≤ cLtwStep ∧
      (efFormAndConst1Left ctx gw1 a M hM ha).symDelta ≤ cLtwSymM M :=
  ⟨le_rfl, le_rfl⟩

/-- Cancel `(varAt w0)` on the right from `varAt lhs ↔ efXor (varAt mid) (varAt w0)`. -/
def efWireCancelXorRightZero {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 lhs mid iEq : Nat}
    (gw0 : IsGateAt c w0 .const0)
    (hEq : ctx.b.HasLine iEq (efIff (varAt lhs) (efXor (varAt mid) (varAt w0)))) :
    WirePushed ctx (efIff (varAt lhs) (varAt mid)) :=
  let rU0 := efUnfoldGate ctx gw0
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => varAt lhs
    | 1 => varAt mid
    | _ => varAt w0
  have hσ : ∀ v, (σ v).formSize ≤ 1 := fun v => by
    rcases v with _ | _ | _ <;> simp [σ]
  let rOut := ltwWireApply2M rU0.out ltwSchXorCancelRightZero
    ltwSchXorCancelRightZero_step ltwSchXorCancelRightZero_form
    σ 1 le_rfl hσ (rU0.preserve hEq) rU0.hasTarget
  have hst : (rU0.bind rOut).stepDelta ≤ cLtwStep := by
    have h1 : rU0.stepDelta = 0 := rfl
    have h2 : rOut.stepDelta = cLtwSchemaStep := rfl
    change rU0.stepDelta + rOut.stepDelta ≤ cLtwStep
    rw [h1, h2]; dsimp only [cLtwStep]; omega
  have hsy : (rU0.bind rOut).symDelta ≤ cLtwSymM 1 := by
    have h1 : rU0.symDelta = 0 := rfl
    have h2 : rOut.symDelta = cLtwSchemaStep * cLtwSchemaForm * 1 := rfl
    change rU0.symDelta + rOut.symDelta ≤ cLtwSymM 1
    rw [h1, h2, Nat.zero_add]
    dsimp only [cLtwSymM]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 16)
  ((rU0.bind rOut).weaken cLtwStep (cLtwSymM 1) hst hsy).cast rfl

/-- Cancel `(varAt w0)` on the left from `varAt lhs ↔ efXor (varAt w0) rhs`. -/
def efWireCancelXorLeftZeroForm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 lhs iEq : Nat}
    (gw0 : IsGateAt c w0 .const0) (rhs : FregeFormula (n + (ext0 + c.gates.length)))
    (hEq : ctx.b.HasLine iEq (efIff (varAt lhs) (efXor (varAt w0) rhs)))
    (M : Nat) (hM : 1 ≤ M) (hrhs : rhs.formSize ≤ M) :
    WirePushed ctx (efIff (varAt lhs) rhs) :=
  let rU0 := efUnfoldGate ctx gw0
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => varAt lhs
    | 1 => varAt w0
    | _ => rhs
  have hσ : ∀ v, (σ v).formSize ≤ M := fun v => by
    rcases v with _ | _ | _ <;> simp only [σ, formSize_varAt] <;> omega
  let rOut := ltwWireApply2M rU0.out ltwSchXorCancelLeftZero
    ltwSchXorCancelLeftZero_step ltwSchXorCancelLeftZero_form
    σ M hM hσ (rU0.preserve hEq) rU0.hasTarget
  have hst : (rU0.bind rOut).stepDelta ≤ cLtwStep := by
    have h1 : rU0.stepDelta = 0 := rfl
    have h2 : rOut.stepDelta = cLtwSchemaStep := rfl
    change rU0.stepDelta + rOut.stepDelta ≤ cLtwStep
    rw [h1, h2]; dsimp only [cLtwStep]; omega
  have hsy : (rU0.bind rOut).symDelta ≤ cLtwSymM M := by
    have h1 : rU0.symDelta = 0 := rfl
    have h2 : rOut.symDelta = cLtwSchemaStep * cLtwSchemaForm * M := rfl
    change rU0.symDelta + rOut.symDelta ≤ cLtwSymM M
    rw [h1, h2, Nat.zero_add]
    dsimp only [cLtwSymM]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 16)
  ((rU0.bind rOut).weaken cLtwStep (cLtwSymM M) hst hsy).cast rfl

/-- From `s.Valid c w0`, `k < s.elems.length`, `s.elems[k] ↔ varAt wTarget`, and all other
elements `↔ varAt w0`, derive `varAt s.out ↔ varAt wTarget`. -/
def efSumSingleTerm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    {s : WireSum} (hs : s.Valid c w0) (k : Nat) (hk : k < s.elems.length)
    (wTarget : Nat) (idx : Nat → Nat)
    (hT : ctx.b.HasLine (idx k) (efIff (varAt (s.elems[k]'hk)) (varAt wTarget)))
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length), j ≠ k →
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt w0))) :
    WirePushed ctx (efIff (varAt s.out) (varAt wTarget)) :=
  let coeffs : List Bool := List.ofFn fun j : Fin s.elems.length => decide (j.val = k)
  have hLen : s.elems.length = coeffs.length := by simp [coeffs]
  have hFold : coeffs.foldr xor false = true := by
    have hrep : ∀ K : Nat, List.foldr xor false (List.replicate K false) = false := by
      intro K
      induction K with
      | zero => rfl
      | succ K ihK => simp only [List.replicate_succ, List.foldr_cons, ihK, Bool.false_xor]
    have hgen : ∀ (L : Nat) (m : Nat) (hm : m < L),
        (List.ofFn fun j : Fin L => decide (j.val = m)).foldr xor false = true := by
      intro L
      induction L with
      | zero => intro m hm; omega
      | succ L ih =>
        intro m hm
        rw [List.ofFn_succ, List.foldr_cons]
        cases m with
        | zero =>
          have h0 : decide ((0 : Fin (L + 1)).val = 0) = true := rfl
          have hAllFalse :
              (List.ofFn fun j : Fin L => decide (j.succ.val = 0)) = List.replicate L false := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp
          rw [h0, hAllFalse, hrep L]
          rfl
        | succ m' =>
          have hih := ih m' (by omega)
          have hhead : decide ((0 : Fin (L + 1)).val = m' + 1) = false := by simp
          have htail : (List.ofFn fun j : Fin L => decide (j.succ.val = m' + 1)) =
              (List.ofFn fun j : Fin L => decide (j.val = m')) := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp [Fin.val_succ]
          rw [htail, hih, hhead]
          rfl
    exact hgen s.elems.length k hk
  let rM := efSumConstMult ctx gw0 wTarget hs coeffs hLen idx fun j hj => by
    have hcj : coeffs[j]'(by omega) = decide (j = k) := by simp [coeffs]
    rw [hcj]
    by_cases hjk : j = k
    · subst hjk; simpa using hT
    · simpa [hjk] using hZ j hj hjk
  rM.cast (by simp [hFold])

/-- Bounds for `efSumSingleTerm`. -/
theorem efSumSingleTerm_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    {s : WireSum} (hs : s.Valid c w0) (k : Nat) (hk : k < s.elems.length)
    (wTarget : Nat) (idx : Nat → Nat)
    (hT : ctx.b.HasLine (idx k) (efIff (varAt (s.elems[k]'hk)) (varAt wTarget)))
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length), j ≠ k →
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt w0))) :
    (efSumSingleTerm ctx gw0 hs k hk wTarget idx hT hZ).stepDelta ≤
        (s.elems.length + 1) * cRuleStep ∧
      (efSumSingleTerm ctx gw0 hs k hk wTarget idx hT hZ).symDelta ≤
        (s.elems.length + 1) * cRuleSym := by
  dsimp only [efSumSingleTerm, WirePushed.cast]
  exact efSumConstMult_bounds ctx gw0 wTarget hs _ _ idx _

/-- Step-and-symbol-bounded intermediate proof result for `WireCtx`. -/
private structure AtlasRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula (n + (ext0 + c.gates.length)))
    (S Y : Nat) where
  w : WirePushed ctx φ
  hs : w.stepDelta ≤ S
  hy : w.symDelta ≤ Y

private def AtlasRes.bind {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    {S1 Y1 S2 Y2 : Nat} (p : AtlasRes ctx φ S1 Y1) (q : AtlasRes p.w.out ψ S2 Y2)
    (S' Y' : Nat) (hS : S1 + S2 ≤ S') (hY : Y1 + Y2 ≤ Y') :
    AtlasRes ctx ψ S' Y' where
  w := p.w.bind q.w
  hs := by change p.w.stepDelta + q.w.stepDelta ≤ S'; have := p.hs; have := q.hs; omega
  hy := by change p.w.symDelta + q.w.symDelta ≤ Y'; have := p.hy; have := q.hy; omega

private def AtlasRes.widen {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    {S Y S' Y' : Nat} (p : AtlasRes ctx φ S Y) (hS : S ≤ S') (hY : Y ≤ Y') :
    AtlasRes ctx φ S' Y' where
  w := p.w
  hs := le_trans p.hs hS
  hy := le_trans p.hy hY

private def efSumTwoTermsAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    (t1 t2 : Nat) :
    (s : WireSum) → s.Valid c w0 → (k1 k2 : Nat) → (h12 : k1 < k2) → (hk2 : k2 < s.elems.length) →
    (idx : Nat → Nat) →
    ctx.b.HasLine (idx k1) (efIff (varAt (s.elems[k1]'(by omega))) (varAt t1)) →
    ctx.b.HasLine (idx k2) (efIff (varAt (s.elems[k2]'(by omega))) (varAt t2)) →
    (∀ (j : Nat) (hj : j < s.elems.length), j ≠ k1 → j ≠ k2 →
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt w0))) →
    AtlasRes ctx (efIff (varAt s.out) (efXor (varAt t1) (varAt t2)))
      ((s.elems.length + 1) * cRuleStep) ((s.elems.length + 1) * cRuleSym)
  | .nil _, _, _, _, _, hk2, _, _, _, _ => by simp [WireSum.elems] at hk2
  | .cons h t o r, ⟨ht, hg, hr⟩, k1, k2, h12, hk2, idx, hEq1, hEq2, hZ =>
      have gw : IsGateAt c o (.xor h r.out) := by simpa only [ht] using hg
      if hk1_0 : k1 = 0 then
        have hlenR : k2 - 1 < r.elems.length := by simp [WireSum.elems] at hk2; omega
        have hk2_pos : k2 ≠ 0 := by omega
        let rS := efSumSingleTerm ctx gw0 hr (k2 - 1) hlenR t2 (fun j => idx (j + 1))
          (by
            have h0eq : (WireSum.cons h t o r).elems[k2]'hk2 = r.elems[k2 - 1]'hlenR := by
              cases k2 with
              | zero => contradiction
              | succ k2' => rfl
            have hidx : idx k2 = idx ((k2 - 1) + 1) := by
              congr 1; omega
            exact hidx ▸ h0eq ▸ hEq2)
          (fun j hj hne => by
            have hj1 : j + 1 < (WireSum.cons h t o r).elems.length := by
              simp only [WireSum.elems, List.length_cons]; omega
            exact hZ (j + 1) hj1 (by omega) (by omega))
        let rU := efUnfoldGate rS.out gw
        let h1' : rU.out.b.HasLine (idx 0) (efIff (varAt h) (varAt t1)) :=
          have hidx : idx 0 = idx k1 := congrArg idx hk1_0.symm
          have hvar : varAt ((WireSum.cons h t o r).elems[k1]'(by omega)) =
              varAt (N := n + (ext0 + c.gates.length)) h := by
            congr 1
            have : ∀ m, m = 0 → ∀ hm : m < (WireSum.cons h t o r).elems.length,
                (WireSum.cons h t o r).elems[m]'hm = h := by
              rintro _ rfl _; rfl
            exact this k1 hk1_0 (by omega)
          hidx ▸ (by
            have h0 := rU.preserve (rS.preserve hEq1)
            dsimp only [EFBuilder.HasLine] at h0 ⊢
            rw [← hvar]
            exact h0)
        let rCg := efFormXorCongr rU.out h1' (rU.preserve rS.hasTarget)
          (by simp) (by simp) (by simp) (by simp)
        let rT := efFormIffTrans rCg.out (rCg.preserve rU.hasTarget) rCg.hasTarget
          (by simp) (by simp) (by simp)
        let hbS := efSumSingleTerm_bounds ctx gw0 hr (k2 - 1) hlenR t2 (fun j => idx (j + 1))
          (by
            have h0eq : (WireSum.cons h t o r).elems[k2]'hk2 = r.elems[k2 - 1]'hlenR := by
              cases k2 with
              | zero => contradiction
              | succ k2' => rfl
            have hidx : idx k2 = idx ((k2 - 1) + 1) := by
              congr 1; omega
            exact hidx ▸ h0eq ▸ hEq2)
          (fun j hj hne => by
            have hj1 : j + 1 < (WireSum.cons h t o r).elems.length := by
              simp only [WireSum.elems, List.length_cons]; omega
            exact hZ (j + 1) hj1 (by omega) (by omega))
        { w := rS.bind (rU.bind (rCg.bind rT))
          hs := by
            have h1 : rS.stepDelta ≤ (r.elems.length + 1) * cRuleStep := hbS.1
            have hsc : cSchemaStep + cSchemaStep ≤ cRuleStep := by dsimp only [cRuleStep]; omega
            have hid : (r.elems.length + 1) * cRuleStep + cRuleStep =
                ((WireSum.cons h t o r).elems.length + 1) * cRuleStep := by
              simp only [WireSum.elems, List.length_cons]; ring
            change rS.stepDelta + (0 + (cSchemaStep + cSchemaStep)) ≤ _
            omega
          hy := by
            have h1 : rS.symDelta ≤ (r.elems.length + 1) * cRuleSym := hbS.2
            have hsc : cWireSym + cWireSym ≤ cRuleSym := by dsimp only [cRuleSym]; omega
            have hid : (r.elems.length + 1) * cRuleSym + cRuleSym =
                ((WireSum.cons h t o r).elems.length + 1) * cRuleSym := by
              simp only [WireSum.elems, List.length_cons]; ring
            change rS.symDelta + (0 + (cWireSym + cWireSym)) ≤ _
            omega }
      else
        have h12' : k1 - 1 < k2 - 1 := by omega
        have hk2' : k2 - 1 < r.elems.length := by simp [WireSum.elems] at hk2; omega
        have hk2_pos : k2 ≠ 0 := by omega
        let rTail := efSumTwoTermsAux ctx gw0 t1 t2 r hr (k1 - 1) (k2 - 1) h12' hk2'
          (fun j => idx (j + 1))
          (by
            have h0eq : (WireSum.cons h t o r).elems[k1]'(by omega) = r.elems[k1 - 1]'(by omega) := by
              cases k1 with
              | zero => contradiction
              | succ k1' => rfl
            have hidx : idx k1 = idx ((k1 - 1) + 1) := by congr 1; omega
            exact hidx ▸ h0eq ▸ hEq1)
          (by
            have h0eq : (WireSum.cons h t o r).elems[k2]'hk2 = r.elems[k2 - 1]'hk2' := by
              cases k2 with
              | zero => contradiction
              | succ k2' => rfl
            have hidx : idx k2 = idx ((k2 - 1) + 1) := by congr 1; omega
            exact hidx ▸ h0eq ▸ hEq2)
          (fun j hj hne1 hne2 => by
            have hj1 : j + 1 < (WireSum.cons h t o r).elems.length := by
              simp only [WireSum.elems, List.length_cons]; omega
            exact hZ (j + 1) hj1 (by omega) (by omega))
        let rU0 := efUnfoldGate rTail.w.out gw0
        let rUw := efUnfoldGate rU0.out gw
        have hHead : rUw.out.b.HasLine (idx 0) (efIff (varAt h) (varAt w0)) := by
          simpa [WireSum.elems] using rUw.preserve (rU0.preserve (rTail.w.preserve
            (hZ 0 (by simp [WireSum.elems]) (by omega) (by omega))))
        let rH0 := efFormIffTrans rUw.out hHead (rUw.preserve rU0.hasTarget)
          (by simp) (by simp) (by simp)
        let rCg := efFormXorCongr rH0.out rH0.hasTarget
          (rH0.preserve (rUw.preserve (rU0.preserve rTail.w.hasTarget)))
          (by simp) (by simp) (by simp) (by simp)
        let rZL := efFormXorZeroLeft rCg.out (efXor (varAt t1) (varAt t2)) (by simp)
        let rT1 := efFormIffTrans rZL.out (rZL.preserve (rCg.preserve (rH0.preserve rUw.hasTarget)))
          (rZL.preserve rCg.hasTarget) (by simp) (by simp) (by simp)
        let rT2 := efFormIffTrans rT1.out rT1.hasTarget (rT1.preserve rZL.hasTarget)
          (by simp) (by simp) (by simp)
        { w := rTail.w.bind (rU0.bind (rUw.bind (rH0.bind (rCg.bind (rZL.bind (rT1.bind rT2))))))
          hs := by
            have h1 : rTail.w.stepDelta ≤ (r.elems.length + 1) * cRuleStep := rTail.hs
            have hsc : 5 * cSchemaStep ≤ cRuleStep := by dsimp only [cRuleStep]; omega
            have hid : (r.elems.length + 1) * cRuleStep + cRuleStep =
                ((WireSum.cons h t o r).elems.length + 1) * cRuleStep := by
              simp only [WireSum.elems, List.length_cons]; ring
            change rTail.w.stepDelta + (0 + (0 + (cSchemaStep + (cSchemaStep +
              (cSchemaStep + (cSchemaStep + cSchemaStep)))))) ≤ _
            omega
          hy := by
            have h1 : rTail.w.symDelta ≤ (r.elems.length + 1) * cRuleSym := rTail.hy
            have hsc : 5 * cWireSym ≤ cRuleSym := by dsimp only [cRuleSym]; omega
            have hid : (r.elems.length + 1) * cRuleSym + cRuleSym =
                ((WireSum.cons h t o r).elems.length + 1) * cRuleSym := by
              simp only [WireSum.elems, List.length_cons]; ring
            change rTail.w.symDelta + (0 + (0 + (cWireSym + (cWireSym +
              (cWireSym + (cWireSym + cWireSym)))))) ≤ _
            omega }

/-- From `s.Valid c w0` with `k1 < k2 < s.elems.length`, `s.elems[k1] ↔ varAt t1`,
`s.elems[k2] ↔ varAt t2`, and all other terms `↔ varAt w0`, derive `varAt s.out ↔ t1 ⊕ t2`. -/
def efSumTwoTerms {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    (t1 t2 : Nat) {s : WireSum} (hs : s.Valid c w0)
    (k1 k2 : Nat) (h12 : k1 < k2) (hk2 : k2 < s.elems.length)
    (idx : Nat → Nat)
    (hEq1 : ctx.b.HasLine (idx k1) (efIff (varAt (s.elems[k1]'(by omega))) (varAt t1)))
    (hEq2 : ctx.b.HasLine (idx k2) (efIff (varAt (s.elems[k2]'(by omega))) (varAt t2)))
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length), j ≠ k1 → j ≠ k2 →
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt w0))) :
    WirePushed ctx (efIff (varAt s.out) (efXor (varAt t1) (varAt t2))) :=
  (efSumTwoTermsAux ctx gw0 t1 t2 s hs k1 k2 h12 hk2 idx hEq1 hEq2 hZ).w

/-- Step and symbol bounds for `efSumTwoTerms`. -/
theorem efSumTwoTerms_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 : Nat} (gw0 : IsGateAt c w0 .const0)
    (t1 t2 : Nat) {s : WireSum} (hs : s.Valid c w0)
    (k1 k2 : Nat) (h12 : k1 < k2) (hk2 : k2 < s.elems.length)
    (idx : Nat → Nat)
    (hEq1 : ctx.b.HasLine (idx k1) (efIff (varAt (s.elems[k1]'(by omega))) (varAt t1)))
    (hEq2 : ctx.b.HasLine (idx k2) (efIff (varAt (s.elems[k2]'(by omega))) (varAt t2)))
    (hZ : ∀ (j : Nat) (hj : j < s.elems.length), j ≠ k1 → j ≠ k2 →
      ctx.b.HasLine (idx j) (efIff (varAt (s.elems[j]'hj)) (varAt w0))) :
    (efSumTwoTerms ctx gw0 t1 t2 hs k1 k2 h12 hk2 idx hEq1 hEq2 hZ).stepDelta ≤
        (s.elems.length + 1) * cRuleStep ∧
      (efSumTwoTerms ctx gw0 t1 t2 hs k1 k2 h12 hk2 idx hEq1 hEq2 hZ).symDelta ≤
        (s.elems.length + 1) * cRuleSym :=
  let r := efSumTwoTermsAux ctx gw0 t1 t2 s hs k1 k2 h12 hk2 idx hEq1 hEq2 hZ
  ⟨r.hs, r.hy⟩

private def efSumAppendZeroAux {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 lastW iZ : Nat} (gw0 : IsGateAt c w0 .const0)
    (hZ : ctx.b.HasLine iZ (efIff (varAt lastW) (varAt w0))) :
    (s1 s2 : WireSum) → s1.Valid c w0 → s2.Valid c w0 →
    s2.elems = s1.elems ++ [lastW] →
    AtlasRes ctx (efIff (varAt s1.out) (varAt s2.out))
      ((s1.elems.length + 2) * cRuleStep) ((s1.elems.length + 2) * cRuleSym)
  | .nil z1, .nil z2, _, _, heq => by simp [WireSum.elems] at heq
  | .nil z1, .cons h2 t2 o2 r2, hz1, ⟨ht2, hg2, hr2⟩, heq => by
      simp only [WireSum.elems, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hr2nil⟩
      have hlen0 : r2.elems = [] := hr2nil
      have hr2Z : ∀ (j : Nat) (hj : j < r2.elems.length),
          ctx.b.HasLine iZ (efIff (varAt (r2.elems[j]'hj)) (varAt w0)) := fun j hj => by
        rw [hlen0] at hj; simp at hj
      let rSumR := efSumAllZero ctx gw0 hr2 (fun _ => iZ) hr2Z
      let rU0 := efUnfoldGate rSumR.out gw0
      let rU2 := efUnfoldGate rU0.out (by simpa only [ht2] using hg2 : IsGateAt c o2 (.xor h2 r2.out))
      let rH := efFormIffTrans rU2.out (rU2.preserve (rU0.preserve (rSumR.preserve hZ)))
        (rU2.preserve rU0.hasTarget) (by simp) (by simp) (by simp)
      let rR := efFormIffTrans rH.out (rH.preserve (rU2.preserve rSumR.hasTarget))
        (rH.preserve (rU2.preserve rU0.hasTarget)) (by simp) (by simp) (by simp)
      let rCg := efFormXorCongr rR.out (rR.preserve rH.hasTarget) rR.hasTarget
        (by simp) (by simp) (by simp) (by simp)
      let rZR := efFormXorZeroRight rCg.out .falsum (by simp)
      let rT1 := efFormIffTrans rZR.out (rZR.preserve (rCg.preserve (rR.preserve (rH.preserve rU2.hasTarget))))
        (rZR.preserve rCg.hasTarget) (by simp) (by simp) (by simp)
      let rT2 := efFormIffTrans rT1.out rT1.hasTarget (rT1.preserve rZR.hasTarget) (by simp) (by simp) (by simp)
      let rS := efFormIffSymm rT2.out (rT2.preserve (rT1.preserve (rZR.preserve
        (rCg.preserve (rR.preserve (rH.preserve (rU2.preserve rU0.hasTarget))))))) (by simp) (by simp)
      let rF := efFormIffTrans rS.out (rS.preserve rT2.hasTarget) rS.hasTarget (by simp) (by simp) (by simp)
      let rSym := efFormIffSymm rF.out rF.hasTarget (by simp) (by simp)
      have hz1' : z1 = w0 := hz1
      exact {
        w := (rSumR.bind (rU0.bind (rU2.bind (rH.bind (rR.bind (rCg.bind (rZR.bind
          (rT1.bind (rT2.bind (rS.bind (rF.bind rSym))))))))))).cast (by rw [hz1']; rfl)
        hs := by
          have hb : rSumR.stepDelta ≤ (r2.elems.length + 1) * cRuleStep :=
            (efSumAllZero_bounds ctx gw0 hr2 (fun _ => iZ) hr2Z).1
          rw [hlen0] at hb
          have hsc : 9 * cSchemaStep ≤ cRuleStep := by dsimp only [cRuleStep]; omega
          have hid : cRuleStep + cRuleStep = (0 + 2) * cRuleStep := by ring
          change rSumR.stepDelta + (0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep +
            (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep + (cSchemaStep +
            cSchemaStep)))))))))) ≤ _
          simp only [WireSum.elems, List.length_nil, Nat.zero_add, Nat.one_mul] at hb ⊢
          omega
        hy := by
          have hb : rSumR.symDelta ≤ (r2.elems.length + 1) * cRuleSym :=
            (efSumAllZero_bounds ctx gw0 hr2 (fun _ => iZ) hr2Z).2
          rw [hlen0] at hb
          have hsc : 9 * cWireSym ≤ cRuleSym := by dsimp only [cRuleSym]; omega
          have hid : cRuleSym + cRuleSym = (0 + 2) * cRuleSym := by ring
          change rSumR.symDelta + (0 + (0 + (cWireSym + (cWireSym + (cWireSym +
            (cWireSym + (cWireSym + (cWireSym + (cWireSym + (cWireSym + cWireSym)))))))))) ≤ _
          simp only [WireSum.elems, List.length_nil, Nat.zero_add, Nat.one_mul] at hb ⊢
          omega }
  | .cons h1 t1 o1 r1, .nil z2, _, _, heq => by simp [WireSum.elems] at heq
  | .cons h1 t1 o1 r1, .cons h2 t2 o2 r2, ⟨ht1, hg1, hr1⟩, ⟨ht2, hg2, hr2⟩, heq =>
      have heq' : h2 = h1 ∧ r2.elems = r1.elems ++ [lastW] := by
        simpa [WireSum.elems] using heq
      let rTail := efSumAppendZeroAux ctx gw0 hZ r1 r2 hr1 hr2 heq'.2
      let rU1 := efUnfoldGate rTail.w.out (by simpa only [ht1] using hg1 : IsGateAt c o1 (.xor h1 r1.out))
      let rU2 := efUnfoldGate rU1.out (by simpa only [ht2, heq'.1] using hg2 : IsGateAt c o2 (.xor h1 r2.out))
      let rRef := efFormIffRefl rU2.out (varAt h1) (by simp)
      let rCg := efFormXorCongr rRef.out rRef.hasTarget
        (rRef.preserve (rU2.preserve (rU1.preserve rTail.w.hasTarget)))
        (by simp) (by simp) (by simp) (by simp)
      let rT1 := efFormIffTrans rCg.out
        (rCg.preserve (rRef.preserve (rU2.preserve rU1.hasTarget))) rCg.hasTarget
        (by simp) (by simp) (by simp)
      let rSym := efFormIffSymm rT1.out
        (rT1.preserve (rCg.preserve (rRef.preserve rU2.hasTarget)))
        (by simp) (by simp)
      let rT2 := efFormIffTrans rSym.out (rSym.preserve rT1.hasTarget) rSym.hasTarget
        (by simp) (by simp) (by simp)
      { w := rTail.w.bind (rU1.bind (rU2.bind (rRef.bind (rCg.bind (rT1.bind (rSym.bind rT2))))))
        hs := by
          have hTailS : rTail.w.stepDelta ≤ (r1.elems.length + 2) * cRuleStep := rTail.hs
          have hsc : 5 * cSchemaStep ≤ cRuleStep := by dsimp only [cRuleStep]; omega
          have hid : (r1.elems.length + 2) * cRuleStep + cRuleStep =
              ((WireSum.cons h1 t1 o1 r1).elems.length + 2) * cRuleStep := by
            simp only [WireSum.elems, List.length_cons]; ring
          change rTail.w.stepDelta + (0 + (0 + (cSchemaStep + (cSchemaStep + (cSchemaStep +
            (cSchemaStep + cSchemaStep)))))) ≤ _
          omega
        hy := by
          have hTailY : rTail.w.symDelta ≤ (r1.elems.length + 2) * cRuleSym := rTail.hy
          have hsc : 5 * cWireSym ≤ cRuleSym := by dsimp only [cRuleSym]; omega
          have hid : (r1.elems.length + 2) * cRuleSym + cRuleSym =
              ((WireSum.cons h1 t1 o1 r1).elems.length + 2) * cRuleSym := by
            simp only [WireSum.elems, List.length_cons]; ring
          change rTail.w.symDelta + (0 + (0 + (cWireSym + (cWireSym + (cWireSym +
            (cWireSym + cWireSym)))))) ≤ _
          omega }

/-- Equate `s1.out` (`headW :: rest`) to `headW ⊕ s2.out` when `s2.elems = rest ++ [lastW]`
and `lastW ↔ w0`. -/
def efSumTailShift {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 headW lastW iZ : Nat} (gw0 : IsGateAt c w0 .const0)
    {s1 s2 : WireSum} (hs1 : s1.Valid c w0) (hs2 : s2.Valid c w0) (rest : List Nat)
    (he1 : s1.elems = headW :: rest) (he2 : s2.elems = rest ++ [lastW])
    (hZ : ctx.b.HasLine iZ (efIff (varAt lastW) (varAt w0))) :
    WirePushed ctx (efIff (varAt s1.out) (efXor (varAt headW) (varAt s2.out))) :=
  match s1, hs1, he1 with
  | .nil _, _, he1 => by simp [WireSum.elems] at he1
  | .cons h t o r, ⟨ht, hg, hr⟩, he1 =>
      have hh : h = headW := by simp [WireSum.elems] at he1; exact he1.1
      have hrest : r.elems = rest := by simp [WireSum.elems] at he1; exact he1.2
      let rApp := efSumAppendZeroAux ctx gw0 hZ r s2 hr hs2 (by rw [hrest, he2])
      let rU := efUnfoldGate rApp.w.out
        (by simpa only [ht, hh] using hg : IsGateAt c o (.xor headW r.out))
      let rRef := efFormIffRefl rU.out (varAt headW) (by simp)
      let rCg := efFormXorCongr rRef.out rRef.hasTarget (rRef.preserve (rU.preserve rApp.w.hasTarget))
        (by simp) (by simp) (by simp) (by simp)
      let rT := efFormIffTrans rCg.out (rCg.preserve (rRef.preserve rU.hasTarget)) rCg.hasTarget
        (by simp) (by simp) (by simp)
      (rApp.w.bind (rU.bind (rRef.bind (rCg.bind rT)))).weaken
        ((rest.length + 3) * cRuleStep) ((rest.length + 3) * cRuleSym)
        (by have h1 : rApp.w.stepDelta ≤ (r.elems.length + 2) * cRuleStep := rApp.hs
            have hsc : 3 * cSchemaStep ≤ cRuleStep := by dsimp only [cRuleStep]; omega
            have hlen : (r.elems.length + 2) * cRuleStep = (rest.length + 2) * cRuleStep :=
              congrArg (fun l => (l.length + 2) * cRuleStep) hrest
            have hid : (rest.length + 2) * cRuleStep + cRuleStep =
                (rest.length + 3) * cRuleStep := by ring
            change rApp.w.stepDelta + (0 + (cSchemaStep + (cSchemaStep + cSchemaStep))) ≤ _
            omega)
        (by have h1 : rApp.w.symDelta ≤ (r.elems.length + 2) * cRuleSym := rApp.hy
            have hsc : 3 * cWireSym ≤ cRuleSym := by dsimp only [cRuleSym]; omega
            have hlen : (r.elems.length + 2) * cRuleSym = (rest.length + 2) * cRuleSym :=
              congrArg (fun l => (l.length + 2) * cRuleSym) hrest
            have hid : (rest.length + 2) * cRuleSym + cRuleSym =
                (rest.length + 3) * cRuleSym := by ring
            change rApp.w.symDelta + (0 + (cWireSym + (cWireSym + cWireSym))) ≤ _
            omega)

/-- Step and symbol bounds for `efSumTailShift`. -/
theorem efSumTailShift_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 headW lastW iZ : Nat} (gw0 : IsGateAt c w0 .const0)
    {s1 s2 : WireSum} (hs1 : s1.Valid c w0) (hs2 : s2.Valid c w0) (rest : List Nat)
    (he1 : s1.elems = headW :: rest) (he2 : s2.elems = rest ++ [lastW])
    (hZ : ctx.b.HasLine iZ (efIff (varAt lastW) (varAt w0))) :
    (efSumTailShift ctx gw0 hs1 hs2 rest he1 he2 hZ).stepDelta ≤ (rest.length + 3) * cRuleStep ∧
      (efSumTailShift ctx gw0 hs1 hs2 rest he1 he2 hZ).symDelta ≤ (rest.length + 3) * cRuleSym := by
  dsimp only [efSumTailShift]
  split
  · contradiction
  · exact ⟨le_rfl, le_rfl⟩

/-- Convert a `Fin K → Nat` wire array to `List Nat`. -/
def finList {K : Nat} (f : Fin K → Nat) : List Nat :=
  List.ofFn f

/-- Length of `finList f` is `K`. -/
@[simp] lemma finList_length {K : Nat} (f : Fin K → Nat) : (finList f).length = K := by
  simp [finList]

/-- Uniform elementwise bound for `finList f`. -/
lemma finList_mem_lt {K M : Nat} (f : Fin K → Nat) (hf : ∀ i, f i < M) :
    ∀ w ∈ finList f, w < M := by
  intro w hw
  simp only [finList, List.mem_ofFn] at hw
  rcases hw with ⟨i, rfl⟩
  exact hf i

/-- Indexing `finList f` recovers `f`. -/
lemma finList_getD {K : Nat} (f : Fin K → Nat) (j : Nat) (hj : j < K) :
    (finList f).getD j 0 = f ⟨j, hj⟩ := by
  simp [finList, List.getD_eq_getElem?_getD, hj]

/-- State-independent inner product bundle `∑_j (xs[j] ∧ ys[j])` valid inside `c`. -/
structure DotVecAt {N₀ : Nat} (c : CircBuilder N₀) (wZero : Nat) (xs ys : List Nat) where
  prods : List Nat
  sum : WireSum
  lenEq : prods.length = xs.length
  gatesOk : ∀ (j : Nat) (hj : j < prods.length),
    IsGateAt c (prods[j]'hj) (.and (xs.getD j 0) (ys.getD j 0))
  sumValid : sum.Valid c wZero
  sumElems : sum.elems = prods
  outLt : sum.out < c.numWires

/-- Monotonicity of `DotVecAt` along `CircExtends`. -/
def DotVecAt.mono {N₀ : Nat} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    {wZero : Nat} {xs ys : List Nat} (d : DotVecAt c wZero xs ys) :
    DotVecAt c' wZero xs ys where
  prods := d.prods
  sum := d.sum
  lenEq := d.lenEq
  gatesOk := fun j hj => (d.gatesOk j hj).mono hc
  sumValid := WireSum.mono hc d.sumValid
  sumElems := d.sumElems
  outLt := hc.lt_numWires d.outLt

/-- Package a `DotVecAt` into a `DotVecRes c wZero xs ys` for calling `efDotVecCongr`. -/
def DotVecAt.toRes {N₀ : Nat} {c : CircBuilder N₀} {wZero : Nat} {xs ys : List Nat}
    (d : DotVecAt c wZero xs ys) : DotVecRes c wZero xs ys where
  cOut := c
  prods := d.prods
  sum := d.sum
  extendsC := CircExtends.refl c
  lenEq := d.lenEq
  gatesOk := d.gatesOk
  sumValid := d.sumValid
  sumElems := d.sumElems
  outLt := d.outLt
  gatesBound := by omega

/-- Convert a fresh `DotVecRes` to `DotVecAt d.cOut`. -/
def DotVecRes.toAt {N₀ : Nat} {c : CircBuilder N₀} {wZero : Nat} {xs ys : List Nat}
    (d : DotVecRes c wZero xs ys) : DotVecAt d.cOut wZero xs ys where
  prods := d.prods
  sum := d.sum
  lenEq := d.lenEq
  gatesOk := d.gatesOk
  sumValid := d.sumValid
  sumElems := d.sumElems
  outLt := d.outLt

/-- Built wire vector-matrix product `a * X` inside `cOut`. -/
structure Z2MatVecRes {N₀ R C : Nat} (c : CircBuilder N₀) (w0 w1 : Nat)
    (a : Fin R → Nat) (X : Fin R → Fin C → ZMod 2) where
  cOut : CircBuilder N₀
  ext : CircExtends c cOut
  cols : ∀ u : Fin C, DotVecAt cOut w0 (finList a) (finList fun r => z2Wire w0 w1 (X r u))
  gatesBound : cOut.gates.length ≤ c.gates.length + C * (3 * R + 1)

private structure Z2MatVecAuxRes {N₀ R C : Nat} (c : CircBuilder N₀) (w0 w1 : Nat)
    (a : Fin R → Nat) (X : Fin R → Fin C → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends c cOut
  cols : ∀ u : Fin C, u.val < m →
    DotVecAt cOut w0 (finList a) (finList fun r => z2Wire w0 w1 (X r u))
  gatesBound : cOut.gates.length ≤ c.gates.length + m * (3 * R + 1)

private def circZ2MatVecAux {N₀ R C : Nat} (c : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < c.numWires) (hw1 : w1 < c.numWires)
    (a : Fin R → Nat) (ha : ∀ r, a r < c.numWires) (X : Fin R → Fin C → ZMod 2) :
    (m : Nat) → m ≤ C → Z2MatVecAuxRes c w0 w1 a X m
  | 0, _ =>
      { cOut := c
        ext := CircExtends.refl c
        cols := fun _ hu => by omega
        gatesBound := by simp }
  | m + 1, hm =>
      let ih := circZ2MatVecAux c w0 w1 hw0 hw1 a ha X m (Nat.le_of_succ_le hm)
      let um : Fin C := ⟨m, hm⟩
      let d := circDotVec ih.cOut w0 (ih.ext.lt_numWires hw0)
        (finList a) (finList fun r => z2Wire w0 w1 (X r um))
        (by simp)
        (finList_mem_lt a fun r => ih.ext.lt_numWires (ha r))
        (finList_mem_lt _ fun r => ih.ext.lt_numWires (z2Wire_lt hw0 hw1 (X r um)))
      { cOut := d.cOut
        ext := ih.ext.trans d.extendsC
        cols := fun u hu =>
          if hum : u.val = m then
            have hu_eq : u = um := Fin.ext hum
            hu_eq ▸ d.toAt
          else
            (ih.cols u (by omega)).mono d.extendsC
        gatesBound := by
          have h1 := ih.gatesBound
          have h2 := d.gatesBound
          simp only [finList_length] at h2
          rw [Nat.succ_mul]
          omega }

/-- Build the vector-matrix product `a * X` in `c`, adding `≤ C * (3 * R + 1)` gates. -/
def circZ2MatVec {N₀ R C : Nat} (c : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < c.numWires) (hw1 : w1 < c.numWires)
    (a : Fin R → Nat) (ha : ∀ r, a r < c.numWires) (X : Fin R → Fin C → ZMod 2) :
    Z2MatVecRes c w0 w1 a X :=
  let r := circZ2MatVecAux c w0 w1 hw0 hw1 a ha X C le_rfl
  { cOut := r.cOut
    ext := r.ext
    cols := fun u => r.cols u u.isLt
    gatesBound := r.gatesBound }

/-- Re-anchor an already-built `Z2MatVecRes` onto any extending `CircBuilder cCur`. -/
def Z2MatVecRes.liftTo {N₀ R C : Nat} {cInit : CircBuilder N₀} {w0 w1 : Nat}
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    (mv : Z2MatVecRes cInit w0 w1 a X) (cCur : CircBuilder N₀) (hExt : CircExtends mv.cOut cCur) :
    Z2MatVecRes cCur w0 w1 a X where
  cOut := cCur
  ext := CircExtends.refl cCur
  cols := fun u => (mv.cols u).mono hExt
  gatesBound := by omega

/-- Column output wires are unchanged by `Z2MatVecRes.liftTo`. -/
@[simp] theorem Z2MatVecRes.liftTo_col_out {N₀ R C : Nat} {cInit : CircBuilder N₀} {w0 w1 : Nat}
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    (mv : Z2MatVecRes cInit w0 w1 a X) (cCur : CircBuilder N₀) (hExt : CircExtends mv.cOut cCur)
    (u : Fin C) :
    ((mv.liftTo cCur hExt).cols u).sum.out = (mv.cols u).sum.out := rfl

/-- Built `(a * X) · y` product together with its transposed `WireGrid R` for scalar collapse. -/
structure Z2GridMulRes {N₀ R C : Nat} (c : CircBuilder N₀) (w0 w1 : Nat)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    (mv : Z2MatVecRes c w0 w1 a X) (y : Fin C → ZMod 2) where
  cOut : CircBuilder N₀
  ext : CircExtends mv.cOut cOut
  finalDot : DotVecAt cOut w0 (finList fun u => (mv.cols u).sum.out)
    (finList fun u => z2Wire w0 w1 (y u))
  rowTerms : List (List Nat)
  grid : WireGrid R
  gridValid : grid.Valid cOut w0
  rowTermsLen : rowTerms.length = C
  rowTermsInnerLen : ∀ r ∈ rowTerms, r.length = R
  rowTermsGate : ∀ (u : Fin C) (r : Fin R) (hu : u.val < rowTerms.length)
      (hr : r.val < (rowTerms[u.val]'hu).length),
    let row := rowTerms[u.val]'hu
    IsGateAt cOut (row[r.val]'hr)
      (.and ((mv.cols u).sum.elems[r.val]'(by
          rw [(mv.cols u).sumElems, (mv.cols u).lenEq, finList_length]; exact r.isLt))
        (z2Wire w0 w1 (y u)))
  gridRowElems : grid.rowSums.map WireSum.elems = rowTerms
  gridColsLen : grid.cols.length = R
  gridColElems : ∀ (j : Nat) (_hj : j < grid.cols.length),
    grid.cols[j].elems = rowTerms.map (fun r => r.getD j w0)
  gatesBound : cOut.gates.length ≤ mv.cOut.gates.length + C * (4 * R + 5) + 3 * R + 2

private def circZ2GridRows {N₀ R C : Nat} (c : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < c.numWires) (hw1 : w1 < c.numWires)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    (mv : Z2MatVecRes c w0 w1 a X) (y : Fin C → ZMod 2) :
    (m : Nat) → m ≤ C →
      Σ' (cb : CircBuilder N₀) (rows : List (List Nat)),
        CircExtends mv.cOut cb ∧ rows.length = m ∧ (∀ r ∈ rows, r.length = R) ∧
        (∀ r ∈ rows, ∀ w ∈ r, w < cb.numWires) ∧
        (∀ (u : Fin C) (r : Fin R) (hu : u.val < rows.length) (hr : r.val < (rows[u.val]'hu).length),
          let row := rows[u.val]'hu
          IsGateAt cb (row[r.val]'hr)
            (.and ((mv.cols u).sum.elems[r.val]'(by
                rw [(mv.cols u).sumElems, (mv.cols u).lenEq, finList_length]; exact r.isLt))
              (z2Wire w0 w1 (y u)))) ∧
        cb.gates.length ≤ mv.cOut.gates.length + m * R
  | 0, _ => ⟨mv.cOut, [], CircExtends.refl _, rfl, (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ _ hu _ => nomatch hu), by simp⟩
  | m + 1, hm =>
      let ih := circZ2GridRows c w0 w1 hw0 hw1 mv y m (Nat.le_of_succ_le hm)
      let um : Fin C := ⟨m, hm⟩
      let pa := circPairAnd ih.1
        (mv.cols um).sum.elems
        (List.replicate R (z2Wire w0 w1 (y um)))
        (by rw [(mv.cols um).sumElems, (mv.cols um).lenEq]; simp)
        (fun w hw => by
          rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
          have hj' : j < (mv.cols um).prods.length := by rw [← (mv.cols um).sumElems]; exact hj
          have hg := (mv.cols um).gatesOk j hj'
          rw [List.getElem_of_eq (mv.cols um).sumElems]
          exact ih.2.2.1.lt_numWires hg.lt)
        (fun w hw => by
          rw [(List.mem_replicate.mp hw).2]
          exact ih.2.2.1.lt_numWires (z2Wire_lt (mv.ext.lt_numWires hw0) (mv.ext.lt_numWires hw1) _))
      let cb' := pa.cOut
      have hext : CircExtends ih.1 cb' := pa.extendsC
      ⟨cb', ih.2.1 ++ [pa.prods], ih.2.2.1.trans hext, by simp [ih.2.2.2.1],
        fun r hr => by
          rcases List.mem_append.mp hr with hr1 | hr2
          · exact ih.2.2.2.2.1 r hr1
          · rw [List.mem_singleton.mp hr2, pa.lenEq, (mv.cols um).sumElems, (mv.cols um).lenEq]; simp,
        fun r hr w hw => by
          rcases List.mem_append.mp hr with hr1 | hr2
          · exact hext.lt_numWires (ih.2.2.2.2.2.1 r hr1 w hw)
          · rw [List.mem_singleton.mp hr2] at hw; exact pa.prodsLt w hw,
        fun u r hu hr => by
          by_cases hul : u.val < m
          · have hu1 : u.val < ih.2.1.length := by rw [ih.2.2.2.1]; exact hul
            let rows' := ih.2.1 ++ [pa.prods]
            have hget : rows'[u.val]'hu = ih.2.1[u.val]'hu1 :=
              List.getElem_append_left hu1
            let row := rows'[u.val]'hu
            let row0 := ih.2.1[u.val]'hu1
            have hr1 : r.val < row0.length := by
              change r.val < row.length at hr
              simpa [row, row0, hget] using hr
            have helem : row[r.val]'hr = row0[r.val]'hr1 := by
              simp only [row, row0, hget]
            change IsGateAt cb' (row[r.val]'hr) _
            rw [helem]
            exact (ih.2.2.2.2.2.2.1 u r hu1 hr1).mono hext
          · have hum : u.val = m := by simp [ih.2.2.2.1] at hu; omega
            have hu_eq : u = um := Fin.ext hum
            subst hu_eq
            let rows' := ih.2.1 ++ [pa.prods]
            let row := rows'[um.val]'hu
            have hget : row = pa.prods := by
              dsimp only [row, rows']
              rw [List.getElem_append_right (by rw [ih.2.2.2.1])]
              simp [ih.2.2.2.1]
            have hrp : r.val < pa.prods.length := by
              change r.val < row.length at hr
              simpa [hget] using hr
            have hpa := pa.gatesOk r.val hrp
            have hgetElem : row[r.val]'hr = pa.prods[r.val]'hrp := by
              simp [hget]
            have h1 : (mv.cols um).sum.elems.getD r.val 0 =
                (mv.cols um).sum.elems[r.val]'(by
                  rw [(mv.cols um).sumElems, (mv.cols um).lenEq, finList_length]; exact r.isLt) := by
              simp [List.getD_eq_getElem?_getD, (mv.cols um).sumElems, (mv.cols um).lenEq]
            have h2 : (List.replicate R (z2Wire w0 w1 (y um))).getD r.val 0 = z2Wire w0 w1 (y um) := by
              simp [List.getD_eq_getElem?_getD, r.isLt]
            rw [h1, h2] at hpa
            change IsGateAt cb' (row[r.val]'hr) _
            rw [hgetElem]
            exact hpa,
        by
          have h1 := ih.2.2.2.2.2.2.2
          have h2 := pa.gatesBound
          have hlen : (mv.cols um).sum.elems.length = R := by
            rw [(mv.cols um).sumElems, (mv.cols um).lenEq]; simp
          rw [hlen] at h2
          dsimp only [cb']
          rw [Nat.succ_mul]; omega⟩

/-- Build `(a * X) · y` and its transposed `WireGrid R` atop `mv`. -/
def circZ2GridMul {N₀ R C : Nat} (c : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < c.numWires) (hw1 : w1 < c.numWires)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    (mv : Z2MatVecRes c w0 w1 a X) (y : Fin C → ZMod 2) :
    Z2GridMulRes c w0 w1 mv y :=
  let rr := circZ2GridRows c w0 w1 hw0 hw1 mv y C le_rfl
  let gr := circWireGrid rr.1 w0 (rr.2.2.1.lt_numWires (mv.ext.lt_numWires hw0)) R
    rr.2.1 rr.2.2.2.2.1 rr.2.2.2.2.2.1
  have hextGrid : CircExtends mv.cOut gr.cb := rr.2.2.1.trans gr.ext
  let fd := circDotVec gr.cb w0 (hextGrid.lt_numWires (mv.ext.lt_numWires hw0))
    (finList fun u => (mv.cols u).sum.out)
    (finList fun u => z2Wire w0 w1 (y u))
    (by simp)
    (finList_mem_lt _ fun u => hextGrid.lt_numWires (mv.cols u).outLt)
    (finList_mem_lt _ fun u => hextGrid.lt_numWires
      (z2Wire_lt (mv.ext.lt_numWires hw0) (mv.ext.lt_numWires hw1) _))
  { cOut := fd.cOut
    ext := hextGrid.trans fd.extendsC
    finalDot := fd.toAt
    rowTerms := rr.2.1
    grid := gr.grid
    gridValid := WireGrid.mono fd.extendsC gr.valid
    rowTermsLen := rr.2.2.2.1
    rowTermsInnerLen := rr.2.2.2.2.1
    rowTermsGate := fun u r hu hr => (rr.2.2.2.2.2.2.1 u r hu hr).mono (gr.ext.trans fd.extendsC)
    gridRowElems := gr.rowElems
    gridColsLen := gr.colsLen
    gridColElems := gr.colElems
    gatesBound := by
      have h1 := rr.2.2.2.2.2.2.2
      have h2 := gr.gatesLe
      have h3 := fd.gatesBound
      simp only [finList_length, rr.2.2.2.1] at h2 h3
      have hid : C * R + (C + 1) * (3 * R + 1) + (3 * C + 1) + C = C * (4 * R + 5) + 3 * R + 2 := by
        ring
      omega }

/-- Extract the row-total `WireSum` whose `.out` is `g.rowTotOut` and `.elems` is
`g.rowSums.map WireSum.out`. -/
def WireGrid.toRowSum {C : Nat} : WireGrid C → WireSum
  | .nil z _ _ => .nil z
  | .cons row oRow _ _ rest => .cons row.out rest.rowTotOut oRow rest.toRowSum

/-- `WireGrid.toRowSum` outputs `g.rowTotOut`. -/
@[simp] lemma WireGrid.toRowSum_out {C : Nat} :
    ∀ g : WireGrid C, g.toRowSum.out = g.rowTotOut
  | .nil _ _ _ => rfl
  | .cons _ _ _ _ _ => rfl

/-- `WireGrid.toRowSum` has elements `g.rowSums.map WireSum.out`. -/
@[simp] lemma WireGrid.toRowSum_elems {C : Nat} :
    ∀ g : WireGrid C, g.toRowSum.elems = g.rowSums.map WireSum.out
  | .nil _ _ _ => rfl
  | .cons _ _ _ _ rest => by simp [WireGrid.toRowSum, WireSum.elems, WireGrid.rowSums, rest.toRowSum_elems]

/-- `WireGrid.toRowSum` inherits `WireSum.Valid` from `g.Valid`. -/
lemma WireGrid.toRowSum_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    ∀ {g : WireGrid C}, g.Valid c wZero → g.toRowSum.Valid c wZero
  | .nil _ _ _, ⟨hz, _⟩ => hz
  | .cons _ _ _ _ rest, ⟨_, _, hg, _, _, _, _, _, hrest⟩ =>
      ⟨rest.toRowSum_out.symm, hg, WireGrid.toRowSum_valid hrest⟩

/-- Every row sum in a valid `WireGrid` is valid. -/
lemma WireGrid.rowSums_valid_of_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    ∀ {g : WireGrid C}, g.Valid c wZero → ∀ s ∈ g.rowSums, s.Valid c wZero
  | .nil _ _ _, _, _, hs => by cases hs
  | .cons row _ _ _ rest, ⟨hrow, _, _, _, _, _, _, _, hrest⟩, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hrow
      · exact WireGrid.rowSums_valid_of_valid hrest s hmem

/-- Every column sum in a valid `WireGrid` is valid. -/
lemma WireGrid.cols_valid_of_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    ∀ {g : WireGrid C} (_hg : g.Valid c wZero) (j : Nat) (hj : j < g.cols.length),
      (g.cols[j]'hj).Valid c wZero
  | .nil _ _ _, ⟨_, _, hcs, _, _⟩, j, hj => by
      simp [WireGrid.cols] at hj
      have hnil := hcs j (by simpa [WireGrid.cols] using hj)
      simp [WireGrid.cols, hnil, WireSum.Valid]
  | .cons row _ cols _ rest, ⟨_, _, _, hcl, _, hcs, _, _, hrest⟩, j, hj => by
      have hjC : j < C := by simpa [WireGrid.cols, hcl] using hj
      obtain ⟨_, h2, h3, _, hcolEq, hgate⟩ := hcs j hjC
      have hrestV := WireGrid.cols_valid_of_valid hrest j (by simpa [WireGrid.cols] using h3)
      have hget : (WireGrid.cons row _ cols _ rest).cols[j]'hj = cols[j]'h2 := rfl
      rw [hget, hcolEq]
      exact ⟨rfl, hgate, hrestV⟩

/-- Column-total `WireSum` of any valid `WireGrid` is valid. -/
lemma ltwColTot_valid_of_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    ∀ {g : WireGrid C}, g.Valid c wZero → g.colTot.Valid c wZero
  | .nil _ _ _, ⟨_, _, _, hct, _⟩ => hct
  | .cons _ _ _ _ _, ⟨_, _, _, _, _, _, hct, _, _⟩ => hct

/-- Column-total `WireSum` elements equal `g.cols.map WireSum.out`. -/
lemma ltwColTot_elems_of_valid {N₀ C : Nat} {c : CircBuilder N₀} {wZero : Nat} :
    ∀ {g : WireGrid C}, g.Valid c wZero → g.colTot.elems = g.cols.map WireSum.out
  | .nil _ _ _, ⟨_, _, _, _, hce⟩ => hce
  | .cons _ _ _ _ _, ⟨_, _, _, _, _, _, _, hce, _⟩ => hce

/-- Step and symbol delta equations for `efUnfoldGate`. -/
lemma efUnfoldGate_deltas {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w : Nat} {g : GateDef} (hw : IsGateAt c w g) :
    (efUnfoldGate ctx hw).stepDelta = 0 ∧ (efUnfoldGate ctx hw).symDelta = 0 :=
  ⟨rfl, rfl⟩

/-- Step and symbol delta equations for `efFormIffSymm`. -/
lemma efFormIffSymm_deltas {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ ψ : FregeFormula (n + (ext0 + c.gates.length))}
    {i : Nat} (hi : ctx.b.HasLine i (efIff φ ψ))
    (hφ : φ.formSize ≤ 41) (hψ : ψ.formSize ≤ 41) :
    (efFormIffSymm ctx hi hφ hψ).stepDelta = cSchemaStep ∧
      (efFormIffSymm ctx hi hφ hψ).symDelta = cWireSym := by
  dsimp only [efFormIffSymm, efWireApply1, efWireApply1M, WirePushed.weaken, cWireSym]
  exact ⟨rfl, rfl⟩

/-- Step and symbol delta equations for `efFormIffTrans`. -/
lemma efFormIffTrans_deltas {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ ψ χ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ ψ)) (h2 : ctx.b.HasLine i2 (efIff ψ χ))
    (hφ : φ.formSize ≤ 41) (hψ : ψ.formSize ≤ 41) (hχ : χ.formSize ≤ 41) :
    (efFormIffTrans ctx h1 h2 hφ hψ hχ).stepDelta = cSchemaStep ∧
      (efFormIffTrans ctx h1 h2 hφ hψ hχ).symDelta = cWireSym := by
  dsimp only [efFormIffTrans, efWireApply2, efWireApply2M, WirePushed.weaken, cWireSym]
  exact ⟨rfl, rfl⟩

private lemma cSchemaStep_le_cRuleStep : cSchemaStep ≤ cRuleStep := by
  dsimp only [cRuleStep]; omega

private lemma two_cSchemaStep_le_cRuleStep : 2 * cSchemaStep ≤ cRuleStep := by
  dsimp only [cRuleStep]; omega

private lemma three_cSchemaStep_le_cRuleStep : 3 * cSchemaStep ≤ cRuleStep := by
  dsimp only [cRuleStep]; omega

private lemma cWireSym_le_cRuleSym : cWireSym ≤ cRuleSym := by
  dsimp only [cRuleSym]; omega

private lemma two_cWireSym_le_cRuleSym : 2 * cWireSym ≤ cRuleSym := by
  dsimp only [cRuleSym]; omega

private lemma three_cWireSym_le_cRuleSym : 3 * cWireSym ≤ cRuleSym := by
  dsimp only [cRuleSym]; omega

/-- Result bundle for `efZ2GridRowLoop` avoiding nested `Σ'` types. -/
private structure Z2GridRowLoopRes {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (w0 w1 : Nat)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Nat → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasEq : ∀ (j : Nat), j < m → ∀ (hj1 : j < gm.grid.rowSums.length)
      (hj2 : j < gm.finalDot.sum.elems.length),
    ctxOut.b.HasLine (idxOut j)
      (efIff (varAt (gm.grid.rowSums[j]'hj1).out)
        (varAt (gm.finalDot.sum.elems[j]'hj2)))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * ((R + 3) * cRuleStep)
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * ((R + 3) * cRuleSym)

private def efZ2GridRowLoopStep {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c)
    (k : Nat) (hm : k + 1 ≤ C) (ih : Z2GridRowLoopRes ctx w0 w1 gm k) :
    Z2GridRowLoopRes ctx w0 w1 gm (k + 1) :=
  let uk : Fin C := ⟨k, hm⟩
  have hgv : gm.grid.Valid c w0 := WireGrid.mono hExt gm.gridValid
  have hrowLen : gm.grid.rowSums.length = C := by
    have h := congrArg List.length gm.gridRowElems
    simpa [gm.rowTermsLen] using h
  have hRowSumMem : k < gm.grid.rowSums.length := by rw [hrowLen]; exact hm
  let sRow := gm.grid.rowSums[k]'hRowSumMem
  have hsRowValid : sRow.Valid c w0 :=
    WireGrid.rowSums_valid_of_valid hgv sRow (List.getElem_mem hRowSumMem)
  have hsColValid : (mv.cols uk).sum.Valid c w0 :=
    WireSum.mono (gm.ext.trans hExt) (mv.cols uk).sumValid
  have hRowTermsK : k < gm.rowTerms.length := by rw [gm.rowTermsLen]; exact hm
  have hsElemsEq : sRow.elems = gm.rowTerms[k]'hRowTermsK := by
    have hk1 : k < (gm.grid.rowSums.map WireSum.elems).length := by
      rw [List.length_map, hrowLen]; exact hm
    have h := List.getElem_of_eq gm.gridRowElems hk1
    simpa [sRow] using h
  have hInnerLen : (gm.rowTerms[k]'hRowTermsK).length = R :=
    gm.rowTermsInnerLen _ (List.getElem_mem hRowTermsK)
  have hsRowElemsLen : sRow.elems.length = (mv.cols uk).sum.elems.length := by
    rw [hsElemsEq, hInnerLen, (mv.cols uk).sumElems, (mv.cols uk).lenEq, finList_length]
  let scaleIdx : Nat → Nat := fun j =>
    if hj : j < R then
      (efUnfoldGate ih.ctxOut ((gm.rowTermsGate uk ⟨j, hj⟩ hRowTermsK
        (by rw [hInnerLen]; exact hj)).mono hExt)).idx
    else 0
  have hScaleEq : ∀ (j : Nat) (hj : j < sRow.elems.length),
      ih.ctxOut.b.HasLine (scaleIdx j)
        (efIff (varAt (sRow.elems[j]'hj))
          (efAnd (varAt ((mv.cols uk).sum.elems[j]'(by omega)))
            (varAt (z2Wire w0 w1 (y uk))))) := fun j hj => by
    have hjR : j < R := by rw [hsElemsEq, hInnerLen] at hj; exact hj
    have helem : sRow.elems[j]'hj = (let rt := gm.rowTerms[k]'hRowTermsK; rt[j]'(by rw [hInnerLen]; exact hjR)) :=
      List.getElem_of_eq hsElemsEq hj
    dsimp only at helem
    simp only [scaleIdx, hjR, ↓reduceDIte, helem]
    exact (efUnfoldGate ih.ctxOut ((gm.rowTermsGate uk ⟨j, hjR⟩ hRowTermsK
      (by rw [hInnerLen]; exact hjR)).mono hExt)).hasTarget
  let rScale := efSumScaleRight ih.ctxOut gw0 (z2Wire w0 w1 (y uk))
    hsColValid hsRowValid hsRowElemsLen scaleIdx hScaleEq
  have hkFin : k < gm.finalDot.prods.length := by
    rw [gm.finalDot.lenEq, finList_length]; exact hm
  have hkDot : k < gm.finalDot.sum.elems.length := by
    rw [gm.finalDot.sumElems]; exact hkFin
  have hDotGate : IsGateAt c (gm.finalDot.sum.elems[k]'hkDot)
      (.and ((mv.cols uk).sum.out) (z2Wire w0 w1 (y uk))) := by
    have hg := (gm.finalDot.gatesOk k hkFin).mono hExt
    have h1 : (finList fun u : Fin C => (mv.cols u).sum.out).getD k 0 = (mv.cols uk).sum.out :=
      finList_getD _ k hm
    have h2 : (finList fun u : Fin C => z2Wire w0 w1 (y u)).getD k 0 = z2Wire w0 w1 (y uk) :=
      finList_getD _ k hm
    rw [h1, h2] at hg
    have heq : gm.finalDot.sum.elems[k]'hkDot = gm.finalDot.prods[k]'hkFin :=
      List.getElem_of_eq gm.finalDot.sumElems hkDot
    rw [heq]
    exact hg
  let rU := efUnfoldGate rScale.out hDotGate
  let rSym := efFormIffSymm rU.out rU.hasTarget (by simp) (by simp)
  let rT := efFormIffTrans rSym.out (rSym.preserve (rU.preserve rScale.hasTarget)) rSym.hasTarget
    (by simp) (by simp) (by simp)
  { ctxOut := rT.out
    idxOut := fun j => if j = k then rT.idx else ih.idxOut j
    preserve := fun h => rT.preserve (rSym.preserve (rU.preserve (rScale.preserve (ih.preserve h))))
    hasEq := fun j hj hj1 hj2 => by
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        exact rT.hasTarget
      · simp only [hjk, ↓reduceIte]
        exact rT.preserve (rSym.preserve (rU.preserve (rScale.preserve
          (ih.hasEq j (by omega) hj1 hj2))))
    stepsBound := by
      have h1 : rScale.stepDelta ≤ ((mv.cols uk).sum.elems.length + 1) * cRuleStep :=
        (efSumScaleRight_bounds ih.ctxOut gw0 (z2Wire w0 w1 (y uk))
          hsColValid hsRowValid hsRowElemsLen scaleIdx hScaleEq).1
      have h2 : (mv.cols uk).sum.elems.length = R := by
        rw [(mv.cols uk).sumElems, (mv.cols uk).lenEq, finList_length]
      have h3 := ih.stepsBound
      have h4 := rScale.stepsBound
      have h5 := rU.stepsBound
      have h6 := rSym.stepsBound
      have h7 := rT.stepsBound
      have h5d : rU.stepDelta = 0 := (efUnfoldGate_deltas rScale.out hDotGate).1
      have h6d : rSym.stepDelta = cSchemaStep :=
        (efFormIffSymm_deltas rU.out rU.hasTarget (by simp) (by simp)).1
      have h7d : rT.stepDelta = cSchemaStep :=
        (efFormIffTrans_deltas rSym.out (rSym.preserve (rU.preserve rScale.hasTarget))
          rSym.hasTarget (by simp) (by simp) (by simp)).1
      rw [h2] at h1
      rw [h5d] at h5; rw [h6d] at h6; rw [h7d] at h7
      have hsc := two_cSchemaStep_le_cRuleStep
      have hid1 : k * ((R + 3) * cRuleStep) + (R + 3) * cRuleStep =
          (k + 1) * ((R + 3) * cRuleStep) := by ring
      have hid2 : (R + 1) * cRuleStep + cRuleStep = (R + 2) * cRuleStep := by ring
      have hle : (R + 2) * cRuleStep ≤ (R + 3) * cRuleStep :=
        Nat.mul_le_mul_right cRuleStep (by omega)
      omega
    symBound := by
      have h1 : rScale.symDelta ≤ ((mv.cols uk).sum.elems.length + 1) * cRuleSym :=
        (efSumScaleRight_bounds ih.ctxOut gw0 (z2Wire w0 w1 (y uk))
          hsColValid hsRowValid hsRowElemsLen scaleIdx hScaleEq).2
      have h2 : (mv.cols uk).sum.elems.length = R := by
        rw [(mv.cols uk).sumElems, (mv.cols uk).lenEq, finList_length]
      have h3 := ih.symBound
      have h4 := rScale.symBound
      have h5 := rU.symBound
      have h6 := rSym.symBound
      have h7 := rT.symBound
      have h5d : rU.symDelta = 0 := (efUnfoldGate_deltas rScale.out hDotGate).2
      have h6d : rSym.symDelta = cWireSym :=
        (efFormIffSymm_deltas rU.out rU.hasTarget (by simp) (by simp)).2
      have h7d : rT.symDelta = cWireSym :=
        (efFormIffTrans_deltas rSym.out (rSym.preserve (rU.preserve rScale.hasTarget))
          rSym.hasTarget (by simp) (by simp) (by simp)).2
      rw [h2] at h1
      rw [h5d] at h5; rw [h6d] at h6; rw [h7d] at h7
      have hsc := two_cWireSym_le_cRuleSym
      have hid1 : k * ((R + 3) * cRuleSym) + (R + 3) * cRuleSym =
          (k + 1) * ((R + 3) * cRuleSym) := by ring
      have hid2 : (R + 1) * cRuleSym + cRuleSym = (R + 2) * cRuleSym := by ring
      have hle : (R + 2) * cRuleSym ≤ (R + 3) * cRuleSym :=
        Nat.mul_le_mul_right cRuleSym (by omega)
      omega }

private def efZ2GridRowLoop {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c) :
    ∀ (m : Nat), m ≤ C → Z2GridRowLoopRes ctx w0 w1 gm m
  | 0, _ =>
      { ctxOut := ctx
        idxOut := fun _ => 0
        preserve := fun h => h
        hasEq := fun _ hj => by omega
        stepsBound := by simp
        symBound := by simp }
  | k + 1, hm =>
      efZ2GridRowLoopStep ctx gw0 gm hExt k hm
        (efZ2GridRowLoop ctx gw0 gm hExt k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Result bundle for per-row column pair reduction inside `efZ2GridColLoop`. -/
private structure Z2GridCellLoopRes {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (w0 w1 : Nat)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (r : Fin R) (sCol : WireSum) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Nat → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasCellEq : ∀ (u : Nat), u < m → ∀ (huC : u < C) (hu : u < sCol.elems.length),
    ctxOut.b.HasLine (idxOut u)
      (efIff (varAt (sCol.elems[u]'hu))
        (varAt (if z2ToBool (X r ⟨u, huC⟩ * y ⟨u, huC⟩) then a r else w0)))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * (3 * cRuleStep)
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * (3 * cRuleSym)

private def efZ2GridCellLoopStep {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c)
    (r : Fin R) (sCol : WireSum)
    (hsColElems : sCol.elems = gm.rowTerms.map (fun row => row.getD r.val w0))
    (u : Nat) (hm : u + 1 ≤ C) (ih : Z2GridCellLoopRes ctx w0 w1 gm r sCol u) :
    Z2GridCellLoopRes ctx w0 w1 gm r sCol (u + 1) :=
  let uFin : Fin C := ⟨u, hm⟩
  have huCol : u < sCol.elems.length := by
    rw [hsColElems, List.length_map, gm.rowTermsLen]; exact hm
  have huRT : u < gm.rowTerms.length := by rw [gm.rowTermsLen]; exact hm
  have hInner : r.val < (gm.rowTerms[u]'huRT).length := by
    rw [gm.rowTermsInnerLen _ (List.getElem_mem huRT)]; exact r.isLt
  have hsElemEq : sCol.elems[u]'huCol =
      (let rt := gm.rowTerms[u]'huRT; rt[r.val]'hInner) := by
    rw [List.getElem_of_eq hsColElems]
    simp [List.getD_eq_getElem?_getD, hInner]
  have hMVLen : r.val < (mv.cols uFin).sum.elems.length := by
    rw [(mv.cols uFin).sumElems, (mv.cols uFin).lenEq, finList_length]; exact r.isLt
  have hMVProdLen : r.val < (mv.cols uFin).prods.length := by
    rw [← (mv.cols uFin).sumElems]; exact hMVLen
  have gAX : IsGateAt c ((mv.cols uFin).sum.elems[r.val]'hMVLen)
      (.and (a r) (z2Wire w0 w1 (X r uFin))) := by
    have hg := ((mv.cols uFin).gatesOk r.val hMVProdLen).mono (gm.ext.trans hExt)
    have h1 : (finList a).getD r.val 0 = a r := finList_getD a r.val r.isLt
    have h2 : (finList fun r' : Fin R => z2Wire w0 w1 (X r' uFin)).getD r.val 0 =
        z2Wire w0 w1 (X r uFin) := finList_getD _ r.val r.isLt
    rw [h1, h2] at hg
    have heq : (mv.cols uFin).sum.elems[r.val]'hMVLen = (mv.cols uFin).prods[r.val]'hMVProdLen :=
      List.getElem_of_eq (mv.cols uFin).sumElems hMVLen
    rw [heq]
    exact hg
  have gAXY : IsGateAt c (sCol.elems[u]'huCol)
      (.and ((mv.cols uFin).sum.elems[r.val]'hMVLen) (z2Wire w0 w1 (y uFin))) := by
    rw [hsElemEq]
    exact (gm.rowTermsGate uFin r huRT hInner).mono hExt
  let rPair := efWireAndZ2Pair ih.ctxOut gw0 gw1 (X r uFin) (y uFin) gAX gAXY
  { ctxOut := rPair.out
    idxOut := fun j => if j = u then rPair.idx else ih.idxOut j
    preserve := fun h => rPair.preserve (ih.preserve h)
    hasCellEq := fun j hj hjC hjCol => by
      by_cases hju : j = u
      · subst hju
        simp only [↓reduceIte]
        exact rPair.hasTarget
      · simp only [hju, ↓reduceIte]
        exact rPair.preserve (ih.hasCellEq j (by omega) hjC hjCol)
    stepsBound := by
      have hb : rPair.stepDelta ≤ 3 * cRuleStep :=
        (efWireAndZ2Pair_bounds ih.ctxOut gw0 gw1 (X r uFin) (y uFin) gAX gAXY).1
      have h1 := ih.stepsBound
      have h2 := rPair.stepsBound
      rw [Nat.succ_mul]
      omega
    symBound := by
      have hb : rPair.symDelta ≤ 3 * cRuleSym :=
        (efWireAndZ2Pair_bounds ih.ctxOut gw0 gw1 (X r uFin) (y uFin) gAX gAXY).2
      have h1 := ih.symBound
      have h2 := rPair.symBound
      rw [Nat.succ_mul]
      omega }

private def efZ2GridCellLoop {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c)
    (r : Fin R) (sCol : WireSum)
    (hsColElems : sCol.elems = gm.rowTerms.map (fun row => row.getD r.val w0)) :
    ∀ (m : Nat), m ≤ C → Z2GridCellLoopRes ctx w0 w1 gm r sCol m
  | 0, _ =>
      { ctxOut := ctx
        idxOut := fun _ => 0
        preserve := fun h => h
        hasCellEq := fun _ hu => by omega
        stepsBound := by simp
        symBound := by simp }
  | u + 1, hm =>
      efZ2GridCellLoopStep ctx gw0 gw1 gm hExt r sCol hsColElems u hm
        (efZ2GridCellLoop ctx gw0 gw1 gm hExt r sCol hsColElems u (Nat.le_of_succ_le hm))
termination_by m _ => m

private lemma list_ofFn_eq_map_finRange {α : Type*} :
    ∀ {K : Nat} (f : Fin K → α), List.ofFn f = (List.finRange K).map f
  | 0, _ => rfl
  | K + 1, f => by
      rw [List.ofFn_succ, List.finRange_succ, List.map_cons, List.map_map]
      exact congrArg (f 0 :: ·) (list_ofFn_eq_map_finRange (fun i : Fin K => f i.succ))

/-- Result bundle for `efZ2GridColLoop` over `r < m ≤ R`. -/
private structure Z2GridColLoopRes {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (w0 w1 : Nat)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  colIdx : Fin R → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasColEq : ∀ (r : Fin R), r.val < m → ∀ (hcol : r.val < gm.grid.colTot.elems.length),
    ctxOut.b.HasLine (colIdx r)
      (efIff (varAt (gm.grid.colTot.elems[r.val]'hcol))
        (varAt (if z2ToBool (∑ u : Fin C, X r u * y u) then a r else w0)))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * ((4 * C + 1) * cRuleStep)
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * ((4 * C + 1) * cRuleSym)

private def efZ2GridColLoopStep {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c)
    (k : Nat) (hm : k + 1 ≤ R) (ih : Z2GridColLoopRes ctx w0 w1 gm k) :
    Z2GridColLoopRes ctx w0 w1 gm (k + 1) :=
  let rk : Fin R := ⟨k, hm⟩
  have hgv : gm.grid.Valid c w0 := WireGrid.mono hExt gm.gridValid
  have hColMem : k < gm.grid.cols.length := by rw [gm.gridColsLen]; exact hm
  let sCol := gm.grid.cols[k]'hColMem
  have hsColValid : sCol.Valid c w0 := WireGrid.cols_valid_of_valid hgv k hColMem
  have hsColElems : sCol.elems = gm.rowTerms.map (fun row => row.getD rk.val w0) :=
    gm.gridColElems k hColMem
  let rCell := efZ2GridCellLoop ih.ctxOut gw0 gw1 gm hExt rk sCol hsColElems C le_rfl
  let coeffs : List Bool := List.ofFn fun u : Fin C => z2ToBool (X rk u * y u)
  have hCoeffsLen : coeffs.length = C := by simp [coeffs]
  have hsLen : sCol.elems.length = coeffs.length := by
    rw [hsColElems, List.length_map, gm.rowTermsLen, hCoeffsLen]
  have hFold : coeffs.foldr xor false = z2ToBool (∑ u : Fin C, X rk u * y u) := by
    dsimp only [coeffs]
    rw [list_ofFn_eq_map_finRange, ← z2ToBool_fin_sum]
  let rMult := efSumConstMult rCell.ctxOut gw0 (a rk) hsColValid coeffs hsLen rCell.idxOut
    fun j hj => by
      have hjC : j < C := by rw [hsLen, hCoeffsLen] at hj; exact hj
      have hcj : coeffs[j]'(by rw [hCoeffsLen]; exact hjC) =
          z2ToBool (X rk ⟨j, hjC⟩ * y ⟨j, hjC⟩) := by
        simp [coeffs]
      rw [hcj]
      exact rCell.hasCellEq j hjC hjC hj
  have hColTotElems : gm.grid.colTot.elems = gm.grid.cols.map WireSum.out :=
    ltwColTot_elems_of_valid hgv
  have hsOutEq : sCol.out = gm.grid.colTot.elems[k]'(by
      rw [hColTotElems, List.length_map]; exact hColMem) := by
    rw [List.getElem_of_eq hColTotElems]; simp [sCol]
  let rFinal := rMult.cast (by rw [hsOutEq, hFold])
  { ctxOut := rFinal.out
    colIdx := fun r => if r = rk then rFinal.idx else ih.colIdx r
    preserve := fun h => rFinal.preserve (rCell.preserve (ih.preserve h))
    hasColEq := fun r hr hcol => by
      by_cases hrk : r = rk
      · subst hrk
        simp only [↓reduceIte]
        exact rFinal.hasTarget
      · simp only [hrk, ↓reduceIte]
        have hrne : r.val ≠ k := fun h => hrk (Fin.ext h)
        exact rFinal.preserve (rCell.preserve (ih.hasColEq r (by omega) hcol))
    stepsBound := by
      have hb : rMult.stepDelta ≤ (sCol.elems.length + 1) * cRuleStep :=
        (efSumConstMult_bounds rCell.ctxOut gw0 (a rk) hsColValid coeffs hsLen rCell.idxOut _).1
      have hsLen' : sCol.elems.length = C := by rw [hsLen, hCoeffsLen]
      rw [hsLen'] at hb
      have h1 := ih.stepsBound
      have h2 := rCell.stepsBound
      have h3 := rFinal.stepsBound
      have h3d : rFinal.stepDelta = rMult.stepDelta := rfl
      rw [h3d] at h3
      have hid : k * ((4 * C + 1) * cRuleStep) + C * (3 * cRuleStep) + (C + 1) * cRuleStep =
          (k + 1) * ((4 * C + 1) * cRuleStep) := by ring
      omega
    symBound := by
      have hb : rMult.symDelta ≤ (sCol.elems.length + 1) * cRuleSym :=
        (efSumConstMult_bounds rCell.ctxOut gw0 (a rk) hsColValid coeffs hsLen rCell.idxOut _).2
      have hsLen' : sCol.elems.length = C := by rw [hsLen, hCoeffsLen]
      rw [hsLen'] at hb
      have h1 := ih.symBound
      have h2 := rCell.symBound
      have h3 := rFinal.symBound
      have h3d : rFinal.symDelta = rMult.symDelta := rfl
      rw [h3d] at h3
      have hid : k * ((4 * C + 1) * cRuleSym) + C * (3 * cRuleSym) + (C + 1) * cRuleSym =
          (k + 1) * ((4 * C + 1) * cRuleSym) := by ring
      omega }

private def efZ2GridColLoop {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c) :
    ∀ (m : Nat), m ≤ R → Z2GridColLoopRes ctx w0 w1 gm m
  | 0, _ =>
      { ctxOut := ctx
        colIdx := fun _ => 0
        preserve := fun h => h
        hasColEq := fun _ hr => by omega
        stepsBound := by simp
        symBound := by simp }
  | k + 1, hm =>
      efZ2GridColLoopStep ctx gw0 gw1 gm hExt k hm
        (efZ2GridColLoop ctx gw0 gw1 gm hExt k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Proof result of collapsing a `Z2GridMulRes` into its column-reduced vector. -/
private structure Z2GridCollapseRes {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (w0 w1 : Nat)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) where
  ctxOut : WireCtx hyps oldDefs c
  colIdx : Fin R → Nat
  finalEqIdx : Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasFinalEq : ctxOut.b.HasLine finalEqIdx
    (efIff (varAt gm.finalDot.sum.out) (varAt gm.grid.colTot.out))
  hasColEq : ∀ r : Fin R, ∀ hcol : r.val < gm.grid.colTot.elems.length,
    ctxOut.b.HasLine (colIdx r)
      (efIff (varAt (gm.grid.colTot.elems[r.val]'hcol))
        (varAt (if z2ToBool (∑ u : Fin C, X r u * y u) then a r else w0)))
  stepsBound : ctxOut.b.steps.length ≤
    ctx.b.steps.length + C * ((R + 3) * cRuleStep) + R * ((4 * C + 1) * cRuleStep) +
      (C + 2) * cRuleStep + (C + 1) * ((R + 3) * cRuleStep)
  symBound : efLinesSymbolSum ctxOut.b.lines ≤
    efLinesSymbolSum ctx.b.lines + C * ((R + 3) * cRuleSym) + R * ((4 * C + 1) * cRuleSym) +
      (C + 2) * cRuleSym + (C + 1) * ((R + 3) * cRuleSym)

/-- Collapse a `Z2GridMulRes` into `finalDot.sum.out ↔ grid.colTot.out` plus column reductions. -/
private def efZ2GridCollapse {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c) :
    Z2GridCollapseRes ctx w0 w1 gm :=
  have hgv : gm.grid.Valid c w0 := WireGrid.mono hExt gm.gridValid
  have hRowSumV : gm.grid.toRowSum.Valid c w0 := WireGrid.toRowSum_valid hgv
  have hFinalSumV : gm.finalDot.sum.Valid c w0 := WireSum.mono hExt gm.finalDot.sumValid
  have hrowLen : gm.grid.rowSums.length = C := by
    have h := congrArg List.length gm.gridRowElems
    simpa [gm.rowTermsLen] using h
  have hFinalElemsLen : gm.finalDot.sum.elems.length = C := by
    rw [gm.finalDot.sumElems, gm.finalDot.lenEq, finList_length]
  have hRowToLen : gm.grid.toRowSum.elems.length = gm.finalDot.sum.elems.length := by
    rw [WireGrid.toRowSum_elems, List.length_map, hrowLen, hFinalElemsLen]
  let rRows := efZ2GridRowLoop ctx gw0 gm hExt C le_rfl
  let rRowCong := efSumCongr rRows.ctxOut hRowSumV hFinalSumV hRowToLen rRows.idxOut fun j hj => by
    have hjR : j < gm.grid.rowSums.length := by
      rw [WireGrid.toRowSum_elems, List.length_map] at hj; exact hj
    have hjC : j < C := by rw [← hrowLen]; exact hjR
    have hjF : j < gm.finalDot.sum.elems.length := by rw [hFinalElemsLen]; exact hjC
    have he1 : gm.grid.toRowSum.elems[j]'hj = (gm.grid.rowSums[j]'hjR).out := by
      rw [List.getElem_of_eq (WireGrid.toRowSum_elems gm.grid) hj]; simp
    rw [he1]
    exact rRows.hasEq j hjC hjR hjF
  let rComm := efWireGridComm rRowCong.out gw0 hgv
  let rSymR := efFormIffSymm rComm.out (rComm.preserve rRowCong.hasTarget) (by simp) (by simp)
  have hCommCast : rSymR.out.b.HasLine rComm.idx
      (efIff (varAt gm.grid.toRowSum.out) (varAt gm.grid.colTot.out)) := by
    have hCast : (efIff (varAt gm.grid.rowTotOut) (varAt gm.grid.colTot.out) :
          FregeFormula (n + (ext0 + c.gates.length))) =
        efIff (varAt gm.grid.toRowSum.out) (varAt gm.grid.colTot.out) := by
      rw [gm.grid.toRowSum_out]
    exact hCast ▸ rSymR.preserve rComm.hasTarget
  let rFinalEq := efFormIffTrans rSymR.out rSymR.hasTarget hCommCast (by simp) (by simp) (by simp)
  let rCols := efZ2GridColLoop rFinalEq.out gw0 gw1 gm hExt R le_rfl
  { ctxOut := rCols.ctxOut
    colIdx := rCols.colIdx
    finalEqIdx := rFinalEq.idx
    preserve := fun h =>
      rCols.preserve (rFinalEq.preserve (rSymR.preserve (rComm.preserve (rRowCong.preserve (rRows.preserve h)))))
    hasFinalEq := rCols.preserve rFinalEq.hasTarget
    hasColEq := fun r hcol => rCols.hasColEq r r.isLt hcol
    stepsBound := by
      have hRows := rRows.stepsBound
      have hCong := rRowCong.stepsBound
      have hCongB : rRowCong.stepDelta ≤ (gm.grid.toRowSum.elems.length + 1) * cRuleStep :=
        (efSumCongr_bounds rRows.ctxOut hRowSumV hFinalSumV hRowToLen rRows.idxOut _).1
      have hComm := rComm.stepsBound
      have hCommB : rComm.stepDelta ≤ (gm.grid.depth + 1) * ((R + 3) * cRuleStep) :=
        (efWireGridComm_bounds rRowCong.out gw0 hgv).1
      have hSym := rSymR.stepsBound
      have hTr := rFinalEq.stepsBound
      have hCols := rCols.stepsBound
      have hDepth : gm.grid.depth = C := by
        have hgd : ∀ {C' : Nat} (g : WireGrid C'), g.depth = g.rowSums.length := by
          intro C' g; induction g <;> simp [WireGrid.depth, WireGrid.rowSums, *]
        rw [hgd gm.grid, hrowLen]
      rw [WireGrid.toRowSum_elems, List.length_map, hrowLen] at hCongB
      rw [hDepth] at hCommB
      have hs1 : rSymR.stepDelta = cSchemaStep := (efFormIffSymm_deltas _ _ _ _).1
      have hs2 : rFinalEq.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      rw [hs1] at hSym; rw [hs2] at hTr
      have hsc := two_cSchemaStep_le_cRuleStep
      have hid : (C + 1) * cRuleStep + cRuleStep = (C + 2) * cRuleStep := by ring
      omega
    symBound := by
      have hRows := rRows.symBound
      have hCong := rRowCong.symBound
      have hCongB : rRowCong.symDelta ≤ (gm.grid.toRowSum.elems.length + 1) * cRuleSym :=
        (efSumCongr_bounds rRows.ctxOut hRowSumV hFinalSumV hRowToLen rRows.idxOut _).2
      have hComm := rComm.symBound
      have hCommB : rComm.symDelta ≤ (gm.grid.depth + 1) * ((R + 3) * cRuleSym) :=
        (efWireGridComm_bounds rRowCong.out gw0 hgv).2
      have hSym := rSymR.symBound
      have hTr := rFinalEq.symBound
      have hCols := rCols.symBound
      have hDepth : gm.grid.depth = C := by
        have hgd : ∀ {C' : Nat} (g : WireGrid C'), g.depth = g.rowSums.length := by
          intro C' g; induction g <;> simp [WireGrid.depth, WireGrid.rowSums, *]
        rw [hgd gm.grid, hrowLen]
      rw [WireGrid.toRowSum_elems, List.length_map, hrowLen] at hCongB
      rw [hDepth] at hCommB
      have hs1 : rSymR.symDelta = cWireSym := (efFormIffSymm_deltas _ _ _ _).2
      have hs2 : rFinalEq.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      rw [hs1] at hSym; rw [hs2] at hTr
      have hsc := two_cWireSym_le_cRuleSym
      have hid : (C + 1) * cRuleSym + cRuleSym = (C + 2) * cRuleSym := by ring
      omega }

/-- Result bundle for pairwise `colTot` congruence in `efZ2GridEq`. -/
private structure Z2GridPairLoopRes {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (s1 s2 : WireSum) (m : Nat) where
  ctxOut : WireCtx hyps oldDefs c
  idxOut : Nat → Nat
  preserve : ∀ {i φ}, ctx.b.HasLine i φ → ctxOut.b.HasLine i φ
  hasEq : ∀ (j : Nat), j < m → ∀ (hj1 : j < s1.elems.length) (hj2 : j < s2.elems.length),
    ctxOut.b.HasLine (idxOut j) (efIff (varAt (s1.elems[j]'hj1)) (varAt (s2.elems[j]'hj2)))
  stepsBound : ctxOut.b.steps.length ≤ ctx.b.steps.length + m * cRuleStep
  symBound : efLinesSymbolSum ctxOut.b.lines ≤ efLinesSymbolSum ctx.b.lines + m * cRuleSym

private def efZ2GridPairLoopStep {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx0 : WireCtx hyps oldDefs c} {w0 w1 : Nat}
    {a : Fin R → Nat} {X1 X2 : Fin R → Fin C → ZMod 2}
    {c1 c2 : CircBuilder (n + ext0)}
    {mv1 : Z2MatVecRes c1 w0 w1 a X1} {mv2 : Z2MatVecRes c2 w0 w1 a X2}
    {y1 y2 : Fin C → ZMod 2}
    {gm1 : Z2GridMulRes c1 w0 w1 mv1 y1} {gm2 : Z2GridMulRes c2 w0 w1 mv2 y2}
    (rC1 : Z2GridCollapseRes ctx0 w0 w1 gm1)
    (rC2 : Z2GridCollapseRes rC1.ctxOut w0 w1 gm2)
    (hLen1 : gm1.grid.colTot.elems.length = R)
    (hLen2 : gm2.grid.colTot.elems.length = R)
    (hMatEq : ∀ r : Fin R, (∑ u : Fin C, X1 r u * y1 u) = (∑ u : Fin C, X2 r u * y2 u))
    (k : Nat) (hm : k + 1 ≤ R)
    (ih : Z2GridPairLoopRes rC2.ctxOut gm1.grid.colTot gm2.grid.colTot k) :
    Z2GridPairLoopRes rC2.ctxOut gm1.grid.colTot gm2.grid.colTot (k + 1) :=
  let rk : Fin R := ⟨k, hm⟩
  have h1 : ih.ctxOut.b.HasLine (rC1.colIdx rk)
      (efIff (varAt (gm1.grid.colTot.elems[k]'(by rw [hLen1]; exact hm)))
        (varAt (if z2ToBool (∑ u : Fin C, X1 rk u * y1 u) then a rk else w0))) :=
    ih.preserve (rC2.preserve (rC1.hasColEq rk (by rw [hLen1]; exact hm)))
  have h2' : ih.ctxOut.b.HasLine (rC2.colIdx rk)
      (efIff (varAt (gm2.grid.colTot.elems[k]'(by rw [hLen2]; exact hm)))
        (varAt (if z2ToBool (∑ u : Fin C, X1 rk u * y1 u) then a rk else w0))) := by
    rw [hMatEq rk]
    exact ih.preserve (rC2.hasColEq rk (by rw [hLen2]; exact hm))
  let rS := efFormIffSymm ih.ctxOut h2' (by simp) (by simp)
  let rT := efFormIffTrans rS.out (rS.preserve h1) rS.hasTarget (by simp) (by simp) (by simp)
  { ctxOut := rT.out
    idxOut := fun j => if j = k then rT.idx else ih.idxOut j
    preserve := fun h => rT.preserve (rS.preserve (ih.preserve h))
    hasEq := fun j hj hj1 hj2 => by
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; exact rT.hasTarget
      · simp only [hjk, ↓reduceIte]; exact rT.preserve (rS.preserve (ih.hasEq j (by omega) hj1 hj2))
    stepsBound := by
      have hA := rS.stepsBound; have hB := rT.stepsBound; have hC := ih.stepsBound
      have hAd : rS.stepDelta = cSchemaStep := (efFormIffSymm_deltas _ _ _ _).1
      have hBd : rT.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      rw [hAd] at hA; rw [hBd] at hB
      have hsc := two_cSchemaStep_le_cRuleStep
      rw [Nat.succ_mul]; omega
    symBound := by
      have hA := rS.symBound; have hB := rT.symBound; have hC := ih.symBound
      have hAd : rS.symDelta = cWireSym := (efFormIffSymm_deltas _ _ _ _).2
      have hBd : rT.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      rw [hAd] at hA; rw [hBd] at hB
      have hsc := two_cWireSym_le_cRuleSym
      rw [Nat.succ_mul]; omega }

private def efZ2GridPairLoop {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx0 : WireCtx hyps oldDefs c} {w0 w1 : Nat}
    {a : Fin R → Nat} {X1 X2 : Fin R → Fin C → ZMod 2}
    {c1 c2 : CircBuilder (n + ext0)}
    {mv1 : Z2MatVecRes c1 w0 w1 a X1} {mv2 : Z2MatVecRes c2 w0 w1 a X2}
    {y1 y2 : Fin C → ZMod 2}
    {gm1 : Z2GridMulRes c1 w0 w1 mv1 y1} {gm2 : Z2GridMulRes c2 w0 w1 mv2 y2}
    (rC1 : Z2GridCollapseRes ctx0 w0 w1 gm1)
    (rC2 : Z2GridCollapseRes rC1.ctxOut w0 w1 gm2)
    (hLen1 : gm1.grid.colTot.elems.length = R)
    (hLen2 : gm2.grid.colTot.elems.length = R)
    (hMatEq : ∀ r : Fin R, (∑ u : Fin C, X1 r u * y1 u) = (∑ u : Fin C, X2 r u * y2 u)) :
    ∀ (m : Nat), m ≤ R → Z2GridPairLoopRes rC2.ctxOut gm1.grid.colTot gm2.grid.colTot m
  | 0, _ =>
      { ctxOut := rC2.ctxOut
        idxOut := fun _ => 0
        preserve := fun h => h
        hasEq := fun _ hj => by omega
        stepsBound := by simp
        symBound := by simp }
  | k + 1, hm =>
      efZ2GridPairLoopStep rC1 rC2 hLen1 hLen2 hMatEq k hm
        (efZ2GridPairLoop rC1 rC2 hLen1 hLen2 hMatEq k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Equate `(a * X₁) · y₁` and `(a * X₂) · y₂` in `EF` whenever `X₁ *ᵥ y₁ = X₂ *ᵥ y₂`. -/
def efZ2GridEq {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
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
    WirePushed ctx (efIff (varAt gm1.finalDot.sum.out) (varAt gm2.finalDot.sum.out)) :=
  let rC1 := efZ2GridCollapse ctx gw0 gw1 gm1 hExt1
  let rC2 := efZ2GridCollapse rC1.ctxOut gw0 gw1 gm2 hExt2
  have hgv1 : gm1.grid.Valid c w0 := WireGrid.mono hExt1 gm1.gridValid
  have hgv2 : gm2.grid.Valid c w0 := WireGrid.mono hExt2 gm2.gridValid
  have hCT1 : gm1.grid.colTot.Valid c w0 := ltwColTot_valid_of_valid hgv1
  have hCT2 : gm2.grid.colTot.Valid c w0 := ltwColTot_valid_of_valid hgv2
  have hCT1Len : gm1.grid.colTot.elems.length = R := by
    rw [ltwColTot_elems_of_valid hgv1, List.length_map, gm1.gridColsLen]
  have hCT2Len : gm2.grid.colTot.elems.length = R := by
    rw [ltwColTot_elems_of_valid hgv2, List.length_map, gm2.gridColsLen]
  let rLoop := efZ2GridPairLoop rC1 rC2 hCT1Len hCT2Len hMatEq R le_rfl
  let rCong := efSumCongr rLoop.ctxOut hCT1 hCT2 (by rw [hCT1Len, hCT2Len]) rLoop.idxOut
    (fun j hj => rLoop.hasEq j (by rw [← hCT1Len]; exact hj) hj (by rw [hCT2Len, ← hCT1Len]; exact hj))
  let hF1 := rCong.preserve (rLoop.preserve (rC2.preserve rC1.hasFinalEq))
  let hF2 := rCong.preserve (rLoop.preserve rC2.hasFinalEq)
  let rF12 := efFormIffTrans rCong.out hF1 rCong.hasTarget (by simp) (by simp) (by simp)
  let rS2 := efFormIffSymm rF12.out (rF12.preserve hF2) (by simp) (by simp)
  let rOut := efFormIffTrans rS2.out (rS2.preserve rF12.hasTarget) rS2.hasTarget (by simp) (by simp) (by simp)
  { out := rOut.out
    idx := rOut.idx
    hasTarget := rOut.hasTarget
    preserve := fun h => rOut.preserve (rS2.preserve (rF12.preserve (rCong.preserve
      (rLoop.preserve (rC2.preserve (rC1.preserve h))))))
    stepDelta :=
      2 * (C * ((R + 3) * cRuleStep) + R * ((4 * C + 1) * cRuleStep) +
        (C + 2) * cRuleStep + (C + 1) * ((R + 3) * cRuleStep)) +
      (2 * R + 4) * cRuleStep
    symDelta :=
      2 * (C * ((R + 3) * cRuleSym) + R * ((4 * C + 1) * cRuleSym) +
        (C + 2) * cRuleSym + (C + 1) * ((R + 3) * cRuleSym)) +
      (2 * R + 4) * cRuleSym
    stepsBound := by
      have h1 := rC1.stepsBound
      have h2 := rC2.stepsBound
      have h3 := rLoop.stepsBound
      have h4 := rCong.stepsBound
      have h5 : rCong.stepDelta ≤ (gm1.grid.colTot.elems.length + 1) * cRuleStep :=
        (efSumCongr_bounds rLoop.ctxOut hCT1 hCT2 (by rw [hCT1Len, hCT2Len]) rLoop.idxOut _).1
      rw [hCT1Len] at h5
      have h6 := rF12.stepsBound; have h7 := rS2.stepsBound; have h8 := rOut.stepsBound
      have hd6 : rF12.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have hd7 : rS2.stepDelta = cSchemaStep := (efFormIffSymm_deltas _ _ _ _).1
      have hd8 : rOut.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      rw [hd6] at h6; rw [hd7] at h7; rw [hd8] at h8
      have hsc := three_cSchemaStep_le_cRuleStep
      have hid : R * cRuleStep + (R + 1) * cRuleStep + cRuleStep ≤ (2 * R + 4) * cRuleStep := by
        have heq1 : R * cRuleStep + (R + 1) * cRuleStep + cRuleStep = (2 * R + 2) * cRuleStep := by ring
        have hle1 : (2 * R + 2) * cRuleStep ≤ (2 * R + 4) * cRuleStep :=
          Nat.mul_le_mul_right cRuleStep (by omega)
        omega
      have hid2 : 2 * (C * ((R + 3) * cRuleStep) + R * ((4 * C + 1) * cRuleStep) +
          (C + 2) * cRuleStep + (C + 1) * ((R + 3) * cRuleStep)) =
          (C * ((R + 3) * cRuleStep) + R * ((4 * C + 1) * cRuleStep) +
            (C + 2) * cRuleStep + (C + 1) * ((R + 3) * cRuleStep)) +
          (C * ((R + 3) * cRuleStep) + R * ((4 * C + 1) * cRuleStep) +
            (C + 2) * cRuleStep + (C + 1) * ((R + 3) * cRuleStep)) := by ring
      omega
    symBound := by
      have h1 := rC1.symBound
      have h2 := rC2.symBound
      have h3 := rLoop.symBound
      have h4 := rCong.symBound
      have h5 : rCong.symDelta ≤ (gm1.grid.colTot.elems.length + 1) * cRuleSym :=
        (efSumCongr_bounds rLoop.ctxOut hCT1 hCT2 (by rw [hCT1Len, hCT2Len]) rLoop.idxOut _).2
      rw [hCT1Len] at h5
      have h6 := rF12.symBound; have h7 := rS2.symBound; have h8 := rOut.symBound
      have hd6 : rF12.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have hd7 : rS2.symDelta = cWireSym := (efFormIffSymm_deltas _ _ _ _).2
      have hd8 : rOut.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      rw [hd6] at h6; rw [hd7] at h7; rw [hd8] at h8
      have hsc := three_cWireSym_le_cRuleSym
      have hid : R * cRuleSym + (R + 1) * cRuleSym + cRuleSym ≤ (2 * R + 4) * cRuleSym := by
        have heq1 : R * cRuleSym + (R + 1) * cRuleSym + cRuleSym = (2 * R + 2) * cRuleSym := by ring
        have hle1 : (2 * R + 2) * cRuleSym ≤ (2 * R + 4) * cRuleSym :=
          Nat.mul_le_mul_right cRuleSym (by omega)
        omega
      have hid2 : 2 * (C * ((R + 3) * cRuleSym) + R * ((4 * C + 1) * cRuleSym) +
          (C + 2) * cRuleSym + (C + 1) * ((R + 3) * cRuleSym)) =
          (C * ((R + 3) * cRuleSym) + R * ((4 * C + 1) * cRuleSym) +
            (C + 2) * cRuleSym + (C + 1) * ((R + 3) * cRuleSym)) +
          (C * ((R + 3) * cRuleSym) + R * ((4 * C + 1) * cRuleSym) +
            (C + 2) * cRuleSym + (C + 1) * ((R + 3) * cRuleSym)) := by ring
      omega }

/-- Step and symbol bounds for `efZ2GridEq`. -/
theorem efZ2GridEq_bounds {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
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
    (efZ2GridEq ctx gw0 gw1 gm1 gm2 hExt1 hExt2 hMatEq).stepDelta ≤
        (12 * C * R + 14 * C + 6 * R + 14) * cRuleStep ∧
      (efZ2GridEq ctx gw0 gw1 gm1 gm2 hExt1 hExt2 hMatEq).symDelta ≤
        (12 * C * R + 14 * C + 6 * R + 14) * cRuleSym := by
  dsimp only [efZ2GridEq]
  exact ⟨Nat.le_of_eq (by ring), Nat.le_of_eq (by ring)⟩

/-- Reduce `(a * X) · y` to `w0` whenever `X *ᵥ y = 0`. -/
def efZ2GridZero {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c)
    (hZero : ∀ r : Fin R, (∑ u : Fin C, X r u * y u) = 0) :
    WirePushed ctx (efIff (varAt gm.finalDot.sum.out) (varAt w0)) :=
  let rC := efZ2GridCollapse ctx gw0 gw1 gm hExt
  have hgv : gm.grid.Valid c w0 := WireGrid.mono hExt gm.gridValid
  have hCT : gm.grid.colTot.Valid c w0 := ltwColTot_valid_of_valid hgv
  have hCTLen : gm.grid.colTot.elems.length = R := by
    rw [ltwColTot_elems_of_valid hgv, List.length_map, gm.gridColsLen]
  let idxFnZ : Nat → Nat := fun j => if hj : j < R then rC.colIdx ⟨j, hj⟩ else 0
  let hTZ : ∀ (j : Nat) (hj : j < gm.grid.colTot.elems.length),
      rC.ctxOut.b.HasLine (idxFnZ j) (efIff (varAt (gm.grid.colTot.elems[j]'hj)) (varAt w0)) :=
    fun j hj => by
      have hjR : j < R := by rw [← hCTLen]; exact hj
      let rj : Fin R := ⟨j, hjR⟩
      dsimp only [idxFnZ]
      simp only [hjR, ↓reduceDIte]
      have hc := rC.hasColEq rj hj
      simpa [rj, hZero rj] using hc
  let rAllZ := efSumAllZero rC.ctxOut gw0 hCT idxFnZ hTZ
  let rOut := efFormIffTrans rAllZ.out (rAllZ.preserve rC.hasFinalEq) rAllZ.hasTarget
    (by simp) (by simp) (by simp)
  { out := rOut.out
    idx := rOut.idx
    hasTarget := rOut.hasTarget
    preserve := fun h => rOut.preserve (rAllZ.preserve (rC.preserve h))
    stepDelta :=
      C * ((R + 3) * cRuleStep) + R * ((4 * C + 1) * cRuleStep) +
        (C + 2) * cRuleStep + (C + 1) * ((R + 3) * cRuleStep) + (R + 2) * cRuleStep
    symDelta :=
      C * ((R + 3) * cRuleSym) + R * ((4 * C + 1) * cRuleSym) +
        (C + 2) * cRuleSym + (C + 1) * ((R + 3) * cRuleSym) + (R + 2) * cRuleSym
    stepsBound := by
      have h1 := rC.stepsBound
      have h2 := rAllZ.stepsBound
      have h3 : rAllZ.stepDelta ≤ (gm.grid.colTot.elems.length + 1) * cRuleStep :=
        (efSumAllZero_bounds rC.ctxOut gw0 hCT idxFnZ hTZ).1
      rw [hCTLen] at h3
      have h4 := rOut.stepsBound
      have hd4 : rOut.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      rw [hd4] at h4
      have hsc := cSchemaStep_le_cRuleStep
      have hid : (R + 1) * cRuleStep + cRuleStep = (R + 2) * cRuleStep := by ring
      omega
    symBound := by
      have h1 := rC.symBound
      have h2 := rAllZ.symBound
      have h3 : rAllZ.symDelta ≤ (gm.grid.colTot.elems.length + 1) * cRuleSym :=
        (efSumAllZero_bounds rC.ctxOut gw0 hCT idxFnZ hTZ).2
      rw [hCTLen] at h3
      have h4 := rOut.symBound
      have hd4 : rOut.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      rw [hd4] at h4
      have hsc := cWireSym_le_cRuleSym
      have hid : (R + 1) * cRuleSym + cRuleSym = (R + 2) * cRuleSym := by ring
      omega }

/-- Step and symbol bounds for `efZ2GridZero`. -/
theorem efZ2GridZero_bounds {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c)
    (hZero : ∀ r : Fin R, (∑ u : Fin C, X r u * y u) = 0) :
    (efZ2GridZero ctx gw0 gw1 gm hExt hZero).stepDelta ≤
        (6 * C * R + 7 * C + 3 * R + 7) * cRuleStep ∧
      (efZ2GridZero ctx gw0 gw1 gm hExt hZero).symDelta ≤
        (6 * C * R + 7 * C + 3 * R + 7) * cRuleSym := by
  dsimp only [efZ2GridZero]
  exact ⟨Nat.le_of_eq (by ring), Nat.le_of_eq (by ring)⟩

/-- Reduce `(a * X) · y` to `a r0` whenever `(X *ᵥ y)[r] = if r = r0 then 1 else 0`. -/
def efZ2GridBasis {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c) (r0 : Fin R)
    (hBasis : ∀ r : Fin R, (∑ u : Fin C, X r u * y u) = if r = r0 then 1 else 0) :
    WirePushed ctx (efIff (varAt gm.finalDot.sum.out) (varAt (a r0))) :=
  let rC := efZ2GridCollapse ctx gw0 gw1 gm hExt
  have hgv : gm.grid.Valid c w0 := WireGrid.mono hExt gm.gridValid
  have hCT : gm.grid.colTot.Valid c w0 := ltwColTot_valid_of_valid hgv
  have hCTLen : gm.grid.colTot.elems.length = R := by
    rw [ltwColTot_elems_of_valid hgv, List.length_map, gm.gridColsLen]
  have hr0CT : r0.val < gm.grid.colTot.elems.length := by rw [hCTLen]; exact r0.isLt
  let idxFn : Nat → Nat := fun j => if hj : j < R then rC.colIdx ⟨j, hj⟩ else 0
  let hT : rC.ctxOut.b.HasLine (idxFn r0.val)
      (efIff (varAt (gm.grid.colTot.elems[r0.val]'hr0CT)) (varAt (a r0))) := by
    dsimp only [idxFn]
    simp only [r0.isLt, ↓reduceDIte]
    have hc := rC.hasColEq r0 hr0CT
    simpa [hBasis r0] using hc
  let hZ : ∀ (j : Nat) (hj : j < gm.grid.colTot.elems.length), j ≠ r0.val →
      rC.ctxOut.b.HasLine (idxFn j) (efIff (varAt (gm.grid.colTot.elems[j]'hj)) (varAt w0)) :=
    fun j hj hne => by
      have hjR : j < R := by rw [← hCTLen]; exact hj
      let rj : Fin R := ⟨j, hjR⟩
      dsimp only [idxFn]
      simp only [hjR, ↓reduceDIte]
      have hjne : rj ≠ r0 := fun h => hne (congrArg Fin.val h)
      have hc := rC.hasColEq rj hj
      simpa [rj, hBasis rj, hjne] using hc
  let rSing := efSumSingleTerm rC.ctxOut gw0 hCT r0.val hr0CT (a r0) idxFn hT hZ
  let rOut := efFormIffTrans rSing.out (rSing.preserve rC.hasFinalEq) rSing.hasTarget
    (by simp) (by simp) (by simp)
  { out := rOut.out
    idx := rOut.idx
    hasTarget := rOut.hasTarget
    preserve := fun h => rOut.preserve (rSing.preserve (rC.preserve h))
    stepDelta :=
      C * ((R + 3) * cRuleStep) + R * ((4 * C + 1) * cRuleStep) +
        (C + 2) * cRuleStep + (C + 1) * ((R + 3) * cRuleStep) + (R + 2) * cRuleStep
    symDelta :=
      C * ((R + 3) * cRuleSym) + R * ((4 * C + 1) * cRuleSym) +
        (C + 2) * cRuleSym + (C + 1) * ((R + 3) * cRuleSym) + (R + 2) * cRuleSym
    stepsBound := by
      have h1 := rC.stepsBound
      have h2 := rSing.stepsBound
      have h3 : rSing.stepDelta ≤ (gm.grid.colTot.elems.length + 1) * cRuleStep :=
        (efSumSingleTerm_bounds rC.ctxOut gw0 hCT r0.val hr0CT (a r0) idxFn hT hZ).1
      rw [hCTLen] at h3
      have h4 := rOut.stepsBound
      have hd4 : rOut.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      rw [hd4] at h4
      have hsc := cSchemaStep_le_cRuleStep
      have hid : (R + 1) * cRuleStep + cRuleStep = (R + 2) * cRuleStep := by ring
      omega
    symBound := by
      have h1 := rC.symBound
      have h2 := rSing.symBound
      have h3 : rSing.symDelta ≤ (gm.grid.colTot.elems.length + 1) * cRuleSym :=
        (efSumSingleTerm_bounds rC.ctxOut gw0 hCT r0.val hr0CT (a r0) idxFn hT hZ).2
      rw [hCTLen] at h3
      have h4 := rOut.symBound
      have hd4 : rOut.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      rw [hd4] at h4
      have hsc := cWireSym_le_cRuleSym
      have hid : (R + 1) * cRuleSym + cRuleSym = (R + 2) * cRuleSym := by ring
      omega }

/-- Step and symbol bounds for `efZ2GridBasis`. -/
theorem efZ2GridBasis_bounds {n ext0 R C : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2}
    {cInit : CircBuilder (n + ext0)} {mv : Z2MatVecRes cInit w0 w1 a X} {y : Fin C → ZMod 2}
    (gm : Z2GridMulRes cInit w0 w1 mv y) (hExt : CircExtends gm.cOut c) (r0 : Fin R)
    (hBasis : ∀ r : Fin R, (∑ u : Fin C, X r u * y u) = if r = r0 then 1 else 0) :
    (efZ2GridBasis ctx gw0 gw1 gm hExt r0 hBasis).stepDelta ≤
        (6 * C * R + 7 * C + 3 * R + 7) * cRuleStep ∧
      (efZ2GridBasis ctx gw0 gw1 gm hExt r0 hBasis).symDelta ≤
        (6 * C * R + 7 * C + 3 * R + 7) * cRuleSym := by
  dsimp only [efZ2GridBasis]
  exact ⟨Nat.le_of_eq (by ring), Nat.le_of_eq (by ring)⟩

/-- `cSchemaStep ≤ cLtwSchemaStep`. -/
lemma cSchemaStep_le_cLtwSchemaStep : cSchemaStep ≤ cLtwSchemaStep := by
  dsimp only [cLtwSchemaStep]; omega

/-- `cSchemaForm ≤ cLtwSchemaForm`. -/
lemma cSchemaForm_le_cLtwSchemaForm : cSchemaForm ≤ cLtwSchemaForm := by
  dsimp only [cLtwSchemaForm]; omega

/-- `cRuleStep ≤ cLtwStep`. -/
lemma cRuleStep_le_cLtwStep : cRuleStep ≤ cLtwStep := by
  dsimp only [cRuleStep, cLtwStep]
  have := cSchemaStep_le_cLtwSchemaStep
  omega

/-- `cWireSym ≤ cLtwSymM 41`. -/
lemma cWireSym_le_cLtwSymM41 : cWireSym ≤ cLtwSymM 41 := by
  dsimp only [cWireSym, cLtwSymM]
  have h1 : cSchemaStep * cSchemaForm * 41 ≤ cLtwSchemaStep * cLtwSchemaForm * 41 :=
    Nat.mul_le_mul_right 41 (Nat.mul_le_mul cSchemaStep_le_cLtwSchemaStep cSchemaForm_le_cLtwSchemaForm)
  omega

/-- `cRuleSym ≤ cLtwSymM 41`. -/
lemma cRuleSym_le_cLtwSymM41 : cRuleSym ≤ cLtwSymM 41 := by
  dsimp only [cRuleSym, cWireSym, cLtwSymM]
  exact Nat.mul_le_mul_left 16
    (Nat.mul_le_mul_right 41 (Nat.mul_le_mul cSchemaStep_le_cLtwSchemaStep cSchemaForm_le_cLtwSchemaForm))

/-- Step and symbol delta equations for `efFormAndCongr`. -/
lemma efFormAndCongr_deltas {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {φ₁ ψ₁ φ₂ ψ₂ : FregeFormula (n + (ext0 + c.gates.length))}
    {i1 i2 : Nat} (h1 : ctx.b.HasLine i1 (efIff φ₁ φ₂)) (h2 : ctx.b.HasLine i2 (efIff ψ₁ ψ₂))
    (hφ₁ : φ₁.formSize ≤ 41) (hψ₁ : ψ₁.formSize ≤ 41)
    (hφ₂ : φ₂.formSize ≤ 41) (hψ₂ : ψ₂.formSize ≤ 41) :
    (efFormAndCongr ctx h1 h2 hφ₁ hψ₁ hφ₂ hψ₂).stepDelta = cSchemaStep ∧
      (efFormAndCongr ctx h1 h2 hφ₁ hψ₁ hφ₂ hψ₂).symDelta = cWireSym := by
  dsimp only [efFormAndCongr, efWireApply2, efWireApply2M, WirePushed.weaken, cWireSym]
  exact ⟨rfl, rfl⟩

private def efFormAndSwapVar {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (a x b : Nat) :
    WirePushed ctx (efIff (efAnd (efAnd (varAt a) (varAt x)) (varAt b))
      (efAnd (efAnd (varAt a) (varAt b)) (varAt x))) :=
  let σ : Nat → FregeFormula (n + (ext0 + c.gates.length))
    | 0 => varAt a
    | 1 => varAt x
    | _ => varAt b
  have hσ : ∀ v, (σ v).formSize ≤ 1 := fun v => by
    rcases v with _ | _ | _ <;> simp [σ]
  let r := ltwWireSchema0 ctx ltwSchAndSwap ltwSchAndSwap_step ltwSchAndSwap_form σ 1 le_rfl hσ
  r.cast rfl

private lemma efFormAndSwapVar_deltas {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (a x b : Nat) :
    (efFormAndSwapVar ctx a x b).stepDelta = cLtwSchemaStep ∧
      (efFormAndSwapVar ctx a x b).symDelta = cLtwSchemaStep * cLtwSchemaForm * 1 := by
  dsimp only [efFormAndSwapVar, WirePushed.cast, ltwWireSchema0, WirePushed.weaken]
  exact ⟨rfl, rfl⟩

private lemma efWireRefl_deltas {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (u : Nat) :
    (efWireRefl ctx u).stepDelta = cSchemaStep ∧
      (efWireRefl ctx u).symDelta = cWireSym := by
  dsimp only [efWireRefl, efFormIffRefl, efWireApply0, efWireApply0M,
    WirePushed.weaken, cWireSym]
  exact ⟨rfl, rfl⟩

/-- Reassociate `cell = ((a ∧ x) ∧ b)` and `rhs = (a ∧ b)` into `cell ↔ (rhs ∧ x)`. -/
def efWireAndSwap {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {cell lhs rhs a x b : Nat}
    (gCell : IsGateAt c cell (.and lhs b))
    (gLhs : IsGateAt c lhs (.and a x))
    (gRhs : IsGateAt c rhs (.and a b)) :
    WirePushed ctx (efIff (varAt cell) (efAnd (varAt rhs) (varAt x))) :=
  let rUCell := efUnfoldGate ctx gCell
  let rULhs := efUnfoldGate rUCell.out gLhs
  let rURhs := efUnfoldGate rULhs.out gRhs
  let rRx := efWireRefl rURhs.out x
  let rRb := efWireRefl rRx.out b
  let rCg1 := efFormAndCongr rRb.out (rRb.preserve (rRx.preserve (rURhs.preserve rULhs.hasTarget)))
    rRb.hasTarget (by simp) (by simp) (by simp) (by simp)
  let rSwap := efFormAndSwapVar rCg1.out a x b
  let rSRhs := efFormIffSymm rSwap.out
    (rSwap.preserve (rCg1.preserve (rRb.preserve (rRx.preserve rURhs.hasTarget))))
    (by simp) (by simp)
  let rCg2 := efFormAndCongr rSRhs.out rSRhs.hasTarget
    (rSRhs.preserve (rSwap.preserve (rCg1.preserve (rRb.preserve rRx.hasTarget))))
    (by simp) (by simp) (by simp) (by simp)
  let rT1 := efFormIffTrans rCg2.out
    (rCg2.preserve (rSRhs.preserve (rSwap.preserve (rCg1.preserve (rRb.preserve (rRx.preserve
      (rURhs.preserve (rULhs.preserve rUCell.hasTarget))))))))
    (rCg2.preserve (rSRhs.preserve (rSwap.preserve rCg1.hasTarget)))
    (by simp) (by simp) (by simp)
  let rT2 := efFormIffTrans rT1.out rT1.hasTarget
    (rT1.preserve (rCg2.preserve (rSRhs.preserve rSwap.hasTarget)))
    (by simp) (by simp) (by simp)
  let rT3 := efFormIffTrans rT2.out rT2.hasTarget (rT2.preserve (rT1.preserve rCg2.hasTarget))
    (by simp) (by simp) (by simp)
  let rAll := rUCell.bind (rULhs.bind (rURhs.bind (rRx.bind (rRb.bind
    (rCg1.bind (rSwap.bind (rSRhs.bind (rCg2.bind (rT1.bind (rT2.bind rT3))))))))))
  rAll.weaken cLtwStep (cLtwSymM 41)
    (by
      have h0 : rUCell.stepDelta = 0 := (efUnfoldGate_deltas _ _).1
      have h1 : rULhs.stepDelta = 0 := (efUnfoldGate_deltas _ _).1
      have h2 : rURhs.stepDelta = 0 := (efUnfoldGate_deltas _ _).1
      have h3 : rRx.stepDelta = cSchemaStep := (efWireRefl_deltas _ _).1
      have h4 : rRb.stepDelta = cSchemaStep := (efWireRefl_deltas _ _).1
      have h5 : rCg1.stepDelta = cSchemaStep := (efFormAndCongr_deltas _ _ _ _ _ _ _).1
      have h6 : rSwap.stepDelta = cLtwSchemaStep := (efFormAndSwapVar_deltas _ _ _ _).1
      have h7 : rSRhs.stepDelta = cSchemaStep := (efFormIffSymm_deltas _ _ _ _).1
      have h8 : rCg2.stepDelta = cSchemaStep := (efFormAndCongr_deltas _ _ _ _ _ _ _).1
      have h9 : rT1.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h10 : rT2.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have h11 : rT3.stepDelta = cSchemaStep := (efFormIffTrans_deltas _ _ _ _ _ _).1
      have hsc := cSchemaStep_le_cLtwSchemaStep
      change rUCell.stepDelta + (rULhs.stepDelta + (rURhs.stepDelta + (rRx.stepDelta + (rRb.stepDelta +
        (rCg1.stepDelta + (rSwap.stepDelta + (rSRhs.stepDelta + (rCg2.stepDelta + (rT1.stepDelta +
        (rT2.stepDelta + rT3.stepDelta)))))))))) ≤ 16 * cLtwSchemaStep
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
      omega)
    (by
      have h0 : rUCell.symDelta = 0 := (efUnfoldGate_deltas _ _).2
      have h1 : rULhs.symDelta = 0 := (efUnfoldGate_deltas _ _).2
      have h2 : rURhs.symDelta = 0 := (efUnfoldGate_deltas _ _).2
      have h3 : rRx.symDelta = cWireSym := (efWireRefl_deltas _ _).2
      have h4 : rRb.symDelta = cWireSym := (efWireRefl_deltas _ _).2
      have h5 : rCg1.symDelta = cWireSym := (efFormAndCongr_deltas _ _ _ _ _ _ _).2
      have h6 : rSwap.symDelta = cLtwSchemaStep * cLtwSchemaForm * 1 :=
        (efFormAndSwapVar_deltas _ _ _ _).2
      have h7 : rSRhs.symDelta = cWireSym := (efFormIffSymm_deltas _ _ _ _).2
      have h8 : rCg2.symDelta = cWireSym := (efFormAndCongr_deltas _ _ _ _ _ _ _).2
      have h9 : rT1.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h10 : rT2.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have h11 : rT3.symDelta = cWireSym := (efFormIffTrans_deltas _ _ _ _ _ _).2
      have hws : cWireSym ≤ cLtwSchemaStep * cLtwSchemaForm * 41 := by
        dsimp only [cWireSym]
        exact Nat.mul_le_mul_right 41
          (Nat.mul_le_mul cSchemaStep_le_cLtwSchemaStep cSchemaForm_le_cLtwSchemaForm)
      have h1le : cLtwSchemaStep * cLtwSchemaForm * 1 ≤ cLtwSchemaStep * cLtwSchemaForm * 41 :=
        Nat.mul_le_mul_left _ (by decide)
      change rUCell.symDelta + (rULhs.symDelta + (rURhs.symDelta + (rRx.symDelta + (rRb.symDelta +
        (rCg1.symDelta + (rSwap.symDelta + (rSRhs.symDelta + (rCg2.symDelta + (rT1.symDelta +
        (rT2.symDelta + rT3.symDelta)))))))))) ≤ 16 * (cLtwSchemaStep * cLtwSchemaForm * 41)
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
      omega)

/-- Step and symbol bounds for `efWireAndSwap`. -/
theorem efWireAndSwap_bounds {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {cell lhs rhs a x b : Nat}
    (gCell : IsGateAt c cell (.and lhs b))
    (gLhs : IsGateAt c lhs (.and a x))
    (gRhs : IsGateAt c rhs (.and a b)) :
    (efWireAndSwap ctx gCell gLhs gRhs).stepDelta ≤ cLtwStep ∧
      (efWireAndSwap ctx gCell gLhs gRhs).symDelta ≤ cLtwSymM 41 :=
  ⟨le_rfl, le_rfl⟩

section HomogNCABPAndCertCircuits

/-- State-independent transition witness for one layer `sPrev ↦ sNext` under `weights`. -/
structure HomogLayerStepAt {N₀ n W : Nat} (c : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (sPrev sNext : Fin W → Nat) where
  cMV : Fin n → CircBuilder N₀
  mv : ∀ i : Fin n, Z2MatVecRes (cMV i) w0 w1 sPrev (weights i)
  mvExt : ∀ i : Fin n, CircExtends (mv i).cOut c
  dots : ∀ v : Fin W, DotVecAt c w0 (finList fun i => ((mv i).cols v).sum.out) (finList xWires)
  sNextEq : ∀ v : Fin W, sNext v = (dots v).sum.out

/-- Monotonicity of `HomogLayerStepAt` along `CircExtends`. -/
def HomogLayerStepAt.mono {N₀ n W : Nat} {c c' : CircBuilder N₀} (hc : CircExtends c c')
    {w0 w1 : Nat} {xWires : Fin n → Nat} {weights : Fin n → Fin W → Fin W → ZMod 2}
    {sPrev sNext : Fin W → Nat} (st : HomogLayerStepAt c w0 w1 xWires weights sPrev sNext) :
    HomogLayerStepAt c' w0 w1 xWires weights sPrev sNext where
  cMV := st.cMV
  mv := st.mv
  mvExt := fun i => (st.mvExt i).trans hc
  dots := fun v => (st.dots v).mono hc
  sNextEq := st.sNextEq

private structure HomogMVEntry {N₀ R C : Nat} (w0 w1 : Nat)
    (a : Fin R → Nat) (X : Fin R → Fin C → ZMod 2) (cOut : CircBuilder N₀) where
  cMV : CircBuilder N₀
  mv : Z2MatVecRes cMV w0 w1 a X
  ext : CircExtends mv.cOut cOut

private def HomogMVEntry.mono {N₀ R C : Nat} {w0 w1 : Nat}
    {a : Fin R → Nat} {X : Fin R → Fin C → ZMod 2} {c c' : CircBuilder N₀}
    (hc : CircExtends c c') (e : HomogMVEntry w0 w1 a X c) :
    HomogMVEntry w0 w1 a X c' :=
  ⟨e.cMV, e.mv, e.ext.trans hc⟩

private structure HomogLayerMVLoopRes {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (sPrev : Fin W → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  entries : ∀ (i : Fin n), i.val < m → HomogMVEntry w0 w1 sPrev (weights i) cOut
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (W * (3 * W + 1))

private def circHomogLayerMVLoopStep {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (sPrev : Fin W → Nat) (hs : ∀ v, sPrev v < cInit.numWires)
    (weights : Fin n → Fin W → Fin W → ZMod 2)
    (k : Nat) (hm : k + 1 ≤ n) (ih : HomogLayerMVLoopRes cInit w0 w1 sPrev weights k) :
    HomogLayerMVLoopRes cInit w0 w1 sPrev weights (k + 1) :=
  let ik : Fin n := ⟨k, hm⟩
  let mvNew := circZ2MatVec ih.cOut w0 w1 (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1)
    sPrev (fun v => ih.ext.lt_numWires (hs v)) (weights ik)
  { cOut := mvNew.cOut
    ext := ih.ext.trans mvNew.ext
    entries := fun i hi => by
      by_cases hik : i = ik
      · subst hik
        exact ⟨ih.cOut, mvNew, CircExtends.refl _⟩
      · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
        exact (ih.entries i (by omega)).mono mvNew.ext
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := mvNew.gatesBound
      rw [Nat.succ_mul]; omega }

private def circHomogLayerMVLoop {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (sPrev : Fin W → Nat) (hs : ∀ v, sPrev v < cInit.numWires)
    (weights : Fin n → Fin W → Fin W → ZMod 2) :
    ∀ (m : Nat), m ≤ n → HomogLayerMVLoopRes cInit w0 w1 sPrev weights m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        entries := fun _ hi => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circHomogLayerMVLoopStep cInit w0 w1 hw0 hw1 sPrev hs weights k hm
        (circHomogLayerMVLoop cInit w0 w1 hw0 hw1 sPrev hs weights k (Nat.le_of_succ_le hm))
termination_by m _ => m

private structure HomogLayerDotLoopRes {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (sPrev : Fin W → Nat)
    (weights : Fin n → Fin W → Fin W → ZMod 2)
    (cMV : Fin n → CircBuilder N₀) (mv : ∀ i : Fin n, Z2MatVecRes (cMV i) w0 w1 sPrev (weights i))
    (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  dots : ∀ (v : Fin W), v.val < m →
    DotVecAt cOut w0 (finList fun i => ((mv i).cols v).sum.out) (finList xWires)
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (3 * n + 1)

private def circHomogLayerDotLoopStep {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (sPrev : Fin W → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (cMV : Fin n → CircBuilder N₀) (mv : ∀ i : Fin n, Z2MatVecRes (cMV i) w0 w1 sPrev (weights i))
    (mvExt : ∀ i : Fin n, CircExtends (mv i).cOut cInit)
    (k : Nat) (hm : k + 1 ≤ W)
    (ih : HomogLayerDotLoopRes cInit w0 w1 xWires sPrev weights cMV mv k) :
    HomogLayerDotLoopRes cInit w0 w1 xWires sPrev weights cMV mv (k + 1) :=
  let vk : Fin W := ⟨k, hm⟩
  let dNew := circDotVec ih.cOut w0 (ih.ext.lt_numWires hw0)
    (finList fun i => ((mv i).cols vk).sum.out) (finList xWires)
    (by simp)
    (finList_mem_lt _ fun i => ih.ext.lt_numWires ((mvExt i).lt_numWires ((mv i).cols vk).outLt))
    (finList_mem_lt xWires fun i => ih.ext.lt_numWires (hxW i))
  { cOut := dNew.cOut
    ext := ih.ext.trans dNew.extendsC
    dots := fun v hv => by
      by_cases hvk : v = vk
      · subst hvk; exact dNew.toAt
      · have hne : v.val ≠ k := fun h => hvk (Fin.ext h)
        exact (ih.dots v (by omega)).mono dNew.extendsC
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := dNew.gatesBound
      rw [finList_length] at h2
      rw [Nat.succ_mul]; omega }

private def circHomogLayerDotLoop {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (sPrev : Fin W → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (cMV : Fin n → CircBuilder N₀) (mv : ∀ i : Fin n, Z2MatVecRes (cMV i) w0 w1 sPrev (weights i))
    (mvExt : ∀ i : Fin n, CircExtends (mv i).cOut cInit) :
    ∀ (m : Nat), m ≤ W → HomogLayerDotLoopRes cInit w0 w1 xWires sPrev weights cMV mv m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        dots := fun _ hv => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circHomogLayerDotLoopStep cInit w0 w1 hw0 xWires hxW sPrev weights cMV mv mvExt k hm
        (circHomogLayerDotLoop cInit w0 w1 hw0 xWires hxW sPrev weights cMV mv mvExt k
          (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Result of constructing one homogeneous ABP transition layer `sPrev ↦ sNext`. -/
structure HomogLayerStepRes {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (sPrev : Fin W → Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  sNext : Fin W → Nat
  sNextLt : ∀ v, sNext v < cOut.numWires
  stepAt : HomogLayerStepAt cOut w0 w1 xWires weights sPrev sNext
  gatesBound : cOut.gates.length ≤ cInit.gates.length + n * (W * (3 * W + 1)) + W * (3 * n + 1)

/-- Build one homogeneous transition layer `sNext[v] = ∑_i (sPrev ᵥ* weights i)[v] ∧ xWires[i]`. -/
def circHomogLayerStep {N₀ n W : Nat} (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (sPrev : Fin W → Nat) (hs : ∀ v, sPrev v < cInit.numWires)
    (weights : Fin n → Fin W → Fin W → ZMod 2) :
    HomogLayerStepRes cInit w0 w1 xWires weights sPrev :=
  let mvLoop := circHomogLayerMVLoop cInit w0 w1 hw0 hw1 sPrev hs weights n le_rfl
  let dotLoop := circHomogLayerDotLoop mvLoop.cOut w0 w1 (mvLoop.ext.lt_numWires hw0)
    xWires (fun i => mvLoop.ext.lt_numWires (hxW i)) sPrev weights
    (fun i => (mvLoop.entries i i.isLt).cMV)
    (fun i => (mvLoop.entries i i.isLt).mv)
    (fun i => (mvLoop.entries i i.isLt).ext) W le_rfl
  { cOut := dotLoop.cOut
    ext := mvLoop.ext.trans dotLoop.ext
    sNext := fun v => (dotLoop.dots v v.isLt).sum.out
    sNextLt := fun v => (dotLoop.dots v v.isLt).outLt
    stepAt :=
      { cMV := fun i => (mvLoop.entries i i.isLt).cMV
        mv := fun i => (mvLoop.entries i i.isLt).mv
        mvExt := fun i => (mvLoop.entries i i.isLt).ext.trans dotLoop.ext
        dots := fun v => dotLoop.dots v v.isLt
        sNextEq := fun _ => rfl }
    gatesBound := by
      have h1 := mvLoop.gatesBound
      have h2 := dotLoop.gatesBound
      omega }

/-- Circuit witness realizing every layer `0..d` and output dot product of `A : HomogNCABP`. -/
structure HomogABPWitness {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cInit : CircBuilder N₀) (w0 w1 : Nat) (xWires : Fin n → Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  sWires : ∀ (t : Nat), t ≤ d → Fin W → Nat
  sLt : ∀ t ht v, sWires t ht v < cOut.numWires
  sZero : ∀ v, sWires 0 (Nat.zero_le d) v = z2Wire w0 w1 (A.startVec v)
  steps : ∀ t : Fin d,
    HomogLayerStepAt cOut w0 w1 xWires (A.layerWeight t)
      (sWires t.val (Nat.le_of_lt t.isLt)) (sWires (t.val + 1) t.isLt)
  accDot : DotVecAt cOut w0 (finList (sWires d le_rfl))
    (finList fun v => z2Wire w0 w1 (A.acceptVec v))

/-- Output wire of a `HomogABPWitness`. -/
def HomogABPWitness.outWire {N₀ n d W : Nat} {A : HomogNCABP (ZMod 2) n d W}
    {cInit : CircBuilder N₀} {w0 w1 : Nat} {xWires : Fin n → Nat}
    (hw : HomogABPWitness A cInit w0 w1 xWires) : Nat :=
  hw.accDot.sum.out

/-- Loop state building layers `0..m` of `A : HomogNCABP` sequentially. -/
structure HomogABPLayersLoopRes {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cInit : CircBuilder N₀) (w0 w1 : Nat) (xWires : Fin n → Nat) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cInit cOut
  sWires : ∀ (t : Nat), t ≤ m → Fin W → Nat
  sLt : ∀ t ht v, sWires t ht v < cOut.numWires
  sZero : ∀ v, sWires 0 (Nat.zero_le m) v = z2Wire w0 w1 (A.startVec v)
  steps : ∀ (t : Nat) (ht : t < m) (htd : t < d),
    HomogLayerStepAt cOut w0 w1 xWires (A.layerWeight ⟨t, htd⟩)
      (sWires t (Nat.le_of_lt ht)) (sWires (t + 1) ht)
  gatesBound : cOut.gates.length ≤ cInit.gates.length + m * (n * (W * (3 * W + 1)) + W * (3 * n + 1))

private def circHomogABPLayersLoopStep {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires)
    (k : Nat) (hm : k + 1 ≤ d)
    (ih : HomogABPLayersLoopRes A cInit w0 w1 xWires k) :
    HomogABPLayersLoopRes A cInit w0 w1 xWires (k + 1) :=
  let tk : Fin d := ⟨k, hm⟩
  let st := circHomogLayerStep ih.cOut w0 w1 (ih.ext.lt_numWires hw0) (ih.ext.lt_numWires hw1)
    xWires (fun i => ih.ext.lt_numWires (hxW i)) (ih.sWires k le_rfl)
    (fun v => ih.sLt k le_rfl v) (A.layerWeight tk)
  { cOut := st.cOut
    ext := ih.ext.trans st.ext
    sWires := fun t ht => if htk : t ≤ k then ih.sWires t htk else st.sNext
    sLt := fun t ht v => by
      by_cases htk : t ≤ k
      · simp only [htk, ↓reduceDIte]; exact st.ext.lt_numWires (ih.sLt t htk v)
      · simp only [htk, ↓reduceDIte]; exact st.sNextLt v
    sZero := fun v => by
      have h0 : (0 : Nat) ≤ k := Nat.zero_le k
      simp only [h0, ↓reduceDIte]
      exact ih.sZero v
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

/-- Build layers `0..m` (`m ≤ d`) of `A : HomogNCABP` sequentially atop `cInit`. -/
def circHomogABPLayersLoop {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires) :
    ∀ (m : Nat), m ≤ d → HomogABPLayersLoopRes A cInit w0 w1 xWires m
  | 0, _ =>
      { cOut := cInit
        ext := CircExtends.refl _
        sWires := fun _ _ v => z2Wire w0 w1 (A.startVec v)
        sLt := fun _ _ v => z2Wire_lt hw0 hw1 _
        sZero := fun _ => rfl
        steps := fun _ ht => by omega
        gatesBound := by simp }
  | k + 1, hm =>
      circHomogABPLayersLoopStep A cInit w0 w1 hw0 hw1 xWires hxW k hm
        (circHomogABPLayersLoop A cInit w0 w1 hw0 hw1 xWires hxW k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Build a circuit witness for `A : HomogNCABP (ZMod 2) n d W` on input wires `xWires`. -/
def circHomogNCABP {N₀ n d W : Nat} (A : HomogNCABP (ZMod 2) n d W)
    (cInit : CircBuilder N₀) (w0 w1 : Nat)
    (hw0 : w0 < cInit.numWires) (hw1 : w1 < cInit.numWires)
    (xWires : Fin n → Nat) (hxW : ∀ i, xWires i < cInit.numWires) :
    HomogABPWitness A cInit w0 w1 xWires :=
  let layers := circHomogABPLayersLoop A cInit w0 w1 hw0 hw1 xWires hxW d le_rfl
  let dDot := circDotVec layers.cOut w0 (layers.ext.lt_numWires hw0)
    (finList (layers.sWires d le_rfl)) (finList fun v => z2Wire w0 w1 (A.acceptVec v))
    (by simp)
    (finList_mem_lt _ fun v => layers.sLt d le_rfl v)
    (finList_mem_lt _ fun v => layers.ext.lt_numWires (z2Wire_lt hw0 hw1 _))
  { cOut := dDot.cOut
    ext := layers.ext.trans dDot.extendsC
    sWires := layers.sWires
    sLt := fun t ht v => dDot.extendsC.lt_numWires (layers.sLt t ht v)
    sZero := layers.sZero
    steps := fun t => (layers.steps t.val t.isLt t.isLt).mono dDot.extendsC
    accDot := dDot.toAt }

/-- Pre-built `WireGrid W` of `(step.dots u).prods[i] ∧ z2Wire w0 w1 (colVec u)` built atop `cCur`. -/
structure HomogCommGridRes {N₀ n W : Nat} (cAlpha cCur : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (colVec : Fin W → ZMod 2) where
  cOut : CircBuilder N₀
  ext : CircExtends cCur cOut
  rowTerms : List (List Nat)
  grid : WireGrid W
  gridValid : grid.Valid cOut w0
  rowTermsLen : rowTerms.length = n
  rowTermsInnerLen : ∀ r ∈ rowTerms, r.length = W
  rowTermsGate : ∀ (i : Fin n) (u : Fin W) (hi : i.val < rowTerms.length)
      (hu : u.val < (rowTerms[i.val]'hi).length),
    let row := rowTerms[i.val]'hi
    IsGateAt cOut (row[u.val]'hu)
      (.and ((step.dots u).prods[i.val]'(by
          rw [(step.dots u).lenEq, finList_length]; exact i.isLt))
        (z2Wire w0 w1 (colVec u)))
  gridRowElems : grid.rowSums.map WireSum.elems = rowTerms
  gridColsLen : grid.cols.length = W
  gridColElems : ∀ (j : Nat) (_hj : j < grid.cols.length),
    grid.cols[j].elems = rowTerms.map (fun r => r.getD j w0)
  gatesBound : cOut.gates.length ≤ cCur.gates.length + n * W + (n + 1) * (3 * W + 1)

private structure HomogCommRowsLoopRes {N₀ n W : Nat} (cAlpha cCur : CircBuilder N₀) (w0 w1 : Nat)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (colVec : Fin W → ZMod 2) (m : Nat) where
  cOut : CircBuilder N₀
  ext : CircExtends cCur cOut
  rows : List (List Nat)
  rowsLen : rows.length = m
  innerLen : ∀ r ∈ rows, r.length = W
  memLt : ∀ r ∈ rows, ∀ w ∈ r, w < cOut.numWires
  gatesOk : ∀ (i : Fin n) (u : Fin W) (hi : i.val < rows.length)
      (hu : u.val < (rows[i.val]'hi).length),
    let row := rows[i.val]'hi
    IsGateAt cOut (row[u.val]'hu)
      (.and ((step.dots u).prods[i.val]'(by
          rw [(step.dots u).lenEq, finList_length]; exact i.isLt))
        (z2Wire w0 w1 (colVec u)))
  gatesBound : cOut.gates.length ≤ cCur.gates.length + m * W

private def circHomogCommRowsLoopStep {N₀ n W : Nat} (cAlpha cCur : CircBuilder N₀)
    (hExtA : CircExtends cAlpha cCur) (w0 w1 : Nat)
    (hw0 : w0 < cCur.numWires) (hw1 : w1 < cCur.numWires)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (colVec : Fin W → ZMod 2)
    (k : Nat) (hm : k + 1 ≤ n)
    (ih : HomogCommRowsLoopRes cAlpha cCur w0 w1 xWires weights alphaPrev alphaNext step colVec k) :
    HomogCommRowsLoopRes cAlpha cCur w0 w1 xWires weights alphaPrev alphaNext step colVec (k + 1) :=
  let ik : Fin n := ⟨k, hm⟩
  let xs : List Nat := finList fun u : Fin W =>
    (step.dots u).prods[k]'(by rw [(step.dots u).lenEq, finList_length]; exact hm)
  let ys : List Nat := finList fun u : Fin W => z2Wire w0 w1 (colVec u)
  let pa := circPairAnd ih.cOut xs ys (by simp [xs, ys])
    (finList_mem_lt _ fun u => by
      have hg := ((step.dots u).gatesOk k (by rw [(step.dots u).lenEq, finList_length]; exact hm)).mono
        hExtA
      exact ih.ext.lt_numWires hg.lt)
    (finList_mem_lt _ fun u => ih.ext.lt_numWires (z2Wire_lt hw0 hw1 _))
  { cOut := pa.cOut
    ext := ih.ext.trans pa.extendsC
    rows := ih.rows ++ [pa.prods]
    rowsLen := by simp [ih.rowsLen]
    innerLen := fun r hr => by
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact ih.innerLen r hr1
      · rw [List.mem_singleton.mp hr2, pa.lenEq]; simp [xs]
    memLt := fun r hr w hw => by
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact pa.extendsC.lt_numWires (ih.memLt r hr1 w hw)
      · rw [List.mem_singleton.mp hr2] at hw; exact pa.prodsLt w hw
    gatesOk := fun i u hi hu => by
      let rows' := ih.rows ++ [pa.prods]
      by_cases hik : i.val < k
      · have hi1 : i.val < ih.rows.length := by rw [ih.rowsLen]; exact hik
        have hget : rows'[i.val]'hi = ih.rows[i.val]'hi1 := List.getElem_append_left hi1
        let row := rows'[i.val]'hi
        let row0 := ih.rows[i.val]'hi1
        have hu1 : u.val < row0.length := by
          change u.val < row.length at hu; simpa [row, row0, hget] using hu
        have helem : row[u.val]'hu = row0[u.val]'hu1 := by simp only [row, row0, hget]
        change IsGateAt pa.cOut (row[u.val]'hu) _
        rw [helem]
        exact (ih.gatesOk i u hi1 hu1).mono pa.extendsC
      · have hieq : i.val = k := by simp [ih.rowsLen] at hi; omega
        have hi_eq : i = ik := Fin.ext hieq
        subst hi_eq
        let row := rows'[ik.val]'hi
        have hget : row = pa.prods := by
          dsimp only [row, rows']
          rw [List.getElem_append_right (by rw [ih.rowsLen])]
          simp [ih.rowsLen]
        have hup : u.val < pa.prods.length := by
          change u.val < row.length at hu; simpa [hget] using hu
        have hpa := pa.gatesOk u.val hup
        have hgetElem : row[u.val]'hu = pa.prods[u.val]'hup := by simp [hget]
        have h1 : xs.getD u.val 0 =
            (step.dots u).prods[ik.val]'(by
              rw [(step.dots u).lenEq, finList_length]; exact ik.isLt) := by
          dsimp only [xs]; exact finList_getD _ u.val u.isLt
        have h2 : ys.getD u.val 0 = z2Wire w0 w1 (colVec u) := by
          dsimp only [ys]; exact finList_getD _ u.val u.isLt
        rw [h1, h2] at hpa
        change IsGateAt pa.cOut (row[u.val]'hu) _
        rw [hgetElem]
        exact hpa
    gatesBound := by
      have h1 := ih.gatesBound
      have h2 := pa.gatesBound
      have hxs : xs.length = W := by simp [xs]
      rw [hxs] at h2
      rw [Nat.succ_mul]; omega }

private def circHomogCommRowsLoop {N₀ n W : Nat} (cAlpha cCur : CircBuilder N₀)
    (hExtA : CircExtends cAlpha cCur) (w0 w1 : Nat)
    (hw0 : w0 < cCur.numWires) (hw1 : w1 < cCur.numWires)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (colVec : Fin W → ZMod 2) :
    ∀ (m : Nat), m ≤ n →
      HomogCommRowsLoopRes cAlpha cCur w0 w1 xWires weights alphaPrev alphaNext step colVec m
  | 0, _ =>
      { cOut := cCur
        ext := CircExtends.refl _
        rows := []
        rowsLen := rfl
        innerLen := fun _ h => nomatch h
        memLt := fun _ h => nomatch h
        gatesOk := fun _ _ hi => nomatch hi
        gatesBound := by simp }
  | k + 1, hm =>
      circHomogCommRowsLoopStep cAlpha cCur hExtA w0 w1 hw0 hw1 xWires weights alphaPrev alphaNext
        step colVec k hm
        (circHomogCommRowsLoop cAlpha cCur hExtA w0 w1 hw0 hw1 xWires weights alphaPrev alphaNext
          step colVec k (Nat.le_of_succ_le hm))
termination_by m _ => m

/-- Build the bilinear commutator grid `((step.dots u).prods[i] ∧ z2Wire w0 w1 (colVec u))` atop `cCur`. -/
def circHomogCommGrid {N₀ n W : Nat} (cAlpha cCur : CircBuilder N₀)
    (hExtA : CircExtends cAlpha cCur) (w0 w1 : Nat)
    (hw0 : w0 < cCur.numWires) (hw1 : w1 < cCur.numWires)
    (xWires : Fin n → Nat) (weights : Fin n → Fin W → Fin W → ZMod 2)
    (alphaPrev alphaNext : Fin W → Nat)
    (step : HomogLayerStepAt cAlpha w0 w1 xWires weights alphaPrev alphaNext)
    (colVec : Fin W → ZMod 2) :
    HomogCommGridRes cAlpha cCur w0 w1 xWires weights alphaPrev alphaNext step colVec :=
  let rr := circHomogCommRowsLoop cAlpha cCur hExtA w0 w1 hw0 hw1 xWires weights alphaPrev alphaNext
    step colVec n le_rfl
  let gr := circWireGrid rr.cOut w0 (rr.ext.lt_numWires hw0) W rr.rows rr.innerLen rr.memLt
  { cOut := gr.cb
    ext := rr.ext.trans gr.ext
    rowTerms := rr.rows
    grid := gr.grid
    gridValid := gr.valid
    rowTermsLen := rr.rowsLen
    rowTermsInnerLen := rr.innerLen
    rowTermsGate := fun i u hi hu => (rr.gatesOk i u hi hu).mono gr.ext
    gridRowElems := gr.rowElems
    gridColsLen := gr.colsLen
    gridColElems := gr.colElems
    gatesBound := by
      have h1 := rr.gatesBound
      have h2 := gr.gatesLe
      rw [rr.rowsLen] at h2
      omega }

end HomogNCABPAndCertCircuits

end EFHomogAndFormulaVerify

end PNP.LiTzameretWang

end
