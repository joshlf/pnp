/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0PKTBitVecCore

/-!
# Cook–Nguyen Chapter X §2: `VTC⁰ ⊢ RFN_d(PKT)`

Formalizes the two-sorted `Σ^B_0` encoding (`Section 2`) and constructive syntactic proof
of `RFN_d(PKT)` (`vtc0_proves_pkt_reflection`, `Section 3`) inside `VTC⁰ = V⁰ + NUMONES`.
-/

namespace PNP.VTC0PKTReflection

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.VTC0ToTC0FregeTranslation

local macro "v0step" : tactic => `(tactic| (first
  | with_reducible rfl
  | with_reducible_and_instances exact v0InHead
  | assumption
  | refine v0InTail ?_))
local macro "v0lhs1" : tactic => `(tactic| first | exact v0mem_nil | refine v0mem_cons ?_ ?_)
local macro "v0lhs5" : tactic => `(tactic| (
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1))
local macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step; all_goals try v0step; all_goals try v0step
  all_goals try v0step; all_goals try v0step; all_goals try v0step))

local macro "v0r" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm, mem2D,
    rowBV_bitAt, zeroBV_bitAt, oneBV_bitAt, negBV_bitAt, binSumBV_bitAt]
  v0lhs5; v0lhs5; v0lhs5; v0lhs5; v0lhs5; v0lhs5
  all_goals (try intro _ _)
  v0step6; v0step6; v0step6; v0step6; v0step6))

/-! ## Section 2: Two-Sorted `Σ^B_0` Encoding of Depth-`≤ d` `PKT` Refutations -/

/-- Index `0` for `n` (propositional variables in `CNF n`). -/
def vN : Nat := 0
/-- Index `1` for `c` (number of CNF clauses). -/
def vC : Nat := 1
/-- Index `2` for `f` (number of DAG nodes in formulas, `1 ≤ f`). -/
def vF : Nat := 2
/-- Index `3` for `s - 1` (`stride = s` satisfies every fan-in `< stride - 1`). -/
def vSm1 : Nat := 3
/-- Index `4` for `m` (number of proof steps, `1 ≤ m`). -/
def vM : Nat := 4

/-- Child/threshold array stride `vSm1 + 1 ≥ 1`. -/
abbrev pktStride : NumTerm := .add (.var vSm1) .one
/-- Total entry count `vF * pktStride` of per-node child-evaluation bitmaps. -/
abbrev pktCELen : NumTerm := .mul (.var vF) pktStride
/-- Safe binary counter width `vF * pktStride + 4` preventing carry overflow. -/
abbrev pktWTerm : NumTerm := .add pktCELen (numConst 4)

/-- `sAlpha = 0`: propositional input assignment `α` (`len = vN`). -/
def sAlpha : Nat := 0
/-- `sCPos = 1`: CNF positive literal incidence (`len = vC * vN`). -/
def sCPos : Nat := 1
/-- `sCNeg = 2`: CNF negative literal incidence (`len = vC * vN`). -/
def sCNeg : Nat := 2
/-- `sKindVar = 3`: `.var` node indicator (`len = vF`). -/
def sKindVar : Nat := 3
/-- `sKindC0 = 4`: `.const false` node indicator (`len = vF`). -/
def sKindC0 : Nat := 4
/-- `sKindC1 = 5`: `.const true` node indicator (`len = vF`). -/
def sKindC1 : Nat := 5
/-- `sKindNeg = 6`: `.neg` node indicator (`len = vF`). -/
def sKindNeg : Nat := 6
/-- `sKindAnd = 7`: `.andList` node indicator (`len = vF`). -/
def sKindAnd : Nat := 7
/-- `sKindOr = 8`: `.orList` node indicator (`len = vF`). -/
def sKindOr : Nat := 8
/-- `sKindTh = 9`: `.th` node indicator (`len = vF`). -/
def sKindTh : Nat := 9
/-- `sVarLit = 10`: variable index for `.var` nodes (`len = vF * vN`). -/
def sVarLit : Nat := 10
/-- `sNegCh = 11`: child edge for `.neg` nodes (`len = vF * vF`). -/
def sNegCh : Nat := 11
/-- `sBase = 12`: unique non-`.neg` core target `stripNeg` (`len = vF * vF`). -/
def sBase : Nat := 12
/-- `sPar = 13`: negation parity from node to its `sBase` core (`len = vF`). -/
def sPar : Nat := 13
/-- `sChAct = 14`: active child slot mask (`len = vF * pktStride`). -/
def sChAct : Nat := 14
/-- `sChId = 15`: child node incidence (`len = vF * pktStride * vF`). -/
def sChId : Nat := 15
/-- `sThK = 16`: unary threshold mask `j < effK` (`len = vF * pktStride`). -/
def sThK : Nat := 16
/-- `sDepthLe = 17`: `depth ≤ ℓ` indicator for `0 ≤ ℓ ≤ d` (`len = vF * (d + 1)`). -/
def sDepthLe : Nat := 17
/-- `sL = 18`: sequent LHS formula membership (`len = vM * vF`). -/
def sL : Nat := 18
/-- `sR = 19`: sequent RHS formula membership (`len = vM * vF`). -/
def sR : Nat := 19

/-- 3D bit lookup `(i * s₁ + j) * s₂ + k` in string `X`. -/
def mem3D (X : Nat) (s₁ s₂ i j k : NumTerm) : SigmaB0Form :=
  .mem (.add (.mul (.add (.mul i s₁) j) s₂) k) X

private theorem mem3D_shape {C : List SigmaB0Form} {r₁ r₂ : Nat → NumTerm} (X : Nat)
    {s₁ s₂ t₁ t₂ i₁ i₂ j₁ j₂ k₁ k₂ : NumTerm}
    (hs1 : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L s₁ = evalSub r₂ ρ L t₁)
    (hs2 : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L s₂ = evalSub r₂ ρ L t₂)
    (hi : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L i₁ = evalSub r₂ ρ L i₂)
    (hj : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L j₁ = evalSub r₂ ρ L j₂)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L k₁ = evalSub r₂ ρ L k₂) :
    SameArithShapeEnv C r₁ r₂ (mem3D X s₁ s₂ i₁ j₁ k₁) (mem3D X t₁ t₂ i₂ j₂ k₂) := by
  refine ⟨rfl, fun ρ L hC => ?_⟩
  change (evalSub r₁ ρ L i₁ * evalSub r₁ ρ L s₁ + evalSub r₁ ρ L j₁) * evalSub r₁ ρ L s₂ +
      evalSub r₁ ρ L k₁ =
    (evalSub r₂ ρ L i₂ * evalSub r₂ ρ L t₁ + evalSub r₂ ρ L j₂) * evalSub r₂ ρ L t₂ +
      evalSub r₂ ρ L k₂
  rw [hs1 ρ L hC, hs2 ρ L hC, hi ρ L hC, hj ρ L hC, hk ρ L hC]

/-- Two-sorted length context `pktLenCtx d` for all 20 encoded input strings. -/
def pktLenCtx (d : Nat) : List (Nat × NumTerm) :=
  [ (sAlpha, .var vN)
  , (sCPos, .mul (.var vC) (.var vN))
  , (sCNeg, .mul (.var vC) (.var vN))
  , (sKindVar, .var vF)
  , (sKindC0, .var vF)
  , (sKindC1, .var vF)
  , (sKindNeg, .var vF)
  , (sKindAnd, .var vF)
  , (sKindOr, .var vF)
  , (sKindTh, .var vF)
  , (sVarLit, .mul (.var vF) (.var vN))
  , (sNegCh, .mul (.var vF) (.var vF))
  , (sBase, .mul (.var vF) (.var vF))
  , (sPar, .var vF)
  , (sChAct, .mul (.var vF) pktStride)
  , (sChId, .mul (.mul (.var vF) pktStride) (.var vF))
  , (sThK, .mul (.var vF) pktStride)
  , (sDepthLe, .mul (.var vF) (numConst (d + 1)))
  , (sL, .mul (.var vM) (.var vF))
  , (sR, .mul (.var vM) (.var vF)) ]

/-- `Σ^B_0` CNF satisfaction predicate: every clause `i < vC` has a true positive or false
negative variable under `sAlpha`. -/
def pktSatCNF : SigmaB0Form :=
  let i := 11; let v := 19
  .bAll i (.var vC)
    (.bEx v (.var vN)
      (.or
        (.and (mem2D sCPos (.var vN) (.var i) (.var v)) (.mem (.var v) sAlpha))
        (.and (mem2D sCNeg (.var vN) (.var i) (.var v)) (.neg (.mem (.var v) sAlpha)))))

private def subSubset (X : Nat) (src dst : NumTerm) : SigmaB0Form :=
  .bAll 14 (.var vF) (.imp (mem2D X (.var vF) src (.var 14)) (mem2D X (.var vF) dst (.var 14)))

private def subSubset1 (X : Nat) (src dst e1 : NumTerm) : SigmaB0Form :=
  .bAll 14 (.var vF)
    (.imp (mem2D X (.var vF) src (.var 14)) (.or (mem2D X (.var vF) dst (.var 14)) (.eq (.var 14) e1)))

private def subSubset2 (X : Nat) (src dst e1 e2 : NumTerm) : SigmaB0Form :=
  .bAll 14 (.var vF)
    (.imp (mem2D X (.var vF) src (.var 14))
      (.or (mem2D X (.var vF) dst (.var 14)) (.or (.eq (.var 14) e1) (.eq (.var 14) e2))))

private def pktStepAx (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF) (.and (mem2D sL (.var vF) t (.var 20)) (mem2D sR (.var vF) t (.var 20)))

private def pktStepHyp (t : NumTerm) : SigmaB0Form :=
  let litMatch (parNeg : Bool) : SigmaB0Form :=
    .bEx 12 pktStride
      (.and (mem2D sChAct pktStride (.var 20) (.var 12))
        (.bEx 16 (.var vF) (.bEx 15 (.var vF)
          (.and (mem3D sChId pktStride (.var vF) (.var 20) (.var 12) (.var 16))
            (.and (if parNeg then .mem (.var 16) sPar else .neg (.mem (.var 16) sPar))
              (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
                (.and (.mem (.var 15) sKindVar)
                  (mem2D sVarLit (.var vN) (.var 15) (.var 19)))))))))
  .bEx 11 (.var vC) (.bEx 20 (.var vF)
    (.and (mem2D sR (.var vF) t (.var 20))
      (.and (.neg (.mem (.var 20) sKindNeg))
        (.and (.mem (.var 20) sKindOr)
          (.bAll 19 (.var vN)
            (.and
              (.imp (mem2D sCPos (.var vN) (.var 11) (.var 19)) (litMatch false))
              (.imp (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (litMatch true))))))))

private def pktStepConstFalseL (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF)
    (.and (mem2D sL (.var vF) t (.var 20))
      (.and (.neg (.mem (.var 20) sKindNeg)) (.mem (.var 20) sKindC0)))

private def pktStepConstTrueR (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF)
    (.and (mem2D sR (.var vF) t (.var 20))
      (.and (.neg (.mem (.var 20) sKindNeg)) (.mem (.var 20) sKindC1)))

private def pktStepStruct (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.and (subSubset sL (.var 11) t) (subSubset sR (.var 11) t))

private def pktStepCut (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 12 t (.bEx 29 (.var vF)
    (andListForm
      [ subSubset sL (.var 11) t
      , subSubset1 sR (.var 11) t (.var 29)
      , subSubset1 sL (.var 12) t (.var 29)
      , subSubset sR (.var 12) t ])))

private def pktStepNegL (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 20 (.var vF) (.bEx 29 (.var vF)
    (andListForm
      [ mem2D sL (.var vF) t (.var 20)
      , .mem (.var 20) sKindNeg
      , mem2D sNegCh (.var vF) (.var 20) (.var 29)
      , subSubset sL (.var 11) t
      , subSubset1 sR (.var 11) t (.var 29) ])))

private def pktStepNegR (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 20 (.var vF) (.bEx 29 (.var vF)
    (andListForm
      [ mem2D sR (.var vF) t (.var 20)
      , .mem (.var 20) sKindNeg
      , mem2D sNegCh (.var vF) (.var 20) (.var 29)
      , subSubset1 sL (.var 11) t (.var 29)
      , subSubset sR (.var 11) t ])))

private def pktStepAndL (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF)
    (andListForm
      [ mem2D sL (.var vF) t (.var 20)
      , .neg (.mem (.var 20) sKindNeg)
      , .mem (.var 20) sKindAnd
      , mem2D sChAct pktStride (.var 20) (.var 28)
      , mem3D sChId pktStride (.var vF) (.var 20) (.var 28) (.var 16)
      , subSubset1 sL (.var 11) t (.var 16)
      , subSubset sR (.var 11) t ]))))

private def pktStepAndR (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF)
    (andListForm
      [ mem2D sR (.var vF) t (.var 20)
      , .neg (.mem (.var 20) sKindNeg)
      , .mem (.var 20) sKindAnd
      , .bAll 12 pktStride
          (.imp (mem2D sChAct pktStride (.var 20) (.var 12))
            (.bEx 16 (.var vF) (.bEx 13 t
              (andListForm
                [ mem3D sChId pktStride (.var vF) (.var 20) (.var 12) (.var 16)
                , subSubset sL (.var 13) t
                , subSubset1 sR (.var 13) t (.var 16) ])))) ])

private def pktStepOrL (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF)
    (andListForm
      [ mem2D sL (.var vF) t (.var 20)
      , .neg (.mem (.var 20) sKindNeg)
      , .mem (.var 20) sKindOr
      , .bAll 12 pktStride
          (.imp (mem2D sChAct pktStride (.var 20) (.var 12))
            (.bEx 16 (.var vF) (.bEx 13 t
              (andListForm
                [ mem3D sChId pktStride (.var vF) (.var 20) (.var 12) (.var 16)
                , subSubset1 sL (.var 13) t (.var 16)
                , subSubset sR (.var 13) t ])))) ])

private def pktStepOrR (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF)
    (andListForm
      [ mem2D sR (.var vF) t (.var 20)
      , .neg (.mem (.var 20) sKindNeg)
      , .mem (.var 20) sKindOr
      , mem2D sChAct pktStride (.var 20) (.var 28)
      , mem3D sChId pktStride (.var vF) (.var 20) (.var 28) (.var 16)
      , subSubset sL (.var 11) t
      , subSubset1 sR (.var 11) t (.var 16) ]))))

private def pktStepThZeroR (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF)
    (andListForm
      [ mem2D sR (.var vF) t (.var 20)
      , .neg (.mem (.var 20) sKindNeg)
      , .mem (.var 20) sKindTh
      , .neg (mem2D sThK pktStride (.var 20) .zero) ])

private def pktStepThEmptyL (t : NumTerm) : SigmaB0Form :=
  .bEx 20 (.var vF)
    (andListForm
      [ mem2D sL (.var vF) t (.var 20)
      , .neg (.mem (.var 20) sKindNeg)
      , .mem (.var 20) sKindTh
      , .neg (mem2D sChAct pktStride (.var 20) .zero)
      , mem2D sThK pktStride (.var 20) .zero ])

private def thConsShape (b1 b2 b3 uφ : NumTerm) : SigmaB0Form :=
  andListForm
    [ .neg (.mem b1 sKindNeg), .mem b1 sKindTh
    , .neg (.mem b2 sKindNeg), .mem b2 sKindTh
    , .neg (.mem b3 sKindNeg), .mem b3 sKindTh
    , mem2D sChAct pktStride b1 .zero
    , mem3D sChId pktStride (.var vF) b1 .zero uφ
    , .bAll 26 (.var vSm1)
        (.and
          (.iff (mem2D sChAct pktStride b1 (.add (.var 26) .one)) (mem2D sChAct pktStride b2 (.var 26)))
          (.bAll 16 (.var vF)
            (.iff (mem3D sChId pktStride (.var vF) b1 (.add (.var 26) .one) (.var 16))
              (mem3D sChId pktStride (.var vF) b2 (.var 26) (.var 16)))))
    , .bAll 26 pktStride
        (.and
          (.iff (mem2D sChAct pktStride b3 (.var 26)) (mem2D sChAct pktStride b2 (.var 26)))
          (.bAll 16 (.var vF)
            (.iff (mem3D sChId pktStride (.var vF) b3 (.var 26) (.var 16))
              (mem3D sChId pktStride (.var vF) b2 (.var 26) (.var 16)))))
    , mem2D sThK pktStride b1 .zero
    , .bAll 26 (.var vSm1)
        (.iff (mem2D sThK pktStride b1 (.add (.var 26) .one)) (mem2D sThK pktStride b2 (.var 26)))
    , .or
        (.and (mem2D sThK pktStride b3 .zero)
          (.bAll 26 (.var vSm1)
            (.iff (mem2D sThK pktStride b3 (.add (.var 26) .one)) (mem2D sThK pktStride b2 (.var 26)))))
        (.bEx 27 (.var vSm1)
          (andListForm
            [ .bAll 26 (.var 27) (mem2D sChAct pktStride b2 (.var 26))
            , .neg (mem2D sChAct pktStride b2 (.var 27))
            , mem2D sThK pktStride b2 (.var 27)
            , .bAll 26 pktStride
                (.iff (mem2D sThK pktStride b3 (.var 26)) (mem2D sThK pktStride b2 (.var 26))) ])) ]

private def pktStepThConsL (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 12 t (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF)
    (andListForm
      [ mem2D sL (.var vF) t (.var 21)
      , thConsShape (.var 21) (.var 22) (.var 23) (.var 29)
      , subSubset2 sL (.var 11) t (.var 29) (.var 22)
      , subSubset sR (.var 11) t
      , subSubset1 sL (.var 12) t (.var 23)
      , subSubset sR (.var 12) t ]))))))

private def pktStepThConsR (t : NumTerm) : SigmaB0Form :=
  .bEx 11 t (.bEx 12 t (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF)
    (andListForm
      [ mem2D sR (.var vF) t (.var 21)
      , thConsShape (.var 21) (.var 22) (.var 23) (.var 29)
      , subSubset sL (.var 11) t
      , subSubset1 sR (.var 11) t (.var 22)
      , subSubset sL (.var 12) t
      , subSubset2 sR (.var 12) t (.var 29) (.var 23) ]))))))

/-- All 16 `PKTStep` local validity disjuncts at step index `t`. -/
def pktStepValidAt (t : NumTerm) : SigmaB0Form :=
  orListForm
    [ pktStepAx t, pktStepHyp t, pktStepConstFalseL t, pktStepConstTrueR t
    , pktStepStruct t, pktStepCut t, pktStepNegL t, pktStepNegR t
    , pktStepAndL t, pktStepAndR t, pktStepOrL t, pktStepOrR t
    , pktStepThZeroR t, pktStepThEmptyL t, pktStepThConsL t, pktStepThConsR t ]

/-- Ordered distinct pairs of `PKT` node-kind bit indices. -/
def pktKindPairs : List (Nat × Nat) :=
  let ks := [sKindVar, sKindC0, sKindC1, sKindNeg, sKindAnd, sKindOr, sKindTh]
  (ks.mapIdx fun i a => (ks.drop (i + 1)).map fun b => (a, b)).flatten

/-- Inductive step formula linking `depth ≤ ℓ + 1` to children at `depth ≤ ℓ`. -/
def pktDepthStepForm (d ℓ : Nat) : SigmaB0Form :=
  .bAll 15 (.var vF)
    (.iff (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst (ℓ + 1)))
      (.or (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst ℓ))
        (.and (.neg (.mem (.var 15) sKindNeg))
          (.bAll 12 pktStride
            (.imp (mem2D sChAct pktStride (.var 15) (.var 12))
              (.bEx 16 (.var vF) (.bEx 17 (.var vF)
                (andListForm
                  [ mem3D sChId pktStride (.var vF) (.var 15) (.var 12) (.var 16)
                  , mem2D sBase (.var vF) (.var 16) (.var 17)
                  , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))))))))

/-- Pure `Σ^B_0` well-formedness and validity predicate `pktValidCode d` for encoded depth-`≤ d`
`PKT` refutations (independent of assignment `sAlpha`). -/
def pktValidCode (d : Nat) : SigmaB0Form :=
  andListForm
    [ .lt .zero (.var vF)
    , .lt .zero (.var vM)
    , .bAll 14 (.var vF)
        (.and
          (orListForm
            [ .mem (.var 14) sKindVar, .mem (.var 14) sKindC0, .mem (.var 14) sKindC1
            , .mem (.var 14) sKindNeg, .mem (.var 14) sKindAnd, .mem (.var 14) sKindOr
            , .mem (.var 14) sKindTh ])
          (andListForm (pktKindPairs.map fun p => .neg (.and (.mem (.var 14) p.1) (.mem (.var 14) p.2)))))
    , .bAll 15 (.var vF)
        (.imp (.mem (.var 15) sKindVar) (.bEx 19 (.var vN) (mem2D sVarLit (.var vN) (.var 15) (.var 19))))
    , .bAll 15 (.var vF) (.bAll 24 (.var vN) (.bAll 25 (.var vN)
        (.imp (.and (mem2D sVarLit (.var vN) (.var 15) (.var 24)) (mem2D sVarLit (.var vN) (.var 15) (.var 25)))
          (.eq (.var 24) (.var 25)))))
    , .bAll 15 (.var vF)
        (.imp (.mem (.var 15) sKindNeg) (.bEx 18 (.var vF) (mem2D sNegCh (.var vF) (.var 15) (.var 18))))
    , .bAll 14 (.var vF) (.bEx 15 (.var vF)
        (.and (mem2D sBase (.var vF) (.var 14) (.var 15)) (.neg (.mem (.var 15) sKindNeg))))
    , .bAll 14 (.var vF) (.bAll 24 (.var vF) (.bAll 25 (.var vF)
        (.imp (.and (mem2D sBase (.var vF) (.var 14) (.var 24)) (mem2D sBase (.var vF) (.var 14) (.var 25)))
          (.eq (.var 24) (.var 25)))))
    , .bAll 14 (.var vF)
        (.imp (.mem (.var 14) sKindNeg)
          (.bAll 18 (.var vF)
            (.imp (mem2D sNegCh (.var vF) (.var 14) (.var 18))
              (.and
                (.bAll 15 (.var vF)
                  (.iff (mem2D sBase (.var vF) (.var 14) (.var 15)) (mem2D sBase (.var vF) (.var 18) (.var 15))))
                (.iff (.mem (.var 14) sPar) (.neg (.mem (.var 18) sPar)))))))
    , .bAll 14 (.var vF)
        (.imp (.neg (.mem (.var 14) sKindNeg))
          (.and (mem2D sBase (.var vF) (.var 14) (.var 14)) (.neg (.mem (.var 14) sPar))))
    , .bAll 15 (.var vF) (.bAll 12 pktStride
        (.imp (mem2D sChAct pktStride (.var 15) (.var 12))
          (.bEx 16 (.var vF) (mem3D sChId pktStride (.var vF) (.var 15) (.var 12) (.var 16)))))
    , .bAll 15 (.var vF) (.bAll 12 pktStride (.bAll 24 (.var vF) (.bAll 25 (.var vF)
        (.imp
          (.and (mem3D sChId pktStride (.var vF) (.var 15) (.var 12) (.var 24))
            (mem3D sChId pktStride (.var vF) (.var 15) (.var 12) (.var 25)))
          (.eq (.var 24) (.var 25))))))
    , .bAll 15 (.var vF) (.neg (mem2D sChAct pktStride (.var 15) (.var vSm1)))
    , .bAll 15 (.var vF) (.neg (mem2D sThK pktStride (.var 15) (.var vSm1)))
    , .bAll 15 (.var vF) (.bAll 12 (.var vSm1)
        (.imp (mem2D sChAct pktStride (.var 15) (.add (.var 12) .one))
          (mem2D sChAct pktStride (.var 15) (.var 12))))
    , .bAll 15 (.var vF) (.bAll 12 (.var vSm1)
        (.imp (mem2D sThK pktStride (.var 15) (.add (.var 12) .one))
          (mem2D sThK pktStride (.var 15) (.var 12))))
    , .bAll 15 (.var vF)
        (.iff (mem2D sDepthLe (numConst (d + 1)) (.var 15) .zero)
          (orListForm [.mem (.var 15) sKindVar, .mem (.var 15) sKindC0, .mem (.var 15) sKindC1]))
    , andListForm ((List.range d).map (pktDepthStepForm d))
    , .bAll 14 (.var vF) (.bEx 15 (.var vF)
        (.and (mem2D sBase (.var vF) (.var 14) (.var 15))
          (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst d))))
    , .bAll 10 (.var vM) (pktStepValidAt (.var 10))
    , .bAll 10 (.var vM)
        (.imp (.eq (.add (.var 10) .one) (.var vM))
          (.bAll 14 (.var vF)
            (.and (.neg (mem2D sL (.var vF) (.var 10) (.var 14)))
              (.neg (mem2D sR (.var vF) (.var 10) (.var 14)))))) ]

private theorem hasStrVar_andListForm (Y : Nat) :
    ∀ fs : List SigmaB0Form, (∀ f ∈ fs, f.hasStrVar Y = false) → (andListForm fs).hasStrVar Y = false
  | [], _ => rfl
  | [f], hf => hf f List.mem_cons_self
  | f :: g :: fs, hf => by
      dsimp only [andListForm, SigmaB0Form.hasStrVar]
      rw [hf f List.mem_cons_self, hasStrVar_andListForm Y (g :: fs) (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
      rfl

private theorem hasStrVar_orListForm (Y : Nat) :
    ∀ fs : List SigmaB0Form, (∀ f ∈ fs, f.hasStrVar Y = false) → (orListForm fs).hasStrVar Y = false
  | [], _ => rfl
  | [f], hf => hf f List.mem_cons_self
  | f :: g :: fs, hf => by
      dsimp only [orListForm, SigmaB0Form.hasStrVar]
      rw [hf f List.mem_cons_self, hasStrVar_orListForm Y (g :: fs) (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
      rfl

private theorem pktKindPairs_hasStrVar_alpha :
    (andListForm (pktKindPairs.map fun p =>
      SigmaB0Form.neg (.and (.mem (.var 14) p.1) (.mem (.var 14) p.2)))).hasStrVar sAlpha = false := by
  decide

private theorem hasStrVar_mem2D (X : Nat) (s i j : NumTerm)
    (hs : s.hasStrVar sAlpha = false) (hi : i.hasStrVar sAlpha = false)
    (hj : j.hasStrVar sAlpha = false) (hX : X ≠ sAlpha) :
    (mem2D X s i j).hasStrVar sAlpha = false := by
  simp [mem2D, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hs, hi, hj, hX]

private theorem hasStrVar_mem3D (X : Nat) (s₁ s₂ i j k : NumTerm)
    (hs1 : s₁.hasStrVar sAlpha = false) (hs2 : s₂.hasStrVar sAlpha = false)
    (hi : i.hasStrVar sAlpha = false) (hj : j.hasStrVar sAlpha = false)
    (hk : k.hasStrVar sAlpha = false) (hX : X ≠ sAlpha) :
    (mem3D X s₁ s₂ i j k).hasStrVar sAlpha = false := by
  simp [mem3D, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hs1, hs2, hi, hj, hk, hX]

private theorem hasStrVar_pktDepthStep (d ℓ : Nat) :
    (pktDepthStepForm d ℓ).hasStrVar sAlpha = false := by
  dsimp only [pktDepthStepForm, SigmaB0Form.iff, SigmaB0Form.imp, andListForm, mem2D, mem3D]
  simp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, numConst_hasStrVar, Bool.or_false,
    Bool.false_or]
  decide

/-- `pktValidCode d` never references `sAlpha = 0`. -/
theorem pktValidCode_hasStrVar_alpha (d : Nat) : (pktValidCode d).hasStrVar sAlpha = false := by
  apply hasStrVar_andListForm
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf; rfl
  rcases List.mem_cons.mp hf with rfl | hf; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [SigmaB0Form.hasStrVar, orListForm]
    rw [pktKindPairs_hasStrVar_alpha]; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [SigmaB0Form.hasStrVar, SigmaB0Form.iff, SigmaB0Form.imp, orListForm,
      mem2D, NumTerm.hasStrVar]
    simp only [numConst_hasStrVar, Bool.or_false, Bool.false_or]; decide
  rcases List.mem_cons.mp hf with rfl | hf
  · apply hasStrVar_andListForm
    intro g hg
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hg
    exact hasStrVar_pktDepthStep d ℓ
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [SigmaB0Form.hasStrVar, mem2D, NumTerm.hasStrVar]
    simp only [numConst_hasStrVar, Bool.or_false, Bool.false_or]; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  rcases List.mem_cons.mp hf with rfl | hf; decide
  cases hf

/-- Boolean satisfaction equivalence for `andListForm`. -/
theorem satSigmaB0_andListForm (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ fs : List SigmaB0Form, satSigmaB0 ρ σ (andListForm fs) = fs.all (satSigmaB0 ρ σ)
  | [] => rfl
  | [f] => by simp [andListForm]
  | f :: g :: fs => by
      dsimp only [andListForm, satSigmaB0]
      rw [satSigmaB0_andListForm ρ σ (g :: fs)]
      simp [List.all_cons]

/-- Boolean satisfaction equivalence for `orListForm`. -/
theorem satSigmaB0_orListForm (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ fs : List SigmaB0Form, satSigmaB0 ρ σ (orListForm fs) = fs.any (satSigmaB0 ρ σ)
  | [] => rfl
  | [f] => by simp [orListForm]
  | f :: g :: fs => by
      dsimp only [orListForm, satSigmaB0]
      rw [satSigmaB0_orListForm ρ σ (g :: fs)]
      simp [List.any_cons]

/-- Boolean satisfaction equation for `.neg`. -/
theorem satSigmaB0_neg (ρ : Nat → Nat) (σ : Nat → Word) (φ : SigmaB0Form) :
    satSigmaB0 ρ σ (.neg φ) = !satSigmaB0 ρ σ φ := rfl

/-- Boolean satisfaction equation for `.and`. -/
theorem satSigmaB0_and (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (.and φ ψ) = (satSigmaB0 ρ σ φ && satSigmaB0 ρ σ ψ) := rfl

/-- Boolean satisfaction equation for `.or`. -/
theorem satSigmaB0_or (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (.or φ ψ) = (satSigmaB0 ρ σ φ || satSigmaB0 ρ σ ψ) := rfl

/-- Boolean satisfaction equation for `SigmaB0Form.iff`. -/
theorem satSigmaB0_iff (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (φ.iff ψ) = (satSigmaB0 ρ σ φ == satSigmaB0 ρ σ ψ) := by
  dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0]
  cases satSigmaB0 ρ σ φ <;> cases satSigmaB0 ρ σ ψ <;> rfl

/-- Boolean satisfaction equation for `.bAll`. -/
theorem satSigmaB0_bAll (ρ : Nat → Nat) (σ : Nat → Word) (x : Nat) (b : NumTerm) (φ : SigmaB0Form) :
    satSigmaB0 ρ σ (.bAll x b φ) =
      (List.range (b.eval ρ σ)).all (fun i => satSigmaB0 (updateEnv ρ x i) σ φ) := rfl

/-- Boolean satisfaction equation for `.bEx`. -/
theorem satSigmaB0_bEx (ρ : Nat → Nat) (σ : Nat → Word) (x : Nat) (b : NumTerm) (φ : SigmaB0Form) :
    satSigmaB0 ρ σ (.bEx x b φ) =
      (List.range (b.eval ρ σ)).any (fun i => satSigmaB0 (updateEnv ρ x i) σ φ) := rfl

/-- Boolean satisfaction equation for `.mem`. -/
theorem satSigmaB0_mem (ρ : Nat → Nat) (σ : Nat → Word) (t : NumTerm) (X : Nat) :
    satSigmaB0 ρ σ (.mem t X) = OracleCircuit.lookup (σ X) (t.eval ρ σ) := rfl

/-- Boolean satisfaction equation for `mem2D`. -/
theorem satSigmaB0_mem2D (X : Nat) (s i j : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (mem2D X s i j) =
      OracleCircuit.lookup (σ X) (i.eval ρ σ * s.eval ρ σ + j.eval ρ σ) := rfl

/-- Boolean satisfaction equation for `mem3D`. -/
theorem satSigmaB0_mem3D (X : Nat) (s₁ s₂ i j k : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (mem3D X s₁ s₂ i j k) =
      OracleCircuit.lookup (σ X) ((i.eval ρ σ * s₁.eval ρ σ + j.eval ρ σ) * s₂.eval ρ σ + k.eval ρ σ) := rfl

private def tab2D (rows cols : Nat) (f : Nat → Nat → Bool) : Word :=
  (List.range (rows * cols)).map fun idx => f (idx / cols) (idx % cols)

private theorem tab2D_length (rows cols : Nat) (f : Nat → Nat → Bool) :
    (tab2D rows cols f).length = rows * cols := by
  dsimp only [tab2D]; simp

private theorem tab2D_lookup {rows cols i j : Nat} (f : Nat → Nat → Bool)
    (hi : i < rows) (hj : j < cols) :
    OracleCircuit.lookup (tab2D rows cols f) (i * cols + j) = f i j := by
  have hlt : i * cols + j < rows * cols := by
    have hmul : (i + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hi
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hpos : 0 < cols := Nat.zero_lt_of_lt hj
  have hdiv : (i * cols + j) / cols = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left j i hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * cols + j) % cols = j := by
    rw [Nat.mul_comm i cols, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  dsimp only [OracleCircuit.lookup, tab2D]
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some, hdiv, hmod]

private def tab3D (d1 d2 d3 : Nat) (f : Nat → Nat → Nat → Bool) : Word :=
  (List.range (d1 * d2 * d3)).map fun idx =>
    f ((idx / d3) / d2) ((idx / d3) % d2) (idx % d3)

private theorem tab3D_length (d1 d2 d3 : Nat) (f : Nat → Nat → Nat → Bool) :
    (tab3D d1 d2 d3 f).length = (d1 * d2) * d3 := by
  dsimp only [tab3D]; simp

private theorem tab3D_lookup {d1 d2 d3 i j k : Nat} (f : Nat → Nat → Nat → Bool)
    (hi : i < d1) (hj : j < d2) (hk : k < d3) :
    OracleCircuit.lookup (tab3D d1 d2 d3 f) ((i * d2 + j) * d3 + k) = f i j k := by
  have hij : i * d2 + j < d1 * d2 := by
    have hmul : (i + 1) * d2 ≤ d1 * d2 := Nat.mul_le_mul_right d2 hi
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hlt : (i * d2 + j) * d3 + k < d1 * d2 * d3 := by
    have hmul : ((i * d2 + j) + 1) * d3 ≤ (d1 * d2) * d3 := Nat.mul_le_mul_right d3 hij
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have h2 : 0 < d2 := Nat.zero_lt_of_lt hj
  have h3 : 0 < d3 := Nat.zero_lt_of_lt hk
  have hd3 : ((i * d2 + j) * d3 + k) / d3 = i * d2 + j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left k _ h3, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hm3 : ((i * d2 + j) * d3 + k) % d3 = k := by
    rw [Nat.mul_comm (i * d2 + j) d3, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have hd2 : (i * d2 + j) / d2 = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left j i h2, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm2 : (i * d2 + j) % d2 = j := by
    rw [Nat.mul_comm i d2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  dsimp only [OracleCircuit.lookup, tab3D]
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
    hd3, hm3, hd2, hm2]

private def pktDedupe {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then pktDedupe xs else x :: pktDedupe xs

private theorem mem_pktDedupe {α : Type} [DecidableEq α] {y : α} :
    ∀ l : List α, y ∈ pktDedupe l ↔ y ∈ l
  | [] => Iff.rfl
  | x :: xs => by
      dsimp only [pktDedupe]
      split_ifs with hx
      · rw [mem_pktDedupe xs, List.mem_cons]
        exact ⟨Or.inr, fun h => by rcases h with rfl | h'; exact hx; exact h'⟩
      · simp only [List.mem_cons, mem_pktDedupe xs]

private theorem pktDedupe_nodup {α : Type} [DecidableEq α] :
    ∀ l : List α, (pktDedupe l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [pktDedupe]
      split_ifs with hx
      · exact pktDedupe_nodup xs
      · exact List.nodup_cons.mpr ⟨fun hm => hx ((mem_pktDedupe xs).mp hm), pktDedupe_nodup xs⟩

private theorem pktDedupe_length_le {α : Type} [DecidableEq α] :
    ∀ l : List α, (pktDedupe l).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [pktDedupe]
      split_ifs with hx
      · exact Nat.le_trans (pktDedupe_length_le xs) (Nat.le_succ _)
      · simp only [List.length_cons]; exact Nat.succ_le_succ (pktDedupe_length_le xs)

/-- First index of `a` inside list `l`. -/
def pktFindIdx {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if a = x then 0 else pktFindIdx a xs + 1

/-- If `a ∈ l`, then `pktFindIdx a l < l.length`. -/
theorem pktFindIdx_lt {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → pktFindIdx a l < l.length
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [pktFindIdx, List.length_cons]
      split_ifs with hx
      · exact Nat.zero_lt_succ _
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hx
        · exact Nat.succ_lt_succ (pktFindIdx_lt hxs)

private theorem getElem?_pktFindIdx {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → l[pktFindIdx a l]? = some a
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [pktFindIdx]
      split_ifs with hx
      · subst hx; simp
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hx
        · simpa using getElem?_pktFindIdx hxs

private theorem pktFindIdx_eq_iff {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α} {i : Nat}, l.Nodup → a ∈ l → (pktFindIdx a l = i ↔ l[i]? = some a)
  | [], _, _, h => by cases h
  | x :: xs, i, hnd, ha => by
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
      dsimp only [pktFindIdx]
      split_ifs with hax
      · subst hax
        cases i with
        | zero => simp
        | succ k =>
            simp only [List.getElem?_cons_succ, Nat.zero_ne_add_one, false_iff]
            intro hsome
            exact hx_not (List.mem_of_getElem? hsome)
      · rcases List.mem_cons.mp ha with rfl | hxs
        · exact absurd rfl hax
        · cases i with
          | zero => simp [Ne.symm hax]
          | succ k => simpa using pktFindIdx_eq_iff hnd_xs hxs

mutual
  private def pktFormulaNodes {n : Nat} : PKTFormula n → List (PKTFormula n)
    | .var v => [.var v]
    | .const b => [.const b]
    | .neg φ => .neg φ :: pktFormulaNodes φ
    | .andList fs => .andList fs :: pktFormulaListNodes fs
    | .orList fs => .orList fs :: pktFormulaListNodes fs
    | .th k fs => .th k fs :: pktFormulaListNodes fs

  private def pktFormulaListNodes {n : Nat} : List (PKTFormula n) → List (PKTFormula n)
    | [] => []
    | f :: fs => pktFormulaNodes f ++ pktFormulaListNodes fs
end

mutual
  private theorem mem_pktFormulaNodes_self {n : Nat} (φ : PKTFormula n) :
      φ ∈ pktFormulaNodes φ := by
    cases φ <;> simp [pktFormulaNodes]

  private theorem pktFormulaNodes_length_le_size {n : Nat} :
      ∀ φ : PKTFormula n, (pktFormulaNodes φ).length ≤ φ.size
    | .var _ | .const _ => Nat.le_refl 1
    | .neg φ => by
        have ih := pktFormulaNodes_length_le_size φ
        simp only [pktFormulaNodes, List.length_cons, PKTFormula.size]; omega
    | .andList fs | .orList fs | .th _ fs => by
        have ih := pktFormulaListNodes_length_le_sumSize fs
        simp only [pktFormulaNodes, List.length_cons, PKTFormula.size]; omega

  private theorem pktFormulaListNodes_length_le_sumSize {n : Nat} :
      ∀ fs : List (PKTFormula n), (pktFormulaListNodes fs).length ≤ PKTFormula.size.sumSize fs
    | [] => Nat.le_refl 0
    | f :: fs => by
        simp only [pktFormulaListNodes, List.length_append, PKTFormula.size.sumSize]
        exact Nat.add_le_add (pktFormulaNodes_length_le_size f)
          (pktFormulaListNodes_length_le_sumSize fs)
end

/-- Strip leading `.neg` connectives into `(core, parity)`. -/
def pktStripNeg {n : Nat} : PKTFormula n → PKTFormula n × Bool
  | .neg φ => let p := pktStripNeg φ; (p.1, !p.2)
  | φ => (φ, false)

/-- Indicator predicate for top-level `.neg` nodes. -/
def pktIsNeg {n : Nat} : PKTFormula n → Bool
  | .neg _ => true
  | _ => false

/-- Ordered child formula list of a `PKTFormula n`. -/
def pktNodeChildren {n : Nat} : PKTFormula n → List (PKTFormula n)
  | .andList fs | .orList fs | .th _ fs => fs
  | _ => []

/-- Effective unary threshold bound `min k (fs.length + 1)`. -/
def pktNodeEffK {n : Nat} : PKTFormula n → Nat
  | .th k fs => min k (fs.length + 1)
  | _ => 0

/-- Stripping negations yields a non-negation core node. -/
theorem pktStripNeg_nonNeg {n : Nat} : ∀ φ : PKTFormula n, pktIsNeg (pktStripNeg φ).1 = false
  | .neg φ => pktStripNeg_nonNeg φ
  | .var _ | .const _ | .andList _ | .orList _ | .th _ _ => rfl

/-- Stripping negations preserves alternation depth. -/
theorem pktStripNeg_depth {n : Nat} : ∀ φ : PKTFormula n, (pktStripNeg φ).1.depth = φ.depth
  | .neg φ => by dsimp only [pktStripNeg, PKTFormula.depth]; exact pktStripNeg_depth φ
  | .var _ | .const _ | .andList _ | .orList _ | .th _ _ => rfl

private theorem pktStripNeg_mem {n : Nat} : ∀ φ : PKTFormula n, (pktStripNeg φ).1 ∈ pktFormulaNodes φ
  | .neg φ => List.mem_cons_of_mem _ (pktStripNeg_mem φ)
  | .var _ | .const _ | .andList _ | .orList _ | .th _ _ => List.mem_cons_self

mutual
  private theorem mem_pktFormulaNodes_props {n : Nat} (φ ψ : PKTFormula n)
      (hψ : ψ ∈ pktFormulaNodes φ) :
      (∀ χ, ψ = .neg χ → χ ∈ pktFormulaNodes φ) ∧
      (∀ c ∈ pktNodeChildren ψ, c ∈ pktFormulaNodes φ) ∧
      ψ.depth ≤ φ.depth ∧ ψ.size ≤ φ.size := by
    cases φ with
    | var v =>
        rcases List.mem_singleton.mp hψ with rfl
        exact ⟨fun _ h => (by cases h), fun _ hc => (by cases hc), Nat.le_refl _, Nat.le_refl _⟩
    | const b =>
        rcases List.mem_singleton.mp hψ with rfl
        exact ⟨fun _ h => (by cases h), fun _ hc => (by cases hc), Nat.le_refl _, Nat.le_refl _⟩
    | neg φ₁ =>
        rcases List.mem_cons.mp hψ with rfl | hrest
        · exact ⟨fun χ h => by cases h; exact List.mem_cons_of_mem _ (mem_pktFormulaNodes_self φ₁),
            fun _ hc => (by cases hc), Nat.le_refl _, Nat.le_refl _⟩
        · obtain ⟨h1, h2, h3, h4⟩ := mem_pktFormulaNodes_props φ₁ ψ hrest
          exact ⟨fun χ h => List.mem_cons_of_mem _ (h1 χ h),
            fun c hc => List.mem_cons_of_mem _ (h2 c hc),
            by simp [PKTFormula.depth]; omega, by simp [PKTFormula.size]; omega⟩
    | andList fs =>
        rcases List.mem_cons.mp hψ with rfl | hrest
        · exact ⟨fun _ h => (by cases h),
            fun c hc => List.mem_cons_of_mem _ (mem_pktFormulaListNodes_self hc),
            Nat.le_refl _, Nat.le_refl _⟩
        · obtain ⟨h1, h2, h3, h4⟩ := mem_pktFormulaListNodes_props fs ψ hrest
          exact ⟨fun χ h => List.mem_cons_of_mem _ (h1 χ h),
            fun c hc => List.mem_cons_of_mem _ (h2 c hc),
            by simp [PKTFormula.depth]; omega, by simp [PKTFormula.size]; omega⟩
    | orList fs =>
        rcases List.mem_cons.mp hψ with rfl | hrest
        · exact ⟨fun _ h => (by cases h),
            fun c hc => List.mem_cons_of_mem _ (mem_pktFormulaListNodes_self hc),
            Nat.le_refl _, Nat.le_refl _⟩
        · obtain ⟨h1, h2, h3, h4⟩ := mem_pktFormulaListNodes_props fs ψ hrest
          exact ⟨fun χ h => List.mem_cons_of_mem _ (h1 χ h),
            fun c hc => List.mem_cons_of_mem _ (h2 c hc),
            by simp [PKTFormula.depth]; omega, by simp [PKTFormula.size]; omega⟩
    | th k fs =>
        rcases List.mem_cons.mp hψ with rfl | hrest
        · exact ⟨fun _ h => (by cases h),
            fun c hc => List.mem_cons_of_mem _ (mem_pktFormulaListNodes_self hc),
            Nat.le_refl _, Nat.le_refl _⟩
        · obtain ⟨h1, h2, h3, h4⟩ := mem_pktFormulaListNodes_props fs ψ hrest
          exact ⟨fun χ h => List.mem_cons_of_mem _ (h1 χ h),
            fun c hc => List.mem_cons_of_mem _ (h2 c hc),
            by simp [PKTFormula.depth]; omega, by simp [PKTFormula.size]; omega⟩

  private theorem mem_pktFormulaListNodes_props {n : Nat} (fs : List (PKTFormula n)) (ψ : PKTFormula n)
      (hψ : ψ ∈ pktFormulaListNodes fs) :
      (∀ χ, ψ = .neg χ → χ ∈ pktFormulaListNodes fs) ∧
      (∀ c ∈ pktNodeChildren ψ, c ∈ pktFormulaListNodes fs) ∧
      ψ.depth ≤ PKTFormula.depth.maxDepth fs ∧ ψ.size ≤ PKTFormula.size.sumSize fs := by
    cases fs with
    | nil => cases hψ
    | cons f gs =>
        rcases List.mem_append.mp hψ with hf | hgs
        · obtain ⟨h1, h2, h3, h4⟩ := mem_pktFormulaNodes_props f ψ hf
          exact ⟨fun χ h => List.mem_append_left _ (h1 χ h),
            fun c hc => List.mem_append_left _ (h2 c hc),
            Nat.le_trans h3 (Nat.le_max_left _ _), by simp [PKTFormula.size.sumSize]; omega⟩
        · obtain ⟨h1, h2, h3, h4⟩ := mem_pktFormulaListNodes_props gs ψ hgs
          exact ⟨fun χ h => List.mem_append_right _ (h1 χ h),
            fun c hc => List.mem_append_right _ (h2 c hc),
            Nat.le_trans h3 (Nat.le_max_right _ _), by simp [PKTFormula.size.sumSize]; omega⟩

  private theorem mem_pktFormulaListNodes_self {n : Nat} {f : PKTFormula n}
      {fs : List (PKTFormula n)} (hf : f ∈ fs) : f ∈ pktFormulaListNodes fs := by
    cases fs with
    | nil => cases hf
    | cons g gs =>
        rcases List.mem_cons.mp hf with rfl | h'
        · exact List.mem_append_left _ (mem_pktFormulaNodes_self f)
        · exact List.mem_append_right _ (mem_pktFormulaListNodes_self h')
end

/-- Flattened list of all deduplicated subformulas appearing in `π : PKTRefutation cnf d`,
guaranteed nonempty via fallback `.const false`. -/
def pktRefNodes {n : Nat} {cnf : CNF n} {d : Nat} (π : PKTRefutation cnf d) :
    List (PKTFormula n) :=
  pktDedupe (.const false ::
    pktFormulaListNodes ((pktRun [] π.steps).map fun S => S.lhs ++ S.rhs).flatten)

/-- Maximum child-list length across `nodes`. -/
def pktMaxFanIn {n : Nat} (nodes : List (PKTFormula n)) : Nat :=
  nodes.foldl (fun acc φ => max acc (pktNodeChildren φ).length) 0

/-- Constructive two-sorted numeric environment `ρ` encoding `n, cnf, π`. -/
def pktEncodeRho {n : Nat} {cnf : CNF n} {d : Nat} (π : PKTRefutation cnf d) : Nat → Nat
  | 0 => n
  | 1 => cnf.length
  | 2 => (pktRefNodes π).length
  | 3 => pktMaxFanIn (pktRefNodes π) + 1
  | 4 => π.steps.length
  | _ => 0

private def encCPos {n : Nat} (cnf : CNF n) : Word :=
  tab2D cnf.length n fun i v => decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true)
private def encCNeg {n : Nat} (cnf : CNF n) : Word :=
  tab2D cnf.length n fun i v => decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false)
private def encKind {n : Nat} (nodes : List (PKTFormula n)) (p : PKTFormula n → Bool) : Word :=
  (List.range nodes.length).map fun u => match nodes[u]? with | some φ => p φ | none => false
private def encVarLit {n : Nat} (nodes : List (PKTFormula n)) : Word :=
  tab2D nodes.length n fun u v =>
    match nodes[u]? with | some (.var x) => decide (x.val = v) | _ => false
private def encNegCh {n : Nat} (nodes : List (PKTFormula n)) : Word :=
  tab2D nodes.length nodes.length fun u w =>
    match nodes[u]? with | some (.neg φ) => decide (pktFindIdx φ nodes = w) | _ => false
private def encBase {n : Nat} (nodes : List (PKTFormula n)) : Word :=
  tab2D nodes.length nodes.length fun u b =>
    match nodes[u]? with | some φ => decide (pktFindIdx (pktStripNeg φ).1 nodes = b) | _ => false
private def encPar {n : Nat} (nodes : List (PKTFormula n)) : Word :=
  (List.range nodes.length).map fun u =>
    match nodes[u]? with | some φ => (pktStripNeg φ).2 | _ => false
private def encChAct {n : Nat} (nodes : List (PKTFormula n)) (stride : Nat) : Word :=
  tab2D nodes.length stride fun u j =>
    match nodes[u]? with | some φ => decide (j < (pktNodeChildren φ).length) | _ => false
private def encChId {n : Nat} (nodes : List (PKTFormula n)) (stride : Nat) : Word :=
  tab3D nodes.length stride nodes.length fun u j w =>
    match nodes[u]? with
    | some φ =>
        let ch := pktNodeChildren φ
        match ch[j]? with | some c => decide (pktFindIdx c nodes = w) | none => false
    | none => false
private def encThK {n : Nat} (nodes : List (PKTFormula n)) (stride : Nat) : Word :=
  tab2D nodes.length stride fun u j =>
    match nodes[u]? with | some φ => decide (j < pktNodeEffK φ) | _ => false
private def encDepthLe {n : Nat} (nodes : List (PKTFormula n)) (d : Nat) : Word :=
  tab2D nodes.length (d + 1) fun u ℓ =>
    match nodes[u]? with | some φ => decide (!pktIsNeg φ ∧ φ.depth ≤ ℓ) | none => false
private def encSeqSide {n : Nat} (run : List (PKTSequent n)) (nodes : List (PKTFormula n))
    (m : Nat) (isRhs : Bool) : Word :=
  tab2D m nodes.length fun t u =>
    match run[t]?, nodes[u]? with
    | some S, some φ => decide (φ ∈ if isRhs then S.rhs else S.lhs)
    | _, _ => false

/-- Constructive proof-part string environment `σ` (with dummy zeroed `sAlpha`) encoding
CNF `cnf` and `PKTRefutation cnf d`. -/
def pktEncodeProofSigma {n : Nat} {cnf : CNF n} {d : Nat} (π : PKTRefutation cnf d) :
    Nat → Word
  | 0 => List.replicate n false
  | 1 => encCPos cnf
  | 2 => encCNeg cnf
  | 3 => encKind (pktRefNodes π) fun | .var _ => true | _ => false
  | 4 => encKind (pktRefNodes π) fun | .const false => true | _ => false
  | 5 => encKind (pktRefNodes π) fun | .const true => true | _ => false
  | 6 => encKind (pktRefNodes π) fun | .neg _ => true | _ => false
  | 7 => encKind (pktRefNodes π) fun | .andList _ => true | _ => false
  | 8 => encKind (pktRefNodes π) fun | .orList _ => true | _ => false
  | 9 => encKind (pktRefNodes π) fun | .th _ _ => true | _ => false
  | 10 => encVarLit (pktRefNodes π)
  | 11 => encNegCh (pktRefNodes π)
  | 12 => encBase (pktRefNodes π)
  | 13 => encPar (pktRefNodes π)
  | 14 => encChAct (pktRefNodes π) (pktMaxFanIn (pktRefNodes π) + 2)
  | 15 => encChId (pktRefNodes π) (pktMaxFanIn (pktRefNodes π) + 2)
  | 16 => encThK (pktRefNodes π) (pktMaxFanIn (pktRefNodes π) + 2)
  | 17 => encDepthLe (pktRefNodes π) d
  | 18 => encSeqSide (pktRun [] π.steps) (pktRefNodes π) π.steps.length false
  | 19 => encSeqSide (pktRun [] π.steps) (pktRefNodes π) π.steps.length true
  | _ => []

/-- Full constructive string environment `σ` encoding `a`, `cnf`, and `π`. -/
def pktEncodeSigma {n : Nat} {cnf : CNF n} {d : Nat} (π : PKTRefutation cnf d)
    (a : Assignment n) : Nat → Word :=
  updateEnv (pktEncodeProofSigma π) sAlpha ((List.finRange n).map a)

/-- Every string in `pktEncodeProofSigma π` has length matching `pktLenCtx d`. -/
theorem pktEncodeProofSigma_len {n : Nat} {cnf : CNF n} {d : Nat}
    (π : PKTRefutation cnf d) (p : Nat × NumTerm) (hp : p ∈ pktLenCtx d) :
    (pktEncodeProofSigma π p.1).length =
      p.2.eval (pktEncodeRho π) (pktEncodeProofSigma π) := by
  simp only [pktLenCtx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [pktEncodeProofSigma, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sAlpha, vN]
  · simp [pktEncodeProofSigma, encCPos, tab2D_length, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sCPos, vC, vN]
  · simp [pktEncodeProofSigma, encCNeg, tab2D_length, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sCNeg, vC, vN]
  · simp [pktEncodeProofSigma, encKind, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sKindVar, vF]
  · simp [pktEncodeProofSigma, encKind, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sKindC0, vF]
  · simp [pktEncodeProofSigma, encKind, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sKindC1, vF]
  · simp [pktEncodeProofSigma, encKind, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sKindNeg, vF]
  · simp [pktEncodeProofSigma, encKind, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sKindAnd, vF]
  · simp [pktEncodeProofSigma, encKind, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sKindOr, vF]
  · simp [pktEncodeProofSigma, encKind, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sKindTh, vF]
  · simp [pktEncodeProofSigma, encVarLit, tab2D_length, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sVarLit, vF, vN]
  · simp [pktEncodeProofSigma, encNegCh, tab2D_length, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sNegCh, vF]
  · simp [pktEncodeProofSigma, encBase, tab2D_length, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sBase, vF]
  · simp [pktEncodeProofSigma, encPar, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, sPar, vF]
  · simp [pktEncodeProofSigma, encChAct, tab2D_length, pktEncodeRho,
      NumTerm.eval, NumTerm.evalLen, sChAct, vF, vSm1]
  · simp [pktEncodeProofSigma, encChId, tab3D_length, pktEncodeRho,
      NumTerm.eval, NumTerm.evalLen, sChId, vF, vSm1]
  · simp [pktEncodeProofSigma, encThK, tab2D_length, pktEncodeRho,
      NumTerm.eval, NumTerm.evalLen, sThK, vF, vSm1]
  · simp [pktEncodeProofSigma, encDepthLe, tab2D_length, pktEncodeRho,
      NumTerm.eval, NumTerm.evalLen, sDepthLe, vF]
  · simp [pktEncodeProofSigma, encSeqSide, tab2D_length, pktEncodeRho,
      NumTerm.eval, NumTerm.evalLen, sL, vM, vF]
  · simp [pktEncodeProofSigma, encSeqSide, tab2D_length, pktEncodeRho,
      NumTerm.eval, NumTerm.evalLen, sR, vM, vF]

private theorem pktFormulaNodes_maxFanIn_foldl {n : Nat} (xs : List (PKTFormula n)) :
    ∀ acc : Nat, (∀ x ∈ xs, (pktNodeChildren x).length ≤ xs.foldl (fun a y => max a (pktNodeChildren y).length) acc) ∧
      acc ≤ xs.foldl (fun a y => max a (pktNodeChildren y).length) acc := by
  induction xs with
  | nil => intro acc; exact ⟨fun _ h => (by cases h), Nat.le_refl _⟩
  | cons x xs ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (pktNodeChildren x).length)
      refine ⟨fun y hy => ?_, Nat.le_trans (Nat.le_max_left _ _) h2⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) h2
      · exact h1 y hrest

private theorem foldl_max_depth_le_iff {n : Nat} (l : List (PKTSequent n)) (d acc : Nat) :
    l.foldl (fun a S => max a S.depth) acc ≤ d ↔ acc ≤ d ∧ ∀ S ∈ l, S.depth ≤ d := by
  induction l generalizing acc with
  | nil => simp
  | cons S l ih =>
      simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons]
      constructor
      · rintro ⟨⟨ha, hS⟩, hl⟩
        exact ⟨ha, fun T hT => hT.elim (· ▸ hS) (hl T)⟩
      · rintro ⟨ha, h⟩
        exact ⟨⟨ha, h S (Or.inl rfl)⟩, fun T hT => h T (Or.inr hT)⟩

private theorem mem_pktFormulaListNodes_flatten {n : Nat} {ls : List (List (PKTFormula n))}
    {ψ : PKTFormula n} (hψ : ψ ∈ pktFormulaListNodes ls.flatten) :
    ∃ l ∈ ls, ψ ∈ pktFormulaListNodes l := by
  induction ls with
  | nil => cases hψ
  | cons l ls ih =>
      dsimp only [List.flatten_cons] at hψ
      have happ : ∀ xs ys : List (PKTFormula n),
          ψ ∈ pktFormulaListNodes (xs ++ ys) → ψ ∈ pktFormulaListNodes xs ∨ ψ ∈ pktFormulaListNodes ys := by
        intro xs ys h
        induction xs with
        | nil => exact Or.inr h
        | cons x xs ihx =>
            simp only [List.cons_append, pktFormulaListNodes, List.mem_append] at h ⊢
            rcases h with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact (ihx h2).elim (fun hx => Or.inl (Or.inr hx)) Or.inr
      rcases happ l ls.flatten hψ with hl | hrest
      · exact ⟨l, List.mem_cons_self, hl⟩
      · obtain ⟨l', hl', hm⟩ := ih hrest; exact ⟨l', List.mem_cons_of_mem _ hl', hm⟩

private theorem pktStepsValid_step_at {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (PKTSequent n)) (ss : List (PKTStep n)) (t : Nat) (ht : t < ss.length),
      pktStepsValid cnf prev ss = true →
      (ss[t]'ht).isValid cnf (prev ++ (ss.take t).map PKTStep.sequent) = true
  | _, _ :: _, 0, _, hv => by
      simp only [pktStepsValid, Bool.and_eq_true] at hv
      simpa using hv.1
  | prev, s :: ss, t + 1, ht, hv => by
      simp only [pktStepsValid, Bool.and_eq_true] at hv
      have hsub : t < ss.length := by simp only [List.length_cons] at ht; omega
      simpa [List.append_assoc] using
        pktStepsValid_step_at cnf (prev ++ [s.sequent]) ss t hsub hv.2

private theorem mem_pktFormulaListNodes_flatten_of {n : Nat} :
    ∀ (ls : List (List (PKTFormula n))) {l₀ : List (PKTFormula n)} {x : PKTFormula n},
      l₀ ∈ ls → x ∈ pktFormulaListNodes l₀ → x ∈ pktFormulaListNodes ls.flatten
  | [], _, _, hl₀, _ => by cases hl₀
  | a :: bs, l₀, x, hl₀, hx => by
      dsimp only [List.flatten_cons]
      have hcon : ∀ xs ys : List (PKTFormula n),
          x ∈ pktFormulaListNodes xs ∨ x ∈ pktFormulaListNodes ys →
          x ∈ pktFormulaListNodes (xs ++ ys) := by
        intro xs ys hxy
        induction xs with
        | nil => exact hxy.elim (fun h0 => by cases h0) id
        | cons u us ihu =>
            simp only [List.cons_append, pktFormulaListNodes, List.mem_append] at hxy ⊢
            exact hxy.elim (fun hu => hu.elim Or.inl (fun hus => Or.inr (ihu (Or.inl hus))))
              (fun hy => Or.inr (ihu (Or.inr hy)))
      rcases List.mem_cons.mp hl₀ with rfl | hbs
      · exact hcon l₀ bs.flatten (Or.inl hx)
      · exact hcon a bs.flatten (Or.inr (mem_pktFormulaListNodes_flatten_of bs hbs hx))

/-- Subformula closure, depth `≤ d`, and size bounds on `pktRefNodes π`. -/
theorem pktRefNodes_closed_props {n : Nat} {cnf : CNF n} {d : Nat}
    (π : PKTRefutation cnf d) {ψ : PKTFormula n} (hψ : ψ ∈ pktRefNodes π) :
    (∀ χ, ψ = .neg χ → χ ∈ pktRefNodes π) ∧
    (∀ c ∈ pktNodeChildren ψ, c ∈ pktRefNodes π) ∧
    ψ.depth ≤ d ∧ ψ.size ≤ π.symbolSize := by
  have hmem := (mem_pktDedupe _).mp hψ
  rcases List.mem_cons.mp hmem with rfl | hlist
  · refine ⟨fun _ h => (by cases h), fun _ hc => (by cases hc), Nat.zero_le d, ?_⟩
    simp [PKTFormula.size, PKTDerivation.symbolSize]
  · obtain ⟨l, hl, hln⟩ := mem_pktFormulaListNodes_flatten hlist
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hl
    have hrun_d : ∀ T ∈ pktRun [] π.steps, T.depth ≤ d :=
      ((foldl_max_depth_le_iff (pktRun [] π.steps) d 0).mp π.depth_le).2
    have hSd : S.depth ≤ d := hrun_d S hS
    have hSsz : S.size ≤ π.symbolSize := by
      have hsum : ∀ (xs : List (PKTSequent n)) (acc : Nat),
          S ∈ xs → acc + S.size ≤ xs.foldl (fun a T => a + T.size) acc := by
        intro xs; induction xs with
        | nil => intro _ h; cases h
        | cons T ts ih =>
            intro acc hmemS
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hmemS with rfl | hrest
            · have hmono : ∀ (ys : List (PKTSequent n)) (a : Nat),
                  a ≤ ys.foldl (fun x U => x + U.size) a := by
                intro ys; induction ys with
                | nil => intro a; exact Nat.le_refl a
                | cons U us ihu =>
                    intro a; simp only [List.foldl_cons]
                    exact Nat.le_trans (Nat.le_add_right _ _) (ihu _)
              exact hmono ts (acc + S.size)
            · exact Nat.le_trans (by omega) (ih (acc + T.size) hrest)
      have := hsum (pktRun [] π.steps) 0 hS
      dsimp only [PKTDerivation.symbolSize]; omega
    obtain ⟨h1, h2, h3, h4⟩ := mem_pktFormulaListNodes_props (S.lhs ++ S.rhs) ψ hln
    refine ⟨fun χ h => (mem_pktDedupe _).mpr (List.mem_cons_of_mem _
        (mem_pktFormulaListNodes_flatten_of _ hl (h1 χ h))),
      fun c hc => (mem_pktDedupe _).mpr (List.mem_cons_of_mem _
        (mem_pktFormulaListNodes_flatten_of _ hl (h2 c hc))),
      ?_, ?_⟩
    · rw [PKTFormula.maxDepth_append] at h3
      have : S.depth = max (PKTFormula.depth.maxDepth S.lhs) (PKTFormula.depth.maxDepth S.rhs) := rfl
      omega
    · have : PKTFormula.size.sumSize (S.lhs ++ S.rhs) =
          PKTFormula.size.sumSize S.lhs + PKTFormula.size.sumSize S.rhs := PKTFormula.sumSize_append _ _
      have : S.size = PKTFormula.size.sumSize S.lhs + PKTFormula.size.sumSize S.rhs + 1 := rfl
      omega

/-- Length bound `(pktRefNodes π).length ≤ π.symbolSize + 1`. -/
theorem pktRefNodes_len_bound {n : Nat} {cnf : CNF n} {d : Nat}
    (π : PKTRefutation cnf d) :
    (pktRefNodes π).length ≤ π.symbolSize + 1 := by
  have h1 := pktDedupe_length_le
    (.const false :: pktFormulaListNodes ((pktRun [] π.steps).map fun S => S.lhs ++ S.rhs).flatten)
  have hlist : ∀ (ls : List (List (PKTFormula n))),
      (pktFormulaListNodes ls.flatten).length ≤ ls.foldl (fun acc l => acc + PKTFormula.size.sumSize l) 0 := by
    intro ls
    have happ : ∀ xs ys : List (PKTFormula n),
        (pktFormulaListNodes (xs ++ ys)).length =
          (pktFormulaListNodes xs).length + (pktFormulaListNodes ys).length := by
      intro xs ys
      induction xs with
      | nil => simp [pktFormulaListNodes]
      | cons x xs ih => simp [pktFormulaListNodes, ih, Nat.add_assoc]
    have hgen : ∀ (xs : List (List (PKTFormula n))) (acc : Nat),
        acc + (pktFormulaListNodes xs.flatten).length ≤
          xs.foldl (fun a l => a + PKTFormula.size.sumSize l) acc := by
      intro xs; induction xs with
      | nil => intro acc; simp [pktFormulaListNodes]
      | cons l ts ih =>
          intro acc
          simp only [List.flatten_cons, List.foldl_cons, happ]
          have hle := pktFormulaListNodes_length_le_sumSize l
          exact Nat.le_trans (by omega) (ih (acc + PKTFormula.size.sumSize l))
    simpa only [Nat.zero_add] using hgen ls 0
  have hseq : ∀ (ss : List (PKTSequent n)) (acc : Nat),
      (ss.map fun S => S.lhs ++ S.rhs).foldl (fun a l => a + PKTFormula.size.sumSize l) acc ≤
        ss.foldl (fun a S => a + S.size) acc := by
    intro ss; induction ss with
    | nil => intro acc; simp
    | cons S ss ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, PKTFormula.sumSize_append]
        have hS : S.size = PKTFormula.size.sumSize S.lhs + PKTFormula.size.sumSize S.rhs + 1 := rfl
        have hmono : ∀ (ts : List (PKTSequent n)) (a b : Nat), a ≤ b →
            (ts.map fun S => S.lhs ++ S.rhs).foldl (fun x l => x + PKTFormula.size.sumSize l) a ≤
              ts.foldl (fun x T => x + T.size) b := by
          intro ts; induction ts with
          | nil => intro a b hab; exact hab
          | cons T ts' iht =>
              intro a b hab
              simp only [List.map_cons, List.foldl_cons, PKTFormula.sumSize_append]
              have hT : T.size = PKTFormula.size.sumSize T.lhs + PKTFormula.size.sumSize T.rhs + 1 := rfl
              exact iht _ _ (by omega)
        exact hmono ss _ _ (by omega)
  have hl1 : (.const false :: pktFormulaListNodes ((pktRun [] π.steps).map fun S => S.lhs ++ S.rhs).flatten).length ≤
      π.symbolSize + 1 := by
    simp only [List.length_cons]
    have ha := hlist ((pktRun [] π.steps).map fun S => S.lhs ++ S.rhs)
    have hb := hseq (pktRun [] π.steps) 0
    have hsym : π.symbolSize = (pktRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1 := rfl
    omega
  exact Nat.le_trans h1 hl1

private theorem lookup_map_range {N u : Nat} (f : Nat → Bool) (hu : u < N) :
    OracleCircuit.lookup ((List.range N).map f) u = f u := by
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some]

private theorem pktStripNeg_eval {n : Nat} (a : Assignment n) :
    ∀ φ : PKTFormula n, φ.eval a = xor ((pktStripNeg φ).1.eval a) (pktStripNeg φ).2
  | .neg φ => by
      dsimp only [pktStripNeg, PKTFormula.eval]
      rw [pktStripNeg_eval a φ]
      cases (pktStripNeg φ).1.eval a <;> cases (pktStripNeg φ).2 <;> rfl
  | .var _ | .const _ | .andList _ | .orList _ | .th _ _ => by
      dsimp only [pktStripNeg]; cases PKTFormula.eval a _ <;> rfl

/-- Child count of any node in `pktRefNodes π` is at most `pktMaxFanIn`. -/
theorem pktMaxFanIn_le_nodes_maxFanIn {n : Nat} {cnf : CNF n} {d : Nat}
    (π : PKTRefutation cnf d) {φ : PKTFormula n} (hφ : φ ∈ pktRefNodes π) :
    (pktNodeChildren φ).length ≤ pktMaxFanIn (pktRefNodes π) :=
  (pktFormulaNodes_maxFanIn_foldl (pktRefNodes π) 0).1 φ hφ

/-- Bound `pktMaxFanIn (pktRefNodes π) ≤ π.symbolSize`. -/
theorem pktMaxFanIn_le_sym {n : Nat} {cnf : CNF n} {d : Nat}
    (π : PKTRefutation cnf d) :
    pktMaxFanIn (pktRefNodes π) ≤ π.symbolSize := by
  have hfold : ∀ (xs : List (PKTFormula n)) (acc : Nat),
      (∀ x ∈ xs, (pktNodeChildren x).length ≤ π.symbolSize) →
      acc ≤ π.symbolSize →
      xs.foldl (fun a y => max a (pktNodeChildren y).length) acc ≤ π.symbolSize := by
    intro xs; induction xs with
    | nil => intro acc _ ha; exact ha
    | cons x xs ih =>
        intro acc hx ha
        simp only [List.foldl_cons]
        exact ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
          (Nat.max_le.mpr ⟨ha, hx x List.mem_cons_self⟩)
  apply hfold _ 0
  · intro x hx
    have h1 := (pktRefNodes_closed_props π hx).2.2.2
    have hch : (pktNodeChildren x).length ≤ x.size := by
      cases x with
      | var _ | const _ | neg _ => simp [pktNodeChildren]
      | andList fs | orList fs | th _ fs =>
          simp only [pktNodeChildren, PKTFormula.size]
          have := PKTFormula.length_le_sumSize fs; omega
    omega
  · exact Nat.zero_le _

/-- Nonemptiness of `pktRefNodes π`. -/
theorem pktRefNodes_pos {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d) :
    0 < (pktRefNodes π).length :=
  List.length_pos_of_mem ((mem_pktDedupe _).mpr List.mem_cons_self)

/-- Indexed access into `pktRefNodes π`. -/
def pktNodeAt {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    (u : Nat) (hu : u < (pktRefNodes π).length) : PKTFormula n :=
  GetElem.getElem (pktRefNodes π) u hu

private theorem pktNodeAt_getElem? {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u : Nat} (hu : u < (pktRefNodes π).length) :
    (GetElem?.getElem? (pktRefNodes π) u) = some (pktNodeAt π u hu) :=
  List.getElem?_eq_getElem hu

/-- Indexing at `pktFindIdx φ` recovers `φ`. -/
theorem pktNodeAt_eq_of_findIdx {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {φ : PKTFormula n} (hφ : φ ∈ pktRefNodes π) :
    pktNodeAt π (pktFindIdx φ (pktRefNodes π)) (pktFindIdx_lt hφ) = φ := by
  have h := getElem?_pktFindIdx hφ
  change GetElem?.getElem? (pktRefNodes π) (pktFindIdx φ (pktRefNodes π)) = some φ at h
  rw [pktNodeAt_getElem? π (pktFindIdx_lt hφ), Option.some.injEq] at h
  exact h

/-- Equality characterization `pktFindIdx a = u ↔ pktNodeAt π u = a`. -/
theorem pktNodeAt_eq_iff {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {a : PKTFormula n} (ha : a ∈ pktRefNodes π) {u : Nat} (hu : u < (pktRefNodes π).length) :
    pktFindIdx a (pktRefNodes π) = u ↔ pktNodeAt π u hu = a := by
  have hiff := pktFindIdx_eq_iff (pktDedupe_nodup _) ha (i := u)
  change pktFindIdx a (pktRefNodes π) = u ↔
    GetElem?.getElem? (pktRefNodes π) u = some a at hiff
  rw [pktNodeAt_getElem? π hu, Option.some.injEq] at hiff
  exact hiff

/-- Stripping negations preserves membership in `pktRefNodes π`. -/
theorem pktStripNeg_mem_of_ref {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d) :
    ∀ φ : PKTFormula n, φ ∈ pktRefNodes π → (pktStripNeg φ).1 ∈ pktRefNodes π
  | .neg χ, h => pktStripNeg_mem_of_ref π χ ((pktRefNodes_closed_props π h).1 χ rfl)
  | .var _, h | .const _, h | .andList _, h | .orList _, h | .th _ _, h => h

/-- Bit lookup characterization for `sCPos`. -/
theorem pktLookup_sCPos {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {i v : Nat} (hi : i < cnf.length) (hv : v < n) :
    OracleCircuit.lookup (pktEncodeProofSigma π sCPos) (i * n + v) =
      decide (∃ l ∈ cnf[i]'hi, l.var.val = v ∧ l.sign = true) := by
  rw [show pktEncodeProofSigma π sCPos = encCPos cnf from rfl]; dsimp only [encCPos]
  rw [tab2D_lookup _ hi hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Bit lookup characterization for `sCNeg`. -/
theorem pktLookup_sCNeg {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {i v : Nat} (hi : i < cnf.length) (hv : v < n) :
    OracleCircuit.lookup (pktEncodeProofSigma π sCNeg) (i * n + v) =
      decide (∃ l ∈ cnf[i]'hi, l.var.val = v ∧ l.sign = false) := by
  rw [show pktEncodeProofSigma π sCNeg = encCNeg cnf from rfl]; dsimp only [encCNeg]
  rw [tab2D_lookup _ hi hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Bit lookup characterization for `sVarLit`. -/
theorem pktLookup_sVarLit {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u v : Nat} (hu : u < (pktRefNodes π).length) (hv : v < n) :
    OracleCircuit.lookup (pktEncodeProofSigma π sVarLit) (u * n + v) =
      (match pktNodeAt π u hu with | .var x => decide (x.val = v) | _ => false) := by
  rw [show pktEncodeProofSigma π sVarLit = encVarLit (pktRefNodes π) from rfl]
  dsimp only [encVarLit]
  rw [tab2D_lookup _ hu hv, pktNodeAt_getElem? π hu]
  cases pktNodeAt π u hu <;> rfl

/-- Bit lookup characterization for `sNegCh`. -/
theorem pktLookup_sNegCh {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u w : Nat} (hu : u < (pktRefNodes π).length) (hw : w < (pktRefNodes π).length) :
    OracleCircuit.lookup (pktEncodeProofSigma π sNegCh) (u * (pktRefNodes π).length + w) =
      (match pktNodeAt π u hu with
      | .neg φ => decide (pktFindIdx φ (pktRefNodes π) = w) | _ => false) := by
  rw [show pktEncodeProofSigma π sNegCh = encNegCh (pktRefNodes π) from rfl]
  dsimp only [encNegCh]
  rw [tab2D_lookup _ hu hw, pktNodeAt_getElem? π hu]
  cases pktNodeAt π u hu <;> rfl

/-- Bit lookup characterization for `sBase`. -/
theorem pktLookup_sBase {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u b : Nat} (hu : u < (pktRefNodes π).length) (hb : b < (pktRefNodes π).length) :
    OracleCircuit.lookup (pktEncodeProofSigma π sBase) (u * (pktRefNodes π).length + b) =
      decide (pktFindIdx (pktStripNeg (pktNodeAt π u hu)).1 (pktRefNodes π) = b) := by
  rw [show pktEncodeProofSigma π sBase = encBase (pktRefNodes π) from rfl]
  dsimp only [encBase]
  rw [tab2D_lookup _ hu hb, pktNodeAt_getElem? π hu]

/-- Bit lookup characterization for `sPar`. -/
theorem pktLookup_sPar {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u : Nat} (hu : u < (pktRefNodes π).length) :
    OracleCircuit.lookup (pktEncodeProofSigma π sPar) u =
      (pktStripNeg (pktNodeAt π u hu)).2 := by
  rw [show pktEncodeProofSigma π sPar = encPar (pktRefNodes π) from rfl]
  dsimp only [encPar]
  rw [lookup_map_range _ hu, pktNodeAt_getElem? π hu]

/-- Bit lookup characterization for `sChAct`. -/
theorem pktLookup_sChAct {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u j : Nat} (hu : u < (pktRefNodes π).length) (hj : j < pktMaxFanIn (pktRefNodes π) + 2) :
    OracleCircuit.lookup (pktEncodeProofSigma π sChAct)
        (u * (pktMaxFanIn (pktRefNodes π) + 2) + j) =
      decide (j < (pktNodeChildren (pktNodeAt π u hu)).length) := by
  rw [show pktEncodeProofSigma π sChAct =
    encChAct (pktRefNodes π) (pktMaxFanIn (pktRefNodes π) + 2) from rfl]
  dsimp only [encChAct]
  rw [tab2D_lookup _ hu hj, pktNodeAt_getElem? π hu]

/-- Bit lookup characterization for `sChId`. -/
theorem pktLookup_sChId {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u j w : Nat} (hu : u < (pktRefNodes π).length) (hj : j < pktMaxFanIn (pktRefNodes π) + 2)
    (hw : w < (pktRefNodes π).length) :
    OracleCircuit.lookup (pktEncodeProofSigma π sChId)
        ((u * (pktMaxFanIn (pktRefNodes π) + 2) + j) * (pktRefNodes π).length + w) =
      (let ch := pktNodeChildren (pktNodeAt π u hu)
       match ch[j]? with | some c => decide (pktFindIdx c (pktRefNodes π) = w) | none => false) := by
  rw [show pktEncodeProofSigma π sChId =
    encChId (pktRefNodes π) (pktMaxFanIn (pktRefNodes π) + 2) from rfl]
  dsimp only [encChId]
  rw [tab3D_lookup _ hu hj hw, pktNodeAt_getElem? π hu]

/-- Bit lookup characterization for `sThK`. -/
theorem pktLookup_sThK {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u j : Nat} (hu : u < (pktRefNodes π).length) (hj : j < pktMaxFanIn (pktRefNodes π) + 2) :
    OracleCircuit.lookup (pktEncodeProofSigma π sThK)
        (u * (pktMaxFanIn (pktRefNodes π) + 2) + j) =
      decide (j < pktNodeEffK (pktNodeAt π u hu)) := by
  rw [show pktEncodeProofSigma π sThK =
    encThK (pktRefNodes π) (pktMaxFanIn (pktRefNodes π) + 2) from rfl]
  dsimp only [encThK]
  rw [tab2D_lookup _ hu hj, pktNodeAt_getElem? π hu]

/-- Bit lookup characterization for `sDepthLe`. -/
theorem pktLookup_sDepthLe {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u ℓ : Nat} (hu : u < (pktRefNodes π).length) (hℓ : ℓ < d + 1) :
    OracleCircuit.lookup (pktEncodeProofSigma π sDepthLe) (u * (d + 1) + ℓ) =
      decide (!pktIsNeg (pktNodeAt π u hu) ∧ (pktNodeAt π u hu).depth ≤ ℓ) := by
  rw [show pktEncodeProofSigma π sDepthLe = encDepthLe (pktRefNodes π) d from rfl]
  dsimp only [encDepthLe]
  rw [tab2D_lookup _ hu hℓ, pktNodeAt_getElem? π hu]

/-- Bit lookup characterization for `sL`. -/
theorem pktLookup_sL {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {t u : Nat} (ht : t < π.steps.length) (hu : u < (pktRefNodes π).length) :
    OracleCircuit.lookup (pktEncodeProofSigma π sL) (t * (pktRefNodes π).length + u) =
      decide (pktNodeAt π u hu ∈ (π.steps[t]'ht).sequent.lhs) := by
  rw [show pktEncodeProofSigma π sL =
    encSeqSide (pktRun [] π.steps) (pktRefNodes π) π.steps.length false from rfl]
  dsimp only [encSeqSide]
  rw [tab2D_lookup _ ht hu, pktNodeAt_getElem? π hu, pktRun_nil_eq_map,
    List.getElem?_map, List.getElem?_eq_getElem ht]; rfl

/-- Bit lookup characterization for `sR`. -/
theorem pktLookup_sR {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {t u : Nat} (ht : t < π.steps.length) (hu : u < (pktRefNodes π).length) :
    OracleCircuit.lookup (pktEncodeProofSigma π sR) (t * (pktRefNodes π).length + u) =
      decide (pktNodeAt π u hu ∈ (π.steps[t]'ht).sequent.rhs) := by
  rw [show pktEncodeProofSigma π sR =
    encSeqSide (pktRun [] π.steps) (pktRefNodes π) π.steps.length true from rfl]
  dsimp only [encSeqSide]
  rw [tab2D_lookup _ ht hu, pktNodeAt_getElem? π hu, pktRun_nil_eq_map,
    List.getElem?_map, List.getElem?_eq_getElem ht]; rfl

/-- Bit lookup characterization for the 7 node-kind predicates. -/
theorem pktLookup_sKind {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {u : Nat} (hu : u < (pktRefNodes π).length) :
    (OracleCircuit.lookup (pktEncodeProofSigma π sKindVar) u =
      match pktNodeAt π u hu with | .var _ => true | _ => false) ∧
    (OracleCircuit.lookup (pktEncodeProofSigma π sKindC0) u =
      match pktNodeAt π u hu with | .const false => true | _ => false) ∧
    (OracleCircuit.lookup (pktEncodeProofSigma π sKindC1) u =
      match pktNodeAt π u hu with | .const true => true | _ => false) ∧
    (OracleCircuit.lookup (pktEncodeProofSigma π sKindNeg) u =
      match pktNodeAt π u hu with | .neg _ => true | _ => false) ∧
    (OracleCircuit.lookup (pktEncodeProofSigma π sKindAnd) u =
      match pktNodeAt π u hu with | .andList _ => true | _ => false) ∧
    (OracleCircuit.lookup (pktEncodeProofSigma π sKindOr) u =
      match pktNodeAt π u hu with | .orList _ => true | _ => false) ∧
    (OracleCircuit.lookup (pktEncodeProofSigma π sKindTh) u =
      match pktNodeAt π u hu with | .th _ _ => true | _ => false) := by
  rw [show pktEncodeProofSigma π sKindVar = encKind (pktRefNodes π) (fun | .var _ => true | _ => false) from rfl,
    show pktEncodeProofSigma π sKindC0 = encKind (pktRefNodes π) (fun | .const false => true | _ => false) from rfl,
    show pktEncodeProofSigma π sKindC1 = encKind (pktRefNodes π) (fun | .const true => true | _ => false) from rfl,
    show pktEncodeProofSigma π sKindNeg = encKind (pktRefNodes π) (fun | .neg _ => true | _ => false) from rfl,
    show pktEncodeProofSigma π sKindAnd = encKind (pktRefNodes π) (fun | .andList _ => true | _ => false) from rfl,
    show pktEncodeProofSigma π sKindOr = encKind (pktRefNodes π) (fun | .orList _ => true | _ => false) from rfl,
    show pktEncodeProofSigma π sKindTh = encKind (pktRefNodes π) (fun | .th _ _ => true | _ => false) from rfl]
  dsimp only [encKind]
  cases heq : pktNodeAt π u hu <;>
    simp [lookup_map_range _ hu, pktNodeAt_getElem? π hu, heq]

private theorem pktMem_step_nodes {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {k : Nat} (hk : k < π.steps.length) {φ : PKTFormula n}
    (hφ : φ ∈ (π.steps[k]'hk).sequent.lhs ∨ φ ∈ (π.steps[k]'hk).sequent.rhs) :
    φ ∈ pktRefNodes π := by
  have hS : (π.steps[k]'hk).sequent ∈ pktRun [] π.steps := by
    rw [pktRun_nil_eq_map]; exact List.mem_map.mpr ⟨π.steps[k]'hk, List.getElem_mem hk, rfl⟩
  exact (mem_pktDedupe _).mpr (List.mem_cons_of_mem _
    (mem_pktFormulaListNodes_flatten_of _ (List.mem_map.mpr ⟨_, hS, rfl⟩)
      (mem_pktFormulaListNodes_self (List.mem_append.mpr hφ))))

/-- Membership in a list yields an index `i < l.length` with `l[i] = a`. -/
theorem pktMem_exists_idx {α : Type} {l : List α} {a : α} (ha : a ∈ l) :
    ∃ i : Nat, ∃ hi : i < l.length, l[i]'hi = a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨i, hi, heq⟩ := ih hxs
        exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

private theorem pktStepsValid_prev_at {n : Nat} {ss : List (PKTStep n)} {t i : Nat}
    {S : PKTSequent n} (ht : t < ss.length)
    (hi : GetElem?.getElem? ((ss.take t).map PKTStep.sequent) i = some S) :
    ∃ (hik : i < t), (ss[i]'(by omega)).sequent = S := by
  let prev := (ss.take t).map PKTStep.sequent
  have hlen : prev.length = t := by
    dsimp only [prev]; rw [List.length_map, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt ht)
  have hil : i < t := by
    rw [← hlen]
    cases hget : prev[i]? with
    | none => change prev[i]? = some S at hi; rw [hget] at hi; cases hi
    | some _ =>
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  refine ⟨hil, ?_⟩
  change prev[i]? = some S at hi
  dsimp only [prev] at hi
  rw [List.getElem?_map, List.getElem?_take_of_lt hil, List.getElem?_eq_getElem (by omega),
    Option.map_some, Option.some.injEq] at hi
  exact hi

private theorem pktSub_ok {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    (ρ : Nat → Nat) (isRhs : Bool) {src dst iV dV : Nat} (hsrc : src < π.steps.length)
    (hdst : dst < π.steps.length) (hiNe : iV ≠ 14) (hdNe : dV ≠ 14)
    (hsub : ∀ φ ∈ (if isRhs then (π.steps[src]'hsrc).sequent.rhs else (π.steps[src]'hsrc).sequent.lhs),
      φ ∈ (if isRhs then (π.steps[dst]'hdst).sequent.rhs else (π.steps[dst]'hdst).sequent.lhs))
    (hF : ρ vF = (pktRefNodes π).length) (hi : ρ iV = src) (hd : ρ dV = dst) :
    satSigmaB0 ρ (pktEncodeProofSigma π)
      (subSubset (if isRhs then sR else sL) (.var iV) (.var dV)) = true := by
  dsimp only [subSubset, satSigmaB0]
  rw [List.all_eq_true]; intro u hu
  have hu' : u < (pktRefNodes π).length := by
    have := List.mem_range.mp hu
    simpa [NumTerm.eval, NumTerm.evalLen, hF] using this
  have hF1 : updateEnv ρ 14 u vF = (pktRefNodes π).length := by rw [updateEnv_ne _ _ (by decide)]; exact hF
  have hi1 : updateEnv ρ 14 u iV = src := by rw [updateEnv_ne _ _ hiNe]; exact hi
  have hd1 : updateEnv ρ 14 u dV = dst := by rw [updateEnv_ne _ _ hdNe]; exact hd
  simp only [SigmaB0Form.imp, satSigmaB0, Bool.or_eq_true, satSigmaB0_mem2D,
    NumTerm.eval, NumTerm.evalLen, updateEnv_same, hF1, hi1, hd1]
  cases isRhs
  · simp only [Bool.false_eq_true, ↓reduceIte, pktLookup_sL π hsrc hu', pktLookup_sL π hdst hu']
    cases hev : decide (pktNodeAt π u hu' ∈ (π.steps[src]'hsrc).sequent.lhs) with
    | false => left; rfl
    | true => right; exact decide_eq_true (hsub _ (of_decide_eq_true hev))
  · simp only [↓reduceIte, pktLookup_sR π hsrc hu', pktLookup_sR π hdst hu']
    cases hev : decide (pktNodeAt π u hu' ∈ (π.steps[src]'hsrc).sequent.rhs) with
    | false => left; rfl
    | true => right; exact decide_eq_true (hsub _ (of_decide_eq_true hev))

private theorem pktSub1_ok {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    (ρ : Nat → Nat) (isRhs : Bool) {src dst iV dV eV : Nat} (hsrc : src < π.steps.length)
    (hdst : dst < π.steps.length) (hiNe : iV ≠ 14) (hdNe : dV ≠ 14) (heNe : eV ≠ 14)
    {φe : PKTFormula n} (hφe : φe ∈ pktRefNodes π)
    (hsub : ∀ φ ∈ (if isRhs then (π.steps[src]'hsrc).sequent.rhs else (π.steps[src]'hsrc).sequent.lhs),
      φ ∈ (if isRhs then (π.steps[dst]'hdst).sequent.rhs else (π.steps[dst]'hdst).sequent.lhs) ∨ φ = φe)
    (hF : ρ vF = (pktRefNodes π).length) (hi : ρ iV = src) (hd : ρ dV = dst)
    (he : ρ eV = pktFindIdx φe (pktRefNodes π)) :
    satSigmaB0 ρ (pktEncodeProofSigma π)
      (subSubset1 (if isRhs then sR else sL) (.var iV) (.var dV) (.var eV)) = true := by
  dsimp only [subSubset1, satSigmaB0]
  rw [List.all_eq_true]; intro u hu
  have hu' : u < (pktRefNodes π).length := by
    have := List.mem_range.mp hu
    simpa [NumTerm.eval, NumTerm.evalLen, hF] using this
  have hF1 : updateEnv ρ 14 u vF = (pktRefNodes π).length := by rw [updateEnv_ne _ _ (by decide)]; exact hF
  have hi1 : updateEnv ρ 14 u iV = src := by rw [updateEnv_ne _ _ hiNe]; exact hi
  have hd1 : updateEnv ρ 14 u dV = dst := by rw [updateEnv_ne _ _ hdNe]; exact hd
  have he1 : updateEnv ρ 14 u eV = pktFindIdx φe (pktRefNodes π) := by
    rw [updateEnv_ne _ _ heNe]; exact he
  simp only [SigmaB0Form.imp, satSigmaB0, Bool.or_eq_true, satSigmaB0_mem2D,
    NumTerm.eval, NumTerm.evalLen, updateEnv_same, hF1, hi1, hd1, he1]
  have heq : (u = pktFindIdx φe (pktRefNodes π)) ↔ pktNodeAt π u hu' = φe := by
    rw [eq_comm]; exact pktNodeAt_eq_iff π hφe hu'
  cases isRhs
  · simp only [Bool.false_eq_true, ↓reduceIte, pktLookup_sL π hsrc hu', pktLookup_sL π hdst hu']
    cases hev : decide (pktNodeAt π u hu' ∈ (π.steps[src]'hsrc).sequent.lhs) with
    | false => left; rfl
    | true =>
        right; rcases hsub _ (of_decide_eq_true hev) with hm | hm
        · left; exact decide_eq_true hm
        · right; exact decide_eq_true (heq.mpr hm)
  · simp only [↓reduceIte, pktLookup_sR π hsrc hu', pktLookup_sR π hdst hu']
    cases hev : decide (pktNodeAt π u hu' ∈ (π.steps[src]'hsrc).sequent.rhs) with
    | false => left; rfl
    | true =>
        right; rcases hsub _ (of_decide_eq_true hev) with hm | hm
        · left; exact decide_eq_true hm
        · right; exact decide_eq_true (heq.mpr hm)

private theorem pktSub2_ok {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    (ρ : Nat → Nat) (isRhs : Bool) {src dst iV dV e1V e2V : Nat}
    (hsrc : src < π.steps.length) (hdst : dst < π.steps.length)
    (hiNe : iV ≠ 14) (hdNe : dV ≠ 14) (he1Ne : e1V ≠ 14) (he2Ne : e2V ≠ 14)
    {φ1 φ2 : PKTFormula n} (hφ1 : φ1 ∈ pktRefNodes π) (hφ2 : φ2 ∈ pktRefNodes π)
    (hsub : ∀ φ ∈ (if isRhs then (π.steps[src]'hsrc).sequent.rhs else (π.steps[src]'hsrc).sequent.lhs),
      φ ∈ (if isRhs then (π.steps[dst]'hdst).sequent.rhs else (π.steps[dst]'hdst).sequent.lhs) ∨
        φ = φ1 ∨ φ = φ2)
    (hF : ρ vF = (pktRefNodes π).length) (hi : ρ iV = src) (hd : ρ dV = dst)
    (he1 : ρ e1V = pktFindIdx φ1 (pktRefNodes π))
    (he2 : ρ e2V = pktFindIdx φ2 (pktRefNodes π)) :
    satSigmaB0 ρ (pktEncodeProofSigma π)
      (subSubset2 (if isRhs then sR else sL) (.var iV) (.var dV) (.var e1V) (.var e2V)) = true := by
  dsimp only [subSubset2, satSigmaB0]
  rw [List.all_eq_true]; intro u hu
  have hu' : u < (pktRefNodes π).length := by
    have := List.mem_range.mp hu
    simpa [NumTerm.eval, NumTerm.evalLen, hF] using this
  have hF1 : updateEnv ρ 14 u vF = (pktRefNodes π).length := by rw [updateEnv_ne _ _ (by decide)]; exact hF
  have hi1 : updateEnv ρ 14 u iV = src := by rw [updateEnv_ne _ _ hiNe]; exact hi
  have hd1 : updateEnv ρ 14 u dV = dst := by rw [updateEnv_ne _ _ hdNe]; exact hd
  have he1' : updateEnv ρ 14 u e1V = pktFindIdx φ1 (pktRefNodes π) := by
    rw [updateEnv_ne _ _ he1Ne]; exact he1
  have he2' : updateEnv ρ 14 u e2V = pktFindIdx φ2 (pktRefNodes π) := by
    rw [updateEnv_ne _ _ he2Ne]; exact he2
  simp only [SigmaB0Form.imp, satSigmaB0, Bool.or_eq_true, satSigmaB0_mem2D,
    NumTerm.eval, NumTerm.evalLen, updateEnv_same, hF1, hi1, hd1, he1', he2']
  have heq1 : (u = pktFindIdx φ1 (pktRefNodes π)) ↔ pktNodeAt π u hu' = φ1 := by
    rw [eq_comm]; exact pktNodeAt_eq_iff π hφ1 hu'
  have heq2 : (u = pktFindIdx φ2 (pktRefNodes π)) ↔ pktNodeAt π u hu' = φ2 := by
    rw [eq_comm]; exact pktNodeAt_eq_iff π hφ2 hu'
  cases isRhs
  · simp only [Bool.false_eq_true, ↓reduceIte, pktLookup_sL π hsrc hu', pktLookup_sL π hdst hu']
    cases hev : decide (pktNodeAt π u hu' ∈ (π.steps[src]'hsrc).sequent.lhs) with
    | false => left; rfl
    | true =>
        right; rcases hsub _ (of_decide_eq_true hev) with hm | hm | hm
        · left; exact decide_eq_true hm
        · right; left; exact decide_eq_true (heq1.mpr hm)
        · right; right; exact decide_eq_true (heq2.mpr hm)
  · simp only [↓reduceIte, pktLookup_sR π hsrc hu', pktLookup_sR π hdst hu']
    cases hev : decide (pktNodeAt π u hu' ∈ (π.steps[src]'hsrc).sequent.rhs) with
    | false => left; rfl
    | true =>
        right; rcases hsub _ (of_decide_eq_true hev) with hm | hm | hm
        · left; exact decide_eq_true hm
        · right; left; exact decide_eq_true (heq1.mpr hm)
        · right; right; exact decide_eq_true (heq2.mpr hm)

private theorem pktThConsShape_ok {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    (ρ : Nat → Nat) (k : Nat) (φ : PKTFormula n) (fs : List (PKTFormula n))
    (h1 : PKTFormula.th (k + 1) (φ :: fs) ∈ pktRefNodes π)
    (h2 : PKTFormula.th k fs ∈ pktRefNodes π)
    (h3 : PKTFormula.th (k + 1) fs ∈ pktRefNodes π)
    (hφ : φ ∈ pktRefNodes π)
    (hF : ρ vF = (pktRefNodes π).length) (hSm1 : ρ vSm1 = pktMaxFanIn (pktRefNodes π) + 1)
    (h21 : ρ 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π))
    (h22 : ρ 22 = pktFindIdx (.th k fs) (pktRefNodes π))
    (h23 : ρ 23 = pktFindIdx (.th (k + 1) fs) (pktRefNodes π))
    (h29 : ρ 29 = pktFindIdx φ (pktRefNodes π)) :
    satSigmaB0 ρ (pktEncodeProofSigma π)
      (thConsShape (.var 21) (.var 22) (.var 23) (.var 29)) = true := by
  have hb1 : pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) < (pktRefNodes π).length :=
    pktFindIdx_lt h1
  have hb2 : pktFindIdx (.th k fs) (pktRefNodes π) < (pktRefNodes π).length :=
    pktFindIdx_lt h2
  have hb3 : pktFindIdx (.th (k + 1) fs) (pktRefNodes π) < (pktRefNodes π).length :=
    pktFindIdx_lt h3
  have hbφ : pktFindIdx φ (pktRefNodes π) < (pktRefNodes π).length :=
    pktFindIdx_lt hφ
  have hfan1 : (φ :: fs).length ≤ pktMaxFanIn (pktRefNodes π) :=
    pktMaxFanIn_le_nodes_maxFanIn π h1
  have hfan2 : fs.length ≤ pktMaxFanIn (pktRefNodes π) :=
    pktMaxFanIn_le_nodes_maxFanIn π h2
  have hsm : (φ :: fs).length < pktMaxFanIn (pktRefNodes π) + 1 := by simp at hfan1 ⊢; omega
  have hn1 : pktNodeAt π (pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π)) hb1 =
      .th (k + 1) (φ :: fs) := pktNodeAt_eq_of_findIdx π h1
  have hn2 : pktNodeAt π (pktFindIdx (.th k fs) (pktRefNodes π)) hb2 = .th k fs :=
    pktNodeAt_eq_of_findIdx π h2
  have hn3 : pktNodeAt π (pktFindIdx (.th (k + 1) fs) (pktRefNodes π)) hb3 = .th (k + 1) fs :=
    pktNodeAt_eq_of_findIdx π h3
  dsimp only [thConsShape]
  rw [satSigmaB0_andListForm, List.all_eq_true]
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h21, (pktLookup_sKind π hb1).2.2.2.1, hn1]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h21, (pktLookup_sKind π hb1).2.2.2.2.2.2, hn1]
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h22, (pktLookup_sKind π hb2).2.2.2.1, hn2]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h22, (pktLookup_sKind π hb2).2.2.2.2.2.2, hn2]
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h23, (pktLookup_sKind π hb3).2.2.2.1, hn3]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h23, (pktLookup_sKind π hb3).2.2.2.2.2.2, hn3]
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_mem2D]
    simp only [NumTerm.eval, NumTerm.evalLen, hSm1, h21]
    rw [pktLookup_sChAct π hb1 (by omega), hn1]; simp [pktNodeChildren]
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_mem3D]
    simp only [NumTerm.eval, NumTerm.evalLen, hSm1, hF, h21, h29]
    rw [pktLookup_sChId π hb1 (by omega) hbφ, hn1]
    simp [pktNodeChildren]
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0]; rw [List.all_eq_true]; intro j hj
    have hj' : j < pktMaxFanIn (pktRefNodes π) + 1 := by
      have hlt := List.mem_range.mp hj
      simp only [NumTerm.eval, NumTerm.evalLen, hSm1] at hlt
      exact hlt
    have hSm1' : updateEnv ρ 26 j vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
      rw [updateEnv_ne _ _ (by decide)]; exact hSm1
    have hF' : updateEnv ρ 26 j vF = (pktRefNodes π).length := by
      rw [updateEnv_ne _ _ (by decide)]; exact hF
    have h21' : updateEnv ρ 26 j 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
      rw [updateEnv_ne _ _ (by decide)]; exact h21
    have h22' : updateEnv ρ 26 j 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by
      rw [updateEnv_ne _ _ (by decide)]; exact h22
    rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
    · simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, satSigmaB0_mem2D,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1', h21', h22']
      rw [pktLookup_sChAct π hb1 (by omega), pktLookup_sChAct π hb2 (by omega), hn1, hn2]
      dsimp only [pktNodeChildren, List.length_cons]
      by_cases hjlen : j < fs.length
      · have hj1 : j + 1 < fs.length + 1 := by omega
        simp [hjlen, hj1]
      · have hj1 : ¬ (j + 1 < fs.length + 1) := by omega
        simp [hjlen, hj1]
    · rw [List.all_eq_true]; intro w hw
      have hw' : w < (pktRefNodes π).length := by
        have hlt := List.mem_range.mp hw
        simp only [NumTerm.eval, NumTerm.evalLen, hF'] at hlt
        exact hlt
      have hSm1'' : updateEnv (updateEnv ρ 26 j) 16 w vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
        rw [updateEnv_ne _ _ (by decide)]; exact hSm1'
      have hF'' : updateEnv (updateEnv ρ 26 j) 16 w vF = (pktRefNodes π).length := by
        rw [updateEnv_ne _ _ (by decide)]; exact hF'
      have h21'' : updateEnv (updateEnv ρ 26 j) 16 w 21 =
          pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
        rw [updateEnv_ne _ _ (by decide)]; exact h21'
      have h22'' : updateEnv (updateEnv ρ 26 j) 16 w 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by
        rw [updateEnv_ne _ _ (by decide)]; exact h22'
      have h26'' : updateEnv (updateEnv ρ 26 j) 16 w 26 = j := by
        rw [updateEnv_ne _ _ (by decide)]; exact updateEnv_same ρ 26 j
      simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, satSigmaB0_mem3D,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1'', hF'', h21'', h22'', h26'']
      rw [pktLookup_sChId π hb1 (by omega) hw', pktLookup_sChId π hb2 (by omega) hw', hn1, hn2]
      dsimp only [pktNodeChildren]
      rw [List.getElem?_cons_succ]
      cases fs[j]? with
      | none => rfl
      | some c =>
          dsimp only
          cases decide (pktFindIdx c (pktRefNodes π) = w) <;> rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0]; rw [List.all_eq_true]; intro j hj
    have hj' : j < pktMaxFanIn (pktRefNodes π) + 2 := by
      have hlt := List.mem_range.mp hj
      simp only [NumTerm.eval, NumTerm.evalLen, hSm1] at hlt
      exact hlt
    have hSm1' : updateEnv ρ 26 j vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
      rw [updateEnv_ne _ _ (by decide)]; exact hSm1
    have hF' : updateEnv ρ 26 j vF = (pktRefNodes π).length := by
      rw [updateEnv_ne _ _ (by decide)]; exact hF
    have h23' : updateEnv ρ 26 j 23 = pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := by
      rw [updateEnv_ne _ _ (by decide)]; exact h23
    have h22' : updateEnv ρ 26 j 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by
      rw [updateEnv_ne _ _ (by decide)]; exact h22
    rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
    · simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, satSigmaB0_mem2D,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1', h23', h22']
      rw [pktLookup_sChAct π hb3 hj', pktLookup_sChAct π hb2 hj', hn3, hn2]
      by_cases hjl : j < fs.length <;> simp [pktNodeChildren, hjl]
    · rw [List.all_eq_true]; intro w hw
      have hw' : w < (pktRefNodes π).length := by
        have hlt := List.mem_range.mp hw
        simp only [NumTerm.eval, NumTerm.evalLen, hF'] at hlt
        exact hlt
      have hSm1'' : updateEnv (updateEnv ρ 26 j) 16 w vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
        rw [updateEnv_ne _ _ (by decide)]; exact hSm1'
      have hF'' : updateEnv (updateEnv ρ 26 j) 16 w vF = (pktRefNodes π).length := by
        rw [updateEnv_ne _ _ (by decide)]; exact hF'
      have h23'' : updateEnv (updateEnv ρ 26 j) 16 w 23 =
          pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := by
        rw [updateEnv_ne _ _ (by decide)]; exact h23'
      have h22'' : updateEnv (updateEnv ρ 26 j) 16 w 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by
        rw [updateEnv_ne _ _ (by decide)]; exact h22'
      have h26'' : updateEnv (updateEnv ρ 26 j) 16 w 26 = j := by
        rw [updateEnv_ne _ _ (by decide)]; exact updateEnv_same ρ 26 j
      simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, satSigmaB0_mem3D,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1'', hF'', h23'', h22'', h26'']
      rw [pktLookup_sChId π hb3 hj' hw', pktLookup_sChId π hb2 hj' hw', hn3, hn2]
      dsimp only [pktNodeChildren]
      cases fs[j]? with
      | none => rfl
      | some c =>
          dsimp only
          cases decide (pktFindIdx c (pktRefNodes π) = w) <;> rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_mem2D]
    simp only [NumTerm.eval, NumTerm.evalLen, hSm1, h21]
    rw [pktLookup_sThK π hb1 (by omega), hn1]; simp [pktNodeEffK]
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0]; rw [List.all_eq_true]; intro j hj
    have hj' : j < pktMaxFanIn (pktRefNodes π) + 1 := by
      have hlt := List.mem_range.mp hj
      simp only [NumTerm.eval, NumTerm.evalLen, hSm1] at hlt
      exact hlt
    have hSm1' : updateEnv ρ 26 j vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
      rw [updateEnv_ne _ _ (by decide)]; exact hSm1
    have h21' : updateEnv ρ 26 j 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
      rw [updateEnv_ne _ _ (by decide)]; exact h21
    have h22' : updateEnv ρ 26 j 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by
      rw [updateEnv_ne _ _ (by decide)]; exact h22
    simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, satSigmaB0_mem2D,
      NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1', h21', h22']
    rw [pktLookup_sThK π hb1 (by omega), pktLookup_sThK π hb2 (by omega), hn1, hn2]
    have hke1 : pktNodeEffK (.th (k + 1) (φ :: fs)) = min (k + 1) (fs.length + 2) := rfl
    have hke2 : pktNodeEffK (.th k fs) = min k (fs.length + 1) := rfl
    rw [hke1, hke2]
    by_cases hcond : j + 1 < min (k + 1) (fs.length + 2)
    · have hcond2 : j < min k (fs.length + 1) := by omega
      rw [decide_eq_true hcond, decide_eq_true hcond2]; decide
    · have hcond2 : ¬ (j < min k (fs.length + 1)) := by omega
      rw [decide_eq_false hcond, decide_eq_false hcond2]; decide
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0]
    rw [Bool.or_eq_true]
    by_cases hk : k ≤ fs.length
    · left
      rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
      · rw [satSigmaB0_mem2D]
        simp only [NumTerm.eval, NumTerm.evalLen, hSm1, h23]
        rw [pktLookup_sThK π hb3 (by omega), hn3]; simp [pktNodeEffK]
      · rw [List.all_eq_true]; intro j hj
        have hj' : j < pktMaxFanIn (pktRefNodes π) + 1 := by
          have hlt := List.mem_range.mp hj
          simp only [NumTerm.eval, NumTerm.evalLen, hSm1] at hlt
          exact hlt
        have hSm1' : updateEnv ρ 26 j vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
          rw [updateEnv_ne _ _ (by decide)]; exact hSm1
        have h23' : updateEnv ρ 26 j 23 = pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := by
          rw [updateEnv_ne _ _ (by decide)]; exact h23
        have h22' : updateEnv ρ 26 j 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by
          rw [updateEnv_ne _ _ (by decide)]; exact h22
        simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, satSigmaB0_mem2D,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1', h23', h22']
        rw [pktLookup_sThK π hb3 (by omega), pktLookup_sThK π hb2 (by omega), hn3, hn2]
        have hke3 : pktNodeEffK (.th (k + 1) fs) = min (k + 1) (fs.length + 1) := rfl
        have hke2 : pktNodeEffK (.th k fs) = min k (fs.length + 1) := rfl
        rw [hke3, hke2]
        have h1j : j + 1 < min (k + 1) (fs.length + 1) ↔ j < min k (fs.length + 1) := by omega
        by_cases h1c : j + 1 < min (k + 1) (fs.length + 1)
        · rw [decide_eq_true h1c, decide_eq_true (h1j.mp h1c)]; decide
        · rw [decide_eq_false h1c, decide_eq_false (mt h1j.mpr h1c)]; decide
    · right
      rw [List.any_eq_true]
      refine ⟨fs.length, List.mem_range.mpr (by
        simp only [NumTerm.eval, NumTerm.evalLen, hSm1]; omega), ?_⟩
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro g hg
      have hSm1_27 : updateEnv ρ 27 fs.length vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
        rw [updateEnv_ne _ _ (by decide)]; exact hSm1
      have h22_27 : updateEnv ρ 27 fs.length 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by
        rw [updateEnv_ne _ _ (by decide)]; exact h22
      have h23_27 : updateEnv ρ 27 fs.length 23 = pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := by
        rw [updateEnv_ne _ _ (by decide)]; exact h23
      rcases List.mem_cons.mp hg with rfl | hg
      · dsimp only [satSigmaB0]; rw [List.all_eq_true]; intro j hj
        have hj' : j < fs.length := by
          have hlt := List.mem_range.mp hj
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hlt
          exact hlt
        have hSm1' : updateEnv (updateEnv ρ 27 fs.length) 26 j vSm1 =
            pktMaxFanIn (pktRefNodes π) + 1 := by
          rw [updateEnv_ne _ _ (by decide)]; exact hSm1_27
        have h22' : updateEnv (updateEnv ρ 27 fs.length) 26 j 22 =
            pktFindIdx (.th k fs) (pktRefNodes π) := by
          rw [updateEnv_ne _ _ (by decide)]; exact h22_27
        rw [satSigmaB0_mem2D]
        simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1', h22']
        rw [pktLookup_sChAct π hb2 (by omega), hn2]
        exact decide_eq_true hj'
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [satSigmaB0_neg, satSigmaB0_mem2D]
        simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1_27, h22_27]
        rw [pktLookup_sChAct π hb2 (by omega), hn2]
        simp [pktNodeChildren]
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [satSigmaB0_mem2D]
        simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1_27, h22_27]
        rw [pktLookup_sThK π hb2 (by omega), hn2]
        simp only [pktNodeEffK]; exact decide_eq_true (by omega)
      rcases List.mem_cons.mp hg with rfl | hg
      · dsimp only [satSigmaB0]; rw [List.all_eq_true]; intro j hj
        have hj' : j < pktMaxFanIn (pktRefNodes π) + 2 := by
          have hlt := List.mem_range.mp hj
          simp only [NumTerm.eval, NumTerm.evalLen, hSm1_27] at hlt
          exact hlt
        have hSm1' : updateEnv (updateEnv ρ 27 fs.length) 26 j vSm1 =
            pktMaxFanIn (pktRefNodes π) + 1 := by
          rw [updateEnv_ne _ _ (by decide)]; exact hSm1_27
        have h23' : updateEnv (updateEnv ρ 27 fs.length) 26 j 23 =
            pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := by
          rw [updateEnv_ne _ _ (by decide)]; exact h23_27
        have h22' : updateEnv (updateEnv ρ 27 fs.length) 26 j 22 =
            pktFindIdx (.th k fs) (pktRefNodes π) := by
          rw [updateEnv_ne _ _ (by decide)]; exact h22_27
        simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, satSigmaB0_mem2D,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same, hSm1', h23', h22']
        rw [pktLookup_sThK π hb3 hj', pktLookup_sThK π hb2 hj', hn3, hn2]
        simp only [pktNodeEffK]
        have heq : min (k + 1) (fs.length + 1) = min k (fs.length + 1) := by omega
        simp only [heq]
        by_cases hc : j < min k (fs.length + 1) <;> simp [hc]
      cases hg
  cases hf

/-- Update preservation helper at distinct indices. -/
theorem pktEnv_ne {ρ : Nat → Nat} {k x y v : Nat} (h : ρ x = y) (hne : x ≠ k) :
    updateEnv ρ k v x = y := by
  rw [updateEnv_ne _ _ hne]; exact h

/-- Distinct node-kind pair disjunction checker. -/
theorem pktKindPairs_eval_eq_false (c : Nat) (f : Nat → Bool)
    (hf : ∀ k ∈ [sKindVar, sKindC0, sKindC1, sKindNeg, sKindAnd, sKindOr, sKindTh],
      f k = decide (k = c)) :
    ∀ p ∈ pktKindPairs, (!(f p.1 && f p.2)) = true := by
  have hsub : ∀ p ∈ pktKindPairs,
      p.1 ∈ [sKindVar, sKindC0, sKindC1, sKindNeg, sKindAnd, sKindOr, sKindTh] ∧
      p.2 ∈ [sKindVar, sKindC0, sKindC1, sKindNeg, sKindAnd, sKindOr, sKindTh] ∧
      p.1 ≠ p.2 := by decide
  intro p hp
  obtain ⟨h1, h2, hne⟩ := hsub p hp
  rw [hf p.1 h1, hf p.2 h2]
  cases hc1 : decide (p.1 = c) with
  | false => rfl
  | true =>
      have hp1 : p.1 = c := of_decide_eq_true hc1
      have hc2 : decide (p.2 = c) = false := decide_eq_false (fun h => hne (hp1.trans h.symm))
      rw [hc2]; rfl

private theorem pktIfFalse {α : Type} (a b : α) : (if false then a else b) = b := rfl
private theorem pktIfTrue {α : Type} (a b : α) : (if true then a else b) = a := rfl

local macro "unwrap_side" x:ident : tactic =>
  `(tactic| (
    try rw [pktIfFalse] at $x:ident
    try rw [pktIfFalse]
    try rw [pktIfTrue] at $x:ident
    try rw [pktIfTrue]))

/-- Every valid step `t < π.steps.length` satisfies `pktStepValidAt`. -/
theorem pktStep_valid_of_isValid {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d)
    {t : Nat} (ht : t < π.steps.length) :
    satSigmaB0 (updateEnv (pktEncodeRho π) 10 t) (pktEncodeProofSigma π)
      (pktStepValidAt (.var 10)) = true := by
  set ρ0 := updateEnv (pktEncodeRho π) 10 t
  have hN : ρ0 vN = n := by dsimp only [ρ0]; rw [updateEnv_ne _ _ (by decide)]; rfl
  have hC : ρ0 vC = cnf.length := by dsimp only [ρ0]; rw [updateEnv_ne _ _ (by decide)]; rfl
  have hF : ρ0 vF = (pktRefNodes π).length := by dsimp only [ρ0]; rw [updateEnv_ne _ _ (by decide)]; rfl
  have hSm1 : ρ0 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by dsimp only [ρ0]; rw [updateEnv_ne _ _ (by decide)]; rfl
  have h10 : ρ0 10 = t := updateEnv_same _ _ _
  have hv := pktStepsValid_step_at cnf [] π.steps t ht π.valid
  rw [List.nil_append] at hv
  dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepValidAt]
  rw [satSigmaB0_orListForm, List.any_eq_true]
  cases hs : π.steps[t]'ht with
  | ax φ =>
      refine ⟨pktStepAx (.var 10), List.mem_cons_self, ?_⟩
      have hφ : φ ∈ (pktRefNodes π) := pktMem_step_nodes π ht (Or.inl (by simp [hs, PKTStep.sequent]))
      have hb : pktFindIdx φ (pktRefNodes π) < (pktRefNodes π).length := pktFindIdx_lt hφ
      have hn : pktNodeAt π (pktFindIdx φ (pktRefNodes π)) hb = φ := pktNodeAt_eq_of_findIdx π hφ
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepAx]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx φ (pktRefNodes π),
        List.mem_range.mpr (by rw [NumTerm.eval, NumTerm.evalLen, hF]; exact hb), ?_⟩
      have hF1 : updateEnv ρ0 20 (pktFindIdx φ (pktRefNodes π)) vF = (pktRefNodes π).length := by
        refine pktEnv_ne (hF) ?_; decide
      have h10_1 : updateEnv ρ0 20 (pktFindIdx φ (pktRefNodes π)) 10 = t := by
        refine pktEnv_ne (h10) ?_; decide
      rw [satSigmaB0_and, Bool.and_eq_true, satSigmaB0_mem2D, satSigmaB0_mem2D]
      simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, hF1, h10_1]
      rw [pktLookup_sL π ht hb, pktLookup_sR π ht hb, hn]
      simp [hs, PKTStep.sequent]
  | hyp c =>
      refine ⟨pktStepHyp (.var 10), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [hs] at hv
      have hc : c ∈ cnf := of_decide_eq_true hv
      obtain ⟨ci, hci, hceq⟩ := pktMem_exists_idx hc
      let ψ : PKTFormula n := clauseToPKT c
      have hψ : ψ ∈ (pktRefNodes π) := pktMem_step_nodes π ht (Or.inr (by simp [hs, PKTStep.sequent, ψ]))
      have hbψ : pktFindIdx ψ (pktRefNodes π) < (pktRefNodes π).length := pktFindIdx_lt hψ
      have hnψ : pktNodeAt π (pktFindIdx ψ (pktRefNodes π)) hbψ = ψ := pktNodeAt_eq_of_findIdx π hψ
      have hfan : (pktNodeChildren ψ).length ≤ pktMaxFanIn (pktRefNodes π) := pktMaxFanIn_le_nodes_maxFanIn π hψ
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepHyp]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨ci, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hC]; exact hci), ?_⟩
      have hF1 : updateEnv ρ0 11 ci vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have hN1 : updateEnv ρ0 11 ci vN = n := by refine pktEnv_ne (hN) ?_; decide
      have hSm1_1 : updateEnv ρ0 11 ci vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
        refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : updateEnv ρ0 11 ci 10 = t := by refine pktEnv_ne (h10) ?_; decide
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx ψ (pktRefNodes π), List.mem_range.mpr (by
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hF1]; exact hbψ), ?_⟩
      have hF2 : updateEnv (updateEnv ρ0 11 ci) 20 (pktFindIdx ψ (pktRefNodes π)) vF = (pktRefNodes π).length := by
        refine pktEnv_ne (hF1) ?_; decide
      have hN2 : updateEnv (updateEnv ρ0 11 ci) 20 (pktFindIdx ψ (pktRefNodes π)) vN = n := by
        refine pktEnv_ne (hN1) ?_; decide
      have hSm1_2 :
          updateEnv (updateEnv ρ0 11 ci) 20 (pktFindIdx ψ (pktRefNodes π)) vSm1 =
            pktMaxFanIn (pktRefNodes π) + 1 := by
        refine pktEnv_ne (hSm1_1) ?_; decide
      have h10_2 : updateEnv (updateEnv ρ0 11 ci) 20 (pktFindIdx ψ (pktRefNodes π)) 10 = t := by
        refine pktEnv_ne (h10_1) ?_; decide
      have h11_2 : updateEnv (updateEnv ρ0 11 ci) 20 (pktFindIdx ψ (pktRefNodes π)) 11 = ci := by
        refine pktEnv_ne (updateEnv_same ρ0 11 ci) ?_; decide
      have h20_2 : updateEnv (updateEnv ρ0 11 ci) 20 (pktFindIdx ψ (pktRefNodes π)) 20 =
          pktFindIdx ψ (pktRefNodes π) :=
        updateEnv_same _ _ _
      simp (config := { zeta := false, zetaDelta := false }) only [
        satSigmaB0_and, satSigmaB0_neg, satSigmaB0_mem, satSigmaB0_bAll, Bool.and_eq_true,
        satSigmaB0_mem2D, NumTerm.eval, NumTerm.evalLen, hF2, h10_2, h20_2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [pktLookup_sR π ht hbψ, hnψ]; simp [hs, PKTStep.sequent, ψ]
      · rw [(pktLookup_sKind π hbψ).2.2.2.1, hnψ]; rfl
      · rw [(pktLookup_sKind π hbψ).2.2.2.2.2.1, hnψ]; rfl
      · rw [List.all_eq_true]; intro v hv_mem
        have hv' : v < n := by
          have hlt := List.mem_range.mp hv_mem
          rw [hN2] at hlt; exact hlt
        set ρ2 := updateEnv (updateEnv (updateEnv ρ0 11 ci) 20 (pktFindIdx ψ (pktRefNodes π))) 19 v
        have hF3 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
        have hN3 : ρ2 vN = n := by refine pktEnv_ne (hN2) ?_; decide
        have hSm1_3 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
          refine pktEnv_ne (hSm1_2) ?_; decide
        have h11_3 : ρ2 11 = ci := by refine pktEnv_ne (h11_2) ?_; decide
        have h20_3 : ρ2 20 = pktFindIdx ψ (pktRefNodes π) := by refine pktEnv_ne (h20_2) ?_; decide
        have h19_3 : ρ2 19 = v := updateEnv_same _ _ _
        have hmatch : ∀ (parNeg : Bool),
            (∃ l ∈ cnf[ci]'hci, l.var.val = v ∧ l.sign = !parNeg) →
            satSigmaB0 ρ2 (pktEncodeProofSigma π)
              (.bEx 12 pktStride
                (.and (mem2D sChAct pktStride (.var 20) (.var 12))
                  (.bEx 16 (.var vF) (.bEx 15 (.var vF)
                    (.and (mem3D sChId pktStride (.var vF) (.var 20) (.var 12) (.var 16))
                      (.and (if parNeg then .mem (.var 16) sPar else .neg (.mem (.var 16) sPar))
                        (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
                          (.and (.mem (.var 15) sKindVar)
                            (mem2D sVarLit (.var vN) (.var 15) (.var 19)))))))))) = true := by
          intro parNeg ⟨l, hl_ci, hl_v, hl_sign⟩
          have hl_c : l ∈ c := hceq ▸ hl_ci
          have hlit_mem : litToPKT l ∈ pktNodeChildren ψ := by
            dsimp only [ψ, clauseToPKT, pktNodeChildren]
            exact List.mem_map.mpr ⟨l, hl_c, rfl⟩
          obtain ⟨j, hj_len, hj_eq⟩ := pktMem_exists_idx hlit_mem
          have hj_str : j < pktMaxFanIn (pktRefNodes π) + 2 := by omega
          have hch_lit : litToPKT l ∈ (pktRefNodes π) := (pktRefNodes_closed_props π hψ).2.1 _ hlit_mem
          let w16 := pktFindIdx (litToPKT l) (pktRefNodes π)
          have hbw16 : w16 < (pktRefNodes π).length := pktFindIdx_lt hch_lit
          have hnw16 : pktNodeAt π w16 hbw16 = litToPKT l := pktNodeAt_eq_of_findIdx π hch_lit
          have hvar_mem : .var l.var ∈ (pktRefNodes π) := by
            cases hsg : l.sign
            · have : litToPKT l = .neg (.var l.var) := by simp [litToPKT, hsg]
              rw [this] at hch_lit
              exact (pktRefNodes_closed_props π hch_lit).1 _ rfl
            · have : litToPKT l = .var l.var := by simp [litToPKT, hsg]
              rw [this] at hch_lit; exact hch_lit
          let w15 := pktFindIdx (.var l.var) (pktRefNodes π)
          have hbw15 : w15 < (pktRefNodes π).length := pktFindIdx_lt hvar_mem
          have hnw15 : pktNodeAt π w15 hbw15 = .var l.var := pktNodeAt_eq_of_findIdx π hvar_mem
          rw [satSigmaB0_bEx, List.any_eq_true]
          refine ⟨j, List.mem_range.mpr (by
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, hSm1_3]; exact hj_str), ?_⟩
          set ρ3 := updateEnv ρ2 12 j
          have hF4 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
          have hN4 : ρ3 vN = n := by refine pktEnv_ne (hN3) ?_; decide
          have hSm1_4 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
            refine pktEnv_ne (hSm1_3) ?_; decide
          have h20_4 : ρ3 20 = pktFindIdx ψ (pktRefNodes π) := by refine pktEnv_ne (h20_3) ?_; decide
          have h19_4 : ρ3 19 = v := by refine pktEnv_ne (h19_3) ?_; decide
          have h12_4 : ρ3 12 = j := updateEnv_same _ _ _
          rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩
          · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hSm1_4, h20_4, h12_4]
            rw [pktLookup_sChAct π hbψ hj_str, hnψ]; exact decide_eq_true hj_len
          · rw [satSigmaB0_bEx, List.any_eq_true]
            refine ⟨w16, List.mem_range.mpr (by
                simp (config := { zeta := false, zetaDelta := false }) only [
                  NumTerm.eval, NumTerm.evalLen, hF4]; exact hbw16), ?_⟩
            set ρ4 := updateEnv ρ3 16 w16
            have hF5 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF4) ?_; decide
            have hN5 : ρ4 vN = n := by refine pktEnv_ne (hN4) ?_; decide
            have hSm1_5 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
              refine pktEnv_ne (hSm1_4) ?_; decide
            have h20_5 : ρ4 20 = pktFindIdx ψ (pktRefNodes π) := by refine pktEnv_ne (h20_4) ?_; decide
            have h19_5 : ρ4 19 = v := by refine pktEnv_ne (h19_4) ?_; decide
            have h12_5 : ρ4 12 = j := by refine pktEnv_ne (h12_4) ?_; decide
            have h16_5 : ρ4 16 = w16 := updateEnv_same _ _ _
            rw [satSigmaB0_bEx, List.any_eq_true]
            refine ⟨w15, List.mem_range.mpr (by
                simp (config := { zeta := false, zetaDelta := false }) only [
                  NumTerm.eval, NumTerm.evalLen, hF5]; exact hbw15), ?_⟩
            set ρ5 := updateEnv ρ4 15 w15
            have hF6 : ρ5 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF5) ?_; decide
            have hN6 : ρ5 vN = n := by refine pktEnv_ne (hN5) ?_; decide
            have hSm1_6 : ρ5 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
              refine pktEnv_ne (hSm1_5) ?_; decide
            have h20_6 : ρ5 20 = pktFindIdx ψ (pktRefNodes π) := by refine pktEnv_ne (h20_5) ?_; decide
            have h19_6 : ρ5 19 = v := by refine pktEnv_ne (h19_5) ?_; decide
            have h12_6 : ρ5 12 = j := by refine pktEnv_ne (h12_5) ?_; decide
            have h16_6 : ρ5 16 = w16 := by refine pktEnv_ne (h16_5) ?_; decide
            have h15_6 : ρ5 15 = w15 := updateEnv_same _ _ _
            repeat' (rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩)
            · rw [satSigmaB0_mem3D]
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, hSm1_6, hF6, h20_6, h12_6, h16_6]
              rw [pktLookup_sChId π hbψ hj_str hbw16, hnψ]
              have hget : GetElem?.getElem? (pktNodeChildren ψ) j = some (litToPKT l) := by
                rw [List.getElem?_eq_getElem hj_len, hj_eq]
              change (match GetElem?.getElem? (pktNodeChildren ψ) j with
                | some c => decide (pktFindIdx c (pktRefNodes π) = w16) | none => false) = true
              rw [hget]; exact decide_eq_true rfl
            · cases parNeg
              · simp (config := { zeta := false, zetaDelta := false }) only [
                Bool.false_eq_true, ↓reduceIte, satSigmaB0_neg, satSigmaB0_mem, NumTerm.eval, NumTerm.evalLen, h16_6]
                rw [pktLookup_sPar π hbw16, hnw16]
                have hsg : l.sign = true := hl_sign
                simp [litToPKT, hsg, pktStripNeg]
              · simp (config := { zeta := false, zetaDelta := false }) only [
                ↓reduceIte, satSigmaB0_mem, NumTerm.eval, NumTerm.evalLen, h16_6]
                rw [pktLookup_sPar π hbw16, hnw16]
                have hsg : l.sign = false := hl_sign
                simp [litToPKT, hsg, pktStripNeg]
            · rw [satSigmaB0_mem2D]
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, hF6, h16_6, h15_6]
              rw [pktLookup_sBase π hbw16 hbw15, hnw16]
              have hst : (pktStripNeg (litToPKT l)).1 = .var l.var := by
                cases hsg : l.sign <;> simp [litToPKT, hsg, pktStripNeg]
              rw [hst]; exact decide_eq_true rfl
            · simp (config := { zeta := false, zetaDelta := false }) only [
              satSigmaB0_mem, NumTerm.eval, NumTerm.evalLen]
              rw [h15_6, (pktLookup_sKind π hbw15).1, hnw15]
            · rw [satSigmaB0_mem2D]
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, hN6, h15_6, h19_6]
              rw [pktLookup_sVarLit π hbw15 hv', hnw15]; exact decide_eq_true hl_v
        rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
        · rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D]
          simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, hN3, h11_3, h19_3]
          rw [pktLookup_sCPos π hci hv']
          cases hdec : decide (∃ l ∈ cnf[ci]'hci, l.var.val = v ∧ l.sign = true) with
          | false => left; rfl
          | true => right; exact hmatch false (of_decide_eq_true hdec)
        · rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D]
          simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, hN3, h11_3, h19_3]
          rw [pktLookup_sCNeg π hci hv']
          cases hdec : decide (∃ l ∈ cnf[ci]'hci, l.var.val = v ∧ l.sign = false) with
          | false => left; rfl
          | true => right; exact hmatch true (of_decide_eq_true hdec)
  | constFalseL =>
      refine ⟨pktStepConstFalseL (.var 10), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      have hφ : PKTFormula.const false ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inl (by simp [hs, PKTStep.sequent]))
      have hb := pktFindIdx_lt hφ
      have hn := pktNodeAt_eq_of_findIdx π hφ
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepConstFalseL]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.const false) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF]; exact hb), ?_⟩
      have hF1 : updateEnv ρ0 20 (pktFindIdx (.const false) (pktRefNodes π)) vF = (pktRefNodes π).length := by
        refine pktEnv_ne (hF) ?_; decide
      have h10_1 : updateEnv ρ0 20 (pktFindIdx (.const false) (pktRefNodes π)) 10 = t := by
        refine pktEnv_ne (h10) ?_; decide
      repeat' (rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩)
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF1, h10_1, updateEnv_same]
        rw [pktLookup_sL π ht hb, hn]; simp [hs, PKTStep.sequent]
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same, (pktLookup_sKind π hb).2.2.2.1, hn]; rfl
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same, (pktLookup_sKind π hb).2.1, hn]
  | constTrueR =>
      refine ⟨pktStepConstTrueR (.var 10), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
      have hφ : PKTFormula.const true ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inr (by simp [hs, PKTStep.sequent]))
      have hb := pktFindIdx_lt hφ
      have hn := pktNodeAt_eq_of_findIdx π hφ
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepConstTrueR]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.const true) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF]; exact hb), ?_⟩
      have hF1 : updateEnv ρ0 20 (pktFindIdx (.const true) (pktRefNodes π)) vF = (pktRefNodes π).length := by
        refine pktEnv_ne (hF) ?_; decide
      have h10_1 : updateEnv ρ0 20 (pktFindIdx (.const true) (pktRefNodes π)) 10 = t := by
        refine pktEnv_ne (h10) ?_; decide
      repeat' (rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩)
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF1, h10_1, updateEnv_same]
        rw [pktLookup_sR π ht hb, hn]; simp [hs, PKTStep.sequent]
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same, (pktLookup_sKind π hb).2.2.2.1, hn]; rfl
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same, (pktLookup_sKind π hb).2.2.1, hn]
  | struct i Γ' Δ' =>
      refine ⟨pktStepStruct (.var 10), by simp, ?_⟩
      rw [hs] at hv; dsimp only [PKTStep.isValid] at hv
      cases hi : GetElem?.getElem? ((π.steps.take t).map PKTStep.sequent) i with
      | none => rw [hi] at hv; cases hv
      | some S =>
          simp (config := { zeta := false, zetaDelta := false }) only [hi, Bool.and_eq_true] at hv
          obtain ⟨hil, hSeq⟩ := pktStepsValid_prev_at ht hi
          have hL := (listSubsetBool_eq_true_iff S.lhs Γ').mp hv.1
          have hR := (listSubsetBool_eq_true_iff S.rhs Δ').mp hv.2
          dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepStruct]
          rw [satSigmaB0_bEx, List.any_eq_true]
          refine ⟨i, List.mem_range.mpr (by
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, h10]; exact hil), ?_⟩
          have hF1 : updateEnv ρ0 11 i vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
          have h10_1 : updateEnv ρ0 11 i 10 = t := by refine pktEnv_ne (h10) ?_; decide
          have h11_1 : updateEnv ρ0 11 i 11 = i := updateEnv_same _ _ _
          rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩
          · exact pktSub_ok π (updateEnv ρ0 11 i) false (by omega) ht (by decide) (by decide)
              (fun φ hφ => by
                unwrap_side hφ; rw [hSeq] at hφ; rw [hs]; exact hL φ hφ)
              hF1 h11_1 h10_1
          · exact pktSub_ok π (updateEnv ρ0 11 i) true (by omega) ht (by decide) (by decide)
              (fun φ hφ => by
                unwrap_side hφ; rw [hSeq] at hφ; rw [hs]; exact hR φ hφ)
              hF1 h11_1 h10_1
  | cut i j φ Γ Δ =>
      refine ⟨pktStepCut (.var 10), by simp, ?_⟩
      rw [hs] at hv; dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv.1)
      obtain ⟨hjl, hSj⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv.2)
      have hφ : φ ∈ (pktRefNodes π) :=
        pktMem_step_nodes π (k := i) (by omega) (Or.inr (by rw [hSi]; simp))
      have hbφ : pktFindIdx φ (pktRefNodes π) < (pktRefNodes π).length := pktFindIdx_lt hφ
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepCut]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨i, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10]; exact hil), ?_⟩
      set ρ1 := updateEnv ρ0 11 i
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h11_1 : ρ1 11 = i := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨j, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10_1]; exact hjl), ?_⟩
      set ρ2 := updateEnv ρ1 12 j
      have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
      have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
      have h11_2 : ρ2 11 = i := by refine pktEnv_ne (h11_1) ?_; decide
      have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx φ (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF2]; exact hbφ), ?_⟩
      set ρ3 := updateEnv ρ2 29 (pktFindIdx φ (pktRefNodes π))
      have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
      have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
      have h11_3 : ρ3 11 = i := by refine pktEnv_ne (h11_2) ?_; decide
      have h12_3 : ρ3 12 = j := by refine pktEnv_ne (h12_2) ?_; decide
      have h29_3 : ρ3 29 = pktFindIdx φ (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ3 false (by omega) ht (by decide) (by decide)
          (fun x hx => by unwrap_side hx; rw [hSi] at hx; rw [hs]; exact hx) hF3 h11_3 h10_3
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub1_ok π ρ3 true (by omega) ht (by decide) (by decide) (by decide) hφ
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr rfl; exact Or.inl hx')
          hF3 h11_3 h10_3 h29_3
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub1_ok π ρ3 false (by omega) ht (by decide) (by decide) (by decide) hφ
          (fun x hx => by
            unwrap_side hx; rw [hSj] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr rfl; exact Or.inl hx')
          hF3 h12_3 h10_3 h29_3
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ3 true (by omega) ht (by decide) (by decide)
          (fun x hx => by unwrap_side hx; rw [hSj] at hx; rw [hs]; exact hx) hF3 h12_3 h10_3
      cases hf
  | negL i φ Γ Δ =>
      refine ⟨pktStepNegL (.var 10), by simp, ?_⟩
      rw [hs] at hv
      obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv)
      have hnφ : PKTFormula.neg φ ∈ (pktRefNodes π) := pktMem_step_nodes π ht (Or.inl (by simp [hs, PKTStep.sequent]))
      have hφ : φ ∈ (pktRefNodes π) := (pktRefNodes_closed_props π hnφ).1 φ rfl
      have hbnφ := pktFindIdx_lt hnφ; have hbφ := pktFindIdx_lt hφ
      have hnnφ := pktNodeAt_eq_of_findIdx π hnφ
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepNegL]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨i, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10]; exact hil), ?_⟩
      set ρ1 := updateEnv ρ0 11 i
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h11_1 : ρ1 11 = i := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.neg φ) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF1]; exact hbnφ), ?_⟩
      set ρ2 := updateEnv ρ1 20 (pktFindIdx (.neg φ) (pktRefNodes π))
      have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
      have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
      have h11_2 : ρ2 11 = i := by refine pktEnv_ne (h11_1) ?_; decide
      have h20_2 : ρ2 20 = pktFindIdx (.neg φ) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx φ (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF2]; exact hbφ), ?_⟩
      set ρ3 := updateEnv ρ2 29 (pktFindIdx φ (pktRefNodes π))
      have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
      have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
      have h11_3 : ρ3 11 = i := by refine pktEnv_ne (h11_2) ?_; decide
      have h20_3 : ρ3 20 = pktFindIdx (.neg φ) (pktRefNodes π) := by refine pktEnv_ne (h20_2) ?_; decide
      have h29_3 : ρ3 29 = pktFindIdx φ (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF3, h10_3, h20_3]
        rw [pktLookup_sL π ht hbnφ, hnnφ]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_3, (pktLookup_sKind π hbnφ).2.2.2.1, hnnφ]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF3, h20_3, h29_3]
        rw [pktLookup_sNegCh π hbnφ hbφ, hnnφ]; exact decide_eq_true rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ3 false (by omega) ht (by decide) (by decide)
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]; exact List.mem_cons_of_mem _ hx)
          hF3 h11_3 h10_3
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub1_ok π ρ3 true (by omega) ht (by decide) (by decide) (by decide) hφ
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr rfl; exact Or.inl hx')
          hF3 h11_3 h10_3 h29_3
      cases hf
  | negR i φ Γ Δ =>
      refine ⟨pktStepNegR (.var 10), by simp, ?_⟩
      rw [hs] at hv
      obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv)
      have hnφ : PKTFormula.neg φ ∈ (pktRefNodes π) := pktMem_step_nodes π ht (Or.inr (by simp [hs, PKTStep.sequent]))
      have hφ : φ ∈ (pktRefNodes π) := (pktRefNodes_closed_props π hnφ).1 φ rfl
      have hbnφ := pktFindIdx_lt hnφ; have hbφ := pktFindIdx_lt hφ
      have hnnφ := pktNodeAt_eq_of_findIdx π hnφ
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepNegR]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨i, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10]; exact hil), ?_⟩
      set ρ1 := updateEnv ρ0 11 i
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h11_1 : ρ1 11 = i := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.neg φ) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF1]; exact hbnφ), ?_⟩
      set ρ2 := updateEnv ρ1 20 (pktFindIdx (.neg φ) (pktRefNodes π))
      have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
      have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
      have h11_2 : ρ2 11 = i := by refine pktEnv_ne (h11_1) ?_; decide
      have h20_2 : ρ2 20 = pktFindIdx (.neg φ) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx φ (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF2]; exact hbφ), ?_⟩
      set ρ3 := updateEnv ρ2 29 (pktFindIdx φ (pktRefNodes π))
      have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
      have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
      have h11_3 : ρ3 11 = i := by refine pktEnv_ne (h11_2) ?_; decide
      have h20_3 : ρ3 20 = pktFindIdx (.neg φ) (pktRefNodes π) := by refine pktEnv_ne (h20_2) ?_; decide
      have h29_3 : ρ3 29 = pktFindIdx φ (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF3, h10_3, h20_3]
        rw [pktLookup_sR π ht hbnφ, hnnφ]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_3, (pktLookup_sKind π hbnφ).2.2.2.1, hnnφ]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF3, h20_3, h29_3]
        rw [pktLookup_sNegCh π hbnφ hbφ, hnnφ]; exact decide_eq_true rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub1_ok π ρ3 false (by omega) ht (by decide) (by decide) (by decide) hφ
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr rfl; exact Or.inl hx')
          hF3 h11_3 h10_3 h29_3
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ3 true (by omega) ht (by decide) (by decide)
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]; exact List.mem_cons_of_mem _ hx)
          hF3 h11_3 h10_3
      cases hf
  | andL i k fs Γ Δ =>
      refine ⟨pktStepAndL (.var 10), by simp, ?_⟩
      rw [hs] at hv; dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv.2)
      have hand : PKTFormula.andList fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inl (by simp [hs, PKTStep.sequent]))
      have hfk : fs[k]'hk ∈ (pktRefNodes π) :=
        (pktRefNodes_closed_props π hand).2.1 _ (by dsimp only [pktNodeChildren]; exact List.getElem_mem hk)
      have hband := pktFindIdx_lt hand; have hbfk := pktFindIdx_lt hfk
      have hnand := pktNodeAt_eq_of_findIdx π hand
      have hfan : fs.length ≤ pktMaxFanIn (pktRefNodes π) := by
        simpa [pktNodeChildren] using pktMaxFanIn_le_nodes_maxFanIn π hand
      have hk_str : k < pktMaxFanIn (pktRefNodes π) + 2 := by omega
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepAndL]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨i, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10]; exact hil), ?_⟩
      set ρ1 := updateEnv ρ0 11 i
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h11_1 : ρ1 11 = i := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.andList fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF1]; exact hband), ?_⟩
      set ρ2 := updateEnv ρ1 20 (pktFindIdx (.andList fs) (pktRefNodes π))
      have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
      have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
      have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
      have h11_2 : ρ2 11 = i := by refine pktEnv_ne (h11_1) ?_; decide
      have h20_2 : ρ2 20 = pktFindIdx (.andList fs) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨k, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hSm1_2]; exact hk_str), ?_⟩
      set ρ3 := updateEnv ρ2 28 k
      have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
      have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_2) ?_; decide
      have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
      have h11_3 : ρ3 11 = i := by refine pktEnv_ne (h11_2) ?_; decide
      have h20_3 : ρ3 20 = pktFindIdx (.andList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_2) ?_; decide
      have h28_3 : ρ3 28 = k := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (fs[k]'hk) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF3]; exact hbfk), ?_⟩
      set ρ4 := updateEnv ρ3 16 (pktFindIdx (fs[k]'hk) (pktRefNodes π))
      have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
      have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_3) ?_; decide
      have h10_4 : ρ4 10 = t := by refine pktEnv_ne (h10_3) ?_; decide
      have h11_4 : ρ4 11 = i := by refine pktEnv_ne (h11_3) ?_; decide
      have h20_4 : ρ4 20 = pktFindIdx (.andList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_3) ?_; decide
      have h28_4 : ρ4 28 = k := by refine pktEnv_ne (h28_3) ?_; decide
      have h16_4 : ρ4 16 = pktFindIdx (fs[k]'hk) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF4, h10_4, h20_4]
        rw [pktLookup_sL π ht hband, hnand]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_4, (pktLookup_sKind π hband).2.2.2.1, hnand]; rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_4, (pktLookup_sKind π hband).2.2.2.2.1, hnand]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hSm1_4, h20_4, h28_4]
        rw [pktLookup_sChAct π hband hk_str, hnand]; exact decide_eq_true hk
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem3D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hSm1_4, hF4, h20_4, h28_4, h16_4]
        rw [pktLookup_sChId π hband hk_str hbfk, hnand]
        simp [pktNodeChildren, List.getElem?_eq_getElem hk]
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub1_ok π ρ4 false (by omega) ht (by decide) (by decide) (by decide) hfk
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'
            · right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
            · left; exact List.mem_cons_of_mem _ hx')
          hF4 h11_4 h10_4 h16_4
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ4 true (by omega) ht (by decide) (by decide)
          (fun x hx => by unwrap_side hx; rw [hSi] at hx; rw [hs]; exact hx) hF4 h11_4 h10_4
      cases hf
  | andR idxs fs Γ Δ =>
      refine ⟨pktStepAndR (.var 10), by simp, ?_⟩
      rw [hs] at hv; dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
      have hzip := List.all_eq_true.mp hv.2
      have hand : PKTFormula.andList fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inr (by simp [hs, PKTStep.sequent]))
      have hband := pktFindIdx_lt hand
      have hnand := pktNodeAt_eq_of_findIdx π hand
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepAndR]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.andList fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF]; exact hband), ?_⟩
      set ρ1 := updateEnv ρ0 20 (pktFindIdx (.andList fs) (pktRefNodes π))
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h20_1 : ρ1 20 = pktFindIdx (.andList fs) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF1, h10_1, h20_1]
        rw [pktLookup_sR π ht hband, hnand]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_1, (pktLookup_sKind π hband).2.2.2.1, hnand]; rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_1, (pktLookup_sKind π hband).2.2.2.2.1, hnand]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_bAll, List.all_eq_true]; intro j hj
        have hj_str : j < pktMaxFanIn (pktRefNodes π) + 2 := by
          have hlt := List.mem_range.mp hj
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hSm1_1] at hlt; exact hlt
        set ρ2 := updateEnv ρ1 12 j
        have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
        have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
        have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
        have h20_2 : ρ2 20 = pktFindIdx (.andList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_1) ?_; decide
        have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
        rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hSm1_2, h20_2, h12_2]
        rw [pktLookup_sChAct π hband hj_str, hnand]; dsimp only [pktNodeChildren]
        by_cases hjf : j < fs.length
        · right
          have hmemz : (idxs[j]'(by omega), fs[j]'hjf) ∈ idxs.zip fs := by
            rw [List.mem_iff_getElem]; exact ⟨j, by simp [hlen, hjf], by simp⟩
          obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true (hzip _ hmemz))
          have hfj : fs[j]'hjf ∈ (pktRefNodes π) :=
            (pktRefNodes_closed_props π hand).2.1 _ (by dsimp only [pktNodeChildren]; exact List.getElem_mem hjf)
          have hbfj := pktFindIdx_lt hfj
          rw [satSigmaB0_bEx, List.any_eq_true]
          refine ⟨pktFindIdx (fs[j]'hjf) (pktRefNodes π), List.mem_range.mpr (by
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, hF2]; exact hbfj), ?_⟩
          set ρ3 := updateEnv ρ2 16 (pktFindIdx (fs[j]'hjf) (pktRefNodes π))
          have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
          have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_2) ?_; decide
          have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
          have h20_3 : ρ3 20 = pktFindIdx (.andList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_2) ?_; decide
          have h12_3 : ρ3 12 = j := by refine pktEnv_ne (h12_2) ?_; decide
          have h16_3 : ρ3 16 = pktFindIdx (fs[j]'hjf) (pktRefNodes π) := updateEnv_same _ _ _
          rw [satSigmaB0_bEx, List.any_eq_true]
          refine ⟨idxs[j]'(by omega), List.mem_range.mpr (by
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, h10_3]; exact hil), ?_⟩
          set ρ4 := updateEnv ρ3 13 (idxs[j]'(by omega))
          have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
          have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_3) ?_; decide
          have h10_4 : ρ4 10 = t := by refine pktEnv_ne (h10_3) ?_; decide
          have h20_4 : ρ4 20 = pktFindIdx (.andList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_3) ?_; decide
          have h12_4 : ρ4 12 = j := by refine pktEnv_ne (h12_3) ?_; decide
          have h16_4 : ρ4 16 = pktFindIdx (fs[j]'hjf) (pktRefNodes π) := by refine pktEnv_ne (h16_3) ?_; decide
          have h13_4 : ρ4 13 = idxs[j]'(by omega) := updateEnv_same _ _ _
          rw [satSigmaB0_andListForm, List.all_eq_true]; intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · rw [satSigmaB0_mem3D]; simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hSm1_4, hF4, h20_4, h12_4, h16_4]
            rw [pktLookup_sChId π hband hj_str hbfj, hnand]
            simp [pktNodeChildren, List.getElem?_eq_getElem hjf]
          rcases List.mem_cons.mp hg with rfl | hg
          · exact pktSub_ok π ρ4 false (by omega) ht (by decide) (by decide)
              (fun x hx => by unwrap_side hx; rw [hSi] at hx; rw [hs]; exact hx) hF4 h13_4 h10_4
          rcases List.mem_cons.mp hg with rfl | hg
          · exact pktSub1_ok π ρ4 true (by omega) ht (by decide) (by decide) (by decide) hfj
              (fun x hx => by
                unwrap_side hx; rw [hSi] at hx; rw [hs]
                rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr rfl; exact Or.inl (List.mem_cons_of_mem _ hx'))
              hF4 h13_4 h10_4 h16_4
          cases hg
        · left; simp [hjf]
      cases hf
  | orL idxs fs Γ Δ =>
      refine ⟨pktStepOrL (.var 10), by simp, ?_⟩
      rw [hs] at hv; dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
      have hzip := List.all_eq_true.mp hv.2
      have hor : PKTFormula.orList fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inl (by simp [hs, PKTStep.sequent]))
      have hbor := pktFindIdx_lt hor
      have hnor := pktNodeAt_eq_of_findIdx π hor
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepOrL]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.orList fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF]; exact hbor), ?_⟩
      set ρ1 := updateEnv ρ0 20 (pktFindIdx (.orList fs) (pktRefNodes π))
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h20_1 : ρ1 20 = pktFindIdx (.orList fs) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF1, h10_1, h20_1]
        rw [pktLookup_sL π ht hbor, hnor]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_1, (pktLookup_sKind π hbor).2.2.2.1, hnor]; rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_1, (pktLookup_sKind π hbor).2.2.2.2.2.1, hnor]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_bAll, List.all_eq_true]; intro j hj
        have hj_str : j < pktMaxFanIn (pktRefNodes π) + 2 := by
          have hlt := List.mem_range.mp hj
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hSm1_1] at hlt; exact hlt
        set ρ2 := updateEnv ρ1 12 j
        have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
        have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
        have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
        have h20_2 : ρ2 20 = pktFindIdx (.orList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_1) ?_; decide
        have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
        rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hSm1_2, h20_2, h12_2]
        rw [pktLookup_sChAct π hbor hj_str, hnor]; dsimp only [pktNodeChildren]
        by_cases hjf : j < fs.length
        · right
          have hmemz : (idxs[j]'(by omega), fs[j]'hjf) ∈ idxs.zip fs := by
            rw [List.mem_iff_getElem]; exact ⟨j, by simp [hlen, hjf], by simp⟩
          obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true (hzip _ hmemz))
          have hfj : fs[j]'hjf ∈ (pktRefNodes π) :=
            (pktRefNodes_closed_props π hor).2.1 _ (by dsimp only [pktNodeChildren]; exact List.getElem_mem hjf)
          have hbfj := pktFindIdx_lt hfj
          rw [satSigmaB0_bEx, List.any_eq_true]
          refine ⟨pktFindIdx (fs[j]'hjf) (pktRefNodes π), List.mem_range.mpr (by
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, hF2]; exact hbfj), ?_⟩
          set ρ3 := updateEnv ρ2 16 (pktFindIdx (fs[j]'hjf) (pktRefNodes π))
          have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
          have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_2) ?_; decide
          have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
          have h20_3 : ρ3 20 = pktFindIdx (.orList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_2) ?_; decide
          have h12_3 : ρ3 12 = j := by refine pktEnv_ne (h12_2) ?_; decide
          have h16_3 : ρ3 16 = pktFindIdx (fs[j]'hjf) (pktRefNodes π) := updateEnv_same _ _ _
          rw [satSigmaB0_bEx, List.any_eq_true]
          refine ⟨idxs[j]'(by omega), List.mem_range.mpr (by
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, h10_3]; exact hil), ?_⟩
          set ρ4 := updateEnv ρ3 13 (idxs[j]'(by omega))
          have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
          have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_3) ?_; decide
          have h10_4 : ρ4 10 = t := by refine pktEnv_ne (h10_3) ?_; decide
          have h20_4 : ρ4 20 = pktFindIdx (.orList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_3) ?_; decide
          have h12_4 : ρ4 12 = j := by refine pktEnv_ne (h12_3) ?_; decide
          have h16_4 : ρ4 16 = pktFindIdx (fs[j]'hjf) (pktRefNodes π) := by refine pktEnv_ne (h16_3) ?_; decide
          have h13_4 : ρ4 13 = idxs[j]'(by omega) := updateEnv_same _ _ _
          rw [satSigmaB0_andListForm, List.all_eq_true]; intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · rw [satSigmaB0_mem3D]; simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hSm1_4, hF4, h20_4, h12_4, h16_4]
            rw [pktLookup_sChId π hbor hj_str hbfj, hnor]
            simp [pktNodeChildren, List.getElem?_eq_getElem hjf]
          rcases List.mem_cons.mp hg with rfl | hg
          · exact pktSub1_ok π ρ4 false (by omega) ht (by decide) (by decide) (by decide) hfj
              (fun x hx => by
                unwrap_side hx; rw [hSi] at hx; rw [hs]
                rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr rfl; exact Or.inl (List.mem_cons_of_mem _ hx'))
              hF4 h13_4 h10_4 h16_4
          rcases List.mem_cons.mp hg with rfl | hg
          · exact pktSub_ok π ρ4 true (by omega) ht (by decide) (by decide)
              (fun x hx => by unwrap_side hx; rw [hSi] at hx; rw [hs]; exact hx) hF4 h13_4 h10_4
          cases hg
        · left; simp [hjf]
      cases hf
  | orR i k fs Γ Δ =>
      refine ⟨pktStepOrR (.var 10), by simp, ?_⟩
      rw [hs] at hv; dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv.2)
      have hor : PKTFormula.orList fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inr (by simp [hs, PKTStep.sequent]))
      have hfk : fs[k]'hk ∈ (pktRefNodes π) :=
        (pktRefNodes_closed_props π hor).2.1 _ (by dsimp only [pktNodeChildren]; exact List.getElem_mem hk)
      have hbor := pktFindIdx_lt hor; have hbfk := pktFindIdx_lt hfk
      have hnor := pktNodeAt_eq_of_findIdx π hor
      have hfan : fs.length ≤ pktMaxFanIn (pktRefNodes π) := by
        simpa [pktNodeChildren] using pktMaxFanIn_le_nodes_maxFanIn π hor
      have hk_str : k < pktMaxFanIn (pktRefNodes π) + 2 := by omega
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepOrR]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨i, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10]; exact hil), ?_⟩
      set ρ1 := updateEnv ρ0 11 i
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h11_1 : ρ1 11 = i := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.orList fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF1]; exact hbor), ?_⟩
      set ρ2 := updateEnv ρ1 20 (pktFindIdx (.orList fs) (pktRefNodes π))
      have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
      have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
      have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
      have h11_2 : ρ2 11 = i := by refine pktEnv_ne (h11_1) ?_; decide
      have h20_2 : ρ2 20 = pktFindIdx (.orList fs) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨k, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hSm1_2]; exact hk_str), ?_⟩
      set ρ3 := updateEnv ρ2 28 k
      have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
      have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_2) ?_; decide
      have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
      have h11_3 : ρ3 11 = i := by refine pktEnv_ne (h11_2) ?_; decide
      have h20_3 : ρ3 20 = pktFindIdx (.orList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_2) ?_; decide
      have h28_3 : ρ3 28 = k := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (fs[k]'hk) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF3]; exact hbfk), ?_⟩
      set ρ4 := updateEnv ρ3 16 (pktFindIdx (fs[k]'hk) (pktRefNodes π))
      have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
      have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_3) ?_; decide
      have h10_4 : ρ4 10 = t := by refine pktEnv_ne (h10_3) ?_; decide
      have h11_4 : ρ4 11 = i := by refine pktEnv_ne (h11_3) ?_; decide
      have h20_4 : ρ4 20 = pktFindIdx (.orList fs) (pktRefNodes π) := by refine pktEnv_ne (h20_3) ?_; decide
      have h28_4 : ρ4 28 = k := by refine pktEnv_ne (h28_3) ?_; decide
      have h16_4 : ρ4 16 = pktFindIdx (fs[k]'hk) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF4, h10_4, h20_4]
        rw [pktLookup_sR π ht hbor, hnor]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_4, (pktLookup_sKind π hbor).2.2.2.1, hnor]; rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_4, (pktLookup_sKind π hbor).2.2.2.2.2.1, hnor]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hSm1_4, h20_4, h28_4]
        rw [pktLookup_sChAct π hbor hk_str, hnor]; exact decide_eq_true hk
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem3D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hSm1_4, hF4, h20_4, h28_4, h16_4]
        rw [pktLookup_sChId π hbor hk_str hbfk, hnor]
        simp [pktNodeChildren, List.getElem?_eq_getElem hk]
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ4 false (by omega) ht (by decide) (by decide)
          (fun x hx => by unwrap_side hx; rw [hSi] at hx; rw [hs]; exact hx) hF4 h11_4 h10_4
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub1_ok π ρ4 true (by omega) ht (by decide) (by decide) (by decide) hfk
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'
            · right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
            · left; exact List.mem_cons_of_mem _ hx')
          hF4 h11_4 h10_4 h16_4
      cases hf
  | thZeroR fs =>
      refine ⟨pktStepThZeroR (.var 10), by simp, ?_⟩
      have hth : PKTFormula.th 0 fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inr (by simp [hs, PKTStep.sequent]))
      have hb := pktFindIdx_lt hth
      have hn := pktNodeAt_eq_of_findIdx π hth
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepThZeroR]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.th 0 fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF]; exact hb), ?_⟩
      have hF1 : updateEnv ρ0 20 (pktFindIdx (.th 0 fs) (pktRefNodes π)) vF = (pktRefNodes π).length := by
        refine pktEnv_ne (hF) ?_; decide
      have hSm1_1 : updateEnv ρ0 20 (pktFindIdx (.th 0 fs) (pktRefNodes π)) vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
        refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : updateEnv ρ0 20 (pktFindIdx (.th 0 fs) (pktRefNodes π)) 10 = t := by
        refine pktEnv_ne (h10) ?_; decide
      have h20_1 : updateEnv ρ0 20 (pktFindIdx (.th 0 fs) (pktRefNodes π)) 20 = pktFindIdx (.th 0 fs) (pktRefNodes π) :=
        updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF1, h10_1, h20_1]
        rw [pktLookup_sR π ht hb, hn]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_1, (pktLookup_sKind π hb).2.2.2.1, hn]; rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_1, (pktLookup_sKind π hb).2.2.2.2.2.2, hn]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_neg, satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, hSm1_1, h20_1]
        rw [pktLookup_sThK π hb (by omega), hn]; simp [pktNodeEffK]
      cases hf
  | thEmptyL k =>
      refine ⟨pktStepThEmptyL (.var 10), by simp, ?_⟩
      have hth : PKTFormula.th (k + 1) [] ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inl (by simp [hs, PKTStep.sequent]))
      have hb := pktFindIdx_lt hth
      have hn := pktNodeAt_eq_of_findIdx π hth
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepThEmptyL]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.th (k + 1) []) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF]; exact hb), ?_⟩
      have hF1 : updateEnv ρ0 20 (pktFindIdx (.th (k + 1) []) (pktRefNodes π)) vF = (pktRefNodes π).length := by
        refine pktEnv_ne (hF) ?_; decide
      have hSm1_1 : updateEnv ρ0 20 (pktFindIdx (.th (k + 1) []) (pktRefNodes π)) vSm1 =
          pktMaxFanIn (pktRefNodes π) + 1 := by
        refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : updateEnv ρ0 20 (pktFindIdx (.th (k + 1) []) (pktRefNodes π)) 10 = t := by
        refine pktEnv_ne (h10) ?_; decide
      have h20_1 : updateEnv ρ0 20 (pktFindIdx (.th (k + 1) []) (pktRefNodes π)) 20 =
          pktFindIdx (.th (k + 1) []) (pktRefNodes π) :=
        updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF1, h10_1, h20_1]
        rw [pktLookup_sL π ht hb, hn]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_1, (pktLookup_sKind π hb).2.2.2.1, hn]; rfl
      rcases List.mem_cons.mp hf with rfl | hf
      · try rw [satSigmaB0_neg]
        rw [satSigmaB0_mem]; simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen]
        rw [h20_1, (pktLookup_sKind π hb).2.2.2.2.2.2, hn]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_neg, satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, hSm1_1, h20_1]
        rw [pktLookup_sChAct π hb (by omega), hn]; simp [pktNodeChildren]
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, hSm1_1, h20_1]
        rw [pktLookup_sThK π hb (by omega), hn]; simp [pktNodeEffK]
      cases hf
  | thConsL i j k φ fs Γ Δ =>
      refine ⟨pktStepThConsL (.var 10), by simp, ?_⟩
      rw [hs] at hv; dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv.1)
      obtain ⟨hjl, hSj⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv.2)
      have h1 : PKTFormula.th (k + 1) (φ :: fs) ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inl (by simp [hs, PKTStep.sequent]))
      have h2 : PKTFormula.th k fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π (k := i) (by omega) (Or.inl (by rw [hSi]; simp))
      have h3 : PKTFormula.th (k + 1) fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π (k := j) (by omega) (Or.inl (by rw [hSj]; simp))
      have hφ : φ ∈ (pktRefNodes π) :=
        (pktRefNodes_closed_props π h1).2.1 _ (by dsimp only [pktNodeChildren]; exact List.mem_cons_self)
      have hb1 := pktFindIdx_lt h1; have hb2 := pktFindIdx_lt h2
      have hb3 := pktFindIdx_lt h3; have hbφ := pktFindIdx_lt hφ
      have hn1 := pktNodeAt_eq_of_findIdx π h1
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepThConsL]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨i, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10]; exact hil), ?_⟩
      set ρ1 := updateEnv ρ0 11 i
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h11_1 : ρ1 11 = i := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨j, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10_1]; exact hjl), ?_⟩
      set ρ2 := updateEnv ρ1 12 j
      have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
      have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
      have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
      have h11_2 : ρ2 11 = i := by refine pktEnv_ne (h11_1) ?_; decide
      have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF2]; exact hb1), ?_⟩
      set ρ3 := updateEnv ρ2 21 (pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π))
      have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
      have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_2) ?_; decide
      have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
      have h11_3 : ρ3 11 = i := by refine pktEnv_ne (h11_2) ?_; decide
      have h12_3 : ρ3 12 = j := by refine pktEnv_ne (h12_2) ?_; decide
      have h21_3 : ρ3 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.th k fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF3]; exact hb2), ?_⟩
      set ρ4 := updateEnv ρ3 22 (pktFindIdx (.th k fs) (pktRefNodes π))
      have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
      have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_3) ?_; decide
      have h10_4 : ρ4 10 = t := by refine pktEnv_ne (h10_3) ?_; decide
      have h11_4 : ρ4 11 = i := by refine pktEnv_ne (h11_3) ?_; decide
      have h12_4 : ρ4 12 = j := by refine pktEnv_ne (h12_3) ?_; decide
      have h21_4 : ρ4 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
        refine pktEnv_ne (h21_3) ?_; decide
      have h22_4 : ρ4 22 = pktFindIdx (.th k fs) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.th (k + 1) fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF4]; exact hb3), ?_⟩
      set ρ5 := updateEnv ρ4 23 (pktFindIdx (.th (k + 1) fs) (pktRefNodes π))
      have hF5 : ρ5 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF4) ?_; decide
      have hSm1_5 : ρ5 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_4) ?_; decide
      have h10_5 : ρ5 10 = t := by refine pktEnv_ne (h10_4) ?_; decide
      have h11_5 : ρ5 11 = i := by refine pktEnv_ne (h11_4) ?_; decide
      have h12_5 : ρ5 12 = j := by refine pktEnv_ne (h12_4) ?_; decide
      have h21_5 : ρ5 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
        refine pktEnv_ne (h21_4) ?_; decide
      have h22_5 : ρ5 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by refine pktEnv_ne (h22_4) ?_; decide
      have h23_5 : ρ5 23 = pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx φ (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF5]; exact hbφ), ?_⟩
      set ρ6 := updateEnv ρ5 29 (pktFindIdx φ (pktRefNodes π))
      have hF6 : ρ6 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF5) ?_; decide
      have hSm1_6 : ρ6 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_5) ?_; decide
      have h10_6 : ρ6 10 = t := by refine pktEnv_ne (h10_5) ?_; decide
      have h11_6 : ρ6 11 = i := by refine pktEnv_ne (h11_5) ?_; decide
      have h12_6 : ρ6 12 = j := by refine pktEnv_ne (h12_5) ?_; decide
      have h21_6 : ρ6 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
        refine pktEnv_ne (h21_5) ?_; decide
      have h22_6 : ρ6 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by refine pktEnv_ne (h22_5) ?_; decide
      have h23_6 : ρ6 23 = pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := by refine pktEnv_ne (h23_5) ?_; decide
      have h29_6 : ρ6 29 = pktFindIdx φ (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF6, h10_6, h21_6]
        rw [pktLookup_sL π ht hb1, hn1]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktThConsShape_ok π ρ6 k φ fs h1 h2 h3 hφ hF6 hSm1_6 h21_6 h22_6 h23_6 h29_6
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub2_ok π ρ6 false (by omega) ht (by decide) (by decide) (by decide) (by decide) hφ h2
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr (Or.inl rfl)
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl (List.mem_cons_of_mem _ hx''))
          hF6 h11_6 h10_6 h29_6 h22_6
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ6 true (by omega) ht (by decide) (by decide)
          (fun x hx => by unwrap_side hx; rw [hSi] at hx; rw [hs]; exact hx) hF6 h11_6 h10_6
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub1_ok π ρ6 false (by omega) ht (by decide) (by decide) (by decide) h3
          (fun x hx => by
            unwrap_side hx; rw [hSj] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr rfl
            exact Or.inl (List.mem_cons_of_mem _ hx'))
          hF6 h12_6 h10_6 h23_6
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ6 true (by omega) ht (by decide) (by decide)
          (fun x hx => by unwrap_side hx; rw [hSj] at hx; rw [hs]; exact hx) hF6 h12_6 h10_6
      cases hf
  | thConsR i j k φ fs Γ Δ =>
      refine ⟨pktStepThConsR (.var 10), by simp, ?_⟩
      rw [hs] at hv; dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      obtain ⟨hil, hSi⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv.1)
      obtain ⟨hjl, hSj⟩ := pktStepsValid_prev_at ht (of_decide_eq_true hv.2)
      have h1 : PKTFormula.th (k + 1) (φ :: fs) ∈ (pktRefNodes π) :=
        pktMem_step_nodes π ht (Or.inr (by simp [hs, PKTStep.sequent]))
      have h2 : PKTFormula.th k fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π (k := i) (by omega) (Or.inr (by rw [hSi]; simp))
      have h3 : PKTFormula.th (k + 1) fs ∈ (pktRefNodes π) :=
        pktMem_step_nodes π (k := j) (by omega) (Or.inr (by rw [hSj]; simp))
      have hφ : φ ∈ (pktRefNodes π) :=
        (pktRefNodes_closed_props π h1).2.1 _ (by dsimp only [pktNodeChildren]; exact List.mem_cons_self)
      have hb1 := pktFindIdx_lt h1; have hb2 := pktFindIdx_lt h2
      have hb3 := pktFindIdx_lt h3; have hbφ := pktFindIdx_lt hφ
      have hn1 := pktNodeAt_eq_of_findIdx π h1
      dsimp (config := { zeta := false, zetaDelta := false }) only [pktStepThConsR]
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨i, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10]; exact hil), ?_⟩
      set ρ1 := updateEnv ρ0 11 i
      have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
      have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
      have h10_1 : ρ1 10 = t := by refine pktEnv_ne (h10) ?_; decide
      have h11_1 : ρ1 11 = i := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨j, List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, h10_1]; exact hjl), ?_⟩
      set ρ2 := updateEnv ρ1 12 j
      have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
      have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
      have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
      have h11_2 : ρ2 11 = i := by refine pktEnv_ne (h11_1) ?_; decide
      have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF2]; exact hb1), ?_⟩
      set ρ3 := updateEnv ρ2 21 (pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π))
      have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
      have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_2) ?_; decide
      have h10_3 : ρ3 10 = t := by refine pktEnv_ne (h10_2) ?_; decide
      have h11_3 : ρ3 11 = i := by refine pktEnv_ne (h11_2) ?_; decide
      have h12_3 : ρ3 12 = j := by refine pktEnv_ne (h12_2) ?_; decide
      have h21_3 : ρ3 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.th k fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF3]; exact hb2), ?_⟩
      set ρ4 := updateEnv ρ3 22 (pktFindIdx (.th k fs) (pktRefNodes π))
      have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
      have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_3) ?_; decide
      have h10_4 : ρ4 10 = t := by refine pktEnv_ne (h10_3) ?_; decide
      have h11_4 : ρ4 11 = i := by refine pktEnv_ne (h11_3) ?_; decide
      have h12_4 : ρ4 12 = j := by refine pktEnv_ne (h12_3) ?_; decide
      have h21_4 : ρ4 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
        refine pktEnv_ne (h21_3) ?_; decide
      have h22_4 : ρ4 22 = pktFindIdx (.th k fs) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx (.th (k + 1) fs) (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF4]; exact hb3), ?_⟩
      set ρ5 := updateEnv ρ4 23 (pktFindIdx (.th (k + 1) fs) (pktRefNodes π))
      have hF5 : ρ5 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF4) ?_; decide
      have hSm1_5 : ρ5 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_4) ?_; decide
      have h10_5 : ρ5 10 = t := by refine pktEnv_ne (h10_4) ?_; decide
      have h11_5 : ρ5 11 = i := by refine pktEnv_ne (h11_4) ?_; decide
      have h12_5 : ρ5 12 = j := by refine pktEnv_ne (h12_4) ?_; decide
      have h21_5 : ρ5 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
        refine pktEnv_ne (h21_4) ?_; decide
      have h22_5 : ρ5 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by refine pktEnv_ne (h22_4) ?_; decide
      have h23_5 : ρ5 23 = pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx φ (pktRefNodes π), List.mem_range.mpr (by
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF5]; exact hbφ), ?_⟩
      set ρ6 := updateEnv ρ5 29 (pktFindIdx φ (pktRefNodes π))
      have hF6 : ρ6 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF5) ?_; decide
      have hSm1_6 : ρ6 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_5) ?_; decide
      have h10_6 : ρ6 10 = t := by refine pktEnv_ne (h10_5) ?_; decide
      have h11_6 : ρ6 11 = i := by refine pktEnv_ne (h11_5) ?_; decide
      have h12_6 : ρ6 12 = j := by refine pktEnv_ne (h12_5) ?_; decide
      have h21_6 : ρ6 21 = pktFindIdx (.th (k + 1) (φ :: fs)) (pktRefNodes π) := by
        refine pktEnv_ne (h21_5) ?_; decide
      have h22_6 : ρ6 22 = pktFindIdx (.th k fs) (pktRefNodes π) := by refine pktEnv_ne (h22_5) ?_; decide
      have h23_6 : ρ6 23 = pktFindIdx (.th (k + 1) fs) (pktRefNodes π) := by refine pktEnv_ne (h23_5) ?_; decide
      have h29_6 : ρ6 29 = pktFindIdx φ (pktRefNodes π) := updateEnv_same _ _ _
      rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [satSigmaB0_mem2D]; simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF6, h10_6, h21_6]
        rw [pktLookup_sR π ht hb1, hn1]; simp [hs, PKTStep.sequent]
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktThConsShape_ok π ρ6 k φ fs h1 h2 h3 hφ hF6 hSm1_6 h21_6 h22_6 h23_6 h29_6
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ6 false (by omega) ht (by decide) (by decide)
          (fun x hx => by unwrap_side hx; rw [hSi] at hx; rw [hs]; exact hx) hF6 h11_6 h10_6
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub1_ok π ρ6 true (by omega) ht (by decide) (by decide) (by decide) h2
          (fun x hx => by
            unwrap_side hx; rw [hSi] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr rfl
            exact Or.inl (List.mem_cons_of_mem _ hx'))
          hF6 h11_6 h10_6 h22_6
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub_ok π ρ6 false (by omega) ht (by decide) (by decide)
          (fun x hx => by unwrap_side hx; rw [hSj] at hx; rw [hs]; exact hx) hF6 h12_6 h10_6
      rcases List.mem_cons.mp hf with rfl | hf
      · exact pktSub2_ok π ρ6 true (by omega) ht (by decide) (by decide) (by decide) (by decide) hφ h3
          (fun x hx => by
            unwrap_side hx; rw [hSj] at hx; rw [hs]
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr (Or.inl rfl)
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl (List.mem_cons_of_mem _ hx''))
          hF6 h12_6 h10_6 h29_6 h23_6
      cases hf


end PNP.VTC0PKTReflection
