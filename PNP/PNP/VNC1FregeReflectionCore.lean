/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0PKTReflectionFinal
import PNP.VNC1ToFregeTranslation

/-!
# Cook–Nguyen Chapter X §3: `VNC¹ ⊢ RFN(NC¹-Frege)` & `VNC¹ ⊢ RFN(Frege)`

This module formalizes the two-sorted bounded-arithmetic reflection principle for logarithmic-depth
(`NC¹`-Frege) and unrestricted propositional Frege proofs inside `VNC¹ = V⁰ + BFV`
(`SecondOrderProof .vnc1`):

1. **Balanced Binary-Heap Encoding & `BFVSpec` (`Section 1`):**
   - Encodes every line `0 ≤ t < vM` of a `DAGFregeProof (.neg (cnfToBalBForm cnf))` into a
     complete binary heap `1 ≤ m < 2 * vA` (representing `.imp φ ψ` via `OR(NEG(φ), ψ)` at `(2m,
     2m+1)` with `φ` at `4m` and `ψ` at `2m+1`, and padding atoms down left-child `COPY` chains to
     leaves `vA ≤ m < 2 * vA`), sharing `sAlpha`, `sCPos`, `sCNeg`, and `pktSatCNF` with
     `PNP.VTC0PKTReflection`.
   - Defines `nc1BFVSpec : BFVSpec` evaluating all `vM` proof lines simultaneously in parallel.
2. **Constructive Encoding & Polynomial Adequacy (`Section 2`):**
   - Constructs `nc1EncodeRho` / `nc1EncodeSigma` and proves `nc1Code_adequate` for both
     `logDepthFregeCNFSystem` (`NC¹`-Frege) and unrestricted `dagFregeCNFSystem` /
     `treeFregeCNFSystem` (via `logDepthFrege_p_simulates_frege`).
3. **Internal `VNC¹` Reflection Proof (`Section 3`):**
   - Instantiates `bfvAx` once at `sBFV := 40`, proves `BFV` atomic/gate/iso propagation via
     `Σ^B_0`-IND, verifies all 13 `FregeAxiom` schemas and Modus Ponens across `0 ≤ t < vM`, and
     contradicts `pktSatCNF` via balanced CNF descent (`vnc1_proves_nc1_frege_reflection` and
     `vnc1_proves_frege_reflection`).
-/

namespace PNP.VNC1FregeReflection

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.VTC0PKTReflection
open PNP.VNC1ToFregeTranslation
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)

/-! ## Section 1: Variables, Syntactic Code Validity (`nc1ValidCode`), & `nc1BFVSpec` -/

/-- Numeric variable `0`: propositional variable count `n` (matches `VTC0PKTReflection.vN`). -/
def nvN : Nat := 0
/-- Numeric variable `1`: CNF clause count `cnf.length` (matches `VTC0PKTReflection.vC`). -/
def nvC : Nat := 1
/-- Numeric variable `2`: balanced heap leaf offset `a ≥ 64` (`1 ≤ m < 2 * a`). -/
def nvA : Nat := 2
/-- Numeric variable `3`: Frege proof line count `M = π.steps.length ≥ 1`. -/
def nvM : Nat := 3

/-- Doubled heap threshold `2 * vA`. -/
def nc1TwoA : NumTerm := .add (.var nvA) (.var nvA)

/-- Node-step grid size `(2 * vA) * vM`. -/
def nc1GridLen : NumTerm := .mul nc1TwoA (.var nvM)

/-- String variable `3`: constant `⊤` heap node tags. -/
def nsTop : Nat := 3
/-- String variable `4`: constant `⊥` heap node tags. -/
def nsBot : Nat := 4
/-- String variable `5`: propositional variable heap node tags. -/
def nsVar : Nat := 5
/-- String variable `6`: negation heap node tags. -/
def nsNeg : Nat := 6
/-- String variable `7`: conjunction heap node tags. -/
def nsAnd : Nat := 7
/-- String variable `8`: disjunction heap node tags. -/
def nsOr : Nat := 8
/-- String variable `9`: variable-index table `(m, t, v)` for `nsVar` nodes. -/
def nsVarLit : Nat := 9
/-- String variable `10`: rule tag for `FregeAxiom.axK`. -/
def nsAxK : Nat := 10
/-- String variable `11`: rule tag for `FregeAxiom.axS`. -/
def nsAxS : Nat := 11
/-- String variable `12`: rule tag for `FregeAxiom.axTop`. -/
def nsAxTop : Nat := 12
/-- String variable `13`: rule tag for `FregeAxiom.axBotE`. -/
def nsAxBotE : Nat := 13
/-- String variable `14`: rule tag for `FregeAxiom.axNegI`. -/
def nsAxNegI : Nat := 14
/-- String variable `15`: rule tag for `FregeAxiom.axNegE`. -/
def nsAxNegE : Nat := 15
/-- String variable `16`: rule tag for `FregeAxiom.axDNE`. -/
def nsAxDNE : Nat := 16
/-- String variable `17`: rule tag for `FregeAxiom.axAndI`. -/
def nsAxAndI : Nat := 17
/-- String variable `18`: rule tag for `FregeAxiom.axAndEL`. -/
def nsAxAndEL : Nat := 18
/-- String variable `19`: rule tag for `FregeAxiom.axAndER`. -/
def nsAxAndER : Nat := 19
/-- String variable `20`: rule tag for `FregeAxiom.axOrIL`. -/
def nsAxOrIL : Nat := 20
/-- String variable `21`: rule tag for `FregeAxiom.axOrIR`. -/
def nsAxOrIR : Nat := 21
/-- String variable `22`: rule tag for `FregeAxiom.axOrE`. -/
def nsAxOrE : Nat := 22
/-- String variable `23`: rule tag for Modus Ponens (`DAGStep.mp`). -/
def nsMP : Nat := 23
/-- String variable `24`: MP implication premise pointer `(t, i)`. -/
def nsMPL : Nat := 24
/-- String variable `25`: MP antecedent premise pointer `(t, j)`. -/
def nsMPR : Nat := 25
/-- String variables `26..29`: four subtree-isomorphism witness slots `(t, u, v)`. -/
def nsIso (slot : Nat) : Nat := 26 + slot
/-- String variable `31`: marks nodes inside the outer `balAnd` spine of `cnfToBalBForm cnf`. -/
def nsInCnfAnd : Nat := 31
/-- String variable `32`: marks the unique root `(i, m)` of clause `i` inside `cnfToBalBForm cnf`. -/
def nsClauseRoot : Nat := 32
/-- String variable `33`: marks nodes `(i, m)` inside clause `i`'s `balOr` subtree. -/
def nsInClause : Nat := 33
/-- Fresh `BFV` evaluation string variable `40` (`hasStrVar = false` in input code). -/
def sBFV : Nat := 40

/-- Two-sorted length context `nc1LenCtx` for all encoded Frege proof tables. -/
def nc1LenCtx : List (Nat × NumTerm) :=
  [ (sAlpha, .var nvN)
  , (sCPos, .mul (.var nvC) (.var nvN))
  , (sCNeg, .mul (.var nvC) (.var nvN))
  , (nsTop, nc1GridLen)
  , (nsBot, nc1GridLen)
  , (nsVar, nc1GridLen)
  , (nsNeg, nc1GridLen)
  , (nsAnd, nc1GridLen)
  , (nsOr, nc1GridLen)
  , (nsVarLit, .mul nc1GridLen (.var nvN))
  , (nsAxK, .var nvM)
  , (nsAxS, .var nvM)
  , (nsAxTop, .var nvM)
  , (nsAxBotE, .var nvM)
  , (nsAxNegI, .var nvM)
  , (nsAxNegE, .var nvM)
  , (nsAxDNE, .var nvM)
  , (nsAxAndI, .var nvM)
  , (nsAxAndEL, .var nvM)
  , (nsAxAndER, .var nvM)
  , (nsAxOrIL, .var nvM)
  , (nsAxOrIR, .var nvM)
  , (nsAxOrE, .var nvM)
  , (nsMP, .var nvM)
  , (nsMPL, .mul (.var nvM) (.var nvM))
  , (nsMPR, .mul (.var nvM) (.var nvM))
  , (nsIso 0, .mul (.var nvM) (.mul nc1TwoA nc1TwoA))
  , (nsIso 1, .mul (.var nvM) (.mul nc1TwoA nc1TwoA))
  , (nsIso 2, .mul (.var nvM) (.mul nc1TwoA nc1TwoA))
  , (nsIso 3, .mul (.var nvM) (.mul nc1TwoA nc1TwoA))
  , (nsInCnfAnd, nc1TwoA)
  , (nsClauseRoot, .mul (.var nvC) nc1TwoA)
  , (nsInClause, .mul (.var nvC) nc1TwoA) ]

/-- 2D bit lookup `(m * nvM + t)` into a node-tag string `X`. -/
def nc1At (t m : NumTerm) (X : Nat) : SigmaB0Form :=
  mem2D X (.var nvM) m t

/-- List of all 6 node-tag string variables. -/
def nc1NodeTags : List Nat := [nsTop, nsBot, nsVar, nsNeg, nsAnd, nsOr]

/-- List of all 14 step-rule tag string variables. -/
def nc1RuleTags : List Nat :=
  [ nsAxK, nsAxS, nsAxTop, nsAxBotE, nsAxNegI, nsAxNegE, nsAxDNE
  , nsAxAndI, nsAxAndEL, nsAxAndER, nsAxOrIL, nsAxOrIR, nsAxOrE, nsMP ]

/-- Unordered pairs of distinct elements from a list. -/
def nc1DistinctPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ nc1DistinctPairs xs

/-- Disjunction stating node `(t, m)` carries an atomic tag (`Top`, `Bot`, or `Var`). -/
def nc1IsAtom (t m : NumTerm) : SigmaB0Form :=
  orListForm [nc1At t m nsTop, nc1At t m nsBot, nc1At t m nsVar]

/-- Asserts node `(t, m)` encodes `imp (4*m) (2*m + 1)` with `4 * m < 2 * vA`. -/
def nc1IsImp (t m : NumTerm) : SigmaB0Form :=
  andListForm
    [ .lt (.mul m (numConst 4)) nc1TwoA
    , nc1At t m nsOr
    , nc1At t (.add m m) nsNeg ]

/-- Internal subtree isomorphism verification condition on `nsIso slot` at step `t`, relating
subtree `(t₁, r₁)` to subtree `(t₂, r₂)`. -/
def nc1IsoCheck (slot : Nat) (t t₁ r₁ t₂ r₂ : NumTerm) : SigmaB0Form :=
  let u := 14; let v := 15; let x := 19
  let isoAt (a b : NumTerm) : SigmaB0Form := mem3D (nsIso slot) nc1TwoA nc1TwoA t a b
  let varMatch : SigmaB0Form :=
    andListForm
      [ nc1At t₁ (.var u) nsVar
      , nc1At t₂ (.var v) nsVar
      , .bAll x (.var nvN)
          (.iff (mem3D nsVarLit (.var nvM) (.var nvN) (.var u) t₁ (.var x))
            (mem3D nsVarLit (.var nvM) (.var nvN) (.var v) t₂ (.var x))) ]
  let twoU := .add (.var u) (.var u)
  let twoV := .add (.var v) (.var v)
  let oneSub : SigmaB0Form :=
    andListForm
      [ nc1At t₁ (.var u) nsNeg, nc1At t₂ (.var v) nsNeg
      , .lt (.var u) (.var nvA), .lt (.var v) (.var nvA)
      , isoAt twoU twoV ]
  let twoSub (tag : Nat) : SigmaB0Form :=
    andListForm
      [ nc1At t₁ (.var u) tag, nc1At t₂ (.var v) tag
      , .lt (.var u) (.var nvA), .lt (.var v) (.var nvA)
      , isoAt twoU twoV, isoAt (.add twoU .one) (.add twoV .one) ]
  .and (isoAt r₁ r₂)
    (.bAll u nc1TwoA (.bAll v nc1TwoA
      (.imp (isoAt (.var u) (.var v))
        (andListForm
          [ .lt .zero (.var u), .lt .zero (.var v)
          , orListForm
              [ .and (nc1At t₁ (.var u) nsTop) (nc1At t₂ (.var v) nsTop)
              , .and (nc1At t₁ (.var u) nsBot) (nc1At t₂ (.var v) nsBot)
              , varMatch
              , oneSub
              , twoSub nsAnd
              , twoSub nsOr ] ]))))

/-- Per-axiom shape and subtree-isomorphism constraints for step `t`. -/
def nc1StepRuleCond (t : NumTerm) : SigmaB0Form :=
  let i := 16; let j := 17
  let c (n : Nat) := numConst n
  andListForm
    [ .imp (.mem t nsAxK) (andListForm
        [ nc1IsImp t .one, nc1IsImp t (c 3)
        , nc1IsoCheck 0 t t (c 4) t (c 7) ])
    , .imp (.mem t nsAxS) (andListForm
        [ nc1IsImp t .one, nc1IsImp t (c 4), nc1IsImp t (c 9)
        , nc1IsImp t (c 3), nc1IsImp t (c 12), nc1IsImp t (c 7)
        , nc1IsoCheck 0 t t (c 16) t (c 48)
        , nc1IsoCheck 1 t t (c 48) t (c 28)
        , nc1IsoCheck 2 t t (c 36) t (c 25)
        , nc1IsoCheck 3 t t (c 19) t (c 15) ])
    , .imp (.mem t nsAxTop) (nc1At t .one nsTop)
    , .imp (.mem t nsAxBotE) (andListForm [nc1IsImp t .one, nc1At t (c 4) nsBot])
    , .imp (.mem t nsAxNegI) (andListForm
        [ nc1IsImp t .one, nc1IsImp t (c 4), nc1At t (c 9) nsBot
        , nc1At t (c 3) nsNeg, nc1IsoCheck 0 t t (c 16) t (c 6) ])
    , .imp (.mem t nsAxNegE) (andListForm
        [ nc1IsImp t .one, nc1At t (c 4) nsNeg
        , nc1IsImp t (c 3), nc1At t (c 7) nsBot
        , nc1IsoCheck 0 t t (c 8) t (c 12) ])
    , .imp (.mem t nsAxDNE) (andListForm
        [ nc1IsImp t .one, nc1At t (c 4) nsNeg, nc1At t (c 8) nsNeg
        , nc1IsoCheck 0 t t (c 16) t (c 3) ])
    , .imp (.mem t nsAxAndI) (andListForm
        [ nc1IsImp t .one, nc1IsImp t (c 3), nc1At t (c 7) nsAnd
        , nc1IsoCheck 0 t t (c 4) t (c 14)
        , nc1IsoCheck 1 t t (c 12) t (c 15) ])
    , .imp (.mem t nsAxAndEL) (andListForm
        [ nc1IsImp t .one, nc1At t (c 4) nsAnd
        , nc1IsoCheck 0 t t (c 8) t (c 3) ])
    , .imp (.mem t nsAxAndER) (andListForm
        [ nc1IsImp t .one, nc1At t (c 4) nsAnd
        , nc1IsoCheck 0 t t (c 9) t (c 3) ])
    , .imp (.mem t nsAxOrIL) (andListForm
        [ nc1IsImp t .one, nc1At t (c 3) nsOr
        , nc1IsoCheck 0 t t (c 4) t (c 6) ])
    , .imp (.mem t nsAxOrIR) (andListForm
        [ nc1IsImp t .one, nc1At t (c 3) nsOr
        , nc1IsoCheck 0 t t (c 4) t (c 7) ])
    , .imp (.mem t nsAxOrE) (andListForm
        [ nc1IsImp t .one, nc1IsImp t (c 4), nc1IsImp t (c 3)
        , nc1IsImp t (c 12), nc1IsImp t (c 7), nc1At t (c 28) nsOr
        , nc1IsoCheck 0 t t (c 16) t (c 56)
        , nc1IsoCheck 1 t t (c 48) t (c 57)
        , nc1IsoCheck 2 t t (c 9) t (c 25)
        , nc1IsoCheck 3 t t (c 25) t (c 15) ])
    , .imp (.mem t nsMP) (.bEx i t (.bEx j t (andListForm
        [ mem2D nsMPL (.var nvM) t (.var i)
        , mem2D nsMPR (.var nvM) t (.var j)
        , nc1IsImp (.var i) .one
        , nc1IsoCheck 0 t (.var i) (c 4) (.var j) .one
        , nc1IsoCheck 1 t (.var i) (c 3) t .one ]))) ]

/-- Full `Σ^B_0` syntactic validity predicate `nc1ValidCode` for an `NC¹`-Frege proof code
(`sAlpha`-free). -/
def nc1ValidCode : SigmaB0Form :=
  let t := 10; let m := 11; let i := 12; let v := 19; let p := 13; let m2 := 18
  andListForm
    [ .le (numConst 64) (.var nvA)
    , .lt .zero (.var nvM)
    -- Every node `(t, m)` with `1 ≤ m < 2 * vA` has a unique tag; leaves are atomic; atoms propagate left
    , .bAll t (.var nvM) (.bAll m nc1TwoA (.imp (.lt .zero (.var m)) (andListForm
        [ orListForm (nc1NodeTags.map fun X => nc1At (.var t) (.var m) X)
        , andListForm ((nc1DistinctPairs nc1NodeTags).map fun q =>
            .neg (.and (nc1At (.var t) (.var m) q.1) (nc1At (.var t) (.var m) q.2)))
        , .imp (.le (.var nvA) (.var m)) (nc1IsAtom (.var t) (.var m))
        , .imp (.lt (.var m) (.var nvA)) (andListForm
            [ .imp (nc1At (.var t) (.var m) nsTop) (nc1At (.var t) (.add (.var m) (.var m)) nsTop)
            , .imp (nc1At (.var t) (.var m) nsBot) (nc1At (.var t) (.add (.var m) (.var m)) nsBot)
            , .imp (nc1At (.var t) (.var m) nsVar) (andListForm
                [ nc1At (.var t) (.add (.var m) (.var m)) nsVar
                , .bEx v (.var nvN) (mem3D nsVarLit (.var nvM) (.var nvN) (.var m) (.var t) (.var v))
                , .bAll v (.var nvN)
                    (.iff (mem3D nsVarLit (.var nvM) (.var nvN) (.var m) (.var t) (.var v))
                      (mem3D nsVarLit (.var nvM) (.var nvN) (.add (.var m) (.var m)) (.var t) (.var v))) ]) ])
        , .bAll v (.var nvN) (.bAll m2 (.var nvN)
            (.imp (.and (mem3D nsVarLit (.var nvM) (.var nvN) (.var m) (.var t) (.var v))
                    (mem3D nsVarLit (.var nvM) (.var nvN) (.var m) (.var t) (.var m2)))
              (.eq (.var v) (.var m2)))) ])))
    -- Every step `t < vM` satisfies a valid rule tag and rule condition
    , .bAll t (.var nvM) (andListForm
        [ orListForm (nc1RuleTags.map fun R => .mem (.var t) R)
        , nc1StepRuleCond (.var t) ])
    -- Final step `t + 1 = vM` derives `¬ cnfToBalBForm cnf`, matching `nsInCnfAnd`/`nsClauseRoot`/`nsInClause`
    , .bAll t (.var nvM) (.imp (.eq (.add (.var t) .one) (.var nvM)) (andListForm
        [ nc1At (.var t) .one nsNeg
        , .mem (numConst 2) nsInCnfAnd
        , .bAll m nc1TwoA (.imp (.and (.lt .zero (.var m)) (.mem (.var m) nsInCnfAnd)) (orListForm
            [ andListForm
                [ .lt (.var m) (.var nvA), nc1At (.var t) (.var m) nsAnd
                , .mem (.add (.var m) (.var m)) nsInCnfAnd
                , .mem (.add (.add (.var m) (.var m)) .one) nsInCnfAnd ]
            , nc1At (.var t) (.var m) nsTop
            , .bEx i (.var nvC) (mem2D nsClauseRoot nc1TwoA (.var i) (.var m)) ]))
        , .bAll i (.var nvC) (andListForm
            [ .bEx m nc1TwoA (.and (.lt .zero (.var m)) (mem2D nsClauseRoot nc1TwoA (.var i) (.var m)))
            , .bAll m nc1TwoA (.bAll m2 nc1TwoA
                (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var i) (.var m))
                        (mem2D nsClauseRoot nc1TwoA (.var i) (.var m2)))
                  (.eq (.var m) (.var m2))))
            , .bAll m nc1TwoA (.imp (.lt .zero (.var m)) (andListForm
                [ .imp (mem2D nsClauseRoot nc1TwoA (.var i) (.var m))
                    (mem2D nsInClause nc1TwoA (.var i) (.var m))
                , .imp (.and (mem2D nsInClause nc1TwoA (.var i) (.var m))
                        (.neg (mem2D nsClauseRoot nc1TwoA (.var i) (.var m))))
                    (.and (.le (numConst 2) (.var m))
                      (.bEx p (.var m)
                        (.and (.or (.eq (.var m) (.add (.var p) (.var p)))
                                (.eq (.var m) (.add (.add (.var p) (.var p)) .one)))
                          (andListForm
                            [ .lt (.var p) (.var nvA)
                            , mem2D nsInClause nc1TwoA (.var i) (.var p)
                            , nc1At (.var t) (.var p) nsOr ])))) ]))
            , .bAll v (.var nvN) (andListForm
                [ .imp (mem2D sCPos (.var nvN) (.var i) (.var v))
                    (.bEx m nc1TwoA (andListForm
                      [ .lt .zero (.var m)
                      , mem2D nsInClause nc1TwoA (.var i) (.var m)
                      , nc1At (.var t) (.var m) nsVar
                      , mem3D nsVarLit (.var nvM) (.var nvN) (.var m) (.var t) (.var v) ]))
                , .imp (mem2D sCNeg (.var nvN) (.var i) (.var v))
                    (.bEx m nc1TwoA (andListForm
                      [ .lt .zero (.var m), .lt (.var m) (.var nvA)
                      , mem2D nsInClause nc1TwoA (.var i) (.var m)
                      , nc1At (.var t) (.var m) nsNeg
                      , nc1At (.var t) (.add (.var m) (.var m)) nsVar
                      , mem3D nsVarLit (.var nvM) (.var nvN)
                          (.add (.var m) (.var m)) (.var t) (.var v) ])) ]) ]) ])) ]

/-- Syntactic independence: `sAlpha = 0` does not occur anywhere in `nc1ValidCode`. -/
theorem nc1ValidCode_hasStrVar_alpha : nc1ValidCode.hasStrVar sAlpha = false := by
  decide

/-- Syntactic independence: `sBFV = 40` does not occur anywhere in `nc1LenCtx`, `nc1ValidCode`, or
`pktSatCNF`. -/
theorem nc1_sBFV_fresh :
    (∀ p ∈ nc1LenCtx, p.1 ≠ sBFV ∧ p.2.hasStrVar sBFV = false) ∧
    nc1ValidCode.hasStrVar sBFV = false ∧
    pktSatCNF.hasStrVar sBFV = false := by
  decide

/-- Leaf evaluation predicate of `nc1BFVSpec` at `(m, t)` under assignment `sAlpha`. -/
def nc1AtomVal (t m : NumTerm) : SigmaB0Form :=
  .or (nc1At t m nsTop)
    (.and (nc1At t m nsVar)
      (.bEx 19 (.var nvN)
        (.and (mem3D nsVarLit (.var nvM) (.var nvN) m t (.var 19)) (.mem (.var 19) sAlpha))))

/-- `BFVSpec` evaluating all `vM` heap-encoded Frege lines simultaneously inside `VNC¹`. -/
def nc1BFVSpec : BFVSpec where
  mVar := 4
  jVar := 5
  dVar := 6
  vars_distinct := by decide
  aTerm := .var nvA
  wTerm := .var nvM
  aTerm_fresh := by decide
  wTerm_fresh := by decide
  leaf := nc1AtomVal (.var 5) (.var 4)
  g0 := nc1At (.var 5) (.var 4) nsOr
  g1 := orListForm
    [ nc1At (.var 5) (.var 4) nsNeg
    , nc1At (.var 5) (.var 4) nsTop
    , nc1At (.var 5) (.var 4) nsVar
    , nc1At (.var 5) (.var 4) nsBot ]
  g2 := orListForm
    [ nc1At (.var 5) (.var 4) nsTop
    , nc1At (.var 5) (.var 4) nsVar
    , nc1At (.var 5) (.var 4) nsBot ]
  sel := fun r =>
    match r.val with
    | 0 => .eq (.var 6) (.var 5)
    | 1 => .eq (.var 6) (.add (.var nvM) (.var 5))
    | _ => .const false
  sel_arith := by intro r; fin_cases r <;> rfl

/-- Syntactic independence of `sBFV = 40` from `nc1BFVSpec`. -/
theorem nc1BFVSpec_hasStrVar_sBFV : nc1BFVSpec.hasStrVar sBFV = false := by
  decide

/-! ## Section 2: Constructive Balanced-Heap Encoding & Adequacy (`nc1Code_adequate`) -/

/-- Node tag stored at each cell `(t, m)` of a balanced binary-heap representation of `BForm`. -/
inductive HeapTag where
  | top
  | bot
  | var (v : Nat)
  | neg
  | and
  | or
  deriving DecidableEq, Repr

/-- Decides whether `m` lies strictly along the left-child chain `r, 2*r, 4*r, ...` (`r ≥ 1`). -/
def isPow2Child (r m : Nat) : Bool :=
  if r == 0 || m < r then false
  else if r == m then true
  else if m % 2 == 0 then isPow2Child r (m / 2)
  else false
termination_by m
decreasing_by
  have hm0 : 0 < m := by
    have : ¬ (r == 0 || m < r) := by assumption
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at this
    omega
  exact Nat.div_lt_self hm0 (by decide)

/-- Decides whether heap address `m` lies inside the binary subtree rooted at `r ≥ 1`. -/
def heapIsDesc (r m : Nat) : Bool :=
  if r == 0 || m < r then false
  else if m == r then true
  else heapIsDesc r (m / 2)
termination_by m
decreasing_by
  have hm0 : 0 < m := by
    have : ¬ (r == 0 || m < r) := by assumption
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at this
    omega
  exact Nat.div_lt_self hm0 (by decide)

private theorem heapIsDesc_pos_left {r m : Nat} (h : heapIsDesc r m = true) : 0 < r ∧ r ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rw [heapIsDesc.eq_def] at h
      by_cases h0 : r == 0 || m < r
      · simp [h0] at h
      · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at h0
        exact ⟨Nat.pos_of_ne_zero h0.1, h0.2⟩

private theorem isPow2Child_imp_heapIsDesc {r m : Nat} (h : isPow2Child r m = true) :
    heapIsDesc r m = true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rw [isPow2Child.eq_def] at h; rw [heapIsDesc.eq_def]
      by_cases h0 : r == 0 || m < r
      · simp [h0] at h
      · have hmpos : 0 < m := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at h0; omega
        simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hrm : r = m
        · subst hrm; simp
        · have h1 : (r == m) = false := beq_false_of_ne hrm
          have h2 : (m == r) = false := beq_false_of_ne (Ne.symm hrm)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hev : m % 2 = 0
          · have h3 : (m % 2 == 0) = true := beq_iff_eq.mpr hev
            simp only [h3, ↓reduceIte] at h
            exact ih (m / 2) (Nat.div_lt_self hmpos (by decide)) h
          · have h3 : (m % 2 == 0) = false := beq_false_of_ne hev
            simp [h3] at h

private theorem heapIsDesc_trans {r s m : Nat} (hrs : heapIsDesc r s = true) (hsm : heapIsDesc s m = true) :
    heapIsDesc r m = true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      have hspos := heapIsDesc_pos_left hrs
      have hmpos := heapIsDesc_pos_left hsm
      rw [heapIsDesc.eq_def] at hsm
      by_cases h0 : s == 0 || m < s
      · simp [h0] at hsm
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hsm
        by_cases hms : m = s
        · subst hms; exact hrs
        · have h1 : (m == s) = false := beq_false_of_ne hms
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hsm
          rw [heapIsDesc.eq_def]
          have h0r : (r == 0 || m < r) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt]
            exact ⟨Nat.ne_of_gt hspos.1, Nat.le_trans hspos.2 hmpos.2⟩
          have hmr : (m == r) = false := beq_false_of_ne (by omega)
          rw [h0r, hmr]
          exact ih (m / 2) (Nat.div_lt_self (by omega) (by decide)) hsm

private theorem heapIsDesc_disjoint_children {r m : Nat} (hr : 0 < r) :
    ¬ (heapIsDesc (2 * r) m = true ∧ heapIsDesc (2 * r + 1) m = true) := by
  intro ⟨h1, h2⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
      have hp1 := heapIsDesc_pos_left h1; have hp2 := heapIsDesc_pos_left h2
      rw [heapIsDesc.eq_def] at h1 h2
      have hb1 : (2 * r == 0 || m < 2 * r) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt]; omega
      have hb2 : (2 * r + 1 == 0 || m < 2 * r + 1) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt]; omega
      rw [hb1] at h1; rw [hb2] at h2
      have hne1 : (m == 2 * r) = false := beq_false_of_ne (by omega)
      rw [hne1] at h1
      by_cases hme2 : m = 2 * r + 1
      · subst hme2
        rw [show (2 * r + 1) / 2 = r by omega] at h1
        have := heapIsDesc_pos_left h1; omega
      · have hne2 : (m == 2 * r + 1) = false := beq_false_of_ne hme2
        simp only [hne2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact ih (m / 2) (Nat.div_lt_self (by omega) (by decide)) h1 h2

private theorem heapIsDesc_4_not_2_1 {r m : Nat} (hr : 0 < r) (h4 : heapIsDesc (4 * r) m = true) :
    m ≠ r ∧ m ≠ 2 * r ∧ heapIsDesc (2 * r + 1) m = false := by
  have hp4 := heapIsDesc_pos_left h4
  have h2 : heapIsDesc (2 * r) m = true := by
    refine heapIsDesc_trans ?_ h4
    rw [heapIsDesc.eq_def]
    have h0 : (2 * r == 0 || 4 * r < 2 * r) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt]; omega
    have hne : (4 * r == 2 * r) = false := beq_false_of_ne (by omega)
    rw [h0, hne, show 4 * r / 2 = 2 * r by omega]
    rw [heapIsDesc.eq_def]
    simp [show 2 * r ≠ 0 by omega]
  refine ⟨by omega, by omega, ?_⟩
  cases h21 : heapIsDesc (2 * r + 1) m
  · rfl
  · exact absurd ⟨h2, h21⟩ (heapIsDesc_disjoint_children hr)

private theorem isPow2Child_double {r m : Nat} (h : isPow2Child r m = true) :
    isPow2Child r (2 * m) = true := by
  have hd := heapIsDesc_pos_left (isPow2Child_imp_heapIsDesc h)
  rw [isPow2Child.eq_def]
  have h0 : (r == 0 || 2 * m < r) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt]; omega
  have hne : (r == 2 * m) = false := beq_false_of_ne (by omega)
  have hev : (2 * m % 2 == 0) = true := by simp
  rw [h0, hne, hev, show 2 * m / 2 = m by omega]; exact h

private theorem heapIsDesc_double_left {r m : Nat} (h : heapIsDesc r m = true) :
    heapIsDesc r (2 * m) = true :=
  heapIsDesc_trans h (by
    have hd := heapIsDesc_pos_left h
    rw [heapIsDesc.eq_def]
    simp [show ¬ (2 * m < m) by omega, show 2 * m / 2 = m by omega,
      show m ≠ 0 by omega, show heapIsDesc m m = true from by
        rw [heapIsDesc.eq_def]; simp [show m ≠ 0 by omega]])

private theorem heapIsDesc_double_right {r m : Nat} (h : heapIsDesc r m = true) :
    heapIsDesc r (2 * m + 1) = true :=
  heapIsDesc_trans h (by
    have hd := heapIsDesc_pos_left h
    rw [heapIsDesc.eq_def]
    simp [show ¬ (2 * m + 1 < m) by omega, show (2 * m + 1) / 2 = m by omega,
      show m ≠ 0 by omega, show heapIsDesc m m = true from by
        rw [heapIsDesc.eq_def]; simp [show m ≠ 0 by omega]])

private theorem isPow2Child_parent_or_eq {r m : Nat} (h : isPow2Child r m = true) :
    m = r ∨ (m % 2 = 0 ∧ isPow2Child r (m / 2) = true) := by
  rw [isPow2Child.eq_def] at h
  by_cases h0 : r == 0 || m < r
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hrm : r == m
    · exact Or.inl (beq_iff_eq.mp hrm).symm
    · simp only [hrm, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hev : m % 2 == 0
      · simp only [hev, ↓reduceIte] at h
        exact Or.inr ⟨beq_iff_eq.mp hev, h⟩
      · simp [hev] at h

/-- Recursive heap tag placement `bFormHeapTagOpt φ r m` placing formula `φ` at root `r`. -/
def bFormHeapTagOpt : BForm → Nat → Nat → Option HeapTag
  | .top, r, m => if isPow2Child r m then some .top else none
  | .bot, r, m => if isPow2Child r m then some .bot else none
  | .var v, r, m => if isPow2Child r m then some (.var v) else none
  | .neg ψ, r, m => if m == r then some .neg else bFormHeapTagOpt ψ (2 * r) m
  | .and ψ χ, r, m =>
      if m == r then some .and
      else match bFormHeapTagOpt ψ (2 * r) m with
        | some t => some t
        | none => bFormHeapTagOpt χ (2 * r + 1) m
  | .or ψ χ, r, m =>
      if m == r then some .or
      else match bFormHeapTagOpt ψ (2 * r) m with
        | some t => some t
        | none => bFormHeapTagOpt χ (2 * r + 1) m
  | .imp ψ χ, r, m =>
      if m == r then some .or
      else if m == 2 * r then some .neg
      else match bFormHeapTagOpt ψ (4 * r) m with
        | some t => some t
        | none => bFormHeapTagOpt χ (2 * r + 1) m

/-- Total node tag `(bFormHeapTagOpt φ r m).getD .bot` at heap position `m`. -/
def bFormHeapTag (φ : BForm) (r m : Nat) : HeapTag :=
  (bFormHeapTagOpt φ r m).getD .bot

private theorem bFormHeapTagOpt_self (φ : BForm) {r : Nat} (hr : 0 < r) :
    bFormHeapTagOpt φ r r = some (match φ with
      | .top => .top | .bot => .bot | .var v => .var v | .neg _ => .neg
      | .and _ _ => .and | .or _ _ => .or | .imp _ _ => .or) := by
  have hpow : isPow2Child r r = true := by
    rw [isPow2Child.eq_def]
    simp [Nat.ne_of_gt hr]
  cases φ <;> simp [bFormHeapTagOpt, hpow]

private theorem bFormHeapTagOpt_desc : ∀ (φ : BForm) {r m : Nat} {t : HeapTag},
    0 < r → bFormHeapTagOpt φ r m = some t → heapIsDesc r m = true
  | .top, _, _, _, _, h | .bot, _, _, _, _, h | .var _, _, _, _, _, h => by
      dsimp only [bFormHeapTagOpt] at h
      split_ifs at h with hp
      exact isPow2Child_imp_heapIsDesc hp
  | .neg ψ, r, m, t, hr, h => by
      dsimp only [bFormHeapTagOpt] at h
      by_cases hmr : m == r
      · rw [beq_iff_eq.mp hmr, heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]
      · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
        have ih := bFormHeapTagOpt_desc ψ (by omega) h
        exact heapIsDesc_trans (by
          rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr, show ¬ (2 * r < r) by omega,
            show 2 * r / 2 = r by omega, show heapIsDesc r r = true from by
              rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]]) ih
  | .and ψ χ, r, m, t, hr, h | .or ψ χ, r, m, t, hr, h => by
      dsimp only [bFormHeapTagOpt] at h
      by_cases hmr : m == r
      · rw [beq_iff_eq.mp hmr, heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]
      · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
        cases hL : bFormHeapTagOpt ψ (2 * r) m with
        | some t' =>
            have ih := bFormHeapTagOpt_desc ψ (by omega) hL
            exact heapIsDesc_trans (by
              rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr, show ¬ (2 * r < r) by omega,
                show 2 * r / 2 = r by omega, show heapIsDesc r r = true from by
                  rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]]) ih
        | none =>
            rw [hL] at h
            have ih := bFormHeapTagOpt_desc χ (by omega) h
            exact heapIsDesc_trans (by
              rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr, show ¬ (2 * r + 1 < r) by omega,
                show (2 * r + 1) / 2 = r by omega, show heapIsDesc r r = true from by
                  rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]]) ih
  | .imp ψ χ, r, m, t, hr, h => by
      dsimp only [bFormHeapTagOpt] at h
      by_cases hmr : m == r
      · rw [beq_iff_eq.mp hmr, heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]
      · by_cases hm2r : m == 2 * r
        · rw [beq_iff_eq.mp hm2r, heapIsDesc.eq_def]
          simp [Nat.ne_of_gt hr, show ¬ (2 * r < r) by omega, show 2 * r / 2 = r by omega,
            show heapIsDesc r r = true from by rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]]
        · simp only [hmr, hm2r, Bool.false_eq_true, ↓reduceIte] at h
          cases hL : bFormHeapTagOpt ψ (4 * r) m with
          | some t' =>
              have ih := bFormHeapTagOpt_desc ψ (by omega) hL
              have h4r : heapIsDesc r (4 * r) = true := by
                rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr, show ¬ (4 * r < r) by omega,
                  show 4 * r / 2 = 2 * r by omega]
                rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr, show ¬ (2 * r < r) by omega,
                  show 2 * r / 2 = r by omega]
                rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]
              exact heapIsDesc_trans h4r ih
          | none =>
              rw [hL] at h
              have ih := bFormHeapTagOpt_desc χ (by omega) h
              exact heapIsDesc_trans (by
                rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr, show ¬ (2 * r + 1 < r) by omega,
                  show (2 * r + 1) / 2 = r by omega, show heapIsDesc r r = true from by
                    rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]]) ih

private theorem bFormHeapTagOpt_sub_andL {ψ χ : BForm} {r m : Nat} (hr : 0 < r)
    (hm : heapIsDesc (2 * r) m = true) :
    bFormHeapTagOpt (.and ψ χ) r m = bFormHeapTagOpt ψ (2 * r) m := by
  have hp := heapIsDesc_pos_left hm
  have hne : (m == r) = false := by simp only [beq_eq_false_iff_ne]; omega
  dsimp only [bFormHeapTagOpt]; rw [hne]
  cases hL : bFormHeapTagOpt ψ (2 * r) m with
  | some _ => rfl
  | none =>
      cases hR : bFormHeapTagOpt χ (2 * r + 1) m with
      | none => rfl
      | some _ => exact absurd ⟨hm, bFormHeapTagOpt_desc χ (by omega) hR⟩ (heapIsDesc_disjoint_children hr)

private theorem bFormHeapTagOpt_sub_andR {ψ χ : BForm} {r m : Nat} (hr : 0 < r)
    (hm : heapIsDesc (2 * r + 1) m = true) :
    bFormHeapTagOpt (.and ψ χ) r m = bFormHeapTagOpt χ (2 * r + 1) m := by
  have hp := heapIsDesc_pos_left hm
  have hne : (m == r) = false := by simp only [beq_eq_false_iff_ne]; omega
  dsimp only [bFormHeapTagOpt]; rw [hne]
  cases hL : bFormHeapTagOpt ψ (2 * r) m with
  | none => rfl
  | some _ => exact absurd ⟨bFormHeapTagOpt_desc ψ (by omega) hL, hm⟩ (heapIsDesc_disjoint_children hr)

private theorem bFormHeapTagOpt_sub_orL {ψ χ : BForm} {r m : Nat} (hr : 0 < r)
    (hm : heapIsDesc (2 * r) m = true) :
    bFormHeapTagOpt (.or ψ χ) r m = bFormHeapTagOpt ψ (2 * r) m := by
  have hp := heapIsDesc_pos_left hm
  have hne : (m == r) = false := by simp only [beq_eq_false_iff_ne]; omega
  dsimp only [bFormHeapTagOpt]; rw [hne]
  cases hL : bFormHeapTagOpt ψ (2 * r) m with
  | some _ => rfl
  | none =>
      cases hR : bFormHeapTagOpt χ (2 * r + 1) m with
      | none => rfl
      | some _ => exact absurd ⟨hm, bFormHeapTagOpt_desc χ (by omega) hR⟩ (heapIsDesc_disjoint_children hr)

private theorem bFormHeapTagOpt_sub_orR {ψ χ : BForm} {r m : Nat} (hr : 0 < r)
    (hm : heapIsDesc (2 * r + 1) m = true) :
    bFormHeapTagOpt (.or ψ χ) r m = bFormHeapTagOpt χ (2 * r + 1) m := by
  have hp := heapIsDesc_pos_left hm
  have hne : (m == r) = false := by simp only [beq_eq_false_iff_ne]; omega
  dsimp only [bFormHeapTagOpt]; rw [hne]
  cases hL : bFormHeapTagOpt ψ (2 * r) m with
  | none => rfl
  | some _ => exact absurd ⟨bFormHeapTagOpt_desc ψ (by omega) hL, hm⟩ (heapIsDesc_disjoint_children hr)

private theorem bFormHeapTagOpt_sub_impL {ψ χ : BForm} {r m : Nat} (hr : 0 < r)
    (hm : heapIsDesc (4 * r) m = true) :
    bFormHeapTagOpt (.imp ψ χ) r m = bFormHeapTagOpt ψ (4 * r) m := by
  have hdisj := heapIsDesc_4_not_2_1 hr hm
  have hne1 : (m == r) = false := beq_false_of_ne hdisj.1
  have hne2 : (m == 2 * r) = false := beq_false_of_ne hdisj.2.1
  dsimp only [bFormHeapTagOpt]; rw [hne1, hne2]
  cases hL : bFormHeapTagOpt ψ (4 * r) m with
  | some _ => rfl
  | none =>
      cases hR : bFormHeapTagOpt χ (2 * r + 1) m with
      | none => rfl
      | some _ =>
          have hRdesc := bFormHeapTagOpt_desc χ (by omega) hR
          rw [hRdesc] at hdisj; exact absurd hdisj.2.2 (by simp)

private theorem bFormHeapTagOpt_sub_impR {ψ χ : BForm} {r m : Nat} (hr : 0 < r)
    (hm : heapIsDesc (2 * r + 1) m = true) :
    bFormHeapTagOpt (.imp ψ χ) r m = bFormHeapTagOpt χ (2 * r + 1) m := by
  have hp := heapIsDesc_pos_left hm
  have hne1 : (m == r) = false := beq_false_of_ne (by omega)
  have hne2 : (m == 2 * r) = false := beq_false_of_ne (by omega)
  dsimp only [bFormHeapTagOpt]; rw [hne1, hne2]
  cases hL : bFormHeapTagOpt ψ (4 * r) m with
  | none => rfl
  | some _ =>
      have hdisj := heapIsDesc_4_not_2_1 hr (bFormHeapTagOpt_desc ψ (by omega) hL)
      rw [hm] at hdisj; exact absurd hdisj.2.2 (by simp)

private theorem heapIsDesc_of_double {s m : Nat} (h : heapIsDesc s (2 * m) = true) :
    2 * m = s ∨ heapIsDesc s m = true := by
  have hp := heapIsDesc_pos_left h
  rw [heapIsDesc.eq_def] at h
  by_cases h0 : s == 0 || 2 * m < s
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hms : 2 * m == s
    · exact Or.inl (beq_iff_eq.mp hms)
    · simp only [hms, Bool.false_eq_true, ↓reduceIte, show 2 * m / 2 = m by omega] at h
      exact Or.inr h

private theorem isPow2Child_double_false {r m : Nat} (hrm : r ≤ m) (hm : isPow2Child r m = false) :
    isPow2Child r (2 * m) = false := by
  by_cases h2 : isPow2Child r (2 * m) = true
  · exfalso
    rcases isPow2Child_parent_or_eq h2 with heq | ⟨_, hp⟩
    · have := heapIsDesc_pos_left (isPow2Child_imp_heapIsDesc h2)
      omega
    · rw [show 2 * m / 2 = m by omega] at hp; rw [hp] at hm; simp at hm
  · cases h2' : isPow2Child r (2 * m)
    · rfl
    · exact absurd h2' h2

private theorem bFormHeapTagOpt_none_double : ∀ (φ : BForm) {r m : Nat},
    0 < r → r ≤ m → bFormHeapTagOpt φ r m = none → bFormHeapTagOpt φ r (2 * m) = none
  | .top, r, m, _, hrm, h | .bot, r, m, _, hrm, h | .var _, r, m, _, hrm, h => by
      dsimp only [bFormHeapTagOpt] at h ⊢
      by_cases hm : isPow2Child r m = true
      · simp [hm] at h
      · have hmf : isPow2Child r m = false := Bool.eq_false_iff.mpr hm
        have h2f : isPow2Child r (2 * m) = false := isPow2Child_double_false hrm hmf
        simp [h2f]
  | .neg ψ, r, m, hr, hrm, h => by
      dsimp only [bFormHeapTagOpt] at h ⊢
      by_cases hmr : m == r
      · simp [hmr] at h
      · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
        have hmr2 : (2 * m == r) = false := beq_false_of_ne (by omega)
        rw [hmr2]
        cases h2 : bFormHeapTagOpt ψ (2 * r) (2 * m) with
        | none => rfl
        | some _ =>
            have hd := heapIsDesc_of_double (bFormHeapTagOpt_desc ψ (by omega) h2)
            rcases hd with heq | hdesc
            · exact absurd (beq_iff_eq.mpr (by omega : m = r)) hmr
            · rw [bFormHeapTagOpt_none_double ψ (by omega) (heapIsDesc_pos_left hdesc).2 h] at h2
              cases h2
  | .and ψ χ, r, m, hr, hrm, h | .or ψ χ, r, m, hr, hrm, h => by
      dsimp only [bFormHeapTagOpt] at h ⊢
      by_cases hmr : m == r
      · simp [hmr] at h
      · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
        have hL : bFormHeapTagOpt ψ (2 * r) m = none := by
          cases h1 : bFormHeapTagOpt ψ (2 * r) m with
          | none => rfl
          | some _ => simp [h1] at h
        rw [hL] at h
        have hmr2 : (2 * m == r) = false := beq_false_of_ne (by omega)
        rw [hmr2]
        have hL2 : bFormHeapTagOpt ψ (2 * r) (2 * m) = none := by
          cases h2 : bFormHeapTagOpt ψ (2 * r) (2 * m) with
          | none => rfl
          | some _ =>
              rcases heapIsDesc_of_double (bFormHeapTagOpt_desc ψ (by omega) h2) with heq | hdesc
              · exact absurd (beq_iff_eq.mpr (by omega : m = r)) hmr
              · rw [bFormHeapTagOpt_none_double ψ (by omega) (heapIsDesc_pos_left hdesc).2 hL] at h2
                cases h2
        rw [hL2]
        cases hR2 : bFormHeapTagOpt χ (2 * r + 1) (2 * m) with
        | none => rfl
        | some _ =>
            rcases heapIsDesc_of_double (bFormHeapTagOpt_desc χ (by omega) hR2) with heq | hdesc
            · omega
            · rw [bFormHeapTagOpt_none_double χ (by omega) (heapIsDesc_pos_left hdesc).2 h] at hR2
              cases hR2
  | .imp ψ χ, r, m, hr, hrm, h => by
      dsimp only [bFormHeapTagOpt] at h ⊢
      by_cases hmr : m = r
      · subst hmr; simp at h
      · have hmrb : (m == r) = false := beq_false_of_ne hmr
        by_cases hm2r : m = 2 * r
        · subst hm2r; simp [hmrb] at h
        · have hm2rb : (m == 2 * r) = false := beq_false_of_ne hm2r
          simp only [hmrb, hm2rb, Bool.false_eq_true, ↓reduceIte] at h
          have hL : bFormHeapTagOpt ψ (4 * r) m = none := by
            cases h1 : bFormHeapTagOpt ψ (4 * r) m with
            | none => rfl
            | some _ => simp [h1] at h
          rw [hL] at h
          have hmr2 : (2 * m == r) = false := beq_false_of_ne (by omega)
          have hm2r2 : (2 * m == 2 * r) = false := beq_false_of_ne (by omega)
          simp only [hmr2, hm2r2, Bool.false_eq_true, ↓reduceIte]
          have hL2 : bFormHeapTagOpt ψ (4 * r) (2 * m) = none := by
            cases h2 : bFormHeapTagOpt ψ (4 * r) (2 * m) with
            | none => rfl
            | some _ =>
                rcases heapIsDesc_of_double (bFormHeapTagOpt_desc ψ (by omega) h2) with heq | hdesc
                · exact absurd (by omega : m = 2 * r) hm2r
                · rw [bFormHeapTagOpt_none_double ψ (by omega) (heapIsDesc_pos_left hdesc).2 hL] at h2
                  cases h2
          rw [hL2]
          cases hR2 : bFormHeapTagOpt χ (2 * r + 1) (2 * m) with
          | none => rfl
          | some _ =>
              rcases heapIsDesc_of_double (bFormHeapTagOpt_desc χ (by omega) hR2) with heq | hdesc
              · omega
              · rw [bFormHeapTagOpt_none_double χ (by omega) (heapIsDesc_pos_left hdesc).2 h] at hR2
                cases hR2

private theorem bFormHeapTagOpt_atom_double : ∀ (φ : BForm) {r m : Nat} {t : HeapTag},
    0 < r → (t = .top ∨ t = .bot ∨ ∃ v, t = .var v) →
    bFormHeapTagOpt φ r m = some t → bFormHeapTagOpt φ r (2 * m) = some t
  | .top, r, m, t, hr, _, h | .bot, r, m, t, hr, _, h | .var _, r, m, t, hr, _, h => by
      dsimp only [bFormHeapTagOpt] at h ⊢
      split_ifs at h with hm
      · rw [isPow2Child_double hm]; exact h
  | .neg ψ, r, m, t, hr, ht, h => by
      dsimp only [bFormHeapTagOpt] at h ⊢
      by_cases hmr : m == r
      · simp only [hmr, ↓reduceIte, Option.some.injEq] at h
        rcases ht with rfl | rfl | ⟨v, rfl⟩ <;> cases h
      · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
        have hd := heapIsDesc_pos_left (bFormHeapTagOpt_desc ψ (by omega) h)
        have hmr2 : (2 * m == r) = false := beq_false_of_ne (by omega)
        rw [hmr2]; exact bFormHeapTagOpt_atom_double ψ (by omega) ht h
  | .and ψ χ, r, m, t, hr, ht, h | .or ψ χ, r, m, t, hr, ht, h => by
      dsimp only [bFormHeapTagOpt] at h ⊢
      by_cases hmr : m == r
      · simp only [hmr, ↓reduceIte, Option.some.injEq] at h
        rcases ht with rfl | rfl | ⟨v, rfl⟩ <;> cases h
      · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
        cases hL : bFormHeapTagOpt ψ (2 * r) m with
        | some t' =>
            rw [hL, Option.some.injEq] at h; subst h
            have hd := heapIsDesc_pos_left (bFormHeapTagOpt_desc ψ (by omega) hL)
            have hmr2 : (2 * m == r) = false := beq_false_of_ne (by omega)
            have hL2 := bFormHeapTagOpt_atom_double ψ (by omega) ht hL
            simp [hmr2, hL2]
        | none =>
            rw [hL] at h
            have hd := heapIsDesc_pos_left (bFormHeapTagOpt_desc χ (by omega) h)
            have hmr2 : (2 * m == r) = false := beq_false_of_ne (by omega)
            have hL2 : bFormHeapTagOpt ψ (2 * r) (2 * m) = none := by
              cases h2 : bFormHeapTagOpt ψ (2 * r) (2 * m) with
              | none => rfl
              | some _ =>
                  exact absurd ⟨bFormHeapTagOpt_desc ψ (by omega) h2,
                    heapIsDesc_double_left (bFormHeapTagOpt_desc χ (by omega) h)⟩
                    (heapIsDesc_disjoint_children hr)
            simp [hmr2, hL2, bFormHeapTagOpt_atom_double χ (by omega) ht h]
  | .imp ψ χ, r, m, t, hr, ht, h => by
      dsimp only [bFormHeapTagOpt] at h ⊢
      by_cases hmr : m == r
      · simp only [hmr, ↓reduceIte, Option.some.injEq] at h
        rcases ht with rfl | rfl | ⟨v, rfl⟩ <;> cases h
      · by_cases hm2r : m == 2 * r
        · simp only [hmr, hm2r, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          rcases ht with rfl | rfl | ⟨v, rfl⟩ <;> cases h
        · simp only [hmr, hm2r, Bool.false_eq_true, ↓reduceIte] at h
          cases hL : bFormHeapTagOpt ψ (4 * r) m with
          | some t' =>
              rw [hL, Option.some.injEq] at h; subst h
              have hd := heapIsDesc_pos_left (bFormHeapTagOpt_desc ψ (by omega) hL)
              have hmr2 : (2 * m == r) = false := beq_false_of_ne (by omega)
              have hm2r2 : (2 * m == 2 * r) = false := beq_false_of_ne (by omega)
              have hL2 := bFormHeapTagOpt_atom_double ψ (by omega) ht hL
              simp [hmr2, hm2r2, hL2]
          | none =>
              rw [hL] at h
              have hd := heapIsDesc_pos_left (bFormHeapTagOpt_desc χ (by omega) h)
              have hmr2 : (2 * m == r) = false := beq_false_of_ne (by omega)
              have hm2r2 : (2 * m == 2 * r) = false := beq_false_of_ne (by omega)
              have hL2 : bFormHeapTagOpt ψ (4 * r) (2 * m) = none := by
                cases h2 : bFormHeapTagOpt ψ (4 * r) (2 * m) with
                | none => rfl
                | some _ =>
                    have hdisj := heapIsDesc_4_not_2_1 hr (bFormHeapTagOpt_desc ψ (by omega) h2)
                    have hdR := heapIsDesc_double_left (bFormHeapTagOpt_desc χ (by omega) h)
                    rw [hdR] at hdisj; exact absurd hdisj.2.2 (by simp)
              simp [hmr2, hm2r2, hL2, bFormHeapTagOpt_atom_double χ (by omega) ht h]

/-- Left-child spine preserves atomic tags in a balanced binary heap. -/
theorem bFormHeapTag_imp_left_spine (φ : BForm) {r m : Nat} {t : HeapTag}
    (hr : 0 < r) (hrm : r ≤ m) (ht : t = .top ∨ t = .bot ∨ ∃ v, t = .var v)
    (h : bFormHeapTag φ r m = t) : bFormHeapTag φ r (2 * m) = t := by
  dsimp only [bFormHeapTag] at h ⊢
  cases hopt : bFormHeapTagOpt φ r m with
  | some t' =>
      rw [hopt, Option.getD_some] at h; subst h
      rw [bFormHeapTagOpt_atom_double φ hr ht hopt]; rfl
  | none =>
      rw [hopt, Option.getD_none] at h; subst h
      rw [bFormHeapTagOpt_none_double φ hr hrm hopt]; rfl

/-- Positivity of `4 ^ k`. -/
theorem pow4_pos (k : Nat) : 1 ≤ 4 ^ k := Nat.pow_pos (by decide)

private theorem bFormHeapTagOpt_compound_bound : ∀ (φ : BForm) {r m a : Nat} {t : HeapTag},
    0 < r → (r + 1) * 4 ^ φ.bDepth ≤ a → bFormHeapTagOpt φ r m = some t →
    m < a ∨ t = .top ∨ t = .bot ∨ ∃ v, t = .var v
  | .top, _, _, _, _, _, _, h => by
      dsimp only [bFormHeapTagOpt] at h; split_ifs at h; cases h; exact Or.inr (Or.inl rfl)
  | .bot, _, _, _, _, _, _, h => by
      dsimp only [bFormHeapTagOpt] at h; split_ifs at h; cases h; exact Or.inr (Or.inr (Or.inl rfl))
  | .var v, _, _, _, _, _, _, h => by
      dsimp only [bFormHeapTagOpt] at h; split_ifs at h; cases h; exact Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))
  | .neg ψ, r, m, a, t, hr, ha, h => by
      have hp := pow4_pos ψ.bDepth
      have ha1 : (r + 1) * (4 * 4 ^ ψ.bDepth) ≤ a := by
        simpa only [BForm.bDepth, Nat.pow_succ, Nat.mul_comm _ 4] using ha
      have hra : r < a := by
        have h4 : 4 ≤ 4 * 4 ^ ψ.bDepth := by omega
        have hmul : (r + 1) * 4 ≤ (r + 1) * (4 * 4 ^ ψ.bDepth) := Nat.mul_le_mul_left _ h4
        omega
      dsimp only [bFormHeapTagOpt] at h
      by_cases hmr : m == r
      · rw [beq_iff_eq.mp hmr]; exact Or.inl hra
      · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
        have ha2 : (2 * r + 1) * 4 ^ ψ.bDepth ≤ a := by
          have h1 : 2 * r + 1 ≤ (r + 1) * 4 := by omega
          calc (2 * r + 1) * 4 ^ ψ.bDepth ≤ (r + 1) * 4 * 4 ^ ψ.bDepth := Nat.mul_le_mul_right _ h1
            _ = (r + 1) * (4 * 4 ^ ψ.bDepth) := Nat.mul_assoc _ _ _
            _ ≤ a := ha1
        exact bFormHeapTagOpt_compound_bound ψ (by omega) ha2 h
  | .and ψ χ, r, m, a, t, hr, ha, h | .or ψ χ, r, m, a, t, hr, ha, h => by
      have ha_l : (2 * r + 1) * 4 ^ ψ.bDepth ≤ a := by
        have h1 : ψ.bDepth + 1 ≤ max ψ.bDepth χ.bDepth + 1 := by omega
        have hpow : 4 * 4 ^ ψ.bDepth ≤ 4 ^ (max ψ.bDepth χ.bDepth + 1) := by
          rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) h1
        calc (2 * r + 1) * 4 ^ ψ.bDepth ≤ (r + 1) * 4 * 4 ^ ψ.bDepth :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (r + 1) * (4 * 4 ^ ψ.bDepth) := Nat.mul_assoc _ _ _
          _ ≤ (r + 1) * 4 ^ (max ψ.bDepth χ.bDepth + 1) := Nat.mul_le_mul_left _ hpow
          _ ≤ a := ha
      have ha_r : ((2 * r + 1) + 1) * 4 ^ χ.bDepth ≤ a := by
        have h1 : χ.bDepth + 1 ≤ max ψ.bDepth χ.bDepth + 1 := by omega
        have hpow : 4 * 4 ^ χ.bDepth ≤ 4 ^ (max ψ.bDepth χ.bDepth + 1) := by
          rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) h1
        calc (2 * r + 1 + 1) * 4 ^ χ.bDepth ≤ (r + 1) * 4 * 4 ^ χ.bDepth :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (r + 1) * (4 * 4 ^ χ.bDepth) := Nat.mul_assoc _ _ _
          _ ≤ (r + 1) * 4 ^ (max ψ.bDepth χ.bDepth + 1) := Nat.mul_le_mul_left _ hpow
          _ ≤ a := ha
      have hra : r < a := by
        have hp : 1 ≤ 4 ^ (max ψ.bDepth χ.bDepth + 1) := pow4_pos _
        have : r + 1 ≤ (r + 1) * 4 ^ (max ψ.bDepth χ.bDepth + 1) := Nat.le_mul_of_pos_right _ hp
        dsimp only [BForm.bDepth] at ha; omega
      dsimp only [bFormHeapTagOpt] at h
      by_cases hmr : m == r
      · rw [beq_iff_eq.mp hmr]; exact Or.inl hra
      · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
        cases hL : bFormHeapTagOpt ψ (2 * r) m with
        | some t' =>
            rw [hL, Option.some.injEq] at h; subst h
            exact bFormHeapTagOpt_compound_bound ψ (by omega) ha_l hL
        | none =>
            rw [hL] at h
            exact bFormHeapTagOpt_compound_bound χ (by omega) ha_r h
  | .imp ψ χ, r, m, a, t, hr, ha, h => by
      have ha_l : (4 * r + 1) * 4 ^ ψ.bDepth ≤ a := by
        have h1 : ψ.bDepth + 1 ≤ max ψ.bDepth χ.bDepth + 1 := by omega
        have hpow : 4 * 4 ^ ψ.bDepth ≤ 4 ^ (max ψ.bDepth χ.bDepth + 1) := by
          rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) h1
        calc (4 * r + 1) * 4 ^ ψ.bDepth ≤ (r + 1) * 4 * 4 ^ ψ.bDepth :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (r + 1) * (4 * 4 ^ ψ.bDepth) := Nat.mul_assoc _ _ _
          _ ≤ (r + 1) * 4 ^ (max ψ.bDepth χ.bDepth + 1) := Nat.mul_le_mul_left _ hpow
          _ ≤ a := ha
      have ha_r : ((2 * r + 1) + 1) * 4 ^ χ.bDepth ≤ a := by
        have h1 : χ.bDepth + 1 ≤ max ψ.bDepth χ.bDepth + 1 := by omega
        have hpow : 4 * 4 ^ χ.bDepth ≤ 4 ^ (max ψ.bDepth χ.bDepth + 1) := by
          rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) h1
        calc (2 * r + 1 + 1) * 4 ^ χ.bDepth ≤ (r + 1) * 4 * 4 ^ χ.bDepth :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (r + 1) * (4 * 4 ^ χ.bDepth) := Nat.mul_assoc _ _ _
          _ ≤ (r + 1) * 4 ^ (max ψ.bDepth χ.bDepth + 1) := Nat.mul_le_mul_left _ hpow
          _ ≤ a := ha
      have hp : 1 ≤ 4 ^ ψ.bDepth := pow4_pos _
      have hr2a : 2 * r < a := by
        have : 4 * r + 1 ≤ (4 * r + 1) * 4 ^ ψ.bDepth := Nat.le_mul_of_pos_right _ hp
        omega
      dsimp only [bFormHeapTagOpt] at h
      by_cases hmr : m == r
      · rw [beq_iff_eq.mp hmr]; exact Or.inl (by omega)
      · by_cases hm2r : m == 2 * r
        · rw [beq_iff_eq.mp hm2r]; exact Or.inl hr2a
        · simp only [hmr, hm2r, Bool.false_eq_true, ↓reduceIte] at h
          cases hL : bFormHeapTagOpt ψ (4 * r) m with
          | some t' =>
              rw [hL, Option.some.injEq] at h; subst h
              exact bFormHeapTagOpt_compound_bound ψ (by omega) ha_l hL
          | none =>
              rw [hL] at h
              exact bFormHeapTagOpt_compound_bound χ (by omega) ha_r h

/-- Every position `m ≥ a` at depth bound `(r + 1) * 4 ^ φ.bDepth ≤ a` carries an atomic tag. -/
theorem bFormHeapTag_leaf_atom {φ : BForm} {r m a : Nat}
    (hr : 0 < r) (ha : (r + 1) * 4 ^ φ.bDepth ≤ a) (hma : a ≤ m) :
    bFormHeapTag φ r m = .top ∨ bFormHeapTag φ r m = .bot ∨ ∃ v, bFormHeapTag φ r m = .var v := by
  dsimp only [bFormHeapTag]
  cases hopt : bFormHeapTagOpt φ r m with
  | none => exact Or.inr (Or.inl rfl)
  | some t =>
      rw [Option.getD_some]
      rcases bFormHeapTagOpt_compound_bound φ hr ha hopt with hlt | ht
      · omega
      · exact ht

/-- Structural isomorphism pair list `bFormIsoPairs ψ r₁ r₂` matching two heap copies of `ψ`. -/
def bFormIsoPairs : BForm → Nat → Nat → List (Nat × Nat)
  | .top, r₁, r₂ => [(r₁, r₂)]
  | .bot, r₁, r₂ => [(r₁, r₂)]
  | .var _, r₁, r₂ => [(r₁, r₂)]
  | .neg α, r₁, r₂ => (r₁, r₂) :: bFormIsoPairs α (2 * r₁) (2 * r₂)
  | .and α β, r₁, r₂ =>
      (r₁, r₂) :: bFormIsoPairs α (2 * r₁) (2 * r₂) ++ bFormIsoPairs β (2 * r₁ + 1) (2 * r₂ + 1)
  | .or α β, r₁, r₂ =>
      (r₁, r₂) :: bFormIsoPairs α (2 * r₁) (2 * r₂) ++ bFormIsoPairs β (2 * r₁ + 1) (2 * r₂ + 1)
  | .imp α β, r₁, r₂ =>
      (r₁, r₂) :: (2 * r₁, 2 * r₂) ::
        (bFormIsoPairs α (4 * r₁) (4 * r₂) ++ bFormIsoPairs β (2 * r₁ + 1) (2 * r₂ + 1))

/-- Root pair `(r₁, r₂)` is always present in `bFormIsoPairs ψ r₁ r₂`. -/
theorem head_mem_bFormIsoPairs (ψ : BForm) (r₁ r₂ : Nat) :
    (r₁, r₂) ∈ bFormIsoPairs ψ r₁ r₂ := by
  cases ψ <;> simp [bFormIsoPairs]

/-- Replaces out-of-range propositional variables (`n ≤ k`) by `.bot`. -/
def clampBForm (n : Nat) : BForm → BForm
  | .var k => if k < n then .var k else .bot
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (clampBForm n φ)
  | .and φ ψ => .and (clampBForm n φ) (clampBForm n ψ)
  | .or φ ψ => .or (clampBForm n φ) (clampBForm n ψ)
  | .imp φ ψ => .imp (clampBForm n φ) (clampBForm n ψ)

/-- Predicate checking that every `.var k` in `φ` satisfies `k < n`. -/
def bFormVarsLt (n : Nat) : BForm → Prop
  | .var k => k < n
  | .bot => True
  | .top => True
  | .neg φ => bFormVarsLt n φ
  | .and φ ψ => bFormVarsLt n φ ∧ bFormVarsLt n ψ
  | .or φ ψ => bFormVarsLt n φ ∧ bFormVarsLt n ψ
  | .imp φ ψ => bFormVarsLt n φ ∧ bFormVarsLt n ψ

private theorem bSize_clampBForm (n : Nat) : ∀ φ : BForm, (clampBForm n φ).bSize = φ.bSize
  | .var k => by dsimp only [clampBForm]; split_ifs <;> rfl
  | .bot | .top => rfl
  | .neg φ => by simp [clampBForm, BForm.bSize, bSize_clampBForm n φ]
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp [clampBForm, BForm.bSize, bSize_clampBForm n φ, bSize_clampBForm n ψ]

private theorem bDepth_clampBForm (n : Nat) : ∀ φ : BForm, (clampBForm n φ).bDepth = φ.bDepth
  | .var k => by dsimp only [clampBForm]; split_ifs <;> rfl
  | .bot | .top => rfl
  | .neg φ => by simp [clampBForm, BForm.bDepth, bDepth_clampBForm n φ]
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp [clampBForm, BForm.bDepth, bDepth_clampBForm n φ, bDepth_clampBForm n ψ]

private theorem bFormVarsLt_clampBForm (n : Nat) : ∀ φ : BForm, bFormVarsLt n (clampBForm n φ)
  | .var k => by dsimp only [clampBForm]; split_ifs with hk; exact hk; trivial
  | .bot | .top => trivial
  | .neg φ => bFormVarsLt_clampBForm n φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => ⟨bFormVarsLt_clampBForm n φ, bFormVarsLt_clampBForm n ψ⟩

private theorem clampBForm_eq_self {n : Nat} : ∀ {φ : BForm}, bFormVarsLt n φ → clampBForm n φ = φ
  | .var k, h => by dsimp only [bFormVarsLt] at h; simp [clampBForm, h]
  | .bot, _ | .top, _ => rfl
  | .neg φ, h => by dsimp only [clampBForm]; rw [@clampBForm_eq_self n φ h]
  | .and φ ψ, ⟨h1, h2⟩ => by
      dsimp only [clampBForm]; rw [@clampBForm_eq_self n φ h1, @clampBForm_eq_self n ψ h2]
  | .or φ ψ, ⟨h1, h2⟩ => by
      dsimp only [clampBForm]; rw [@clampBForm_eq_self n φ h1, @clampBForm_eq_self n ψ h2]
  | .imp φ ψ, ⟨h1, h2⟩ => by
      dsimp only [clampBForm]; rw [@clampBForm_eq_self n φ h1, @clampBForm_eq_self n ψ h2]

private theorem bFormVarsLt_balOr {n : Nat} :
    ∀ (l : List BForm), (∀ φ ∈ l, bFormVarsLt n φ) → bFormVarsLt n (balOr l)
  | [], _ => by rw [balOr.eq_def]; trivial
  | [φ], h => by rw [balOr.eq_def]; exact h φ List.mem_cons_self
  | φ :: ψ :: rest, h => by
      let l := φ :: ψ :: rest
      have hlt1 : (l.take (l.length / 2)).length < l.length := by rw [List.length_take]; simp [l]; omega
      have hlt2 : (l.drop (l.length / 2)).length < l.length := by rw [List.length_drop]; simp [l]; omega
      rw [balOr.eq_def]
      exact ⟨bFormVarsLt_balOr (l.take _) (fun x hx => h x (List.mem_of_mem_take hx)),
        bFormVarsLt_balOr (l.drop _) (fun x hx => h x (List.mem_of_mem_drop hx))⟩
termination_by l => l.length

private theorem bFormVarsLt_balTree {n : Nat} :
    ∀ (t : BalTree), (∀ φ ∈ t.leaves, bFormVarsLt n φ) → bFormVarsLt n t.toForm
  | .leaf φ, h => h φ (by simp [BalTree.leaves])
  | .node l r, h => ⟨bFormVarsLt_balTree l (fun φ hφ => h φ (by simp [BalTree.leaves, hφ])),
      bFormVarsLt_balTree r (fun φ hφ => h φ (by simp [BalTree.leaves, hφ]))⟩

private theorem bFormVarsLt_forestForm {n : Nat} :
    ∀ (F : BalForest), (∀ φ ∈ forestLeaves F, bFormVarsLt n φ) → bFormVarsLt n (forestForm F)
  | [], _ => trivial
  | none :: rest, h => bFormVarsLt_forestForm rest (by simpa [forestLeaves] using h)
  | some t :: rest, h =>
      ⟨bFormVarsLt_balTree t (fun φ hφ => h φ (by simp [forestLeaves, hφ])),
       bFormVarsLt_forestForm rest (fun φ hφ => h φ (by simp [forestLeaves, hφ]))⟩

private theorem bFormVarsLt_cnfToBalBForm {n : Nat} (cnf : CNF n) : bFormVarsLt n (cnfToBalBForm cnf) := by
  dsimp only [cnfToBalBForm, balAnd]
  refine bFormVarsLt_forestForm _ (fun φ hφ => ?_)
  have hmem := (balAndForest_invariants (cnf.map clauseToBalBForm)).2.2.2.2 φ
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp (hmem.mp hφ)
  refine bFormVarsLt_balOr _ (fun ψ hψ => ?_)
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hψ
  cases hl : l.sign <;> simp [litToBForm, hl, bFormVarsLt, l.var.isLt]

/-- Replaces out-of-range propositional variables (`n ≤ k`) by `.bot` in a `FregeAxiom`. -/
def clampFregeAxiom (n : Nat) : FregeAxiom → FregeAxiom
  | .axK φ ψ => .axK (clampBForm n φ) (clampBForm n ψ)
  | .axS φ ψ χ => .axS (clampBForm n φ) (clampBForm n ψ) (clampBForm n χ)
  | .axTop => .axTop
  | .axBotE φ => .axBotE (clampBForm n φ)
  | .axNegI φ => .axNegI (clampBForm n φ)
  | .axNegE φ => .axNegE (clampBForm n φ)
  | .axDNE φ => .axDNE (clampBForm n φ)
  | .axAndI φ ψ => .axAndI (clampBForm n φ) (clampBForm n ψ)
  | .axAndEL φ ψ => .axAndEL (clampBForm n φ) (clampBForm n ψ)
  | .axAndER φ ψ => .axAndER (clampBForm n φ) (clampBForm n ψ)
  | .axOrIL φ ψ => .axOrIL (clampBForm n φ) (clampBForm n ψ)
  | .axOrIR φ ψ => .axOrIR (clampBForm n φ) (clampBForm n ψ)
  | .axOrE φ ψ χ => .axOrE (clampBForm n φ) (clampBForm n ψ) (clampBForm n χ)

private theorem formula_clampFregeAxiom (n : Nat) (a : FregeAxiom) :
    (clampFregeAxiom n a).formula = clampBForm n a.formula := by
  cases a <;> rfl

/-- Replaces out-of-range propositional variables (`n ≤ k`) by `.bot` in a `DAGStep`. -/
def clampDAGStep (n : Nat) : DAGStep → DAGStep
  | .ax a => .ax (clampFregeAxiom n a)
  | .mp i j concl => .mp i j (clampBForm n concl)

private theorem formula_clampDAGStep (n : Nat) (s : DAGStep) :
    (clampDAGStep n s).formula = clampBForm n s.formula := by
  cases s with
  | ax a => exact formula_clampFregeAxiom n a
  | mp _ _ _ => rfl

private theorem isValid_clampDAGStep (n : Nat) (prev : List BForm) (s : DAGStep)
    (hv : s.isValid prev = true) :
    (clampDAGStep n s).isValid (prev.map (clampBForm n)) = true := by
  cases s with
  | ax a => rfl
  | mp i j concl =>
      dsimp only [clampDAGStep, DAGStep.isValid] at hv ⊢
      simp only [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hv; simp at hv
      | some f1 =>
          cases hj : prev[j]? with
          | none => rw [hi, hj] at hv; simp at hv
          | some f2 =>
              rw [hi, hj] at hv
              cases f1 with
              | imp ant c =>
                  simp only [Option.map_some, clampBForm, decide_eq_true_eq] at hv ⊢
                  obtain ⟨rfl, rfl⟩ := hv; exact ⟨rfl, rfl⟩
              | var _ | bot | top | neg _ | and _ _ | or _ _ => simp at hv

/-- Replaces out-of-range propositional variables (`n ≤ k`) by `.bot` in a CNF refutation,
preserving `dagSize` and `dagMaxDepth` identically. -/
def clampDAGProof {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) :
    DAGFregeProof (.neg (cnfToBalBForm cnf)) where
  steps := π.steps.map (clampDAGStep n)
  nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  valid := fun k hk => by
    have hk0 : k < π.steps.length := by simpa [List.length_map] using hk
    rw [List.getElem_map, ← List.map_take, List.map_map,
      show DAGStep.formula ∘ clampDAGStep n = clampBForm n ∘ DAGStep.formula from
        funext (formula_clampDAGStep n), ← List.map_map]
    exact isValid_clampDAGStep n _ _ (π.valid k hk0)
  concl_eq := by
    rw [List.getLast_map, formula_clampDAGStep, π.concl_eq, clampBForm,
      clampBForm_eq_self (bFormVarsLt_cnfToBalBForm cnf)]

/-- Size, depth, and variable-range invariants preserved by `clampDAGProof`. -/
theorem clampDAGProof_bounds {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) :
    (clampDAGProof π).dagSize = π.dagSize ∧
    (clampDAGProof π).dagMaxDepth = π.dagMaxDepth ∧
    ∀ s ∈ (clampDAGProof π).steps, bFormVarsLt n s.formula := by
  have hlines : (clampDAGProof π).lines = π.lines.map (clampBForm n) := by
    dsimp only [DAGFregeProof.lines, clampDAGProof]
    rw [List.map_map, show DAGStep.formula ∘ clampDAGStep n = clampBForm n ∘ DAGStep.formula
      from funext (formula_clampDAGStep n), ← List.map_map]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [DAGFregeProof.dagSize]; rw [hlines, List.map_map]
    congr 1; exact List.map_congr_left fun φ _ => bSize_clampBForm n φ
  · dsimp only [DAGFregeProof.dagMaxDepth]; rw [hlines]
    have aux : ∀ (l : List BForm) (acc : Nat),
        (l.map (clampBForm n)).foldl (fun a φ => max a φ.bDepth) acc =
        l.foldl (fun a φ => max a φ.bDepth) acc := by
      intro l; induction l with
      | nil => intro acc; rfl
      | cons x xs ih => intro acc; simp only [List.map_cons, List.foldl_cons, bDepth_clampBForm, ih]
    exact aux π.lines 0
  · intro s hs
    obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hs
    rw [formula_clampDAGStep]; exact bFormVarsLt_clampBForm n s0.formula

private theorem bFormHeapTagOpt_varsLt {n : Nat} : ∀ (φ : BForm) (r m v : Nat),
    bFormVarsLt n φ → bFormHeapTagOpt φ r m = some (.var v) → v < n
  | .var k, _, _, _, h, hopt => by
      dsimp only [bFormHeapTagOpt] at hopt
      split_ifs at hopt; cases hopt; exact h
  | .top, _, _, _, _, hopt | .bot, _, _, _, _, hopt => by
      dsimp only [bFormHeapTagOpt] at hopt
      split_ifs at hopt; cases hopt
  | .neg ψ, r, m, v, h, hopt => by
      dsimp only [bFormHeapTagOpt] at hopt
      split_ifs at hopt
      · cases hopt
      · exact bFormHeapTagOpt_varsLt ψ (2 * r) m v h hopt
  | .and ψ χ, r, m, v, ⟨h1, h2⟩, hopt | .or ψ χ, r, m, v, ⟨h1, h2⟩, hopt => by
      dsimp only [bFormHeapTagOpt] at hopt
      split_ifs at hopt
      · cases hopt
      · cases hL : bFormHeapTagOpt ψ (2 * r) m with
        | some t =>
            rw [hL, Option.some.injEq] at hopt; subst hopt; exact bFormHeapTagOpt_varsLt ψ (2 * r) m v h1 hL
        | none => rw [hL] at hopt; exact bFormHeapTagOpt_varsLt χ (2 * r + 1) m v h2 hopt
  | .imp ψ χ, r, m, v, ⟨h1, h2⟩, hopt => by
      dsimp only [bFormHeapTagOpt] at hopt
      split_ifs at hopt
      · cases hopt
      · cases hopt
      · cases hL : bFormHeapTagOpt ψ (4 * r) m with
        | some t =>
            rw [hL, Option.some.injEq] at hopt; subst hopt; exact bFormHeapTagOpt_varsLt ψ (4 * r) m v h1 hL
        | none => rw [hL] at hopt; exact bFormHeapTagOpt_varsLt χ (2 * r + 1) m v h2 hopt

/-- Every variable tag `(bFormHeapTag φ r m = .var v)` respects `bFormVarsLt n φ`. -/
theorem bFormHeapTag_varsLt {n : Nat} (φ : BForm) (r m v : Nat)
    (h : bFormVarsLt n φ) (ht : bFormHeapTag φ r m = .var v) : v < n := by
  dsimp only [bFormHeapTag] at ht
  cases hopt : bFormHeapTagOpt φ r m with
  | none => rw [hopt] at ht; cases ht
  | some t => rw [hopt, Option.getD_some] at ht; subst ht; exact bFormHeapTagOpt_varsLt φ r m v h hopt

private theorem heapIsDesc_self (r : Nat) (hr : 0 < r) : heapIsDesc r r = true := by
  rw [heapIsDesc.eq_def]; simp [Nat.ne_of_gt hr]

private theorem heapIsDesc_stepL (r : Nat) (hr : 0 < r) : heapIsDesc r (2 * r) = true :=
  heapIsDesc_double_left (heapIsDesc_self r hr)

private theorem heapIsDesc_stepR (r : Nat) (hr : 0 < r) : heapIsDesc r (2 * r + 1) = true :=
  heapIsDesc_double_right (heapIsDesc_self r hr)

private theorem heapIsDesc_step4 (r : Nat) (hr : 0 < r) : heapIsDesc r (4 * r) = true := by
  have h1 := heapIsDesc_stepL r hr
  have h2 := heapIsDesc_double_left h1
  simpa only [show 2 * (2 * r) = 4 * r by omega] using h2

/-- Heap subtree-matching invariant asserting `φ`'s subtree at `r` matches `ψ`. -/
def bFormSubtreeMatches (φ : BForm) (r : Nat) (ψ : BForm) : Prop :=
  ∀ u, heapIsDesc r u = true → bFormHeapTagOpt φ 1 u = bFormHeapTagOpt ψ r u

/-- Reflexivity of `bFormSubtreeMatches` at heap root `1`. -/
theorem bFormSubtreeMatches_refl (φ : BForm) : bFormSubtreeMatches φ 1 φ :=
  fun _ _ => rfl

private theorem bFormSubtreeMatches_self (φ : BForm) {ψ : BForm} (r : Nat) (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r ψ) : bFormHeapTagOpt φ 1 r = bFormHeapTagOpt ψ r r :=
  hm r (heapIsDesc_self r hr)

/-- Left child match descent through negation. -/
theorem bFormSubtreeMatches_neg {φ : BForm} {r : Nat} {α : BForm} (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r (.neg α)) : bFormSubtreeMatches φ (2 * r) α := fun u hu => by
  have hr_u := heapIsDesc_trans (heapIsDesc_stepL r hr) hu
  have hp := heapIsDesc_pos_left hu
  rw [hm u hr_u]; dsimp only [bFormHeapTagOpt]; rw [beq_false_of_ne (by omega)]; rfl

/-- Left child match descent through conjunction. -/
theorem bFormSubtreeMatches_andL {φ : BForm} {r : Nat} {α β : BForm} (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r (.and α β)) : bFormSubtreeMatches φ (2 * r) α := fun u hu => by
  rw [hm u (heapIsDesc_trans (heapIsDesc_stepL r hr) hu), bFormHeapTagOpt_sub_andL hr hu]

/-- Right child match descent through conjunction. -/
theorem bFormSubtreeMatches_andR {φ : BForm} {r : Nat} {α β : BForm} (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r (.and α β)) : bFormSubtreeMatches φ (2 * r + 1) β := fun u hu => by
  rw [hm u (heapIsDesc_trans (heapIsDesc_stepR r hr) hu), bFormHeapTagOpt_sub_andR hr hu]

/-- Left child match descent through disjunction. -/
theorem bFormSubtreeMatches_orL {φ : BForm} {r : Nat} {α β : BForm} (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r (.or α β)) : bFormSubtreeMatches φ (2 * r) α := fun u hu => by
  rw [hm u (heapIsDesc_trans (heapIsDesc_stepL r hr) hu), bFormHeapTagOpt_sub_orL hr hu]

/-- Right child match descent through disjunction. -/
theorem bFormSubtreeMatches_orR {φ : BForm} {r : Nat} {α β : BForm} (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r (.or α β)) : bFormSubtreeMatches φ (2 * r + 1) β := fun u hu => by
  rw [hm u (heapIsDesc_trans (heapIsDesc_stepR r hr) hu), bFormHeapTagOpt_sub_orR hr hu]

/-- Left antecedent descent (`4 * r`) through implication. -/
theorem bFormSubtreeMatches_impL {φ : BForm} {r : Nat} {α β : BForm} (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r (.imp α β)) : bFormSubtreeMatches φ (4 * r) α := fun u hu => by
  rw [hm u (heapIsDesc_trans (heapIsDesc_step4 r hr) hu), bFormHeapTagOpt_sub_impL hr hu]

/-- Right consequent descent (`2 * r + 1`) through implication. -/
theorem bFormSubtreeMatches_impR {φ : BForm} {r : Nat} {α β : BForm} (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r (.imp α β)) : bFormSubtreeMatches φ (2 * r + 1) β := fun u hu => by
  rw [hm u (heapIsDesc_trans (heapIsDesc_stepR r hr) hu), bFormHeapTagOpt_sub_impR hr hu]

/-- Implication subtree matches place `.or` at `r` and `.neg` at `2 * r`. -/
theorem bFormSubtreeMatches_imp_tag {φ α β : BForm} {r a : Nat} (hr : 0 < r)
    (ha : (r + 1) * 4 ^ (BForm.imp α β).bDepth ≤ a) (hm : bFormSubtreeMatches φ r (.imp α β)) :
    4 * r < 2 * a ∧ bFormHeapTag φ 1 r = .or ∧ bFormHeapTag φ 1 (2 * r) = .neg := by
  have h1 : 1 ≤ 4 ^ max α.bDepth β.bDepth := pow4_pos _
  have ha' : (r + 1) * (4 ^ max α.bDepth β.bDepth * 4) ≤ a := by
    simpa only [BForm.bDepth, Nat.pow_succ] using ha
  have hra : (r + 1) * 4 ≤ a := by
    have h4 : 4 ≤ 4 ^ max α.bDepth β.bDepth * 4 := Nat.le_mul_of_pos_left 4 h1
    have hle : (r + 1) * 4 ≤ (r + 1) * (4 ^ max α.bDepth β.bDepth * 4) := Nat.mul_le_mul_left _ h4
    omega
  have hr2 : bFormHeapTagOpt (.imp α β) r (2 * r) = some .neg := by
    dsimp only [bFormHeapTagOpt]
    rw [beq_false_of_ne (by omega)]; simp
  refine ⟨by omega, ?_, ?_⟩
  · dsimp only [bFormHeapTag]
    rw [bFormSubtreeMatches_self φ r hr hm, bFormHeapTagOpt_self _ hr]; rfl
  · dsimp only [bFormHeapTag]
    rw [hm (2 * r) (heapIsDesc_stepL r hr), hr2]; rfl

/-- Every pair `(u, v) ∈ bFormIsoPairs ψ r₁ r₂` stays within `0 < u, v < a`. -/
theorem bFormIsoPairs_bound : ∀ (ψ : BForm) {r₁ r₂ a u v : Nat},
    0 < r₁ → 0 < r₂ → (r₁ + 1) * 4 ^ ψ.bDepth ≤ a → (r₂ + 1) * 4 ^ ψ.bDepth ≤ a →
    (u, v) ∈ bFormIsoPairs ψ r₁ r₂ → 0 < u ∧ u < a ∧ 0 < v ∧ v < a
  | .top, r₁, r₂, _, _, _, hr₁, hr₂, ha₁, ha₂, h | .bot, r₁, r₂, _, _, _, hr₁, hr₂, ha₁, ha₂, h
  | .var _, r₁, r₂, _, _, _, hr₁, hr₂, ha₁, ha₂, h => by
      simp only [bFormIsoPairs, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [BForm.bDepth, Nat.pow_zero, Nat.mul_one] at ha₁ ha₂
      omega
  | .neg α, r₁, r₂, a, u, v, hr₁, hr₂, ha₁, ha₂, h => by
      have ha₁' : (2 * r₁ + 1) * 4 ^ α.bDepth ≤ a := by
        have h1 : 2 * r₁ + 1 ≤ (r₁ + 1) * 4 := by omega
        calc (2 * r₁ + 1) * 4 ^ α.bDepth ≤ (r₁ + 1) * 4 * 4 ^ α.bDepth :=
              Nat.mul_le_mul_right (4 ^ α.bDepth) h1
          _ = (r₁ + 1) * (4 * 4 ^ α.bDepth) := Nat.mul_assoc _ _ _
          _ ≤ a := by simpa only [BForm.bDepth, Nat.pow_succ, Nat.mul_comm _ 4] using ha₁
      have ha₂' : (2 * r₂ + 1) * 4 ^ α.bDepth ≤ a := by
        have h1 : 2 * r₂ + 1 ≤ (r₂ + 1) * 4 := by omega
        calc (2 * r₂ + 1) * 4 ^ α.bDepth ≤ (r₂ + 1) * 4 * 4 ^ α.bDepth :=
              Nat.mul_le_mul_right (4 ^ α.bDepth) h1
          _ = (r₂ + 1) * (4 * 4 ^ α.bDepth) := Nat.mul_assoc _ _ _
          _ ≤ a := by simpa only [BForm.bDepth, Nat.pow_succ, Nat.mul_comm _ 4] using ha₂
      have hp := pow4_pos α.bDepth
      rcases List.mem_cons.mp h with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have : 2 * u + 1 ≤ (2 * u + 1) * 4 ^ α.bDepth := Nat.le_mul_of_pos_right _ hp
        have : 2 * v + 1 ≤ (2 * v + 1) * 4 ^ α.bDepth := Nat.le_mul_of_pos_right _ hp
        omega
      · exact bFormIsoPairs_bound α (by omega) (by omega) ha₁' ha₂' hmem
  | .and α β, r₁, r₂, a, u, v, hr₁, hr₂, ha₁, ha₂, h
  | .or α β, r₁, r₂, a, u, v, hr₁, hr₂, ha₁, ha₂, h => by
      have hpowA : 4 * 4 ^ α.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpowB : 4 * 4 ^ β.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have ha₁A : (2 * r₁ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 2 * r₁ + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₁)
      have ha₂A : (2 * r₂ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 2 * r₂ + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₂)
      have ha₁B : ((2 * r₁ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₁ + 1 + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₁)
      have ha₂B : ((2 * r₂ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₂ + 1 + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₂)
      dsimp only [bFormIsoPairs] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_cons.mp h1 with heq | h1'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hp := pow4_pos (max α.bDepth β.bDepth + 1)
          have hA1 : u + 1 ≤ (u + 1) * 4 ^ (max α.bDepth β.bDepth + 1) := Nat.le_mul_of_pos_right _ hp
          have hA2 : v + 1 ≤ (v + 1) * 4 ^ (max α.bDepth β.bDepth + 1) := Nat.le_mul_of_pos_right _ hp
          dsimp only [BForm.bDepth] at ha₁ ha₂; omega
        · exact bFormIsoPairs_bound α (by omega) (by omega) ha₁A ha₂A h1'
      · exact bFormIsoPairs_bound β (by omega) (by omega) ha₁B ha₂B h2
  | .imp α β, r₁, r₂, a, u, v, hr₁, hr₂, ha₁, ha₂, h => by
      have hpowA : 4 * 4 ^ α.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpowB : 4 * 4 ^ β.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have ha₁A : (4 * r₁ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 4 * r₁ + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₁)
      have ha₂A : (4 * r₂ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 4 * r₂ + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₂)
      have ha₁B : ((2 * r₁ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₁ + 1 + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₁)
      have ha₂B : ((2 * r₂ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₂ + 1 + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₂)
      have hpA := pow4_pos α.bDepth
      dsimp only [bFormIsoPairs] at h
      rcases List.mem_cons.mp h with heq | h1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have : 4 * u + 1 ≤ (4 * u + 1) * 4 ^ α.bDepth := Nat.le_mul_of_pos_right _ hpA
        have : 4 * v + 1 ≤ (4 * v + 1) * 4 ^ α.bDepth := Nat.le_mul_of_pos_right _ hpA
        omega
      · rcases List.mem_cons.mp h1 with heq | h2
        · obtain ⟨hru, hrv⟩ := Prod.mk.inj heq
          have : 4 * r₁ + 1 ≤ (4 * r₁ + 1) * 4 ^ α.bDepth := Nat.le_mul_of_pos_right _ hpA
          have : 4 * r₂ + 1 ≤ (4 * r₂ + 1) * 4 ^ α.bDepth := Nat.le_mul_of_pos_right _ hpA
          omega
        · rcases List.mem_append.mp h2 with hA | hB
          · exact bFormIsoPairs_bound α (by omega) (by omega) ha₁A ha₂A hA
          · exact bFormIsoPairs_bound β (by omega) (by omega) ha₁B ha₂B hB

private def BFormIsoStep (φ₁ φ₂ : BForm) (a : Nat) (P : List (Nat × Nat)) (u v : Nat) : Prop :=
  (bFormHeapTag φ₁ 1 u = .top ∧ bFormHeapTag φ₂ 1 v = .top) ∨
  (bFormHeapTag φ₁ 1 u = .bot ∧ bFormHeapTag φ₂ 1 v = .bot) ∨
  (∃ x, bFormHeapTag φ₁ 1 u = .var x ∧ bFormHeapTag φ₂ 1 v = .var x) ∨
  (bFormHeapTag φ₁ 1 u = .neg ∧ bFormHeapTag φ₂ 1 v = .neg ∧ u < a ∧ v < a ∧
    (2 * u, 2 * v) ∈ P) ∨
  (bFormHeapTag φ₁ 1 u = .and ∧ bFormHeapTag φ₂ 1 v = .and ∧ u < a ∧ v < a ∧
    (2 * u, 2 * v) ∈ P ∧ (2 * u + 1, 2 * v + 1) ∈ P) ∨
  (bFormHeapTag φ₁ 1 u = .or ∧ bFormHeapTag φ₂ 1 v = .or ∧ u < a ∧ v < a ∧
    (2 * u, 2 * v) ∈ P ∧ (2 * u + 1, 2 * v + 1) ∈ P)

private theorem BFormIsoStep.mono {φ₁ φ₂ : BForm} {a u v : Nat} {P Q : List (Nat × Nat)}
    (hsub : ∀ p ∈ P, p ∈ Q) (h : BFormIsoStep φ₁ φ₂ a P u v) : BFormIsoStep φ₁ φ₂ a Q u v := by
  rcases h with hh | hh | hh | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr (Or.inl hh))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, hsub _ h5⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, hsub _ h5, hsub _ h6⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, hsub _ h5, hsub _ h6⟩))))

/-- Head heap tag extracted from a `bFormSubtreeMatches` witness at `r`. -/
theorem bFormHeapTag_of_match {φ ψ : BForm} {r : Nat} (hr : 0 < r)
    (hm : bFormSubtreeMatches φ r ψ) :
    bFormHeapTag φ 1 r = (match ψ with
      | .top => .top | .bot => .bot | .var v => .var v | .neg _ => .neg
      | .and _ _ => .and | .or _ _ => .or | .imp _ _ => .or) := by
  dsimp only [bFormHeapTag]
  rw [bFormSubtreeMatches_self φ r hr hm, bFormHeapTagOpt_self ψ hr]
  cases ψ <;> rfl

/-- Structural one-step heap isomorphism invariant for `bFormIsoPairs`. -/
theorem bFormIsoPairs_prop : ∀ (ψ φ₁ φ₂ : BForm) {r₁ r₂ a u v : Nat},
    0 < r₁ → 0 < r₂ → (r₁ + 1) * 4 ^ ψ.bDepth ≤ a → (r₂ + 1) * 4 ^ ψ.bDepth ≤ a →
    bFormSubtreeMatches φ₁ r₁ ψ → bFormSubtreeMatches φ₂ r₂ ψ →
    (u, v) ∈ bFormIsoPairs ψ r₁ r₂ →
    BFormIsoStep φ₁ φ₂ a (bFormIsoPairs ψ r₁ r₂) u v
  | .top, φ₁, φ₂, _, _, _, u, v, hr₁, hr₂, _, _, hm₁, hm₂, h => by
      simp only [bFormIsoPairs, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨bFormHeapTag_of_match hr₁ hm₁, bFormHeapTag_of_match hr₂ hm₂⟩
  | .bot, φ₁, φ₂, _, _, _, u, v, hr₁, hr₂, _, _, hm₁, hm₂, h => by
      simp only [bFormIsoPairs, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨bFormHeapTag_of_match hr₁ hm₁, bFormHeapTag_of_match hr₂ hm₂⟩)
  | .var x, φ₁, φ₂, _, _, _, u, v, hr₁, hr₂, _, _, hm₁, hm₂, h => by
      simp only [bFormIsoPairs, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨x, bFormHeapTag_of_match hr₁ hm₁, bFormHeapTag_of_match hr₂ hm₂⟩))
  | .neg α, φ₁, φ₂, r₁, r₂, a, u, v, hr₁, hr₂, ha₁, ha₂, hm₁, hm₂, h => by
      have ha₁' : (2 * r₁ + 1) * 4 ^ α.bDepth ≤ a := by
        have h1 : 2 * r₁ + 1 ≤ (r₁ + 1) * 4 := by omega
        calc (2 * r₁ + 1) * 4 ^ α.bDepth ≤ (r₁ + 1) * 4 * 4 ^ α.bDepth :=
              Nat.mul_le_mul_right (4 ^ α.bDepth) h1
          _ = (r₁ + 1) * (4 * 4 ^ α.bDepth) := Nat.mul_assoc _ _ _
          _ ≤ a := by simpa only [BForm.bDepth, Nat.pow_succ, Nat.mul_comm _ 4] using ha₁
      have ha₂' : (2 * r₂ + 1) * 4 ^ α.bDepth ≤ a := by
        have h1 : 2 * r₂ + 1 ≤ (r₂ + 1) * 4 := by omega
        calc (2 * r₂ + 1) * 4 ^ α.bDepth ≤ (r₂ + 1) * 4 * 4 ^ α.bDepth :=
              Nat.mul_le_mul_right (4 ^ α.bDepth) h1
          _ = (r₂ + 1) * (4 * 4 ^ α.bDepth) := Nat.mul_assoc _ _ _
          _ ≤ a := by simpa only [BForm.bDepth, Nat.pow_succ, Nat.mul_comm _ 4] using ha₂
      rcases List.mem_cons.mp h with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hb := bFormIsoPairs_bound (.neg α) hr₁ hr₂ ha₁ ha₂ h
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨bFormHeapTag_of_match hr₁ hm₁, bFormHeapTag_of_match hr₂ hm₂, hb.2.1, hb.2.2.2,
           List.mem_cons_of_mem _ (head_mem_bFormIsoPairs α _ _)⟩)))
      · exact BFormIsoStep.mono (fun _ hx => List.mem_cons_of_mem _ hx)
          (bFormIsoPairs_prop α φ₁ φ₂ (by omega) (by omega) ha₁' ha₂'
            (bFormSubtreeMatches_neg hr₁ hm₁) (bFormSubtreeMatches_neg hr₂ hm₂) hmem)
  | .and α β, φ₁, φ₂, r₁, r₂, a, u, v, hr₁, hr₂, ha₁, ha₂, hm₁, hm₂, h => by
      have hpowA : 4 * 4 ^ α.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpowB : 4 * 4 ^ β.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have ha₁A : (2 * r₁ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 2 * r₁ + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₁)
      have ha₂A : (2 * r₂ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 2 * r₂ + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₂)
      have ha₁B : ((2 * r₁ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₁ + 1 + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₁)
      have ha₂B : ((2 * r₂ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₂ + 1 + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₂)
      dsimp only [bFormIsoPairs] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_cons.mp h1 with heq | h1'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hb := bFormIsoPairs_bound (.and α β) hr₁ hr₂ ha₁ ha₂ h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨bFormHeapTag_of_match hr₁ hm₁, bFormHeapTag_of_match hr₂ hm₂, hb.2.1, hb.2.2.2,
             List.mem_append_left _ (List.mem_cons_of_mem _ (head_mem_bFormIsoPairs α _ _)),
             List.mem_append_right _ (head_mem_bFormIsoPairs β _ _)⟩))))
        · exact BFormIsoStep.mono (fun _ hx => List.mem_append_left _ (List.mem_cons_of_mem _ hx))
            (bFormIsoPairs_prop α φ₁ φ₂ (by omega) (by omega) ha₁A ha₂A
              (bFormSubtreeMatches_andL hr₁ hm₁) (bFormSubtreeMatches_andL hr₂ hm₂) h1')
      · exact BFormIsoStep.mono (fun _ hx => List.mem_append_right _ hx)
          (bFormIsoPairs_prop β φ₁ φ₂ (by omega) (by omega) ha₁B ha₂B
            (bFormSubtreeMatches_andR hr₁ hm₁) (bFormSubtreeMatches_andR hr₂ hm₂) h2)
  | .or α β, φ₁, φ₂, r₁, r₂, a, u, v, hr₁, hr₂, ha₁, ha₂, hm₁, hm₂, h => by
      have hpowA : 4 * 4 ^ α.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpowB : 4 * 4 ^ β.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have ha₁A : (2 * r₁ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 2 * r₁ + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₁)
      have ha₂A : (2 * r₂ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 2 * r₂ + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₂)
      have ha₁B : ((2 * r₁ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₁ + 1 + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₁)
      have ha₂B : ((2 * r₂ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₂ + 1 + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₂)
      dsimp only [bFormIsoPairs] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_cons.mp h1 with heq | h1'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hb := bFormIsoPairs_bound (.or α β) hr₁ hr₂ ha₁ ha₂ h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨bFormHeapTag_of_match hr₁ hm₁, bFormHeapTag_of_match hr₂ hm₂, hb.2.1, hb.2.2.2,
             List.mem_append_left _ (List.mem_cons_of_mem _ (head_mem_bFormIsoPairs α _ _)),
             List.mem_append_right _ (head_mem_bFormIsoPairs β _ _)⟩))))
        · exact BFormIsoStep.mono (fun _ hx => List.mem_append_left _ (List.mem_cons_of_mem _ hx))
            (bFormIsoPairs_prop α φ₁ φ₂ (by omega) (by omega) ha₁A ha₂A
              (bFormSubtreeMatches_orL hr₁ hm₁) (bFormSubtreeMatches_orL hr₂ hm₂) h1')
      · exact BFormIsoStep.mono (fun _ hx => List.mem_append_right _ hx)
          (bFormIsoPairs_prop β φ₁ φ₂ (by omega) (by omega) ha₁B ha₂B
            (bFormSubtreeMatches_orR hr₁ hm₁) (bFormSubtreeMatches_orR hr₂ hm₂) h2)
  | .imp α β, φ₁, φ₂, r₁, r₂, a, u, v, hr₁, hr₂, ha₁, ha₂, hm₁, hm₂, h => by
      have hpowA : 4 * 4 ^ α.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpowB : 4 * 4 ^ β.bDepth ≤ 4 ^ (max α.bDepth β.bDepth + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have ha₁A : (4 * r₁ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 4 * r₁ + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₁)
      have ha₂A : (4 * r₂ + 1) * 4 ^ α.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ α.bDepth) (show 4 * r₂ + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowA) ha₂)
      have ha₁B : ((2 * r₁ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₁ + 1 + 1 ≤ (r₁ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₁)
      have ha₂B : ((2 * r₂ + 1) + 1) * 4 ^ β.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right (4 ^ β.bDepth) (show 2 * r₂ + 1 + 1 ≤ (r₂ + 1) * 4 by omega))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowB) ha₂)
      dsimp only [bFormIsoPairs] at h
      rcases List.mem_cons.mp h with heq | h1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hb := bFormIsoPairs_bound (.imp α β) hr₁ hr₂ ha₁ ha₂ h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨bFormHeapTag_of_match hr₁ hm₁, bFormHeapTag_of_match hr₂ hm₂, hb.2.1, hb.2.2.2,
           List.mem_cons_of_mem _ List.mem_cons_self,
           List.mem_cons_of_mem _ (List.mem_cons_of_mem _
             (List.mem_append_right _ (head_mem_bFormIsoPairs β _ _)))⟩))))
      · rcases List.mem_cons.mp h1 with heq | h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hb := bFormIsoPairs_bound (.imp α β) hr₁ hr₂ ha₁ ha₂ h
          have ht₁ := (bFormSubtreeMatches_imp_tag hr₁ ha₁ hm₁).2.2
          have ht₂ := (bFormSubtreeMatches_imp_tag hr₂ ha₂ hm₂).2.2
          have hhd : (2 * (2 * r₁), 2 * (2 * r₂)) ∈ bFormIsoPairs α (4 * r₁) (4 * r₂) := by
            simpa only [show 2 * (2 * r₁) = 4 * r₁ by omega, show 2 * (2 * r₂) = 4 * r₂ by omega] using
              head_mem_bFormIsoPairs α (4 * r₁) (4 * r₂)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht₁, ht₂, hb.2.1, hb.2.2.2,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hhd))⟩)))
        · rcases List.mem_append.mp h2 with hA | hB
          · exact BFormIsoStep.mono
              (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
              (bFormIsoPairs_prop α φ₁ φ₂ (by omega) (by omega) ha₁A ha₂A
                (bFormSubtreeMatches_impL hr₁ hm₁) (bFormSubtreeMatches_impL hr₂ hm₂) hA)
          · exact BFormIsoStep.mono
              (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
              (bFormIsoPairs_prop β φ₁ φ₂ (by omega) (by omega) ha₁B ha₂B
                (bFormSubtreeMatches_impR hr₁ hm₁) (bFormSubtreeMatches_impR hr₂ hm₂) hB)

/-- Flat 2D bit-table builder over `rows * cols` elements (`i * cols + j ↦ f i j`). -/
def nc1Tab2D (rows cols : Nat) (f : Nat → Nat → Bool) : Word :=
  (List.range (rows * cols)).map fun idx => f (idx / cols) (idx % cols)

/-- Total bit-length `rows * cols` of `nc1Tab2D`. -/
theorem nc1Tab2D_length (rows cols : Nat) (f : Nat → Nat → Bool) :
    (nc1Tab2D rows cols f).length = rows * cols := by
  simp only [nc1Tab2D, List.length_map, List.length_range]

/-- Flat 2D bit-table lookup correctness. -/
theorem nc1Tab2D_lookup {rows cols i j : Nat} (f : Nat → Nat → Bool)
    (hi : i < rows) (hj : j < cols) :
    OracleCircuit.lookup (nc1Tab2D rows cols f) (i * cols + j) = f i j := by
  have hbound : i * cols + j < rows * cols := by
    have h1 : (i + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hcol : 0 < cols := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hdiv : (i * cols + j) / cols = i := by
    rw [Nat.mul_comm i cols, Nat.mul_add_div hcol, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * cols + j) % cols = j := by
    rw [Nat.mul_comm i cols, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  dsimp only [nc1Tab2D, OracleCircuit.lookup]
  rw [List.getElem?_map, List.getElem?_range hbound, Option.map_some, Option.getD_some, hdiv, hmod]

/-- Flat 3D bit-table builder (`((i * d2 + j) * d3 + k) ↦ f i j k`). -/
def nc1Tab3D (d1 d2 d3 : Nat) (f : Nat → Nat → Nat → Bool) : Word :=
  nc1Tab2D (d1 * d2) d3 fun ij k => f (ij / d2) (ij % d2) k

/-- Total bit-length `d1 * d2 * d3` of `nc1Tab3D`. -/
theorem nc1Tab3D_length (d1 d2 d3 : Nat) (f : Nat → Nat → Nat → Bool) :
    (nc1Tab3D d1 d2 d3 f).length = d1 * d2 * d3 := by
  dsimp only [nc1Tab3D]; rw [nc1Tab2D_length]

/-- Flat 3D bit-table lookup correctness. -/
theorem nc1Tab3D_lookup {d1 d2 d3 i j k : Nat} (f : Nat → Nat → Nat → Bool)
    (hi : i < d1) (hj : j < d2) (hk : k < d3) :
    OracleCircuit.lookup (nc1Tab3D d1 d2 d3 f) ((i * d2 + j) * d3 + k) = f i j k := by
  have hij : i * d2 + j < d1 * d2 := by
    have h1 : (i + 1) * d2 ≤ d1 * d2 := Nat.mul_le_mul_right d2 hi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hd2 : 0 < d2 := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hdiv : (i * d2 + j) / d2 = i := by
    rw [Nat.mul_comm i d2, Nat.mul_add_div hd2, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * d2 + j) % d2 = j := by
    rw [Nat.mul_comm i d2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  dsimp only [nc1Tab3D]
  rw [nc1Tab2D_lookup _ hij hk, hdiv, hmod]

/-- Tagged binary conjunction tree mirroring `BalTree` while retaining clause indices. -/
inductive CNFIdxTree where
  | leaf (idx : Nat)
  | node (l r : CNFIdxTree)
  deriving DecidableEq, Repr

/-- Maps an indexed tree into a concrete `BalTree` via `f : Nat → BForm`. -/
def CNFIdxTree.toBalTree (f : Nat → BForm) : CNFIdxTree → BalTree
  | .leaf i => .leaf (f i)
  | .node l r => .node (l.toBalTree f) (r.toBalTree f)

/-- Pushes a tagged tree into a binary-counter forest matching `forestPushTree`. -/
def cnfForestPushTree : CNFIdxTree → List (Option CNFIdxTree) → List (Option CNFIdxTree)
  | t, [] => [some t]
  | t, none :: rest => some t :: rest
  | t, some u :: rest => none :: cnfForestPushTree (.node u t) rest

/-- Builds the balanced index forest corresponding to `balAndForest`. -/
def cnfBalIdxForest (idxs : List Nat) : List (Option CNFIdxTree) :=
  idxs.foldl (fun F i => cnfForestPushTree (.leaf i) F) []

private theorem cnfForestPushTree_toBal (f : Nat → BForm) (t : CNFIdxTree)
    (F : List (Option CNFIdxTree)) :
    (cnfForestPushTree t F).map (Option.map (CNFIdxTree.toBalTree f)) =
      forestPushTree (t.toBalTree f) (F.map (Option.map (CNFIdxTree.toBalTree f))) := by
  induction F generalizing t with
  | nil => rfl
  | cons slot rest ih =>
      cases slot with
      | none => rfl
      | some u =>
          dsimp only [cnfForestPushTree, List.map_cons, Option.map_some, forestPushTree]
          exact congrArg (none :: ·) (ih (.node u t))

/-- Equivalence between indexed forest and `balAndForest`. -/
theorem cnfBalIdxForest_toBal (f : Nat → BForm) (idxs : List Nat) :
    (cnfBalIdxForest idxs).map (Option.map (CNFIdxTree.toBalTree f)) =
      balAndForest (idxs.map f) := by
  dsimp only [cnfBalIdxForest, balAndForest]
  have aux : ∀ (xs : List Nat) (acc : List (Option CNFIdxTree)),
      (xs.foldl (fun F i => cnfForestPushTree (.leaf i) F) acc).map
        (Option.map (CNFIdxTree.toBalTree f)) =
      (xs.map f).foldl (fun F x => forestPush x F)
        (acc.map (Option.map (CNFIdxTree.toBalTree f))) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, forestPush]
        rw [ih, cnfForestPushTree_toBal]; rfl
  exact aux idxs []

/-- Collects all `(clauseIdx, heapAddr)` pairs from a `CNFIdxTree` rooted at `r`. -/
def cnfTreeLeafAddrs (r : Nat) : CNFIdxTree → List (Nat × Nat)
  | .leaf i => [(i, r)]
  | .node l rt => cnfTreeLeafAddrs (2 * r) l ++ cnfTreeLeafAddrs (2 * r + 1) rt

/-- Collects all `.and` internal heap addresses inside a `CNFIdxTree` rooted at `r`. -/
def cnfTreeAndAddrs (r : Nat) : CNFIdxTree → List Nat
  | .leaf _ => []
  | .node l rt => r :: (cnfTreeAndAddrs (2 * r) l ++ cnfTreeAndAddrs (2 * r + 1) rt)

/-- Collects all `(clauseIdx, heapAddr)` pairs from a `CNFIdxTree` forest rooted at `r`. -/
def cnfForestLeafAddrs (r : Nat) : List (Option CNFIdxTree) → List (Nat × Nat)
  | [] => []
  | none :: rest => cnfForestLeafAddrs r rest
  | some t :: rest => cnfTreeLeafAddrs (2 * r) t ++ cnfForestLeafAddrs (2 * r + 1) rest

/-- Collects all `.and` internal heap addresses from a `CNFIdxTree` forest rooted at `r`. -/
def cnfForestAndAddrs (r : Nat) : List (Option CNFIdxTree) → List Nat
  | [] => []
  | none :: rest => cnfForestAndAddrs r rest
  | some t :: rest => r :: (cnfTreeAndAddrs (2 * r) t ++ cnfForestAndAddrs (2 * r + 1) rest)

/-- Collects the terminating `.top` heap address of a `CNFIdxTree` forest rooted at `r`. -/
def cnfForestTopAddrs (r : Nat) : List (Option CNFIdxTree) → List Nat
  | [] => [r]
  | none :: rest => cnfForestTopAddrs r rest
  | some _ :: rest => cnfForestTopAddrs (2 * r + 1) rest

/-- Clause index list held inside a `CNFIdxTree`. -/
def cnfTreeLeaves : CNFIdxTree → List Nat
  | .leaf i => [i]
  | .node l rt => cnfTreeLeaves l ++ cnfTreeLeaves rt

/-- Clause index list held inside a `CNFIdxTree` forest. -/
def cnfForestLeaves : List (Option CNFIdxTree) → List Nat
  | [] => []
  | none :: rest => cnfForestLeaves rest
  | some t :: rest => cnfTreeLeaves t ++ cnfForestLeaves rest

private theorem cnfTreeLeafAddrs_fst (t : CNFIdxTree) (r : Nat) :
    (cnfTreeLeafAddrs r t).map Prod.fst = cnfTreeLeaves t := by
  induction t generalizing r with
  | leaf _ => rfl
  | node l rt ihl ihr => simp [cnfTreeLeafAddrs, cnfTreeLeaves, List.map_append, ihl, ihr]

private theorem cnfForestLeafAddrs_fst (F : List (Option CNFIdxTree)) (r : Nat) :
    (cnfForestLeafAddrs r F).map Prod.fst = cnfForestLeaves F := by
  induction F generalizing r with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | none => exact ih r
      | some t => simp [cnfForestLeafAddrs, cnfForestLeaves, List.map_append, cnfTreeLeafAddrs_fst, ih]

private theorem cnfForestPushTree_leaves_perm (t : CNFIdxTree) (F : List (Option CNFIdxTree)) :
    (cnfForestLeaves (cnfForestPushTree t F)).Perm (cnfTreeLeaves t ++ cnfForestLeaves F) := by
  induction F generalizing t with
  | nil => simp [cnfForestPushTree, cnfForestLeaves]
  | cons s rest ih =>
      cases s with
      | none => simp [cnfForestPushTree, cnfForestLeaves]
      | some u =>
          dsimp only [cnfForestPushTree, cnfForestLeaves]
          refine (ih (.node u t)).trans ?_
          dsimp only [cnfTreeLeaves]
          rw [← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm

private theorem cnfBalIdxForest_leaves_perm (idxs : List Nat) :
    (cnfForestLeaves (cnfBalIdxForest idxs)).Perm idxs := by
  dsimp only [cnfBalIdxForest]
  have aux : ∀ (xs : List Nat) (acc : List (Option CNFIdxTree)),
      (cnfForestLeaves (xs.foldl (fun F i => cnfForestPushTree (.leaf i) F) acc)).Perm
        (xs ++ cnfForestLeaves acc) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.cons_append]
        have hp := cnfForestPushTree_leaves_perm (.leaf x) acc
        refine (ih (cnfForestPushTree (.leaf x) acc)).trans ?_
        refine (List.Perm.append_left xs hp).trans ?_
        simpa only [cnfTreeLeaves, List.singleton_append] using
          (List.perm_middle : List.Perm (xs ++ (x :: cnfForestLeaves acc)) (x :: (xs ++ cnfForestLeaves acc)))
  simpa [cnfForestLeaves, List.append_nil] using aux idxs []

/-- Each clause index `i < C` appears at a unique heap address in `cnfBalIdxForest (List.range C)`. -/
theorem cnfForestLeafAddrs_unique (C : Nat) (i : Nat) (hi : i < C) :
    ∃ m : Nat, (i, m) ∈ cnfForestLeafAddrs 2 (cnfBalIdxForest (List.range C)) ∧
      ∀ m₂, (i, m₂) ∈ cnfForestLeafAddrs 2 (cnfBalIdxForest (List.range C)) → m₂ = m := by
  let pairs := cnfForestLeafAddrs 2 (cnfBalIdxForest (List.range C))
  have hperm : (pairs.map Prod.fst).Perm (List.range C) := by
    dsimp only [pairs]; rw [cnfForestLeafAddrs_fst]; exact cnfBalIdxForest_leaves_perm _
  have hnodup : (pairs.map Prod.fst).Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hmemF : i ∈ pairs.map Prod.fst := hperm.mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨⟨i', m⟩, hm, hi_eq⟩ := List.mem_map.mp hmemF
  dsimp only at hi_eq; subst hi_eq
  refine ⟨m, hm, fun m₂ hm₂ => ?_⟩
  have hsame : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup →
      (i', m) ∈ l → (i', m₂) ∈ l → m₂ = m := by
    intro l hnd h1 h2
    induction l with
    | nil => cases h1
    | cons p ps ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp h1 with rfl | h1'
        · rcases List.mem_cons.mp h2 with h2eq | h2'
          · exact (Prod.mk.inj h2eq).2
          · exact absurd (List.mem_map.mpr ⟨(i', m₂), h2', rfl⟩) hnd.1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact absurd (List.mem_map.mpr ⟨(i', m), h1', rfl⟩) hnd.1
          · exact ih hnd.2 h1' h2'
  exact hsame pairs hnodup hm hm₂

/-- Any leaf pair `(i, m)` in `cnfBalIdxForest (List.range C)` satisfies `i < C`. -/
theorem cnfForestLeafAddrs_mem_lt (C i m : Nat)
    (hm : (i, m) ∈ cnfForestLeafAddrs 2 (cnfBalIdxForest (List.range C))) : i < C := by
  have hperm := cnfBalIdxForest_leaves_perm (List.range C)
  have hf := cnfForestLeafAddrs_fst (cnfBalIdxForest (List.range C)) 2
  have him : i ∈ List.range C := hperm.mem_iff.mp (hf ▸ List.mem_map.mpr ⟨(i, m), hm, rfl⟩)
  exact List.mem_range.mp him

private theorem cnfTreeAddrs_root (t : CNFIdxTree) (r : Nat) :
    r ∈ cnfTreeAndAddrs r t ∨ ∃ p ∈ cnfTreeLeafAddrs r t, p.2 = r := by
  cases t with
  | leaf i => exact Or.inr ⟨(i, r), List.mem_cons_self, rfl⟩
  | node _ _ => exact Or.inl List.mem_cons_self

/-- Root `r` of a `CNFIdxTree` forest lies in top, internal-and, or leaf addresses. -/
theorem cnfForestAddrs_root (F : List (Option CNFIdxTree)) (r : Nat) :
    r ∈ cnfForestTopAddrs r F ∨ r ∈ cnfForestAndAddrs r F ∨ ∃ p ∈ cnfForestLeafAddrs r F, p.2 = r := by
  induction F with
  | nil => exact Or.inl List.mem_cons_self
  | cons s rest ih =>
      cases s with
      | none => exact ih
      | some t => exact Or.inr (Or.inl List.mem_cons_self)

private theorem cnfTreeAddrs_props (f : Nat → BForm) (φ : BForm) (a : Nat) :
    ∀ (t : CNFIdxTree) (r : Nat),
      0 < r → (r + 1) * 4 ^ (t.toBalTree f).toForm.bDepth ≤ a →
      bFormSubtreeMatches φ r (t.toBalTree f).toForm →
      (∀ p ∈ cnfTreeLeafAddrs r t,
        0 < p.2 ∧ (p.2 + 1) * 4 ^ (f p.1).bDepth ≤ a ∧ bFormSubtreeMatches φ p.2 (f p.1)) ∧
      (∀ m ∈ cnfTreeAndAddrs r t,
        0 < m ∧ m < a ∧ bFormHeapTag φ 1 m = .and ∧
        (2 * m ∈ cnfTreeAndAddrs r t ∨ ∃ p ∈ cnfTreeLeafAddrs r t, p.2 = 2 * m) ∧
        (2 * m + 1 ∈ cnfTreeAndAddrs r t ∨ ∃ p ∈ cnfTreeLeafAddrs r t, p.2 = 2 * m + 1))
  | .leaf i, r, hr, ha, hm => by
      refine ⟨fun p hp => ?_, fun _ hm' => nomatch hm'⟩
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨hr, ha, hm⟩
  | .node l rt, r, hr, ha, hm => by
      have hL_f : (l.toBalTree f).toForm.bDepth + 1 ≤ (CNFIdxTree.node l rt |>.toBalTree f).toForm.bDepth := by
        dsimp only [CNFIdxTree.toBalTree, BalTree.toForm, BForm.bDepth]; omega
      have hR_f : (rt.toBalTree f).toForm.bDepth + 1 ≤ (CNFIdxTree.node l rt |>.toBalTree f).toForm.bDepth := by
        dsimp only [CNFIdxTree.toBalTree, BalTree.toForm, BForm.bDepth]; omega
      have hpowL : 4 * 4 ^ (l.toBalTree f).toForm.bDepth ≤
          4 ^ (CNFIdxTree.node l rt |>.toBalTree f).toForm.bDepth := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hL_f
      have hpowR : 4 * 4 ^ (rt.toBalTree f).toForm.bDepth ≤
          4 ^ (CNFIdxTree.node l rt |>.toBalTree f).toForm.bDepth := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hR_f
      have haL : (2 * r + 1) * 4 ^ (l.toBalTree f).toForm.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 ≤ (r + 1) * 4))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowL) ha)
      have haR : ((2 * r + 1) + 1) * 4 ^ (rt.toBalTree f).toForm.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 + 1 ≤ (r + 1) * 4))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowR) ha)
      have hp := pow4_pos (CNFIdxTree.node l rt |>.toBalTree f).toForm.bDepth
      have hra : r < a := by
        have : r + 1 ≤ (r + 1) * 4 ^ (CNFIdxTree.node l rt |>.toBalTree f).toForm.bDepth :=
          Nat.le_mul_of_pos_right _ hp
        omega
      have ihL := cnfTreeAddrs_props f φ a l (2 * r) (by omega) haL (bFormSubtreeMatches_andL hr hm)
      have ihR := cnfTreeAddrs_props f φ a rt (2 * r + 1) (by omega) haR (bFormSubtreeMatches_andR hr hm)
      refine ⟨fun p hp => ?_, fun m hm' => ?_⟩
      · rcases List.mem_append.mp hp with h1 | h2
        · exact ihL.1 p h1
        · exact ihR.1 p h2
      · rcases List.mem_cons.mp hm' with rfl | hrest
        · refine ⟨hr, hra, bFormHeapTag_of_match hr hm, ?_, ?_⟩
          · rcases cnfTreeAddrs_root l (2 * m) with h1 | ⟨p, hp1, hp2⟩
            · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h1))
            · exact Or.inr ⟨p, List.mem_append_left _ hp1, hp2⟩
          · rcases cnfTreeAddrs_root rt (2 * m + 1) with h1 | ⟨p, hp1, hp2⟩
            · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h1))
            · exact Or.inr ⟨p, List.mem_append_right _ hp1, hp2⟩
        · rcases List.mem_append.mp hrest with h1 | h2
          · obtain ⟨h0, hlt, htag, hc1, hc2⟩ := ihL.2 m h1
            refine ⟨h0, hlt, htag, ?_, ?_⟩
            · rcases hc1 with ca | ⟨p, cp, ceq⟩
              · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ ca))
              · exact Or.inr ⟨p, List.mem_append_left _ cp, ceq⟩
            · rcases hc2 with ca | ⟨p, cp, ceq⟩
              · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ ca))
              · exact Or.inr ⟨p, List.mem_append_left _ cp, ceq⟩
          · obtain ⟨h0, hlt, htag, hc1, hc2⟩ := ihR.2 m h2
            refine ⟨h0, hlt, htag, ?_, ?_⟩
            · rcases hc1 with ca | ⟨p, cp, ceq⟩
              · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ ca))
              · exact Or.inr ⟨p, List.mem_append_right _ cp, ceq⟩
            · rcases hc2 with ca | ⟨p, cp, ceq⟩
              · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ ca))
              · exact Or.inr ⟨p, List.mem_append_right _ cp, ceq⟩

/-- Heap invariants for `cnfForestTopAddrs`, `cnfForestLeafAddrs`, and `cnfForestAndAddrs`. -/
theorem cnfForestAddrs_props (f : Nat → BForm) (φ : BForm) (a : Nat) :
    ∀ (F : List (Option CNFIdxTree)) (r : Nat),
      0 < r → (r + 1) * 4 ^ (forestForm (F.map (Option.map (CNFIdxTree.toBalTree f)))).bDepth ≤ a →
      bFormSubtreeMatches φ r (forestForm (F.map (Option.map (CNFIdxTree.toBalTree f)))) →
      (∀ m ∈ cnfForestTopAddrs r F, 0 < m ∧ m < a ∧ bFormHeapTag φ 1 m = .top) ∧
      (∀ p ∈ cnfForestLeafAddrs r F,
        0 < p.2 ∧ (p.2 + 1) * 4 ^ (f p.1).bDepth ≤ a ∧ bFormSubtreeMatches φ p.2 (f p.1)) ∧
      (∀ m ∈ cnfForestAndAddrs r F,
        0 < m ∧ m < a ∧ bFormHeapTag φ 1 m = .and ∧
        (2 * m ∈ cnfForestTopAddrs r F ∨ 2 * m ∈ cnfForestAndAddrs r F ∨
          ∃ p ∈ cnfForestLeafAddrs r F, p.2 = 2 * m) ∧
        (2 * m + 1 ∈ cnfForestTopAddrs r F ∨ 2 * m + 1 ∈ cnfForestAndAddrs r F ∨
          ∃ p ∈ cnfForestLeafAddrs r F, p.2 = 2 * m + 1))
  | [], r, hr, ha, hm => by
      have h0 : r + 1 ≤ a := by
        simpa only [List.map_nil, forestForm, BForm.bDepth, Nat.pow_zero, Nat.mul_one] using ha
      refine ⟨fun m hm' => ?_, fun _ h => ?_, fun _ h => ?_⟩
      · rw [List.mem_singleton.mp hm']
        exact ⟨hr, by omega, bFormHeapTag_of_match hr hm⟩
      · simp [cnfForestLeafAddrs] at h
      · simp [cnfForestAndAddrs] at h
  | none :: rest, r, hr, ha, hm => cnfForestAddrs_props f φ a rest r hr ha hm
  | some t :: rest, r, hr, ha, hm => by
      let restF := forestForm (rest.map (Option.map (CNFIdxTree.toBalTree f)))
      have hT_f : (t.toBalTree f).toForm.bDepth + 1 ≤ (BForm.and (t.toBalTree f).toForm restF).bDepth := by
        dsimp only [BForm.bDepth]; omega
      have hR_f : restF.bDepth + 1 ≤ (BForm.and (t.toBalTree f).toForm restF).bDepth := by
        dsimp only [BForm.bDepth]; omega
      have hpowT : 4 * 4 ^ (t.toBalTree f).toForm.bDepth ≤
          4 ^ (BForm.and (t.toBalTree f).toForm restF).bDepth := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hT_f
      have hpowR : 4 * 4 ^ restF.bDepth ≤ 4 ^ (BForm.and (t.toBalTree f).toForm restF).bDepth := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hR_f
      have ha' : (r + 1) * 4 ^ (BForm.and (t.toBalTree f).toForm restF).bDepth ≤ a := ha
      have haT : (2 * r + 1) * 4 ^ (t.toBalTree f).toForm.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 ≤ (r + 1) * 4))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowT) ha')
      have haR : ((2 * r + 1) + 1) * 4 ^ restF.bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 + 1 ≤ (r + 1) * 4))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowR) ha')
      have hp := pow4_pos (BForm.and (t.toBalTree f).toForm restF).bDepth
      have hra : r < a := by
        have : r + 1 ≤ (r + 1) * 4 ^ (BForm.and (t.toBalTree f).toForm restF).bDepth :=
          Nat.le_mul_of_pos_right _ hp
        omega
      have htProp := cnfTreeAddrs_props f φ a t (2 * r) (by omega) haT (bFormSubtreeMatches_andL hr hm)
      have ih := cnfForestAddrs_props f φ a rest (2 * r + 1) (by omega) haR (bFormSubtreeMatches_andR hr hm)
      refine ⟨ih.1, fun p hp' => ?_, fun m hm' => ?_⟩
      · rcases List.mem_append.mp hp' with h1 | h2
        · exact htProp.1 p h1
        · exact ih.2.1 p h2
      · rcases List.mem_cons.mp hm' with rfl | hrest
        · refine ⟨hr, hra, bFormHeapTag_of_match hr hm, ?_, ?_⟩
          · rcases cnfTreeAddrs_root t (2 * m) with h1 | ⟨p, hp1, hp2⟩
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h1)))
            · exact Or.inr (Or.inr ⟨p, List.mem_append_left _ hp1, hp2⟩)
          · rcases cnfForestAddrs_root rest (2 * m + 1) with h1 | h2 | ⟨p, hp1, hp2⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h2)))
            · exact Or.inr (Or.inr ⟨p, List.mem_append_right _ hp1, hp2⟩)
        · rcases List.mem_append.mp hrest with h1 | h2
          · obtain ⟨h0, hlt, htag, hc1, hc2⟩ := htProp.2 m h1
            refine ⟨h0, hlt, htag, ?_, ?_⟩
            · rcases hc1 with ca | ⟨p, cp, ceq⟩
              · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ ca)))
              · exact Or.inr (Or.inr ⟨p, List.mem_append_left _ cp, ceq⟩)
            · rcases hc2 with ca | ⟨p, cp, ceq⟩
              · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ ca)))
              · exact Or.inr (Or.inr ⟨p, List.mem_append_left _ cp, ceq⟩)
          · obtain ⟨h0, hlt, htag, hc1, hc2⟩ := ih.2.2 m h2
            refine ⟨h0, hlt, htag, ?_, ?_⟩
            · rcases hc1 with ct | ca | ⟨p, cp, ceq⟩
              · exact Or.inl ct
              · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ ca)))
              · exact Or.inr (Or.inr ⟨p, List.mem_append_right _ cp, ceq⟩)
            · rcases hc2 with ct | ca | ⟨p, cp, ceq⟩
              · exact Or.inl ct
              · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ ca)))
              · exact Or.inr (Or.inr ⟨p, List.mem_append_right _ cp, ceq⟩)

/-- Collects all `(inClauseAddrs, orNodeAddrs, litAddrs)` for a balanced clause `balOr (C.map litToBForm)`
rooted at heap address `r`. -/
def balOrAddrs {n : Nat} (r : Nat) : List (Lit n) → List Nat × List Nat × List (Nat × Lit n)
  | [] => ([r], [], [])
  | [l] => ([r], [], [(r, l)])
  | l₁ :: l₂ :: rest =>
      let cs := l₁ :: l₂ :: rest
      let half := cs.length / 2
      let (inL, oL, aL) := balOrAddrs (2 * r) (cs.take half)
      let (inR, oR, aR) := balOrAddrs (2 * r + 1) (cs.drop half)
      (r :: (inL ++ inR), r :: (oL ++ oR), aL ++ aR)
termination_by cs => cs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Balanced-clause heap address invariants for `balOrAddrs`. -/
theorem balOrAddrs_props {n : Nat} (φ : BForm) (a : Nat) :
    ∀ (cs : List (Lit n)) (r : Nat),
      0 < r → (r + 1) * 4 ^ (clauseToBalBForm cs).bDepth ≤ a →
      bFormSubtreeMatches φ r (clauseToBalBForm cs) →
      r ∈ (balOrAddrs r cs).1 ∧
      (∀ m ∈ (balOrAddrs r cs).1, r ≤ m ∧
        (m ≠ r → 2 ≤ m ∧ ∃ p < m, (m = 2 * p ∨ m = 2 * p + 1) ∧
          p < a ∧ p ∈ (balOrAddrs r cs).1 ∧ bFormHeapTag φ 1 p = .or)) ∧
      (∀ l ∈ cs, ∃ m, 0 < m ∧ (m + 1) * 4 ^ (litToBForm l).bDepth ≤ a ∧
        m ∈ (balOrAddrs r cs).1 ∧ bFormSubtreeMatches φ m (litToBForm l))
  | [], r, _, _, _ => by
      rw [balOrAddrs.eq_def]
      refine ⟨List.mem_cons_self, fun m hm => ?_, fun _ hl => nomatch hl⟩
      rw [List.mem_singleton.mp hm]
      exact ⟨Nat.le_refl _, fun hne => absurd rfl hne⟩
  | [l], r, hr, ha, hm => by
      rw [balOrAddrs.eq_def]
      refine ⟨List.mem_cons_self, fun m hm' => ?_, fun l' hl => ?_⟩
      · rw [List.mem_singleton.mp hm']
        exact ⟨Nat.le_refl _, fun hne => absurd rfl hne⟩
      · rw [List.mem_singleton.mp hl]
        refine ⟨r, hr, ?_, List.mem_cons_self, ?_⟩
        · simpa only [clauseToBalBForm, List.map_cons, List.map_nil, balOr] using ha
        · simpa only [clauseToBalBForm, List.map_cons, List.map_nil, balOr] using hm
  | l₁ :: l₂ :: rest, r, hr, ha, hm => by
      let cs := l₁ :: l₂ :: rest
      let half := cs.length / 2
      let L := cs.take half
      let R := cs.drop half
      have hcsEq : cs.map litToBForm = litToBForm l₁ :: litToBForm l₂ :: rest.map litToBForm := rfl
      have hbalEq : clauseToBalBForm cs =
          .or (clauseToBalBForm L) (clauseToBalBForm R) := by
        dsimp only [clauseToBalBForm]
        rw [hcsEq, balOr.eq_def]
        dsimp only
        rw [← hcsEq, List.length_map, List.map_take, List.map_drop]
      rw [hbalEq] at ha hm
      have hL_f : (clauseToBalBForm L).bDepth + 1 ≤
          (BForm.or (clauseToBalBForm L) (clauseToBalBForm R)).bDepth := by
        dsimp only [BForm.bDepth]; omega
      have hR_f : (clauseToBalBForm R).bDepth + 1 ≤
          (BForm.or (clauseToBalBForm L) (clauseToBalBForm R)).bDepth := by
        dsimp only [BForm.bDepth]; omega
      have hpowL : 4 * 4 ^ (clauseToBalBForm L).bDepth ≤
          4 ^ (BForm.or (clauseToBalBForm L) (clauseToBalBForm R)).bDepth := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hL_f
      have hpowR : 4 * 4 ^ (clauseToBalBForm R).bDepth ≤
          4 ^ (BForm.or (clauseToBalBForm L) (clauseToBalBForm R)).bDepth := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hR_f
      have haL : (2 * r + 1) * 4 ^ (clauseToBalBForm L).bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 ≤ (r + 1) * 4))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowL) ha)
      have haR : ((2 * r + 1) + 1) * 4 ^ (clauseToBalBForm R).bDepth ≤ a := Nat.le_trans
        (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 + 1 ≤ (r + 1) * 4))
        (Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpowR) ha)
      have hra : r < a := by
        have hp := pow4_pos (BForm.or (clauseToBalBForm L) (clauseToBalBForm R)).bDepth
        have : r + 1 ≤ (r + 1) * 4 ^ (BForm.or (clauseToBalBForm L) (clauseToBalBForm R)).bDepth :=
          Nat.le_mul_of_pos_right _ hp
        omega
      have ihL := balOrAddrs_props φ a L (2 * r) (by omega) haL (bFormSubtreeMatches_orL hr hm)
      have ihR := balOrAddrs_props φ a R (2 * r + 1) (by omega) haR (bFormSubtreeMatches_orR hr hm)
      have hEqRec : (balOrAddrs r (l₁ :: l₂ :: rest)).1 =
          r :: ((balOrAddrs (2 * r) L).1 ++ (balOrAddrs (2 * r + 1) R).1) := by
        rw [balOrAddrs.eq_def]
      rw [hEqRec]
      refine ⟨List.mem_cons_self, fun m hm' => ?_, fun l hl => ?_⟩
      · rcases List.mem_cons.mp hm' with rfl | hrest
        · exact ⟨Nat.le_refl _, fun hne => absurd rfl hne⟩
        · rcases List.mem_append.mp hrest with h1 | h2
          · obtain ⟨hm2r, hne⟩ := ihL.2.1 m h1
            refine ⟨by omega, fun _ => ?_⟩
            by_cases hme : m = 2 * r
            · subst hme
              exact ⟨by omega, r, by omega, Or.inl rfl, hra, List.mem_cons_self, bFormHeapTag_of_match hr hm⟩
            · obtain ⟨h2m, p, hpm, hpar, hpa, hpin, hptag⟩ := hne hme
              exact ⟨h2m, p, hpm, hpar, hpa, List.mem_cons_of_mem _ (List.mem_append_left _ hpin), hptag⟩
          · obtain ⟨hm2r, hne⟩ := ihR.2.1 m h2
            refine ⟨by omega, fun _ => ?_⟩
            by_cases hme : m = 2 * r + 1
            · subst hme
              exact ⟨by omega, r, by omega, Or.inr rfl, hra, List.mem_cons_self, bFormHeapTag_of_match hr hm⟩
            · obtain ⟨h2m, p, hpm, hpar, hpa, hpin, hptag⟩ := hne hme
              exact ⟨h2m, p, hpm, hpar, hpa, List.mem_cons_of_mem _ (List.mem_append_right _ hpin), hptag⟩
      · have hsplit : cs = L ++ R := (List.take_append_drop half cs).symm
        have hl' : l ∈ L ++ R := hsplit ▸ hl
        rcases List.mem_append.mp hl' with h1 | h2
        · obtain ⟨m, hm0, hma, hmin, hmSub⟩ := ihL.2.2 l h1
          exact ⟨m, hm0, hma, List.mem_cons_of_mem _ (List.mem_append_left _ hmin), hmSub⟩
        · obtain ⟨m, hm0, hma, hmin, hmSub⟩ := ihR.2.2 l h2
          exact ⟨m, hm0, hma, List.mem_cons_of_mem _ (List.mem_append_right _ hmin), hmSub⟩
termination_by cs => cs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Range-indexed map of clauses equals `cnf.map clauseToBalBForm`. -/
theorem cnf_map_eq_range {n : Nat} (cnf : CNF n) :
    (List.range cnf.length).map (fun i => clauseToBalBForm (cnf.getD i [])) =
      cnf.map clauseToBalBForm := by
  refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < cnf.length := by simpa using h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Heap parameter `a = max 64 (2 * 4 ^ π.dagMaxDepth)` for balanced-heap encoding of `π`. -/
def nc1HeapA {φ : BForm} (π : DAGFregeProof φ) : Nat :=
  max 64 (2 * 4 ^ π.dagMaxDepth)

/-- Numeric environment encoding dimensions `(n, |cnf|, a, M)` of a `DAGFregeProof`. -/
def nc1EncodeRho {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) : Nat → Nat
  | 0 => n
  | 1 => cnf.length
  | 2 => nc1HeapA π
  | 3 => π.steps.length
  | _ => 0

/-- Formula attached to step `t` of `steps`, defaulting to `.top`. -/
def nc1StepForm (steps : List DAGStep) (t : Nat) : BForm :=
  (steps.getD t (.ax .axTop)).formula

/-- Rule-tag predicate checking rule `r ∈ {10..23}` on a `DAGStep`. -/
def nc1RuleTagBool (r : Nat) : DAGStep → Bool
  | .ax (.axK _ _) => decide (r = nsAxK)
  | .ax (.axS _ _ _) => decide (r = nsAxS)
  | .ax .axTop => decide (r = nsAxTop)
  | .ax (.axBotE _) => decide (r = nsAxBotE)
  | .ax (.axNegI _) => decide (r = nsAxNegI)
  | .ax (.axNegE _) => decide (r = nsAxNegE)
  | .ax (.axDNE _) => decide (r = nsAxDNE)
  | .ax (.axAndI _ _) => decide (r = nsAxAndI)
  | .ax (.axAndEL _ _) => decide (r = nsAxAndEL)
  | .ax (.axAndER _ _) => decide (r = nsAxAndER)
  | .ax (.axOrIL _ _) => decide (r = nsAxOrIL)
  | .ax (.axOrIR _ _) => decide (r = nsAxOrIR)
  | .ax (.axOrE _ _ _) => decide (r = nsAxOrE)
  | .mp _ _ _ => decide (r = nsMP)

/-- Subtree isomorphism witness list for step `t` and witness slot `slot ∈ {0..3}`. -/
def nc1StepIsoList (steps : List DAGStep) (t slot : Nat) : List (Nat × Nat) :=
  match steps.getD t (.ax .axTop) with
  | .ax (.axK φ _) => if slot = 0 then bFormIsoPairs φ 4 7 else []
  | .ax (.axS φ ψ χ) =>
      match slot with
      | 0 => bFormIsoPairs φ 16 48 | 1 => bFormIsoPairs φ 48 28
      | 2 => bFormIsoPairs ψ 36 25 | 3 => bFormIsoPairs χ 19 15 | _ => []
  | .ax .axTop | .ax (.axBotE _) => []
  | .ax (.axNegI φ) => if slot = 0 then bFormIsoPairs φ 16 6 else []
  | .ax (.axNegE φ) => if slot = 0 then bFormIsoPairs φ 8 12 else []
  | .ax (.axDNE φ) => if slot = 0 then bFormIsoPairs φ 16 3 else []
  | .ax (.axAndI φ ψ) =>
      match slot with | 0 => bFormIsoPairs φ 4 14 | 1 => bFormIsoPairs ψ 12 15 | _ => []
  | .ax (.axAndEL φ _) => if slot = 0 then bFormIsoPairs φ 8 3 else []
  | .ax (.axAndER _ ψ) => if slot = 0 then bFormIsoPairs ψ 9 3 else []
  | .ax (.axOrIL φ _) => if slot = 0 then bFormIsoPairs φ 4 6 else []
  | .ax (.axOrIR _ ψ) => if slot = 0 then bFormIsoPairs ψ 4 7 else []
  | .ax (.axOrE φ ψ χ) =>
      match slot with
      | 0 => bFormIsoPairs φ 16 56 | 1 => bFormIsoPairs ψ 48 57
      | 2 => bFormIsoPairs χ 9 25 | 3 => bFormIsoPairs χ 25 15 | _ => []
  | .mp i _ concl =>
      match slot, steps[i]? with
      | 0, some s_i => match s_i.formula with | .imp ant _ => bFormIsoPairs ant 4 1 | _ => []
      | 1, _ => bFormIsoPairs concl 3 1
      | _, _ => []

/-- Node-tag table encoding predicate `p : HeapTag → Bool` over `2 * a` heap positions and `M` steps. -/
def nc1TagWord (steps : List DAGStep) (a : Nat) (p : HeapTag → Bool) : Word :=
  nc1Tab2D (2 * a) steps.length fun m t => decide (1 ≤ m) && p (bFormHeapTag (nc1StepForm steps t) 1 m)

/-- Bit-table encoding positive occurrences of variables in each CNF clause. -/
def nc1WordCPos {n : Nat} (cnf : CNF n) : Word :=
  nc1Tab2D cnf.length n fun i v => decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true)

/-- Bit-table encoding negated occurrences of variables in each CNF clause. -/
def nc1WordCNeg {n : Nat} (cnf : CNF n) : Word :=
  nc1Tab2D cnf.length n fun i v => decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false)

/-- 3D bit-table encoding `(m, t, v)` variable indices at heap nodes. -/
def nc1WordVarLit (steps : List DAGStep) (a n : Nat) : Word :=
  nc1Tab3D (2 * a) steps.length n fun m t v =>
    decide (1 ≤ m ∧ bFormHeapTag (nc1StepForm steps t) 1 m = .var v)

/-- Rule-tag bit vector across steps `t < len` for rule `r`. -/
def nc1WordRule (steps : List DAGStep) (len r : Nat) : Word :=
  (List.range len).map fun t => nc1RuleTagBool r (steps.getD t (.ax .axTop))

/-- Left-premise pointer bit-table for Modus Ponens steps. -/
def nc1WordMPL (steps : List DAGStep) (len : Nat) : Word :=
  nc1Tab2D len len fun t i => match steps.getD t (.ax .axTop) with | .mp i0 _ _ => decide (i = i0) | _ => false

/-- Right-premise pointer bit-table for Modus Ponens steps. -/
def nc1WordMPR (steps : List DAGStep) (len : Nat) : Word :=
  nc1Tab2D len len fun t j => match steps.getD t (.ax .axTop) with | .mp _ j0 _ => decide (j = j0) | _ => false

/-- Subtree-isomorphism 3D bit-table for step `t` and slot `slot`. -/
def nc1WordIso (steps : List DAGStep) (len a slot : Nat) : Word :=
  nc1Tab3D len (2 * a) (2 * a) fun t u v => decide ((u, v) ∈ nc1StepIsoList steps t slot)

/-- Bitmask marking outer `balAnd` spine, top, and clause roots of `cnfToBalBForm cnf`. -/
def nc1WordInCnfAnd (C a : Nat) : Word :=
  (List.range (2 * a)).map fun m =>
    let F := cnfBalIdxForest (List.range C)
    decide (m ∈ cnfForestTopAddrs 2 F) || decide (m ∈ cnfForestAndAddrs 2 F) ||
      (cnfForestLeafAddrs 2 F).any fun p => decide (p.2 = m)

/-- 2D bit-table mapping each clause index `i < C` to its balanced-OR root address. -/
def nc1WordClauseRoot (C a : Nat) : Word :=
  nc1Tab2D C (2 * a) fun i m => decide ((i, m) ∈ cnfForestLeafAddrs 2 (cnfBalIdxForest (List.range C)))

/-- 2D bit-table marking all heap nodes belonging to clause `i` in `cnfToBalBForm cnf`. -/
def nc1WordInClause {n : Nat} (cnf : CNF n) (a : Nat) : Word :=
  nc1Tab2D cnf.length (2 * a) fun i m =>
    (cnfForestLeafAddrs 2 (cnfBalIdxForest (List.range cnf.length))).any fun p =>
      decide (p.1 = i) && decide (m ∈ (balOrAddrs p.2 (cnf.getD i [])).1)

/-- Full two-sorted string environment encoding `(cnf, clampDAGProof π, α)`. -/
def nc1EncodeSigma {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool) : Nat → Word
  | 0 => List.ofFn α
  | 1 => nc1WordCPos cnf
  | 2 => nc1WordCNeg cnf
  | 3 => nc1TagWord (clampDAGProof π).steps (nc1HeapA π) fun t => match t with | .top => true | _ => false
  | 4 => nc1TagWord (clampDAGProof π).steps (nc1HeapA π) fun t => match t with | .bot => true | _ => false
  | 5 => nc1TagWord (clampDAGProof π).steps (nc1HeapA π) fun t => match t with | .var _ => true | _ => false
  | 6 => nc1TagWord (clampDAGProof π).steps (nc1HeapA π) fun t => match t with | .neg => true | _ => false
  | 7 => nc1TagWord (clampDAGProof π).steps (nc1HeapA π) fun t => match t with | .and => true | _ => false
  | 8 => nc1TagWord (clampDAGProof π).steps (nc1HeapA π) fun t => match t with | .or => true | _ => false
  | 9 => nc1WordVarLit (clampDAGProof π).steps (nc1HeapA π) n
  | 10 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxK
  | 11 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxS
  | 12 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxTop
  | 13 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxBotE
  | 14 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxNegI
  | 15 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxNegE
  | 16 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxDNE
  | 17 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxAndI
  | 18 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxAndEL
  | 19 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxAndER
  | 20 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxOrIL
  | 21 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxOrIR
  | 22 => nc1WordRule (clampDAGProof π).steps π.steps.length nsAxOrE
  | 23 => nc1WordRule (clampDAGProof π).steps π.steps.length nsMP
  | 24 => nc1WordMPL (clampDAGProof π).steps π.steps.length
  | 25 => nc1WordMPR (clampDAGProof π).steps π.steps.length
  | 26 => nc1WordIso (clampDAGProof π).steps π.steps.length (nc1HeapA π) 0
  | 27 => nc1WordIso (clampDAGProof π).steps π.steps.length (nc1HeapA π) 1
  | 28 => nc1WordIso (clampDAGProof π).steps π.steps.length (nc1HeapA π) 2
  | 29 => nc1WordIso (clampDAGProof π).steps π.steps.length (nc1HeapA π) 3
  | 31 => nc1WordInCnfAnd cnf.length (nc1HeapA π)
  | 32 => nc1WordClauseRoot cnf.length (nc1HeapA π)
  | 33 => nc1WordInClause cnf (nc1HeapA π)
  | _ => []


end PNP.VNC1FregeReflection
