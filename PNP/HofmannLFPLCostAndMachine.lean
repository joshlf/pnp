/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HofmannLFPLHeapSemantics
import PNP.HeytingFPBinaryBridge

/-!
# Hofmann's `LFPL`: Quantitative Cost Semantics & Physical `BinaryMachine` Compilers

This module establishes the quantitative step/size soundness and physical clocked `BinaryMachine`
compilers for Martin Hofmann's affine resource calculus `LFPL` (*LICS 1999* /
*Information & Computation* 183(1), 2003; *POPL 2000*; *ICC 2001*), consumed by
`PNP.HofmannLFPLCharacterization`.

## Main Components

1. **Additive 6-Bit Prefix-Tree Encoding & Quantitative `Credit` Soundness (`Section 1`):**
   - Defines an exact linear-length 6-bit arity-tagged prefix-tree encoding (`encWordP`, `encTermP`,
     `encValP`, `encEnvP`, `encFrameP`, `encKP`, `encCEKP`) with zero multiplicative pairing
     overhead.
   - Defines `EvalLFPLMax` (recording both step count and maximum intermediate value encoding
     length) and the additive logical relation `Credit` / `EnvCredit`.
   - Proves the unified **`lfpl_credit_bound`** theorem and derives **`lfpl1_poly_step_bound`**,
     **`lfpl1_pair_poly_step_bound`**, and **`higherOrder_lfpl_exp_step_bound`**.
2. **Prefix-Tree Parser & `CorePolyTimeFn` CEK Transition Compiler (`Section 2`):**
   - Implements the unified 6-bit prefix-tree splitter (`split1P`, `fstP`, `sndP`), word
     encoder/decoder (`encWordP`, `decWordP`), environment indexer (`nthEnvP`), and closure
     environment masker (`maskEnvP`) inside `CorePolyTimeFn`.
   - Compiles the deterministic CEK abstract machine transition `cekStep` into a pure absorbing
     word function `cekStepW` (`cekStepW_enc`, `core_cekStepW`), ready for polynomial-time and
     exponential-time `BinaryMachine` simulation in `PNP.HofmannLFPLCharacterization`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace PNP.HofmannLFPLCostAndMachine

open PNP.HofmannLFPLCore
open PNP.HofmannLFPLHeapSemantics
open PNP.ClockedSearch
open PNP.BinaryBlock
open PNP.BinaryTapeCongruence
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: 6-Bit Prefix-Tree Encoding & Quantitative Cost Semantics (`Credit`) -/

section PrefixTreeEncoding

/-- Build a 6-bit arity-tagged opcode word: `(a0, a1)` encodes arity `0..3`
(`00` = 0, `01` = 1, `10` = 2, `11` = 3), and `(c0, c1, c2, c3)` selects one of 16 tags. -/
def op6 (a0 a1 c0 c1 c2 c3 : Bool) : Word := [a0, a1, c0, c1, c2, c3]

-- Arity-0 tags (`00xxxx`).
/-- Tag for `LFPLVal.unit`. -/
def tagVUnit : Word := op6 false false false false false false
/-- Tag for `LFPLVal.bool false`. -/
def tagVBoolF : Word := op6 false false false false false true
/-- Tag for `LFPLVal.bool true`. -/
def tagVBoolT : Word := op6 false false false false true false
/-- Tag for `LFPLVal.diamond`. -/
def tagVDiam : Word := op6 false false false false true true
/-- Tag for `[] : Word`. -/
def tagWNil : Word := op6 false false false true false false
/-- Tag for `[] : List LFPLVal`. -/
def tagENil : Word := op6 false false false true false true
/-- Tag for `[] : List CEKFrame`. -/
def tagKNil : Word := op6 false false false true true false
/-- Tag for `LFPLTerm.unit`. -/
def tagTUnit : Word := op6 false false false true true true
/-- Tag for `LFPLTerm.bLit false`. -/
def tagTBoolF : Word := op6 false false true false false false
/-- Tag for `LFPLTerm.bLit true`. -/
def tagTBoolT : Word := op6 false false true false false true
/-- Tag for `LFPLTerm.nil`. -/
def tagTNil : Word := op6 false false true false true false
/-- Tag for `CEKFrame.inlK`. -/
def tagFInlK : Word := op6 false false true false true true
/-- Tag for `CEKFrame.inrK`. -/
def tagFInrK : Word := op6 false false true true false false
/-- Tag for `CEKFrame.dupScalarK`. -/
def tagFDupK : Word := op6 false false true true false true
/-- Tag for `CEKFrame.consT false`. -/
def tagFConsTF : Word := op6 false false true true true false
/-- Tag for `CEKFrame.consT true`. -/
def tagFConsTT : Word := op6 false false true true true true

-- Arity-1 tags (`01xxxx`).
/-- Tag for `false :: ws : Word`. -/
def tagWConsF : Word := op6 false true false false false false
/-- Tag for `true :: ws : Word`. -/
def tagWConsT : Word := op6 false true false false false true
/-- Tag for `LFPLVal.word`. -/
def tagVWord : Word := op6 false true false false true false
/-- Tag for `LFPLVal.inl`. -/
def tagVInl : Word := op6 false true false false true true
/-- Tag for `LFPLVal.inr`. -/
def tagVInr : Word := op6 false true false true false false
/-- Tag for `LFPLTerm.var`. -/
def tagTVar : Word := op6 false true false true false true
/-- Tag for `LFPLTerm.inl`. -/
def tagTInl : Word := op6 false true false true true false
/-- Tag for `LFPLTerm.inr`. -/
def tagTInr : Word := op6 false true false true true true
/-- Tag for `LFPLTerm.dupScalar`. -/
def tagTDup : Word := op6 false true true false false false
/-- Tag for `CEKFrame.pairR`. -/
def tagFPairR : Word := op6 false true true false false true
/-- Tag for `CEKFrame.appArg`. -/
def tagFAppArg : Word := op6 false true true false true false
/-- Tag for `CEKState.done`. -/
def tagSDone : Word := op6 false true true false true true

-- Arity-2 tags (`10xxxx`).
/-- Tag for `LFPLVal.pair`. -/
def tagVPair : Word := op6 true false false false false false
/-- Tag for `LFPLVal.clos`. -/
def tagVClos : Word := op6 true false false false false true
/-- Tag for `v :: env : List LFPLVal`. -/
def tagECons : Word := op6 true false false false true false
/-- Tag for `f :: k : List CEKFrame`. -/
def tagKCons : Word := op6 true false false false true true
/-- Tag for `LFPLTerm.pair`. -/
def tagTPair : Word := op6 true false false true false false
/-- Tag for `LFPLTerm.letPair`. -/
def tagTLetPair : Word := op6 true false false true false true
/-- Tag for `LFPLTerm.letIn`. -/
def tagTLetIn : Word := op6 true false false true true false
/-- Tag for `LFPLTerm.lam`. -/
def tagTLam : Word := op6 true false false true true true
/-- Tag for `LFPLTerm.app`. -/
def tagTApp : Word := op6 true false true false false false
/-- Tag for `CEKFrame.pairL`. -/
def tagFPairL : Word := op6 true false true false false true
/-- Tag for `CEKFrame.letPairK`. -/
def tagFLetPairK : Word := op6 true false true false true false
/-- Tag for `CEKFrame.consB`. -/
def tagFConsB : Word := op6 true false true false true true
/-- Tag for `CEKFrame.letInK`. -/
def tagFLetInK : Word := op6 true false true true false false
/-- Tag for `CEKFrame.appFn`. -/
def tagFAppFn : Word := op6 true false true true false true
/-- Tag for `CEKState.apply`. -/
def tagSApply : Word := op6 true false true true true false
/-- Auxiliary binary pair tag used inside `CEKFrame.foldUnwind`. -/
def tagPPair : Word := op6 true false true true true true

-- Arity-3 tags (`11xxxx`).
/-- Tag for `LFPLTerm.ifB`. -/
def tagTIfB : Word := op6 true true false false false false
/-- Tag for `LFPLTerm.caseSum`. -/
def tagTCaseSum : Word := op6 true true false false false true
/-- Tag for `LFPLTerm.cons`. -/
def tagTCons : Word := op6 true true false false true false
/-- Tag for `LFPLTerm.matchWord`. -/
def tagTMatchWord : Word := op6 true true false false true true
/-- Tag for `LFPLTerm.foldWord`. -/
def tagTFoldWord : Word := op6 true true false true false false
/-- Tag for `CEKFrame.ifK`. -/
def tagFIfK : Word := op6 true true false true false true
/-- Tag for `CEKFrame.caseSumK`. -/
def tagFCaseSumK : Word := op6 true true false true true false
/-- Tag for `CEKFrame.consD`. -/
def tagFConsD : Word := op6 true true false true true true
/-- Tag for `CEKFrame.matchWordK`. -/
def tagFMatchWordK : Word := op6 true true true false false false
/-- Tag for `CEKFrame.foldW`. -/
def tagFFoldW : Word := op6 true true true false false true
/-- Tag for `CEKFrame.foldUnwind`. -/
def tagFFoldUnwind : Word := op6 true true true false true false
/-- Tag for `CEKFrame.foldStep`. -/
def tagFFoldStep : Word := op6 true true true false true true
/-- Tag for `CEKState.eval`. -/
def tagSEval : Word := op6 true true true true false false

/-- Well-formedness predicate for arity-tagged 6-bit prefix trees (`PTree`). -/
inductive IsPTree : Word → Prop
  | leaf (c0 c1 c2 c3 : Bool) :
      IsPTree (op6 false false c0 c1 c2 c3)
  | unary (c0 c1 c2 c3 : Bool) {t : Word} :
      IsPTree t → IsPTree (op6 false true c0 c1 c2 c3 ++ t)
  | binary (c0 c1 c2 c3 : Bool) {t₁ t₂ : Word} :
      IsPTree t₁ → IsPTree t₂ → IsPTree (op6 true false c0 c1 c2 c3 ++ t₁ ++ t₂)
  | ternary (c0 c1 c2 c3 : Bool) {t₁ t₂ t₃ : Word} :
      IsPTree t₁ → IsPTree t₂ → IsPTree t₃ →
      IsPTree (op6 true true c0 c1 c2 c3 ++ t₁ ++ t₂ ++ t₃)

/-- Exact linear prefix-tree encoding of a binary word (`6 * w.length + 6` bits). -/
def encWordP : Word → Word
  | [] => tagWNil
  | false :: ws => tagWConsF ++ encWordP ws
  | true :: ws => tagWConsT ++ encWordP ws

/-- Exact bit-length of `encWordP w`. -/
@[simp] theorem encWordP_length : ∀ w : Word, (encWordP w).length = 6 * w.length + 6
  | [] => rfl
  | false :: ws => by simp only [encWordP, tagWConsF, op6, List.length_append, List.length_cons,
      List.length_nil, encWordP_length ws]; omega
  | true :: ws => by simp only [encWordP, tagWConsT, op6, List.length_append, List.length_cons,
      List.length_nil, encWordP_length ws]; omega

/-- Every `encWordP w` is a well-formed 6-bit prefix tree. -/
theorem isPTree_encWordP : ∀ w : Word, IsPTree (encWordP w)
  | [] => .leaf _ _ _ _
  | false :: ws => .unary _ _ _ _ (isPTree_encWordP ws)
  | true :: ws => .unary _ _ _ _ (isPTree_encWordP ws)

/-- Exact linear prefix-tree encoding of an `LFPLTerm` (omitting `argTy` on `lam`, which is
unused at runtime by `cekStep`). -/
def encTermP : LFPLTerm → Word
  | .var i => tagTVar ++ encWordP (List.replicate i true)
  | .unit => tagTUnit
  | .bLit false => tagTBoolF
  | .bLit true => tagTBoolT
  | .ifB c t f => tagTIfB ++ encTermP c ++ encTermP t ++ encTermP f
  | .pair e₁ e₂ => tagTPair ++ encTermP e₁ ++ encTermP e₂
  | .letPair e b => tagTLetPair ++ encTermP e ++ encTermP b
  | .inl e => tagTInl ++ encTermP e
  | .inr e => tagTInr ++ encTermP e
  | .caseSum e l r => tagTCaseSum ++ encTermP e ++ encTermP l ++ encTermP r
  | .nil => tagTNil
  | .cons d b tl => tagTCons ++ encTermP d ++ encTermP b ++ encTermP tl
  | .matchWord e n c => tagTMatchWord ++ encTermP e ++ encTermP n ++ encTermP c
  | .foldWord w n s => tagTFoldWord ++ encTermP w ++ encTermP n ++ encTermP s
  | .dupScalar e => tagTDup ++ encTermP e
  | .letIn e b => tagTLetIn ++ encTermP e ++ encTermP b
  | .lam _ cap b => tagTLam ++ encWordP cap ++ encTermP b
  | .app fn arg => tagTApp ++ encTermP fn ++ encTermP arg

/-- Every `encTermP e` is a well-formed 6-bit prefix tree. -/
theorem isPTree_encTermP : ∀ e : LFPLTerm, IsPTree (encTermP e)
  | .var _ => .unary _ _ _ _ (isPTree_encWordP _)
  | .unit => .leaf _ _ _ _
  | .bLit false => .leaf _ _ _ _
  | .bLit true => .leaf _ _ _ _
  | .ifB c t f => .ternary _ _ _ _ (isPTree_encTermP c) (isPTree_encTermP t) (isPTree_encTermP f)
  | .pair e₁ e₂ => .binary _ _ _ _ (isPTree_encTermP e₁) (isPTree_encTermP e₂)
  | .letPair e b => .binary _ _ _ _ (isPTree_encTermP e) (isPTree_encTermP b)
  | .inl e => .unary _ _ _ _ (isPTree_encTermP e)
  | .inr e => .unary _ _ _ _ (isPTree_encTermP e)
  | .caseSum e l r => .ternary _ _ _ _ (isPTree_encTermP e) (isPTree_encTermP l) (isPTree_encTermP r)
  | .nil => .leaf _ _ _ _
  | .cons d b tl => .ternary _ _ _ _ (isPTree_encTermP d) (isPTree_encTermP b) (isPTree_encTermP tl)
  | .matchWord e n c => .ternary _ _ _ _ (isPTree_encTermP e) (isPTree_encTermP n) (isPTree_encTermP c)
  | .foldWord w n s => .ternary _ _ _ _ (isPTree_encTermP w) (isPTree_encTermP n) (isPTree_encTermP s)
  | .dupScalar e => .unary _ _ _ _ (isPTree_encTermP e)
  | .letIn e b => .binary _ _ _ _ (isPTree_encTermP e) (isPTree_encTermP b)
  | .lam _ cap b => .binary _ _ _ _ (isPTree_encWordP cap) (isPTree_encTermP b)
  | .app fn arg => .binary _ _ _ _ (isPTree_encTermP fn) (isPTree_encTermP arg)

mutual
  /-- Exact additive-length prefix-tree encoding of an `LFPLVal`. -/
  def encValP : LFPLVal → Word
    | .unit => tagVUnit
    | .bool false => tagVBoolF
    | .bool true => tagVBoolT
    | .diamond => tagVDiam
    | .word w => tagVWord ++ encWordP w
    | .pair v₁ v₂ => tagVPair ++ encValP v₁ ++ encValP v₂
    | .inl v => tagVInl ++ encValP v
    | .inr v => tagVInr ++ encValP v
    | .clos env body => tagVClos ++ encEnvP env ++ encTermP body

  /-- Exact additive-length prefix-tree encoding of a runtime environment `List LFPLVal`. -/
  def encEnvP : List LFPLVal → Word
    | [] => tagENil
    | v :: vs => tagECons ++ encValP v ++ encEnvP vs
end

mutual
  /-- Every `encValP v` is a well-formed 6-bit prefix tree. -/
  theorem isPTree_encValP : ∀ v : LFPLVal, IsPTree (encValP v)
    | .unit => .leaf _ _ _ _
    | .bool false => .leaf _ _ _ _
    | .bool true => .leaf _ _ _ _
    | .diamond => .leaf _ _ _ _
    | .word w => .unary _ _ _ _ (isPTree_encWordP w)
    | .pair v₁ v₂ => .binary _ _ _ _ (isPTree_encValP v₁) (isPTree_encValP v₂)
    | .inl v => .unary _ _ _ _ (isPTree_encValP v)
    | .inr v => .unary _ _ _ _ (isPTree_encValP v)
    | .clos env body => .binary _ _ _ _ (isPTree_encEnvP env) (isPTree_encTermP body)

  /-- Every `encEnvP env` is a well-formed 6-bit prefix tree. -/
  theorem isPTree_encEnvP : ∀ env : List LFPLVal, IsPTree (encEnvP env)
    | [] => .leaf _ _ _ _
    | v :: vs => .binary _ _ _ _ (isPTree_encValP v) (isPTree_encEnvP vs)
end

/-- Exact additive-length prefix-tree encoding of a single `CEKFrame`. -/
def encFrameP : CEKFrame → Word
  | .ifK t f env => tagFIfK ++ encTermP t ++ encTermP f ++ encEnvP env
  | .pairL e₂ env => tagFPairL ++ encTermP e₂ ++ encEnvP env
  | .pairR v₁ => tagFPairR ++ encValP v₁
  | .letPairK body env => tagFLetPairK ++ encTermP body ++ encEnvP env
  | .inlK => tagFInlK
  | .inrK => tagFInrK
  | .caseSumK l r env => tagFCaseSumK ++ encTermP l ++ encTermP r ++ encEnvP env
  | .consD b tl env => tagFConsD ++ encTermP b ++ encTermP tl ++ encEnvP env
  | .consB tl env => tagFConsB ++ encTermP tl ++ encEnvP env
  | .consT false => tagFConsTF
  | .consT true => tagFConsTT
  | .matchWordK eNil eCons env => tagFMatchWordK ++ encTermP eNil ++ encTermP eCons ++ encEnvP env
  | .foldW eNil eStep env => tagFFoldW ++ encTermP eNil ++ encTermP eStep ++ encEnvP env
  | .foldUnwind ws eNil eStep env =>
      tagFFoldUnwind ++ encWordP ws ++ (tagPPair ++ encTermP eNil ++ encTermP eStep) ++ encEnvP env
  | .foldStep b eStep env =>
      tagFFoldStep ++ encValP (.bool b) ++ encTermP eStep ++ encEnvP env
  | .dupScalarK => tagFDupK
  | .letInK body env => tagFLetInK ++ encTermP body ++ encEnvP env
  | .appFn arg env => tagFAppFn ++ encTermP arg ++ encEnvP env
  | .appArg vf => tagFAppArg ++ encValP vf

/-- Every `encFrameP f` is a well-formed 6-bit prefix tree. -/
theorem isPTree_encFrameP : ∀ f : CEKFrame, IsPTree (encFrameP f)
  | .ifK t f env => .ternary _ _ _ _ (isPTree_encTermP t) (isPTree_encTermP f) (isPTree_encEnvP env)
  | .pairL e₂ env => .binary _ _ _ _ (isPTree_encTermP e₂) (isPTree_encEnvP env)
  | .pairR v₁ => .unary _ _ _ _ (isPTree_encValP v₁)
  | .letPairK body env => .binary _ _ _ _ (isPTree_encTermP body) (isPTree_encEnvP env)
  | .inlK => .leaf _ _ _ _
  | .inrK => .leaf _ _ _ _
  | .caseSumK l r env => .ternary _ _ _ _ (isPTree_encTermP l) (isPTree_encTermP r) (isPTree_encEnvP env)
  | .consD b tl env => .ternary _ _ _ _ (isPTree_encTermP b) (isPTree_encTermP tl) (isPTree_encEnvP env)
  | .consB tl env => .binary _ _ _ _ (isPTree_encTermP tl) (isPTree_encEnvP env)
  | .consT false => .leaf _ _ _ _
  | .consT true => .leaf _ _ _ _
  | .matchWordK eNil eCons env =>
      .ternary _ _ _ _ (isPTree_encTermP eNil) (isPTree_encTermP eCons) (isPTree_encEnvP env)
  | .foldW eNil eStep env =>
      .ternary _ _ _ _ (isPTree_encTermP eNil) (isPTree_encTermP eStep) (isPTree_encEnvP env)
  | .foldUnwind ws eNil eStep env =>
      .ternary _ _ _ _ (isPTree_encWordP ws)
        (.binary _ _ _ _ (isPTree_encTermP eNil) (isPTree_encTermP eStep)) (isPTree_encEnvP env)
  | .foldStep b eStep env =>
      .ternary _ _ _ _ (isPTree_encValP (.bool b)) (isPTree_encTermP eStep) (isPTree_encEnvP env)
  | .dupScalarK => .leaf _ _ _ _
  | .letInK body env => .binary _ _ _ _ (isPTree_encTermP body) (isPTree_encEnvP env)
  | .appFn arg env => .binary _ _ _ _ (isPTree_encTermP arg) (isPTree_encEnvP env)
  | .appArg vf => .unary _ _ _ _ (isPTree_encValP vf)

/-- Exact additive-length prefix-tree encoding of a continuation stack `List CEKFrame`. -/
def encKP : List CEKFrame → Word
  | [] => tagKNil
  | f :: k => tagKCons ++ encFrameP f ++ encKP k

/-- Every `encKP k` is a well-formed 6-bit prefix tree. -/
theorem isPTree_encKP : ∀ k : List CEKFrame, IsPTree (encKP k)
  | [] => .leaf _ _ _ _
  | f :: k => .binary _ _ _ _ (isPTree_encFrameP f) (isPTree_encKP k)

/-- Exact additive-length prefix-tree encoding of a `CEKState`. -/
def encCEKP : CEKState → Word
  | .eval e env k => tagSEval ++ encTermP e ++ encEnvP env ++ encKP k
  | .apply k v => tagSApply ++ encKP k ++ encValP v
  | .done v => tagSDone ++ encValP v

/-- Every `encCEKP st` is a well-formed 6-bit prefix tree. -/
theorem isPTree_encCEKP : ∀ st : CEKState, IsPTree (encCEKP st)
  | .eval e env k => .ternary _ _ _ _ (isPTree_encTermP e) (isPTree_encEnvP env) (isPTree_encKP k)
  | .apply k v => .binary _ _ _ _ (isPTree_encKP k) (isPTree_encValP v)
  | .done v => .unary _ _ _ _ (isPTree_encValP v)

/-- Length of `encValP (.word w)` is `6 * w.length + 12`. -/
@[simp] theorem encValP_word_length (w : Word) : (encValP (.word w)).length = 6 * w.length + 12 := by
  simp only [encValP, tagVWord, op6, List.length_append, List.length_cons, List.length_nil,
    encWordP_length]
  omega

/-- Length of `encValP (.pair v₁ v₂)` is strictly additive: `6 + |v₁| + |v₂|`. -/
@[simp] theorem encValP_pair_length (v₁ v₂ : LFPLVal) :
    (encValP (.pair v₁ v₂)).length = 6 + (encValP v₁).length + (encValP v₂).length := by
  simp only [encValP, tagVPair, op6, List.length_append, List.length_cons, List.length_nil]

/-- Length of `encEnvP (v :: vs)` is strictly additive: `6 + |v| + |vs|`. -/
@[simp] theorem encEnvP_cons_length (v : LFPLVal) (vs : List LFPLVal) :
    (encEnvP (v :: vs)).length = 6 + (encValP v).length + (encEnvP vs).length := by
  simp only [encEnvP, tagECons, op6, List.length_append, List.length_cons, List.length_nil]

/-- Constant baseline encoding-bit overhead of an `LFPLTy` (`0` for `lollipop`, which is charged
directly to the closure's `Credit` budget `p`). -/
def tyBytes : LFPLTy → Nat
  | .unit => 6
  | .bool => 6
  | .diamond => 6
  | .word => 12
  | .tensor A B => 6 + tyBytes A + tyBytes B
  | .sum A B => 6 + max (tyBytes A) (tyBytes B)
  | .lollipop _ _ => 0

/-- Sum of `tyBytes` across all live `.affine` slots in a context (plus `6` per `.dead` slot for
`.unit` after `maskEnv` and `6` per list cons/nil node). -/
def ctxMaskBase : Ctx → Nat
  | [] => 6
  | .dead :: Γ => 12 + ctxMaskBase Γ
  | .affine A :: Γ => 6 + tyBytes A + ctxMaskBase Γ
  | .pureFun _ _ :: Γ => 6 + ctxMaskBase Γ

/-- Number of `.pureFun` slots in a context `Γ`. -/
def ctxPureCount : Ctx → Nat
  | [] => 0
  | .pureFun _ _ :: Γ => 1 + ctxPureCount Γ
  | _ :: Γ => ctxPureCount Γ

end PrefixTreeEncoding

/-! ### Step- and Peak-Value-Counted Big-Step Relation (`EvalLFPLMax`) & `Credit` -/

section QuantitativeCostSemantics

mutual
  /-- Big-step evaluation relation `EvalLFPLMax ρ e v steps vmax` refining `EvalLFPL` by also
  recording `vmax`, the maximum `(encValP u).length` over all values produced in the derivation. -/
  inductive EvalLFPLMax : List LFPLVal → LFPLTerm → LFPLVal → Nat → Nat → Prop
    | var {ρ : List LFPLVal} {i : Nat} {v : LFPLVal} :
        ρ[i]? = some v →
        EvalLFPLMax ρ (.var i) v 1 (encValP v).length
    | unit {ρ : List LFPLVal} :
        EvalLFPLMax ρ .unit .unit 1 6
    | bLit {ρ : List LFPLVal} (b : Bool) :
        EvalLFPLMax ρ (.bLit b) (.bool b) 1 6
    | ifTrue {ρ : List LFPLVal} {c t f : LFPLTerm} {v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ c (.bool true) s₁ m₁ →
        EvalLFPLMax ρ t v s₂ m₂ →
        EvalLFPLMax ρ (.ifB c t f) v (1 + s₁ + s₂) (max m₁ m₂)
    | ifFalse {ρ : List LFPLVal} {c t f : LFPLTerm} {v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ c (.bool false) s₁ m₁ →
        EvalLFPLMax ρ f v s₂ m₂ →
        EvalLFPLMax ρ (.ifB c t f) v (1 + s₁ + s₂) (max m₁ m₂)
    | pair {ρ : List LFPLVal} {e₁ e₂ : LFPLTerm} {v₁ v₂ : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ e₁ v₁ s₁ m₁ →
        EvalLFPLMax ρ e₂ v₂ s₂ m₂ →
        EvalLFPLMax ρ (.pair e₁ e₂) (.pair v₁ v₂) (1 + s₁ + s₂)
          (max (encValP (.pair v₁ v₂)).length (max m₁ m₂))
    | letPair {ρ : List LFPLVal} {e body : LFPLTerm} {v₁ v₂ v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ e (.pair v₁ v₂) s₁ m₁ →
        EvalLFPLMax (v₁ :: v₂ :: ρ) body v s₂ m₂ →
        EvalLFPLMax ρ (.letPair e body) v (1 + s₁ + s₂) (max m₁ m₂)
    | inl {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s m : Nat} :
        EvalLFPLMax ρ e v s m →
        EvalLFPLMax ρ (.inl e) (.inl v) (1 + s) (max (encValP (.inl v)).length m)
    | inr {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s m : Nat} :
        EvalLFPLMax ρ e v s m →
        EvalLFPLMax ρ (.inr e) (.inr v) (1 + s) (max (encValP (.inr v)).length m)
    | caseInl {ρ : List LFPLVal} {e l r : LFPLTerm} {v₁ v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ e (.inl v₁) s₁ m₁ →
        EvalLFPLMax (v₁ :: ρ) l v s₂ m₂ →
        EvalLFPLMax ρ (.caseSum e l r) v (1 + s₁ + s₂) (max m₁ m₂)
    | caseInr {ρ : List LFPLVal} {e l r : LFPLTerm} {v₂ v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ e (.inr v₂) s₁ m₁ →
        EvalLFPLMax (v₂ :: ρ) r v s₂ m₂ →
        EvalLFPLMax ρ (.caseSum e l r) v (1 + s₁ + s₂) (max m₁ m₂)
    | nil {ρ : List LFPLVal} :
        EvalLFPLMax ρ .nil (.word []) 1 12
    | cons {ρ : List LFPLVal} {d b tl : LFPLTerm} {bit : Bool} {ws : Word}
        {s₁ s₂ s₃ m₁ m₂ m₃ : Nat} :
        EvalLFPLMax ρ d .diamond s₁ m₁ →
        EvalLFPLMax ρ b (.bool bit) s₂ m₂ →
        EvalLFPLMax ρ tl (.word ws) s₃ m₃ →
        EvalLFPLMax ρ (.cons d b tl) (.word (bit :: ws)) (1 + s₁ + s₂ + s₃)
          (max (encValP (.word (bit :: ws))).length (max m₁ (max m₂ m₃)))
    | matchNil {ρ : List LFPLVal} {e eNil eCons : LFPLTerm} {v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ e (.word []) s₁ m₁ →
        EvalLFPLMax ρ eNil v s₂ m₂ →
        EvalLFPLMax ρ (.matchWord e eNil eCons) v (1 + s₁ + s₂) (max m₁ m₂)
    | matchCons {ρ : List LFPLVal} {e eNil eCons : LFPLTerm} {b : Bool} {ws : Word}
        {v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ e (.word (b :: ws)) s₁ m₁ →
        EvalLFPLMax (.diamond :: .bool b :: .word ws :: ρ) eCons v s₂ m₂ →
        EvalLFPLMax ρ (.matchWord e eNil eCons) v (1 + s₁ + s₂) (max m₁ m₂)
    | foldWord {ρ : List LFPLVal} {w eNil eStep : LFPLTerm} {ws : Word}
        {v₀ v : LFPLVal} {s₁ s₂ s₃ m₁ m₂ m₃ : Nat} :
        EvalLFPLMax ρ w (.word ws) s₁ m₁ →
        EvalLFPLMax ρ eNil v₀ s₂ m₂ →
        EvalFoldMax ρ eStep ws v₀ v s₃ m₃ →
        EvalLFPLMax ρ (.foldWord w eNil eStep) v (1 + s₁ + s₂ + s₃) (max m₁ (max m₂ m₃))
    | dupScalar {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s m : Nat} :
        EvalLFPLMax ρ e v s m →
        EvalLFPLMax ρ (.dupScalar e) (.pair v v) (1 + s) (max (encValP (.pair v v)).length m)
    | letIn {ρ : List LFPLVal} {e body : LFPLTerm} {v₁ v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalLFPLMax ρ e v₁ s₁ m₁ →
        EvalLFPLMax (v₁ :: ρ) body v s₂ m₂ →
        EvalLFPLMax ρ (.letIn e body) v (1 + s₁ + s₂) (max m₁ m₂)
    | lam {ρ : List LFPLVal} (A : LFPLTy) (cap : List Bool) (body : LFPLTerm) :
        EvalLFPLMax ρ (.lam A cap body) (.clos (maskEnv ρ cap) body) 1
          (encValP (.clos (maskEnv ρ cap) body)).length
    | app {ρ env : List LFPLVal} {fn arg body : LFPLTerm} {va vr : LFPLVal}
        {s₁ s₂ s₃ m₁ m₂ m₃ : Nat} :
        EvalLFPLMax ρ fn (.clos env body) s₁ m₁ →
        EvalLFPLMax ρ arg va s₂ m₂ →
        EvalLFPLMax (va :: env) body vr s₃ m₃ →
        EvalLFPLMax ρ (.app fn arg) vr (1 + s₁ + s₂ + (1 + s₃)) (max m₁ (max m₂ m₃))

  /-- Companion peak-value-tracked big-step fold relation for `foldWord`. -/
  inductive EvalFoldMax : List LFPLVal → LFPLTerm → Word → LFPLVal → LFPLVal → Nat → Nat → Prop
    | nil {ρ : List LFPLVal} {eStep : LFPLTerm} {v₀ : LFPLVal} :
        EvalFoldMax ρ eStep [] v₀ v₀ 0 (encValP v₀).length
    | cons {ρ : List LFPLVal} {eStep : LFPLTerm} {b : Bool} {ws : Word}
        {v₀ acc v : LFPLVal} {s₁ s₂ m₁ m₂ : Nat} :
        EvalFoldMax ρ eStep ws v₀ acc s₁ m₁ →
        EvalLFPLMax (.diamond :: .bool b :: acc :: ρ) eStep v s₂ m₂ →
        EvalFoldMax ρ eStep (b :: ws) v₀ v (1 + s₁ + s₂) (max m₁ m₂)
end

mutual
  /-- Projection erasing peak value length from `EvalLFPLMax` to `EvalLFPL`. -/
  theorem evalLFPLMax_to_evalLFPL :
      ∀ {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s m : Nat},
        EvalLFPLMax ρ e v s m → EvalLFPL ρ e v s
    | _, _, _, _, _, .var hg => .var hg
    | _, _, _, _, _, .unit => .unit
    | _, _, _, _, _, .bLit b => .bLit b
    | _, _, _, _, _, .ifTrue h1 h2 =>
        .ifTrue (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .ifFalse h1 h2 =>
        .ifFalse (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .pair h1 h2 =>
        .pair (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .letPair h1 h2 =>
        .letPair (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .inl h => .inl (evalLFPLMax_to_evalLFPL h)
    | _, _, _, _, _, .inr h => .inr (evalLFPLMax_to_evalLFPL h)
    | _, _, _, _, _, .caseInl h1 h2 =>
        .caseInl (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .caseInr h1 h2 =>
        .caseInr (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons h1 h2 h3 =>
        .cons (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2) (evalLFPLMax_to_evalLFPL h3)
    | _, _, _, _, _, .matchNil h1 h2 =>
        .matchNil (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .matchCons h1 h2 =>
        .matchCons (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .foldWord h1 h2 h3 =>
        .foldWord (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
          (evalFoldMax_to_evalFold h3)
    | _, _, _, _, _, .dupScalar h => .dupScalar (evalLFPLMax_to_evalLFPL h)
    | _, _, _, _, _, .letIn h1 h2 =>
        .letIn (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2)
    | _, _, _, _, _, .lam A cap body => .lam A cap body
    | _, _, _, _, _, .app h1 h2 h3 =>
        .app (evalLFPLMax_to_evalLFPL h1) (evalLFPLMax_to_evalLFPL h2) (evalLFPLMax_to_evalLFPL h3)

  /-- Projection erasing peak value length from `EvalFoldMax` to `EvalFold`. -/
  theorem evalFoldMax_to_evalFold :
      ∀ {ρ : List LFPLVal} {eStep : LFPLTerm} {ws : Word} {v₀ v : LFPLVal} {s m : Nat},
        EvalFoldMax ρ eStep ws v₀ v s m → EvalFold ρ eStep ws v₀ v s
    | _, _, _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, _, _, .cons h1 h2 =>
        .cons (evalFoldMax_to_evalFold h1) (evalLFPLMax_to_evalLFPL h2)
end

mutual
  /-- The result value's encoding length is always bounded by `vmax` in `EvalLFPLMax`. -/
  theorem evalLFPLMax_val_le :
      ∀ {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s m : Nat},
        EvalLFPLMax ρ e v s m → (encValP v).length ≤ m
    | _, _, _, _, _, .var _ => le_rfl
    | _, _, _, _, _, .unit => le_rfl
    | _, _, _, _, _, .bLit false => le_rfl
    | _, _, _, _, _, .bLit true => le_rfl
    | _, _, _, _, _, .ifTrue _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
    | _, _, _, _, _, .ifFalse _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
    | _, _, _, _, _, .pair _ _ => le_max_left _ _
    | _, _, _, _, _, .letPair _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
    | _, _, _, _, _, .inl _ => le_max_left _ _
    | _, _, _, _, _, .inr _ => le_max_left _ _
    | _, _, _, _, _, .caseInl _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
    | _, _, _, _, _, .caseInr _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
    | _, _, _, _, _, .nil => le_rfl
    | _, _, _, _, _, .cons _ _ _ => le_max_left _ _
    | _, _, _, _, _, .matchNil _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
    | _, _, _, _, _, .matchCons _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
    | _, _, _, _, _, .foldWord _ _ h3 =>
        le_trans (evalFoldMax_val_le h3) (le_trans (le_max_right _ _) (le_max_right _ _))
    | _, _, _, _, _, .dupScalar _ => le_max_left _ _
    | _, _, _, _, _, .letIn _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
    | _, _, _, _, _, .lam _ _ _ => le_rfl
    | _, _, _, _, _, .app _ _ h3 =>
        le_trans (evalLFPLMax_val_le h3) (le_trans (le_max_right _ _) (le_max_right _ _))

  /-- The output value's encoding length is bounded by `vmax` in `EvalFoldMax`. -/
  theorem evalFoldMax_val_le :
      ∀ {ρ : List LFPLVal} {eStep : LFPLTerm} {ws : Word} {v₀ v : LFPLVal} {s m : Nat},
        EvalFoldMax ρ eStep ws v₀ v s m → (encValP v).length ≤ m
    | _, _, _, _, _, _, _, .nil => le_rfl
    | _, _, _, _, _, _, _, .cons _ h2 => le_trans (evalLFPLMax_val_le h2) (le_max_right _ _)
end

/-- Quantitative additive logical relation `Credit mode M T v p` simultaneously tracking:
- value well-typedness (`ValTyped mode v T`),
- additive step credit `p` stored inside higher-order closures, and
- additive peak intermediate value-encoding length (`vmax ≤ p + pa`, `(encValP v).length ≤ p`). -/
def Credit (mode : LFPLMode) (M : Nat) : LFPLTy → LFPLVal → Nat → Prop
  | .unit, v, _ => v = .unit
  | .bool, v, _ => ∃ b, v = .bool b
  | .diamond, v, _ => v = .diamond
  | .word, v, _ => ∃ w, v = .word w
  | .tensor A B, v, p =>
      ∃ v₁ v₂ p₁ p₂, v = .pair v₁ v₂ ∧ p₁ + p₂ ≤ p ∧
        Credit mode M A v₁ p₁ ∧ Credit mode M B v₂ p₂
  | .sum A B, v, p =>
      (∃ v₁, v = .inl v₁ ∧ Credit mode M A v₁ p) ∨
      (∃ v₂, v = .inr v₂ ∧ Credit mode M B v₂ p)
  | .lollipop A B, v, p =>
      ∃ env body, v = .clos env body ∧ ValTyped mode v (.lollipop A B) ∧
        (encValP v).length ≤ p ∧
        ∀ va pa, Credit mode M A va pa → valCells va + listValCells env ≤ M →
          ∃ vr steps vmax pr,
            EvalLFPLMax (va :: env) body vr steps vmax ∧
            steps + pr ≤ p + pa ∧
            vmax ≤ p + pa ∧
            Credit mode M B vr pr

/-- Monotonicity of `Credit` in its additive potential argument `p`. -/
theorem credit_mono {mode : LFPLMode} {M : Nat} :
    ∀ {T : LFPLTy} {v : LFPLVal} {p p' : Nat},
      Credit mode M T v p → p ≤ p' → Credit mode M T v p'
  | .unit, _, _, _, h, _ => h
  | .bool, _, _, _, h, _ => h
  | .diamond, _, _, _, h, _ => h
  | .word, _, _, _, h, _ => h
  | .tensor _ _, _, _, _, ⟨v₁, v₂, p₁, p₂, hv, hle, h1, h2⟩, hpp =>
      ⟨v₁, v₂, p₁, p₂, hv, le_trans hle hpp, h1, h2⟩
  | .sum _ _, _, _, _, Or.inl ⟨v₁, hv, h1⟩, hpp =>
      Or.inl ⟨v₁, hv, credit_mono h1 hpp⟩
  | .sum _ _, _, _, _, Or.inr ⟨v₂, hv, h2⟩, hpp =>
      Or.inr ⟨v₂, hv, credit_mono h2 hpp⟩
  | .lollipop _ _, _, _, _, ⟨env, body, hv, hvt, hsz, happ⟩, hpp =>
      ⟨env, body, hv, hvt, le_trans hsz hpp, fun va pa hca hmc => by
        obtain ⟨vr, steps, vmax, pr, hev, hst, hvm, hcr⟩ := happ va pa hca hmc
        exact ⟨vr, steps, vmax, pr, hev, by omega, by omega, hcr⟩⟩

/-- Every value satisfying `Credit mode M T v p` is well-typed (`ValTyped mode v T`). -/
theorem credit_valTyped {mode : LFPLMode} {M : Nat} :
    ∀ {T : LFPLTy} {v : LFPLVal} {p : Nat}, Credit mode M T v p → ValTyped mode v T
  | .unit, _, _, rfl => .unit
  | .bool, _, _, ⟨b, rfl⟩ => .bool b
  | .diamond, _, _, rfl => .diamond
  | .word, _, _, ⟨w, rfl⟩ => .word w
  | .tensor _ _, _, _, ⟨_, _, _, _, rfl, _, h1, h2⟩ =>
      .pair (credit_valTyped h1) (credit_valTyped h2)
  | .sum _ _, _, _, Or.inl ⟨_, rfl, h1⟩ => .inl (credit_valTyped h1)
  | .sum _ _, _, _, Or.inr ⟨_, rfl, h2⟩ => .inr (credit_valTyped h2)
  | .lollipop _ _, _, _, ⟨_, _, _, hvt, _, _⟩ => hvt

/-- Every well-typed first-order value satisfies `Credit mode M T v 0`. -/
theorem credit_of_firstOrder {mode : LFPLMode} {M : Nat} :
    ∀ {T : LFPLTy} {v : LFPLVal},
      IsFirstOrder T = true → ValTyped mode v T → Credit mode M T v 0
  | .unit, _, _, .unit => rfl
  | .bool, _, _, .bool b => ⟨b, rfl⟩
  | .diamond, _, _, .diamond => rfl
  | .word, _, _, .word w => ⟨w, rfl⟩
  | .tensor A B, _, hfo, .pair h1 h2 => by
      simp only [IsFirstOrder, Bool.and_eq_true] at hfo
      exact ⟨_, _, 0, 0, rfl, Nat.le_refl 0,
        credit_of_firstOrder hfo.1 h1, credit_of_firstOrder hfo.2 h2⟩
  | .sum A B, _, hfo, .inl h1 => by
      simp only [IsFirstOrder, Bool.and_eq_true] at hfo
      exact Or.inl ⟨_, rfl, credit_of_firstOrder hfo.1 h1⟩
  | .sum A B, _, hfo, .inr h2 => by
      simp only [IsFirstOrder, Bool.and_eq_true] at hfo
      exact Or.inr ⟨_, rfl, credit_of_firstOrder hfo.2 h2⟩
  | .lollipop _ _, _, hfo, _ => nomatch hfo

/-- Exact additive encoding-length bound for any value satisfying `Credit mode M T v p`:
`(encValP v).length ≤ tyBytes T + 6 * valCells v + p`. -/
theorem encValP_length_le_of_credit {mode : LFPLMode} {M : Nat} :
    ∀ {T : LFPLTy} {v : LFPLVal} {p : Nat},
      Credit mode M T v p → (encValP v).length ≤ tyBytes T + 6 * valCells v + p
  | .unit, _, _, rfl => by
      simp only [encValP, tagVUnit, op6, tyBytes, valCells, List.length_cons, List.length_nil]
      omega
  | .bool, _, _, ⟨b, rfl⟩ => by
      cases b <;> simp only [encValP, tagVBoolF, tagVBoolT, op6, tyBytes, valCells,
        List.length_cons, List.length_nil] <;> omega
  | .diamond, _, _, rfl => by
      simp only [encValP, tagVDiam, op6, tyBytes, valCells, List.length_cons, List.length_nil]; omega
  | .word, _, _, ⟨w, rfl⟩ => by
      simp only [encValP_word_length, tyBytes, valCells]; omega
  | .tensor A B, _, p, ⟨v₁, v₂, p₁, p₂, rfl, hle, h1, h2⟩ => by
      have hb1 := encValP_length_le_of_credit h1
      have hb2 := encValP_length_le_of_credit h2
      simp only [encValP_pair_length, tyBytes, valCells]
      omega
  | .sum A B, _, p, Or.inl ⟨v₁, rfl, h1⟩ => by
      have hb1 := encValP_length_le_of_credit h1
      have hm : tyBytes A ≤ max (tyBytes A) (tyBytes B) := le_max_left _ _
      simp only [encValP, tagVInl, op6, List.length_append, List.length_cons, List.length_nil,
        tyBytes, valCells]
      omega
  | .sum A B, _, p, Or.inr ⟨v₂, rfl, h2⟩ => by
      have hb2 := encValP_length_le_of_credit h2
      have hm : tyBytes B ≤ max (tyBytes A) (tyBytes B) := le_max_right _ _
      simp only [encValP, tagVInr, op6, List.length_append, List.length_cons, List.length_nil,
        tyBytes, valCells]
      omega
  | .lollipop _ _, _, _, ⟨_, _, _, _, hsz, _⟩ => by simp only [tyBytes]; omega

/-- Environment credit judgment `EnvCredit mode M Φ ρ Γ pEnv`:
- `.affine A` slots sum their additive credits into `pEnv`;
- `.pureFun A B` slots each hold a zero-cell first-order closure with uniform credit `Φ`. -/
inductive EnvCredit (mode : LFPLMode) (M Φ : Nat) : List LFPLVal → Ctx → Nat → Prop
  | nil : EnvCredit mode M Φ [] [] 0
  | consDead {v : LFPLVal} {vs : List LFPLVal} {Γ : Ctx} {p : Nat} :
      EnvCredit mode M Φ vs Γ p →
      EnvCredit mode M Φ (v :: vs) (.dead :: Γ) p
  | consAffine {v : LFPLVal} {vs : List LFPLVal} {A : LFPLTy} {Γ : Ctx} {pv p : Nat} :
      Credit mode M A v pv →
      EnvCredit mode M Φ vs Γ p →
      EnvCredit mode M Φ (v :: vs) (.affine A :: Γ) (pv + p)
  | consPureFun {v : LFPLVal} {vs : List LFPLVal} {A B : LFPLTy} {Γ : Ctx} {p : Nat} :
      IsFirstOrder A = true →
      IsFirstOrder B = true →
      Credit mode M (.lollipop A B) v Φ →
      valCells v = 0 →
      EnvCredit mode M Φ vs Γ p →
      EnvCredit mode M Φ (v :: vs) (.pureFun A B :: Γ) p

/-- Every `EnvCredit` environment is well-typed (`EnvTyped`). -/
theorem envCredit_to_envTyped {mode : LFPLMode} {M Φ : Nat} :
    ∀ {ρ : List LFPLVal} {Γ : Ctx} {pEnv : Nat},
      EnvCredit mode M Φ ρ Γ pEnv → EnvTyped mode ρ Γ
  | _, _, _, .nil => .nil
  | _, _, _, .consDead h => .consDead (envCredit_to_envTyped h)
  | _, _, _, .consAffine hcr h => .consAffine (credit_valTyped hcr) (envCredit_to_envTyped h)
  | _, _, _, .consPureFun hA hB hcr hz h =>
      .consPureFun hA hB (credit_valTyped hcr) hz (envCredit_to_envTyped h)

/-- Looking up an `.affine A` slot in `EnvCredit` extracts its value with credit `pv ≤ pEnv`. -/
theorem envCredit_lookup_affine {mode : LFPLMode} {M Φ : Nat} :
    ∀ {ρ : List LFPLVal} {Γ : Ctx} {pEnv : Nat}, EnvCredit mode M Φ ρ Γ pEnv →
      ∀ {i : Nat} {A : LFPLTy}, Γ[i]? = some (.affine A) →
        ∃ v pv, ρ[i]? = some v ∧ pv ≤ pEnv ∧ Credit mode M A v pv
  | _, _, _, .nil, _, _, hg => nomatch hg
  | _, _, _, .consDead _, 0, _, hg => nomatch hg
  | _, _, _, .consDead h, k + 1, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envCredit_lookup_affine h hg
  | _, _, _, .consAffine hcr _, 0, _, hg => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, SlotUsage.affine.injEq] at hg
      subst hg
      exact ⟨_, _, rfl, Nat.le_add_right _ _, hcr⟩
  | _, _, _, .consAffine _ h, k + 1, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      obtain ⟨v, pv, hget, hle, hcr⟩ := envCredit_lookup_affine h hg
      exact ⟨v, pv, hget, le_trans hle (Nat.le_add_left _ _), hcr⟩
  | _, _, _, .consPureFun _ _ _ _ _, 0, _, hg => nomatch hg
  | _, _, _, .consPureFun _ _ _ _ h, k + 1, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envCredit_lookup_affine h hg

/-- Looking up a `.pureFun A B` slot in `EnvCredit` extracts its zero-cell value with credit `Φ`. -/
theorem envCredit_lookup_pureFun {mode : LFPLMode} {M Φ : Nat} :
    ∀ {ρ : List LFPLVal} {Γ : Ctx} {pEnv : Nat}, EnvCredit mode M Φ ρ Γ pEnv →
      ∀ {i : Nat} {A B : LFPLTy}, Γ[i]? = some (.pureFun A B) →
        ∃ v, ρ[i]? = some v ∧ Credit mode M (.lollipop A B) v Φ ∧ valCells v = 0
  | _, _, _, .nil, _, _, _, hg => nomatch hg
  | _, _, _, .consDead _, 0, _, _, hg => nomatch hg
  | _, _, _, .consDead h, k + 1, _, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envCredit_lookup_pureFun h hg
  | _, _, _, .consAffine _ _, 0, _, _, hg => nomatch hg
  | _, _, _, .consAffine _ h, k + 1, _, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envCredit_lookup_pureFun h hg
  | _, _, _, .consPureFun _ _ hcr hz _, 0, _, _, hg => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, SlotUsage.pureFun.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      exact ⟨_, rfl, hcr, hz⟩
  | _, _, _, .consPureFun _ _ _ _ h, k + 1, _, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envCredit_lookup_pureFun h hg

/-- Splitting an `EnvCredit` environment along `CtxSplit Γ Γ₁ Γ₂` sub-additively partitions `pEnv`. -/
theorem envCredit_split {mode : LFPLMode} {M Φ : Nat} {ρ : List LFPLVal} {Γ Γ₁ Γ₂ : Ctx}
    {pEnv : Nat} (hsp : CtxSplit Γ Γ₁ Γ₂) (hcr : EnvCredit mode M Φ ρ Γ pEnv) :
    ∃ p₁ p₂, p₁ + p₂ ≤ pEnv ∧ EnvCredit mode M Φ ρ Γ₁ p₁ ∧ EnvCredit mode M Φ ρ Γ₂ p₂ := by
  induction hsp generalizing ρ pEnv with
  | nil =>
      cases hcr
      exact ⟨0, 0, Nat.le_refl 0, .nil, .nil⟩
  | cons hs _ ih =>
      cases hcr with
      | consDead hT =>
          cases hs
          obtain ⟨p₁, p₂, hle, h1, h2⟩ := ih hT
          exact ⟨p₁, p₂, hle, .consDead h1, .consDead h2⟩
      | consAffine hcv hT =>
          obtain ⟨p₁, p₂, hle, h1, h2⟩ := ih hT
          cases hs with
          | left _ => exact ⟨_ + p₁, p₂, by omega, .consAffine hcv h1, .consDead h2⟩
          | right _ => exact ⟨p₁, _ + p₂, by omega, .consDead h1, .consAffine hcv h2⟩
          | drop _ => exact ⟨p₁, p₂, by omega, .consDead h1, .consDead h2⟩
          | shareScalar _ hhf =>
              have h0 := credit_of_firstOrder (M := M) (isHeapFree_imp_isFirstOrder hhf)
                (credit_valTyped hcv)
              exact ⟨0 + p₁, 0 + p₂, by omega, .consAffine h0 h1, .consAffine h0 h2⟩
      | consPureFun hA hB hcv hz hT =>
          obtain ⟨p₁, p₂, hle, h1, h2⟩ := ih hT
          cases hs with
          | pureLeft _ _ =>
              exact ⟨p₁, p₂, hle, .consPureFun hA hB hcv hz h1, .consDead h2⟩
          | pureRight _ _ =>
              exact ⟨p₁, p₂, hle, .consDead h1, .consPureFun hA hB hcv hz h2⟩
          | pureDrop _ _ =>
              exact ⟨p₁, p₂, hle, .consDead h1, .consDead h2⟩
          | sharePureFun _ _ =>
              exact ⟨p₁, p₂, hle, .consPureFun hA hB hcv hz h1, .consPureFun hA hB hcv hz h2⟩

/-- Restricting any `EnvCredit` environment to `scalarOnly Γ` zeros `pEnv` and permits any `Φ'`. -/
theorem envCredit_scalarOnly {mode : LFPLMode} {M Φ : Nat} (Φ' : Nat) :
    ∀ {ρ : List LFPLVal} {Γ : Ctx} {pEnv : Nat},
      EnvCredit mode M Φ ρ Γ pEnv → EnvCredit mode M Φ' ρ (scalarOnly Γ) 0
  | _, _, _, .nil => .nil
  | _, _, _, .consDead h => .consDead (envCredit_scalarOnly Φ' h)
  | _, _, _, .consAffine (A := A) hcv h => by
      have hT := envCredit_scalarOnly Φ' h
      simp only [scalarOnly]
      cases hhf : IsHeapFree A with
      | false => exact .consDead hT
      | true =>
          have h0 := credit_of_firstOrder (M := M) (isHeapFree_imp_isFirstOrder hhf)
            (credit_valTyped hcv)
          simpa only [↓reduceIte, Nat.zero_add] using EnvCredit.consAffine h0 hT
  | _, _, _, .consPureFun _ _ _ _ h => .consDead (envCredit_scalarOnly Φ' h)

/-- Masking an `EnvCredit` environment along `CtxCap Γ cap Γ'` preserves `EnvCredit` with
`p' ≤ pEnv` and bounds the exact encoded length `(encEnvP (maskEnv ρ cap)).length` linearly in
`p'`, `ctxPureCount Γ' * Φ`, and `6 * envCells ρ Γ'`. -/
theorem envCredit_maskEnv {mode : LFPLMode} {M Φ : Nat} {ρ : List LFPLVal} {Γ Γ' : Ctx}
    {cap : List Bool} {pEnv : Nat} (hcap : CtxCap Γ cap Γ') (hcr : EnvCredit mode M Φ ρ Γ pEnv) :
    ∃ p', p' ≤ pEnv ∧ EnvCredit mode M Φ (maskEnv ρ cap) Γ' p' ∧
      (encEnvP (maskEnv ρ cap)).length ≤
        ctxMaskBase Γ' + 6 * envCells ρ Γ' + p' + ctxPureCount Γ' * Φ := by
  induction hcap generalizing ρ pEnv with
  | nil =>
      cases hcr
      refine ⟨0, Nat.le_refl 0, .nil, ?_⟩
      simp only [maskEnv, encEnvP, tagENil, op6, ctxMaskBase, envCells, ctxPureCount,
        List.length_cons, List.length_nil]
      omega
  | keepAffine A _ ih =>
      cases hcr with
      | consAffine hcv hT =>
          obtain ⟨p', hle, hcr', hsz⟩ := ih hT
          have hvb := encValP_length_le_of_credit hcv
          refine ⟨_ + p', by omega, .consAffine hcv hcr', ?_⟩
          simp only [maskEnv, encEnvP_cons_length, ctxMaskBase, envCells, ctxPureCount]
          omega
  | keepPureFun A B _ ih =>
      cases hcr with
      | consPureFun hA hB hcv hz hT =>
          obtain ⟨p', hle, hcr', hsz⟩ := ih hT
          have hvb := encValP_length_le_of_credit hcv
          simp only [tyBytes, hz, Nat.mul_zero, Nat.zero_add] at hvb
          refine ⟨p', hle, .consPureFun hA hB hcv hz hcr', ?_⟩
          simp only [maskEnv, encEnvP_cons_length, ctxMaskBase, envCells, hz, ctxPureCount,
            Nat.add_mul, Nat.one_mul]
          omega
  | drop _ _ ih =>
      cases hcr with
      | consDead hT =>
          obtain ⟨p', hle, hcr', hsz⟩ := ih hT
          refine ⟨p', hle, .consDead hcr', ?_⟩
          simp only [maskEnv, encEnvP_cons_length, encValP, tagVUnit, op6, List.length_cons,
            List.length_nil, ctxMaskBase, envCells, ctxPureCount]
          omega
      | consAffine _ hT =>
          obtain ⟨p', hle, hcr', hsz⟩ := ih hT
          refine ⟨p', by omega, .consDead hcr', ?_⟩
          simp only [maskEnv, encEnvP_cons_length, encValP, tagVUnit, op6, List.length_cons,
            List.length_nil, ctxMaskBase, envCells, ctxPureCount]
          omega
      | consPureFun _ _ _ _ hT =>
          obtain ⟨p', hle, hcr', hsz⟩ := ih hT
          refine ⟨p', hle, .consDead hcr', ?_⟩
          simp only [maskEnv, encEnvP_cons_length, encValP, tagVUnit, op6, List.length_cons,
            List.length_nil, ctxMaskBase, envCells, ctxPureCount]
          omega

/-- Mode-indexed asymptotic growth scale: polynomial `(M + 1) ^ k` for `LFPL₁` (`.firstOrder`) and
exponential `2 ^ (k * (M + 1))` for higher-order `LFPL` (`.higherOrder`). -/
def modeGrowth : LFPLMode → Nat → Nat → Nat
  | .firstOrder, M, d => (M + 1) ^ d
  | .higherOrder, M, k => 2 ^ (k * (M + 1))

private theorem exp2_pos (n : Nat) : 1 ≤ 2 ^ n :=
  Nat.one_le_pow n 2 (by decide)

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := nat_le_two_pow n
      have hpos := exp2_pos n
      rw [Nat.pow_succ]
      omega

private theorem modeGrowth_pos (mode : LFPLMode) (M k : Nat) : 1 ≤ modeGrowth mode M k := by
  cases mode with
  | firstOrder => exact Nat.one_le_pow k (M + 1) (Nat.succ_pos M)
  | higherOrder => exact exp2_pos (k * (M + 1))

private theorem modeGrowth_mono (mode : LFPLMode) (M : Nat) {k k' : Nat} (hk : k ≤ k') :
    modeGrowth mode M k ≤ modeGrowth mode M k' := by
  cases mode with
  | firstOrder => exact Nat.pow_le_pow_right (Nat.succ_pos M) hk
  | higherOrder => exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (M + 1) hk)

private theorem modeGrowth_ge_succ (mode : LFPLMode) (M : Nat) :
    M + 1 ≤ modeGrowth mode M 1 := by
  cases mode with
  | firstOrder => simp only [modeGrowth, Nat.pow_one]; exact le_rfl
  | higherOrder => simp only [modeGrowth, Nat.one_mul]; exact nat_le_two_pow (M + 1)

private theorem modeGrowth_mul_succ (mode : LFPLMode) (M k : Nat) :
    (M + 1) * modeGrowth mode M k ≤ modeGrowth mode M (k + 1) := by
  cases mode with
  | firstOrder =>
      simp only [modeGrowth, Nat.pow_succ]
      rw [Nat.mul_comm]
  | higherOrder =>
      simp only [modeGrowth]
      have h1 := Nat.mul_le_mul_right (2 ^ (k * (M + 1))) (nat_le_two_pow (M + 1))
      have heq : 2 ^ (M + 1) * 2 ^ (k * (M + 1)) = 2 ^ ((k + 1) * (M + 1)) := by
        rw [← Nat.pow_add, show M + 1 + k * (M + 1) = (k + 1) * (M + 1) by
          rw [Nat.add_mul, Nat.one_mul]; omega]
      omega

private theorem envCells_maskEnv_eq {mode : LFPLMode} {ρ : List LFPLVal} {Γ Γ' : Ctx}
    {cap : List Bool} (hcap : CtxCap Γ cap Γ') (hwt : EnvTyped mode ρ Γ) :
    envCells (maskEnv ρ cap) Γ' = envCells ρ Γ' := by
  induction hcap generalizing ρ with
  | nil => cases hwt; rfl
  | keepAffine _ _ ih =>
      cases hwt with | consAffine _ hT => simp only [maskEnv, envCells, ih hT]
  | keepPureFun _ _ _ ih =>
      cases hwt with | consPureFun _ _ _ _ hT => simp only [maskEnv, envCells, ih hT]
  | drop _ _ ih =>
      cases hwt with
      | consDead hT => simp only [maskEnv, envCells, ih hT]
      | consAffine _ hT => simp only [maskEnv, envCells, ih hT]
      | consPureFun _ _ _ _ hT => simp only [maskEnv, envCells, ih hT]

/-- **Theorem 1.1 (`lfpl_credit_bound`):**
Unified quantitative soundness for BOTH `LFPL₁` (`.firstOrder`, `modeGrowth = (M + 1) ^ d`) and
higher-order `LFPL` (`.higherOrder`, `modeGrowth = 2 ^ (k * (M + 1))`): every well-typed derivation
terminates with both `steps + pv` and peak intermediate value encoding length `vmax` bounded by
`pEnv + K * Φ + c * modeGrowth mode M k`. -/
theorem lfpl_credit_bound {mode : LFPLMode} {Γ : Ctx} {e : LFPLTerm} {T : LFPLTy}
    (ht : HasLFPLType mode Γ e T) :
    ∃ K c k, ∀ M Φ ρ pEnv,
      EnvCredit mode M Φ ρ Γ pEnv →
      envCells ρ Γ ≤ M →
      ∃ v steps vmax pv,
        EvalLFPLMax ρ e v steps vmax ∧
        steps + pv ≤ pEnv + K * Φ + c * modeGrowth mode M k ∧
        vmax ≤ pEnv + K * Φ + c * modeGrowth mode M k ∧
        Credit mode M T v pv := by
  induction ht with
  | @varAffine _ _ A hget =>
      refine ⟨0, tyBytes A + 7, 1, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨v, pv, hgetv, hpv, hcv⟩ := envCredit_lookup_affine hcr hget
      obtain ⟨v', hgetv', _, hvc⟩ := envTyped_lookup_affine (envCredit_to_envTyped hcr) hget
      rw [hgetv] at hgetv'; injection hgetv' with heqv; subst heqv
      have hvb := encValP_length_le_of_credit hcv
      have hM := modeGrowth_ge_succ mode M
      have hmul : (tyBytes A + 7) * (M + 1) ≤ (tyBytes A + 7) * modeGrowth mode M 1 :=
        Nat.mul_le_mul_left _ hM
      refine ⟨v, 1, (encValP v).length, pv, .var hgetv, ?_, ?_, hcv⟩
      · simp only [Nat.add_mul, Nat.mul_add] at hmul ⊢; omega
      · simp only [Nat.add_mul, Nat.mul_add] at hmul ⊢; omega
  | varPureFun _ _ hget =>
      refine ⟨1, 1, 0, fun M Φ ρ pEnv hcr _ => ?_⟩
      obtain ⟨v, hgetv, hcv, hz⟩ := envCredit_lookup_pureFun hcr hget
      have hvb := encValP_length_le_of_credit hcv
      simp only [tyBytes, hz, Nat.mul_zero, Nat.zero_add] at hvb
      have h10 := modeGrowth_pos mode M 0
      exact ⟨v, 1, (encValP v).length, Φ, .var hgetv, by omega, by omega, hcv⟩
  | unit =>
      refine ⟨0, 6, 0, fun M _ _ _ _ _ => ?_⟩
      have h10 := modeGrowth_pos mode M 0
      exact ⟨.unit, 1, 6, 0, .unit, by omega, by omega, rfl⟩
  | bLit b =>
      refine ⟨0, 6, 0, fun M _ _ _ _ _ => ?_⟩
      have h10 := modeGrowth_pos mode M 0
      exact ⟨.bool b, 1, 6, 0, .bLit b, by omega, by omega, ⟨b, rfl⟩⟩
  | ifB hsp _ _ _ ihc iht ihf =>
      obtain ⟨Kc, cc, kc, hbc⟩ := ihc
      obtain ⟨Kt, ct, kt, hbt⟩ := iht
      obtain ⟨Kf, cf, kf, hbf⟩ := ihf
      let K := Kc + max Kt Kf
      let c := 1 + cc + max ct cf
      let k := max kc (max kt kf)
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂, hp, hcr1, hcr2⟩ := envCredit_split hsp hcr
      obtain ⟨_, _, hcm⟩ := envCells_split hsp (envCredit_to_envTyped hcr)
      obtain ⟨vc, s₁, m₁, _, hevc, hsc, hmc, hcvc⟩ := hbc M Φ ρ p₁ hcr1 (by omega)
      rcases hcvc with ⟨b, rfl⟩
      have h1k := modeGrowth_pos mode M k
      have hkc := Nat.mul_le_mul_left cc (modeGrowth_mono mode M (k' := k) (le_max_left kc (max kt kf)))
      have hkt := Nat.mul_le_mul_left ct
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_left kt kf) (le_max_right kc _)))
      have hkf := Nat.mul_le_mul_left cf
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_right kt kf) (le_max_right kc _)))
      cases b with
      | true =>
          obtain ⟨vr, s₂, m₂, pvr, hevt, hst, hmt, hcvr⟩ := hbt M Φ ρ p₂ hcr2 (by omega)
          have hK : Kc * Φ + Kt * Φ ≤ K * Φ := by
            dsimp only [K]; rw [Nat.add_mul]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right Φ (le_max_left _ _)) _
          have hC : 1 + cc * modeGrowth mode M kc + ct * modeGrowth mode M kt ≤
              c * modeGrowth mode M k := by
            dsimp only [c]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            have := Nat.mul_le_mul_right (modeGrowth mode M k) (le_max_left ct cf); omega
          exact ⟨vr, 1 + s₁ + s₂, max m₁ m₂, pvr, .ifTrue hevc hevt, by omega, by omega, hcvr⟩
      | false =>
          obtain ⟨vr, s₂, m₂, pvr, hevf, hsf, hmf, hcvr⟩ := hbf M Φ ρ p₂ hcr2 (by omega)
          have hK : Kc * Φ + Kf * Φ ≤ K * Φ := by
            dsimp only [K]; rw [Nat.add_mul]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right Φ (le_max_right _ _)) _
          have hC : 1 + cc * modeGrowth mode M kc + cf * modeGrowth mode M kf ≤
              c * modeGrowth mode M k := by
            dsimp only [c]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            have := Nat.mul_le_mul_right (modeGrowth mode M k) (le_max_right ct cf); omega
          exact ⟨vr, 1 + s₁ + s₂, max m₁ m₂, pvr, .ifFalse hevc hevf, by omega, by omega, hcvr⟩
  | @pair _ _ _ _ _ A B hsp h1 h2 ih1 ih2 =>
      obtain ⟨K1, c1, k1, hb1⟩ := ih1
      obtain ⟨K2, c2, k2, hb2⟩ := ih2
      let K := K1 + K2
      let c := 7 + tyBytes A + tyBytes B + 6 + c1 + c2
      let k := max 1 (max k1 k2)
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂, hp, hcr1, hcr2⟩ := envCredit_split hsp hcr
      obtain ⟨hwt1, hwt2, hcm⟩ := envCells_split hsp (envCredit_to_envTyped hcr)
      obtain ⟨v₁, s₁, m₁, pv₁, hev1, hs1, hm1, hcv1⟩ := hb1 M Φ ρ p₁ hcr1 (by omega)
      obtain ⟨v₂, s₂, m₂, pv₂, hev2, hs2, hm2, hcv2⟩ := hb2 M Φ ρ p₂ hcr2 (by omega)
      have hcells1 := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev1) h1 hwt1).2
      have hcells2 := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev2) h2 hwt2).2
      have hcrP : Credit mode M (.tensor A B) (.pair v₁ v₂) (pv₁ + pv₂) :=
        ⟨v₁, v₂, pv₁, pv₂, rfl, le_rfl, hcv1, hcv2⟩
      have hszP := encValP_length_le_of_credit hcrP
      simp only [tyBytes, valCells] at hszP
      have h1k := modeGrowth_pos mode M k
      have hMk : M + 1 ≤ modeGrowth mode M k :=
        le_trans (modeGrowth_ge_succ mode M) (modeGrowth_mono mode M (k' := k) (le_max_left 1 _))
      have hk1 := Nat.mul_le_mul_left c1
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_left k1 k2) (le_max_right 1 _)))
      have hk2 := Nat.mul_le_mul_left c2
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_right k1 k2) (le_max_right 1 _)))
      have hK : K1 * Φ + K2 * Φ = K * Φ := (Nat.add_mul K1 K2 Φ).symm
      have hC : 6 + tyBytes A + tyBytes B + 6 * M + 1 + c1 * modeGrowth mode M k1 +
          c2 * modeGrowth mode M k2 ≤ c * modeGrowth mode M k := by
        dsimp only [c]
        have h6M : 6 * M ≤ 6 * modeGrowth mode M k := Nat.mul_le_mul_left 6 (by omega)
        have hbase := Nat.mul_le_mul_left (7 + tyBytes A + tyBytes B) h1k
        simp only [Nat.add_mul, Nat.mul_one] at hbase ⊢; omega
      exact ⟨.pair v₁ v₂, 1 + s₁ + s₂, max (encValP (.pair v₁ v₂)).length (max m₁ m₂), pv₁ + pv₂,
        .pair hev1 hev2, by omega, by omega, hcrP⟩
  | letPair hsp he _ ihe ihb =>
      obtain ⟨K1, c1, k1, hb1⟩ := ihe
      obtain ⟨K2, c2, k2, hb2⟩ := ihb
      let K := K1 + K2
      let c := 1 + c1 + c2
      let k := max k1 k2
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂, hp, hcr1, hcr2⟩ := envCredit_split hsp hcr
      obtain ⟨hwt1, _, hcm⟩ := envCells_split hsp (envCredit_to_envTyped hcr)
      obtain ⟨vp, s₁, m₁, pvp, hev1, hs1, hm1, hcvp⟩ := hb1 M Φ ρ p₁ hcr1 (by omega)
      rcases hcvp with ⟨v₁, v₂, pv₁, pv₂, rfl, hpv, hcv1, hcv2⟩
      have hcells1 := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev1) he hwt1).2
      simp only [valCells] at hcells1
      obtain ⟨vr, s₂, m₂, pvr, hev2, hs2, hm2, hcvr⟩ :=
        hb2 M Φ (v₁ :: v₂ :: ρ) (pv₁ + (pv₂ + p₂))
          (.consAffine hcv1 (.consAffine hcv2 hcr2)) (by simp only [envCells]; omega)
      have h1k := modeGrowth_pos mode M k
      have hk1 := Nat.mul_le_mul_left c1 (modeGrowth_mono mode M (k' := k) (le_max_left k1 k2))
      have hk2 := Nat.mul_le_mul_left c2 (modeGrowth_mono mode M (k' := k) (le_max_right k1 k2))
      have hK : K1 * Φ + K2 * Φ = K * Φ := (Nat.add_mul K1 K2 Φ).symm
      have hC : 1 + c1 * modeGrowth mode M k1 + c2 * modeGrowth mode M k2 ≤
          c * modeGrowth mode M k := by
        dsimp only [c]; simp only [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨vr, 1 + s₁ + s₂, max m₁ m₂, pvr, .letPair hev1 hev2, by omega, by omega, hcvr⟩
  | @inl _ _ A B he ihe =>
      obtain ⟨K1, c1, k1, hb1⟩ := ihe
      let c := 7 + max (tyBytes A) (tyBytes B) + 6 + c1
      let k := max 1 k1
      refine ⟨K1, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨v₁, s₁, m₁, pv₁, hev1, hs1, hm1, hcv1⟩ := hb1 M Φ ρ pEnv hcr hm
      have hcells1 := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev1) he
        (envCredit_to_envTyped hcr)).2
      have hcrS : Credit mode M (.sum A B) (.inl v₁) pv₁ := Or.inl ⟨v₁, rfl, hcv1⟩
      have hszS := encValP_length_le_of_credit hcrS
      simp only [tyBytes, valCells] at hszS
      have h1k := modeGrowth_pos mode M k
      have hMk : M + 1 ≤ modeGrowth mode M k :=
        le_trans (modeGrowth_ge_succ mode M) (modeGrowth_mono mode M (k' := k) (le_max_left 1 k1))
      have hk1 := Nat.mul_le_mul_left c1 (modeGrowth_mono mode M (k' := k) (le_max_right 1 k1))
      have hC : 6 + max (tyBytes A) (tyBytes B) + 6 * M + 1 + c1 * modeGrowth mode M k1 ≤
          c * modeGrowth mode M k := by
        dsimp only [c]
        have h6M : 6 * M ≤ 6 * modeGrowth mode M k := Nat.mul_le_mul_left 6 (by omega)
        have hbase := Nat.mul_le_mul_left (7 + max (tyBytes A) (tyBytes B)) h1k
        simp only [Nat.add_mul, Nat.mul_one] at hbase ⊢; omega
      exact ⟨.inl v₁, 1 + s₁, max (encValP (.inl v₁)).length m₁, pv₁, .inl hev1,
        by omega, by omega, hcrS⟩
  | @inr _ _ A B he ihe =>
      obtain ⟨K1, c1, k1, hb1⟩ := ihe
      let c := 7 + max (tyBytes A) (tyBytes B) + 6 + c1
      let k := max 1 k1
      refine ⟨K1, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨v₂, s₁, m₁, pv₂, hev1, hs1, hm1, hcv2⟩ := hb1 M Φ ρ pEnv hcr hm
      have hcells1 := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev1) he
        (envCredit_to_envTyped hcr)).2
      have hcrS : Credit mode M (.sum A B) (.inr v₂) pv₂ := Or.inr ⟨v₂, rfl, hcv2⟩
      have hszS := encValP_length_le_of_credit hcrS
      simp only [tyBytes, valCells] at hszS
      have h1k := modeGrowth_pos mode M k
      have hMk : M + 1 ≤ modeGrowth mode M k :=
        le_trans (modeGrowth_ge_succ mode M) (modeGrowth_mono mode M (k' := k) (le_max_left 1 k1))
      have hk1 := Nat.mul_le_mul_left c1 (modeGrowth_mono mode M (k' := k) (le_max_right 1 k1))
      have hC : 6 + max (tyBytes A) (tyBytes B) + 6 * M + 1 + c1 * modeGrowth mode M k1 ≤
          c * modeGrowth mode M k := by
        dsimp only [c]
        have h6M : 6 * M ≤ 6 * modeGrowth mode M k := Nat.mul_le_mul_left 6 (by omega)
        have hbase := Nat.mul_le_mul_left (7 + max (tyBytes A) (tyBytes B)) h1k
        simp only [Nat.add_mul, Nat.mul_one] at hbase ⊢; omega
      exact ⟨.inr v₂, 1 + s₁, max (encValP (.inr v₂)).length m₁, pv₂, .inr hev1,
        by omega, by omega, hcrS⟩
  | caseSum hsp he _ _ ihe ihl ihr =>
      obtain ⟨Ke, ce, ke, hbe⟩ := ihe
      obtain ⟨Kl, cl, kl, hbl⟩ := ihl
      obtain ⟨Kr, cr, kr, hbr⟩ := ihr
      let K := Ke + max Kl Kr
      let c := 1 + ce + max cl cr
      let k := max ke (max kl kr)
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂, hp, hcr1, hcr2⟩ := envCredit_split hsp hcr
      obtain ⟨hwt1, _, hcm⟩ := envCells_split hsp (envCredit_to_envTyped hcr)
      obtain ⟨vs, s₁, m₁, pvs, hev1, hs1, hm1, hcvs⟩ := hbe M Φ ρ p₁ hcr1 (by omega)
      have hcells1 := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev1) he hwt1).2
      have h1k := modeGrowth_pos mode M k
      have hke := Nat.mul_le_mul_left ce (modeGrowth_mono mode M (k' := k) (le_max_left ke (max kl kr)))
      have hkl := Nat.mul_le_mul_left cl
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_left kl kr) (le_max_right ke _)))
      have hkr := Nat.mul_le_mul_left cr
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_right kl kr) (le_max_right ke _)))
      rcases hcvs with ⟨v₁, rfl, hcv1⟩ | ⟨v₂, rfl, hcv2⟩
      · simp only [valCells] at hcells1
        obtain ⟨vr, s₂, m₂, pvr, hev2, hs2, hm2, hcvr⟩ :=
          hbl M Φ (v₁ :: ρ) (pvs + p₂) (.consAffine hcv1 hcr2) (by simp only [envCells]; omega)
        have hK : Ke * Φ + Kl * Φ ≤ K * Φ := by
          dsimp only [K]; rw [Nat.add_mul]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right Φ (le_max_left _ _)) _
        have hC : 1 + ce * modeGrowth mode M ke + cl * modeGrowth mode M kl ≤
            c * modeGrowth mode M k := by
          dsimp only [c]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          have := Nat.mul_le_mul_right (modeGrowth mode M k) (le_max_left cl cr); omega
        exact ⟨vr, 1 + s₁ + s₂, max m₁ m₂, pvr, .caseInl hev1 hev2, by omega, by omega, hcvr⟩
      · simp only [valCells] at hcells1
        obtain ⟨vr, s₂, m₂, pvr, hev2, hs2, hm2, hcvr⟩ :=
          hbr M Φ (v₂ :: ρ) (pvs + p₂) (.consAffine hcv2 hcr2) (by simp only [envCells]; omega)
        have hK : Ke * Φ + Kr * Φ ≤ K * Φ := by
          dsimp only [K]; rw [Nat.add_mul]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right Φ (le_max_right _ _)) _
        have hC : 1 + ce * modeGrowth mode M ke + cr * modeGrowth mode M kr ≤
            c * modeGrowth mode M k := by
          dsimp only [c]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          have := Nat.mul_le_mul_right (modeGrowth mode M k) (le_max_right cl cr); omega
        exact ⟨vr, 1 + s₁ + s₂, max m₁ m₂, pvr, .caseInr hev1 hev2, by omega, by omega, hcvr⟩
  | nil =>
      refine ⟨0, 12, 0, fun M _ _ _ _ _ => ?_⟩
      have h10 := modeGrowth_pos mode M 0
      exact ⟨.word [], 1, 12, 0, .nil, by omega, by omega, ⟨[], rfl⟩⟩
  | cons hsp1 hsp2 hd _ htl ihd ihb ihtl =>
      obtain ⟨K1, c1, k1, h1⟩ := ihd
      obtain ⟨K2, c2, k2, h2⟩ := ihb
      obtain ⟨K3, c3, k3, h3⟩ := ihtl
      let K := K1 + K2 + K3
      let c := 18 + c1 + c2 + c3
      let k := max 1 (max k1 (max k2 k3))
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂₃, hp1, hcr1, hcr23⟩ := envCredit_split hsp1 hcr
      obtain ⟨p₂, p₃, hp2, hcr2, hcr3⟩ := envCredit_split hsp2 hcr23
      obtain ⟨hwt1, hwt23, hcm1⟩ := envCells_split hsp1 (envCredit_to_envTyped hcr)
      obtain ⟨_, hwt3, hcm2⟩ := envCells_split hsp2 hwt23
      obtain ⟨vd, s₁, m₁, _, hev1, hs1, hm1, hcvd⟩ := h1 M Φ ρ p₁ hcr1 (by omega)
      obtain ⟨vb, s₂, m₂, _, hev2, hs2, hm2, hcvb⟩ := h2 M Φ ρ p₂ hcr2 (by omega)
      obtain ⟨vt, s₃, m₃, _, hev3, hs3, hm3, hcvt⟩ := h3 M Φ ρ p₃ hcr3 (by omega)
      rcases hcvd with rfl; rcases hcvb with ⟨bit, rfl⟩; rcases hcvt with ⟨ws, rfl⟩
      have hcd := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev1) hd hwt1).2
      have hct := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev3) htl hwt3).2
      simp only [valCells] at hcd hct
      have hMk : M + 1 ≤ modeGrowth mode M k :=
        le_trans (modeGrowth_ge_succ mode M) (modeGrowth_mono mode M (k' := k) (le_max_left 1 _))
      have hk1 := Nat.mul_le_mul_left c1
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_left k1 _) (le_max_right 1 _)))
      have hk2 := Nat.mul_le_mul_left c2
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_left k2 k3)
          (le_trans (le_max_right k1 _) (le_max_right 1 _))))
      have hk3 := Nat.mul_le_mul_left c3
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_right k2 k3)
          (le_trans (le_max_right k1 _) (le_max_right 1 _))))
      have hK : K1 * Φ + K2 * Φ + K3 * Φ = K * Φ := by dsimp only [K]; simp only [Nat.add_mul]
      have hC : 18 * (M + 1) + c1 * modeGrowth mode M k1 + c2 * modeGrowth mode M k2 +
          c3 * modeGrowth mode M k3 ≤ c * modeGrowth mode M k := by
        dsimp only [c]; have h18 := Nat.mul_le_mul_left 18 hMk; simp only [Nat.add_mul]; omega
      refine ⟨.word (bit :: ws), 1 + s₁ + s₂ + s₃,
        max (encValP (.word (bit :: ws))).length (max m₁ (max m₂ m₃)), 0,
        .cons hev1 hev2 hev3, by omega, ?_, ⟨bit :: ws, rfl⟩⟩
      simp only [encValP_word_length, List.length_cons]; omega
  | @matchWord _ _ Γ₂ _ _ _ _ hsp he _ _ ihe ihn ihc =>
      obtain ⟨Ke, ce, ke, hbe⟩ := ihe
      obtain ⟨Kn, cn, kn, hbn⟩ := ihn
      obtain ⟨Kc, cc, kc, hbc⟩ := ihc
      let K := Ke + max Kn Kc
      let c := 1 + ce + max cn cc
      let k := max ke (max kn kc)
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂, hp, hcr1, hcr2⟩ := envCredit_split hsp hcr
      obtain ⟨hwt1, _, hcm⟩ := envCells_split hsp (envCredit_to_envTyped hcr)
      obtain ⟨vw, s₁, m₁, _, hev1, hs1, hm1, hcvw⟩ := hbe M Φ ρ p₁ hcr1 (by omega)
      rcases hcvw with ⟨ws, rfl⟩
      have hcells1 := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev1) he hwt1).2
      simp only [valCells] at hcells1
      have h1k := modeGrowth_pos mode M k
      have hke := Nat.mul_le_mul_left ce (modeGrowth_mono mode M (k' := k) (le_max_left ke (max kn kc)))
      have hkn := Nat.mul_le_mul_left cn
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_left kn kc) (le_max_right ke _)))
      have hkc := Nat.mul_le_mul_left cc
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_right kn kc) (le_max_right ke _)))
      cases ws with
      | nil =>
          obtain ⟨vr, s₂, m₂, pvr, hev2, hs2, hm2, hcvr⟩ := hbn M Φ ρ p₂ hcr2 (by omega)
          have hK : Ke * Φ + Kn * Φ ≤ K * Φ := by
            dsimp only [K]; rw [Nat.add_mul]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right Φ (le_max_left _ _)) _
          have hC : 1 + ce * modeGrowth mode M ke + cn * modeGrowth mode M kn ≤
              c * modeGrowth mode M k := by
            dsimp only [c]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            have := Nat.mul_le_mul_right (modeGrowth mode M k) (le_max_left cn cc); omega
          exact ⟨vr, 1 + s₁ + s₂, max m₁ m₂, pvr, .matchNil hev1 hev2, by omega, by omega, hcvr⟩
      | cons b bs =>
          have hcrC : EnvCredit mode M Φ (.diamond :: .bool b :: .word bs :: ρ)
              (.affine .diamond :: .affine .bool :: .affine .word :: Γ₂) (0 + (0 + (0 + p₂))) :=
            .consAffine rfl (.consAffine ⟨b, rfl⟩ (.consAffine ⟨bs, rfl⟩ hcr2))
          have hmC : envCells (.diamond :: .bool b :: .word bs :: ρ)
              (.affine .diamond :: .affine .bool :: .affine .word :: Γ₂) ≤ M := by
            simp only [envCells, valCells, List.length_cons] at hcells1 ⊢; omega
          obtain ⟨vr, s₂, m₂, pvr, hev2, hs2, hm2, hcvr⟩ := hbc M Φ _ _ hcrC hmC
          have hK : Ke * Φ + Kc * Φ ≤ K * Φ := by
            dsimp only [K]; rw [Nat.add_mul]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right Φ (le_max_right _ _)) _
          have hC : 1 + ce * modeGrowth mode M ke + cc * modeGrowth mode M kc ≤
              c * modeGrowth mode M k := by
            dsimp only [c]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            have := Nat.mul_le_mul_right (modeGrowth mode M k) (le_max_right cn cc); omega
          exact ⟨vr, 1 + s₁ + s₂, max m₁ m₂, pvr, .matchCons hev1 hev2, by omega, by omega, hcvr⟩
  | @foldWord Γ_f _ _ _ _ eStep C hfo hsp hw hn hs ihw ihn ihs =>
      obtain ⟨Kw, cw, kw, hbw⟩ := ihw
      obtain ⟨Kn, cn, kn, hbn⟩ := ihn
      obtain ⟨_, cs, ks, hbs⟩ := ihs
      let K := Kw + Kn
      let c := 1 + cw + cn + (1 + cs) + tyBytes C + 6
      let k := max 1 (max kw (max kn (ks + 1)))
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂, hp, hcr1, hcr2⟩ := envCredit_split hsp hcr
      obtain ⟨hwt1, hwt2, hcm⟩ := envCells_split hsp (envCredit_to_envTyped hcr)
      obtain ⟨vw, s₁, m₁, _, hevw, hsw, hmw, hcvw⟩ := hbw M Φ ρ p₁ hcr1 (by omega)
      rcases hcvw with ⟨ws, rfl⟩
      obtain ⟨v₀, s₂, m₂, _, hevn, hsn, hmn, _⟩ := hbn M Φ ρ p₂ hcr2 (by omega)
      have hcw_cells := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hevw) hw hwt1).2
      have ⟨hv0_t, hcn_cells⟩ := lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hevn) hn hwt2
      simp only [valCells] at hcw_cells
      have hcr_sc := envCredit_scalarOnly 0 hcr
      have ⟨hwt_sc, hsc_z⟩ := envTyped_scalarOnly (envCredit_to_envTyped hcr)
      have hfold : ∀ us : Word, us.length + valCells v₀ ≤ M →
          ∃ v s₃ m₃, EvalFoldMax ρ eStep us v₀ v s₃ m₃ ∧
            ValTyped mode v C ∧ valCells v ≤ us.length + valCells v₀ ∧
            s₃ ≤ us.length * (1 + cs * modeGrowth mode M ks) ∧
            m₃ ≤ max (encValP v₀).length (cs * modeGrowth mode M ks) := by
        intro us
        induction us with
        | nil =>
            intro _
            exact ⟨v₀, 0, (encValP v₀).length, .nil, hv0_t, by omega, Nat.zero_le _, le_max_left _ _⟩
        | cons b bs ih =>
            intro hus
            obtain ⟨acc, sa, ma, hevf, hacc_t, hacc_c, hsa, hma⟩ :=
              ih (by simp only [List.length_cons] at hus; omega)
            have hcd_st : Credit mode M .diamond .diamond 0 := rfl
            have hcb_st : Credit mode M .bool (.bool b) 0 := ⟨b, rfl⟩
            have hcr_st : EnvCredit mode M 0 (.diamond :: .bool b :: acc :: ρ)
                (.affine .diamond :: .affine .bool :: .affine C :: scalarOnly Γ_f) 0 :=
              .consAffine hcd_st
                (.consAffine hcb_st (.consAffine (credit_of_firstOrder hfo hacc_t) hcr_sc))
            have hm_st : envCells (.diamond :: .bool b :: acc :: ρ)
                (.affine .diamond :: .affine .bool :: .affine C :: scalarOnly Γ_f) ≤ M := by
              simp only [envCells, valCells, hsc_z, List.length_cons] at hus ⊢; omega
            obtain ⟨v', s_st, m_st, _, hevst, hsst, hmst, _⟩ := hbs M 0 _ 0 hcr_st hm_st
            have ⟨hv'_t, hv'_c⟩ := lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hevst) hs
              (.consAffine .diamond (.consAffine (.bool b) (.consAffine hacc_t hwt_sc)))
            simp only [envCells, valCells, hsc_z, Nat.add_zero] at hv'_c
            simp only [Nat.zero_add, Nat.mul_zero] at hsst hmst
            refine ⟨v', 1 + sa + s_st, max ma m_st, .cons hevf hevst, hv'_t,
              by simp only [List.length_cons]; omega, ?_, by omega⟩
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      obtain ⟨vr, s₃, m₃, hevf, hvr_t, _, hs₃, hm₃⟩ := hfold ws (by omega)
      have h1k := modeGrowth_pos mode M k
      have hMk : M + 1 ≤ modeGrowth mode M k :=
        le_trans (modeGrowth_ge_succ mode M) (modeGrowth_mono mode M (k' := k) (le_max_left 1 _))
      have hkw := Nat.mul_le_mul_left cw
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_left kw _) (le_max_right 1 _)))
      have hkn := Nat.mul_le_mul_left cn
        (modeGrowth_mono mode M (k' := k) (le_trans (le_max_left kn _)
          (le_trans (le_max_right kw _) (le_max_right 1 _))))
      have hks_le : ks + 1 ≤ k :=
        le_trans (le_max_right kn _) (le_trans (le_max_right kw _) (le_max_right 1 _))
      have hfold_b : ws.length * (1 + cs * modeGrowth mode M ks) ≤
          (1 + cs) * modeGrowth mode M k := by
        have hws1 : ws.length ≤ M + 1 := by omega
        have h1ks := modeGrowth_pos mode M ks
        have hinner : 1 + cs * modeGrowth mode M ks ≤ (1 + cs) * modeGrowth mode M ks := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hmul := Nat.mul_le_mul hws1 hinner
        have hmul2 : (M + 1) * ((1 + cs) * modeGrowth mode M ks) ≤
            (1 + cs) * modeGrowth mode M (ks + 1) := by
          rw [Nat.mul_left_comm]
          exact Nat.mul_le_mul_left (1 + cs) (modeGrowth_mul_succ mode M ks)
        have hmul3 := Nat.mul_le_mul_left (1 + cs) (modeGrowth_mono mode M hks_le)
        omega
      have hv0_sz := encValP_length_le_of_credit (credit_of_firstOrder (M := M) hfo hv0_t)
      have hcs_k : cs * modeGrowth mode M ks ≤ (1 + cs) * modeGrowth mode M k := by
        have h1 := Nat.mul_le_mul_left cs
          (modeGrowth_mono mode M (le_trans (Nat.le_succ ks) hks_le))
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hK : Kw * Φ + Kn * Φ = K * Φ := (Nat.add_mul Kw Kn Φ).symm
      have hC : 1 + cw * modeGrowth mode M kw + cn * modeGrowth mode M kn +
          (1 + cs) * modeGrowth mode M k + (tyBytes C + 6 * M) ≤ c * modeGrowth mode M k := by
        dsimp only [c]
        have h6M : 6 * M ≤ 6 * modeGrowth mode M k := Nat.mul_le_mul_left 6 (by omega)
        have htb : tyBytes C ≤ tyBytes C * modeGrowth mode M k := Nat.le_mul_of_pos_right _ h1k
        simp only [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨vr, 1 + s₁ + s₂ + s₃, max m₁ (max m₂ m₃), 0, .foldWord hevw hevn hevf,
        by omega, by omega, credit_of_firstOrder hfo hvr_t⟩
  | @foldWordHO Γ_ho _ _ eStep A B hm hA hB hw hn hs ihw ihn ihs =>
      subst hm
      obtain ⟨Kw, cw, kw, hbw⟩ := ihw
      obtain ⟨_, cn, kn, hbn⟩ := ihn
      obtain ⟨Ks, cs, ks, hbs⟩ := ihs
      let R := Ks + 3
      let k0 := max kn ks
      let C0 := cn + cs + 1
      let c := 1 + cw + C0 + C0
      let k := max kw (R + k0)
      refine ⟨Kw, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨vw, s₁, m₁, _, hevw, hsw, hmw, hcvw⟩ := hbw M Φ ρ pEnv hcr hm
      rcases hcvw with ⟨ws, rfl⟩
      have hcw_cells := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hevw) hw
        (envCredit_to_envTyped hcr)).2
      simp only [valCells] at hcw_cells
      have hcr_sc := envCredit_scalarOnly 0 hcr
      have ⟨hwt_sc, hsc_z⟩ := envTyped_scalarOnly (envCredit_to_envTyped hcr)
      obtain ⟨v₀, s₂, m₂, p₀, hevn, hsn, hmn, hcv0⟩ := hbn M 0 ρ 0 hcr_sc (by omega)
      have ⟨_, hv0_z⟩ := lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hevn) hn hwt_sc
      rw [hsc_z] at hv0_z
      have hv0_eq0 : valCells v₀ = 0 := Nat.eq_zero_of_le_zero hv0_z
      simp only [Nat.zero_add, Nat.mul_zero, modeGrowth] at hsn hmn
      let B0 := C0 * 2 ^ (k0 * (M + 1))
      have h1k0 := exp2_pos (k0 * (M + 1))
      have hB0_pos : 1 ≤ B0 := by
        dsimp only [B0, C0]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hB0_n : cn * 2 ^ (kn * (M + 1)) ≤ B0 := by
        have := Nat.mul_le_mul_left cn
          (modeGrowth_mono .higherOrder M (k' := k0) (le_max_left kn ks))
        dsimp only [B0, C0, modeGrowth] at this ⊢; simp only [Nat.add_mul]; omega
      have hB0_s : cs * 2 ^ (ks * (M + 1)) ≤ B0 := by
        have := Nat.mul_le_mul_left cs
          (modeGrowth_mono .higherOrder M (k' := k0) (le_max_right kn ks))
        dsimp only [B0, C0, modeGrowth] at this ⊢; simp only [Nat.add_mul]; omega
      have hfold : ∀ us : Word,
          ∃ v s₃ m₃ pv, EvalFoldMax ρ eStep us v₀ v s₃ m₃ ∧
            Credit .higherOrder M (.lollipop A B) v pv ∧ valCells v = 0 ∧
            s₃ + pv ≤ R ^ us.length * B0 ∧ m₃ ≤ R ^ us.length * B0 := by
        intro us
        induction us with
        | nil =>
            have hv0_sz := encValP_length_le_of_credit hcv0
            simp only [tyBytes, hv0_eq0, Nat.mul_zero, Nat.zero_add] at hv0_sz
            exact ⟨v₀, 0, (encValP v₀).length, p₀, .nil, hcv0, hv0_eq0,
              by simp only [List.length_nil, Nat.pow_zero, Nat.one_mul]; omega,
              by simp only [List.length_nil, Nat.pow_zero, Nat.one_mul]; omega⟩
        | cons b bs ih =>
            obtain ⟨acc, sa, ma, p_acc, hevf, hcr_acc, hacc_z, hsa, hma⟩ := ih
            have hcb_st : Credit .higherOrder M .bool (.bool b) 0 := ⟨b, rfl⟩
            have hcr_st : EnvCredit .higherOrder M p_acc (.diamond :: .bool b :: acc :: ρ)
                (.dead :: .affine .bool :: .pureFun A B :: scalarOnly Γ_ho) 0 :=
              .consDead (.consAffine hcb_st
                (.consPureFun hA hB hcr_acc hacc_z (envCredit_scalarOnly p_acc hcr)))
            have hm_st : envCells (.diamond :: .bool b :: acc :: ρ)
                (.dead :: .affine .bool :: .pureFun A B :: scalarOnly Γ_ho) ≤ M := by
              simp only [envCells, valCells, hacc_z, hsc_z]; omega
            obtain ⟨v', s_st, m_st, pv', hevst, hsst, hmst, hcv'⟩ := hbs M p_acc _ 0 hcr_st hm_st
            have ⟨_, hv'_c⟩ := lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hevst) hs
              (.consDead (.consAffine (.bool b) (.consPureFun hA hB (credit_valTyped hcr_acc)
                hacc_z hwt_sc)))
            simp only [envCells, valCells, hacc_z, hsc_z] at hv'_c
            have hv'_z : valCells v' = 0 := Nat.eq_zero_of_le_zero hv'_c
            simp only [Nat.zero_add, modeGrowth] at hsst hmst
            have hRpos : 1 ≤ R ^ bs.length := Nat.one_le_pow bs.length R (by dsimp only [R]; omega)
            have hstep_eq : R ^ (b :: bs).length * B0 = (Ks + 3) * (R ^ bs.length * B0) := by
              simp only [List.length_cons, Nat.pow_succ, R]; ac_rfl
            have hmul1 : Ks * p_acc ≤ Ks * (R ^ bs.length * B0) :=
              Nat.mul_le_mul_left Ks (by omega)
            have hB0_le : B0 ≤ R ^ bs.length * B0 := Nat.le_mul_of_pos_left B0 hRpos
            refine ⟨v', 1 + sa + s_st, max ma m_st, pv', .cons hevf hevst, hcv', hv'_z, ?_, ?_⟩
            · rw [hstep_eq, Nat.add_mul]; omega
            · rw [hstep_eq, Nat.add_mul]; omega
      obtain ⟨vr, s₃, m₃, pvr, hevf, hcvr, _, hs₃, hm₃⟩ := hfold ws
      have hR_pow : R ^ ws.length ≤ 2 ^ (R * (M + 1)) := by
        have h1 : R ^ ws.length ≤ (2 ^ R) ^ ws.length := Nat.pow_le_pow_left (nat_le_two_pow R) _
        rw [← Nat.pow_mul] at h1
        exact le_trans h1 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left R (by omega)))
      have hfold_exp : R ^ ws.length * B0 ≤ C0 * 2 ^ (k * (M + 1)) := by
        have h1 : R ^ ws.length * B0 ≤ 2 ^ (R * (M + 1)) * (C0 * 2 ^ (k0 * (M + 1))) :=
          Nat.mul_le_mul_right B0 hR_pow
        have heq : 2 ^ (R * (M + 1)) * (C0 * 2 ^ (k0 * (M + 1))) =
            C0 * 2 ^ ((R + k0) * (M + 1)) := by
          rw [Nat.mul_left_comm, ← Nat.pow_add, ← Nat.add_mul]
        have h2 := Nat.mul_le_mul_left C0
          (modeGrowth_mono .higherOrder M (k' := k) (le_max_right kw (R + k0)))
        simp only [modeGrowth] at h2; omega
      have h1k := exp2_pos (k * (M + 1))
      have hkw := Nat.mul_le_mul_left cw
        (modeGrowth_mono .higherOrder M (k' := k) (le_max_left kw (R + k0)))
      have hB0_k : B0 ≤ C0 * 2 ^ (k * (M + 1)) :=
        Nat.mul_le_mul_left C0
          (modeGrowth_mono .higherOrder M (k' := k)
            (le_trans (Nat.le_add_left k0 R) (le_max_right kw _)))
      simp only [modeGrowth] at hkw hsw hmw hsn hmn ⊢
      have hC : 1 + cw * 2 ^ (kw * (M + 1)) + B0 + C0 * 2 ^ (k * (M + 1)) ≤
          c * 2 ^ (k * (M + 1)) := by
        dsimp only [c]; simp only [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨vr, 1 + s₁ + s₂ + s₃, max m₁ (max m₂ m₃), pvr, .foldWord hevw hevn hevf,
        by omega, by omega, hcvr⟩
  | @dupScalar _ _ A hhf _ ihe =>
      obtain ⟨K1, c1, k1, hb1⟩ := ihe
      let c := 7 + 2 * tyBytes A + c1
      refine ⟨K1, c, k1, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨v, s₁, m₁, _, hev1, hs1, hm1, hcv⟩ := hb1 M Φ ρ pEnv hcr hm
      have hv_t := credit_valTyped hcv
      have hz := valCells_zero_of_isHeapFree hv_t hhf
      have hcv0 := credit_of_firstOrder (M := M) (isHeapFree_imp_isFirstOrder hhf) hv_t
      have hcrP : Credit mode M (.tensor A A) (.pair v v) 0 :=
        ⟨v, v, 0, 0, rfl, Nat.le_refl 0, hcv0, hcv0⟩
      have hszP := encValP_length_le_of_credit hcrP
      simp only [tyBytes, valCells, hz, Nat.add_zero, Nat.mul_zero] at hszP
      have h1k := modeGrowth_pos mode M k1
      have hC : 6 + tyBytes A + tyBytes A + 1 + c1 * modeGrowth mode M k1 ≤
          c * modeGrowth mode M k1 := by
        dsimp only [c]
        have hbase := Nat.mul_le_mul_left (7 + 2 * tyBytes A) h1k
        simp only [Nat.add_mul, Nat.mul_one] at hbase ⊢; omega
      exact ⟨.pair v v, 1 + s₁, max (encValP (.pair v v)).length m₁, 0, .dupScalar hev1,
        by omega, by omega, hcrP⟩
  | letIn hsp he _ ihe ihb =>
      obtain ⟨K1, c1, k1, hb1⟩ := ihe
      obtain ⟨K2, c2, k2, hb2⟩ := ihb
      let K := K1 + K2
      let c := 1 + c1 + c2
      let k := max k1 k2
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂, hp, hcr1, hcr2⟩ := envCredit_split hsp hcr
      obtain ⟨hwt1, _, hcm⟩ := envCells_split hsp (envCredit_to_envTyped hcr)
      obtain ⟨v₁, s₁, m₁, pv₁, hev1, hs1, hm1, hcv1⟩ := hb1 M Φ ρ p₁ hcr1 (by omega)
      have hcells1 := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hev1) he hwt1).2
      obtain ⟨vr, s₂, m₂, pvr, hev2, hs2, hm2, hcvr⟩ :=
        hb2 M Φ (v₁ :: ρ) (pv₁ + p₂) (.consAffine hcv1 hcr2) (by simp only [envCells]; omega)
      have h1k := modeGrowth_pos mode M k
      have hk1 := Nat.mul_le_mul_left c1 (modeGrowth_mono mode M (k' := k) (le_max_left k1 k2))
      have hk2 := Nat.mul_le_mul_left c2 (modeGrowth_mono mode M (k' := k) (le_max_right k1 k2))
      have hK : K1 * Φ + K2 * Φ = K * Φ := (Nat.add_mul K1 K2 Φ).symm
      have hC : 1 + c1 * modeGrowth mode M k1 + c2 * modeGrowth mode M k2 ≤
          c * modeGrowth mode M k := by
        dsimp only [c]; simp only [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨vr, 1 + s₁ + s₂, max m₁ m₂, pvr, .letIn hev1 hev2, by omega, by omega, hcvr⟩
  | @lam _ Γ' cap A B body hcap hb ihb =>
      obtain ⟨Kb, cb, kb, hbb⟩ := ihb
      let K := max (ctxPureCount Γ') Kb
      let cClos := 6 + (encTermP body).length + ctxMaskBase Γ' + 6
      let c := 1 + cClos + cb
      let k := max 1 kb
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p', hp', hcr', hsz'⟩ := envCredit_maskEnv hcap hcr
      obtain ⟨hwt', hlist_eq, hcells_le⟩ := envTyped_maskEnv hcap (envCredit_to_envTyped hcr)
      have h1k := modeGrowth_pos mode M k
      have hMk : M + 1 ≤ modeGrowth mode M k :=
        le_trans (modeGrowth_ge_succ mode M) (modeGrowth_mono mode M (k' := k) (le_max_left 1 kb))
      have hkb := Nat.mul_le_mul_left cb (modeGrowth_mono mode M (k' := k) (le_max_right 1 kb))
      let pv := p' + K * Φ + (cClos + cb) * modeGrowth mode M k
      have hsz_clos : (encValP (.clos (maskEnv ρ cap) body)).length ≤ pv := by
        have hlen : (encValP (.clos (maskEnv ρ cap) body)).length =
            6 + (encEnvP (maskEnv ρ cap)).length + (encTermP body).length := by
          simp only [encValP, tagVClos, op6, List.length_append, List.length_cons, List.length_nil]
        have hK1 : ctxPureCount Γ' * Φ ≤ K * Φ := Nat.mul_le_mul_right Φ (le_max_left _ _)
        have h6M : 6 * envCells ρ Γ' ≤ 6 * modeGrowth mode M k := Nat.mul_le_mul_left 6 (by omega)
        have hbase := Nat.le_mul_of_pos_right (6 + (encTermP body).length + ctxMaskBase Γ') h1k
        dsimp only [pv, cClos]; simp only [Nat.add_mul] at hbase ⊢; omega
      have hcrClos : Credit mode M (.lollipop A B) (.clos (maskEnv ρ cap) body) pv := by
        refine ⟨maskEnv ρ cap, body, rfl, .clos hwt' hb, hsz_clos, fun va pa hcva hmc => ?_⟩
        have hm_call : envCells (va :: maskEnv ρ cap) (.affine A :: Γ') ≤ M := by
          simp only [envCells, envCells_maskEnv_eq hcap (envCredit_to_envTyped hcr), ← hlist_eq]
          exact hmc
        obtain ⟨vr, steps, vmax, pr, hevb, hsb, hmb, hcvr⟩ :=
          hbb M Φ (va :: maskEnv ρ cap) (pa + p') (.consAffine hcva hcr') hm_call
        have hKb : Kb * Φ ≤ K * Φ := Nat.mul_le_mul_right Φ (le_max_right _ _)
        have hcb_le : cb * modeGrowth mode M kb ≤ (cClos + cb) * modeGrowth mode M k := by
          rw [Nat.add_mul]; omega
        exact ⟨vr, steps, vmax, pr, hevb, by dsimp only [pv]; omega, by dsimp only [pv]; omega, hcvr⟩
      have hC : 1 + (cClos + cb) * modeGrowth mode M k ≤ c * modeGrowth mode M k := by
        dsimp only [c]; simp only [Nat.add_mul, Nat.one_mul]; omega
      exact ⟨.clos (maskEnv ρ cap) body, 1, (encValP (.clos (maskEnv ρ cap) body)).length, pv,
        .lam A cap body, by dsimp only [pv]; omega, by dsimp only [pv] at hsz_clos ⊢; omega, hcrClos⟩
  | app hsp hf ha ihf iha =>
      obtain ⟨Kf, cf, kf, hbf⟩ := ihf
      obtain ⟨Ka, ca, ka, hba⟩ := iha
      let K := Kf + Ka
      let c := 2 + cf + ca
      let k := max kf ka
      refine ⟨K, c, k, fun M Φ ρ pEnv hcr hm => ?_⟩
      obtain ⟨p₁, p₂, hp, hcr1, hcr2⟩ := envCredit_split hsp hcr
      obtain ⟨hwt1, hwt2, hcm⟩ := envCells_split hsp (envCredit_to_envTyped hcr)
      obtain ⟨vf, s₁, m₁, pvf, hevf, hsf, hmf, hcvf⟩ := hbf M Φ ρ p₁ hcr1 (by omega)
      obtain ⟨va, s₂, m₂, pva, heva, hsa, hma, hcva⟩ := hba M Φ ρ p₂ hcr2 (by omega)
      rcases hcvf with ⟨cenv, body, rfl, _, _, happ⟩
      have hcf_cells := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL hevf) hf hwt1).2
      have hca_cells := (lfpl_diamond_conservation (evalLFPLMax_to_evalLFPL heva) ha hwt2).2
      simp only [valCells] at hcf_cells
      obtain ⟨vr, s₃, m₃, pvr, hevb, hsb, hmb, hcvr⟩ := happ va pva hcva (by omega)
      have h1k := modeGrowth_pos mode M k
      have hkf := Nat.mul_le_mul_left cf (modeGrowth_mono mode M (k' := k) (le_max_left kf ka))
      have hka := Nat.mul_le_mul_left ca (modeGrowth_mono mode M (k' := k) (le_max_right kf ka))
      have hK : Kf * Φ + Ka * Φ = K * Φ := (Nat.add_mul Kf Ka Φ).symm
      have hC : 2 + cf * modeGrowth mode M kf + ca * modeGrowth mode M ka ≤
          c * modeGrowth mode M k := by
        dsimp only [c]; simp only [Nat.add_mul]; omega
      exact ⟨vr, 1 + s₁ + s₂ + (1 + s₃), max m₁ (max m₂ m₃), pvr, .app hevf heva hevb,
        by omega, by omega, hcvr⟩

/-- **Theorem 1.2 (`lfpl1_poly_step_bound`):**
Every closed first-order `LFPL₁` program `e : [.affine .word] ⊢ .word` evaluates on every binary
word `w` to a unique output word `out` within `≤ c * (w.length + 1) ^ d` big-step transitions
(and peak encoded value length `≤ c * (w.length + 1) ^ d`). -/
theorem lfpl1_poly_step_bound {e : LFPLTerm}
    (ht : HasLFPLType .firstOrder [.affine .word] e .word) :
    ∃ c d, ∀ w : Word, ∃ out steps vmax,
      EvalLFPLMax [.word w] e (.word out) steps vmax ∧
      EvalLFPL [.word w] e (.word out) steps ∧
      steps ≤ c * (w.length + 1) ^ d ∧
      vmax ≤ c * (w.length + 1) ^ d ∧
      out.length ≤ w.length := by
  obtain ⟨_, c, d, hb⟩ := lfpl_credit_bound ht
  refine ⟨c, d, fun w => ?_⟩
  have hcw : Credit .firstOrder w.length .word (.word w) 0 := ⟨w, rfl⟩
  have hcr : EnvCredit .firstOrder w.length 0 [.word w] [.affine .word] 0 := .consAffine hcw .nil
  obtain ⟨v, steps, vmax, _, hev, hst, hvm, hcv⟩ := hb w.length 0 [.word w] 0 hcr
    (by simp only [envCells, valCells, Nat.add_zero]; exact le_rfl)
  rcases hcv with ⟨out, rfl⟩
  have hev' := evalLFPLMax_to_evalLFPL hev
  simp only [modeGrowth, Nat.zero_add, Nat.mul_zero] at hst hvm
  exact ⟨out, steps, vmax, hev, hev', by omega, by omega, lfpl_word_nonSizeIncreasing ht hev'⟩

/-- Polynomial step and peak-value bound for closed `LFPL₁` programs taking `Word ⊗ Word`. -/
theorem lfpl1_pair_poly_step_bound {e : LFPLTerm} {T : LFPLTy}
    (ht : HasLFPLType .firstOrder [.affine (.tensor .word .word)] e T) :
    ∃ c d, ∀ x y : Word, ∃ v steps vmax,
      EvalLFPLMax [.pair (.word x) (.word y)] e v steps vmax ∧
      EvalLFPL [.pair (.word x) (.word y)] e v steps ∧
      steps ≤ c * (x.length + y.length + 1) ^ d ∧
      vmax ≤ c * (x.length + y.length + 1) ^ d ∧
      ValTyped .firstOrder v T := by
  obtain ⟨_, c, d, hb⟩ := lfpl_credit_bound ht
  refine ⟨c, d, fun x y => ?_⟩
  have hcp : Credit .firstOrder (x.length + y.length) (.tensor .word .word)
      (.pair (.word x) (.word y)) 0 :=
    ⟨.word x, .word y, 0, 0, rfl, Nat.le_refl 0, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
  have hcr : EnvCredit .firstOrder (x.length + y.length) 0
      [.pair (.word x) (.word y)] [.affine (.tensor .word .word)] 0 := .consAffine hcp .nil
  obtain ⟨v, steps, vmax, _, hev, hst, hvm, hcv⟩ :=
    hb (x.length + y.length) 0 [.pair (.word x) (.word y)] 0 hcr
      (by simp only [envCells, valCells, Nat.add_zero]; exact le_rfl)
  simp only [modeGrowth, Nat.zero_add, Nat.mul_zero] at hst hvm
  exact ⟨v, steps, vmax, hev, evalLFPLMax_to_evalLFPL hev, by omega, by omega, credit_valTyped hcv⟩

/-- **Theorem 1.3 (`higherOrder_lfpl_exp_step_bound`):**
Every closed higher-order `LFPL` program `e : [.affine .word] ⊢ .word` evaluates on every binary
word `w` to a unique output word `out` within `≤ c * 2 ^ (k * (w.length + 1))` big-step transitions
(and peak encoded value length `≤ c * 2 ^ (k * (w.length + 1))`). -/
theorem higherOrder_lfpl_exp_step_bound {e : LFPLTerm}
    (ht : HasLFPLType .higherOrder [.affine .word] e .word) :
    ∃ c k, ∀ w : Word, ∃ out steps vmax,
      EvalLFPLMax [.word w] e (.word out) steps vmax ∧
      EvalLFPL [.word w] e (.word out) steps ∧
      steps ≤ c * 2 ^ (k * (w.length + 1)) ∧
      vmax ≤ c * 2 ^ (k * (w.length + 1)) ∧
      out.length ≤ w.length := by
  obtain ⟨_, c, k, hb⟩ := lfpl_credit_bound ht
  refine ⟨c, k, fun w => ?_⟩
  have hcw : Credit .higherOrder w.length .word (.word w) 0 := ⟨w, rfl⟩
  have hcr : EnvCredit .higherOrder w.length 0 [.word w] [.affine .word] 0 := .consAffine hcw .nil
  obtain ⟨v, steps, vmax, _, hev, hst, hvm, hcv⟩ := hb w.length 0 [.word w] 0 hcr
    (by simp only [envCells, valCells, Nat.add_zero]; exact le_rfl)
  rcases hcv with ⟨out, rfl⟩
  have hev' := evalLFPLMax_to_evalLFPL hev
  simp only [modeGrowth, Nat.zero_add, Nat.mul_zero] at hst hvm
  exact ⟨out, steps, vmax, hev, hev', by omega, by omega, lfpl_word_nonSizeIncreasing ht hev'⟩

end QuantitativeCostSemantics

/-! ## Section 2: `CorePolyTimeFn` CEK Compiler & Physical `BinaryMachine` Compilers -/

section CEKWordCompiler

/-- Extract the leading 6-bit tag prefix (`w.take 6`). -/
def take6W (w : Word) : Word := w.take 6

/-- Drop the leading 6-bit tag prefix (`w.drop 6`). -/
def drop6W (w : Word) : Word := w.drop 6

private def head1W (w : Word) : Word :=
  match w with
  | [] => []
  | b :: _ => [b]

private theorem core_head1W : CorePolyTimeFn head1W := core_headBit

private theorem take6W_eq_append (w : Word) :
    take6W w = head1W w ++ head1W w.tail ++ head1W w.tail.tail ++
      head1W w.tail.tail.tail ++ head1W w.tail.tail.tail.tail ++
      head1W w.tail.tail.tail.tail.tail := by
  rcases w with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, rest⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem drop6W_eq_tail6 (w : Word) :
    drop6W w = w.tail.tail.tail.tail.tail.tail := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> rfl

/-- `take6W` lies in `CorePolyTimeFn`. -/
theorem core_take6W : CorePolyTimeFn take6W := by
  have ht1 := core_tailW
  have ht2 := core_tailW_of ht1
  have ht3 := core_tailW_of ht2
  have ht4 := core_tailW_of ht3
  have ht5 := core_tailW_of ht4
  have h := core_append (core_append (core_append (core_append (core_append
    core_head1W (core_comp core_head1W ht1)) (core_comp core_head1W ht2))
    (core_comp core_head1W ht3)) (core_comp core_head1W ht4)) (core_comp core_head1W ht5)
  exact h.of_eq fun w => (take6W_eq_append w).symm

/-- `drop6W` lies in `CorePolyTimeFn`. -/
theorem core_drop6W : CorePolyTimeFn drop6W :=
  (core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of core_tailW))))).of_eq
    fun w => (drop6W_eq_tail6 w).symm

/-- Single step of the arity-counter prefix-tree splitter (`acc = pairWord need (pairWord out rem)`). -/
def splitPTreeStep (_ : Bool) (acc _ : Word) : Word :=
  let need := fstWord acc
  let body := sndWord acc
  let out := fstWord body
  let rem := sndWord body
  if need.isEmpty then acc
  else if rem.isEmpty then pairWord [] body
  else
    let tag := take6W rem
    let rem' := drop6W rem
    let out' := out ++ tag
    let b0 := tag.headD false
    let b1 := tag.tail.headD false
    let need' :=
      if b0 then (if b1 then true :: true :: need else true :: need)
      else (if b1 then need else need.tail)
    pairWord need' (pairWord out' rem')

/-- Split the leading 6-bit prefix-tree subtree off `w`, returning `pairWord firstSubtree rest`. -/
def split1P (w : Word) : Word :=
  sndWord (w.foldl (fun a b => splitPTreeStep b a w) (pairWord [true] (pairWord [] w)))

/-- First prefix-tree subtree of `w`. -/
def fstP (w : Word) : Word := fstWord (split1P w)

/-- Remaining suffix after the first prefix-tree subtree of `w`. -/
def sndP (w : Word) : Word := sndWord (split1P w)

private theorem foldl_splitPTreeStep_done (u : Word) :
    ∀ (xs : Word) (body : Word),
      xs.foldl (fun a b => splitPTreeStep b a u) (pairWord [] body) = pairWord [] body
  | [], _ => rfl
  | _ :: xs, body => by
      simp only [List.foldl_cons, splitPTreeStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_nil, ↓reduceIte]
      exact foldl_splitPTreeStep_done u xs body

private theorem isPTree_len_ge6 {t : Word} (ht : IsPTree t) : 6 ≤ t.length := by
  cases ht <;> simp only [op6, List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem foldl_splitPTreeStep_tree {t : Word} (ht : IsPTree t) :
    ∀ (u rest need out xs : Word), t.length ≤ xs.length →
      xs.foldl (fun a b => splitPTreeStep b a u) (pairWord (true :: need) (pairWord out (t ++ rest))) =
      (xs.drop (t.length / 6)).foldl (fun a b => splitPTreeStep b a u)
        (pairWord need (pairWord (out ++ t) rest)) := by
  induction ht with
  | leaf c0 c1 c2 c3 =>
      intro u rest need out xs hxs
      cases xs with
      | nil => simp only [op6, List.length_cons, List.length_nil] at hxs; omega
      | cons b bs =>
          simp only [op6, List.length_cons, List.length_nil, Nat.reduceDiv, List.drop_succ_cons,
            List.drop_zero, List.foldl_cons, splitPTreeStep, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
            take6W, drop6W, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            List.headD_cons, List.tail_cons]
  | @unary c0 c1 c2 c3 t₁ ht₁ ih =>
      intro u rest need out xs hxs
      have hlen1 := isPTree_len_ge6 ht₁
      cases xs with
      | nil => simp only [op6, List.length_append, List.length_cons, List.length_nil] at hxs; omega
      | cons b bs =>
          have hstep : splitPTreeStep b
              (pairWord (true :: need) (pairWord out ((op6 false true c0 c1 c2 c3 ++ t₁) ++ rest))) u =
              pairWord (true :: need) (pairWord (out ++ op6 false true c0 c1 c2 c3) (t₁ ++ rest)) := by
            simp only [op6, List.append_assoc, List.cons_append, List.nil_append, splitPTreeStep,
              fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              take6W, drop6W, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              List.headD_cons, List.tail_cons]
          rw [List.foldl_cons, hstep]
          have hbs : t₁.length ≤ bs.length := by
            simp only [op6, List.length_append, List.length_cons, List.length_nil] at hxs; omega
          rw [ih u rest need (out ++ op6 false true c0 c1 c2 c3) bs hbs, List.append_assoc]
          have hdiv : (op6 false true c0 c1 c2 c3 ++ t₁).length / 6 = t₁.length / 6 + 1 := by
            simp only [op6, List.length_append, List.length_cons, List.length_nil]; omega
          rw [hdiv, List.drop_succ_cons]
  | @binary c0 c1 c2 c3 t₁ t₂ ht₁ ht₂ ih1 ih2 =>
      intro u rest need out xs hxs
      cases xs with
      | nil => simp only [op6, List.length_append, List.length_cons, List.length_nil] at hxs; omega
      | cons b bs =>
          have hstep : splitPTreeStep b
              (pairWord (true :: need)
                (pairWord out ((op6 true false c0 c1 c2 c3 ++ t₁ ++ t₂) ++ rest))) u =
              pairWord (true :: true :: need)
                (pairWord (out ++ op6 true false c0 c1 c2 c3) (t₁ ++ (t₂ ++ rest))) := by
            simp only [op6, List.append_assoc, List.cons_append, List.nil_append, splitPTreeStep,
              fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              take6W, drop6W, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              List.headD_cons, List.tail_cons]
          rw [List.foldl_cons, hstep]
          have hlen_all : 6 + t₁.length + t₂.length ≤ bs.length + 1 := by
            simp only [op6, List.length_append, List.length_cons, List.length_nil] at hxs; omega
          rw [ih1 u (t₂ ++ rest) (true :: need) (out ++ op6 true false c0 c1 c2 c3) bs (by omega)]
          have hdrop1 : t₂.length ≤ (bs.drop (t₁.length / 6)).length := by
            simp only [List.length_drop]; omega
          rw [ih2 u rest need ((out ++ op6 true false c0 c1 c2 c3) ++ t₁) (bs.drop (t₁.length / 6)) hdrop1]
          simp only [List.drop_drop, List.append_assoc]
          have hdiv : (op6 true false c0 c1 c2 c3 ++ (t₁ ++ t₂)).length / 6 =
              1 + (t₁.length / 6 + t₂.length / 6) := by
            have hd1 : t₁.length % 6 = 0 := by
              clear * - ht₁; induction ht₁ <;>
                simp only [op6, List.length_append, List.length_cons, List.length_nil] at * <;> omega
            have hd2 : t₂.length % 6 = 0 := by
              clear * - ht₂; induction ht₂ <;>
                simp only [op6, List.length_append, List.length_cons, List.length_nil] at * <;> omega
            simp only [op6, List.length_append, List.length_cons, List.length_nil]; omega
          rw [hdiv, Nat.add_comm 1, List.drop_succ_cons]
  | @ternary c0 c1 c2 c3 t₁ t₂ t₃ ht₁ ht₂ ht₃ ih1 ih2 ih3 =>
      intro u rest need out xs hxs
      cases xs with
      | nil => simp only [op6, List.length_append, List.length_cons, List.length_nil] at hxs; omega
      | cons b bs =>
          have hstep : splitPTreeStep b
              (pairWord (true :: need)
                (pairWord out ((op6 true true c0 c1 c2 c3 ++ t₁ ++ t₂ ++ t₃) ++ rest))) u =
              pairWord (true :: true :: true :: need)
                (pairWord (out ++ op6 true true c0 c1 c2 c3) (t₁ ++ (t₂ ++ (t₃ ++ rest)))) := by
            simp only [op6, List.append_assoc, List.cons_append, List.nil_append, splitPTreeStep,
              fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              take6W, drop6W, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              List.headD_cons, List.tail_cons]
          rw [List.foldl_cons, hstep]
          have hlen_all : 6 + t₁.length + t₂.length + t₃.length ≤ bs.length + 1 := by
            simp only [op6, List.length_append, List.length_cons, List.length_nil] at hxs; omega
          rw [ih1 u (t₂ ++ (t₃ ++ rest)) (true :: true :: need) (out ++ op6 true true c0 c1 c2 c3) bs
            (by omega)]
          have hdrop1 : t₂.length ≤ (bs.drop (t₁.length / 6)).length := by
            simp only [List.length_drop]; omega
          rw [ih2 u (t₃ ++ rest) (true :: need) ((out ++ op6 true true c0 c1 c2 c3) ++ t₁)
            (bs.drop (t₁.length / 6)) hdrop1]
          have hdrop2 : t₃.length ≤ ((bs.drop (t₁.length / 6)).drop (t₂.length / 6)).length := by
            simp only [List.length_drop]; omega
          rw [ih3 u rest need (((out ++ op6 true true c0 c1 c2 c3) ++ t₁) ++ t₂)
            ((bs.drop (t₁.length / 6)).drop (t₂.length / 6)) hdrop2]
          simp only [List.drop_drop, List.append_assoc]
          have hdiv : (op6 true true c0 c1 c2 c3 ++ (t₁ ++ (t₂ ++ t₃))).length / 6 =
              1 + (t₁.length / 6 + t₂.length / 6 + t₃.length / 6) := by
            have hd1 : t₁.length % 6 = 0 := by
              clear * - ht₁; induction ht₁ <;>
                simp only [op6, List.length_append, List.length_cons, List.length_nil] at * <;> omega
            have hd2 : t₂.length % 6 = 0 := by
              clear * - ht₂; induction ht₂ <;>
                simp only [op6, List.length_append, List.length_cons, List.length_nil] at * <;> omega
            have hd3 : t₃.length % 6 = 0 := by
              clear * - ht₃; induction ht₃ <;>
                simp only [op6, List.length_append, List.length_cons, List.length_nil] at * <;> omega
            simp only [op6, List.length_append, List.length_cons, List.length_nil]; omega
          rw [hdiv, Nat.add_comm 1, List.drop_succ_cons]

/-- Exact correctness of `split1P` on any prefix tree followed by an arbitrary suffix `rest`. -/
theorem split1P_append {t : Word} (ht : IsPTree t) (rest : Word) :
    split1P (t ++ rest) = pairWord t rest := by
  unfold split1P
  have hle : t.length ≤ (t ++ rest).length := by simp only [List.length_append]; omega
  rw [foldl_splitPTreeStep_tree ht (t ++ rest) rest [] [] (t ++ rest) hle, List.nil_append,
    foldl_splitPTreeStep_done, sndWord_pairWord]

/-- `fstP (t ++ rest) = t` for every prefix tree `t`. -/
theorem fstP_append {t : Word} (ht : IsPTree t) (rest : Word) : fstP (t ++ rest) = t := by
  simp only [fstP, split1P_append ht rest, fstWord_pairWord]

/-- `sndP (t ++ rest) = rest` for every prefix tree `t`. -/
theorem sndP_append {t : Word} (ht : IsPTree t) (rest : Word) : sndP (t ++ rest) = rest := by
  simp only [sndP, split1P_append ht rest, sndWord_pairWord]

/-- `split1P` preserves total bit-length: `(fstP w).length + (sndP w).length ≤ w.length`. -/
theorem split1P_lengths_le (w : Word) :
    (fstP w).length + (sndP w).length ≤ w.length := by
  have hinv : ∀ (xs acc : Word),
      (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length ≤ w.length →
      (fstWord (sndWord (xs.foldl (fun a b => splitPTreeStep b a w) acc))).length +
        (sndWord (sndWord (xs.foldl (fun a b => splitPTreeStep b a w) acc))).length ≤ w.length := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons b bs ih =>
        intro acc h
        rw [List.foldl_cons]
        apply ih
        unfold splitPTreeStep; dsimp only
        cases (fstWord acc).isEmpty with
        | true => simpa only [↓reduceIte] using h
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases (sndWord (sndWord acc)).isEmpty with
            | true => simp only [↓reduceIte, sndWord_pairWord]; exact h
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, sndWord_pairWord, fstWord_pairWord,
                  List.length_append, take6W, drop6W, List.length_take, List.length_drop]
                omega
  have h0 : (fstWord (sndWord (pairWord [true] (pairWord [] w)))).length +
      (sndWord (sndWord (pairWord [true] (pairWord [] w)))).length ≤ w.length := by
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_nil, Nat.zero_add]; exact le_rfl
  simpa only [fstP, sndP, split1P] using hinv w (pairWord [true] (pairWord [] w)) h0

/-- `split1P` lies in `CorePolyTimeFn`. -/
theorem core_split1P : CorePolyTimeFn split1P := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hneed := core_fst_of hacc
  have hbody := core_snd_of hacc
  have hout := core_fst_of hbody
  have hrem := core_snd_of hbody
  have htag := core_comp core_take6W hrem
  have hrem' := core_comp core_drop6W hrem
  have hout' := core_append hout htag
  have hb0 : CorePolyTimeFn (fun p => [(take6W (sndWord (sndWord (fstWord (sndWord p))))).headD false]) :=
    (core_ite (core_comp core_head1W htag) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases take6W (sndWord (sndWord (fstWord (sndWord p)))) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hb1 : CorePolyTimeFn (fun p => [(take6W (sndWord (sndWord (fstWord (sndWord p))))).tail.headD false]) :=
    (core_ite (core_comp core_head1W (core_tailW_of htag)) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases (take6W (sndWord (sndWord (fstWord (sndWord p))))).tail with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hneed' :=
    core_iteBool hb0
      (core_iteBool hb1 (core_consBit_of (core_consBit_of hneed true) true) (core_consBit_of hneed true))
      (core_iteBool hb1 hneed (core_tailW_of hneed))
  have hstep : CorePolyTimeFn (fun p =>
      splitPTreeStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hneed) hacc
      (core_iteBool (core_isNil_of hrem) (core_pair (core_const []) hbody)
        (core_pair hneed' (core_pair hout' hrem')))).of_eq fun p => by
      simp only [splitPTreeStep]
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ nd out rem, acc = pairWord nd (pairWord out rem) ∧
      out.length + rem.length ≤ u.length ∧ nd.length ≤ 2 * out.length + 1
  have hloop := core_loopBits_bounded core_id
    (core_pair (core_const [true]) (core_pair (core_const []) core_id))
    hstep Inv 12 1
    (fun u => ⟨[true], [], u, rfl, by simp, by decide⟩)
    (fun u _ acc ⟨nd, out, rem, hacc_eq, hor, hnd⟩ => by
      subst hacc_eq
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, Nat.pow_one]; omega
      · unfold splitPTreeStep; simp only [fstWord_pairWord, sndWord_pairWord]
        cases hne : nd.isEmpty with
        | true => exact ⟨nd, out, rem, rfl, hor, hnd⟩
        | false =>
            cases hre : rem.isEmpty with
            | true => exact ⟨[], out, rem, rfl, hor, by simp only [List.length_nil]; omega⟩
            | false =>
                have hrem_pos : 1 ≤ rem.length := by
                  cases rem with | nil => cases hre | cons _ _ => simp
                have htag_pos : 1 ≤ (take6W rem).length := by
                  simp only [take6W, List.length_take]; omega
                refine ⟨_, out ++ take6W rem, drop6W rem, rfl, ?_, ?_⟩
                · simp only [List.length_append, take6W, drop6W, List.length_take, List.length_drop]
                  omega
                · cases (take6W rem).headD false <;> cases (take6W rem).tail.headD false <;>
                    simp only [List.length_cons, List.length_append, List.length_tail,
                      Bool.false_eq_true, ↓reduceIte] <;> omega)
  exact core_snd_of hloop

/-- `fstP` lies in `CorePolyTimeFn`. -/
theorem core_fstP : CorePolyTimeFn fstP := core_fst_of core_split1P

/-- `sndP` lies in `CorePolyTimeFn`. -/
theorem core_sndP : CorePolyTimeFn sndP := core_snd_of core_split1P

/-- Prefix-tree word encoder `encWordP` lies in `CorePolyTimeFn`. -/
theorem core_encWordP : CorePolyTimeFn encWordP := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (out ++ if rem.headD false then tagWConsT else tagWConsF)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_append hout
          (core_ite (core_comp core_head1W hrem) (core_const tagWConsT) (core_const tagWConsF))))).of_eq
      fun p => by
        dsimp only [step]
        cases h : fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem out, acc = pairWord rem out ∧ 6 * rem.length + out.length = 6 * u.length
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep Inv 10 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hlen⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hlen⟩
      | cons b rs =>
          refine ⟨rs, out ++ if b then tagWConsT else tagWConsF,
            by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons], ?_⟩
          cases b <;> simp only [tagWConsT, tagWConsF, op6, List.length_append, List.length_cons,
            List.length_nil, Bool.false_eq_true, ↓reduceIte] at hlen ⊢ <;> omega)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (out ++ rem.flatMap fun b => if b then tagWConsT else tagWConsF) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => simp only [List.foldl_nil, List.flatMap_nil, List.append_nil]
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; omega
    | cons _ bs ih =>
        intro rem out u h
        cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; omega
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs _ u (Nat.succ.inj h), List.flatMap_cons, List.append_assoc]
  have hfm : ∀ w : Word, (w.flatMap fun b => if b then tagWConsT else tagWConsF) ++ tagWNil =
      encWordP w := by
    intro w
    induction w with
    | nil => rfl
    | cons b bs ih =>
        cases b <;> simp only [List.flatMap_cons, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
          ih, encWordP]
  exact (core_append (core_snd_of hloop) (core_const tagWNil)).of_eq fun w => by
    rw [hfold w w [] w rfl, sndWord_pairWord, List.nil_append, hfm w]

private def decWordPStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if take6W rem == tagWConsF then pairWord (drop6W rem) (out ++ [false])
  else if take6W rem == tagWConsT then pairWord (drop6W rem) (out ++ [true])
  else acc

/-- Prefix-tree word decoder inverse to `encWordP`. -/
def decWordP (w : Word) : Word :=
  sndWord (w.foldl (fun a b => decWordPStep b a w) (pairWord w []))

/-- `decWordP` is a left inverse to `encWordP`. -/
theorem decWordP_encWordP (w : Word) : decWordP (encWordP w) = w := by
  have hdone : ∀ (xs out u : Word),
      xs.foldl (fun a b => decWordPStep b a u) (pairWord tagWNil out) = pairWord tagWNil out := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons _ bs ih =>
        intro out u
        simp only [List.foldl_cons, decWordPStep, fstWord_pairWord, sndWord_pairWord, take6W,
          tagWNil, tagWConsF, tagWConsT, op6, List.take_succ_cons, List.take_zero]
        exact ih out u
  have hrun : ∀ (ws xs out u : Word), ws.length ≤ xs.length →
      xs.foldl (fun a b => decWordPStep b a u) (pairWord (encWordP ws) out) =
        pairWord tagWNil (out ++ ws) := by
    intro ws
    induction ws with
    | nil =>
        intro xs out u _
        simpa only [encWordP, List.append_nil] using hdone xs out u
    | cons b bs ih =>
        intro xs out u hle
        cases xs with
        | nil => simp only [List.length_cons, List.length_nil] at hle; omega
        | cons c ys =>
            rw [List.foldl_cons]
            cases b with
            | false =>
                have hst : decWordPStep c (pairWord (encWordP (false :: bs)) out) u =
                    pairWord (encWordP bs) (out ++ [false]) := by
                  simp only [decWordPStep, encWordP, tagWConsF, op6, take6W, drop6W,
                    fstWord_pairWord, sndWord_pairWord, List.cons_append, List.nil_append,
                    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                    beq_self_eq_true, ↓reduceIte]
                rw [hst, ih ys (out ++ [false]) u (by simp only [List.length_cons] at hle; omega),
                  List.append_assoc, List.singleton_append]
            | true =>
                have hst : decWordPStep c (pairWord (encWordP (true :: bs)) out) u =
                    pairWord (encWordP bs) (out ++ [true]) := by
                  simp only [decWordPStep, encWordP, tagWConsF, tagWConsT, op6, take6W, drop6W,
                    fstWord_pairWord, sndWord_pairWord, List.cons_append, List.nil_append,
                    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
                  rfl
                rw [hst, ih ys (out ++ [true]) u (by simp only [List.length_cons] at hle; omega),
                  List.append_assoc, List.singleton_append]
  unfold decWordP
  rw [hrun w (encWordP w) [] (encWordP w) (by simp only [encWordP_length]; omega),
    sndWord_pairWord, List.nil_append]

/-- `decWordP` lies in `CorePolyTimeFn`. -/
theorem core_decWordP : CorePolyTimeFn decWordP := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have htag := core_comp core_take6W hrem
  have hdrop := core_comp core_drop6W hrem
  have hstep : CorePolyTimeFn (fun p =>
      decWordPStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq htag (core_const tagWConsF))
      (core_pair hdrop (core_append hout (core_const [false])))
      (core_iteBool (core_eq htag (core_const tagWConsT))
        (core_pair hdrop (core_append hout (core_const [true]))) hacc)).of_eq fun p => by
      simp only [decWordPStep]
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep Inv 3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hlen⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      simp only [decWordPStep, fstWord_pairWord, sndWord_pairWord]
      cases hf : (take6W rem == tagWConsF) with
      | true =>
          have hge : 6 ≤ rem.length := by
            have := congrArg List.length (beq_iff_eq.mp hf)
            simp only [take6W, tagWConsF, op6, List.length_take, List.length_cons,
              List.length_nil] at this; omega
          refine ⟨drop6W rem, out ++ [false], by simp only [↓reduceIte], ?_⟩
          simp only [drop6W, List.length_drop, List.length_append, List.length_singleton]; omega
      | false =>
          cases ht : (take6W rem == tagWConsT) with
          | true =>
              have hge : 6 ≤ rem.length := by
                have := congrArg List.length (beq_iff_eq.mp ht)
                simp only [take6W, tagWConsT, op6, List.length_take, List.length_cons,
                  List.length_nil] at this; omega
              refine ⟨drop6W rem, out ++ [true],
                by simp only [Bool.false_eq_true, ↓reduceIte, ite_true], ?_⟩
              simp only [drop6W, List.length_drop, List.length_append, List.length_singleton]; omega
          | false =>
              exact ⟨rem, out, by simp only [Bool.false_eq_true, ↓reduceIte], hlen⟩)
  exact core_snd_of hloop

private def nthEnvPStep (_ : Bool) (acc _ : Word) : Word :=
  let iRem := fstWord acc
  let eRem := sndWord acc
  if take6W iRem == tagWConsT then
    pairWord (drop6W iRem) (if take6W eRem == tagECons then sndP (drop6W eRem) else [])
  else acc

/-- Index into an encoded environment `envW` at unary prefix-tree index `idxW`, returning the
encoded value at slot `i` or `[]` if out of bounds. -/
def nthEnvP (idxW envW : Word) : Word :=
  let fin := sndWord (idxW.foldl (fun a b => nthEnvPStep b a idxW) (pairWord idxW envW))
  if take6W fin == tagECons then fstP (drop6W fin) else []

/-- Exact correspondence between `nthEnvP` and `List.getElem?` on `encEnvP env`. -/
theorem nthEnvP_enc (i : Nat) (env : List LFPLVal) :
    nthEnvP (encWordP (List.replicate i true)) (encEnvP env) =
      match env[i]? with | none => [] | some v => encValP v := by
  have hdone : ∀ (xs eRem u : Word),
      xs.foldl (fun a b => nthEnvPStep b a u) (pairWord tagWNil eRem) = pairWord tagWNil eRem := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons _ bs ih =>
        intro eRem u
        simp only [List.foldl_cons, nthEnvPStep, fstWord_pairWord, sndWord_pairWord, take6W,
          tagWNil, tagWConsT, op6, List.take_succ_cons, List.take_zero]
        exact ih eRem u
  have hrun : ∀ (k : Nat) (es : List LFPLVal) (xs u : Word), k ≤ xs.length →
      xs.foldl (fun a b => nthEnvPStep b a u) (pairWord (encWordP (List.replicate k true)) (encEnvP es)) =
        pairWord tagWNil (if k ≤ es.length then encEnvP (es.drop k) else []) := by
    intro k
    induction k with
    | zero =>
        intro es xs u _
        simpa only [List.replicate_zero, encWordP, Nat.zero_le, ↓reduceIte, List.drop_zero]
          using hdone xs (encEnvP es) u
    | succ k ih =>
        intro es xs u hle
        cases xs with
        | nil => simp only [List.length_nil] at hle; omega
        | cons c ys =>
            rw [List.foldl_cons]
            have hdrop_i : take6W (encWordP (List.replicate (k + 1) true)) = tagWConsT ∧
                drop6W (encWordP (List.replicate (k + 1) true)) = encWordP (List.replicate k true) := by
              simp only [List.replicate_succ, encWordP, tagWConsT, op6, take6W, drop6W,
                List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
                List.drop_succ_cons, List.drop_zero, and_self]
            cases es with
            | nil =>
                have hst : nthEnvPStep c
                    (pairWord (encWordP (List.replicate (k + 1) true)) (encEnvP [])) u =
                    pairWord (encWordP (List.replicate k true)) [] := by
                  simp only [nthEnvPStep, fstWord_pairWord, sndWord_pairWord, hdrop_i.1, hdrop_i.2,
                    beq_self_eq_true, ↓reduceIte, encEnvP, take6W, tagENil, tagECons, op6,
                    List.take_succ_cons, List.take_zero]
                  rfl
                rw [hst]
                have hnil_run : ∀ (m : Nat) (zs : Word), m ≤ zs.length →
                    zs.foldl (fun a b => nthEnvPStep b a u)
                      (pairWord (encWordP (List.replicate m true)) []) = pairWord tagWNil [] := by
                  intro m
                  induction m with
                  | zero => intro zs _; exact hdone zs [] u
                  | succ m ihm =>
                      intro zs hm
                      cases zs with
                      | nil => simp only [List.length_nil] at hm; omega
                      | cons c' zs' =>
                          rw [List.foldl_cons]
                          have hst' : nthEnvPStep c'
                              (pairWord (encWordP (List.replicate (m + 1) true)) []) u =
                              pairWord (encWordP (List.replicate m true)) [] := by
                            simp only [nthEnvPStep, fstWord_pairWord, sndWord_pairWord,
                              List.replicate_succ, encWordP, tagWConsT, op6, take6W, drop6W,
                              List.cons_append, List.nil_append, List.take_succ_cons,
                              List.take_zero, List.drop_succ_cons, List.drop_zero,
                              beq_self_eq_true, ↓reduceIte, List.take_nil]
                            rfl
                          rw [hst', ihm zs' (by simp only [List.length_cons] at hm; omega)]
                rw [show (if k + 1 ≤ ([] : List LFPLVal).length
                      then encEnvP (([] : List LFPLVal).drop (k + 1)) else []) = [] by
                  simp only [List.length_nil, show ¬(k + 1 ≤ 0) by omega, ↓reduceIte]]
                exact hnil_run k ys (by simp only [List.length_cons] at hle; omega)
            | cons v vs =>
                have hst : nthEnvPStep c (pairWord (encWordP (List.replicate (k + 1) true))
                    (encEnvP (v :: vs))) u =
                    pairWord (encWordP (List.replicate k true)) (encEnvP vs) := by
                  have hte : take6W (encEnvP (v :: vs)) = tagECons := by
                    simp only [encEnvP, tagECons, op6, take6W, List.cons_append, List.nil_append,
                      List.take_succ_cons, List.take_zero]
                  have hde : drop6W (encEnvP (v :: vs)) = encValP v ++ encEnvP vs := by
                    simp only [encEnvP, tagECons, op6, drop6W, List.append_assoc, List.cons_append,
                      List.nil_append, List.drop_succ_cons, List.drop_zero]
                  simp only [nthEnvPStep, fstWord_pairWord, sndWord_pairWord, hdrop_i.1, hdrop_i.2,
                    hte, hde, beq_self_eq_true, ↓reduceIte, sndP_append (isPTree_encValP v)]
                rw [hst, ih vs ys u (by simp only [List.length_cons] at hle; omega)]
                simp only [List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons]
  unfold nthEnvP
  rw [hrun i env (encWordP (List.replicate i true)) (encWordP (List.replicate i true))
    (by simp only [encWordP_length, List.length_replicate]; omega), sndWord_pairWord]
  cases hlt : decide (i < env.length) with
  | true =>
      have hi : i < env.length := decide_eq_true_eq.mp hlt
      have hle : i ≤ env.length := Nat.le_of_lt hi
      simp only [hle, ↓reduceIte, List.getElem?_eq_getElem hi]
      rw [List.drop_eq_getElem_cons hi]
      have hte : take6W (encEnvP (env[i] :: env.drop (i + 1))) = tagECons := by
        simp only [encEnvP, tagECons, op6, take6W, List.cons_append, List.nil_append,
          List.take_succ_cons, List.take_zero]
      have hde : drop6W (encEnvP (env[i] :: env.drop (i + 1))) =
          encValP env[i] ++ encEnvP (env.drop (i + 1)) := by
        simp only [encEnvP, tagECons, op6, drop6W, List.append_assoc, List.cons_append,
          List.nil_append, List.drop_succ_cons, List.drop_zero]
      simp only [hte, hde, beq_self_eq_true, ↓reduceIte, fstP_append (isPTree_encValP env[i])]
  | false =>
      have hge : env.length ≤ i := Nat.le_of_not_lt (of_decide_eq_false hlt)
      rw [List.getElem?_eq_none hge]
      cases hle : decide (i ≤ env.length) with
      | false =>
          have hnot : ¬(i ≤ env.length) := of_decide_eq_false hle
          simp only [hnot, ↓reduceIte, take6W, List.take_nil]; rfl
      | true =>
          have hle' : i ≤ env.length := decide_eq_true_eq.mp hle
          simp only [hle', ↓reduceIte, List.drop_eq_nil_of_le hge, encEnvP, take6W, tagENil,
            tagECons, op6, List.take_succ_cons, List.take_zero]; rfl

/-- `nthEnvP` lies in `CorePolyTimeFn`. -/
theorem core_nthEnvP : CorePolyTimeFn (fun z => nthEnvP (fstWord z) (sndWord z)) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hi := core_fst_of hacc
  have he := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      nthEnvPStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq (core_comp core_take6W hi) (core_const tagWConsT))
      (core_pair (core_comp core_drop6W hi)
        (core_iteBool (core_eq (core_comp core_take6W he) (core_const tagECons))
          (core_comp core_sndP (core_comp core_drop6W he)) (core_const [])))
      hacc).of_eq fun p => by simp only [nthEnvPStep]
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ iR eR, acc = pairWord iR eR ∧ iR.length ≤ (fstWord u).length ∧ eR.length ≤ (sndWord u).length
  have hloop := core_loopBits_bounded core_fst (core_pair core_fst core_snd) hstep Inv 4 1
    (fun u => ⟨fstWord u, sndWord u, rfl, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨iR, eR, hacc_eq, hiR, heR⟩ => by
      subst hacc_eq
      have hfu := fstWord_length_le u
      have hsu := sndWord_length_le u
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      simp only [nthEnvPStep, fstWord_pairWord, sndWord_pairWord]
      cases ht : (take6W iR == tagWConsT) with
      | false => exact ⟨iR, eR, by simp only [Bool.false_eq_true, ↓reduceIte], hiR, heR⟩
      | true =>
          refine ⟨drop6W iR, if take6W eR == tagECons then sndP (drop6W eR) else [],
            by simp only [↓reduceIte], by simp only [drop6W, List.length_drop]; omega, ?_⟩
          cases hce : (take6W eR == tagECons) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
          | true =>
              simp only [↓reduceIte]
              have hsp := split1P_lengths_le (drop6W eR)
              have hdl : (drop6W eR).length = eR.length - 6 := List.length_drop
              omega)
  have hfin := core_snd_of hloop
  exact (core_iteBool (core_eq (core_comp core_take6W hfin) (core_const tagECons))
    (core_comp core_fstP (core_comp core_drop6W hfin)) (core_const [])).of_eq fun z => by
    unfold nthEnvP
    have hfold_eq : ∀ (xs acc u₁ u₂ : Word),
        xs.foldl (fun a b => nthEnvPStep b a u₁) acc =
          xs.foldl (fun a b => nthEnvPStep b a u₂) acc := by
      intro xs; induction xs with
      | nil => intro _ _ _; rfl
      | cons b bs ih => intro acc u₁ u₂; exact ih (nthEnvPStep b acc u₁) u₁ u₂
    rw [hfold_eq (fstWord z) (pairWord (fstWord z) (sndWord z)) z (fstWord z)]

private def maskEnvPStep (_ : Bool) (acc _ : Word) : Word :=
  let cRem := fstWord acc
  let body := sndWord acc
  let eRem := fstWord body
  let out := sndWord body
  if take6W eRem == tagECons then
    if take6W cRem == tagWConsT then
      pairWord (drop6W cRem)
        (pairWord (sndP (drop6W eRem)) (out ++ tagECons ++ fstP (drop6W eRem)))
    else if take6W cRem == tagWConsF then
      pairWord (drop6W cRem) (pairWord (sndP (drop6W eRem)) (out ++ tagECons ++ tagVUnit))
    else acc
  else acc

/-- Mask an encoded environment `envW` by an encoded capture mask `capW`, matching `maskEnv`. -/
def maskEnvP (envW capW : Word) : Word :=
  sndWord (sndWord (capW.foldl (fun a b => maskEnvPStep b a capW)
    (pairWord capW (pairWord envW [])))) ++ tagENil

/-- Exact correspondence between `maskEnvP` and `maskEnv` for every `env` and `cap`. -/
theorem maskEnvP_enc (env : List LFPLVal) (cap : List Bool) :
    maskEnvP (encEnvP env) (encWordP cap) = encEnvP (maskEnv env cap) := by
  have hstop_c : ∀ (xs eRem out u : Word),
      xs.foldl (fun a b => maskEnvPStep b a u) (pairWord tagWNil (pairWord eRem out)) =
        pairWord tagWNil (pairWord eRem out) := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons _ bs ih =>
        intro eRem out u
        simp only [List.foldl_cons, maskEnvPStep, fstWord_pairWord, sndWord_pairWord, take6W,
          tagWNil, tagWConsT, tagWConsF, op6, List.take_succ_cons, List.take_zero]
        have h1 : ([false, false, false, true, false, false] ==
            [false, true, false, false, false, true]) = false := rfl
        have h2 : ([false, false, false, true, false, false] ==
            [false, true, false, false, false, false]) = false := rfl
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ite_self]
        exact ih eRem out u
  have hstop_e : ∀ (xs cRem out u : Word),
      xs.foldl (fun a b => maskEnvPStep b a u) (pairWord cRem (pairWord tagENil out)) =
        pairWord cRem (pairWord tagENil out) := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons _ bs ih =>
        intro cRem out u
        simp only [List.foldl_cons, maskEnvPStep, fstWord_pairWord, sndWord_pairWord, take6W,
          tagENil, tagECons, op6, List.take_succ_cons, List.take_zero]
        exact ih cRem out u
  have hrun : ∀ (cs : List Bool) (es : List LFPLVal) (xs out u : Word), cs.length ≤ xs.length →
      sndWord (sndWord (xs.foldl (fun a b => maskEnvPStep b a u)
        (pairWord (encWordP cs) (pairWord (encEnvP es) out)))) ++ tagENil =
        out ++ encEnvP (maskEnv es cs) := by
    intro cs
    induction cs with
    | nil =>
        intro es xs out u _
        rw [encWordP, hstop_c, sndWord_pairWord, sndWord_pairWord]
        cases es <;> rfl
    | cons b bs ih =>
        intro es xs out u hle
        cases es with
        | nil =>
            rw [encEnvP, hstop_e, sndWord_pairWord, sndWord_pairWord]; rfl
        | cons v vs =>
            cases xs with
            | nil => simp only [List.length_cons, List.length_nil] at hle; omega
            | cons c ys =>
                have hte : take6W (encEnvP (v :: vs)) = tagECons := by
                  simp only [encEnvP, tagECons, op6, take6W, List.cons_append, List.nil_append,
                    List.take_succ_cons, List.take_zero]
                have hde : drop6W (encEnvP (v :: vs)) = encValP v ++ encEnvP vs := by
                  simp only [encEnvP, tagECons, op6, drop6W, List.append_assoc, List.cons_append,
                    List.nil_append, List.drop_succ_cons, List.drop_zero]
                rw [List.foldl_cons]
                cases b with
                | true =>
                    have htc : take6W (encWordP (true :: bs)) = tagWConsT ∧
                        drop6W (encWordP (true :: bs)) = encWordP bs := by
                      simp only [encWordP, tagWConsT, op6, take6W, drop6W, List.cons_append,
                        List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                        List.drop_zero, and_self]
                    have hst : maskEnvPStep c (pairWord (encWordP (true :: bs))
                        (pairWord (encEnvP (v :: vs)) out)) u =
                        pairWord (encWordP bs)
                          (pairWord (encEnvP vs) (out ++ tagECons ++ encValP v)) := by
                      simp only [maskEnvPStep, fstWord_pairWord, sndWord_pairWord, hte, hde, htc.1,
                        htc.2, beq_self_eq_true, ↓reduceIte, fstP_append (isPTree_encValP v),
                        sndP_append (isPTree_encValP v)]
                    rw [hst, ih vs ys _ u (by simp only [List.length_cons] at hle; omega)]
                    simp only [maskEnv, encEnvP, List.append_assoc]
                | false =>
                    have htc : take6W (encWordP (false :: bs)) = tagWConsF ∧
                        drop6W (encWordP (false :: bs)) = encWordP bs := by
                      simp only [encWordP, tagWConsF, op6, take6W, drop6W, List.cons_append,
                        List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                        List.drop_zero, and_self]
                    have hst : maskEnvPStep c (pairWord (encWordP (false :: bs))
                        (pairWord (encEnvP (v :: vs)) out)) u =
                        pairWord (encWordP bs)
                          (pairWord (encEnvP vs) (out ++ tagECons ++ tagVUnit)) := by
                      have hne : (tagWConsF == tagWConsT) = false := rfl
                      simp only [maskEnvPStep, fstWord_pairWord, sndWord_pairWord, hte, hde, htc.1,
                        htc.2, hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                        sndP_append (isPTree_encValP v)]
                    rw [hst, ih vs ys _ u (by simp only [List.length_cons] at hle; omega)]
                    simp only [maskEnv, encEnvP, encValP, List.append_assoc]
  unfold maskEnvP
  simpa only [List.nil_append] using hrun cap env (encWordP cap) [] (encWordP cap)
    (by simp only [encWordP_length]; omega)

/-- `maskEnvP` lies in `CorePolyTimeFn`. -/
theorem core_maskEnvP : CorePolyTimeFn (fun z => maskEnvP (fstWord z) (sndWord z)) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hc := core_fst_of hacc
  have hbody := core_snd_of hacc
  have he := core_fst_of hbody
  have hout := core_snd_of hbody
  have heDrop := core_comp core_drop6W he
  have hstep : CorePolyTimeFn (fun p =>
      maskEnvPStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq (core_comp core_take6W he) (core_const tagECons))
      (core_iteBool (core_eq (core_comp core_take6W hc) (core_const tagWConsT))
        (core_pair (core_comp core_drop6W hc)
          (core_pair (core_comp core_sndP heDrop)
            (core_append (core_append hout (core_const tagECons)) (core_comp core_fstP heDrop))))
        (core_iteBool (core_eq (core_comp core_take6W hc) (core_const tagWConsF))
          (core_pair (core_comp core_drop6W hc)
            (core_pair (core_comp core_sndP heDrop)
              (core_append (core_append hout (core_const tagECons)) (core_const tagVUnit))))
          hacc))
      hacc).of_eq fun p => by simp only [maskEnvPStep]
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ cR eR out, acc = pairWord cR (pairWord eR out) ∧
      cR.length + eR.length + out.length ≤ (fstWord u).length + (sndWord u).length
  have hloop := core_loopBits_bounded core_snd
    (core_pair core_snd (core_pair core_fst (core_const []))) hstep Inv 8 1
    (fun u => ⟨sndWord u, fstWord u, [], rfl, by simp; omega⟩)
    (fun u _ acc ⟨cR, eR, out, hacc_eq, hlen⟩ => by
      subst hacc_eq
      have hfu := fstWord_length_le u
      have hsu := sndWord_length_le u
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      simp only [maskEnvPStep, fstWord_pairWord, sndWord_pairWord]
      cases hec : (take6W eR == tagECons) with
      | false => exact ⟨cR, eR, out, by simp only [Bool.false_eq_true, ↓reduceIte], hlen⟩
      | true =>
          have hge_e : 6 ≤ eR.length := by
            have := congrArg List.length (beq_iff_eq.mp hec)
            simp only [take6W, tagECons, op6, List.length_take, List.length_cons,
              List.length_nil] at this; omega
          have hsp := split1P_lengths_le (drop6W eR)
          simp only [drop6W, List.length_drop] at hsp
          cases hct : (take6W cR == tagWConsT) with
          | true =>
              refine ⟨drop6W cR, sndP (drop6W eR), out ++ tagECons ++ fstP (drop6W eR),
                by simp only [↓reduceIte], ?_⟩
              simp only [drop6W, tagECons, op6, List.length_drop, List.length_append,
                List.length_cons, List.length_nil]; omega
          | false =>
              cases hcf : (take6W cR == tagWConsF) with
              | true =>
                  have hge_c : 6 ≤ cR.length := by
                    have := congrArg List.length (beq_iff_eq.mp hcf)
                    simp only [take6W, tagWConsF, op6, List.length_take, List.length_cons,
                      List.length_nil] at this; omega
                  refine ⟨drop6W cR, sndP (drop6W eR), out ++ tagECons ++ tagVUnit,
                    by simp only [Bool.false_eq_true, ↓reduceIte, ite_true], ?_⟩
                  simp only [drop6W, tagECons, tagVUnit, op6, List.length_drop, List.length_append,
                    List.length_cons, List.length_nil]; omega
              | false =>
                  exact ⟨cR, eR, out, by simp only [Bool.false_eq_true, ↓reduceIte, ite_true], hlen⟩)
  exact (core_append (core_snd_of (core_snd_of hloop)) (core_const tagENil)).of_eq fun z => by
    unfold maskEnvP
    have hfold_eq : ∀ (xs acc u₁ u₂ : Word),
        xs.foldl (fun a b => maskEnvPStep b a u₁) acc =
          xs.foldl (fun a b => maskEnvPStep b a u₂) acc := by
      intro xs; induction xs with
      | nil => intro _ _ _; rfl
      | cons b bs ih => intro acc u₁ u₂; exact ih (maskEnvPStep b acc u₁) u₁ u₂
    rw [hfold_eq (sndWord z) (pairWord (sndWord z) (pairWord (fstWord z) [])) z (sndWord z)]

/-- First child subtree after stripping a 6-bit tag. -/
def c1P (w : Word) : Word := fstP (drop6W w)
/-- Remainder after stripping a 6-bit tag and first child subtree. -/
def r1P (w : Word) : Word := sndP (drop6W w)
/-- Second child subtree after stripping a 6-bit tag. -/
def c2P (w : Word) : Word := fstP (r1P w)
/-- Remainder after stripping a 6-bit tag and first two child subtrees. -/
def r2P (w : Word) : Word := sndP (r1P w)
/-- Third child subtree after stripping a 6-bit tag. -/
def c3P (w : Word) : Word := fstP (r2P w)

private theorem take6W_op6 (a0 a1 c0 c1 c2 c3 : Bool) (rest : Word) :
    take6W (op6 a0 a1 c0 c1 c2 c3 ++ rest) = op6 a0 a1 c0 c1 c2 c3 := rfl

private theorem drop6W_op6 (a0 a1 c0 c1 c2 c3 : Bool) (rest : Word) :
    drop6W (op6 a0 a1 c0 c1 c2 c3 ++ rest) = rest := rfl

private theorem take6W_tag {tg : Word} (htg : tg.length = 6) (rest : Word) :
    take6W (tg ++ rest) = tg := by
  simp only [take6W, List.take_append_of_le_length (Nat.le_of_eq htg.symm),
    List.take_of_length_le (Nat.le_of_eq htg)]

private theorem drop6W_tag {tg : Word} (htg : tg.length = 6) (rest : Word) :
    drop6W (tg ++ rest) = rest := by
  simp only [drop6W, List.drop_append_of_le_length (Nat.le_of_eq htg.symm),
    List.drop_of_length_le (Nat.le_of_eq htg), List.nil_append, htg, Nat.sub_self, List.drop_zero]

private theorem c1P_tag {tg t₁ : Word} (htg : tg.length = 6) (h1 : IsPTree t₁) (rest : Word) :
    c1P (tg ++ t₁ ++ rest) = t₁ := by
  rw [c1P, List.append_assoc, drop6W_tag htg, fstP_append h1 rest]

private theorem r1P_tag {tg t₁ : Word} (htg : tg.length = 6) (h1 : IsPTree t₁) (rest : Word) :
    r1P (tg ++ t₁ ++ rest) = rest := by
  rw [r1P, List.append_assoc, drop6W_tag htg, sndP_append h1 rest]

private theorem c2P_tag {tg t₁ t₂ : Word} (htg : tg.length = 6)
    (h1 : IsPTree t₁) (h2 : IsPTree t₂) (rest : Word) :
    c2P (tg ++ t₁ ++ t₂ ++ rest) = t₂ := by
  rw [c2P, List.append_assoc, r1P_tag htg h1, fstP_append h2 rest]

private theorem r2P_tag {tg t₁ t₂ : Word} (htg : tg.length = 6)
    (h1 : IsPTree t₁) (h2 : IsPTree t₂) (rest : Word) :
    r2P (tg ++ t₁ ++ t₂ ++ rest) = rest := by
  rw [r2P, List.append_assoc, r1P_tag htg h1, sndP_append h2 rest]

private theorem c3P_tag {tg t₁ t₂ t₃ : Word} (htg : tg.length = 6)
    (h1 : IsPTree t₁) (h2 : IsPTree t₂) (h3 : IsPTree t₃) (rest : Word) :
    c3P (tg ++ t₁ ++ t₂ ++ t₃ ++ rest) = t₃ := by
  rw [c3P, List.append_assoc, r2P_tag htg h1 h2, fstP_append h3 rest]

private theorem core_c1P : CorePolyTimeFn c1P := (core_comp core_fstP core_drop6W).of_eq fun _ => rfl
private theorem core_r1P : CorePolyTimeFn r1P := (core_comp core_sndP core_drop6W).of_eq fun _ => rfl
private theorem core_c2P : CorePolyTimeFn c2P := (core_comp core_fstP core_r1P).of_eq fun _ => rfl
private theorem core_r2P : CorePolyTimeFn r2P := (core_comp core_sndP core_r1P).of_eq fun _ => rfl
private theorem core_c3P : CorePolyTimeFn c3P := (core_comp core_fstP core_r2P).of_eq fun _ => rfl

private theorem core_app3 {f1 f2 f3 : Word → Word}
    (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2) (h3 : CorePolyTimeFn f3) :
    CorePolyTimeFn (fun x => f1 x ++ f2 x ++ f3 x) :=
  core_append (core_append h1 h2) h3

private theorem core_app4 {f1 f2 f3 f4 : Word → Word}
    (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2)
    (h3 : CorePolyTimeFn f3) (h4 : CorePolyTimeFn f4) :
    CorePolyTimeFn (fun x => f1 x ++ f2 x ++ f3 x ++ f4 x) :=
  core_append (core_app3 h1 h2 h3) h4

private theorem core_eqTag {f : Word → Word} (hf : CorePolyTimeFn f) (t : Word) :
    CorePolyTimeFn (fun x => [take6W (f x) == t]) :=
  core_eq (core_comp core_take6W hf) (core_const t)

/-- First half of `.eval` dispatch in `cekStepW` (`var` through `inr`). -/
def cekStepEval1W (stW eW envW kW : Word) (cont : Word) : Word :=
  let tg := take6W eW
  if tg == tagTVar then
    let vW := nthEnvP (drop6W eW) envW
    if vW.isEmpty then stW else tagSApply ++ kW ++ vW
  else if tg == tagTUnit then tagSApply ++ kW ++ tagVUnit
  else if tg == tagTBoolF then tagSApply ++ kW ++ tagVBoolF
  else if tg == tagTBoolT then tagSApply ++ kW ++ tagVBoolT
  else if tg == tagTIfB then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFIfK ++ c2P eW ++ c3P eW ++ envW) ++ kW)
  else if tg == tagTPair then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFPairL ++ c2P eW ++ envW) ++ kW)
  else if tg == tagTLetPair then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFLetPairK ++ c2P eW ++ envW) ++ kW)
  else if tg == tagTInl then
    tagSEval ++ drop6W eW ++ envW ++ (tagKCons ++ tagFInlK ++ kW)
  else if tg == tagTInr then
    tagSEval ++ drop6W eW ++ envW ++ (tagKCons ++ tagFInrK ++ kW)
  else cont

/-- Second half of `.eval` dispatch in `cekStepW` (`caseSum` through `app`). -/
def cekStepEval2W (stW eW envW kW : Word) : Word :=
  let tg := take6W eW
  if tg == tagTCaseSum then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFCaseSumK ++ c2P eW ++ c3P eW ++ envW) ++ kW)
  else if tg == tagTNil then tagSApply ++ kW ++ (tagVWord ++ tagWNil)
  else if tg == tagTCons then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFConsD ++ c2P eW ++ c3P eW ++ envW) ++ kW)
  else if tg == tagTMatchWord then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFMatchWordK ++ c2P eW ++ c3P eW ++ envW) ++ kW)
  else if tg == tagTFoldWord then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFFoldW ++ c2P eW ++ c3P eW ++ envW) ++ kW)
  else if tg == tagTDup then
    tagSEval ++ drop6W eW ++ envW ++ (tagKCons ++ tagFDupK ++ kW)
  else if tg == tagTLetIn then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFLetInK ++ c2P eW ++ envW) ++ kW)
  else if tg == tagTLam then
    tagSApply ++ kW ++ (tagVClos ++ maskEnvP envW (c1P eW) ++ c2P eW)
  else if tg == tagTApp then
    tagSEval ++ c1P eW ++ envW ++ (tagKCons ++ (tagFAppFn ++ c2P eW ++ envW) ++ kW)
  else stW

/-- First half of `.apply` dispatch in `cekStepW` (`ifK` through `consB`). -/
def cekStepApply1W (stW fW kTail vW : Word) (cont : Word) : Word :=
  let ft := take6W fW
  if ft == tagFIfK then
    if vW == tagVBoolT then tagSEval ++ c1P fW ++ c3P fW ++ kTail
    else if vW == tagVBoolF then tagSEval ++ c2P fW ++ c3P fW ++ kTail
    else stW
  else if ft == tagFPairL then
    tagSEval ++ c1P fW ++ c2P fW ++ (tagKCons ++ (tagFPairR ++ vW) ++ kTail)
  else if ft == tagFPairR then
    tagSApply ++ kTail ++ (tagVPair ++ drop6W fW ++ vW)
  else if ft == tagFLetPairK then
    if take6W vW == tagVPair then
      tagSEval ++ c1P fW ++ (tagECons ++ c1P vW ++ (tagECons ++ c2P vW ++ c2P fW)) ++ kTail
    else stW
  else if ft == tagFInlK then tagSApply ++ kTail ++ (tagVInl ++ vW)
  else if ft == tagFInrK then tagSApply ++ kTail ++ (tagVInr ++ vW)
  else if ft == tagFCaseSumK then
    if take6W vW == tagVInl then
      tagSEval ++ c1P fW ++ (tagECons ++ drop6W vW ++ c3P fW) ++ kTail
    else if take6W vW == tagVInr then
      tagSEval ++ c2P fW ++ (tagECons ++ drop6W vW ++ c3P fW) ++ kTail
    else stW
  else if ft == tagFConsD then
    if vW == tagVDiam then
      tagSEval ++ c1P fW ++ c3P fW ++ (tagKCons ++ (tagFConsB ++ c2P fW ++ c3P fW) ++ kTail)
    else stW
  else if ft == tagFConsB then
    if vW == tagVBoolF then
      tagSEval ++ c1P fW ++ c2P fW ++ (tagKCons ++ tagFConsTF ++ kTail)
    else if vW == tagVBoolT then
      tagSEval ++ c1P fW ++ c2P fW ++ (tagKCons ++ tagFConsTT ++ kTail)
    else stW
  else cont

/-- Second half of `.apply` dispatch in `cekStepW` (`consT` through `appArg`). -/
def cekStepApply2W (stW fW kTail vW : Word) : Word :=
  let ft := take6W fW
  if ft == tagFConsTF then
    if take6W vW == tagVWord then tagSApply ++ kTail ++ (tagVWord ++ (tagWConsF ++ drop6W vW)) else stW
  else if ft == tagFConsTT then
    if take6W vW == tagVWord then tagSApply ++ kTail ++ (tagVWord ++ (tagWConsT ++ drop6W vW)) else stW
  else if ft == tagFMatchWordK then
    if take6W vW == tagVWord then
      let wsW := drop6W vW
      if wsW == tagWNil then tagSEval ++ c1P fW ++ c3P fW ++ kTail
      else if take6W wsW == tagWConsF then
        tagSEval ++ c2P fW ++ (tagECons ++ tagVDiam ++ (tagECons ++ tagVBoolF ++
          (tagECons ++ (tagVWord ++ drop6W wsW) ++ c3P fW))) ++ kTail
      else if take6W wsW == tagWConsT then
        tagSEval ++ c2P fW ++ (tagECons ++ tagVDiam ++ (tagECons ++ tagVBoolT ++
          (tagECons ++ (tagVWord ++ drop6W wsW) ++ c3P fW))) ++ kTail
      else stW
    else stW
  else if ft == tagFFoldW then
    if take6W vW == tagVWord then
      tagSApply ++ (tagKCons ++ (tagFFoldUnwind ++ drop6W vW ++
        (tagPPair ++ c1P fW ++ c2P fW) ++ c3P fW) ++ kTail) ++ tagVUnit
    else stW
  else if ft == tagFFoldUnwind then
    let wsW := c1P fW; let pNS := c2P fW; let env := c3P fW
    if wsW == tagWNil then tagSEval ++ c1P pNS ++ env ++ kTail
    else if take6W wsW == tagWConsF then
      tagSApply ++ (tagKCons ++ (tagFFoldUnwind ++ drop6W wsW ++ pNS ++ env) ++
        (tagKCons ++ (tagFFoldStep ++ tagVBoolF ++ c2P pNS ++ env) ++ kTail)) ++ tagVUnit
    else if take6W wsW == tagWConsT then
      tagSApply ++ (tagKCons ++ (tagFFoldUnwind ++ drop6W wsW ++ pNS ++ env) ++
        (tagKCons ++ (tagFFoldStep ++ tagVBoolT ++ c2P pNS ++ env) ++ kTail)) ++ tagVUnit
    else stW
  else if ft == tagFFoldStep then
    tagSEval ++ c2P fW ++ (tagECons ++ tagVDiam ++
      (tagECons ++ c1P fW ++ (tagECons ++ vW ++ c3P fW))) ++ kTail
  else if ft == tagFDupK then tagSApply ++ kTail ++ (tagVPair ++ vW ++ vW)
  else if ft == tagFLetInK then tagSEval ++ c1P fW ++ (tagECons ++ vW ++ c2P fW) ++ kTail
  else if ft == tagFAppFn then
    tagSEval ++ c1P fW ++ c2P fW ++ (tagKCons ++ (tagFAppArg ++ vW) ++ kTail)
  else if ft == tagFAppArg then
    let fnW := drop6W fW
    if take6W fnW == tagVClos then
      tagSEval ++ c2P fnW ++ (tagECons ++ vW ++ c1P fnW) ++ kTail
    else stW
  else stW

/-- Pure word-level absorbing single-step simulator for the `LFPL` CEK machine (`cekStep`). -/
def cekStepW (stW : Word) : Word :=
  let tg := take6W stW
  if tg == tagSEval then
    let eW := c1P stW; let envW := c2P stW; let kW := c3P stW
    cekStepEval1W stW eW envW kW (cekStepEval2W stW eW envW kW)
  else if tg == tagSApply then
    let kW := c1P stW; let vW := c2P stW
    if kW == tagKNil then tagSDone ++ vW
    else if take6W kW == tagKCons then
      let fW := c1P kW; let kTail := c2P kW
      cekStepApply1W stW fW kTail vW (cekStepApply2W stW fW kTail vW)
    else stW
  else stW

private theorem encValP_not_isEmpty (v : LFPLVal) : (encValP v).isEmpty = false := by
  have h := isPTree_len_ge6 (isPTree_encValP v)
  cases hv : encValP v with
  | nil => rw [hv] at h; simp at h
  | cons _ _ => rfl

/-- Exact simulation theorem for `cekStepW`: agrees verbatim with `cekStep` on every `encCEKP st`
(absorbing on terminal states where `cekStep st = none`). -/
theorem cekStepW_enc (st : CEKState) :
    cekStepW (encCEKP st) =
      match cekStep st with | none => encCEKP st | some st' => encCEKP st' := by
  have hts : ∀ (a0 a1 c0 c1 c2 c3 : Bool) (t : Word),
      take6W (op6 a0 a1 c0 c1 c2 c3 ++ t) = op6 a0 a1 c0 c1 c2 c3 := fun _ _ _ _ _ _ _ => rfl
  cases st with
  | done v =>
      simp only [encCEKP, cekStepW, cekStep, tagSDone, tagSEval, tagSApply, hts]; rfl
  | eval e env k =>
      have hst : take6W (encCEKP (.eval e env k)) = tagSEval ∧
          c1P (encCEKP (.eval e env k)) = encTermP e ∧
          c2P (encCEKP (.eval e env k)) = encEnvP env ∧
          c3P (encCEKP (.eval e env k)) = encKP k := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · simpa only [encCEKP, List.append_assoc] using
            c1P_tag rfl (isPTree_encTermP e) (encEnvP env ++ encKP k)
        · simpa only [encCEKP, List.append_assoc] using
            c2P_tag rfl (isPTree_encTermP e) (isPTree_encEnvP env) (encKP k)
        · simpa only [encCEKP, List.append_nil] using
            c3P_tag rfl (isPTree_encTermP e) (isPTree_encEnvP env) (isPTree_encKP k) []
      simp only [cekStepW, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, beq_self_eq_true, ↓reduceIte]
      cases e with
      | var i =>
          simp only [cekStepEval1W, encTermP, tagTVar, take6W_op6, drop6W_op6, beq_self_eq_true,
            ↓reduceIte, nthEnvP_enc, cekStep]
          cases env[i]? with
          | none => rfl
          | some v => simp only [encValP_not_isEmpty, Bool.false_eq_true, ↓reduceIte,
              Option.map_some, encCEKP]
      | unit => rfl
      | bLit b => cases b <;> rfl
      | ifB c t f =>
          have h1 : c1P (encTermP (.ifB c t f)) = encTermP c := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP c) (encTermP t ++ encTermP f)
          have h2 : c2P (encTermP (.ifB c t f)) = encTermP t := by
            simpa only [encTermP, List.append_assoc] using
              c2P_tag rfl (isPTree_encTermP c) (isPTree_encTermP t) (encTermP f)
          have h3 : c3P (encTermP (.ifB c t f)) = encTermP f := by
            simpa only [encTermP, List.append_nil] using
              c3P_tag rfl (isPTree_encTermP c) (isPTree_encTermP t) (isPTree_encTermP f) []
          have ht : take6W (encTermP (.ifB c t f)) = tagTIfB := by
            simp only [encTermP, List.append_assoc, tagTIfB, take6W_op6]
          simp only [cekStepEval1W, ht, h1, h2, h3, cekStep, encCEKP, encKP, encFrameP]; rfl
      | pair e₁ e₂ =>
          have h1 : c1P (encTermP (.pair e₁ e₂)) = encTermP e₁ := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP e₁) (encTermP e₂)
          have h2 : c2P (encTermP (.pair e₁ e₂)) = encTermP e₂ := by
            simpa only [encTermP, List.append_nil] using
              c2P_tag rfl (isPTree_encTermP e₁) (isPTree_encTermP e₂) []
          have ht : take6W (encTermP (.pair e₁ e₂)) = tagTPair := by
            simp only [encTermP, List.append_assoc, tagTPair, take6W_op6]
          simp only [cekStepEval1W, ht, h1, h2, cekStep, encCEKP, encKP, encFrameP]; rfl
      | letPair e b =>
          have h1 : c1P (encTermP (.letPair e b)) = encTermP e := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP e) (encTermP b)
          have h2 : c2P (encTermP (.letPair e b)) = encTermP b := by
            simpa only [encTermP, List.append_nil] using
              c2P_tag rfl (isPTree_encTermP e) (isPTree_encTermP b) []
          have ht : take6W (encTermP (.letPair e b)) = tagTLetPair := by
            simp only [encTermP, List.append_assoc, tagTLetPair, take6W_op6]
          simp only [cekStepEval1W, ht, h1, h2, cekStep, encCEKP, encKP, encFrameP]; rfl
      | inl e =>
          simp only [cekStepEval1W, encTermP, tagTInl, take6W_op6, drop6W_op6, cekStep, encCEKP,
            encKP, encFrameP]; rfl
      | inr e =>
          simp only [cekStepEval1W, encTermP, tagTInr, take6W_op6, drop6W_op6, cekStep, encCEKP,
            encKP, encFrameP]; rfl
      | caseSum e l r =>
          have h1 : c1P (encTermP (.caseSum e l r)) = encTermP e := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP e) (encTermP l ++ encTermP r)
          have h2 : c2P (encTermP (.caseSum e l r)) = encTermP l := by
            simpa only [encTermP, List.append_assoc] using
              c2P_tag rfl (isPTree_encTermP e) (isPTree_encTermP l) (encTermP r)
          have h3 : c3P (encTermP (.caseSum e l r)) = encTermP r := by
            simpa only [encTermP, List.append_nil] using
              c3P_tag rfl (isPTree_encTermP e) (isPTree_encTermP l) (isPTree_encTermP r) []
          have ht : take6W (encTermP (.caseSum e l r)) = tagTCaseSum := by
            simp only [encTermP, List.append_assoc, tagTCaseSum, take6W_op6]
          simp only [cekStepEval1W, cekStepEval2W, ht, h1, h2, h3, cekStep, encCEKP, encKP,
            encFrameP]; rfl
      | nil => rfl
      | cons d b tl =>
          have h1 : c1P (encTermP (.cons d b tl)) = encTermP d := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP d) (encTermP b ++ encTermP tl)
          have h2 : c2P (encTermP (.cons d b tl)) = encTermP b := by
            simpa only [encTermP, List.append_assoc] using
              c2P_tag rfl (isPTree_encTermP d) (isPTree_encTermP b) (encTermP tl)
          have h3 : c3P (encTermP (.cons d b tl)) = encTermP tl := by
            simpa only [encTermP, List.append_nil] using
              c3P_tag rfl (isPTree_encTermP d) (isPTree_encTermP b) (isPTree_encTermP tl) []
          have ht : take6W (encTermP (.cons d b tl)) = tagTCons := by
            simp only [encTermP, List.append_assoc, tagTCons, take6W_op6]
          simp only [cekStepEval1W, cekStepEval2W, ht, h1, h2, h3, cekStep, encCEKP, encKP,
            encFrameP]; rfl
      | matchWord e n c =>
          have h1 : c1P (encTermP (.matchWord e n c)) = encTermP e := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP e) (encTermP n ++ encTermP c)
          have h2 : c2P (encTermP (.matchWord e n c)) = encTermP n := by
            simpa only [encTermP, List.append_assoc] using
              c2P_tag rfl (isPTree_encTermP e) (isPTree_encTermP n) (encTermP c)
          have h3 : c3P (encTermP (.matchWord e n c)) = encTermP c := by
            simpa only [encTermP, List.append_nil] using
              c3P_tag rfl (isPTree_encTermP e) (isPTree_encTermP n) (isPTree_encTermP c) []
          have ht : take6W (encTermP (.matchWord e n c)) = tagTMatchWord := by
            simp only [encTermP, List.append_assoc, tagTMatchWord, take6W_op6]
          simp only [cekStepEval1W, cekStepEval2W, ht, h1, h2, h3, cekStep, encCEKP, encKP,
            encFrameP]; rfl
      | foldWord w n s =>
          have h1 : c1P (encTermP (.foldWord w n s)) = encTermP w := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP w) (encTermP n ++ encTermP s)
          have h2 : c2P (encTermP (.foldWord w n s)) = encTermP n := by
            simpa only [encTermP, List.append_assoc] using
              c2P_tag rfl (isPTree_encTermP w) (isPTree_encTermP n) (encTermP s)
          have h3 : c3P (encTermP (.foldWord w n s)) = encTermP s := by
            simpa only [encTermP, List.append_nil] using
              c3P_tag rfl (isPTree_encTermP w) (isPTree_encTermP n) (isPTree_encTermP s) []
          have ht : take6W (encTermP (.foldWord w n s)) = tagTFoldWord := by
            simp only [encTermP, List.append_assoc, tagTFoldWord, take6W_op6]
          simp only [cekStepEval1W, cekStepEval2W, ht, h1, h2, h3, cekStep, encCEKP, encKP,
            encFrameP]; rfl
      | dupScalar e =>
          simp only [cekStepEval1W, cekStepEval2W, encTermP, tagTDup, take6W_op6, drop6W_op6,
            cekStep, encCEKP, encKP, encFrameP]; rfl
      | letIn e b =>
          have h1 : c1P (encTermP (.letIn e b)) = encTermP e := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP e) (encTermP b)
          have h2 : c2P (encTermP (.letIn e b)) = encTermP b := by
            simpa only [encTermP, List.append_nil] using
              c2P_tag rfl (isPTree_encTermP e) (isPTree_encTermP b) []
          have ht : take6W (encTermP (.letIn e b)) = tagTLetIn := by
            simp only [encTermP, List.append_assoc, tagTLetIn, take6W_op6]
          simp only [cekStepEval1W, cekStepEval2W, ht, h1, h2, cekStep, encCEKP, encKP,
            encFrameP]; rfl
      | lam argTy cap b =>
          have h1 : c1P (encTermP (.lam argTy cap b)) = encWordP cap := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encWordP cap) (encTermP b)
          have h2 : c2P (encTermP (.lam argTy cap b)) = encTermP b := by
            simpa only [encTermP, List.append_nil] using
              c2P_tag rfl (isPTree_encWordP cap) (isPTree_encTermP b) []
          have ht : take6W (encTermP (.lam argTy cap b)) = tagTLam := by
            simp only [encTermP, List.append_assoc, tagTLam, take6W_op6]
          simp only [cekStepEval1W, cekStepEval2W, ht, h1, h2, maskEnvP_enc, cekStep, encCEKP,
            encValP]; rfl
      | app fn arg =>
          have h1 : c1P (encTermP (.app fn arg)) = encTermP fn := by
            simpa only [encTermP, List.append_assoc] using
              c1P_tag rfl (isPTree_encTermP fn) (encTermP arg)
          have h2 : c2P (encTermP (.app fn arg)) = encTermP arg := by
            simpa only [encTermP, List.append_nil] using
              c2P_tag rfl (isPTree_encTermP fn) (isPTree_encTermP arg) []
          have ht : take6W (encTermP (.app fn arg)) = tagTApp := by
            simp only [encTermP, List.append_assoc, tagTApp, take6W_op6]
          simp only [cekStepEval1W, cekStepEval2W, ht, h1, h2, cekStep, encCEKP, encKP,
            encFrameP]; rfl
  | apply k v =>
      have hst : take6W (encCEKP (.apply k v)) = tagSApply ∧
          c1P (encCEKP (.apply k v)) = encKP k ∧
          c2P (encCEKP (.apply k v)) = encValP v := by
        refine ⟨rfl, ?_, ?_⟩
        · simpa only [encCEKP, List.append_assoc] using
            c1P_tag rfl (isPTree_encKP k) (encValP v)
        · simpa only [encCEKP, List.append_nil] using
            c2P_tag rfl (isPTree_encKP k) (isPTree_encValP v) []
      have hne_ev : (tagSApply == tagSEval) = false := rfl
      simp only [cekStepW, hst.1, hst.2.1, hst.2.2, hne_ev, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte]
      cases k with
      | nil => rfl
      | cons f kTail =>
          have hk : (encKP (f :: kTail) == tagKNil) = false ∧
              take6W (encKP (f :: kTail)) = tagKCons ∧
              c1P (encKP (f :: kTail)) = encFrameP f ∧
              c2P (encKP (f :: kTail)) = encKP kTail := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [encKP, tagKCons, tagKNil, op6, List.append_assoc, List.cons_append]; rfl
            · simp only [encKP, List.append_assoc, tagKCons, take6W_op6]
            · simpa only [encKP, List.append_assoc] using
                c1P_tag rfl (isPTree_encFrameP f) (encKP kTail)
            · simpa only [encKP, List.append_nil] using
                c2P_tag rfl (isPTree_encFrameP f) (isPTree_encKP kTail) []
          simp only [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, beq_self_eq_true, Bool.false_eq_true,
            ↓reduceIte]
          cases f with
          | ifK t fl env =>
              have h1 : c1P (encFrameP (.ifK t fl env)) = encTermP t := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP t) (encTermP fl ++ encEnvP env)
              have h2 : c2P (encFrameP (.ifK t fl env)) = encTermP fl := by
                simpa only [encFrameP, List.append_assoc] using
                  c2P_tag rfl (isPTree_encTermP t) (isPTree_encTermP fl) (encEnvP env)
              have h3 : c3P (encFrameP (.ifK t fl env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c3P_tag rfl (isPTree_encTermP t) (isPTree_encTermP fl) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.ifK t fl env)) = tagFIfK := by
                simp only [encFrameP, List.append_assoc, tagFIfK, take6W_op6]
              simp only [cekStepApply1W, ht, h1, h2, h3]
              cases v with
              | bool b => cases b <;> rfl
              | unit | diamond | word _ | pair _ _ | inl _ | inr _ | clos _ _ =>
                  simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVWord, tagVPair, tagVInl,
                    tagVInr, tagVClos, tagVBoolT, tagVBoolF, op6, List.append_assoc,
                    List.cons_append]; rfl
          | pairL e₂ env =>
              have h1 : c1P (encFrameP (.pairL e₂ env)) = encTermP e₂ := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP e₂) (encEnvP env)
              have h2 : c2P (encFrameP (.pairL e₂ env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c2P_tag rfl (isPTree_encTermP e₂) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.pairL e₂ env)) = tagFPairL := by
                simp only [encFrameP, List.append_assoc, tagFPairL, take6W_op6]
              simp only [cekStepApply1W, ht, h1, h2]; rfl
          | pairR v₁ =>
              simp only [cekStepApply1W, encFrameP, tagFPairR, take6W_op6, drop6W_op6, cekStep,
                encCEKP, encValP]; rfl
          | letPairK body env =>
              have h1 : c1P (encFrameP (.letPairK body env)) = encTermP body := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP body) (encEnvP env)
              have h2 : c2P (encFrameP (.letPairK body env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c2P_tag rfl (isPTree_encTermP body) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.letPairK body env)) = tagFLetPairK := by
                simp only [encFrameP, List.append_assoc, tagFLetPairK, take6W_op6]
              simp only [cekStepApply1W, ht, h1, h2]
              cases v with
              | pair v₁ v₂ =>
                  have hv1 : c1P (encValP (.pair v₁ v₂)) = encValP v₁ := by
                    simpa only [encValP, List.append_assoc] using
                      c1P_tag rfl (isPTree_encValP v₁) (encValP v₂)
                  have hv2 : c2P (encValP (.pair v₁ v₂)) = encValP v₂ := by
                    simpa only [encValP, List.append_nil] using
                      c2P_tag rfl (isPTree_encValP v₁) (isPTree_encValP v₂) []
                  have htv : take6W (encValP (.pair v₁ v₂)) = tagVPair := by
                    simp only [encValP, List.append_assoc, tagVPair, take6W_op6]
                  simp only [htv, hv1, hv2, cekStep, encCEKP, encEnvP, List.append_assoc]; rfl
              | unit | diamond | word _ | inl _ | inr _ | clos _ _ =>
                  simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVWord, tagVPair, tagVInl,
                    tagVInr, tagVClos, op6, List.append_assoc, take6W_op6]; rfl
              | bool b => cases b <;> rfl
          | inlK => simp only [cekStepApply1W, encFrameP, cekStep, encCEKP, encValP]; rfl
          | inrK => simp only [cekStepApply1W, encFrameP, cekStep, encCEKP, encValP]; rfl
          | caseSumK l r env =>
              have h1 : c1P (encFrameP (.caseSumK l r env)) = encTermP l := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP l) (encTermP r ++ encEnvP env)
              have h2 : c2P (encFrameP (.caseSumK l r env)) = encTermP r := by
                simpa only [encFrameP, List.append_assoc] using
                  c2P_tag rfl (isPTree_encTermP l) (isPTree_encTermP r) (encEnvP env)
              have h3 : c3P (encFrameP (.caseSumK l r env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c3P_tag rfl (isPTree_encTermP l) (isPTree_encTermP r) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.caseSumK l r env)) = tagFCaseSumK := by
                simp only [encFrameP, List.append_assoc, tagFCaseSumK, take6W_op6]
              simp only [cekStepApply1W, ht, h1, h2, h3]
              cases v with
              | inl v₁ =>
                  simp only [encValP, tagVInl, take6W_op6, drop6W_op6, cekStep, encCEKP, encEnvP,
                    List.append_assoc]; rfl
              | inr v₂ =>
                  simp only [encValP, tagVInr, take6W_op6, drop6W_op6, cekStep, encCEKP, encEnvP,
                    List.append_assoc]; rfl
              | unit | diamond | word _ | pair _ _ | clos _ _ =>
                  simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVWord, tagVPair, tagVClos,
                    op6, List.append_assoc, take6W_op6]; rfl
              | bool b => cases b <;> rfl
          | consD b tl env =>
              have h1 : c1P (encFrameP (.consD b tl env)) = encTermP b := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP b) (encTermP tl ++ encEnvP env)
              have h2 : c2P (encFrameP (.consD b tl env)) = encTermP tl := by
                simpa only [encFrameP, List.append_assoc] using
                  c2P_tag rfl (isPTree_encTermP b) (isPTree_encTermP tl) (encEnvP env)
              have h3 : c3P (encFrameP (.consD b tl env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c3P_tag rfl (isPTree_encTermP b) (isPTree_encTermP tl) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.consD b tl env)) = tagFConsD := by
                simp only [encFrameP, List.append_assoc, tagFConsD, take6W_op6]
              simp only [cekStepApply1W, ht, h1, h2, h3]
              cases v with
              | diamond => simp only [cekStep, encValP, encCEKP, encKP, encFrameP]; rfl
              | unit | word _ | pair _ _ | inl _ | inr _ | clos _ _ =>
                  simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVWord, tagVPair, tagVInl,
                    tagVInr, tagVClos, op6, List.append_assoc, List.cons_append]; rfl
              | bool c => cases c <;> rfl
          | consB tl env =>
              have h1 : c1P (encFrameP (.consB tl env)) = encTermP tl := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP tl) (encEnvP env)
              have h2 : c2P (encFrameP (.consB tl env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c2P_tag rfl (isPTree_encTermP tl) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.consB tl env)) = tagFConsB := by
                simp only [encFrameP, List.append_assoc, tagFConsB, take6W_op6]
              simp only [cekStepApply1W, ht, h1, h2]
              cases v with
              | bool b => cases b <;> simp only [cekStep, encValP, encCEKP, encKP, encFrameP] <;> rfl
              | unit | diamond | word _ | pair _ _ | inl _ | inr _ | clos _ _ =>
                  simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVWord, tagVPair, tagVInl,
                    tagVInr, tagVClos, tagVBoolF, tagVBoolT, op6, List.append_assoc,
                    List.cons_append]; rfl
          | consT bit =>
              cases bit with
              | false =>
                  simp only [cekStepApply1W, cekStepApply2W, encFrameP]
                  cases v with
                  | word ws =>
                      simp only [encValP, tagVWord, take6W_op6, drop6W_op6, cekStep, encCEKP,
                        encWordP, List.append_assoc]; rfl
                  | unit | diamond | pair _ _ | inl _ | inr _ | clos _ _ =>
                      simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVPair, tagVInl, tagVInr,
                        tagVClos, op6, List.append_assoc, take6W_op6]; rfl
                  | bool c => cases c <;> rfl
              | true =>
                  simp only [cekStepApply1W, cekStepApply2W, encFrameP]
                  cases v with
                  | word ws =>
                      simp only [encValP, tagVWord, take6W_op6, drop6W_op6, cekStep, encCEKP,
                        encWordP, List.append_assoc]; rfl
                  | unit | diamond | pair _ _ | inl _ | inr _ | clos _ _ =>
                      simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVPair, tagVInl, tagVInr,
                        tagVClos, op6, List.append_assoc, take6W_op6]; rfl
                  | bool c => cases c <;> rfl
          | matchWordK eN eC env =>
              have h1 : c1P (encFrameP (.matchWordK eN eC env)) = encTermP eN := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP eN) (encTermP eC ++ encEnvP env)
              have h2 : c2P (encFrameP (.matchWordK eN eC env)) = encTermP eC := by
                simpa only [encFrameP, List.append_assoc] using
                  c2P_tag rfl (isPTree_encTermP eN) (isPTree_encTermP eC) (encEnvP env)
              have h3 : c3P (encFrameP (.matchWordK eN eC env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c3P_tag rfl (isPTree_encTermP eN) (isPTree_encTermP eC) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.matchWordK eN eC env)) = tagFMatchWordK := by
                simp only [encFrameP, List.append_assoc, tagFMatchWordK, take6W_op6]
              simp only [cekStepApply1W, cekStepApply2W, ht, h1, h2, h3]
              cases v with
              | word ws =>
                  cases ws with
                  | nil =>
                      simp only [encValP, tagVWord, take6W_op6, drop6W_op6, encWordP, cekStep,
                        encCEKP]; rfl
                  | cons b bs =>
                      cases b <;>
                        simp only [encValP, tagVWord, take6W_op6, drop6W_op6, encWordP, tagWConsF,
                          tagWConsT, cekStep, encCEKP, encEnvP, List.append_assoc] <;> rfl
              | unit | diamond | pair _ _ | inl _ | inr _ | clos _ _ =>
                  simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVPair, tagVInl, tagVInr,
                    tagVClos, op6, List.append_assoc, take6W_op6]; rfl
              | bool c => cases c <;> rfl
          | foldW eN eS env =>
              have h1 : c1P (encFrameP (.foldW eN eS env)) = encTermP eN := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP eN) (encTermP eS ++ encEnvP env)
              have h2 : c2P (encFrameP (.foldW eN eS env)) = encTermP eS := by
                simpa only [encFrameP, List.append_assoc] using
                  c2P_tag rfl (isPTree_encTermP eN) (isPTree_encTermP eS) (encEnvP env)
              have h3 : c3P (encFrameP (.foldW eN eS env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c3P_tag rfl (isPTree_encTermP eN) (isPTree_encTermP eS) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.foldW eN eS env)) = tagFFoldW := by
                simp only [encFrameP, List.append_assoc, tagFFoldW, take6W_op6]
              simp only [cekStepApply1W, cekStepApply2W, ht, h1, h2, h3]
              cases v with
              | word ws =>
                  simp only [encValP, tagVWord, take6W_op6, drop6W_op6, cekStep, encCEKP, encKP,
                    encFrameP, List.append_assoc]; rfl
              | unit | diamond | pair _ _ | inl _ | inr _ | clos _ _ =>
                  simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVPair, tagVInl, tagVInr,
                    tagVClos, op6, List.append_assoc, take6W_op6]; rfl
              | bool c => cases c <;> rfl
          | foldUnwind ws eN eS env =>
              have hpNS : IsPTree (tagPPair ++ encTermP eN ++ encTermP eS) :=
                .binary _ _ _ _ (isPTree_encTermP eN) (isPTree_encTermP eS)
              have h1 : c1P (encFrameP (.foldUnwind ws eN eS env)) = encWordP ws := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encWordP ws)
                    ((tagPPair ++ encTermP eN ++ encTermP eS) ++ encEnvP env)
              have h2 : c2P (encFrameP (.foldUnwind ws eN eS env)) =
                  tagPPair ++ encTermP eN ++ encTermP eS := by
                simpa only [encFrameP, List.append_assoc] using
                  c2P_tag rfl (isPTree_encWordP ws) hpNS (encEnvP env)
              have h3 : c3P (encFrameP (.foldUnwind ws eN eS env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c3P_tag rfl (isPTree_encWordP ws) hpNS (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.foldUnwind ws eN eS env)) = tagFFoldUnwind := by
                simp only [encFrameP, List.append_assoc, tagFFoldUnwind, take6W_op6]
              have hp1 : c1P (tagPPair ++ encTermP eN ++ encTermP eS) = encTermP eN := by
                simpa only [List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP eN) (encTermP eS)
              have hp2 : c2P (tagPPair ++ encTermP eN ++ encTermP eS) = encTermP eS := by
                simpa only [List.append_nil] using
                  c2P_tag rfl (isPTree_encTermP eN) (isPTree_encTermP eS) []
              simp only [cekStepApply1W, cekStepApply2W, ht, h1, h2, h3, hp1, hp2]
              cases ws with
              | nil => simp only [encWordP, cekStep, encCEKP]; rfl
              | cons b bs =>
                  cases b <;>
                    simp only [encWordP, tagWConsF, tagWConsT, take6W_op6, drop6W_op6, cekStep,
                      encCEKP, encKP, encFrameP, encValP, List.append_assoc] <;> rfl
          | foldStep bit eS env =>
              have h1 : c1P (encFrameP (.foldStep bit eS env)) = encValP (.bool bit) := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encValP (.bool bit)) (encTermP eS ++ encEnvP env)
              have h2 : c2P (encFrameP (.foldStep bit eS env)) = encTermP eS := by
                simpa only [encFrameP, List.append_assoc] using
                  c2P_tag rfl (isPTree_encValP (.bool bit)) (isPTree_encTermP eS) (encEnvP env)
              have h3 : c3P (encFrameP (.foldStep bit eS env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c3P_tag rfl (isPTree_encValP (.bool bit)) (isPTree_encTermP eS)
                    (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.foldStep bit eS env)) = tagFFoldStep := by
                simp only [encFrameP, List.append_assoc, tagFFoldStep, take6W_op6]
              simp only [cekStepApply1W, cekStepApply2W, ht, h1, h2, h3, cekStep, encCEKP,
                encEnvP, encValP, List.append_assoc]; rfl
          | dupScalarK =>
              simp only [cekStepApply1W, cekStepApply2W, encFrameP, cekStep, encCEKP, encValP]; rfl
          | letInK body env =>
              have h1 : c1P (encFrameP (.letInK body env)) = encTermP body := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP body) (encEnvP env)
              have h2 : c2P (encFrameP (.letInK body env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c2P_tag rfl (isPTree_encTermP body) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.letInK body env)) = tagFLetInK := by
                simp only [encFrameP, List.append_assoc, tagFLetInK, take6W_op6]
              simp only [cekStepApply1W, cekStepApply2W, ht, h1, h2, cekStep, encCEKP, encEnvP,
                List.append_assoc]; rfl
          | appFn arg env =>
              have h1 : c1P (encFrameP (.appFn arg env)) = encTermP arg := by
                simpa only [encFrameP, List.append_assoc] using
                  c1P_tag rfl (isPTree_encTermP arg) (encEnvP env)
              have h2 : c2P (encFrameP (.appFn arg env)) = encEnvP env := by
                simpa only [encFrameP, List.append_nil] using
                  c2P_tag rfl (isPTree_encTermP arg) (isPTree_encEnvP env) []
              have ht : take6W (encFrameP (.appFn arg env)) = tagFAppFn := by
                simp only [encFrameP, List.append_assoc, tagFAppFn, take6W_op6]
              simp only [cekStepApply1W, cekStepApply2W, ht, h1, h2]; rfl
          | appArg vf =>
              simp only [cekStepApply1W, cekStepApply2W, encFrameP, tagFAppArg, take6W_op6,
                drop6W_op6]
              cases vf with
              | clos cenv body =>
                  have h1 : c1P (encValP (.clos cenv body)) = encEnvP cenv := by
                    simpa only [encValP, List.append_assoc] using
                      c1P_tag rfl (isPTree_encEnvP cenv) (encTermP body)
                  have h2 : c2P (encValP (.clos cenv body)) = encTermP body := by
                    simpa only [encValP, List.append_nil] using
                      c2P_tag rfl (isPTree_encEnvP cenv) (isPTree_encTermP body) []
                  have ht : take6W (encValP (.clos cenv body)) = tagVClos := by
                    simp only [encValP, List.append_assoc, tagVClos, take6W_op6]
                  simp only [ht, h1, h2, cekStep, encCEKP, encEnvP, List.append_assoc]; rfl
              | unit | diamond | word _ | pair _ _ | inl _ | inr _ =>
                  simp only [cekStep, encValP, tagVUnit, tagVDiam, tagVWord, tagVPair, tagVInl,
                    tagVInr, op6, List.append_assoc, take6W_op6]; rfl
              | bool c => cases c <;> rfl

/-- `cekStepW` lies in `CorePolyTimeFn`. -/
theorem core_cekStepW : CorePolyTimeFn cekStepW := by
  have heW := core_c1P; have henvW := core_c2P; have hkW := core_c3P
  have he1 := core_comp core_c1P heW; have he2 := core_comp core_c2P heW
  have he3 := core_comp core_c3P heW; have heD := core_comp core_drop6W heW
  have hvLook := core_comp core_nthEnvP (core_pair heD henvW)
  have hEval2 : CorePolyTimeFn (fun stW => cekStepEval2W stW (c1P stW) (c2P stW) (c3P stW)) :=
    (core_iteBool (core_eqTag heW tagTCaseSum)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app4 (core_const tagFCaseSumK) he2 he3 henvW) hkW)) <|
    core_iteBool (core_eqTag heW tagTNil)
      (core_app3 (core_const tagSApply) hkW (core_const (tagVWord ++ tagWNil))) <|
    core_iteBool (core_eqTag heW tagTCons)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app4 (core_const tagFConsD) he2 he3 henvW) hkW)) <|
    core_iteBool (core_eqTag heW tagTMatchWord)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app4 (core_const tagFMatchWordK) he2 he3 henvW) hkW)) <|
    core_iteBool (core_eqTag heW tagTFoldWord)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app4 (core_const tagFFoldW) he2 he3 henvW) hkW)) <|
    core_iteBool (core_eqTag heW tagTDup)
      (core_app4 (core_const tagSEval) heD henvW (core_app3 (core_const tagKCons) (core_const tagFDupK) hkW)) <|
    core_iteBool (core_eqTag heW tagTLetIn)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app3 (core_const tagFLetInK) he2 henvW) hkW)) <|
    core_iteBool (core_eqTag heW tagTLam)
      (core_app3 (core_const tagSApply) hkW
        (core_app3 (core_const tagVClos) (core_comp core_maskEnvP (core_pair henvW he1)) he2)) <|
    core_iteBool (core_eqTag heW tagTApp)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app3 (core_const tagFAppFn) he2 henvW) hkW))
      core_id).of_eq fun stW => by simp only [cekStepEval2W, fstWord_pairWord, sndWord_pairWord]
  have hEval : CorePolyTimeFn (fun stW =>
      cekStepEval1W stW (c1P stW) (c2P stW) (c3P stW) (cekStepEval2W stW (c1P stW) (c2P stW) (c3P stW))) :=
    (core_iteBool (core_eqTag heW tagTVar)
      (core_iteBool (core_isNil_of hvLook) core_id (core_app3 (core_const tagSApply) hkW hvLook)) <|
    core_iteBool (core_eqTag heW tagTUnit) (core_app3 (core_const tagSApply) hkW (core_const tagVUnit)) <|
    core_iteBool (core_eqTag heW tagTBoolF) (core_app3 (core_const tagSApply) hkW (core_const tagVBoolF)) <|
    core_iteBool (core_eqTag heW tagTBoolT) (core_app3 (core_const tagSApply) hkW (core_const tagVBoolT)) <|
    core_iteBool (core_eqTag heW tagTIfB)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app4 (core_const tagFIfK) he2 he3 henvW) hkW)) <|
    core_iteBool (core_eqTag heW tagTPair)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app3 (core_const tagFPairL) he2 henvW) hkW)) <|
    core_iteBool (core_eqTag heW tagTLetPair)
      (core_app4 (core_const tagSEval) he1 henvW
        (core_app3 (core_const tagKCons) (core_app3 (core_const tagFLetPairK) he2 henvW) hkW)) <|
    core_iteBool (core_eqTag heW tagTInl)
      (core_app4 (core_const tagSEval) heD henvW (core_app3 (core_const tagKCons) (core_const tagFInlK) hkW)) <|
    core_iteBool (core_eqTag heW tagTInr)
      (core_app4 (core_const tagSEval) heD henvW (core_app3 (core_const tagKCons) (core_const tagFInrK) hkW))
      hEval2).of_eq fun stW => by simp only [cekStepEval1W, fstWord_pairWord, sndWord_pairWord]
  have hkA := core_c1P; have hvA := core_c2P
  have hfW := core_comp core_c1P hkA; have hkT := core_comp core_c2P hkA
  have hf1 := core_comp core_c1P hfW; have hf2 := core_comp core_c2P hfW
  have hf3 := core_comp core_c3P hfW; have hfD := core_comp core_drop6W hfW
  have hv1 := core_comp core_c1P hvA; have hv2 := core_comp core_c2P hvA
  have hvD := core_comp core_drop6W hvA
  have hwsD := core_comp core_drop6W hvD
  have hp1 := core_comp core_c1P hf2; have hp2 := core_comp core_c2P hf2
  have hfn1 := core_comp core_c1P hfD; have hfn2 := core_comp core_c2P hfD
  have hApp2 : CorePolyTimeFn (fun stW => cekStepApply2W stW (c1P (c1P stW)) (c2P (c1P stW)) (c2P stW)) :=
    (core_iteBool (core_eqTag hfW tagFConsTF)
      (core_iteBool (core_eqTag hvA tagVWord)
        (core_app3 (core_const tagSApply) hkT
          (core_append (core_const tagVWord) (core_append (core_const tagWConsF) hvD))) core_id) <|
    core_iteBool (core_eqTag hfW tagFConsTT)
      (core_iteBool (core_eqTag hvA tagVWord)
        (core_app3 (core_const tagSApply) hkT
          (core_append (core_const tagVWord) (core_append (core_const tagWConsT) hvD))) core_id) <|
    core_iteBool (core_eqTag hfW tagFMatchWordK)
      (core_iteBool (core_eqTag hvA tagVWord)
        (core_iteBool (core_eq hvD (core_const tagWNil)) (core_app4 (core_const tagSEval) hf1 hf3 hkT) <|
         core_iteBool (core_eqTag hvD tagWConsF)
           (core_app4 (core_const tagSEval) hf2
             (core_append (core_const (tagECons ++ tagVDiam ++ tagECons ++ tagVBoolF ++ tagECons))
               (core_append (core_append (core_const tagVWord) hwsD) hf3)) hkT) <|
         core_iteBool (core_eqTag hvD tagWConsT)
           (core_app4 (core_const tagSEval) hf2
             (core_append (core_const (tagECons ++ tagVDiam ++ tagECons ++ tagVBoolT ++ tagECons))
               (core_append (core_append (core_const tagVWord) hwsD) hf3)) hkT) core_id)
        core_id) <|
    core_iteBool (core_eqTag hfW tagFFoldW)
      (core_iteBool (core_eqTag hvA tagVWord)
        (core_app3 (core_const tagSApply)
          (core_app3 (core_const tagKCons)
            (core_app4 (core_const tagFFoldUnwind) hvD (core_app3 (core_const tagPPair) hf1 hf2) hf3) hkT)
          (core_const tagVUnit)) core_id) <|
    core_iteBool (core_eqTag hfW tagFFoldUnwind)
      (core_iteBool (core_eq hf1 (core_const tagWNil)) (core_app4 (core_const tagSEval) hp1 hf3 hkT) <|
       core_iteBool (core_eqTag hf1 tagWConsF)
         (core_app3 (core_const tagSApply)
           (core_app3 (core_const tagKCons)
             (core_app4 (core_const tagFFoldUnwind) (core_comp core_drop6W hf1) hf2 hf3)
             (core_app3 (core_const tagKCons)
               (core_app4 (core_const tagFFoldStep) (core_const tagVBoolF) hp2 hf3) hkT))
           (core_const tagVUnit)) <|
       core_iteBool (core_eqTag hf1 tagWConsT)
         (core_app3 (core_const tagSApply)
           (core_app3 (core_const tagKCons)
             (core_app4 (core_const tagFFoldUnwind) (core_comp core_drop6W hf1) hf2 hf3)
             (core_app3 (core_const tagKCons)
               (core_app4 (core_const tagFFoldStep) (core_const tagVBoolT) hp2 hf3) hkT))
           (core_const tagVUnit)) core_id) <|
    core_iteBool (core_eqTag hfW tagFFoldStep)
      (core_app4 (core_const tagSEval) hf2
        (core_append (core_const (tagECons ++ tagVDiam ++ tagECons))
          (core_append hf1 (core_app3 (core_const tagECons) hvA hf3))) hkT) <|
    core_iteBool (core_eqTag hfW tagFDupK)
      (core_app3 (core_const tagSApply) hkT (core_app3 (core_const tagVPair) hvA hvA)) <|
    core_iteBool (core_eqTag hfW tagFLetInK)
      (core_app4 (core_const tagSEval) hf1 (core_app3 (core_const tagECons) hvA hf2) hkT) <|
    core_iteBool (core_eqTag hfW tagFAppFn)
      (core_app4 (core_const tagSEval) hf1 hf2
        (core_app3 (core_const tagKCons) (core_append (core_const tagFAppArg) hvA) hkT)) <|
    core_iteBool (core_eqTag hfW tagFAppArg)
      (core_iteBool (core_eqTag hfD tagVClos)
        (core_app4 (core_const tagSEval) hfn2 (core_app3 (core_const tagECons) hvA hfn1) hkT) core_id)
      core_id).of_eq fun stW => by simp only [cekStepApply2W, List.append_assoc]
  have hApp1 : CorePolyTimeFn (fun stW =>
      cekStepApply1W stW (c1P (c1P stW)) (c2P (c1P stW)) (c2P stW)
        (cekStepApply2W stW (c1P (c1P stW)) (c2P (c1P stW)) (c2P stW))) :=
    (core_iteBool (core_eqTag hfW tagFIfK)
      (core_iteBool (core_eq hvA (core_const tagVBoolT)) (core_app4 (core_const tagSEval) hf1 hf3 hkT) <|
       core_iteBool (core_eq hvA (core_const tagVBoolF)) (core_app4 (core_const tagSEval) hf2 hf3 hkT) core_id) <|
    core_iteBool (core_eqTag hfW tagFPairL)
      (core_app4 (core_const tagSEval) hf1 hf2
        (core_app3 (core_const tagKCons) (core_append (core_const tagFPairR) hvA) hkT)) <|
    core_iteBool (core_eqTag hfW tagFPairR)
      (core_app3 (core_const tagSApply) hkT (core_app3 (core_const tagVPair) hfD hvA)) <|
    core_iteBool (core_eqTag hfW tagFLetPairK)
      (core_iteBool (core_eqTag hvA tagVPair)
        (core_app4 (core_const tagSEval) hf1
          (core_app3 (core_const tagECons) hv1 (core_app3 (core_const tagECons) hv2 hf2)) hkT) core_id) <|
    core_iteBool (core_eqTag hfW tagFInlK)
      (core_app3 (core_const tagSApply) hkT (core_append (core_const tagVInl) hvA)) <|
    core_iteBool (core_eqTag hfW tagFInrK)
      (core_app3 (core_const tagSApply) hkT (core_append (core_const tagVInr) hvA)) <|
    core_iteBool (core_eqTag hfW tagFCaseSumK)
      (core_iteBool (core_eqTag hvA tagVInl)
        (core_app4 (core_const tagSEval) hf1 (core_app3 (core_const tagECons) hvD hf3) hkT) <|
       core_iteBool (core_eqTag hvA tagVInr)
        (core_app4 (core_const tagSEval) hf2 (core_app3 (core_const tagECons) hvD hf3) hkT) core_id) <|
    core_iteBool (core_eqTag hfW tagFConsD)
      (core_iteBool (core_eq hvA (core_const tagVDiam))
        (core_app4 (core_const tagSEval) hf1 hf3
          (core_app3 (core_const tagKCons) (core_app3 (core_const tagFConsB) hf2 hf3) hkT)) core_id) <|
    core_iteBool (core_eqTag hfW tagFConsB)
      (core_iteBool (core_eq hvA (core_const tagVBoolF))
        (core_app4 (core_const tagSEval) hf1 hf2 (core_app3 (core_const tagKCons) (core_const tagFConsTF) hkT)) <|
       core_iteBool (core_eq hvA (core_const tagVBoolT))
        (core_app4 (core_const tagSEval) hf1 hf2 (core_app3 (core_const tagKCons) (core_const tagFConsTT) hkT)) core_id)
      hApp2).of_eq fun stW => by simp only [cekStepApply1W, List.append_assoc]
  refine (core_iteBool (core_eqTag core_id tagSEval) hEval <|
    core_iteBool (core_eqTag core_id tagSApply)
      (core_iteBool (core_eq hkA (core_const tagKNil)) (core_append (core_const tagSDone) hvA) <|
       core_iteBool (core_eqTag hkA tagKCons) hApp1 core_id) core_id).of_eq fun stW => ?_
  simp only [cekStepW]

end CEKWordCompiler

end PNP.HofmannLFPLCostAndMachine

