/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AW93CountingOperatorAndCHCore

/-!
# Allender–Wagner (1993): Threshold Circuits, Soundness `exp-TC^0 ⊆ CH`, and `TC^0 ⊆ P`

This module builds the threshold-circuit definitions, unweighted majority equivalence,
soundness (`DLOGTIME`-uniform `exp-TC_d^0 ⊆ C_d^P`), and polynomial-size evaluation
(`DLOGTIME`-uniform `TC^0 ⊆ P`) of Allender & Wagner (1993),
*"Counting Hierarchies: Polynomial Time and Constant Depth Circuits"*
(`doi:10.1142/9789812794499_0035`), on top of `PNP.AW93CountingOperatorAndCHCore`:

1. **Threshold circuit families and unweighted `MAJ` equivalence (`Section 1`):**
   `LeafLit`, `evalThresholdGate`, `evalUnweightedMajGate`, `threshold_eq_unweighted_maj`,
   `PolyTC0Circuit`, `UniformTC0`, `UniformExpTC0`, `InLinExpTC0`, `NonUniformExpTC0`,
   depth buffering (`UniformExpTC0.addBufferLayer`), and inclusion lemmas. Every leaf is
   strictly a constant or single input literal (`const`, `input`, `negInput`).
2. **Soundness `exp-TC_d^0 ⊆ C_d^P` and strict-majority threshold encoding (`Section 2`):**
   layer-language induction (`layerLang_inCHLevel`) proving
   `inUniformExpTC0_to_inCHLevel : ∀ d L, InUniformExpTC0 d L → InCHLevel d L`, exact
   strict-majority threshold encoding (`strictMajBit`, `strictMajThreshProg`), and
   canonical leaf-index unary coding (`canonicalUnary`, `firstFalseIdx_canonicalUnary`).
3. **Bit-extraction table and `DLOGTIME`-uniform `TC^0 ⊆ P` (`Section 3`):**
   iterative division-by-`2` table (`div2Table`, `withDiv2Table`, `testBitProg`), binary
   input-length projection (`WordProg.onBitsOfNatInLen`), and deterministic polynomial-time
   bottom-up circuit evaluation proving `inUniformTC0_subset_inP : InUniformTC0 d L → InP L`.
-/

namespace PNP.AW93ThresholdCircuitAndCHEquivCore

open PNP.AW93CountingOperatorAndCHCore

/-! ## Section 1: Threshold Circuit Families and Unweighted `MAJ` Equivalence -/

/-- Honest circuit leaf literal: either a constant bit or a single (possibly negated) input bit. -/
inductive LeafLit where
  -- Constant Boolean leaf.
  | const (b : Bool)
  -- Positive input literal `x[idx]` (defaults to `false` out of bounds).
  | input (idx : Nat)
  -- Negated input literal `!x[idx]`.
  | negInput (idx : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a `LeafLit` on input word `x`. -/
def LeafLit.eval (x : Word) : LeafLit → Bool
  | .const b => b
  | .input i => x.getD i false
  | .negInput i => !x.getD i false

/-- Evaluate an arbitrary threshold gate (`inputs.count true ≥ thresh`). -/
def evalThresholdGate (inputs : List Bool) (thresh : Nat) : Bool :=
  decide (thresh ≤ inputs.count true)

/-- Evaluate an unweighted strict-majority gate (`2 * inputs.count true > inputs.length`). -/
def evalUnweightedMajGate (inputs : List Bool) : Bool :=
  decide (inputs.length < 2 * inputs.count true)

/-- Number of constant-`true` padding wires needed to turn threshold `t` on `N` inputs into
unweighted strict majority. -/
def majPadTrueCount (N t : Nat) : Nat :=
  if 2 * t ≤ N + 1 then N + 1 - 2 * t else 0

/-- Number of constant-`false` padding wires needed to turn threshold `t` on `N` inputs into
unweighted strict majority. -/
def majPadFalseCount (N t : Nat) : Nat :=
  if 2 * t ≤ N + 1 then 0 else 2 * t - (N + 1)

/-- Arbitrary threshold `≥ t` (`t ≤ N + 1`) is equivalent to unweighted strict `MAJ` with at most
`N + 1` constant padding wires (Parberry–Schnitger 1988; Allender–Wagner 1993). -/
theorem threshold_eq_unweighted_maj (inputs : List Bool) (t : Nat) (ht : t ≤ inputs.length + 1) :
    evalThresholdGate inputs t =
      evalUnweightedMajGate (inputs ++
        List.replicate (majPadTrueCount inputs.length t) true ++
        List.replicate (majPadFalseCount inputs.length t) false) ∧
    majPadTrueCount inputs.length t + majPadFalseCount inputs.length t ≤ inputs.length + 1 := by
  set N := inputs.length
  set c := inputs.count true
  have hc : c ≤ N := List.count_le_length
  have hcnt : (inputs ++ List.replicate (majPadTrueCount N t) true ++
      List.replicate (majPadFalseCount N t) false).count true =
      c + majPadTrueCount N t := by
    simp [List.count_append, List.count_replicate, c]
  have hlen : (inputs ++ List.replicate (majPadTrueCount N t) true ++
      List.replicate (majPadFalseCount N t) false).length =
      N + majPadTrueCount N t + majPadFalseCount N t := by
    simp [N, Nat.add_assoc]
  constructor
  · unfold evalThresholdGate evalUnweightedMajGate
    rw [hcnt, hlen, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    unfold majPadTrueCount majPadFalseCount
    split_ifs <;> omega
  · unfold majPadTrueCount majPadFalseCount
    split_ifs <;> omega

/-- Concrete non-uniform layered threshold circuit of depth `d` with honest `LeafLit` leaves. -/
structure PolyTC0Circuit (d : Nat) where
  -- Number of gates at each layer `0..d`.
  size : Fin (d + 1) → Nat
  -- Layer `d` has at least one gate (gate `0` is the circuit output).
  outPos : 0 < size ⟨d, Nat.lt_succ_self d⟩
  -- Layer-`0` leaf literal for each leaf gate.
  leaf : Fin (size ⟨0, Nat.zero_lt_succ d⟩) → LeafLit
  -- Directed edge predicate from layer `ℓ` gate `h` into layer `ℓ + 1` gate `g`.
  edge : (ℓ : Fin d) → Fin (size ℓ.succ) → Fin (size ℓ.castSucc) → Bool
  -- Integer threshold at layer `ℓ + 1` gate `g`.
  thresh : (ℓ : Fin d) → Fin (size ℓ.succ) → Nat
  -- Optional output-negation bit at layer `ℓ + 1` gate `g`.
  gateNeg : (ℓ : Fin d) → Fin (size ℓ.succ) → Bool

/-- Recursive layer-by-layer Boolean evaluator for `PolyTC0Circuit`. -/
def PolyTC0Circuit.evalLayer {d : Nat} (C : PolyTC0Circuit d) (x : Word) :
    ∀ (k : Nat) (hk : k ≤ d), Fin (C.size ⟨k, Nat.lt_succ_of_le hk⟩) → Bool
  | 0, _, g => (C.leaf g).eval x
  | k + 1, hk, g =>
      let ℓ : Fin d := ⟨k, hk⟩
      let prev := C.evalLayer x k (Nat.le_of_succ_le hk)
      let cnt := (Finset.univ.filter fun h : Fin (C.size ℓ.castSucc) =>
        (C.edge ℓ g h && prev h) = true).card
      Bool.xor (C.gateNeg ℓ g) (decide (C.thresh ℓ g ≤ cnt))

/-- Circuit output of `PolyTC0Circuit` on input word `x` (gate `0` at layer `d`). -/
def PolyTC0Circuit.eval {d : Nat} (C : PolyTC0Circuit d) (x : Word) : Bool :=
  C.evalLayer x d (le_refl d) ⟨0, C.outPos⟩

/-- Language decided by non-uniform polynomial-size depth-`d` threshold circuits (`TC_d^0`). -/
def InNonUniformTC0 (d : Nat) (L : Lang) : Prop :=
  ∃ (s : PolyBound) (C : (n : Nat) → PolyTC0Circuit d),
    (∀ n ℓ, (C n).size ℓ ≤ s.eval n) ∧
    (∀ x : Word, (C x.length).eval x = L x)

/-- Language in non-uniform `TC^0` (some constant depth `d`). -/
def InNonUniformTC0Any (L : Lang) : Prop :=
  ∃ d : Nat, InNonUniformTC0 d L

/-- Binary encoding of a natural number `n` with `Nat.log 2 n + 1` LSB-first bits. -/
def bitsOfNat (n : Nat) : Word :=
  bitsOfFin (Nat.log 2 n + 1) ⟨n, Nat.lt_pow_succ_log_self (by decide) n⟩

/-- Length of `bitsOfNat n` is `Nat.log 2 n + 1`. -/
@[simp] theorem bitsOfNat_length (n : Nat) : (bitsOfNat n).length = Nat.log 2 n + 1 :=
  bitsOfFin_length _ _

/-- Decoding `bitsOfNat n` recovers `n`. -/
@[simp] theorem natOfBits_bitsOfNat (n : Nat) : natOfBits (bitsOfNat n) = n := by
  simp [bitsOfNat]

/-- Evaluate a `WordProg` on unary length input `1^|x|` and witness `w`, ignoring `x`'s bits. -/
def WordProg.onUnaryInLen (p : WordProg) : WordProg :=
  .buildWit (PolyBound.mk 2 1)
    (.add (.mul (.const 2) .inLen) (.add (.const 1) .witLen))
    (.ite (.neg (.le .inLen (.var 0)))
      (.const true)
      (.ite (.eq (.var 0) .inLen)
        (.const false)
        (.ite (.neg (.le (.add (.mul (.const 2) .inLen) (.const 1)) (.var 0)))
          (.const true)
          (.witBit (.sub (.var 0) (.add (.mul (.const 2) .inLen) (.const 1)))))))
    (.swapWords
      (.subSlice (.const 0) .inLen (.const 0) (.const 0)
        (.withEnv0 (.unpackPairInClean p))))

/-- Exact semantics of `WordProg.onUnaryInLen`. -/
@[simp] theorem WordProg.eval_onUnaryInLen (p : WordProg) (x w : Word) (env : List Nat) :
    (WordProg.onUnaryInLen p).eval x w env = p.eval0 (List.replicate x.length true) w := by
  set bitP : WordProg :=
    .ite (.neg (.le .inLen (.var 0)))
      (.const true)
      (.ite (.eq (.var 0) .inLen)
        (.const false)
        (.ite (.neg (.le (.add (.mul (.const 2) .inLen) (.const 1)) (.var 0)))
          (.const true)
          (.witBit (.sub (.var 0) (.add (.mul (.const 2) .inLen) (.const 1))))))
  have hlenEq : min ((PolyBound.mk 2 1).eval (x.length + w.length))
      (2 * x.length + (1 + w.length)) = 2 * x.length + (1 + w.length) := by
    have h21 : (PolyBound.mk 2 1).eval (x.length + w.length) =
        2 * (x.length + w.length + 1) := by simp [PolyBound.eval]
    omega
  have hbuilt : (List.ofFn fun k : Fin (min ((PolyBound.mk 2 1).eval (x.length + w.length))
      (2 * x.length + (1 + w.length))) => bitP.eval x w (k.val :: env)) =
      pairWord (List.replicate x.length true) w := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlenEq, pairWord_length, List.length_replicate]
      omega
    · intro k _ hk2
      rw [List.getElem_ofFn]
      have hk_get : (pairWord (List.replicate x.length true) w)[k]'hk2 =
          (pairWord (List.replicate x.length true) w).getD k false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [hk_get, getD_pairWord, List.length_replicate]
      simp only [bitP, WordProg.eval, NatExpr.eval, List.getD_cons_zero]
      by_cases h1 : k < x.length
      · have h1' : ¬(x.length ≤ k) := by omega
        simp [h1, h1']
      · have h1' : x.length ≤ k := by omega
        simp only [h1, h1', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
        by_cases h2 : k = x.length
        · simp [h2]
        · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
          by_cases h3 : k < 2 * x.length + 1
          · have h3' : ¬(2 * x.length + 1 ≤ k) := by omega
            simp only [h3, h3', ↓reduceIte, decide_false, Bool.not_false]
            have hlt : k - (x.length + 1) < x.length := by omega
            simp [List.getD_eq_getElem?_getD, hlt]
          · have h3' : 2 * x.length + 1 ≤ k := by omega
            simp only [h3, h3', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
  change (WordProg.unpackPairInClean p).eval
      (((List.ofFn fun k : Fin (min ((PolyBound.mk 2 1).eval (x.length + w.length))
        (2 * x.length + (1 + w.length))) => bitP.eval x w (k.val :: env)).drop 0).take
        (List.ofFn fun k : Fin (min ((PolyBound.mk 2 1).eval (x.length + w.length))
        (2 * x.length + (1 + w.length))) => bitP.eval x w (k.val :: env)).length)
      ((x.drop 0).take 0) [] = p.eval0 (List.replicate x.length true) w
  rw [hbuilt, List.drop_zero, List.drop_zero, List.take_length, List.take_zero]
  exact WordProg.eval_unpackPairInClean p (List.replicate x.length true) w [] []

/-- `DLOGTIME`-uniform exponential-size depth-`d` threshold circuit family (`exp-TC_d^0`).
Layer `ℓ` has `2^{width ℓ n}` gates indexed by `(width ℓ n)`-bit words; all direct-connection,
leaf-literal, threshold-bit, and gate-negation predicates are decided by `WordProg`s in
`DTIME(poly(n)) = DLOGTIME(2^{poly(n)})` on unary length `1^n` and gate indices. -/
structure UniformExpTC0 (d : Nat) where
  -- Bit-width `width ℓ n` of gate indices at layer `ℓ` (`2^{width ℓ n}` gates).
  width : Fin (d + 1) → PolyBound
  -- Leaf type on `(1^n, g)`: `false` = constant leaf, `true` = input literal.
  leafKind : WordProg
  -- Leaf polarity/value on `(1^n, g)`: constant bit or input-negation flag.
  leafVal : WordProg
  -- Unary index bit on `(1^n, g ++ 1^k)` (`k < n`): `firstFalseIdx` gives input bit index.
  leafIdxBit : WordProg
  -- Direct connection predicate on `(1^n, g ++ h)` from layer `ℓ` gate `h` to layer `ℓ + 1` gate `g`.
  edge : Fin d → WordProg
  -- MSB-first threshold bit `k < width ℓ n + 1` on `(1^n, g ++ 1^k)`.
  threshBit : Fin d → WordProg
  -- Output-negation predicate on `(1^n, g)` at layer `ℓ + 1`.
  gateNeg : Fin d → WordProg

/-- Honest leaf literal computed by `C : UniformExpTC0 d` at length `n` and leaf index `g`
(depends ONLY on `n` and `g`, with zero access to input `x`). -/
def UniformExpTC0.leafLit {d : Nat} (C : UniformExpTC0 d) (n : Nat) (g : Word) : LeafLit :=
  let ones := List.replicate n true
  if C.leafKind.eval0 ones g then
    let idx := firstFalseIdx (List.ofFn fun k : Fin n =>
      C.leafIdxBit.eval0 ones (g ++ List.replicate k.val true))
    if C.leafVal.eval0 ones g then .negInput idx else .input idx
  else
    .const (C.leafVal.eval0 ones g)

/-- Integer threshold at layer `ℓ + 1` gate `g` of `C : UniformExpTC0 d` on length `n`. -/
def UniformExpTC0.thresh {d : Nat} (C : UniformExpTC0 d) (ℓ : Fin d) (n : Nat) (g : Word) : Nat :=
  let ones := List.replicate n true
  let W := (C.width ℓ.castSucc).eval n
  natOfBitsMSB (List.ofFn fun k : Fin (W + 1) =>
    (C.threshBit ℓ).eval0 ones (g ++ List.replicate k.val true))

/-- Layer-by-layer Boolean evaluator for `C : UniformExpTC0 d` on input word `x`. -/
def UniformExpTC0.evalLayer {d : Nat} (C : UniformExpTC0 d) (x : Word) :
    ∀ (k : Nat) (hk : k ≤ d), Fin (2 ^ (C.width ⟨k, Nat.lt_succ_of_le hk⟩).eval x.length) → Bool
  | 0, _, g =>
      (C.leafLit x.length (bitsOfFin ((C.width ⟨0, Nat.zero_lt_succ d⟩).eval x.length) g)).eval x
  | k + 1, hk, g =>
      let ℓ : Fin d := ⟨k, hk⟩
      let ones := List.replicate x.length true
      let gBits := bitsOfFin ((C.width ℓ.succ).eval x.length) g
      let prev := C.evalLayer x k (Nat.le_of_succ_le hk)
      let cnt := (Finset.univ.filter fun h : Fin (2 ^ (C.width ℓ.castSucc).eval x.length) =>
        let hBits := bitsOfFin ((C.width ℓ.castSucc).eval x.length) h
        ((C.edge ℓ).eval0 ones (gBits ++ hBits) && prev h) = true).card
      Bool.xor ((C.gateNeg ℓ).eval0 ones gBits) (decide (C.thresh ℓ x.length gBits ≤ cnt))

/-- Circuit output of `C : UniformExpTC0 d` on input `x` (gate `0` at layer `d`). -/
def UniformExpTC0.eval {d : Nat} (C : UniformExpTC0 d) (x : Word) : Bool :=
  C.evalLayer x d (le_refl d) ⟨0, Nat.two_pow_pos _⟩

/-- Language decided by a `DLOGTIME`-uniform depth-`d` exponential-size threshold circuit. -/
def InUniformExpTC0 (d : Nat) (L : Lang) : Prop :=
  ∃ C : UniformExpTC0 d, ∀ x : Word, C.eval x = L x

/-- Language in `DLOGTIME`-uniform `exp-TC^0` (some constant depth `d`). -/
def InUniformExpTC0Any (L : Lang) : Prop :=
  ∃ d : Nat, InUniformExpTC0 d L

/-- Language decided by a `DLOGTIME`-uniform depth-`d` linear-exponent (`2^{O(n)}`) threshold
circuit (`width ℓ` has degree `≤ 1` at every layer). -/
def InLinExpTC0 (d : Nat) (L : Lang) : Prop :=
  ∃ C : UniformExpTC0 d, (∀ ℓ, (C.width ℓ).deg ≤ 1) ∧ (∀ x : Word, C.eval x = L x)

/-- `DLOGTIME`-uniform polynomial-size depth-`d` threshold circuit (`TC_d^0`): gate addresses
have `c_ℓ * (Nat.log 2 n + 1)` bits (so size `2^{O(log n)} = poly(n)`), and all direct-connection
predicates run in `WordProg` time `poly(log n)` on binary input length `bitsOfNat n`. -/
structure UniformTC0 (d : Nat) where
  -- Multiplier `c_ℓ`: layer `ℓ` has `2^{widthMul ℓ * (Nat.log 2 n + 1)}` gates (`≤ (2n+2)^{c_ℓ}`).
  widthMul : Fin (d + 1) → Nat
  -- Leaf type on `(bitsOfNat n, g)`: `false` = constant, `true` = input literal.
  leafKind : WordProg
  -- Leaf polarity/value on `(bitsOfNat n, g)`.
  leafVal : WordProg
  -- LSB-first input-index bit `k < Nat.log 2 n + 1` on `(bitsOfNat n, g ++ 1^k)`.
  leafIdxBit : WordProg
  -- Direct connection predicate on `(bitsOfNat n, g ++ h)`.
  edge : Fin d → WordProg
  -- MSB-first threshold bit `k < width ℓ n + 1` on `(bitsOfNat n, g ++ 1^k)`.
  threshBit : Fin d → WordProg
  -- Output-negation predicate on `(bitsOfNat n, g)`.
  gateNeg : Fin d → WordProg

/-- Bit-width of layer `ℓ` gate addresses in `UniformTC0 d` at input length `n`. -/
def UniformTC0.layerBits {d : Nat} (C : UniformTC0 d) (ℓ : Fin (d + 1)) (n : Nat) : Nat :=
  C.widthMul ℓ * (Nat.log 2 n + 1)

/-- Honest leaf literal of `C : UniformTC0 d` at input length `n` and leaf index `g`. -/
def UniformTC0.leafLit {d : Nat} (C : UniformTC0 d) (n : Nat) (g : Word) : LeafLit :=
  let bn := bitsOfNat n
  if C.leafKind.eval0 bn g then
    let idx := natOfBits (List.ofFn fun k : Fin (Nat.log 2 n + 1) =>
      C.leafIdxBit.eval0 bn (g ++ List.replicate k.val true))
    if C.leafVal.eval0 bn g then .negInput idx else .input idx
  else
    .const (C.leafVal.eval0 bn g)

/-- Integer threshold at layer `ℓ + 1` gate `g` of `C : UniformTC0 d` at input length `n`. -/
def UniformTC0.thresh {d : Nat} (C : UniformTC0 d) (ℓ : Fin d) (n : Nat) (g : Word) : Nat :=
  let bn := bitsOfNat n
  let W := C.layerBits ℓ.castSucc n
  natOfBitsMSB (List.ofFn fun k : Fin (W + 1) =>
    (C.threshBit ℓ).eval0 bn (g ++ List.replicate k.val true))

/-- Layer-by-layer Boolean evaluator for `C : UniformTC0 d` on input word `x`. -/
def UniformTC0.evalLayer {d : Nat} (C : UniformTC0 d) (x : Word) :
    ∀ (k : Nat) (hk : k ≤ d), Fin (2 ^ C.layerBits ⟨k, Nat.lt_succ_of_le hk⟩ x.length) → Bool
  | 0, _, g =>
      (C.leafLit x.length (bitsOfFin (C.layerBits ⟨0, Nat.zero_lt_succ d⟩ x.length) g)).eval x
  | k + 1, hk, g =>
      let ℓ : Fin d := ⟨k, hk⟩
      let bn := bitsOfNat x.length
      let gBits := bitsOfFin (C.layerBits ℓ.succ x.length) g
      let prev := C.evalLayer x k (Nat.le_of_succ_le hk)
      let cnt := (Finset.univ.filter fun h : Fin (2 ^ C.layerBits ℓ.castSucc x.length) =>
        let hBits := bitsOfFin (C.layerBits ℓ.castSucc x.length) h
        ((C.edge ℓ).eval0 bn (gBits ++ hBits) && prev h) = true).card
      Bool.xor ((C.gateNeg ℓ).eval0 bn gBits) (decide (C.thresh ℓ x.length gBits ≤ cnt))

/-- Circuit output of `C : UniformTC0 d` on input `x` (gate `0` at layer `d`). -/
def UniformTC0.eval {d : Nat} (C : UniformTC0 d) (x : Word) : Bool :=
  C.evalLayer x d (le_refl d) ⟨0, Nat.two_pow_pos _⟩

/-- Language decided by `DLOGTIME`-uniform depth-`d` polynomial-size threshold circuits. -/
def InUniformTC0 (d : Nat) (L : Lang) : Prop :=
  ∃ C : UniformTC0 d, ∀ x : Word, C.eval x = L x

/-- Language in `DLOGTIME`-uniform `TC^0` (some constant depth `d`). -/
def InUniformTC0Any (L : Lang) : Prop :=
  ∃ d : Nat, InUniformTC0 d L

/-- Language decided by non-uniform exponential-size (`2^{poly(n)}`) depth-`d` threshold circuits. -/
def InNonUniformExpTC0 (d : Nat) (L : Lang) : Prop :=
  ∃ (w : PolyBound) (C : (n : Nat) → PolyTC0Circuit d),
    (∀ n ℓ, (C n).size ℓ ≤ 2 ^ w.eval n) ∧
    (∀ x : Word, (C x.length).eval x = L x)

/-- Language in non-uniform `exp-TC^0` (some constant depth `d`). -/
def InNonUniformExpTC0Any (L : Lang) : Prop :=
  ∃ d : Nat, InNonUniformExpTC0 d L

private theorem two_pow_mul_log_le_poly (c n : Nat) :
    2 ^ (c * (Nat.log 2 n + 1)) ≤ (PolyBound.mk (2 ^ c) c).eval n := by
  rw [Nat.mul_comm, Nat.pow_mul]
  have hlog : 2 ^ (Nat.log 2 n + 1) ≤ 2 * (n + 1) := by
    rcases n with _ | n
    · decide
    · have h1 : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      rw [pow_succ]; omega
  calc (2 ^ (Nat.log 2 n + 1)) ^ c ≤ (2 * (n + 1)) ^ c := Nat.pow_le_pow_left hlog c
    _ = 2 ^ c * (n + 1) ^ c := Nat.mul_pow 2 (n + 1) c
    _ = (PolyBound.mk (2 ^ c) c).eval n := rfl

/-- Convert a `UniformTC0 d` circuit at input length `n` into a `PolyTC0Circuit d`. -/
def UniformTC0.toPolyCircuit {d : Nat} (C : UniformTC0 d) (n : Nat) : PolyTC0Circuit d where
  size ℓ := 2 ^ C.layerBits ℓ n
  outPos := Nat.two_pow_pos _
  leaf g := C.leafLit n (bitsOfFin (C.layerBits ⟨0, Nat.zero_lt_succ d⟩ n) g)
  edge ℓ g h :=
    (C.edge ℓ).eval0 (bitsOfNat n)
      (bitsOfFin (C.layerBits ℓ.succ n) g ++ bitsOfFin (C.layerBits ℓ.castSucc n) h)
  thresh ℓ g := C.thresh ℓ n (bitsOfFin (C.layerBits ℓ.succ n) g)
  gateNeg ℓ g := (C.gateNeg ℓ).eval0 (bitsOfNat n) (bitsOfFin (C.layerBits ℓ.succ n) g)

private theorem UniformTC0.evalLayer_toPolyCircuit {d : Nat} (C : UniformTC0 d) (x : Word) :
    ∀ (k : Nat) (hk : k ≤ d) (g : Fin (2 ^ C.layerBits ⟨k, Nat.lt_succ_of_le hk⟩ x.length)),
      (C.toPolyCircuit x.length).evalLayer x k hk g = C.evalLayer x k hk g
  | 0, _, _ => rfl
  | k + 1, hk, g => by
      have hprev : (C.toPolyCircuit x.length).evalLayer x k (Nat.le_of_succ_le hk) =
          C.evalLayer x k (Nat.le_of_succ_le hk) :=
        funext (UniformTC0.evalLayer_toPolyCircuit C x k (Nat.le_of_succ_le hk))
      simp only [PolyTC0Circuit.evalLayer, UniformTC0.evalLayer]
      rw [hprev]
      rfl

/-- Every `DLOGTIME`-uniform `TC_d^0` language lies in non-uniform `TC_d^0`. -/
theorem inUniformTC0_subset_inNonUniformTC0 {d : Nat} {L : Lang} (h : InUniformTC0 d L) :
    InNonUniformTC0 d L := by
  obtain ⟨C, hC⟩ := h
  let cMax : Nat := (Finset.univ.image C.widthMul).sup id
  refine ⟨PolyBound.mk (2 ^ cMax) cMax, fun n => C.toPolyCircuit n, fun n ℓ => ?_, fun x => ?_⟩
  · have hle : C.widthMul ℓ ≤ cMax :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem C.widthMul (Finset.mem_univ ℓ))
    calc (C.toPolyCircuit n).size ℓ = 2 ^ (C.widthMul ℓ * (Nat.log 2 n + 1)) := rfl
      _ ≤ 2 ^ (cMax * (Nat.log 2 n + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hle)
      _ ≤ (PolyBound.mk (2 ^ cMax) cMax).eval n := two_pow_mul_log_le_poly cMax n
  · exact (UniformTC0.evalLayer_toPolyCircuit C x d (le_refl d) ⟨0, Nat.two_pow_pos _⟩).trans
      (hC x)

/-- Convert a `UniformExpTC0 d` circuit at input length `n` into a `PolyTC0Circuit d`. -/
def UniformExpTC0.toPolyCircuit {d : Nat} (C : UniformExpTC0 d) (n : Nat) : PolyTC0Circuit d where
  size ℓ := 2 ^ (C.width ℓ).eval n
  outPos := Nat.two_pow_pos _
  leaf g := C.leafLit n (bitsOfFin ((C.width ⟨0, Nat.zero_lt_succ d⟩).eval n) g)
  edge ℓ g h :=
    (C.edge ℓ).eval0 (List.replicate n true)
      (bitsOfFin ((C.width ℓ.succ).eval n) g ++ bitsOfFin ((C.width ℓ.castSucc).eval n) h)
  thresh ℓ g := C.thresh ℓ n (bitsOfFin ((C.width ℓ.succ).eval n) g)
  gateNeg ℓ g :=
    (C.gateNeg ℓ).eval0 (List.replicate n true) (bitsOfFin ((C.width ℓ.succ).eval n) g)

private theorem UniformExpTC0.evalLayer_toPolyCircuit {d : Nat} (C : UniformExpTC0 d) (x : Word) :
    ∀ (k : Nat) (hk : k ≤ d) (g : Fin (2 ^ (C.width ⟨k, Nat.lt_succ_of_le hk⟩).eval x.length)),
      (C.toPolyCircuit x.length).evalLayer x k hk g = C.evalLayer x k hk g
  | 0, _, _ => rfl
  | k + 1, hk, g => by
      have hprev : (C.toPolyCircuit x.length).evalLayer x k (Nat.le_of_succ_le hk) =
          C.evalLayer x k (Nat.le_of_succ_le hk) :=
        funext (UniformExpTC0.evalLayer_toPolyCircuit C x k (Nat.le_of_succ_le hk))
      simp only [PolyTC0Circuit.evalLayer, UniformExpTC0.evalLayer]
      rw [hprev]
      rfl

/-- Every `DLOGTIME`-uniform `exp-TC_d^0` language lies in non-uniform `exp-TC_d^0`. -/
theorem inUniformExpTC0_subset_inNonUniformExpTC0 {d : Nat} {L : Lang} (h : InUniformExpTC0 d L) :
    InNonUniformExpTC0 d L := by
  obtain ⟨C, hC⟩ := h
  let wMax : PolyBound :=
    { coeff := (Finset.univ.image fun ℓ => (C.width ℓ).coeff).sup id
      deg := (Finset.univ.image fun ℓ => (C.width ℓ).deg).sup id }
  refine ⟨wMax, fun n => C.toPolyCircuit n, fun n ℓ => ?_, fun x => ?_⟩
  · have hc : (C.width ℓ).coeff ≤ wMax.coeff :=
      Finset.le_sup (f := id)
        (Finset.mem_image_of_mem (fun j => (C.width j).coeff) (Finset.mem_univ ℓ))
    have hd : (C.width ℓ).deg ≤ wMax.deg :=
      Finset.le_sup (f := id)
        (Finset.mem_image_of_mem (fun j => (C.width j).deg) (Finset.mem_univ ℓ))
    have hw : (C.width ℓ).eval n ≤ wMax.eval n :=
      Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hd)
    exact Nat.pow_le_pow_right (by decide) hw
  · exact (UniformExpTC0.evalLayer_toPolyCircuit C x d (le_refl d) ⟨0, Nat.two_pow_pos _⟩).trans
      (hC x)

/-- Add one identity-buffer threshold layer on top of a `UniformExpTC0 d` circuit. -/
def UniformExpTC0.addBufferLayer {d : Nat} (C : UniformExpTC0 d) : UniformExpTC0 (d + 1) where
  width ℓ :=
    if h : ℓ.val ≤ d then C.width ⟨ℓ.val, Nat.lt_succ_of_le h⟩ else PolyBound.const 0
  leafKind := C.leafKind
  leafVal := C.leafVal
  leafIdxBit := C.leafIdxBit
  edge ℓ :=
    if h : ℓ.val < d then C.edge ⟨ℓ.val, h⟩
    else WordProg.witAllFalse (C.width ⟨d, Nat.lt_succ_self d⟩) (.const 0)
      (.poly (C.width ⟨d, Nat.lt_succ_self d⟩) .inLen)
  threshBit ℓ :=
    if h : ℓ.val < d then C.threshBit ⟨ℓ.val, h⟩
    else .eq .witLen (.poly (C.width ⟨d, Nat.lt_succ_self d⟩) .inLen)
  gateNeg ℓ :=
    if h : ℓ.val < d then C.gateNeg ⟨ℓ.val, h⟩ else .const false

/-- MSB binary encoding of `1` in `W + 1` bits (all zeros followed by a trailing `true`). -/
theorem natOfBitsMSB_unit_one (W : Nat) :
    natOfBitsMSB (List.ofFn fun k : Fin (W + 1) => decide (k.val = W)) = 1 := by
  have hword : (List.ofFn fun k : Fin (W + 1) => decide (k.val = W)) =
      List.replicate W false ++ [true] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn]
      by_cases h : i < W
      · rw [List.getElem_append_left (by simp [h])]
        simp [show i ≠ W by omega]
      · have heq : i = W := by omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp
  rw [hword, natOfBitsMSB, List.reverse_append, List.reverse_singleton, List.reverse_replicate]
  simp only [List.singleton_append, natOfBits]
  have hzero : natOfBits (List.replicate W false) = 0 := by
    rw [← bitsOfFin_zero W, natOfBits_bitsOfFin]
  rw [hzero]; simp

private theorem bitsOfFin_cast {m₁ m₂ : Nat} (hm : m₁ = m₂) (g : Fin (2 ^ m₁)) :
    bitsOfFin m₂ (Fin.cast (congrArg (fun k => 2 ^ k) hm) g) = bitsOfFin m₁ g := by
  subst hm; rfl

/-- `bitsOfFin` is invariant under `Equiv.cast` along a proof of equal bit-widths. -/
theorem bitsOfFin_equiv_cast_symm {a b : Nat} (h : a = b) (x : Fin (2 ^ b)) :
    bitsOfFin a ((Equiv.cast (congrArg (fun k => Fin (2 ^ k)) h)).symm x) = bitsOfFin b x := by
  subst h; rfl

/-- `UniformExpTC0.addBufferLayer` preserves exact circuit evaluation. -/
theorem UniformExpTC0.eval_addBufferLayer {d : Nat} (C : UniformExpTC0 d) (x : Word) :
    C.addBufferLayer.eval x = C.eval x := by
  have hWidthLe : ∀ (k : Nat) (hk : k ≤ d),
      (C.addBufferLayer.width ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩).eval x.length =
      (C.width ⟨k, Nat.lt_succ_of_le hk⟩).eval x.length := fun k hk => by
    simp [UniformExpTC0.addBufferLayer, hk]
  have hEq : ∀ (k : Nat) (hk : k ≤ d)
      (g : Fin (2 ^ (C.width ⟨k, Nat.lt_succ_of_le hk⟩).eval x.length)),
      C.addBufferLayer.evalLayer x k (Nat.le_succ_of_le hk)
        (Fin.cast (congrArg (fun m => 2 ^ m) (hWidthLe k hk).symm) g) =
        C.evalLayer x k hk g := by
    intro k
    induction k with
    | zero =>
        intro hk g
        dsimp only [UniformExpTC0.evalLayer]
        rw [bitsOfFin_cast (hWidthLe 0 hk).symm g]
        rfl
    | succ k ih =>
        intro hk g
        have hklt : k < d := hk
        have hkle : k ≤ d := Nat.le_of_succ_le hk
        dsimp only [UniformExpTC0.evalLayer]
        have hCastG : bitsOfFin ((C.addBufferLayer.width
            (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).succ).eval x.length)
            (Fin.cast (congrArg (fun m => 2 ^ m) (hWidthLe (k + 1) hk).symm) g) =
            bitsOfFin ((C.width ⟨k + 1, Nat.lt_succ_of_le hk⟩).eval x.length) g :=
          bitsOfFin_cast (hWidthLe (k + 1) hk).symm g
        have hGateNeg : C.addBufferLayer.gateNeg ⟨k, Nat.lt_succ_of_lt hklt⟩ = C.gateNeg ⟨k, hklt⟩ := by
          simp [UniformExpTC0.addBufferLayer, hklt]
        have hEdge : C.addBufferLayer.edge ⟨k, Nat.lt_succ_of_lt hklt⟩ = C.edge ⟨k, hklt⟩ := by
          simp [UniformExpTC0.addBufferLayer, hklt]
        have hThreshEq : C.addBufferLayer.thresh ⟨k, Nat.lt_succ_of_lt hklt⟩ x.length
            (bitsOfFin ((C.width ⟨k + 1, Nat.lt_succ_of_le hk⟩).eval x.length) g) =
            C.thresh ⟨k, hklt⟩ x.length
            (bitsOfFin ((C.width ⟨k + 1, Nat.lt_succ_of_le hk⟩).eval x.length) g) := by
          unfold UniformExpTC0.thresh
          dsimp only
          have htb : C.addBufferLayer.threshBit ⟨k, Nat.lt_succ_of_lt hklt⟩ = C.threshBit ⟨k, hklt⟩ := by
            simp [UniformExpTC0.addBufferLayer, hklt]
          rw [htb]
          congr 1
          apply List.ext_getElem
          · simp only [List.length_ofFn]
            exact congrArg (· + 1) (hWidthLe k hkle)
          · intro i _ _; simp only [List.getElem_ofFn]
        have hCntEq : (Finset.univ.filter fun h : Fin (2 ^ (C.addBufferLayer.width
              (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).castSucc).eval x.length) =>
            ((C.addBufferLayer.edge ⟨k, Nat.lt_succ_of_lt hklt⟩).eval0 (List.replicate x.length true)
              (bitsOfFin ((C.width ⟨k + 1, Nat.lt_succ_of_le hk⟩).eval x.length) g ++ bitsOfFin _ h) &&
              C.addBufferLayer.evalLayer x k (Nat.le_succ_of_le hkle) h) = true).card =
            (Finset.univ.filter fun h : Fin (2 ^ (C.width (⟨k, hklt⟩ : Fin d).castSucc).eval x.length) =>
            ((C.edge ⟨k, hklt⟩).eval0 (List.replicate x.length true)
              (bitsOfFin ((C.width ⟨k + 1, Nat.lt_succ_of_le hk⟩).eval x.length) g ++ bitsOfFin _ h) &&
              C.evalLayer x k hkle h) = true).card := by
          have hw : (C.addBufferLayer.width (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).castSucc).eval x.length =
              (C.width (⟨k, hklt⟩ : Fin d).castSucc).eval x.length := hWidthLe k hkle
          refine Finset.card_bij
            (fun h _ => Fin.cast (congrArg (fun m => 2 ^ m) hw) h)
            (fun h hh => ?_)
            (fun h₁ _ h₂ _ he => by ext; simpa using congrArg Fin.val he)
            (fun u hu => ⟨Fin.cast (congrArg (fun m => 2 ^ m) hw.symm) u, ?_, by ext; simp⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
            have hbits : bitsOfFin ((C.addBufferLayer.width
                (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).castSucc).eval x.length) h =
                bitsOfFin ((C.width (⟨k, hklt⟩ : Fin d).castSucc).eval x.length)
                  (Fin.cast (congrArg (fun m => 2 ^ m) hw) h) :=
              (bitsOfFin_cast hw h).symm
            have hlay : C.addBufferLayer.evalLayer x k (Nat.le_succ_of_le hkle) h =
                C.evalLayer x k hkle (Fin.cast (congrArg (fun m => 2 ^ m) hw) h) := by
              have h1 := ih hkle (Fin.cast (congrArg (fun m => 2 ^ m) hw) h)
              have hcc : Fin.cast (congrArg (fun m => 2 ^ m) (hWidthLe k hkle).symm)
                  (Fin.cast (congrArg (fun m => 2 ^ m) hw) h) = h := by ext; simp
              rwa [hcc] at h1
            rwa [hEdge, hbits, hlay] at hh
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hbits : bitsOfFin ((C.addBufferLayer.width
                (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).castSucc).eval x.length)
                (Fin.cast (congrArg (fun m => 2 ^ m) hw.symm) u) =
                bitsOfFin ((C.width (⟨k, hklt⟩ : Fin d).castSucc).eval x.length) u :=
              bitsOfFin_cast hw.symm u
            have hlay : C.addBufferLayer.evalLayer x k (Nat.le_succ_of_le hkle)
                (Fin.cast (congrArg (fun m => 2 ^ m) hw.symm) u) =
                C.evalLayer x k hkle u := ih hkle u
            rw [hEdge, hbits, hlay]
            exact hu
        change Bool.xor
            ((C.addBufferLayer.gateNeg ⟨k, Nat.lt_succ_of_lt hklt⟩).eval0
              (List.replicate x.length true)
              (bitsOfFin ((C.addBufferLayer.width
                (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).succ).eval x.length)
                (Fin.cast (congrArg (fun m => 2 ^ m) (hWidthLe (k + 1) hk).symm) g)))
            (decide (C.addBufferLayer.thresh ⟨k, Nat.lt_succ_of_lt hklt⟩ x.length
              (bitsOfFin ((C.addBufferLayer.width
                (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).succ).eval x.length)
                (Fin.cast (congrArg (fun m => 2 ^ m) (hWidthLe (k + 1) hk).symm) g)) ≤
              (Finset.univ.filter fun h : Fin (2 ^ (C.addBufferLayer.width
                (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).castSucc).eval x.length) =>
                ((C.addBufferLayer.edge ⟨k, Nat.lt_succ_of_lt hklt⟩).eval0
                  (List.replicate x.length true)
                  (bitsOfFin ((C.addBufferLayer.width
                    (⟨k, Nat.lt_succ_of_lt hklt⟩ : Fin (d + 1)).succ).eval x.length)
                    (Fin.cast (congrArg (fun m => 2 ^ m) (hWidthLe (k + 1) hk).symm) g) ++
                    bitsOfFin _ h) &&
                  C.addBufferLayer.evalLayer x k (Nat.le_succ_of_le hkle) h) = true).card)) = _
        rw [hCastG, hGateNeg, hThreshEq, hCntEq]
        rfl
  unfold UniformExpTC0.eval
  dsimp only [UniformExpTC0.evalLayer]
  set W := (C.width ⟨d, Nat.lt_succ_self d⟩).eval x.length
  have hwd : (C.addBufferLayer.width ⟨d, Nat.lt_succ_of_le (Nat.le_succ d)⟩).eval x.length = W :=
    hWidthLe d (le_refl d)
  have hwd1 : (C.addBufferLayer.width ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).eval x.length = 0 := by
    simp [UniformExpTC0.addBufferLayer]
  have hgn : C.addBufferLayer.gateNeg ⟨d, Nat.lt_succ_self d⟩ = .const false := by
    simp [UniformExpTC0.addBufferLayer]
  have hedge : C.addBufferLayer.edge ⟨d, Nat.lt_succ_self d⟩ =
      WordProg.witAllFalse (C.width ⟨d, Nat.lt_succ_self d⟩) (.const 0)
        (.poly (C.width ⟨d, Nat.lt_succ_self d⟩) .inLen) := by
    simp [UniformExpTC0.addBufferLayer]
  have htb : C.addBufferLayer.threshBit ⟨d, Nat.lt_succ_self d⟩ =
      .eq .witLen (.poly (C.width ⟨d, Nat.lt_succ_self d⟩) .inLen) := by
    simp [UniformExpTC0.addBufferLayer]
  have hbitsTop : bitsOfFin ((C.addBufferLayer.width ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).eval x.length)
      ⟨0, Nat.two_pow_pos _⟩ = [] := by
    apply List.ext_getElem
    · simp [hwd1]
    · intro i hi _; simp [hwd1] at hi
  have hThresh1 : C.addBufferLayer.thresh ⟨d, Nat.lt_succ_self d⟩ x.length [] = 1 := by
    unfold UniformExpTC0.thresh
    dsimp only
    rw [htb]
    have hword : (List.ofFn fun k : Fin ((C.addBufferLayer.width
        (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc).eval x.length + 1) =>
        (WordProg.eq .witLen (.poly (C.width ⟨d, Nat.lt_succ_self d⟩) .inLen)).eval0
          (List.replicate x.length true) ([] ++ List.replicate k.val true)) =
        List.ofFn fun k : Fin (W + 1) => decide (k.val = W) := by
      apply List.ext_getElem
      · simp only [List.length_ofFn]; exact congrArg (· + 1) hwd
      · intro i _ _
        simp only [List.getElem_ofFn, WordProg.eval0, WordProg.eval, NatExpr.eval, List.nil_append,
          List.length_replicate, W]
    rw [hword]
    exact natOfBitsMSB_unit_one W
  have hCard : (Finset.univ.filter fun h : Fin (2 ^ (C.addBufferLayer.width
        (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc).eval x.length) =>
      ((C.addBufferLayer.edge ⟨d, Nat.lt_succ_self d⟩).eval0 (List.replicate x.length true)
        ([] ++ bitsOfFin _ h) &&
        C.addBufferLayer.evalLayer x d (Nat.le_succ d) h) = true).card =
      if C.eval x = true then 1 else 0 := by
    have hwd' : (C.addBufferLayer.width
        (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc).eval x.length = W := hwd
    have hbij : (Finset.univ.filter fun h : Fin (2 ^ (C.addBufferLayer.width
          (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc).eval x.length) =>
        ((C.addBufferLayer.edge ⟨d, Nat.lt_succ_self d⟩).eval0 (List.replicate x.length true)
          ([] ++ bitsOfFin _ h) &&
          C.addBufferLayer.evalLayer x d (Nat.le_succ d) h) = true).card =
        (Finset.univ.filter fun u : Fin (2 ^ W) =>
          u = ⟨0, Nat.two_pow_pos W⟩ ∧ C.eval x = true).card := by
      refine Finset.card_bij
        (fun h _ => Fin.cast (congrArg (fun m => 2 ^ m) hwd') h)
        (fun h hh => ?_)
        (fun h₁ _ h₂ _ he => by ext; simpa using congrArg Fin.val he)
        (fun u hu => ⟨Fin.cast (congrArg (fun m => 2 ^ m) hwd'.symm) u, ?_, by ext; simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append, Bool.and_eq_true]
          at hh ⊢
        have hbits : bitsOfFin ((C.addBufferLayer.width
            (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc).eval x.length) h =
            bitsOfFin W (Fin.cast (congrArg (fun m => 2 ^ m) hwd') h) :=
          (bitsOfFin_cast hwd' h).symm
        rw [hedge, hbits, WordProg.eval0, WordProg.eval_witAllFalse] at hh
        · simp only [NatExpr.eval, List.length_replicate, Nat.zero_add] at hh
          have hu0 : Fin.cast (congrArg (fun m => 2 ^ m) hwd') h = ⟨0, Nat.two_pow_pos W⟩ := by
            have heq : bitsOfFin W (Fin.cast (congrArg (fun m => 2 ^ m) hwd') h) =
                List.replicate W false := by
              apply List.ext_getElem
              · simp
              · intro i hi1 _
                simp only [bitsOfFin_length] at hi1
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem
                    (show i < (bitsOfFin W _).length by simp [hi1])] using hh.1 i hi1
            rw [← bitsOfFin_zero W] at heq
            exact bitsOfFin_inj heq
          have hlay : C.addBufferLayer.evalLayer x d (Nat.le_succ d) h =
              C.evalLayer x d (le_refl d) (Fin.cast (congrArg (fun m => 2 ^ m) hwd') h) := by
            have h1 := hEq d (le_refl d) (Fin.cast (congrArg (fun m => 2 ^ m) hwd') h)
            have hcc : Fin.cast (congrArg (fun m => 2 ^ m) (hWidthLe d (le_refl d)).symm)
                (Fin.cast (congrArg (fun m => 2 ^ m) hwd') h) = h := by ext; simp
            rwa [hcc] at h1
          rw [hlay, hu0] at hh
          exact ⟨hu0, hh.2⟩
        · simp only [NatExpr.eval, List.length_replicate, bitsOfFin_length]
          exact (C.width ⟨d, Nat.lt_succ_self d⟩).eval_mono (Nat.le_add_right _ _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append, Bool.and_eq_true]
          at hu ⊢
        rcases hu with ⟨rfl, hCx⟩
        have hbits : bitsOfFin ((C.addBufferLayer.width
            (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc).eval x.length)
            (Fin.cast (congrArg (fun m => 2 ^ m) hwd'.symm) ⟨0, Nat.two_pow_pos W⟩) =
            bitsOfFin W ⟨0, Nat.two_pow_pos W⟩ :=
          bitsOfFin_cast hwd'.symm ⟨0, Nat.two_pow_pos W⟩
        rw [hedge, hbits, WordProg.eval0, WordProg.eval_witAllFalse]
        · refine ⟨?_, ?_⟩
          · intro i hi
            rw [bitsOfFin_zero W]
            simp only [NatExpr.eval, List.length_replicate, Nat.zero_add] at hi ⊢
            simp [List.getD_eq_getElem?_getD]
          · rw [hEq d (le_refl d) ⟨0, Nat.two_pow_pos W⟩]
            exact hCx
        · simp only [NatExpr.eval, List.length_replicate, bitsOfFin_length]
          exact (C.width ⟨d, Nat.lt_succ_self d⟩).eval_mono (Nat.le_add_right _ _)
    rw [hbij]
    cases hC : C.eval x with
    | true =>
        have hsing : (Finset.univ.filter fun u : Fin (2 ^ W) =>
            u = ⟨0, Nat.two_pow_pos W⟩ ∧ true = true) = {⟨0, Nat.two_pow_pos W⟩} := by
          ext u; simp
        rw [hsing, Finset.card_singleton]; rfl
    | false =>
        have hemp : (Finset.univ.filter fun u : Fin (2 ^ W) =>
            u = ⟨0, Nat.two_pow_pos W⟩ ∧ false = true) = ∅ := by
          ext u; simp
        rw [hemp, Finset.card_empty]; rfl
  change Bool.xor ((C.addBufferLayer.gateNeg ⟨d, Nat.lt_succ_self d⟩).eval0
      (List.replicate x.length true)
      (bitsOfFin ((C.addBufferLayer.width ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).eval x.length)
        ⟨0, Nat.two_pow_pos _⟩))
    (decide (C.addBufferLayer.thresh ⟨d, Nat.lt_succ_self d⟩ x.length
      (bitsOfFin ((C.addBufferLayer.width ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).eval x.length)
        ⟨0, Nat.two_pow_pos _⟩) ≤
      (Finset.univ.filter fun h : Fin (2 ^ (C.addBufferLayer.width
        (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).castSucc).eval x.length) =>
        ((C.addBufferLayer.edge ⟨d, Nat.lt_succ_self d⟩).eval0 (List.replicate x.length true)
          (bitsOfFin ((C.addBufferLayer.width ⟨d + 1, Nat.lt_succ_self (d + 1)⟩).eval x.length)
            ⟨0, Nat.two_pow_pos _⟩ ++ bitsOfFin _ h) &&
          C.addBufferLayer.evalLayer x d (Nat.le_succ d) h) = true).card)) = C.eval x
  rw [hbitsTop, hgn, hThresh1, hCard]
  simp only [WordProg.eval0, WordProg.eval, Bool.false_xor]
  cases C.eval x <;> decide

/-- Depth monotonicity for `InUniformExpTC0`: `d ≤ d' → InUniformExpTC0 d L → InUniformExpTC0 d' L`. -/
theorem inUniformExpTC0_mono {d d' : Nat} (hle : d ≤ d') {L : Lang} (h : InUniformExpTC0 d L) :
    InUniformExpTC0 d' L := by
  induction hle with
  | refl => exact h
  | step _ ih =>
      obtain ⟨C, hC⟩ := ih
      exact ⟨C.addBufferLayer, fun x => by rw [C.eval_addBufferLayer, hC x]⟩

/-! ## Section 2: Exact Equivalence `CH = DLOGTIME-Uniform exp-TC^0` (Allender–Wagner 1993) -/

/-- `PP^O` is closed under XOR with any `P`-computable language `B`. -/
theorem ppWith_xor_inP {O A B : Lang} (hA : InPPWith O A) (hB : InP B) :
    InPPWith O (fun x => Bool.xor (B x) (A x)) := by
  obtain ⟨M, m, hA⟩ := hA
  obtain ⟨pB, hpB⟩ := hB
  let m' : PolyBound := (PolyBound.const 2).add m
  let fin' : WordProg :=
    .letNat (.firstFalseWit (.const 0))
      (.ite (.subSlice (.const 0) .inLen (.const 0) (.const 0) (.withEnv0 pB))
        (.ite (.witBit (.add (.var 0) (.const 1)))
          (.ite (.witBit (.add (.var 0) (.const 2)))
            (WordProg.witAllFalse m (.add (.var 0) (.const 3)) (.poly m .inLen))
            (.const true))
          (.neg (.withEnv0 (WordProg.repackSubWitPair 2 m M.finalize))))
        (.ite (.witBit (.add (.var 0) (.const 1)))
          (.neg (.witBit (.add (.var 0) (.const 2))))
          (.withEnv0 (WordProg.repackSubWitPair 2 m M.finalize))))
  let M' : OracleWordProg :=
    { queryCount := M.queryCount
      queryLen := M.queryLen
      queryInBounds := WordProg.repackSubWitPair 2 m M.queryInBounds
      queryBit := WordProg.repackSubWitPair 2 m M.queryBit
      finalize := fin' }
  refine ⟨M', m', fun x => ?_⟩
  set n := x.length
  set K := m.eval n
  set MM := m'.eval n
  have hMge : 2 + K ≤ MM := by
    have h1 := PolyBound.eval_add_ge (PolyBound.const 2) m n
    simp only [PolyBound.eval_const] at h1
    exact h1
  have hAnsEq : ∀ wFull : Word, 2 + K ≤ wFull.length →
      M'.evalAnswers O x wFull = M.evalAnswers O x ((wFull.drop 2).take K) := by
    intro wFull hw
    have hq : ∀ ans, M'.queryAt x wFull ans = M.queryAt x ((wFull.drop 2).take K) ans := by
      intro ans
      unfold OracleWordProg.queryAt
      have hIB : (fun j => M'.queryInBounds.eval x (pairWord wFull ans) [j]) =
          (fun j => M.queryInBounds.eval x (pairWord ((wFull.drop 2).take K) ans) [j]) := by
        funext j; exact WordProg.eval_repackSubWitPair 2 m M.queryInBounds x wFull ans [j] hw
      have hQB : ∀ j, M'.queryBit.eval x (pairWord wFull ans) [j] =
          M.queryBit.eval x (pairWord ((wFull.drop 2).take K) ans) [j] :=
        fun j => WordProg.eval_repackSubWitPair 2 m M.queryBit x wFull ans [j] hw
      apply List.ext_getElem
      · simp only [List.length_ofFn, M', hIB]
      · intro i _ _; simp only [List.getElem_ofFn, M', hQB]
    unfold OracleWordProg.evalAnswers
    have haux : ∀ j ans, M'.evalAnswersAux O x wFull j ans =
        M.evalAnswersAux O x ((wFull.drop 2).take K) j ans := by
      intro j
      induction j with
      | zero => intro ans; rfl
      | succ j ih => intro ans; simp only [OracleWordProg.evalAnswersAux, hq ans]; exact ih _
    exact haux (M.queryCount.eval n) []
  have hEval : ∀ (wFull : Word), wFull.length = MM →
      M'.evalOracle O x wFull =
        if B x then
          match wFull.take 2 with
          | [true, true] => decide ((wFull.drop 2).take K = List.replicate K false)
          | [true, false] => true
          | _ => !M.evalOracle O x ((wFull.drop 2).take K)
        else
          match wFull.take 2 with
          | [true, true] => false
          | [true, false] => true
          | _ => M.evalOracle O x ((wFull.drop 2).take K) := by
    intro wFull hwLen
    have hw : 2 + K ≤ wFull.length := by omega
    unfold OracleWordProg.evalOracle
    rw [hAnsEq wFull hw]
    set ans := M.evalAnswers O x ((wFull.drop 2).take K)
    change fin'.eval x (pairWord wFull ans) [] = _
    simp only [fin', WordProg.eval, NatExpr.eval, List.drop_zero, List.take_length, List.take_zero,
      firstFalseIdx_pairWord, List.getD_cons_zero]
    have hpBx : pB.eval x [] [] = B x := hpB x
    rw [hpBx]
    have hbit0 : (pairWord wFull ans).getD (wFull.length + 1) false = wFull.getD 0 false := by
      rw [getD_pairWord]
      have h1 : ¬(wFull.length + 1 < wFull.length) := by omega
      have h3 : wFull.length + 1 < 2 * wFull.length + 1 := by omega
      simp [h1, h3]
    have hbit1 : (pairWord wFull ans).getD (wFull.length + 2) false = wFull.getD 1 false := by
      rw [getD_pairWord]
      have h1 : ¬(wFull.length + 2 < wFull.length) := by omega
      have h2 : wFull.length + 2 ≠ wFull.length := by omega
      have h3 : wFull.length + 2 < 2 * wFull.length + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]; congr 1; omega
    have htake2 : wFull.take 2 = [wFull.getD 0 false, wFull.getD 1 false] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 _
        have hi2 : i < 2 := (by simpa using hi1 : i < 2 ∧ i < wFull.length).1
        rcases i with _ | _ | i
        · simp [List.getD_eq_getElem?_getD, show 0 < wFull.length by omega]
        · simp [List.getD_eq_getElem?_getD, show 1 < wFull.length by omega]
        · omega
    rw [hbit0, hbit1, htake2]
    cases hBx : B x with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hb0 : wFull.getD 0 false with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact WordProg.eval_repackSubWitPair 2 m M.finalize x wFull ans [] hw
        | true =>
            cases hb1 : wFull.getD 1 false <;> simp
    | true =>
        simp only [↓reduceIte]
        cases hb0 : wFull.getD 0 false with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [WordProg.eval_repackSubWitPair 2 m M.finalize x wFull ans [] hw]
        | true =>
            cases hb1 : wFull.getD 1 false with
            | false => simp
            | true =>
                simp only [↓reduceIte]
                rw [Bool.eq_iff_iff, WordProg.eval_witAllFalse]
                · simp only [NatExpr.eval, List.getD_cons_zero, decide_eq_true_eq]
                  constructor
                  · intro hall
                    apply List.ext_getElem
                    · simp; omega
                    · intro i _ hi2
                      simp only [List.length_replicate] at hi2
                      have h1 := hall i hi2
                      rw [getD_pairWord] at h1
                      have ha1 : ¬(wFull.length + 3 + i < wFull.length) := by omega
                      have ha2 : wFull.length + 3 + i ≠ wFull.length := by omega
                      have ha3 : wFull.length + 3 + i < 2 * wFull.length + 1 := by omega
                      simp only [ha1, ha2, ha3, ↓reduceIte] at h1
                      have hidx : wFull.length + 3 + i - (wFull.length + 1) = 2 + i := by omega
                      rw [hidx] at h1
                      simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
                      simpa [List.getD_eq_getElem?_getD, show 2 + i < wFull.length by omega] using h1
                  · intro heq i hiK
                    have hiK' : i < K := hiK
                    rw [getD_pairWord]
                    have ha1 : ¬(wFull.length + 3 + i < wFull.length) := by omega
                    have ha2 : wFull.length + 3 + i ≠ wFull.length := by omega
                    have ha3 : wFull.length + 3 + i < 2 * wFull.length + 1 := by omega
                    simp only [ha1, ha2, ha3, ↓reduceIte]
                    have hidx : wFull.length + 3 + i - (wFull.length + 1) = 2 + i := by omega
                    rw [hidx]
                    have hget := congrArg (fun l => l.getD i false) heq
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hiK', ↓reduceIte,
                      List.getElem?_drop, List.getElem?_replicate] at hget
                    simpa [List.getD_eq_getElem?_getD] using hget
                · simp only [NatExpr.eval]
                  exact m.eval_mono (Nat.le_add_right _ _)
  set P : Word → Word → Bool := fun s u =>
    if B x then
      match s with
      | [true, true] => decide (u = List.replicate K false)
      | [true, false] => true
      | _ => !M.evalOracle O x u
    else
      match s with
      | [true, true] => false
      | [true, false] => true
      | _ => M.evalOracle O x u
  have hcard : accCountOracle M' O m' x =
      (∑ s : Fin (2 ^ 2), ∑ u : Fin (2 ^ K),
        if P (bitsOfFin 2 s) (bitsOfFin K u) = true then 1 else 0) * 2 ^ (MM - (2 + K)) := by
    unfold accCountOracle
    have hcongr : (Finset.univ.filter fun w : Fin (2 ^ MM) =>
        M'.evalOracle O x (bitsOfFin MM w) = true) =
        (Finset.univ.filter fun w : Fin (2 ^ MM) =>
          P ((bitsOfFin MM w).take 2) (((bitsOfFin MM w).drop 2).take K) = true) := by
      refine Finset.filter_congr fun w _ => ?_
      rw [hEval (bitsOfFin MM w) (bitsOfFin_length MM w)]
      rfl
    rw [hcongr]
    exact card_filter_split_pad hMge P
  have hMM : 2 ^ MM = (4 * 2 ^ K) * 2 ^ (MM - (2 + K)) := by
    have hsplit : MM = 2 + K + (MM - (2 + K)) := by omega
    conv_lhs => rw [hsplit, pow_add, pow_add]
    ring
  have hpadPos : 0 < 2 ^ (MM - (2 + K)) := Nat.two_pow_pos _
  have hle : accCountOracle M O m x ≤ 2 ^ K := by
    unfold accCountOracle
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ K))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ K := by simp
  have hbits0 : bitsOfFin 2 ⟨0, by decide⟩ = [false, false] := by decide
  have hbits1 : bitsOfFin 2 ⟨1, by decide⟩ = [true, false] := by decide
  have hbits2 : bitsOfFin 2 ⟨2, by decide⟩ = [false, true] := by decide
  have hbits3 : bitsOfFin 2 ⟨3, by decide⟩ = [true, true] := by decide
  have huniv : (Finset.univ : Finset (Fin (2 ^ 2))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have hAx : A x = true ↔ 2 ^ K < 2 * accCountOracle M O m x := hA x
  rw [hcard, hMM]
  have hmulIff : (4 * 2 ^ K) * 2 ^ (MM - (2 + K)) <
      2 * ((∑ s : Fin (2 ^ 2), ∑ u : Fin (2 ^ K),
        if P (bitsOfFin 2 s) (bitsOfFin K u) = true then 1 else 0) * 2 ^ (MM - (2 + K))) ↔
      4 * 2 ^ K < 2 * (∑ s : Fin (2 ^ 2), ∑ u : Fin (2 ^ K),
        if P (bitsOfFin 2 s) (bitsOfFin K u) = true then 1 else 0) := by
    have heq : 2 * ((∑ s : Fin (2 ^ 2), ∑ u : Fin (2 ^ K),
        if P (bitsOfFin 2 s) (bitsOfFin K u) = true then 1 else 0) * 2 ^ (MM - (2 + K))) =
        (2 * (∑ s : Fin (2 ^ 2), ∑ u : Fin (2 ^ K),
        if P (bitsOfFin 2 s) (bitsOfFin K u) = true then 1 else 0)) * 2 ^ (MM - (2 + K)) := by ring
    rw [heq]; exact Nat.mul_lt_mul_right hpadPos
  rw [hmulIff, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (⟨0, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨1, by decide⟩ by decide,
    show (⟨0, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨2, by decide⟩ by decide,
    show (⟨0, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨3, by decide⟩ by decide,
    show (⟨1, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨2, by decide⟩ by decide,
    show (⟨1, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨3, by decide⟩ by decide,
    show (⟨2, by decide⟩ : Fin (2 ^ 2)) ≠ ⟨3, by decide⟩ by decide,
    or_self, not_false_eq_true, hbits0, hbits1, hbits2, hbits3]
  cases hBx : B x with
  | false =>
      simp only [Bool.false_xor, P, hBx, Bool.false_eq_true, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.card_filter]
      have hc : (Finset.univ.filter fun u : Fin (2 ^ K) =>
          M.evalOracle O x (bitsOfFin K u) = true).card = accCountOracle M O m x := rfl
      rw [hc, hAx]; omega
  | true =>
      have hnegCount : (∑ u : Fin (2 ^ K),
          if (!M.evalOracle O x (bitsOfFin K u)) = true then 1 else 0) =
          2 ^ K - accCountOracle M O m x := by
        rw [← Finset.card_filter]
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 ^ K))))
          (p := fun u => M.evalOracle O x (bitsOfFin K u) = true)
        rw [Finset.card_univ, Fintype.card_fin] at hcomp
        have hcongr : (Finset.univ.filter fun u : Fin (2 ^ K) =>
            (!M.evalOracle O x (bitsOfFin K u)) = true) =
            (Finset.univ.filter fun u : Fin (2 ^ K) =>
              ¬M.evalOracle O x (bitsOfFin K u) = true) := by
          refine Finset.filter_congr fun u _ => ?_
          cases M.evalOracle O x (bitsOfFin K u) <;> simp
        rw [hcongr]
        have hc : (Finset.univ.filter fun u : Fin (2 ^ K) =>
            M.evalOracle O x (bitsOfFin K u) = true).card = accCountOracle M O m x := rfl
        omega
      have hzeroCount : (∑ u : Fin (2 ^ K),
          if decide (bitsOfFin K u = List.replicate K false) = true then 1 else 0) = 1 := by
        rw [← Finset.card_filter]
        have hsing : (Finset.univ.filter fun u : Fin (2 ^ K) =>
            decide (bitsOfFin K u = List.replicate K false) = true) =
            {⟨0, Nat.two_pow_pos K⟩} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_singleton]
          constructor
          · intro hu; rw [← bitsOfFin_zero K] at hu; exact bitsOfFin_inj hu
          · intro hu; subst hu; exact bitsOfFin_zero K
        rw [hsing, Finset.card_singleton]
      simp only [Bool.true_xor, P, hBx, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, hnegCount, hzeroCount]
      have hnot : (!A x) = true ↔ ¬(A x = true) := by cases A x <;> simp
      rw [hnot, hAx]; omega

/-- Pure `min a b` expression in `NatExpr` via truncated subtraction `a - (a - b)`. -/
def NatExpr.minExpr (a b : NatExpr) : NatExpr := .sub a (.sub a b)

/-- Exact evaluation of `NatExpr.minExpr`. -/
@[simp] theorem NatExpr.eval_minExpr (a b : NatExpr) (x w : Word) (env : List Nat) :
    (NatExpr.minExpr a b).eval x w env = min (a.eval x w env) (b.eval x w env) := by
  simp only [NatExpr.minExpr, NatExpr.eval]
  omega

/-- Precompose a `WordProg` `p` with a `WordTrans` `f` on input `x` while preserving witness `w`
and environment `env`. -/
def WordProg.precompTransKeepWit (f : WordTrans) (p : WordProg) : WordProg :=
  let lenE := NatExpr.minExpr (.poly f.outBound .inLen) f.outLenExpr
  .buildWit ((PolyBound.mk 2 1).add (f.outBound.mul (PolyBound.const 2)))
    (.add (.mul (.const 2) lenE) (.add (.const 1) .witLen))
    (.letNat lenE
      (.ite (.neg (.le (.var 0) (.var 1)))
        (.const true)
        (.ite (.eq (.var 1) (.var 0))
          (.const false)
          (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)))
            (.subSlice (.const 0) .inLen (.const 0) (.const 0)
              (.withEnv1 (.sub (.var 1) (.add (.var 0) (.const 1))) f.outBit))
            (.witBit (.sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1))))))))
    (.swapWords (.unpackPairInClean p))

/-- Exact semantics of `WordProg.precompTransKeepWit` whenever `f.outLenExpr` depends only on `x`. -/
theorem WordProg.eval_precompTransKeepWit (f : WordTrans)
    (hfLen : ∀ x w env, f.outLenExpr.eval x w env = f.outLenExpr.eval x [] [])
    (p : WordProg) (x w : Word) (env : List Nat) :
    (WordProg.precompTransKeepWit f p).eval x w env = p.eval (f.eval x) w env := by
  set L := (f.eval x).length
  have hLdef : L = min (f.outBound.eval x.length) (f.outLenExpr.eval x [] []) := by
    simp [L, WordTrans.eval]
  set lenE := NatExpr.minExpr (.poly f.outBound .inLen) f.outLenExpr
  set bitP : WordProg :=
    .letNat lenE
      (.ite (.neg (.le (.var 0) (.var 1)))
        (.const true)
        (.ite (.eq (.var 1) (.var 0))
          (.const false)
          (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)))
            (.subSlice (.const 0) .inLen (.const 0) (.const 0)
              (.withEnv1 (.sub (.var 1) (.add (.var 0) (.const 1))) f.outBit))
            (.witBit (.sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1)))))))
  have hlenEq : min (((PolyBound.mk 2 1).add (f.outBound.mul (PolyBound.const 2))).eval
        (x.length + w.length))
      (2 * lenE.eval x w env + (1 + w.length)) = 2 * L + (1 + w.length) := by
    have hE : lenE.eval x w env = L := by
      simp only [lenE, NatExpr.eval_minExpr, NatExpr.eval, hfLen, hLdef]
    rw [hE]
    have hadd := PolyBound.eval_add_ge (PolyBound.mk 2 1) (f.outBound.mul (PolyBound.const 2))
      (x.length + w.length)
    have hmul := PolyBound.eval_mul_eq f.outBound (PolyBound.const 2) (x.length + w.length)
    have hmono := f.outBound.eval_mono (Nat.le_add_right x.length w.length)
    have h21 : (PolyBound.mk 2 1).eval (x.length + w.length) =
        2 * (x.length + w.length + 1) := by simp [PolyBound.eval]
    have hLle : L ≤ f.outBound.eval x.length := f.eval_length_le x
    simp only [PolyBound.eval_const] at hadd hmul
    omega
  have hbuilt : (List.ofFn fun k : Fin (min
      (((PolyBound.mk 2 1).add (f.outBound.mul (PolyBound.const 2))).eval (x.length + w.length))
      (2 * lenE.eval x w env + (1 + w.length))) => bitP.eval x w (k.val :: env)) =
      pairWord (f.eval x) w := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlenEq, pairWord_length]; omega
    · intro k _ hk2
      rw [List.getElem_ofFn]
      have hk_get : (pairWord (f.eval x) w)[k]'hk2 = (pairWord (f.eval x) w).getD k false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [hk_get, getD_pairWord]
      have hE : lenE.eval x w (k :: env) = L := by
        simp only [lenE, NatExpr.eval_minExpr, NatExpr.eval, hfLen, hLdef]
      simp only [bitP, WordProg.eval, NatExpr.eval, hE, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_zero, List.take_length, List.take_zero]
      by_cases h1 : k < L
      · have h1' : ¬(L ≤ k) := by omega
        simp [h1, h1', L]
      · have h1' : L ≤ k := by omega
        simp only [h1, h1', L, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
        by_cases h2 : k = (f.eval x).length
        · simp [h2]
        · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
          by_cases h3 : k < 2 * (f.eval x).length + 1
          · have h3' : ¬(2 * (f.eval x).length + 1 ≤ k) := by omega
            simp only [h3, h3', ↓reduceIte, decide_false, Bool.not_false]
            have hidx : k - ((f.eval x).length + 1) < (f.eval x).length := by omega
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hidx, Option.getD_some]
            simp [WordTrans.eval]
          · have h3' : 2 * (f.eval x).length + 1 ≤ k := by omega
            simp only [h3, h3', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
  change (WordProg.unpackPairInClean p).eval (List.ofFn fun k : Fin (min
      (((PolyBound.mk 2 1).add (f.outBound.mul (PolyBound.const 2))).eval (x.length + w.length))
      (2 * lenE.eval x w env + (1 + w.length))) => bitP.eval x w (k.val :: env)) x env =
    p.eval (f.eval x) w env
  rw [hbuilt, WordProg.eval_unpackPairInClean]

/-- `InPPWith O` is closed under polynomial-time many-one reductions (`WordTrans`) whose output
length expression depends only on `x`. -/
theorem inPPWith_precomp_trans {O L : Lang} (h : InPPWith O L) (f : WordTrans)
    (hfLen : ∀ x w env, f.outLenExpr.eval x w env = f.outLenExpr.eval x [] []) :
    InPPWith O (fun x => L (f.eval x)) := by
  obtain ⟨M, m, hL⟩ := h
  let m' : PolyBound := m.comp f.outBound
  let repackF (body : WordProg) : WordProg :=
    .buildWit (PolyBound.mk 2 1)
      (.add (.mul (.const 2) (.poly m .inLen))
        (.add (.const 1)
          (.sub .witLen (.add (.mul (.const 2) (.firstFalseWit (.const 0))) (.const 1)))))
      (.letNat (.firstFalseWit (.const 0))
        (.letNat (.poly m .inLen)
          (.ite (.neg (.le (.var 0) (.var 2)))
            (.const true)
            (.ite (.eq (.var 2) (.var 0))
              (.const false)
              (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 2)))
                (.witBit (.add (.add (.var 1) (.const 1))
                  (.sub (.var 2) (.add (.var 0) (.const 1)))))
                (.witBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1))
                  (.sub (.var 2) (.add (.mul (.const 2) (.var 0)) (.const 1))))))))))
      body
  let truncAnsF (body : WordProg) : WordProg :=
    .buildWit (PolyBound.mk 2 1)
      (.add (.mul (.const 2) (.firstFalseWit (.const 0)))
        (.add (.const 1) (.poly M.queryCount .inLen)))
      (.witBit (.var 0)) body
  let M_final : OracleWordProg :=
    { queryCount := M.queryCount.comp f.outBound
      queryLen := M.queryLen.comp f.outBound
      queryInBounds :=
        WordProg.precompTransKeepWit f
          (repackF (.ite (.neg (.le (.poly M.queryLen .inLen) (.var 0)))
            M.queryInBounds (.const false)))
      queryBit := WordProg.precompTransKeepWit f (repackF M.queryBit)
      finalize := WordProg.precompTransKeepWit f (repackF (truncAnsF M.finalize)) }
  refine ⟨M_final, m', fun x => ?_⟩
  set fx := f.eval x
  have hfxLen : fx.length ≤ f.outBound.eval x.length := f.eval_length_le x
  set K := m.eval fx.length
  set MM := m'.eval x.length
  have hKle : K ≤ MM :=
    le_trans (m.eval_mono hfxLen) (PolyBound.eval_comp_ge m f.outBound x.length)
  have hqLe : M.queryCount.eval fx.length ≤ M_final.queryCount.eval x.length :=
    le_trans (M.queryCount.eval_mono hfxLen)
      (PolyBound.eval_comp_ge M.queryCount f.outBound x.length)
  have hqLenLe : M.queryLen.eval fx.length ≤ M_final.queryLen.eval x.length :=
    le_trans (M.queryLen.eval_mono hfxLen)
      (PolyBound.eval_comp_ge M.queryLen f.outBound x.length)
  have hRepack : ∀ (body : WordProg) (wFull ans : Word) (env : List Nat),
      K ≤ wFull.length →
      (repackF body).eval fx (pairWord wFull ans) env =
        body.eval fx (pairWord (wFull.take K) ans) env := by
    intro body wFull ans env hw
    have hsubLen : (wFull.take K).length = K := by simp; omega
    set bitP : WordProg :=
      .letNat (.firstFalseWit (.const 0))
        (.letNat (.poly m .inLen)
          (.ite (.neg (.le (.var 0) (.var 2)))
            (.const true)
            (.ite (.eq (.var 2) (.var 0))
              (.const false)
              (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 2)))
                (.witBit (.add (.add (.var 1) (.const 1))
                  (.sub (.var 2) (.add (.var 0) (.const 1)))))
                (.witBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1))
                  (.sub (.var 2) (.add (.mul (.const 2) (.var 0)) (.const 1)))))))))
    change body.eval fx (List.ofFn fun k : Fin (min
        ((PolyBound.mk 2 1).eval (fx.length + (pairWord wFull ans).length))
        (2 * K + (1 + ((pairWord wFull ans).length -
          (2 * firstFalseIdx ((pairWord wFull ans).drop 0) + 1))))) =>
        bitP.eval fx (pairWord wFull ans) (k.val :: env)) env =
      body.eval fx (pairWord (wFull.take K) ans) env
    apply congrArg (fun u => body.eval fx u env)
    have hlenEq : min ((PolyBound.mk 2 1).eval (fx.length + (pairWord wFull ans).length))
        (2 * K + (1 + ((pairWord wFull ans).length -
          (2 * firstFalseIdx ((pairWord wFull ans).drop 0) + 1)))) =
        2 * K + (1 + ans.length) := by
      rw [List.drop_zero, firstFalseIdx_pairWord, pairWord_length]
      have h21 : (PolyBound.mk 2 1).eval (fx.length + (2 * wFull.length + 1 + ans.length)) =
          2 * (fx.length + (2 * wFull.length + 1 + ans.length) + 1) := by simp [PolyBound.eval]
      omega
    apply List.ext_getElem
    · rw [List.length_ofFn, hlenEq, pairWord_length, hsubLen]; omega
    · intro k _ hk2
      rw [List.getElem_ofFn]
      have hk_get : (pairWord (wFull.take K) ans)[k]'hk2 =
          (pairWord (wFull.take K) ans).getD k false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [hk_get, getD_pairWord (wFull.take K) ans, hsubLen]
      simp only [bitP, WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord,
        List.getD_cons_zero, List.getD_cons_succ]
      change (if !decide (K ≤ k) then true
        else if decide (k = K) then false
        else if !decide (2 * K + 1 ≤ k) then
          (pairWord wFull ans).getD (wFull.length + 1 + (k - (K + 1))) false
        else (pairWord wFull ans).getD (2 * wFull.length + 1 + (k - (2 * K + 1))) false) = _
      by_cases h1 : k < K
      · have h1' : ¬(K ≤ k) := by omega
        simp [h1, h1']
      · have h1' : K ≤ k := by omega
        simp only [h1, h1', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
        by_cases h2 : k = K
        · simp [h2]
        · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
          by_cases h3 : k < 2 * K + 1
          · have h3' : ¬(2 * K + 1 ≤ k) := by omega
            simp only [h3, h3', ↓reduceIte, decide_false, Bool.not_false]
            have hidx : k - (K + 1) < K := by omega
            have htk : (wFull.take K).getD (k - (K + 1)) false =
                wFull.getD (k - (K + 1)) false := by
              simp [List.getD_eq_getElem?_getD, hidx]
            rw [htk, getD_pairWord]
            have ha1 : ¬(wFull.length + 1 + (k - (K + 1)) < wFull.length) := by omega
            have ha2 : wFull.length + 1 + (k - (K + 1)) ≠ wFull.length := by omega
            have ha3 : wFull.length + 1 + (k - (K + 1)) < 2 * wFull.length + 1 := by omega
            simp only [ha1, ha2, ha3, ↓reduceIte]; congr 1; omega
          · have h3' : 2 * K + 1 ≤ k := by omega
            simp only [h3, h3', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
            rw [getD_pairWord]
            have ha1 : ¬(2 * wFull.length + 1 + (k - (2 * K + 1)) < wFull.length) := by omega
            have ha2 : 2 * wFull.length + 1 + (k - (2 * K + 1)) ≠ wFull.length := by omega
            have ha3 : ¬(2 * wFull.length + 1 + (k - (2 * K + 1)) < 2 * wFull.length + 1) := by
              omega
            simp only [ha1, ha2, ha3, ↓reduceIte]; congr 1; omega
  have hEval : ∀ wFull : Word, wFull.length = MM →
      M_final.evalOracle O x wFull = M.evalOracle O fx (wFull.take K) := by
    intro wFull hwLen
    have hw : K ≤ wFull.length := by omega
    have hqAt : ∀ ans : Word, M_final.queryAt x wFull ans = M.queryAt fx (wFull.take K) ans := by
      intro ans
      unfold OracleWordProg.queryAt
      have hIB : ∀ j, M_final.queryInBounds.eval x (pairWord wFull ans) [j] =
          if j < M.queryLen.eval fx.length then
            M.queryInBounds.eval fx (pairWord (wFull.take K) ans) [j]
          else false := by
        intro j
        simp only [M_final, WordProg.eval_precompTransKeepWit f hfLen]
        rw [hRepack _ wFull ans [j] hw]
        simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero]
        by_cases hj : j < M.queryLen.eval fx.length
        · have hj' : ¬(M.queryLen.eval fx.length ≤ j) := by omega
          simp [hj, hj']
        · have hj' : M.queryLen.eval fx.length ≤ j := by omega
          simp [hj, hj']
      have hQB : ∀ j, M_final.queryBit.eval x (pairWord wFull ans) [j] =
          M.queryBit.eval fx (pairWord (wFull.take K) ans) [j] := by
        intro j
        simp only [M_final, WordProg.eval_precompTransKeepWit f hfLen]
        exact hRepack M.queryBit wFull ans [j] hw
      have htw : ((List.range (M_final.queryLen.eval x.length)).takeWhile
          (fun j => M_final.queryInBounds.eval x (pairWord wFull ans) [j])).length =
          ((List.range (M.queryLen.eval fx.length)).takeWhile
            (fun j => M.queryInBounds.eval fx (pairWord (wFull.take K) ans) [j])).length := by
        set B1 := M.queryLen.eval fx.length
        set B2 := M_final.queryLen.eval x.length
        have hsplit : List.range B2 = List.range B1 ++ (List.range (B2 - B1)).map (· + B1) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 _
            by_cases hi : i < B1
            · rw [List.getElem_append_left (by simp [hi])]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp; omega
        have hrec : ∀ (l₁ l₂ : List Nat) (p q : Nat → Bool),
            (∀ a ∈ l₁, p a = q a) → (∀ a ∈ l₂, p a = false) →
            ((l₁ ++ l₂).takeWhile p).length = (l₁.takeWhile q).length := by
          intro l₁
          induction l₁ with
          | nil =>
              intro l₂ p q _ h2
              cases l₂ with
              | nil => rfl
              | cons b bs => simp [List.takeWhile, h2 b (by simp)]
          | cons a as ih =>
              intro l₂ p q h1 h2
              have ha : p a = q a := h1 a (by simp)
              simp only [List.cons_append, List.takeWhile, ha]
              cases q a with
              | false => rfl
              | true =>
                  simp only [List.length_cons]
                  rw [ih l₂ p q (fun b hb => h1 b (by simp [hb])) h2]
        rw [hsplit]
        apply hrec
        · intro a ha; rw [hIB a]; simp [List.mem_range.mp ha]
        · intro a ha
          rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
          rw [hIB (b + B1)]
          simp [show ¬(b + B1 < B1) by omega]
      apply List.ext_getElem
      · simp only [List.length_ofFn, htw]
      · intro i _ _
        simp only [List.getElem_ofFn, hQB]
    have hAnsTake : (M_final.evalAnswers O x wFull).take (M.queryCount.eval fx.length) =
        M.evalAnswers O fx (wFull.take K) := by
      have hvalidF := M_final.evalAnswers_valid O x wFull
      have hsubValid : M.validAnswerVec O fx (wFull.take K)
          ((M_final.evalAnswers O x wFull).take (M.queryCount.eval fx.length)) := by
        refine ⟨by simp [hvalidF.1, hqLe], fun j hj => ?_⟩
        simp only [List.length_take, hvalidF.1, Nat.min_eq_left hqLe] at hj
        have hjF : j < (M_final.evalAnswers O x wFull).length := by rw [hvalidF.1]; omega
        rw [List.getElem_take, hvalidF.2 j hjF, hqAt]
        congr 2
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)]
      exact M.validAnswerVec_unique O fx (wFull.take K) _ hsubValid
    unfold OracleWordProg.evalOracle
    simp only [M_final, WordProg.eval_precompTransKeepWit f hfLen]
    rw [hRepack (truncAnsF M.finalize) wFull (M_final.evalAnswers O x wFull) [] hw]
    set ansF := M_final.evalAnswers O x wFull
    have hansFLen : ansF.length = M_final.queryCount.eval x.length :=
      (M_final.evalAnswers_valid O x wFull).1
    change M.finalize.eval fx (List.ofFn fun k : Fin (min
        ((PolyBound.mk 2 1).eval (fx.length + (pairWord (wFull.take K) ansF).length))
        (2 * firstFalseIdx ((pairWord (wFull.take K) ansF).drop 0) +
          (1 + M.queryCount.eval fx.length))) =>
        (pairWord (wFull.take K) ansF).getD k.val false) [] =
      M.finalize.eval fx (pairWord (wFull.take K) (M.evalAnswers O fx (wFull.take K))) []
    apply congrArg (fun u => M.finalize.eval fx u [])
    rw [← hAnsTake]
    have hlenT : min ((PolyBound.mk 2 1).eval (fx.length + (pairWord (wFull.take K) ansF).length))
        (2 * firstFalseIdx ((pairWord (wFull.take K) ansF).drop 0) +
          (1 + M.queryCount.eval fx.length)) =
        2 * (wFull.take K).length + 1 + M.queryCount.eval fx.length := by
      rw [List.drop_zero, firstFalseIdx_pairWord, pairWord_length]
      have h21 : (PolyBound.mk 2 1).eval (fx.length + (2 * (wFull.take K).length + 1 + ansF.length)) =
          2 * (fx.length + (2 * (wFull.take K).length + 1 + ansF.length) + 1) := by
        simp [PolyBound.eval]
      omega
    apply List.ext_getElem
    · rw [List.length_ofFn, hlenT, pairWord_length]
      simp only [List.length_take, hansFLen, Nat.min_eq_left hqLe]
    · intro k hk1 hk2
      rw [List.getElem_ofFn]
      have hklt : k < 2 * (wFull.take K).length + 1 + M.queryCount.eval fx.length := by
        rw [List.length_ofFn, hlenT] at hk1; exact hk1
      have hget : (pairWord (wFull.take K) (ansF.take (M.queryCount.eval fx.length)))[k]'hk2 =
          (pairWord (wFull.take K) (ansF.take (M.queryCount.eval fx.length))).getD k false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [hget, getD_pairWord, getD_pairWord]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · have hidx : k - (2 * (wFull.take K).length + 1) < M.queryCount.eval fx.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hidx, ↓reduceIte]
  have hcard : accCountOracle M_final O m' x =
      accCountOracle M O m fx * 2 ^ (MM - K) := by
    unfold accCountOracle
    have hcongr : (Finset.univ.filter fun w : Fin (2 ^ MM) =>
        M_final.evalOracle O x (bitsOfFin MM w) = true) =
        (Finset.univ.filter fun w : Fin (2 ^ MM) =>
          M.evalOracle O fx ((bitsOfFin MM w).take K) = true) := by
      refine Finset.filter_congr fun w _ => ?_
      rw [hEval (bitsOfFin MM w) (bitsOfFin_length MM w)]
    rw [hcongr]
    have hsplit := card_filter_split_pad (a := K) (b := 0) (M := MM) (by omega)
      (fun u _ => M.evalOracle O fx u)
    rw [show (Finset.univ.filter fun w : Fin (2 ^ MM) =>
        M.evalOracle O fx ((bitsOfFin MM w).take K) = true).card =
        (∑ u : Fin (2 ^ K), ∑ _v : Fin (2 ^ 0),
          if M.evalOracle O fx (bitsOfFin K u) = true then 1 else 0) * 2 ^ (MM - (K + 0)) from
      hsplit]
    simp only [Nat.add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero,
      smul_eq_mul, one_mul, ← Finset.card_filter]
    rfl
  have hMM : 2 ^ MM = 2 ^ K * 2 ^ (MM - K) := by
    have hsplit : MM = K + (MM - K) := by omega
    conv_lhs => rw [hsplit, pow_add]
  rw [hL fx, hcard, hMM]
  have heq : 2 * (accCountOracle M O m fx * 2 ^ (MM - K)) =
      (2 * accCountOracle M O m fx) * 2 ^ (MM - K) := by ring
  rw [heq]
  exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).symm

/-- Every level `C_k^P` of the Counting Hierarchy is closed under `WordTrans` precomposition
whose output length expression depends only on `x`. -/
theorem chLevel_precomp_trans (k : Nat) {L : Lang} (h : InCHLevel k L) (f : WordTrans)
    (hfLen : ∀ x w env, f.outLenExpr.eval x w env = f.outLenExpr.eval x [] []) :
    InCHLevel k (fun x => L (f.eval x)) := by
  cases k with
  | zero => exact inP_precomp_trans h f
  | succ k =>
      obtain ⟨A, hA, hL⟩ := h
      exact ⟨A, hA, inPPWith_precomp_trans hL f hfLen⟩

/-- Deterministic `WordProg` evaluating `(C.leafLit x.length g).eval x` on `(x, g)`. -/
def UniformExpTC0.evalLeafProgClean {d : Nat} (C : UniformExpTC0 d) : WordProg :=
  .ite (WordProg.onUnaryInLen C.leafKind)
    (.xor (WordProg.onUnaryInLen C.leafVal)
      (.buildWit PolyBound.idPlusOne .inLen
        (.buildWit (PolyBound.mk 2 1) (.add .witLen (.var 0))
          (.ite (.neg (.le .witLen (.var 0)))
            (.witBit (.var 0))
            (.const true))
          (WordProg.onUnaryInLen C.leafIdxBit))
        (.inBit (.firstFalseWit (.const 0)))))
    (WordProg.onUnaryInLen C.leafVal)

/-- Exact semantics of `UniformExpTC0.evalLeafProgClean`. -/
theorem UniformExpTC0.eval0_evalLeafProgClean {d : Nat} (C : UniformExpTC0 d) (x g : Word) :
    C.evalLeafProgClean.eval0 x g = (C.leafLit x.length g).eval x := by
  unfold UniformExpTC0.evalLeafProgClean UniformExpTC0.leafLit
  set idxStep : WordProg :=
    .buildWit (PolyBound.mk 2 1) (.add .witLen (.var 0))
      (.ite (.neg (.le .witLen (.var 0))) (.witBit (.var 0)) (.const true))
      (WordProg.onUnaryInLen C.leafIdxBit)
  change (if (WordProg.onUnaryInLen C.leafKind).eval x g [] = true then
      Bool.xor ((WordProg.onUnaryInLen C.leafVal).eval x g [])
        (x.getD (firstFalseIdx ((List.ofFn fun k : Fin (min
          (PolyBound.idPlusOne.eval (x.length + g.length)) x.length) =>
          idxStep.eval x g [k.val]).drop 0)) false)
    else (WordProg.onUnaryInLen C.leafVal).eval x g []) = _
  rw [WordProg.eval_onUnaryInLen, WordProg.eval_onUnaryInLen, List.drop_zero]
  dsimp only
  cases hk : C.leafKind.eval0 (List.replicate x.length true) g with
  | false => simp [LeafLit.eval]
  | true =>
      simp only [↓reduceIte]
      have hlenN : min (PolyBound.idPlusOne.eval (x.length + g.length)) x.length = x.length := by
        simp only [PolyBound.eval_idPlusOne]; omega
      have hidxW : (List.ofFn fun k : Fin (min (PolyBound.idPlusOne.eval (x.length + g.length))
          x.length) => idxStep.eval x g [k.val]) =
          List.ofFn fun k : Fin x.length =>
            C.leafIdxBit.eval0 (List.replicate x.length true) (g ++ List.replicate k.val true) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn, hlenN]
        · intro k _ hk2
          simp only [List.length_ofFn] at hk2
          rw [List.getElem_ofFn, List.getElem_ofFn]
          simp only [idxStep, WordProg.eval, WordProg.eval_onUnaryInLen, NatExpr.eval,
            List.getD_cons_zero]
          have hcat : (List.ofFn fun j : Fin (min ((PolyBound.mk 2 1).eval (x.length + g.length))
              (g.length + k)) =>
              if !decide (g.length ≤ j.val) then g.getD j.val false else true) =
              g ++ List.replicate k true := by
            have h21 : (PolyBound.mk 2 1).eval (x.length + g.length) =
                2 * (x.length + g.length + 1) := by simp [PolyBound.eval]
            have hmin : min ((PolyBound.mk 2 1).eval (x.length + g.length)) (g.length + k) =
                g.length + k := by omega
            apply List.ext_getElem
            · rw [List.length_ofFn, hmin]; simp
            · intro j _ _
              simp only [List.getElem_ofFn]
              by_cases hj : j < g.length
              · have hj' : ¬(g.length ≤ j) := by omega
                simp only [hj', decide_false, Bool.not_false, ↓reduceIte]
                rw [List.getElem_append_left hj]
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
              · have hj' : g.length ≤ j := by omega
                simp only [hj', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [List.getElem_append_right hj']
                simp
          exact congrArg (fun u => C.leafIdxBit.eval0 (List.replicate x.length true) u) hcat
      rw [hidxW]
      cases C.leafVal.eval0 (List.replicate x.length true) g <;> simp [LeafLit.eval]

private theorem eval_unpackPairInClean_any (p : WordProg) (z w : Word) (env : List Nat) :
    (WordProg.unpackPairInClean p).eval z w env = p.eval (unpairWord z).1 (unpairWord z).2 env := by
  unfold WordProg.unpackPairInClean unpairWord
  simp only [WordProg.eval, NatExpr.eval, List.drop_zero]
  have hle : (z.drop (2 * firstFalseIdx z + 1)).length ≤ z.length := by
    simp only [List.length_drop]; omega
  rw [List.take_of_length_le hle]

private theorem unpairWord_fst_length_le (z : Word) : (unpairWord z).1.length ≤ z.length := by
  unfold unpairWord
  simp only [List.length_take, List.length_drop]
  omega

/-- Prepending leading `false` bits leaves `natOfBitsMSB` unchanged. -/
theorem natOfBitsMSB_zeros_append (k : Nat) (w : Word) :
    natOfBitsMSB (List.replicate k false ++ w) = natOfBitsMSB w := by
  rw [natOfBitsMSB_append]
  have h0 : natOfBitsMSB (List.replicate k false) = 0 := by
    unfold natOfBitsMSB
    rw [List.reverse_replicate, ← bitsOfFin_zero k, natOfBits_bitsOfFin]
  rw [h0]; simp

/-- Gate-evaluation language of layer `k ≤ d` of `C : UniformExpTC0 d` encoded on valid
`pairWord x g` strings (`2 * firstFalseIdx z + 1 ≤ z.length`). -/
def UniformExpTC0.layerLang {d : Nat} (C : UniformExpTC0 d) (k : Nat) (hk : k ≤ d) : Lang :=
  fun z =>
    if h : 2 * firstFalseIdx z + 1 ≤ z.length ∧
        (unpairWord z).2.length = (C.width ⟨k, Nat.lt_succ_of_le hk⟩).eval (unpairWord z).1.length then
      C.evalLayer (unpairWord z).1 k hk ⟨natOfBits (unpairWord z).2, h.2 ▸ natOfBits_lt (unpairWord z).2⟩
    else false

/-- `C.layerLang k hk` on `pairWord x (bitsOfFin _ g)` equals `C.evalLayer x k hk g`. -/
theorem UniformExpTC0.layerLang_pairWord {d : Nat} (C : UniformExpTC0 d) (k : Nat) (hk : k ≤ d)
    (x : Word) (g : Fin (2 ^ (C.width ⟨k, Nat.lt_succ_of_le hk⟩).eval x.length)) :
    C.layerLang k hk (pairWord x (bitsOfFin _ g)) = C.evalLayer x k hk g := by
  unfold UniformExpTC0.layerLang
  split_ifs with h
  · have haux : ∀ (p : Word × Word) (_hp : p = (x, bitsOfFin _ g))
        (h2 : p.2.length = (C.width ⟨k, Nat.lt_succ_of_le hk⟩).eval p.1.length),
        C.evalLayer p.1 k hk ⟨natOfBits p.2, h2 ▸ natOfBits_lt p.2⟩ = C.evalLayer x k hk g := by
      rintro ⟨a, b⟩ hp h2
      cases hp
      congr 1; apply Fin.ext; exact natOfBits_bitsOfFin _ g
    exact haux (unpairWord (pairWord x (bitsOfFin _ g))) (unpairWord_pairWord x _) h.2
  · exfalso
    apply h
    rw [firstFalseIdx_pairWord, unpairWord_pairWord, pairWord_length]
    exact ⟨by omega, bitsOfFin_length _ _⟩

private theorem unpairWord_fst_length_of_valid {z : Word}
    (hv : 2 * firstFalseIdx z + 1 ≤ z.length) :
    (unpairWord z).1.length = firstFalseIdx z := by
  unfold unpairWord
  simp only [List.length_take, List.length_drop]
  omega

private theorem unpairWord_snd_length_of_valid {z : Word}
    (_hv : 2 * firstFalseIdx z + 1 ≤ z.length) :
    (unpairWord z).2.length = z.length - (2 * firstFalseIdx z + 1) := by
  unfold unpairWord
  simp only [List.length_drop]

/-- Every layer `k ≤ d` of a `UniformExpTC0 d` circuit has its gate-evaluation language inside
`C_k^P` (`InCHLevel k`). -/
theorem UniformExpTC0.layerLang_inCHLevel {d : Nat} (C : UniformExpTC0 d) :
    ∀ (k : Nat) (hk : k ≤ d), InCHLevel k (C.layerLang k hk)
  | 0, hk => by
      let W0 := C.width ⟨0, Nat.zero_lt_succ d⟩
      let p0 : WordProg :=
        .ite (.le (.add (.mul (.const 2) (.firstFalseIn (.const 0))) (.const 1)) .inLen)
          (.unpackPairInClean
            (.ite (.eq .witLen (.poly W0 .inLen)) C.evalLeafProgClean (.const false)))
          (.const false)
      refine ⟨p0, fun z => ?_⟩
      simp only [p0, WordProg.eval0, WordProg.eval, NatExpr.eval, List.drop_zero,
        eval_unpackPairInClean_any, W0, UniformExpTC0.layerLang]
      by_cases h1 : 2 * firstFalseIdx z + 1 ≤ z.length
      · by_cases h2 : (unpairWord z).2.length =
            (C.width ⟨0, Nat.zero_lt_succ d⟩).eval (unpairWord z).1.length
        · simp only [h1, h2, and_self, decide_true, ↓reduceIte, ↓reduceDIte,
            UniformExpTC0.evalLayer]
          have hbits : bitsOfFin ((C.width ⟨0, Nat.zero_lt_succ d⟩).eval (unpairWord z).1.length)
              ⟨natOfBits (unpairWord z).2, h2 ▸ natOfBits_lt (unpairWord z).2⟩ =
              (unpairWord z).2 := by
            have hinv : ∀ {m : Nat} (u : Word) (hm : u.length = m),
                bitsOfFin m ⟨natOfBits u, hm ▸ natOfBits_lt u⟩ = u := by
              intro m u hm; subst hm; exact bitsOfFin_natOfBits u
            exact hinv (unpairWord z).2 h2
          rw [hbits]
          exact C.eval0_evalLeafProgClean (unpairWord z).1 (unpairWord z).2
        · have h2' : (unpairWord z).2.length ≠ (C.width 0).eval (unpairWord z).1.length := h2
          simp [h1, h2']
      · simp [h1]
  | k + 1, hk => by
      have hkle : k ≤ d := Nat.le_of_succ_le hk
      let ℓ : Fin d := ⟨k, hk⟩
      let Wprev := C.width ℓ.castSucc
      let Wcur := C.width ℓ.succ
      let O : Lang := C.layerLang k hkle
      have hO : InCHLevel k O := C.layerLang_inCHLevel k hkle
      let posLang : Lang := fun z =>
        let x := (unpairWord z).1
        let g := (unpairWord z).2
        if 2 * firstFalseIdx z + 1 ≤ z.length ∧ g.length = Wcur.eval x.length then
          let cnt := (Finset.univ.filter fun h : Fin (2 ^ Wprev.eval x.length) =>
            ((C.edge ℓ).eval0 (List.replicate x.length true) (g ++ bitsOfFin _ h) &&
              C.evalLayer x k hkle h) = true).card
          decide (C.thresh ℓ x.length g ≤ cnt)
        else false
      let negLang : Lang := fun z =>
        let x := (unpairWord z).1
        let g := (unpairWord z).2
        if 2 * firstFalseIdx z + 1 ≤ z.length ∧ g.length = Wcur.eval x.length then
          (C.gateNeg ℓ).eval0 (List.replicate x.length true) g
        else false
      have hNegP : InP negLang := by
        refine ⟨.ite (.le (.add (.mul (.const 2) (.firstFalseIn (.const 0))) (.const 1)) .inLen)
            (.unpackPairInClean (.ite (.eq .witLen (.poly Wcur .inLen))
              (WordProg.onUnaryInLen (C.gateNeg ℓ)) (.const false)))
            (.const false), fun z => ?_⟩
        simp only [WordProg.eval0, WordProg.eval, NatExpr.eval, List.drop_zero,
          eval_unpackPairInClean_any, negLang, WordProg.eval_onUnaryInLen]
        by_cases hv : 2 * firstFalseIdx z + 1 ≤ z.length
        · by_cases hlen : (unpairWord z).2.length = Wcur.eval (unpairWord z).1.length <;>
            simp [hv, hlen]
        · simp [hv]
      have hPosPP : InPPWith O posLang := by
        let qLenP : PolyBound := (PolyBound.mk 2 1).add Wprev
        let M : OracleWordProg :=
          { queryCount := PolyBound.const 1
            queryLen := qLenP
            queryInBounds :=
              .letNat (.firstFalseIn (.const 0))
                (.neg (.le (.add (.add (.mul (.const 2) (.var 0)) (.const 1))
                  (.poly Wprev (.var 0))) (.var 1)))
            queryBit :=
              .letNat (.firstFalseIn (.const 0))
                (.ite (.neg (.le (.var 0) (.var 1)))
                  (.const true)
                  (.ite (.eq (.var 1) (.var 0))
                    (.const false)
                    (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)))
                      (.inBit (.add (.add (.var 0) (.const 1))
                        (.sub (.var 1) (.add (.var 0) (.const 1)))))
                      (.witBit (.add (.add (.firstFalseWit (.const 0)) (.const 1))
                        (.sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1))))))))
            finalize :=
              .letNat (.firstFalseIn (.const 0))
                (.letNat (.firstFalseWit (.const 0))
                  (.conj
                    (.le (.add (.mul (.const 2) (.var 1)) (.const 1)) .inLen)
                    (.conj
                      (.eq (.sub .inLen (.add (.mul (.const 2) (.var 1)) (.const 1)))
                        (.poly Wcur (.var 1)))
                      (.conj
                        (WordProg.witAllFalse Wprev
                          (.add (.add (.var 0) (.const 1)) (.poly Wprev (.var 1)))
                          (.sub (.var 0) (.poly Wprev (.var 1))))
                        (.conj
                          (.witBit (.add (.mul (.const 2) (.var 0)) (.const 1)))
                          (.buildWit (Wcur.add Wprev)
                            (.add (.poly Wcur (.var 1)) (.poly Wprev (.var 1)))
                            (.ite (.neg (.le (.poly Wcur (.var 2)) (.var 0)))
                              (.inBit (.add (.add (.mul (.const 2) (.var 2)) (.const 1)) (.var 0)))
                              (.witBit (.add (.add (.var 1) (.const 1))
                                (.sub (.var 0) (.poly Wcur (.var 2))))))
                            (.subSlice (.add (.var 1) (.const 1)) (.var 1)
                              (.const 0) .witLen
                              (WordProg.onUnaryInLen (C.edge ℓ))))))))) }
        let threshP : WordProg :=
          .letNat (.firstFalseIn (.const 0))
            (.ite
              (.conj (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) .inLen)
                (.eq (.sub .inLen (.add (.mul (.const 2) (.var 0)) (.const 1)))
                  (.poly Wcur (.var 0))))
              (.ite (.neg (.le (.sub (.poly Wprev .inLen) (.poly Wprev (.var 0))) (.var 1)))
                (.const false)
                (.buildWit (Wcur.add (Wprev.add (PolyBound.const 1)))
                  (.add (.poly Wcur (.var 0))
                    (.sub (.var 1) (.sub (.poly Wprev .inLen) (.poly Wprev (.var 0)))))
                  (.ite (.neg (.le (.poly Wcur (.var 1)) (.var 0)))
                    (.inBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1)) (.var 0)))
                    (.const true))
                  (.subSlice (.add (.var 0) (.const 1)) (.var 0)
                    (.const 0) .witLen
                    (WordProg.onUnaryInLen (C.threshBit ℓ)))))
              (.eq (.var 1) (.const 0)))
        refine inPPWith_of_msb_threshold O M Wprev threshP posLang (fun z => ?_)
        set k0 := firstFalseIdx z
        set x := (unpairWord z).1
        set g := (unpairWord z).2
        set Wz := Wprev.eval z.length
        set Wx := Wprev.eval x.length
        have hxLen : x.length ≤ z.length := unpairWord_fst_length_le z
        have hWxLe : Wx ≤ Wz := Wprev.eval_mono hxLen
        by_cases hvalid : 2 * k0 + 1 ≤ z.length ∧ g.length = Wcur.eval x.length
        · have hxEq : x.length = k0 := unpairWord_fst_length_of_valid hvalid.1
          have hgEq : g.length = z.length - (2 * k0 + 1) := unpairWord_snd_length_of_valid hvalid.1
          have hWxK0 : Wprev.eval k0 = Wx := by rw [← hxEq]
          have hWcK0 : Wcur.eval k0 = g.length := by rw [← hxEq, hvalid.2]
          have hThresh : natOfBitsMSB (List.ofFn fun i : Fin (Wz + 1) =>
              threshP.eval z [] [i.val]) = C.thresh ℓ x.length g := by
            have hword : (List.ofFn fun i : Fin (Wz + 1) => threshP.eval z [] [i.val]) =
                List.replicate (Wz - Wx) false ++
                List.ofFn fun j : Fin (Wx + 1) =>
                  (C.threshBit ℓ).eval0 (List.replicate x.length true)
                    (g ++ List.replicate j.val true) := by
              apply List.ext_getElem
              · simp; omega
              · intro i hi1 _
                simp only [List.length_ofFn] at hi1
                rw [List.getElem_ofFn]
                simp only [threshP, WordProg.eval, NatExpr.eval, List.drop_zero,
                  List.getD_cons_zero, List.getD_cons_succ]
                change (if (decide (2 * k0 + 1 ≤ z.length) &&
                    decide (z.length - (2 * k0 + 1) = Wcur.eval k0)) = true then
                  if !decide (Wz - Wprev.eval k0 ≤ i) then false
                  else (WordProg.buildWit (Wcur.add (Wprev.add (PolyBound.const 1)))
                    (.add (.poly Wcur (.var 0))
                      (.sub (.var 1) (.sub (.poly Wprev .inLen) (.poly Wprev (.var 0)))))
                    (.ite (.neg (.le (.poly Wcur (.var 1)) (.var 0)))
                      (.inBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1)) (.var 0)))
                      (.const true))
                    (.subSlice (.add (.var 0) (.const 1)) (.var 0) (.const 0) .witLen
                      (WordProg.onUnaryInLen (C.threshBit ℓ)))).eval z [] [k0, i]
                  else decide (i = 0)) = _
                rw [show z.length - (2 * k0 + 1) = Wcur.eval k0 by omega, hWxK0]
                simp only [hvalid.1, decide_true, Bool.and_self, ↓reduceIte]
                by_cases hilt : i < Wz - Wx
                · have hi' : ¬(Wz - Wx ≤ i) := by omega
                  simp only [hi', decide_false, Bool.not_false, ↓reduceIte]
                  rw [List.getElem_append_left (by simp [hilt])]
                  simp
                · have hi' : Wz - Wx ≤ i := by omega
                  simp only [hi', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [List.getElem_append_right (by simp; omega)]
                  simp only [List.length_replicate, List.getElem_ofFn]
                  have hsubLen : g.length + (i - (Wz - Wx)) ≤
                      (Wcur.add (Wprev.add (PolyBound.const 1))).eval (z.length + 0) := by
                    have h1 := PolyBound.eval_add_ge Wcur (Wprev.add (PolyBound.const 1)) z.length
                    have h2 := PolyBound.eval_add_ge Wprev (PolyBound.const 1) z.length
                    have hm := Wcur.eval_mono hxLen
                    simp only [PolyBound.eval_const, Nat.add_zero] at h1 h2 ⊢
                    omega
                  have hbuilt : (List.ofFn fun t : Fin (min
                      ((Wcur.add (Wprev.add (PolyBound.const 1))).eval (z.length + 0))
                      (Wcur.eval k0 + (i - (Wz - Wx)))) =>
                      if !decide (Wcur.eval k0 ≤ t.val) then z.getD (2 * k0 + 1 + t.val) false
                      else true) = g ++ List.replicate (i - (Wz - Wx)) true := by
                    apply List.ext_getElem
                    · rw [List.length_ofFn, hWcK0, Nat.min_eq_right hsubLen]
                      simp
                    · intro t _ _
                      simp only [List.getElem_ofFn]
                      by_cases ht : t < g.length
                      · have ht' : ¬(Wcur.eval k0 ≤ t) := by omega
                        simp only [ht', decide_false, Bool.not_false, ↓reduceIte]
                        rw [List.getElem_append_left ht]
                        have hgget : z.getD (2 * k0 + 1 + t) false = g[t]'ht := by
                          simp only [g, unpairWord, List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (show 2 * k0 + 1 + t < z.length by omega),
                            Option.getD_some, List.getElem_drop]
                          rfl
                        exact hgget
                      · have ht' : Wcur.eval k0 ≤ t := by omega
                        simp only [ht', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        rw [List.getElem_append_right (by omega)]
                        simp
                  have hxSlice : (z.drop (k0 + 1)).take k0 = x := rfl
                  have hbody : (WordProg.buildWit (Wcur.add (Wprev.add (PolyBound.const 1)))
                    (.add (.poly Wcur (.var 0))
                      (.sub (.var 1) (.sub (.poly Wprev .inLen) (.poly Wprev (.var 0)))))
                    (.ite (.neg (.le (.poly Wcur (.var 1)) (.var 0)))
                      (.inBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1)) (.var 0)))
                      (.const true))
                    (.subSlice (.add (.var 0) (.const 1)) (.var 0) (.const 0) .witLen
                      (WordProg.onUnaryInLen (C.threshBit ℓ)))).eval z [] [k0, i] =
                    (C.threshBit ℓ).eval0 (List.replicate x.length true)
                      (List.ofFn fun t : Fin (min
                        ((Wcur.add (Wprev.add (PolyBound.const 1))).eval (z.length + 0))
                        (Wcur.eval k0 + (i - (Wz - Wx)))) =>
                        if !decide (Wcur.eval k0 ≤ t.val) then z.getD (2 * k0 + 1 + t.val) false
                        else true) := by
                    have hsub1 : ((WordProg.subSlice (.add (.var 0) (.const 1)) (.var 0) (.const 0) .witLen
                        (WordProg.onUnaryInLen (C.threshBit ℓ))).eval z
                        (List.ofFn fun t : Fin (min
                          ((Wcur.add (Wprev.add (PolyBound.const 1))).eval (z.length + 0))
                          (Wcur.eval k0 + (i - (Wz - Wx)))) =>
                          if !decide (Wcur.eval k0 ≤ t.val) then z.getD (2 * k0 + 1 + t.val) false
                          else true) [k0, i]) =
                        (C.threshBit ℓ).eval0 (List.replicate x.length true)
                          (List.ofFn fun t : Fin (min
                            ((Wcur.add (Wprev.add (PolyBound.const 1))).eval (z.length + 0))
                            (Wcur.eval k0 + (i - (Wz - Wx)))) =>
                            if !decide (Wcur.eval k0 ≤ t.val) then z.getD (2 * k0 + 1 + t.val) false
                            else true) := by
                      dsimp only [WordProg.eval, NatExpr.eval]
                      rw [List.getD_cons_zero, List.drop_zero, List.take_length,
                        WordProg.eval_onUnaryInLen, hxSlice]
                    rw [← hsub1]
                    apply congrArg (fun u =>
                      (WordProg.subSlice (.add (.var 0) (.const 1)) (.var 0) (.const 0) .witLen
                        (WordProg.onUnaryInLen (C.threshBit ℓ))).eval z u [k0, i])
                    apply List.ext_getElem
                    · simp [NatExpr.eval, hWxK0, Wz]
                    · intro t _ _
                      simp only [List.getElem_ofFn, WordProg.eval, NatExpr.eval,
                        List.getD_cons_zero, List.getD_cons_succ]
                      rfl
                  rw [hbody, hbuilt]
            rw [hword, natOfBitsMSB_zeros_append]
            rfl
          have hEvalM : ∀ hFull : Word, hFull.length = Wz →
              M.evalOracle O z hFull =
                (decide (hFull.drop Wx = List.replicate (Wz - Wx) false) &&
                 (C.edge ℓ).eval0 (List.replicate x.length true) (g ++ hFull.take Wx) &&
                 O (pairWord x (hFull.take Wx))) := by
            intro hFull hhLen
            have hq : M.queryAt z hFull [] = pairWord x (hFull.take Wx) := by
              unfold OracleWordProg.queryAt
              simp only [M, WordProg.eval, NatExpr.eval, List.drop_zero, List.getD_cons_zero,
                List.getD_cons_succ, firstFalseIdx_pairWord]
              have hfn : (fun t => !decide (2 * k0 + 1 + Wprev.eval k0 ≤ t)) =
                  (fun t => decide (t < 2 * x.length + 1 + Wx)) := by
                funext t; rw [hxEq, hWxK0]
                by_cases ht : t < 2 * k0 + 1 + Wx
                · have ht' : ¬(2 * k0 + 1 + Wx ≤ t) := by omega
                  simp [ht, ht']
                · have ht' : 2 * k0 + 1 + Wx ≤ t := by omega
                  simp [ht, ht']
              have hleQ : 2 * x.length + 1 + Wx ≤ qLenP.eval z.length := by
                change 2 * x.length + 1 + Wx ≤ ((PolyBound.mk 2 1).add Wprev).eval z.length
                have h1 := PolyBound.eval_add_ge (PolyBound.mk 2 1) Wprev z.length
                have h2 : (PolyBound.mk 2 1).eval z.length = 2 * (z.length + 1) := by
                  simp [PolyBound.eval]
                omega
              have htwLen : ((List.range (qLenP.eval z.length)).takeWhile
                  (fun t => !decide (2 * firstFalseIdx z + 1 + Wprev.eval (firstFalseIdx z) ≤ t))).length =
                  2 * x.length + 1 + Wx := by
                have hfn' : (fun t => !decide (2 * firstFalseIdx z + 1 + Wprev.eval (firstFalseIdx z) ≤ t)) =
                    (fun t => decide (t < 2 * x.length + 1 + Wx)) := hfn
                rw [hfn', takeWhile_lt_range_length, Nat.min_eq_right hleQ]
              apply List.ext_getElem
              · simp [htwLen, pairWord_length]; omega
              · intro t _ ht2
                simp only [List.getElem_ofFn]
                have ht_get : (pairWord x (hFull.take Wx))[t]'ht2 =
                    (pairWord x (hFull.take Wx)).getD t false := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
                rw [ht_get, getD_pairWord x (hFull.take Wx)]
                change (if !decide (k0 ≤ t) then true
                  else if decide (t = k0) then false
                  else if !decide (2 * k0 + 1 ≤ t) then z.getD (k0 + 1 + (t - (k0 + 1))) false
                  else (pairWord hFull []).getD (hFull.length + 1 + (t - (2 * k0 + 1))) false) = _
                rw [hxEq]
                by_cases h1 : t < k0
                · have h1' : ¬(k0 ≤ t) := by omega
                  simp [h1, h1']
                · have h1' : k0 ≤ t := by omega
                  simp only [h1, h1', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
                  by_cases h2 : t = k0
                  · simp [h2]
                  · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
                    by_cases h3 : t < 2 * k0 + 1
                    · have h3' : ¬(2 * k0 + 1 ≤ t) := by omega
                      simp only [h3, h3', ↓reduceIte, decide_false, Bool.not_false]
                      have hsub : k0 + 1 + (t - (k0 + 1)) = t := by omega
                      rw [hsub]
                      have htX : t - (k0 + 1) < firstFalseIdx z := by change t - (k0 + 1) < k0; omega
                      simp only [x, unpairWord, List.getD_eq_getElem?_getD,
                        List.getElem?_take, htX, ↓reduceIte, List.getElem?_drop]
                      have hsum : firstFalseIdx z + 1 + (t - (k0 + 1)) = t := by
                        change k0 + 1 + (t - (k0 + 1)) = t; omega
                      rw [hsum]
                    · have h3' : 2 * k0 + 1 ≤ t := by omega
                      simp only [h3, h3', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
                      have htW : t - (2 * k0 + 1) < Wx := by
                        rw [pairWord_length, hxEq, List.length_take, hhLen,
                          Nat.min_eq_left hWxLe] at ht2
                        omega
                      rw [getD_pairWord]
                      have ha1 : ¬(hFull.length + 1 + (t - (2 * k0 + 1)) < hFull.length) := by omega
                      have ha2 : hFull.length + 1 + (t - (2 * k0 + 1)) ≠ hFull.length := by omega
                      have ha3 : hFull.length + 1 + (t - (2 * k0 + 1)) < 2 * hFull.length + 1 := by
                        omega
                      simp only [ha1, ha2, ha3, ↓reduceIte, List.getD_eq_getElem?_getD,
                        List.getElem?_take, htW]
                      have hsub : hFull.length + 1 + (t - (2 * k0 + 1)) - (hFull.length + 1) =
                          t - (2 * k0 + 1) := by omega
                      rw [hsub]
            unfold OracleWordProg.evalOracle OracleWordProg.evalAnswers OracleWordProg.evalAnswersAux
            simp only [M, PolyBound.eval_const, List.nil_append]
            change M.finalize.eval z (pairWord hFull [O (M.queryAt z hFull [])]) [] = _
            rw [hq]
            set pw := pairWord hFull [O (pairWord x (hFull.take Wx))]
            have hAll0 : (WordProg.witAllFalse Wprev
                (.add (.add (.var 0) (.const 1)) (.poly Wprev (.var 1)))
                (.sub (.var 0) (.poly Wprev (.var 1)))).eval z pw [hFull.length, k0] =
                decide (hFull.drop Wx = List.replicate (Wz - Wx) false) := by
              rw [Bool.eq_iff_iff, WordProg.eval_witAllFalse, decide_eq_true_eq]
              · simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, hWxK0, hhLen]
                constructor
                · intro hall
                  apply List.ext_getElem
                  · simp [hhLen]
                  · intro j _ hj2
                    simp only [List.length_replicate] at hj2
                    have hj := hall j hj2
                    rw [getD_pairWord] at hj
                    have ha1 : ¬(Wz + 1 + Wx + j < hFull.length) := by omega
                    have ha2 : Wz + 1 + Wx + j ≠ hFull.length := by omega
                    have ha3 : Wz + 1 + Wx + j < 2 * hFull.length + 1 := by omega
                    simp only [ha1, ha2, ha3, ↓reduceIte] at hj
                    have hsub : Wz + 1 + Wx + j - (hFull.length + 1) = Wx + j := by omega
                    rw [hsub] at hj
                    simp only [List.getElem_drop, List.getElem_replicate]
                    simpa [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (show Wx + j < hFull.length by omega)] using hj
                · intro heq j hj
                  rw [getD_pairWord]
                  have ha1 : ¬(Wz + 1 + Wx + j < hFull.length) := by omega
                  have ha2 : Wz + 1 + Wx + j ≠ hFull.length := by omega
                  have ha3 : Wz + 1 + Wx + j < 2 * hFull.length + 1 := by omega
                  simp only [ha1, ha2, ha3, ↓reduceIte]
                  have hsub : Wz + 1 + Wx + j - (hFull.length + 1) = Wx + j := by omega
                  rw [hsub]
                  have hget := congrArg (fun l => l.getD j false) heq
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
                    List.getElem?_replicate, hj, ↓reduceIte] at hget
                  simpa [List.getD_eq_getElem?_getD] using hget
              · simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, hWxK0, hhLen]
                have hm := Wprev.eval_mono (Nat.le_add_right z.length pw.length)
                omega
            have hEdgeEval : (WordProg.buildWit (Wcur.add Wprev)
                (.add (.poly Wcur (.var 1)) (.poly Wprev (.var 1)))
                (.ite (.neg (.le (.poly Wcur (.var 2)) (.var 0)))
                  (.inBit (.add (.add (.mul (.const 2) (.var 2)) (.const 1)) (.var 0)))
                  (.witBit (.add (.add (.var 1) (.const 1))
                    (.sub (.var 0) (.poly Wcur (.var 2))))))
                (.subSlice (.add (.var 1) (.const 1)) (.var 1) (.const 0) .witLen
                  (WordProg.onUnaryInLen (C.edge ℓ)))).eval z pw [hFull.length, k0] =
                (C.edge ℓ).eval0 (List.replicate x.length true) (g ++ hFull.take Wx) := by
              have hlenE : g.length + Wx ≤ (Wcur.add Wprev).eval (z.length + pw.length) := by
                have h1 := PolyBound.eval_add_ge Wcur Wprev (z.length + pw.length)
                have h2 := Wcur.eval_mono (le_trans hxLen (Nat.le_add_right z.length pw.length))
                have h3 := Wprev.eval_mono (le_trans hxLen (Nat.le_add_right z.length pw.length))
                omega
              have hbuilt : (List.ofFn fun t : Fin (min ((Wcur.add Wprev).eval (z.length + pw.length))
                  (Wcur.eval k0 + Wprev.eval k0)) =>
                  if !decide (Wcur.eval k0 ≤ t.val) then z.getD (2 * k0 + 1 + t.val) false
                  else pw.getD (hFull.length + 1 + (t.val - Wcur.eval k0)) false) =
                  g ++ hFull.take Wx := by
                apply List.ext_getElem
                · simp [hWcK0, hWxK0, Nat.min_eq_right hlenE, hhLen, Nat.min_eq_left hWxLe]
                · intro t _ ht2
                  simp only [List.getElem_ofFn]
                  by_cases ht : t < g.length
                  · have ht' : ¬(Wcur.eval k0 ≤ t) := by omega
                    simp only [ht', decide_false, Bool.not_false, ↓reduceIte]
                    rw [List.getElem_append_left ht]
                    simp only [g, unpairWord, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (show 2 * k0 + 1 + t < z.length by omega),
                      Option.getD_some, List.getElem_drop]
                    rfl
                  · have ht' : Wcur.eval k0 ≤ t := by omega
                    simp only [ht', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    rw [List.getElem_append_right (by omega)]
                    rw [getD_pairWord, hWcK0]
                    have htW : t - g.length < Wx := by
                      simp only [List.length_append, List.length_take, hhLen,
                        Nat.min_eq_left hWxLe] at ht2
                      omega
                    have ha1 : ¬(hFull.length + 1 + (t - g.length) < hFull.length) := by omega
                    have ha2 : hFull.length + 1 + (t - g.length) ≠ hFull.length := by omega
                    have ha3 : hFull.length + 1 + (t - g.length) < 2 * hFull.length + 1 := by omega
                    simp only [ha1, ha2, ha3, ↓reduceIte, List.getElem_take]
                    have hsub : hFull.length + 1 + (t - g.length) - (hFull.length + 1) =
                        t - g.length := by omega
                    rw [hsub]
                    simp [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (show t - g.length < hFull.length by omega)]
              have hxSlice : (z.drop (k0 + 1)).take k0 = x := rfl
              simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
                List.drop_zero, List.take_length, WordProg.eval_onUnaryInLen, hxSlice]
              change (C.edge ℓ).eval0 (List.replicate x.length true)
                (List.ofFn fun t : Fin (min ((Wcur.add Wprev).eval (z.length + pw.length))
                  (Wcur.eval k0 + Wprev.eval k0)) =>
                  if !decide (Wcur.eval k0 ≤ t.val) then z.getD (2 * k0 + 1 + t.val) false
                  else pw.getD (hFull.length + 1 + (t.val - Wcur.eval k0)) false) = _
              rw [hbuilt]
            have hansBit : pw.getD (2 * hFull.length + 1) false = O (pairWord x (hFull.take Wx)) := by
              rw [getD_pairWord]
              have h1 : ¬(2 * hFull.length + 1 < hFull.length) := by omega
              have h2 : 2 * hFull.length + 1 ≠ hFull.length := by omega
              simp [h1, h2]
            have hffPw : firstFalseIdx (pw.drop 0) = hFull.length := by
              rw [List.drop_zero]; exact firstFalseIdx_pairWord hFull _
            have hffZ : firstFalseIdx (z.drop 0) = k0 := by rw [List.drop_zero]
            change (decide (2 * firstFalseIdx (z.drop 0) + 1 ≤ z.length) &&
              (decide (z.length - (2 * firstFalseIdx (z.drop 0) + 1) =
                  Wcur.eval (firstFalseIdx (z.drop 0))) &&
                ((WordProg.witAllFalse Wprev
                    (.add (.add (.var 0) (.const 1)) (.poly Wprev (.var 1)))
                    (.sub (.var 0) (.poly Wprev (.var 1)))).eval z pw
                      [firstFalseIdx (pw.drop 0), firstFalseIdx (z.drop 0)] &&
                  (pw.getD (2 * firstFalseIdx (pw.drop 0) + 1) false &&
                    (WordProg.buildWit (Wcur.add Wprev)
                      (.add (.poly Wcur (.var 1)) (.poly Wprev (.var 1)))
                      (.ite (.neg (.le (.poly Wcur (.var 2)) (.var 0)))
                        (.inBit (.add (.add (.mul (.const 2) (.var 2)) (.const 1)) (.var 0)))
                        (.witBit (.add (.add (.var 1) (.const 1))
                          (.sub (.var 0) (.poly Wcur (.var 2))))))
                      (.subSlice (.add (.var 1) (.const 1)) (.var 1) (.const 0) .witLen
                        (WordProg.onUnaryInLen (C.edge ℓ)))).eval z pw
                        [firstFalseIdx (pw.drop 0), firstFalseIdx (z.drop 0)])))) = _
            rw [hffPw, hffZ, show z.length - (2 * k0 + 1) = Wcur.eval k0 by omega,
              hAll0, hansBit, hEdgeEval]
            simp only [hvalid.1, decide_true, Bool.true_and]
            cases decide (hFull.drop Wx = List.replicate (Wz - Wx) false) <;>
              cases O (pairWord x (hFull.take Wx)) <;>
              cases (C.edge ℓ).eval0 (List.replicate x.length true) (g ++ hFull.take Wx) <;> rfl
          have hCount : accCountOracle M O Wprev z =
              (Finset.univ.filter fun h : Fin (2 ^ Wx) =>
                ((C.edge ℓ).eval0 (List.replicate x.length true) (g ++ bitsOfFin Wx h) &&
                  C.evalLayer x k hkle h) = true).card := by
            unfold accCountOracle
            have hcongr : (Finset.univ.filter fun w : Fin (2 ^ Wz) =>
                M.evalOracle O z (bitsOfFin Wz w) = true) =
                (Finset.univ.filter fun w : Fin (2 ^ Wz) =>
                  (decide ((bitsOfFin Wz w).drop Wx = List.replicate (Wz - Wx) false) &&
                    (C.edge ℓ).eval0 (List.replicate x.length true)
                      (g ++ (bitsOfFin Wz w).take Wx) &&
                    O (pairWord x ((bitsOfFin Wz w).take Wx))) = true) := by
              refine Finset.filter_congr fun w _ => ?_
              rw [hEvalM (bitsOfFin Wz w) (bitsOfFin_length Wz w)]
            rw [hcongr]
            let e : Fin (2 ^ Wz) ≃ Fin (2 ^ Wx) × Fin (2 ^ (Wz - Wx)) :=
              (Equiv.cast (congrArg (fun m => Fin (2 ^ m)) (show Wz = Wx + (Wz - Wx) by omega))).trans
                (splitFinEquiv Wx (Wz - Wx))
            refine Finset.card_bij (fun w _ => (e w).1) (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ h => ?_)
              (fun u hu => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                decide_eq_true_eq] at hw ⊢
              have hbits : bitsOfFin Wz w =
                  bitsOfFin Wx (e w).1 ++ bitsOfFin (Wz - Wx) (e w).2 := by
                have hsym := congrArg (bitsOfFin Wz) (e.symm_apply_apply w).symm
                rw [hsym]
                dsimp only [e]
                rw [Equiv.symm_trans_apply, bitsOfFin_equiv_cast_symm (show Wz = Wx + (Wz - Wx) by omega),
                  bitsOfFin_splitFinEquiv_symm]
              have htk : (bitsOfFin Wz w).take Wx = bitsOfFin Wx (e w).1 := by
                rw [hbits, List.take_left' (by simp)]
              have hOpair : O (pairWord x (bitsOfFin Wx (e w).1)) = C.evalLayer x k hkle (e w).1 :=
                C.layerLang_pairWord k hkle x (e w).1
              rw [htk, hOpair] at hw
              exact ⟨hw.1.2, hw.2⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                decide_eq_true_eq] at hw₁ hw₂
              apply e.injective
              apply Prod.ext h
              have hdrop : ∀ w : Fin (2 ^ Wz),
                  (bitsOfFin Wz w).drop Wx = bitsOfFin (Wz - Wx) (e w).2 := by
                intro w
                have hbits : bitsOfFin Wz w =
                    bitsOfFin Wx (e w).1 ++ bitsOfFin (Wz - Wx) (e w).2 := by
                  have hsym := congrArg (bitsOfFin Wz) (e.symm_apply_apply w).symm
                  rw [hsym]; dsimp only [e]
                  rw [Equiv.symm_trans_apply,
                    bitsOfFin_equiv_cast_symm (show Wz = Wx + (Wz - Wx) by omega),
                    bitsOfFin_splitFinEquiv_symm]
                rw [hbits, List.drop_left' (by simp)]
              have hd1 : bitsOfFin (Wz - Wx) (e w₁).2 = bitsOfFin (Wz - Wx) ⟨0, Nat.two_pow_pos _⟩ := by
                rw [← hdrop w₁, hw₁.1.1, bitsOfFin_zero]
              have hd2 : bitsOfFin (Wz - Wx) (e w₂).2 = bitsOfFin (Wz - Wx) ⟨0, Nat.two_pow_pos _⟩ := by
                rw [← hdrop w₂, hw₂.1.1, bitsOfFin_zero]
              exact (bitsOfFin_inj hd1).trans (bitsOfFin_inj hd2).symm
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hu
              refine ⟨e.symm (u, ⟨0, Nat.two_pow_pos _⟩), ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                decide_eq_true_eq]
              have hbits : bitsOfFin Wz (e.symm (u, ⟨0, Nat.two_pow_pos _⟩)) =
                  bitsOfFin Wx u ++ List.replicate (Wz - Wx) false := by
                dsimp only [e]
                rw [Equiv.symm_trans_apply,
                  bitsOfFin_equiv_cast_symm (show Wz = Wx + (Wz - Wx) by omega),
                  bitsOfFin_splitFinEquiv_symm, bitsOfFin_zero]
              have hOpair : O (pairWord x (bitsOfFin Wx u)) = C.evalLayer x k hkle u :=
                C.layerLang_pairWord k hkle x u
              rw [hbits, List.take_left' (by simp), List.drop_left' (by simp), hOpair]
              exact ⟨⟨rfl, hu.1⟩, hu.2⟩
          dsimp only [posLang]
          have hvalid' : 2 * firstFalseIdx z + 1 ≤ z.length ∧
              (unpairWord z).2.length = Wcur.eval (unpairWord z).1.length := hvalid
          rw [ite_eq_left_iff.mpr fun h => False.elim (h hvalid'), decide_eq_true_eq,
            hThresh, hCount]
        · have hNotCond : ¬(2 * k0 + 1 ≤ z.length ∧ z.length - (2 * k0 + 1) = Wcur.eval k0) := by
            intro ⟨h1, h2⟩
            apply hvalid
            refine ⟨h1, ?_⟩
            rw [unpairWord_snd_length_of_valid h1, h2, unpairWord_fst_length_of_valid h1]
          have hZeroCnt : accCountOracle M O Wprev z = 0 := by
            unfold accCountOracle
            have hemp : (Finset.univ.filter fun w : Fin (2 ^ Wz) =>
                M.evalOracle O z (bitsOfFin Wz w) = true) = ∅ := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              unfold OracleWordProg.evalOracle OracleWordProg.evalAnswers OracleWordProg.evalAnswersAux
              simp only [M, PolyBound.eval_const, List.nil_append, WordProg.eval, NatExpr.eval,
                List.drop_zero, firstFalseIdx_pairWord, List.getD_cons_zero, List.getD_cons_succ]
              by_cases h1 : 2 * firstFalseIdx z + 1 ≤ z.length
              · have h2 : z.length - (2 * firstFalseIdx z + 1) ≠ Wcur.eval (firstFalseIdx z) :=
                  fun heq => hNotCond ⟨h1, heq⟩
                simp [h1, h2]
              · simp [h1]
            rw [hemp, Finset.card_empty]
          have hPosT : 0 < natOfBitsMSB (List.ofFn fun i : Fin (Wz + 1) =>
              threshP.eval z [] [i.val]) := by
            have hbit0 : threshP.eval z [] [0] = true := by
              simp only [threshP, WordProg.eval, NatExpr.eval, List.drop_zero, List.getD_cons_zero,
                List.getD_cons_succ]
              by_cases h1 : 2 * firstFalseIdx z + 1 ≤ z.length
              · have h2 : z.length - (2 * firstFalseIdx z + 1) ≠ Wcur.eval (firstFalseIdx z) :=
                  fun heq => hNotCond ⟨h1, heq⟩
                simp [h1, h2]
              · simp [h1]
            have hsplit : (List.ofFn fun i : Fin (Wz + 1) => threshP.eval z [] [i.val]) =
                [true] ++ List.ofFn (fun i : Fin Wz => threshP.eval z [] [i.val + 1]) := by
              apply List.ext_getElem
              · simp
              · intro i _ _
                cases i with
                | zero => simp [hbit0]
                | succ i' => simp
            rw [hsplit, natOfBitsMSB_append]
            simp only [List.length_ofFn, natOfBitsMSB, List.reverse_singleton, natOfBits,
              ↓reduceIte]
            have hpos := Nat.two_pow_pos Wz
            omega
          have hnotV : ¬(2 * firstFalseIdx z + 1 ≤ z.length ∧
              (unpairWord z).2.length = Wcur.eval (unpairWord z).1.length) := hvalid
          simp only [posLang, hnotV, ↓reduceIte, Bool.false_eq_true, false_iff, not_le]
          rw [hZeroCnt]
          exact hPosT
      have hEqXor : C.layerLang (k + 1) hk = fun z => Bool.xor (negLang z) (posLang z) := by
        funext z
        dsimp only [UniformExpTC0.layerLang, negLang, posLang, Wcur, Wprev, ℓ]
        by_cases h1 : 2 * firstFalseIdx z + 1 ≤ z.length ∧
            (unpairWord z).2.length =
              (C.width (⟨k, hk⟩ : Fin d).succ).eval (unpairWord z).1.length
        · have h1' : 2 * firstFalseIdx z + 1 ≤ z.length ∧
              (unpairWord z).2.length =
                (C.width ⟨k + 1, Nat.lt_succ_of_le hk⟩).eval (unpairWord z).1.length := h1
          rw [dite_eq_left_of_eq_true (eq_true h1'),
            ite_eq_left_iff.mpr fun h => False.elim (h h1),
            ite_eq_left_iff.mpr fun h => False.elim (h h1)]
          simp only [UniformExpTC0.evalLayer]
          have hbits : bitsOfFin ((C.width (⟨k, hk⟩ : Fin d).succ).eval (unpairWord z).1.length)
              ⟨natOfBits (unpairWord z).2, h1.2 ▸ natOfBits_lt (unpairWord z).2⟩ =
              (unpairWord z).2 := by
            have hinv : ∀ {m : Nat} (u : Word) (hm : u.length = m),
                bitsOfFin m ⟨natOfBits u, hm ▸ natOfBits_lt u⟩ = u := by
              intro m u hm; subst hm; exact bitsOfFin_natOfBits u
            exact hinv (unpairWord z).2 h1.2
          rw [hbits]
        · have h1' : ¬(2 * firstFalseIdx z + 1 ≤ z.length ∧
              (unpairWord z).2.length =
                (C.width ⟨k + 1, Nat.lt_succ_of_le hk⟩).eval (unpairWord z).1.length) := h1
          simp only [h1, h1', ↓reduceIte, ↓reduceDIte, Bool.false_xor]
      rw [hEqXor]
      exact ⟨O, hO, ppWith_xor_inP hPosPP hNegP⟩

/-- Soundness direction of Allender–Wagner (1993): every `DLOGTIME`-uniform depth-`d`
exponential-size threshold circuit computes a language in `C_d^P` (`InCHLevel d`). -/
theorem inUniformExpTC0_to_inCHLevel (d : Nat) {L : Lang} (h : InUniformExpTC0 d L) :
    InCHLevel d L := by
  obtain ⟨C, hC⟩ := h
  let Wd := C.width ⟨d, Nat.lt_succ_self d⟩
  let f : WordTrans :=
    { outBound := (PolyBound.mk 2 1).add Wd
      outLenExpr := .add (.add (.mul (.const 2) .inLen) (.const 1)) (.poly Wd .inLen)
      outBit :=
        .ite (.neg (.le .inLen (.var 0)))
          (.const true)
          (.ite (.eq (.var 0) .inLen)
            (.const false)
            (.ite (.neg (.le (.add (.mul (.const 2) .inLen) (.const 1)) (.var 0)))
              (.inBit (.sub (.var 0) (.add .inLen (.const 1))))
              (.const false))) }
  have hf : ∀ x : Word, f.eval x = pairWord x (List.replicate (Wd.eval x.length) false) := by
    intro x
    unfold WordTrans.eval
    simp only [f, NatExpr.eval]
    have hle : 2 * x.length + 1 + Wd.eval x.length ≤ ((PolyBound.mk 2 1).add Wd).eval x.length := by
      have h1 := PolyBound.eval_add_ge (PolyBound.mk 2 1) Wd x.length
      have h2 : (PolyBound.mk 2 1).eval x.length = 2 * (x.length + 1) := by simp [PolyBound.eval]
      omega
    apply List.ext_getElem
    · simp [Nat.min_eq_right hle, pairWord_length]
    · intro k _ hk2
      rw [List.getElem_ofFn]
      have hk_get : (pairWord x (List.replicate (Wd.eval x.length) false))[k]'hk2 =
          (pairWord x (List.replicate (Wd.eval x.length) false)).getD k false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [hk_get, getD_pairWord]
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero]
      by_cases h1 : k < x.length
      · have h1' : ¬(x.length ≤ k) := by omega
        simp [h1, h1']
      · have h1' : x.length ≤ k := by omega
        simp only [h1, h1', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
        by_cases h2 : k = x.length
        · simp [h2]
        · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
          by_cases h3 : k < 2 * x.length + 1
          · have h3' : ¬(2 * x.length + 1 ≤ k) := by omega
            simp [h3, h3']
          · have h3' : 2 * x.length + 1 ≤ k := by omega
            simp only [h3, h3', ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
            simp [List.getD_eq_getElem?_getD]
  have hEqL : L = fun x => C.layerLang d (le_refl d) (f.eval x) := by
    funext x
    rw [hf x, ← bitsOfFin_zero (Wd.eval x.length), C.layerLang_pairWord d (le_refl d) x]
    exact (hC x).symm
  rw [hEqL]
  exact chLevel_precomp_trans d (C.layerLang_inCHLevel d (le_refl d)) f (fun _ _ _ => rfl)

/-! ### Completeness Direction: `CH ⊆ DLOGTIME-Uniform exp-TC^0` -/

/-- MSB bit `k` (out of `W + 1` bits) of the strict-majority threshold `2 ^ m / 2 + 1`
(assuming `m ≤ W`). -/
def strictMajBit (W m k : Nat) : Bool :=
  if m = 0 then decide (k = W)
  else if m = 1 then decide (k = W - 1)
  else decide (k = W - (m - 1)) || decide (k = W)

private theorem natOfBitsMSB_single_bit {W p : Nat} (hp : p ≤ W) :
    natOfBitsMSB (List.ofFn fun k : Fin (W + 1) => decide (k.val = W - p)) = 2 ^ p := by
  have hword : (List.ofFn fun k : Fin (W + 1) => decide (k.val = W - p)) =
      List.replicate (W - p) false ++ (true :: List.replicate p false) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < W + 1
    · simp only [List.getElem?_ofFn, hi, ↓reduceDIte]
      by_cases h1 : i < W - p
      · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_replicate]
        simp [h1, show i ≠ W - p by omega]
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
        by_cases h2 : i = W - p
        · subst h2; simp
        · have hsub : i - (W - p) = (i - (W - p + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ, List.getElem?_replicate]
          simp [show i - (W - p + 1) < p by omega, show i ≠ W - p by omega]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [hword, natOfBitsMSB_zeros_append]
  have hcons : true :: List.replicate p false = [true] ++ List.replicate p false := rfl
  rw [hcons, natOfBitsMSB_append]
  have hzero : natOfBitsMSB (List.replicate p false) = 0 := by
    unfold natOfBitsMSB
    rw [List.reverse_replicate, ← bitsOfFin_zero p, natOfBits_bitsOfFin]
  simp only [List.length_replicate, hzero, Nat.add_zero]
  simp [natOfBitsMSB, natOfBits]

private theorem natOfBitsMSB_two_bits {W p : Nat} (hp : 1 ≤ p) (hpW : p ≤ W) :
    natOfBitsMSB (List.ofFn fun k : Fin (W + 1) =>
      decide (k.val = W - p) || decide (k.val = W)) = 2 ^ p + 1 := by
  have hword : (List.ofFn fun k : Fin (W + 1) =>
      decide (k.val = W - p) || decide (k.val = W)) =
      List.replicate (W - p) false ++ (true :: (List.replicate (p - 1) false ++ [true])) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < W + 1
    · simp only [List.getElem?_ofFn, hi, ↓reduceDIte]
      by_cases h1 : i < W - p
      · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_replicate]
        simp [h1, show i ≠ W - p by omega, show i ≠ W by omega]
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
        by_cases h2 : i = W - p
        · subst h2; simp
        · have hsub : i - (W - p) = (i - (W - p + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          by_cases h3 : i < W
          · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
            simp [show i - (W - p + 1) < p - 1 by omega, show i ≠ W - p by omega,
              show i ≠ W by omega]
          · have hW : i = W := by omega
            rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
            simp [hW, show W - (W - p + 1) - (p - 1) = 0 by omega]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [hword, natOfBitsMSB_zeros_append]
  have hsplit : true :: (List.replicate (p - 1) false ++ [true]) =
      ([true] ++ List.replicate (p - 1) false) ++ [true] := rfl
  rw [hsplit, natOfBitsMSB_append, natOfBitsMSB_append]
  have hzero : natOfBitsMSB (List.replicate (p - 1) false) = 0 := by
    unfold natOfBitsMSB
    rw [List.reverse_replicate, ← bitsOfFin_zero (p - 1), natOfBits_bitsOfFin]
  have h1 : natOfBitsMSB [true] = 1 := rfl
  simp only [List.length_cons, List.length_nil, List.length_replicate, hzero, h1, Nat.add_zero,
    Nat.one_mul]
  have hpow : 2 ^ (p - 1) * 2 = 2 ^ p := by
    have : p = (p - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
  omega

/-- Exact value of `strictMajBit` MSB encoding: `2 ^ m / 2 + 1` whenever `m ≤ W`. -/
theorem natOfBitsMSB_strictMajBit {W m : Nat} (hm : m ≤ W) :
    natOfBitsMSB (List.ofFn fun k : Fin (W + 1) => strictMajBit W m k.val) = 2 ^ m / 2 + 1 := by
  unfold strictMajBit
  by_cases hm0 : m = 0
  · subst hm0; simpa using natOfBitsMSB_unit_one W
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.one_ne_zero, ↓reduceIte]
      have := natOfBitsMSB_single_bit (W := W) (p := 1) hm
      simpa using this
    · simp only [hm0, hm1, ↓reduceIte]
      have h2 := natOfBitsMSB_two_bits (W := W) (p := m - 1) (by omega) (by omega)
      rw [h2]
      have hmEq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hmEq, pow_succ]
      omega

/-- Strict majority `2 ^ m < 2 * c` is equivalent to `2 ^ m / 2 + 1 ≤ c`. -/
theorem strict_maj_iff_ge_half_succ (m c : Nat) : 2 ^ m < 2 * c ↔ 2 ^ m / 2 + 1 ≤ c := by
  cases m with
  | zero => simp; omega
  | succ k => rw [pow_succ]; omega

/-- `WordProg` computing `strictMajBit` for `NatExpr`s `Wexpr`, `mExpr`, `kExpr`. -/
def strictMajThreshProg (Wexpr mExpr kExpr : NatExpr) : WordProg :=
  .ite (.eq mExpr (.const 0))
    (.eq kExpr Wexpr)
    (.ite (.eq mExpr (.const 1))
      (.eq kExpr (.sub Wexpr (.const 1)))
      (.disj (.eq kExpr (.sub Wexpr (.sub mExpr (.const 1)))) (.eq kExpr Wexpr)))

/-- Exact evaluation of `strictMajThreshProg`. -/
@[simp] theorem eval_strictMajThreshProg (Wexpr mExpr kExpr : NatExpr) (x w : Word)
    (env : List Nat) :
    (strictMajThreshProg Wexpr mExpr kExpr).eval x w env =
      strictMajBit (Wexpr.eval x w env) (mExpr.eval x w env) (kExpr.eval x w env) := by
  unfold strictMajThreshProg strictMajBit
  simp only [WordProg.eval, NatExpr.eval]
  by_cases h0 : mExpr.eval x w env = 0 <;> by_cases h1 : mExpr.eval x w env = 1 <;>
    simp [h0, h1] <;> rfl

/-- Canonical unary mismatch leaf word for input length `n`, bit position `i < n`, and target bit
`b`: `b :: List.replicate i true ++ List.replicate (n - i) false`. -/
def canonicalMismatchLeaf (n i : Nat) (b : Bool) : Word :=
  b :: (List.replicate i true ++ List.replicate (n - i) false)

private theorem canonicalMismatchLeaf_length {n i : Nat} (hi : i < n) (b : Bool) :
    (canonicalMismatchLeaf n i b).length = n + 1 := by
  simp [canonicalMismatchLeaf]; omega

private theorem firstFalseIdx_canonicalMismatchLeaf_tail {n i : Nat} (hi : i < n) (b : Bool) :
    firstFalseIdx ((canonicalMismatchLeaf n i b).drop 1) = i := by
  simp only [canonicalMismatchLeaf, List.drop_succ_cons, List.drop_zero]
  have hne : n - i = (n - i - 1) + 1 := by omega
  rw [hne, List.replicate_succ]
  have haux : ∀ k v, firstFalseIdx (List.replicate k true ++ false :: v) = k := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; simp [List.replicate_succ, firstFalseIdx, ih v]; omega
  exact haux i _

/-- Taking a prefix strictly longer than `firstFalseIdx l` preserves `firstFalseIdx`. -/
theorem firstFalseIdx_take_of_lt {l : Word} {n : Nat} (h : firstFalseIdx l < n) :
    firstFalseIdx (l.take n) = firstFalseIdx l := by
  induction l generalizing n with
  | nil => simp [firstFalseIdx]
  | cons b bs ih =>
      cases n with
      | zero => omega
      | succ k =>
          cases b with
          | false => rfl
          | true =>
              simp only [List.take_succ_cons, firstFalseIdx] at h ⊢
              rw [ih (by omega)]

/-- Exact correspondence between `(List.range L).takeWhile f` length and `firstFalseIdx`. -/
theorem length_takeWhile_range_eq_firstFalseIdx (L : Nat) (f : Nat → Bool) :
    ((List.range L).takeWhile f).length =
      firstFalseIdx (List.ofFn fun k : Fin L => f k.val) := by
  have hgen : ∀ (a L : Nat), ((List.range' a L).takeWhile f).length =
      firstFalseIdx (List.ofFn fun k : Fin L => f (a + k.val)) := by
    intro a L
    induction L generalizing a with
    | zero => rfl
    | succ k ih =>
        rw [List.range'_succ, List.ofFn_succ]
        cases hf : f a with
        | false => simp [List.takeWhile, firstFalseIdx, hf]
        | true =>
            have hff : firstFalseIdx (f (a + (0 : Fin (k + 1)).val) ::
                List.ofFn fun i : Fin k => f (a + i.succ.val)) =
                1 + firstFalseIdx (List.ofFn fun i : Fin k => f (a + (i.val + 1))) := by
              simp [firstFalseIdx, hf]
            have hstep := ih (a + 1)
            have heq : (List.ofFn fun i : Fin k => f (a + 1 + i.val)) =
                (List.ofFn fun i : Fin k => f (a + (i.val + 1))) := by
              congr 1; funext i; congr 1; omega
            rw [heq] at hstep
            simp only [List.takeWhile, hf, List.length_cons]
            rw [hff, hstep]
            omega
  simpa [List.range_eq_range'] using hgen 0 L

/-- Canonical unary encoding `1^j 0^{Q - j}` of index `j < Q` in width `Q`. -/
def canonicalUnary (Q j : Nat) : Word :=
  List.replicate j true ++ List.replicate (Q - j) false

/-- Length of `canonicalUnary Q j` is `Q` whenever `j < Q`. -/
theorem canonicalUnary_length {Q j : Nat} (hj : j < Q) :
    (canonicalUnary Q j).length = Q := by
  simp [canonicalUnary]; omega

/-- `firstFalseIdx` recovers `j` from `canonicalUnary Q j` whenever `j < Q`. -/
theorem firstFalseIdx_canonicalUnary {Q j : Nat} (hj : j < Q) :
    firstFalseIdx (canonicalUnary Q j) = j := by
  unfold canonicalUnary
  have hne : Q - j = (Q - j - 1) + 1 := by omega
  rw [hne, List.replicate_succ]
  have haux : ∀ k v, firstFalseIdx (List.replicate k true ++ false :: v) = k := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; simp [List.replicate_succ, firstFalseIdx, ih v]; omega
  exact haux j _

/-! ## Section 3: Binary Table Evaluation, `TC^0 ⊆ P`, and Exponential Padding Scaling -/

/-- Exact unary-row division-by-2 table for natural number `m` of row width `B` (`m < B`) and
`R` rows (`j = 0, ..., R - 1`): row `j` is `1^{m / 2^j} 0^{B - m / 2^j}`. -/
def div2Table (m B R : Nat) : Word :=
  List.ofFn fun t : Fin (R * B) => decide (t.val % B < m / 2 ^ (t.val / B))

/-- Length of `div2Table m B R`. -/
@[simp] theorem div2Table_length (m B R : Nat) : (div2Table m B R).length = R * B := by
  simp [div2Table]

/-- Row `j` of `div2Table m B R` has `firstFalseIdx` equal to `m / 2^j` whenever `j < R` and
`m < B`. -/
theorem firstFalseIdx_div2Table_row {m B R j : Nat} (hm : m < B) (hj : j < R) :
    firstFalseIdx (((div2Table m B R).drop (j * B)).take B) = m / 2 ^ j := by
  have hBpos : 0 < B := by omega
  have hdivLe : m / 2 ^ j < B := lt_of_le_of_lt (Nat.div_le_self m _) hm
  have hrow : ((div2Table m B R).drop (j * B)).take B =
      List.replicate (m / 2 ^ j) true ++ List.replicate (B - m / 2 ^ j) false := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, div2Table_length, List.length_append,
        List.length_replicate]
      have hmul : j * B + B ≤ R * B := by
        have h1 : (j + 1) * B ≤ R * B := Nat.mul_le_mul_right B hj
        rw [Nat.succ_mul] at h1; omega
      omega
    · intro c hc1 _
      have hcB : c < B := by
        simp only [List.length_take, List.length_drop, div2Table_length] at hc1
        exact lt_of_lt_of_le hc1 (Nat.min_le_left _ _)
      have hidx : j * B + c < R * B := by
        have h1 : (j + 1) * B ≤ R * B := Nat.mul_le_mul_right B hj
        rw [Nat.succ_mul] at h1; omega
      rw [List.getElem_take, List.getElem_drop]
      simp only [div2Table, List.getElem_ofFn]
      have hmod : (j * B + c) % B = c := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcB]
      have hdiv : (j * B + c) / B = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hcB, Nat.zero_add]
      rw [hmod, hdiv]
      by_cases hlt : c < m / 2 ^ j
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        simp [hlt]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [hlt]
  rw [hrow]
  exact firstFalseIdx_canonicalUnary hdivLe

/-- `Nat.testBit m j` equals `decide (2 * (m / 2 ^ (j + 1)) ≠ m / 2 ^ j)`. -/
theorem testBit_iff_two_mul_div_succ_ne (m j : Nat) :
    m.testBit j = decide (2 * (m / 2 ^ (j + 1)) ≠ m / 2 ^ j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have hmod := Nat.div_add_mod (m / 2 ^ j) 2
  have hlt : (m / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (m / 2 ^ j) % 2 = 1
  · simp [h1]; omega
  · have h0 : (m / 2 ^ j) % 2 = 0 := by omega
    simp [h0]; omega

/-- Dropping `j * B` bits from `div2Table m B R` has `firstFalseIdx` equal to `m / 2^j` directly
(since `m / 2^j < B`, the first `false` occurs inside row `j`). -/
theorem firstFalseIdx_drop_div2Table {m B R j : Nat} (hm : m < B) (hj : j < R) :
    firstFalseIdx ((div2Table m B R).drop (j * B)) = m / 2 ^ j := by
  have hdivLe : m / 2 ^ j < B := lt_of_le_of_lt (Nat.div_le_self m _) hm
  have htk := firstFalseIdx_div2Table_row hm hj
  have hlt : firstFalseIdx ((div2Table m B R).drop (j * B)) < B := by
    have hfalse : ((div2Table m B R).drop (j * B)).getD (m / 2 ^ j) false = false := by
      have hBpos : 0 < B := by omega
      have hidx : j * B + m / 2 ^ j < R * B := by
        have h1 : (j + 1) * B ≤ R * B := Nat.mul_le_mul_right B hj
        rw [Nat.succ_mul] at h1; omega
      simp only [div2Table, List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_eq_getElem (show j * B + m / 2 ^ j <
          (List.ofFn fun t : Fin (R * B) => decide (t.val % B < m / 2 ^ (t.val / B))).length
          by simp [hidx]), Option.getD_some, List.getElem_ofFn]
      have hmod : (j * B + m / 2 ^ j) % B = m / 2 ^ j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdivLe]
      have hdiv : (j * B + m / 2 ^ j) / B = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hdivLe, Nat.zero_add]
      rw [hmod, hdiv]; simp
    have hle : ∀ (l : Word) (k : Nat), l.getD k false = false → firstFalseIdx l ≤ k := by
      intro l
      induction l with
      | nil => intro k _; exact Nat.zero_le k
      | cons a as ih =>
          intro k hk
          cases a with
          | false => exact Nat.zero_le k
          | true =>
              cases k with
              | zero => cases hk
              | succ k' =>
                  simp only [firstFalseIdx]
                  have := ih k' hk; omega
    exact lt_of_le_of_lt (hle _ _ hfalse) hdivLe
  rw [← firstFalseIdx_take_of_lt hlt, htk]

/-- `WordProg` building `div2Table m B R` in the witness tape (with `m = mE`, `B = bE`, `R = rE`,
assuming `m < B` and `R * B ≤ tblBnd.eval |x|`) and running `body` with `in = x`,
`wit = div2Table m B R`, and `env = B :: R :: m :: env`. -/
def withDiv2Table (tblBnd : PolyBound) (mE bE rE : NatExpr) (body : WordProg) : WordProg :=
  .letNat mE
    (.letNat (rE.shift 1)
      (.letNat ((bE.shift 1).shift 1)
        (.subSlice (.const 0) .inLen (.const 0) (.const 0)
          (.iterWit tblBnd (.mul (.var 1) (.var 0))
            (.letNat (.sub .witLen (.const 1))
              (.ite (.eq (.div (.var 0) (.var 1)) (.const 0))
                (.neg (.le (.var 3) (.var 0)))
                (.conj
                  (.neg (.le (.var 1) (.add (.mul (.const 2) (.mod (.var 0) (.var 1))) (.const 1))))
                  (.witBit (.add (.const 1)
                    (.add (.mul (.sub (.div (.var 0) (.var 1)) (.const 1)) (.var 1))
                      (.add (.mul (.const 2) (.mod (.var 0) (.var 1))) (.const 1))))))))
            (.subSlice (.const 0) .inLen (.const 1) (.sub .witLen (.const 1)) body)))))

/-- Exact semantics of `withDiv2Table`: passes `div2Table m B R` as witness tape to `body`
with `env' = B :: R :: m :: env`. -/
theorem eval_withDiv2Table (tblBnd : PolyBound) (mE bE rE : NatExpr)
    (body : WordProg) (x w : Word) (env : List Nat)
    (hm : mE.eval x w env < bE.eval x w env)
    (hTbl : rE.eval x w env * bE.eval x w env ≤ tblBnd.eval x.length) :
    let m := mE.eval x w env
    let B := bE.eval x w env
    let R := rE.eval x w env
    (withDiv2Table tblBnd mE bE rE body).eval x w env =
      body.eval x (div2Table m B R) (B :: R :: m :: env) := by
  intro m B R
  have hBpos : 0 < B := by omega
  simp only [withDiv2Table, WordProg.eval, NatExpr.eval, NatExpr.eval_shift_one,
    List.getD_cons_zero, List.getD_cons_succ, List.drop_zero, List.take_length, List.take_zero,
    List.length_nil, Nat.add_zero]
  have hmin : min (tblBnd.eval x.length) (R * B) = R * B := Nat.min_eq_right hTbl
  set stepFn : Word → Bool := fun a =>
    let t := (pairWord [] a).length - 1
    if decide (t / B = 0) = true then !decide (m ≤ t)
    else !decide (B ≤ 2 * (t % B) + 1) &&
      (pairWord [] a).getD (1 + ((t / B - 1) * B + (2 * (t % B) + 1))) false
  have hprefix : ∀ (k : Nat), k ≤ R * B →
      runIterWit stepFn k [] = (div2Table m B R).take k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hstep : runIterWit stepFn (k + 1) [] =
            runIterWit stepFn k [] ++ [stepFn (runIterWit stepFn k [])] := by
          have hgen : ∀ (f : Word → Bool) (n : Nat) (acc : Word),
              runIterWit f (n + 1) acc = runIterWit f n acc ++ [f (runIterWit f n acc)] := by
            intro f n
            induction n with
            | zero => intro acc; rfl
            | succ n ihn => intro acc; exact ihn (acc ++ [f acc])
          exact hgen stepFn k []
        rw [hstep, hprev, List.take_succ_eq_append_getElem (by simp; omega)]
        congr 1
        simp only [List.cons.injEq, and_true]
        set acc := (div2Table m B R).take k
        have haccLen : acc.length = k := by simp [acc]; omega
        have hpEmpty : pairWord [] acc = false :: acc := rfl
        have hpwLen : (pairWord [] acc).length - 1 = k := by simp [hpEmpty, haccLen]
        simp only [stepFn, hpwLen, div2Table, List.getElem_ofFn]
        by_cases hq0 : k / B = 0
        · have hkB : k < B := by
            by_contra hge
            have : 1 ≤ k / B := (Nat.le_div_iff_mul_le hBpos).mpr (by omega)
            omega
          simp only [hq0, decide_true, ↓reduceIte, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hkB]
          by_cases hkm : k < m
          · simp [hkm, show ¬ m ≤ k by omega]
          · simp [hkm, show m ≤ k by omega]
        · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
          set j := k / B
          set c := k % B
          have hcB : c < B := Nat.mod_lt k hBpos
          have hjPos : 1 ≤ j := Nat.pos_of_ne_zero hq0
          have hjEq : j = (j - 1) + 1 := by omega
          by_cases h2c : 2 * c + 1 < B
          · have hltK : (j - 1) * B + (2 * c + 1) < k := by
              have h1 := Nat.div_add_mod k B
              have h2 : (j - 1) * B + B = j * B := by
                rw [← Nat.succ_mul, show (j - 1).succ = j by omega]
              have h3 : B * (k / B) = j * B := Nat.mul_comm B j
              omega
            have hltRB : (j - 1) * B + (2 * c + 1) < R * B := lt_trans hltK hk
            have haccGet : (pairWord [] acc).getD (1 + ((j - 1) * B + (2 * c + 1))) false =
                decide (2 * c + 1 < m / 2 ^ (j - 1)) := by
              have hconsGet : (pairWord [] acc).getD (1 + ((j - 1) * B + (2 * c + 1))) false =
                  acc.getD ((j - 1) * B + (2 * c + 1)) false := by
                rw [hpEmpty, show 1 + ((j - 1) * B + (2 * c + 1)) =
                  ((j - 1) * B + (2 * c + 1)) + 1 by omega]
                rfl
              rw [hconsGet]
              simp only [acc, List.getD_eq_getElem?_getD, List.getElem?_take, hltK, ↓reduceIte,
                div2Table, List.getElem?_eq_getElem (show (j - 1) * B + (2 * c + 1) <
                  (List.ofFn fun t : Fin (R * B) => decide (t.val % B < m / 2 ^ (t.val / B))).length
                  by simp [hltRB]),
                Option.getD_some, List.getElem_ofFn]
              have hmod' : ((j - 1) * B + (2 * c + 1)) % B = 2 * c + 1 := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2c]
              have hdiv' : ((j - 1) * B + (2 * c + 1)) / B = j - 1 := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt h2c, Nat.zero_add]
              rw [hmod', hdiv']
            rw [haccGet]
            simp only [show ¬ B ≤ 2 * c + 1 by omega, decide_false, Bool.not_false, Bool.true_and]
            have hdiv2 : m / 2 ^ j = (m / 2 ^ (j - 1)) / 2 := by
              conv_lhs => rw [hjEq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
            rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hdiv2]
            omega
          · have hgeB : B ≤ 2 * c + 1 := by omega
            simp only [hgeB, decide_true, Bool.not_true, Bool.false_and]
            have hdivLe : m / 2 ^ (j - 1) < B := lt_of_le_of_lt (Nat.div_le_self m _) hm
            have hdiv2 : m / 2 ^ j = (m / 2 ^ (j - 1)) / 2 := by
              conv_lhs => rw [hjEq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
            have hnotLt : ¬ c < m / 2 ^ j := by rw [hdiv2]; omega
            simp [hnotLt]
  have hfull := hprefix (R * B) (le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  change body.eval x (((pairWord [] (runIterWit stepFn (min (tblBnd.eval x.length) (R * B)) [])).drop 1).take
    ((pairWord [] (runIterWit stepFn (min (tblBnd.eval x.length) (R * B)) [])).length - 1))
    (B :: R :: m :: env) = _
  rw [hmin, hfull]
  have hstrip : ((pairWord [] (div2Table m B R)).drop 1).take
      ((pairWord [] (div2Table m B R)).length - 1) = div2Table m B R := by
    change (div2Table m B R).take ((div2Table m B R).length) = div2Table m B R
    exact List.take_length
  rw [hstrip]

/-- Compute bit `j` (`m.testBit j`) using `withDiv2Table` (requires `m < B` and `j + 1 < R`). -/
def testBitProg (tblBnd : PolyBound) (mE bE rE jE : NatExpr) : WordProg :=
  .letNat jE
    (withDiv2Table tblBnd (mE.shift 1) (bE.shift 1) (rE.shift 1)
      (.neg (.eq
        (.mul (.const 2) (.firstFalseWit (.mul (.add (.var 3) (.const 1)) (.var 0))))
        (.firstFalseWit (.mul (.var 3) (.var 0))))))

/-- Exact semantics of `testBitProg`: evaluates to `m.testBit j`. -/
theorem eval_testBitProg (tblBnd : PolyBound) (mE bE rE jE : NatExpr)
    (x w : Word) (env : List Nat)
    (hm : mE.eval x w env < bE.eval x w env)
    (hj : jE.eval x w env + 1 < rE.eval x w env)
    (hTbl : rE.eval x w env * bE.eval x w env ≤ tblBnd.eval x.length) :
    (testBitProg tblBnd mE bE rE jE).eval x w env = (mE.eval x w env).testBit (jE.eval x w env) := by
  unfold testBitProg
  simp only [WordProg.eval]
  rw [eval_withDiv2Table tblBnd (mE.shift 1) (bE.shift 1) (rE.shift 1) _ x w (jE.eval x w env :: env)
    (by simpa using hm) (by simpa using hTbl)]
  simp only [WordProg.eval, NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [firstFalseIdx_drop_div2Table hm hj, firstFalseIdx_drop_div2Table hm (by omega),
    testBit_iff_two_mul_div_succ_ne]
  by_cases h : 2 * (mE.eval x w env / 2 ^ (jE.eval x w env + 1)) =
      mE.eval x w env / 2 ^ jE.eval x w env <;> simp [h]

/-- Exact `k`-th bit of `bitsOfFin m x` equals `x.val.testBit k` for `k < m`. -/
theorem bitsOfFin_getElem? (m : Nat) (x : Fin (2 ^ m)) {k : Nat} (hk : k < m) :
    (bitsOfFin m x)[k]? = some (x.val.testBit k) := by
  simp [bitsOfFin, hk]

/-- `NatExpr` computing `e ^ k` via repeated `.mul`. -/
def NatExpr.powConst (e : NatExpr) : Nat → NatExpr
  | 0 => .const 1
  | k + 1 => .mul e (NatExpr.powConst e k)

/-- Exact semantics of `NatExpr.powConst`. -/
@[simp] theorem NatExpr.eval_powConst (e : NatExpr) (k : Nat) (x w : Word) (env : List Nat) :
    (NatExpr.powConst e k).eval x w env = (e.eval x w env) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [NatExpr.powConst, NatExpr.eval, ih, pow_succ']

/-- `WordProg` running `p.eval0 (bitsOfNat x.length) w` on input `x` and witness `w`. -/
def WordProg.onBitsOfNatInLen (p : WordProg) : WordProg :=
  let tblBnd : PolyBound := (PolyBound.mk 3 1).mul PolyBound.idPlusOne
  .buildWit (PolyBound.mk 6 1)
    (.add (.mul (.const 2) (.add (.log2 .inLen) (.const 1))) (.add (.const 1) .witLen))
    (.ite (.neg (.le (.add (.log2 .inLen) (.const 1)) (.var 0)))
      (.const true)
      (.ite (.eq (.var 0) (.add (.log2 .inLen) (.const 1)))
        (.const false)
        (.ite (.neg (.le (.add (.mul (.const 2) (.add (.log2 .inLen) (.const 1))) (.const 1)) (.var 0)))
          (testBitProg tblBnd .inLen (.add .inLen (.const 1)) (.add (.log2 .inLen) (.const 3))
            (.sub (.var 0) (.add (.log2 .inLen) (.const 2))))
          (.witBit (.sub (.var 0) (.add (.mul (.const 2) (.add (.log2 .inLen) (.const 1))) (.const 1)))))))
    (.swapWords
      (.subSlice (.const 0) .inLen (.const 0) (.const 0)
        (.withEnv0 (.unpackPairInClean p))))

/-- Exact semantics of `WordProg.onBitsOfNatInLen`. -/
@[simp] theorem WordProg.eval_onBitsOfNatInLen (p : WordProg) (x w : Word) (env : List Nat) :
    (WordProg.onBitsOfNatInLen p).eval x w env = p.eval0 (bitsOfNat x.length) w := by
  set n := x.length
  set L := Nat.log 2 n + 1
  set bn := bitsOfNat n
  have hbnLen : bn.length = L := bitsOfNat_length n
  have hLogLe : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  set tblBnd : PolyBound := (PolyBound.mk 3 1).mul PolyBound.idPlusOne
  have hTbl : (Nat.log 2 n + 3) * (n + 1) ≤ tblBnd.eval n := by
    rw [PolyBound.eval_mul_eq, PolyBound.eval_idPlusOne]
    have h31 : (PolyBound.mk 3 1).eval n = 3 * (n + 1) := by simp [PolyBound.eval]
    rw [h31]
    exact Nat.mul_le_mul_right (n + 1) (by omega)
  have hlenEq : min ((PolyBound.mk 6 1).eval (n + w.length)) (2 * L + (1 + w.length)) =
      2 * L + (1 + w.length) := by
    have h61 : (PolyBound.mk 6 1).eval (n + w.length) = 6 * (n + w.length + 1) := by
      simp [PolyBound.eval]
    omega
  set bitP : WordProg :=
    .ite (.neg (.le (.add (.log2 .inLen) (.const 1)) (.var 0)))
      (.const true)
      (.ite (.eq (.var 0) (.add (.log2 .inLen) (.const 1)))
        (.const false)
        (.ite (.neg (.le (.add (.mul (.const 2) (.add (.log2 .inLen) (.const 1))) (.const 1)) (.var 0)))
          (testBitProg tblBnd .inLen (.add .inLen (.const 1)) (.add (.log2 .inLen) (.const 3))
            (.sub (.var 0) (.add (.log2 .inLen) (.const 2))))
          (.witBit (.sub (.var 0) (.add (.mul (.const 2) (.add (.log2 .inLen) (.const 1))) (.const 1))))))
  have hbuilt : (List.ofFn fun k : Fin (min ((PolyBound.mk 6 1).eval (n + w.length))
      (2 * L + (1 + w.length))) => bitP.eval x w (k.val :: env)) = pairWord bn w := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlenEq, pairWord_length, hbnLen]; omega
    · intro k hk1 hk2
      rw [List.getElem_ofFn]
      have hkLt : k < 2 * L + (1 + w.length) := by rw [List.length_ofFn, hlenEq] at hk1; exact hk1
      have hk_get : (pairWord bn w)[k]'hk2 = (pairWord bn w).getD k false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [hk_get, getD_pairWord, hbnLen]
      simp only [bitP, WordProg.eval, NatExpr.eval, List.getD_cons_zero]
      have hLdef : Nat.log 2 x.length + 1 = L := rfl
      rw [hLdef]
      by_cases h1 : k < L
      · simp [h1, show ¬ L ≤ k by omega]
      · by_cases h2 : k = L
        · subst h2; simp
        · by_cases h3 : k < 2 * L + 1
          · simp only [h1, h2, h3, show L ≤ k by omega, show ¬ 2 * L + 1 ≤ k by omega,
              decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte]
            have hidxLt : k - (L + 1) < L := by omega
            have htb := eval_testBitProg tblBnd .inLen (.add .inLen (.const 1))
              (.add (.log2 .inLen) (.const 3)) (.sub (.var 0) (.add (.log2 .inLen) (.const 2)))
              x w (k :: env) (by simp [NatExpr.eval])
              (by simp [NatExpr.eval]; dsimp only [n, L] at hidxLt; omega)
              (by simpa [NatExpr.eval] using hTbl)
            rw [htb]
            simp only [NatExpr.eval, List.getD_cons_zero]
            have hsub : k - (Nat.log 2 n + 2) = k - (L + 1) := by omega
            rw [hsub, List.getD_eq_getElem?_getD]
            have hb := bitsOfFin_getElem? L ⟨n, Nat.lt_pow_succ_log_self (by decide) n⟩ hidxLt
            change n.testBit (k - (L + 1)) = (bitsOfFin L ⟨n, _⟩)[k - (L + 1)]?.getD false
            rw [hb]; rfl
          · simp [h1, h2, h3, show L ≤ k by omega, show 2 * L + 1 ≤ k by omega]
  change (WordProg.unpackPairInClean p).eval
      (((List.ofFn fun k : Fin (min ((PolyBound.mk 6 1).eval (n + w.length))
        (2 * L + (1 + w.length))) => bitP.eval x w (k.val :: env)).drop 0).take
        (List.ofFn fun k : Fin (min ((PolyBound.mk 6 1).eval (n + w.length))
        (2 * L + (1 + w.length))) => bitP.eval x w (k.val :: env)).length)
      ((x.drop 0).take 0) [] = p.eval0 bn w
  rw [hbuilt, List.drop_zero, List.drop_zero, List.take_length, List.take_zero]
  exact WordProg.eval_unpackPairInClean p bn w [] []

private def tc0SizeExpr (c : Nat) : NatExpr :=
  NatExpr.powConst (.mul (.const 2) (.pow2Log .inLen)) c

private theorem eval_tc0SizeExpr (c : Nat) (x w : Word) (env : List Nat) :
    (tc0SizeExpr c).eval x w env = 2 ^ (c * (Nat.log 2 x.length + 1)) := by
  simp only [tc0SizeExpr, NatExpr.eval_powConst, NatExpr.eval]
  rw [← pow_succ', ← Nat.pow_mul, Nat.mul_comm]

private def tc0SizeBnd (c : Nat) : PolyBound := PolyBound.mk (2 ^ c) c

private theorem tc0SizeBnd_ge (c n : Nat) :
    2 ^ (c * (Nat.log 2 n + 1)) ≤ (tc0SizeBnd c).eval n :=
  two_pow_mul_log_le_poly c n

private def tc0TblBnd (c : Nat) : PolyBound :=
  (PolyBound.mk (c + 3) 1).mul ((tc0SizeBnd c).add (PolyBound.const 2))

private theorem tc0TblBnd_ge (c n : Nat) :
    (c * (Nat.log 2 n + 1) + 3) * (2 ^ (c * (Nat.log 2 n + 1)) + 2) ≤ (tc0TblBnd c).eval n := by
  unfold tc0TblBnd
  rw [PolyBound.eval_mul_eq]
  have h1 : c * (Nat.log 2 n + 1) + 3 ≤ (PolyBound.mk (c + 3) 1).eval n := by
    have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hp : (PolyBound.mk (c + 3) 1).eval n = (c + 3) * (n + 1) := by simp [PolyBound.eval]
    rw [hp]
    calc c * (Nat.log 2 n + 1) + 3 ≤ c * (n + 1) + 3 * (n + 1) := by
          have := Nat.mul_le_mul_left c (show Nat.log 2 n + 1 ≤ n + 1 by omega)
          omega
      _ = (c + 3) * (n + 1) := (Nat.add_mul c 3 (n + 1)).symm
  have h2 : 2 ^ (c * (Nat.log 2 n + 1)) + 2 ≤ ((tc0SizeBnd c).add (PolyBound.const 2)).eval n := by
    have hadd := PolyBound.eval_add_ge (tc0SizeBnd c) (PolyBound.const 2) n
    rw [PolyBound.eval_const] at hadd
    have hs := tc0SizeBnd_ge c n
    omega
  exact Nat.mul_le_mul h1 h2

private def tc0BitsProg (c : Nat) (mE : NatExpr) (body : WordProg) : WordProg :=
  .buildWit (PolyBound.mk (c + 1) 1) (.mul (.const c) (.add (.log2 .inLen) (.const 1)))
    (testBitProg (tc0TblBnd c) (mE.shift 1) (.add (tc0SizeExpr c) (.const 2))
      (.add (.mul (.const c) (.add (.log2 .inLen) (.const 1))) (.const 3)) (.var 0))
    body

private theorem eval_tc0BitsProg (c : Nat) (mE : NatExpr) (body : WordProg) (x w : Word)
    (env : List Nat) (v : Fin (2 ^ (c * (Nat.log 2 x.length + 1))))
    (hv : mE.eval x w env = v.val) :
    (tc0BitsProg c mE body).eval x w env =
      body.eval x (bitsOfFin (c * (Nat.log 2 x.length + 1)) v) env := by
  let n := x.length
  let W := c * (Nat.log 2 n + 1)
  have hm : mE.eval x w env < 2 ^ W := hv ▸ v.isLt
  have hWle : W ≤ (PolyBound.mk (c + 1) 1).eval (n + w.length) := by
    have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hp : (PolyBound.mk (c + 1) 1).eval (n + w.length) = (c + 1) * (n + w.length + 1) := by
      simp [PolyBound.eval]
    rw [hp]
    calc c * (Nat.log 2 n + 1) ≤ c * (n + w.length + 1) :=
          Nat.mul_le_mul_left c (by omega)
      _ ≤ (c + 1) * (n + w.length + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold tc0BitsProg
  simp only [WordProg.eval, NatExpr.eval]
  apply congrArg (fun w' => body.eval x w' env)
  have hmin : min ((PolyBound.mk (c + 1) 1).eval (x.length + w.length))
      (c * (Nat.log 2 x.length + 1)) = W := Nat.min_eq_right hWle
  apply List.ext_getElem
  · rw [List.length_ofFn, bitsOfFin_length, hmin]
  · intro k hk1 _
    have hk : k < W := by rw [List.length_ofFn, hmin] at hk1; exact hk1
    rw [List.getElem_ofFn]
    have htb := eval_testBitProg (tc0TblBnd c) (mE.shift 1) (.add (tc0SizeExpr c) (.const 2))
      (.add (.mul (.const c) (.add (.log2 .inLen) (.const 1))) (.const 3)) (.var 0)
      x w (k :: env)
      (by simp [NatExpr.eval, eval_tc0SizeExpr]; dsimp only [W, n] at hm; omega)
      (by simp [NatExpr.eval]; dsimp only [W, n] at hk; omega)
      (by simpa [NatExpr.eval, eval_tc0SizeExpr] using tc0TblBnd_ge c n)
    have htb' : (testBitProg (tc0TblBnd c) (mE.shift 1) (.add (tc0SizeExpr c) (.const 2))
        (.add (.mul (.const c) (.add (.log2 .inLen) (.const 1))) (.const 3)) (.var 0)).eval
        x w (k :: env) = v.val.testBit k := by
      simpa [NatExpr.eval, hv] using htb
    rw [htb']
    simp [bitsOfFin]

private def tc0LeafIdxBitAt (c0 : Nat) (leafIdxBit : WordProg) (kE : NatExpr) : WordProg :=
  .buildWit (PolyBound.mk (c0 + 3) 1) (.add .witLen kE)
    (.ite (.neg (.le .witLen (.var 0))) (.witBit (.var 0)) (.const true))
    (WordProg.onBitsOfNatInLen leafIdxBit)

private def tc0Layer0Prog {d : Nat} (C : UniformTC0 d) : WordProg :=
  let c0 := C.widthMul ⟨0, Nat.zero_lt_succ d⟩
  tc0BitsProg c0 (.var 0)
    (.ite (WordProg.onBitsOfNatInLen C.leafKind)
      (.xor (WordProg.onBitsOfNatInLen C.leafVal)
        (WordProg.anyRange PolyBound.idPlusOne .inLen
          (.conj (.inBit (.var 0))
            (WordProg.allRange (PolyBound.mk 2 1) (.add (.log2 .inLen) (.const 1))
              (.neg (.xor
                (testBitProg (tc0TblBnd 1) (.var 1) (.add .inLen (.const 2))
                  (.add (.log2 .inLen) (.const 3)) (.var 0))
                (tc0LeafIdxBitAt c0 C.leafIdxBit (.var 0))))))))
      (WordProg.onBitsOfNatInLen C.leafVal))

private theorem eval_tc0Layer0Prog {d : Nat} (C : UniformTC0 d) (x : Word)
    (g : Fin (2 ^ (C.widthMul ⟨0, Nat.zero_lt_succ d⟩ * (Nat.log 2 x.length + 1)))) :
    (tc0Layer0Prog C).eval x [] [g.val] = C.evalLayer x 0 (Nat.zero_le d) g := by
  let c0 := C.widthMul ⟨0, Nat.zero_lt_succ d⟩
  let n := x.length
  let W0 := c0 * (Nat.log 2 n + 1)
  let gW := bitsOfFin W0 g
  have hgLen : gW.length = W0 := bitsOfFin_length _ _
  have hIdxBitEval : ∀ (j : Nat) (envTail : List Nat), j < Nat.log 2 n + 1 →
      (tc0LeafIdxBitAt c0 C.leafIdxBit (.var 0)).eval x gW (j :: envTail) =
        C.leafIdxBit.eval0 (bitsOfNat n) (gW ++ List.replicate j true) := by
    intro j envTail hj
    have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hBnd : W0 + j ≤ (PolyBound.mk (c0 + 3) 1).eval (x.length + W0) := by
      have hp : (PolyBound.mk (c0 + 3) 1).eval (x.length + W0) = (c0 + 3) * (n + W0 + 1) := by
        simp [PolyBound.eval, n]
      rw [hp]
      have h1 : W0 ≤ c0 * (n + 1) := Nat.mul_le_mul_left c0 (by omega)
      have h2 : (c0 + 3) * (n + W0 + 1) ≥ (c0 + 1) * (n + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : (c0 + 1) * (n + 1) = c0 * (n + 1) + 1 * (n + 1) := Nat.add_mul c0 1 (n + 1)
      omega
    simp only [tc0LeafIdxBitAt, WordProg.eval, NatExpr.eval, List.getD_cons_zero,
      WordProg.eval_onBitsOfNatInLen]
    congr 1
    have hmin : min ((PolyBound.mk (c0 + 3) 1).eval (x.length + gW.length)) (gW.length + j) =
        W0 + j := by
      rw [hgLen, Nat.min_eq_right hBnd]
    apply List.ext_getElem
    · rw [List.length_ofFn, hmin, List.length_append, hgLen, List.length_replicate]
    · intro t ht1 _
      have ht : t < W0 + j := by rw [List.length_ofFn, hmin] at ht1; exact ht1
      rw [List.getElem_ofFn]
      change (if (!decide (gW.length ≤ t)) = true then gW.getD t false else true) = _
      by_cases hlt : t < W0
      · rw [List.getElem_append_left (by simp [hgLen, hlt])]
        simp only [hgLen, show ¬ W0 ≤ t by omega, decide_false, Bool.not_false, ↓reduceIte,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show t < gW.length by omega), Option.getD_some]
      · rw [List.getElem_append_right (by simp [hgLen]; omega), List.getElem_replicate]
        simp only [hgLen, show W0 ≤ t by omega, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
  dsimp only [UniformTC0.evalLayer, UniformTC0.leafLit, UniformTC0.layerBits, tc0Layer0Prog]
  rw [eval_tc0BitsProg c0 (.var 0) _ x [] [g.val] g rfl]
  simp only [WordProg.eval, WordProg.eval_onBitsOfNatInLen]
  cases hknd : C.leafKind.eval0 (bitsOfNat n) gW with
  | false => simp [LeafLit.eval, c0]
  | true =>
      simp only [↓reduceIte]
      set idxBits : Word := List.ofFn fun k : Fin (Nat.log 2 n + 1) =>
        C.leafIdxBit.eval0 (bitsOfNat n) (gW ++ List.replicate k.val true)
      set idx := natOfBits idxBits
      have hAny : (WordProg.anyRange PolyBound.idPlusOne .inLen
          (.conj (.inBit (.var 0))
            (WordProg.allRange (PolyBound.mk 2 1) (.add (.log2 .inLen) (.const 1))
              (.neg (.xor
                (testBitProg (tc0TblBnd 1) (.var 1) (.add .inLen (.const 2))
                  (.add (.log2 .inLen) (.const 3)) (.var 0))
                (tc0LeafIdxBitAt c0 C.leafIdxBit (.var 0))))))).eval x gW [g.val] =
          x.getD idx false := by
        rw [Bool.eq_iff_iff, WordProg.eval_anyRange]
        have hEqIdx : ∀ (i : Nat), i < n →
            ((WordProg.allRange (PolyBound.mk 2 1) (.add (.log2 .inLen) (.const 1))
              (.neg (.xor
                (testBitProg (tc0TblBnd 1) (.var 1) (.add .inLen (.const 2))
                  (.add (.log2 .inLen) (.const 3)) (.var 0))
                (tc0LeafIdxBitAt c0 C.leafIdxBit (.var 0))))).eval x gW [i, g.val] = true ↔
              i = idx) := by
          intro i hi
          rw [WordProg.eval_allRange]
          have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
          have hAllB : Nat.log 2 n + 1 ≤ (PolyBound.mk 2 1).eval (n + W0) := by
            have : (PolyBound.mk 2 1).eval (n + W0) = 2 * (n + W0 + 1) := by simp [PolyBound.eval]
            omega
          have hTbl1 : (Nat.log 2 n + 3) * (n + 2) ≤ (tc0TblBnd 1).eval n := by
            have h1 := tc0TblBnd_ge 1 n
            have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
            have h3 : 1 * (Nat.log 2 n + 1) = Nat.log 2 n + 1 := Nat.one_mul _
            rw [h3] at h1
            exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h1
          have hiLt2 : i < 2 ^ (Nat.log 2 n + 1) :=
            lt_trans hi (Nat.lt_pow_succ_log_self (by decide) n)
          have hBitEq : ∀ j < Nat.log 2 n + 1,
              ((WordProg.neg (.xor
                (testBitProg (tc0TblBnd 1) (.var 1) (.add .inLen (.const 2))
                  (.add (.log2 .inLen) (.const 3)) (.var 0))
                (tc0LeafIdxBitAt c0 C.leafIdxBit (.var 0)))).eval x gW [j, i, g.val] = true) ↔
              i.testBit j = idxBits.getD j false := by
            intro j hj
            simp only [WordProg.eval, Bool.not_eq_true']
            have htb := eval_testBitProg (tc0TblBnd 1) (.var 1) (.add .inLen (.const 2))
              (.add (.log2 .inLen) (.const 3)) (.var 0) x gW [j, i, g.val]
              (by simp [NatExpr.eval]; dsimp only [n] at hi; omega)
              (by simp [NatExpr.eval]; dsimp only [n] at hj; omega)
              (by simpa [NatExpr.eval] using hTbl1)
            have htb' : (testBitProg (tc0TblBnd 1) (.var 1) (.add .inLen (.const 2))
                (.add (.log2 .inLen) (.const 3)) (.var 0)).eval x gW [j, i, g.val] =
                i.testBit j := by
              simpa [NatExpr.eval] using htb
            rw [htb', hIdxBitEval j [i, g.val] hj]
            simp only [idxBits, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show j < (List.ofFn fun k : Fin (Nat.log 2 n + 1) =>
                C.leafIdxBit.eval0 (bitsOfNat n) (gW ++ List.replicate k.val true)).length
                by simp [hj]), Option.getD_some, List.getElem_ofFn]
            cases i.testBit j <;>
              cases C.leafIdxBit.eval0 (bitsOfNat n) (gW ++ List.replicate j true) <;> simp
          constructor
          · intro hall
            have hlist : bitsOfFin (Nat.log 2 n + 1) ⟨i, hiLt2⟩ = idxBits := by
              apply List.ext_getElem?
              intro j
              by_cases hj : j < Nat.log 2 n + 1
              · rw [bitsOfFin_getElem? _ _ hj]
                have h1 := (hBitEq j hj).mp (hall j (by simpa [hgLen] using lt_of_lt_of_le hj hAllB)
                  (by simpa [NatExpr.eval] using hj))
                rw [h1, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show j < idxBits.length by simp [idxBits, hj]),
                  Option.getD_some]
              · rw [List.getElem?_eq_none (by simp; omega),
                  List.getElem?_eq_none (by simp [idxBits]; omega)]
            have := congrArg natOfBits hlist
            simpa [idx] using this
          · intro heq j _ hj
            simp only [NatExpr.eval] at hj
            rw [hBitEq j hj]
            have hlist : bitsOfFin (Nat.log 2 n + 1) ⟨i, hiLt2⟩ = idxBits := by
              have hlenIdx : idxBits.length = Nat.log 2 n + 1 := by simp [idxBits]
              have hinv : ∀ {m' : Nat} (v : Word) (hm : v.length = m'),
                  bitsOfFin m' ⟨natOfBits v, hm ▸ natOfBits_lt v⟩ = v := by
                intro m' v hm; subst hm; exact bitsOfFin_natOfBits v
              have hfin : (⟨i, hiLt2⟩ : Fin (2 ^ (Nat.log 2 n + 1))) =
                  ⟨natOfBits idxBits, hlenIdx ▸ natOfBits_lt idxBits⟩ := Fin.ext heq
              rw [hfin]
              exact hinv idxBits hlenIdx
            have hb := bitsOfFin_getElem? (Nat.log 2 n + 1) ⟨i, hiLt2⟩ hj
            rw [hlist] at hb
            simp [List.getD_eq_getElem?_getD, hb]
        constructor
        · rintro ⟨i, _, hi, hboth⟩
          simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, Bool.and_eq_true] at hboth hi
          have heq := (hEqIdx i hi).mp hboth.2
          rw [← heq]; exact hboth.1
        · intro hxTrue
          have hidxLt : idx < n := by
            by_contra hge
            have hnone : x[idx]? = none := List.getElem?_eq_none (by omega)
            simp [List.getD_eq_getElem?_getD, hnone] at hxTrue
          refine ⟨idx, ?_, by simpa [NatExpr.eval] using hidxLt, ?_⟩
          · rw [PolyBound.eval_idPlusOne]; omega
          · simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, Bool.and_eq_true]
            exact ⟨hxTrue, (hEqIdx idx hidxLt).mpr rfl⟩
      rw [hAny]
      cases C.leafVal.eval0 (bitsOfNat n) gW <;> simp [LeafLit.eval]

private def tc0EdgeGH (cHi cLo : Nat) (edgeP : WordProg) : WordProg :=
  .buildWit (PolyBound.mk (cHi + cLo + 2) 1)
    (.add (.mul (.const cHi) (.add (.log2 .inLen) (.const 1)))
      (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))))
    (.ite (.neg (.le (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))) (.var 0)))
      (testBitProg (tc0TblBnd cHi) (.var 3) (.add (tc0SizeExpr cHi) (.const 2))
        (.add (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))) (.const 3)) (.var 0))
      (testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
        (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
        (.sub (.var 0) (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))))))
    (WordProg.onBitsOfNatInLen edgeP)

private def tc0ThreshBitAt (cHi cLo : Nat) (threshBitP : WordProg) (kE : NatExpr) : WordProg :=
  .buildWit (PolyBound.mk (cHi + cLo + 3) 1) (.add .witLen kE)
    (.ite (.neg (.le .witLen (.var 0))) (.witBit (.var 0)) (.const true))
    (WordProg.onBitsOfNatInLen threshBitP)

private def tc0LayerStepProg {d : Nat} (C : UniformTC0 d) (ℓ : Fin d) (prevP : WordProg) :
    WordProg :=
  let cHi := C.widthMul ℓ.succ
  let cLo := C.widthMul ℓ.castSucc
  .xor
    (tc0BitsProg cHi (.var 0) (WordProg.onBitsOfNatInLen (C.gateNeg ℓ)))
    (WordProg.anyRange ((tc0SizeBnd cLo).add (PolyBound.const 1))
      (.add (tc0SizeExpr cLo) (.const 1))
      (.conj
        (tc0BitsProg cHi (.var 1)
          (WordProg.allRange (PolyBound.mk (cLo + 2) 1)
            (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 1))
            (.neg (.xor
              (testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
                (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
                (.sub (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.var 0)))
              (tc0ThreshBitAt cHi cLo (C.threshBit ℓ) (.var 0))))))
        (.countGe (tc0SizeBnd cLo) (.var 0)
          (.conj (.neg (.le (tc0SizeExpr cLo) (.var 0)))
            (.conj
              (.withEnv1 (.var 0) prevP)
              (tc0EdgeGH cHi cLo (C.edge ℓ)))))))

private theorem list_filter_range_length_eq_card_fin (N : Nat) (p : Nat → Bool) :
    ((List.range N).filter p).length = (Finset.univ.filter fun i : Fin N => p i.val = true).card := by
  have hrg : (List.finRange N).map Fin.val = List.range N := by
    apply List.ext_getElem <;> simp
  have h1 : (List.range N).filter p = ((List.finRange N).filter fun i : Fin N => p i.val).map Fin.val := by
    rw [← hrg, List.filter_map]; rfl
  rw [h1, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext i; simp

private theorem eval_tc0LayerStepProg {d : Nat} (C : UniformTC0 d) (k : Nat) (hk : k + 1 ≤ d)
    (prevP : WordProg)
    (hPrev : ∀ (x : Word) (h : Fin (2 ^ (C.widthMul ⟨k, by omega⟩ * (Nat.log 2 x.length + 1)))),
      prevP.eval x [] [h.val] = C.evalLayer x k (Nat.le_of_succ_le hk) h)
    (x : Word) (g : Fin (2 ^ (C.widthMul ⟨k + 1, Nat.lt_succ_of_le hk⟩ * (Nat.log 2 x.length + 1)))) :
    (tc0LayerStepProg C ⟨k, hk⟩ prevP).eval x [] [g.val] = C.evalLayer x (k + 1) hk g := by
  let ℓ : Fin d := ⟨k, hk⟩
  let cHi := C.widthMul ℓ.succ
  let cLo := C.widthMul ℓ.castSucc
  let n := x.length
  let WHi := cHi * (Nat.log 2 n + 1)
  let WLo := cLo * (Nat.log 2 n + 1)
  let SLo := 2 ^ WLo
  let gW := bitsOfFin WHi g
  have hgLen : gW.length = WHi := bitsOfFin_length _ _
  have hNeg : (tc0BitsProg cHi (.var 0) (WordProg.onBitsOfNatInLen (C.gateNeg ℓ))).eval
      x [] [g.val] = (C.gateNeg ℓ).eval0 (bitsOfNat n) gW := by
    rw [eval_tc0BitsProg cHi (.var 0) _ x [] [g.val] g rfl, WordProg.eval_onBitsOfNatInLen]
  have hEdgeEval : ∀ (h : Fin SLo) (T : Nat),
      (tc0EdgeGH cHi cLo (C.edge ℓ)).eval x [] [h.val, T, g.val] =
        (C.edge ℓ).eval0 (bitsOfNat n) (gW ++ bitsOfFin WLo h) := by
    intro h T
    have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hBnd : WHi + WLo ≤ (PolyBound.mk (cHi + cLo + 2) 1).eval (x.length + 0) := by
      have hp : (PolyBound.mk (cHi + cLo + 2) 1).eval (x.length + 0) =
          (cHi + cLo + 2) * (n + 1) := by simp [PolyBound.eval, n]
      rw [hp]
      have h1 : WHi + WLo = (cHi + cLo) * (Nat.log 2 n + 1) := (Nat.add_mul cHi cLo _).symm
      rw [h1]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [tc0EdgeGH, WordProg.eval, NatExpr.eval, List.length_nil,
      WordProg.eval_onBitsOfNatInLen]
    congr 1
    have hmin : min ((PolyBound.mk (cHi + cLo + 2) 1).eval (x.length + 0)) (WHi + WLo) =
        WHi + WLo := Nat.min_eq_right hBnd
    apply List.ext_getElem
    · rw [List.length_ofFn, hmin, List.length_append, hgLen, bitsOfFin_length]
    · intro t ht1 _
      have ht : t < WHi + WLo := by rw [List.length_ofFn, hmin] at ht1; exact ht1
      rw [List.getElem_ofFn]
      change (if (!decide (WHi ≤ t)) = true then
          (testBitProg (tc0TblBnd cHi) (.var 3) (.add (tc0SizeExpr cHi) (.const 2))
            (.add (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))) (.const 3)) (.var 0)).eval
            x [] [t, h.val, T, g.val]
        else
          (testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
            (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
            (.sub (.var 0) (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))))).eval
            x [] [t, h.val, T, g.val]) = _
      by_cases h1 : t < WHi
      · rw [List.getElem_append_left (by simp [hgLen, h1])]
        simp only [show ¬ WHi ≤ t by omega, decide_false, Bool.not_false, ↓reduceIte]
        have htb := eval_testBitProg (tc0TblBnd cHi) (.var 3) (.add (tc0SizeExpr cHi) (.const 2))
          (.add (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))) (.const 3)) (.var 0)
          x [] [t, h.val, T, g.val]
          (by simp [NatExpr.eval, eval_tc0SizeExpr]
              have hgLt : g.val < 2 ^ (C.widthMul ℓ.succ * (Nat.log 2 x.length + 1)) := g.isLt
              dsimp only [cHi]; omega)
          (by simp [NatExpr.eval]; dsimp only [WHi, n] at h1; omega)
          (by simpa [NatExpr.eval, eval_tc0SizeExpr] using tc0TblBnd_ge cHi n)
        have htb' : (testBitProg (tc0TblBnd cHi) (.var 3) (.add (tc0SizeExpr cHi) (.const 2))
            (.add (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))) (.const 3)) (.var 0)).eval
            x [] [t, h.val, T, g.val] = g.val.testBit t := by
          simpa [NatExpr.eval] using htb
        rw [htb']
        simp [gW, bitsOfFin]
      · rw [List.getElem_append_right (by simp [hgLen]; omega)]
        simp only [show WHi ≤ t by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have htb := eval_testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
          (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
          (.sub (.var 0) (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))))
          x [] [t, h.val, T, g.val]
          (by simp [NatExpr.eval, eval_tc0SizeExpr]; have := h.isLt; dsimp only [SLo, WLo, n] at *; omega)
          (by simp [NatExpr.eval]; dsimp only [WHi, WLo, n] at h1 ht; omega)
          (by simpa [NatExpr.eval, eval_tc0SizeExpr] using tc0TblBnd_ge cLo n)
        have htb' : (testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
            (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
            (.sub (.var 0) (.mul (.const cHi) (.add (.log2 .inLen) (.const 1))))).eval
            x [] [t, h.val, T, g.val] = h.val.testBit (t - WHi) := by
          simpa [NatExpr.eval, WHi] using htb
        rw [htb']
        simp [bitsOfFin, hgLen]
  have hThreshEq : ∀ (T : Nat), T ≤ SLo →
      ((tc0BitsProg cHi (.var 1)
        (WordProg.allRange (PolyBound.mk (cLo + 2) 1)
          (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 1))
          (.neg (.xor
            (testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
              (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
              (.sub (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.var 0)))
            (tc0ThreshBitAt cHi cLo (C.threshBit ℓ) (.var 0)))))).eval x [] [T, g.val] = true ↔
        T = C.thresh ℓ n gW) := by
    intro T hTle
    rw [eval_tc0BitsProg cHi (.var 1) _ x [] [T, g.val] g rfl, WordProg.eval_allRange]
    have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hAllB : WLo + 1 ≤ (PolyBound.mk (cLo + 2) 1).eval (n + WHi) := by
      have hp : (PolyBound.mk (cLo + 2) 1).eval (n + WHi) =
          (cLo + 2) * (n + WHi + 1) := by simp [PolyBound.eval]
      rw [hp]
      have h1 : WLo ≤ cLo * (n + 1) := Nat.mul_le_mul_left cLo (by omega)
      have h2 : (cLo + 2) * (n + WHi + 1) ≥ (cLo + 2) * (n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : (cLo + 2) * (n + 1) = cLo * (n + 1) + 2 * (n + 1) := Nat.add_mul cLo 2 (n + 1)
      omega
    have hTBit : ∀ j < WLo + 1,
        (tc0ThreshBitAt cHi cLo (C.threshBit ℓ) (.var 0)).eval x gW [j, T, g.val] =
          (C.threshBit ℓ).eval0 (bitsOfNat n) (gW ++ List.replicate j true) := by
      intro j hj
      have hBnd : WHi + j ≤ (PolyBound.mk (cHi + cLo + 3) 1).eval (x.length + WHi) := by
        have hp : (PolyBound.mk (cHi + cLo + 3) 1).eval (x.length + WHi) =
            (cHi + cLo + 3) * (n + WHi + 1) := by simp [PolyBound.eval, n]
        rw [hp]
        have h1 : WHi + WLo = (cHi + cLo) * (Nat.log 2 n + 1) := (Nat.add_mul cHi cLo _).symm
        have h2 : (cHi + cLo) * (Nat.log 2 n + 1) ≤ (cHi + cLo) * (n + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : (cHi + cLo + 3) * (n + WHi + 1) ≥ (cHi + cLo + 1) * (n + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h4 : (cHi + cLo + 1) * (n + 1) = (cHi + cLo) * (n + 1) + 1 * (n + 1) :=
          Nat.add_mul _ 1 _
        omega
      simp only [tc0ThreshBitAt, WordProg.eval, NatExpr.eval, List.getD_cons_zero,
        WordProg.eval_onBitsOfNatInLen]
      congr 1
      have hmin : min ((PolyBound.mk (cHi + cLo + 3) 1).eval (x.length + gW.length))
          (gW.length + j) = WHi + j := by
        rw [hgLen, Nat.min_eq_right hBnd]
      apply List.ext_getElem
      · rw [List.length_ofFn, hmin, List.length_append, hgLen, List.length_replicate]
      · intro t ht1 _
        have ht : t < WHi + j := by rw [List.length_ofFn, hmin] at ht1; exact ht1
        rw [List.getElem_ofFn]
        change (if (!decide (gW.length ≤ t)) = true then gW.getD t false else true) = _
        by_cases hlt : t < WHi
        · rw [List.getElem_append_left (by simp [hgLen, hlt])]
          simp only [hgLen, show ¬ WHi ≤ t by omega, decide_false, Bool.not_false, ↓reduceIte,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show t < gW.length by omega), Option.getD_some]
        · rw [List.getElem_append_right (by simp [hgLen]; omega), List.getElem_replicate]
          simp only [hgLen, show WHi ≤ t by omega, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
    have hTlt2 : T < 2 ^ (WLo + 1) := by
      have : 2 ^ (WLo + 1) = 2 * SLo := pow_succ' 2 WLo
      have : 0 < SLo := Nat.two_pow_pos WLo
      omega
    set tWord : Word := List.ofFn fun j : Fin (WLo + 1) =>
      (C.threshBit ℓ).eval0 (bitsOfNat n) (gW ++ List.replicate j.val true)
    have hBitEq : ∀ j < WLo + 1,
        ((WordProg.neg (.xor
          (testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
            (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
            (.sub (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.var 0)))
          (tc0ThreshBitAt cHi cLo (C.threshBit ℓ) (.var 0)))).eval x gW [j, T, g.val] = true) ↔
        T.testBit (WLo - j) = tWord.getD j false := by
      intro j hj
      simp only [WordProg.eval, Bool.not_eq_true']
      have htb := eval_testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
        (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
        (.sub (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.var 0))
        x gW [j, T, g.val]
        (by simp [NatExpr.eval, eval_tc0SizeExpr]; dsimp only [SLo, WLo, n] at hTle; omega)
        (by simp [NatExpr.eval]; dsimp only [WLo, n] at hj; omega)
        (by simpa [NatExpr.eval, eval_tc0SizeExpr] using tc0TblBnd_ge cLo n)
      have htb' : (testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
          (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
          (.sub (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.var 0))).eval
          x gW [j, T, g.val] = T.testBit (WLo - j) := by
        simpa [NatExpr.eval, WLo, n] using htb
      rw [htb', hTBit j hj]
      simp only [tWord, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show j < (List.ofFn fun k : Fin (WLo + 1) =>
          (C.threshBit ℓ).eval0 (bitsOfNat n) (gW ++ List.replicate k.val true)).length
          by simp [hj]), Option.getD_some, List.getElem_ofFn]
      cases T.testBit (WLo - j) <;>
        cases (C.threshBit ℓ).eval0 (bitsOfNat n) (gW ++ List.replicate j true) <;> simp
    have hMSB : bitsOfFinMSB (WLo + 1) ⟨T, hTlt2⟩ = tWord ↔ T = C.thresh ℓ n gW := by
      constructor
      · intro heq
        have := congrArg natOfBitsMSB heq
        simpa [natOfBitsMSB_bitsOfFinMSB, UniformTC0.thresh, tWord,
          UniformTC0.layerBits, WLo] using this
      · intro heq
        have htLen : tWord.length = WLo + 1 := by simp [tWord]
        have hfin : (⟨T, hTlt2⟩ : Fin (2 ^ (WLo + 1))) =
            ⟨natOfBitsMSB tWord, by
              have hlt := natOfBits_lt tWord.reverse
              simpa [natOfBitsMSB, htLen] using hlt⟩ := by
          apply Fin.ext
          simpa [UniformTC0.thresh, tWord, UniformTC0.layerBits, WLo] using heq
        rw [hfin]
        unfold bitsOfFinMSB natOfBitsMSB
        have hinv : ∀ {m' : Nat} (v : Word) (hm : v.length = m'),
            bitsOfFin m' ⟨natOfBits v, hm ▸ natOfBits_lt v⟩ = v := by
          intro m' v hm; subst hm; exact bitsOfFin_natOfBits v
        rw [hinv tWord.reverse (by simp [htLen]), List.reverse_reverse]
    rw [← hMSB]
    constructor
    · intro hall
      apply List.ext_getElem?
      intro j
      by_cases hj : j < WLo + 1
      · have h1 := (hBitEq j hj).mp (hall j (by simpa [hgLen] using lt_of_lt_of_le hj hAllB)
          (by simpa [NatExpr.eval] using hj))
        have hrev : (bitsOfFinMSB (WLo + 1) ⟨T, hTlt2⟩)[j]? = some (T.testBit (WLo - j)) := by
          unfold bitsOfFinMSB
          rw [List.getElem?_reverse (by simp; omega), bitsOfFin_length]
          have hsub : WLo + 1 - 1 - j = WLo - j := by omega
          rw [hsub]
          exact bitsOfFin_getElem? (WLo + 1) ⟨T, hTlt2⟩ (by omega)
        rw [hrev, h1, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show j < tWord.length by simp [tWord, hj]),
          Option.getD_some]
      · rw [List.getElem?_eq_none (by simp [bitsOfFinMSB]; omega),
          List.getElem?_eq_none (by simp [tWord]; omega)]
    · intro heq j _ hj
      simp only [NatExpr.eval] at hj
      rw [hBitEq j hj]
      have hrev : (bitsOfFinMSB (WLo + 1) ⟨T, hTlt2⟩)[j]? = some (T.testBit (WLo - j)) := by
        unfold bitsOfFinMSB
        rw [List.getElem?_reverse (by simp; omega), bitsOfFin_length]
        have hsub : WLo + 1 - 1 - j = WLo - j := by omega
        rw [hsub]
        exact bitsOfFin_getElem? (WLo + 1) ⟨T, hTlt2⟩ (by omega)
      rw [heq] at hrev
      simp [List.getD_eq_getElem?_getD, hrev]
  have hCntEq : ∀ (T : Nat),
      ((List.range ((tc0SizeBnd cLo).eval (x.length + 0))).filter fun i =>
        (WordProg.conj (.neg (.le (tc0SizeExpr cLo) (.var 0)))
          (.conj (.withEnv1 (.var 0) prevP) (tc0EdgeGH cHi cLo (C.edge ℓ)))).eval x []
            [i, T, g.val]).length =
      (Finset.univ.filter fun h : Fin SLo =>
        ((C.edge ℓ).eval0 (bitsOfNat n) (gW ++ bitsOfFin WLo h) &&
          C.evalLayer x k (Nat.le_of_succ_le hk) h) = true).card := by
    intro T
    rw [list_filter_range_length_eq_card_fin]
    have hSB : SLo ≤ (tc0SizeBnd cLo).eval (x.length + 0) := by simpa [SLo, WLo, n] using tc0SizeBnd_ge cLo n
    refine Finset.card_bij
      (fun h hh => ⟨h.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, NatExpr.eval,
          eval_tc0SizeExpr, List.getD_cons_zero, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, not_le] at hh
        exact hh.1⟩)
      (fun h hh => ?_)
      (fun h₁ _ h₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun h hh => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, NatExpr.eval,
        eval_tc0SizeExpr, List.getD_cons_zero, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_le] at hh ⊢
      set hFin : Fin SLo := ⟨h.val, hh.1⟩
      have hpv := hPrev x hFin
      have hed := hEdgeEval hFin T
      exact ⟨by rw [← hed]; exact hh.2.2, by rw [← hpv]; exact hh.2.1⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hh
      refine ⟨⟨h.val, lt_of_lt_of_le h.isLt hSB⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.eval, NatExpr.eval,
        eval_tc0SizeExpr, List.getD_cons_zero, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_le]
      exact ⟨h.isLt, by rw [hPrev x h]; exact hh.2, by rw [hEdgeEval h T]; exact hh.1⟩
  change Bool.xor
      ((tc0BitsProg cHi (.var 0) (WordProg.onBitsOfNatInLen (C.gateNeg ℓ))).eval x [] [g.val])
      ((WordProg.anyRange ((tc0SizeBnd cLo).add (PolyBound.const 1))
        (.add (tc0SizeExpr cLo) (.const 1))
        (.conj
          (tc0BitsProg cHi (.var 1)
            (WordProg.allRange (PolyBound.mk (cLo + 2) 1)
              (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 1))
              (.neg (.xor
                (testBitProg (tc0TblBnd cLo) (.var 1) (.add (tc0SizeExpr cLo) (.const 2))
                  (.add (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.const 3))
                  (.sub (.mul (.const cLo) (.add (.log2 .inLen) (.const 1))) (.var 0)))
                (tc0ThreshBitAt cHi cLo (C.threshBit ℓ) (.var 0))))))
          (.countGe (tc0SizeBnd cLo) (.var 0)
            (.conj (.neg (.le (tc0SizeExpr cLo) (.var 0)))
              (.conj
                (.withEnv1 (.var 0) prevP)
                (tc0EdgeGH cHi cLo (C.edge ℓ))))))).eval x [] [g.val]) =
    Bool.xor ((C.gateNeg ℓ).eval0 (bitsOfNat n) gW)
      (decide (C.thresh ℓ n gW ≤
        (Finset.univ.filter fun h : Fin SLo =>
          ((C.edge ℓ).eval0 (bitsOfNat n) (gW ++ bitsOfFin WLo h) &&
            C.evalLayer x k (Nat.le_of_succ_le hk) h) = true).card))
  rw [hNeg]
  congr 1
  rw [Bool.eq_iff_iff, WordProg.eval_anyRange, decide_eq_true_eq]
  set cnt := (Finset.univ.filter fun h : Fin SLo =>
    ((C.edge ℓ).eval0 (bitsOfNat n) (gW ++ bitsOfFin WLo h) &&
      C.evalLayer x k (Nat.le_of_succ_le hk) h) = true).card
  have hCntLe : cnt ≤ SLo := by
    have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin SLo)))
      (p := fun h : Fin SLo => ((C.edge ℓ).eval0 (bitsOfNat n) (gW ++ bitsOfFin WLo h) &&
        C.evalLayer x k (Nat.le_of_succ_le hk) h) = true)
    simpa [cnt] using this
  constructor
  · rintro ⟨T, _, hTlt, hboth⟩
    simp only [NatExpr.eval, eval_tc0SizeExpr] at hTlt
    change ((tc0BitsProg cHi (.var 1) _).eval x [] [T, g.val] &&
        decide (T ≤ ((List.range ((tc0SizeBnd cLo).eval (x.length + 0))).filter fun i =>
          (WordProg.conj (.neg (.le (tc0SizeExpr cLo) (.var 0)))
            (.conj (.withEnv1 (.var 0) prevP) (tc0EdgeGH cHi cLo (C.edge ℓ)))).eval x []
              [i, T, g.val]).length)) = true at hboth
    rw [Bool.and_eq_true, decide_eq_true_eq, hCntEq T] at hboth
    have hTle : T ≤ SLo := by dsimp only [SLo, WLo, n]; omega
    have hTeq := (hThreshEq T hTle).mp hboth.1
    rw [← hTeq]; exact hboth.2
  · intro hle
    have hTle : C.thresh ℓ n gW ≤ SLo := le_trans hle hCntLe
    have hBndT : SLo + 1 ≤ ((tc0SizeBnd cLo).add (PolyBound.const 1)).eval (x.length + 0) := by
      have h1 := PolyBound.eval_add_ge (tc0SizeBnd cLo) (PolyBound.const 1) n
      rw [PolyBound.eval_const] at h1
      have h2 := tc0SizeBnd_ge cLo n
      dsimp only [SLo, WLo, n] at h1 h2 ⊢
      simp only [Nat.add_zero]; omega
    refine ⟨C.thresh ℓ n gW, lt_of_le_of_lt hTle hBndT,
      by simp [NatExpr.eval, eval_tc0SizeExpr]; dsimp only [SLo, WLo, n] at hTle ⊢; omega, ?_⟩
    change ((tc0BitsProg cHi (.var 1) _).eval x [] [C.thresh ℓ n gW, g.val] &&
        decide (C.thresh ℓ n gW ≤ ((List.range ((tc0SizeBnd cLo).eval (x.length + 0))).filter fun i =>
          (WordProg.conj (.neg (.le (tc0SizeExpr cLo) (.var 0)))
            (.conj (.withEnv1 (.var 0) prevP) (tc0EdgeGH cHi cLo (C.edge ℓ)))).eval x []
              [i, C.thresh ℓ n gW, g.val]).length)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, hCntEq]
    exact ⟨(hThreshEq _ hTle).mpr rfl, hle⟩

/-- Every language in `DLOGTIME`-uniform `TC^0` belongs to `P` (`TC^0 ⊆ P = C_0^P`). -/
theorem inUniformTC0_subset_inP {d : Nat} {L : Lang} (h : InUniformTC0 d L) : InP L := by
  obtain ⟨C, hC⟩ := h
  have hLayerProg : ∀ (k : Nat) (hk : k ≤ d),
      ∃ p : WordProg, ∀ (x : Word)
        (g : Fin (2 ^ (C.widthMul ⟨k, Nat.lt_succ_of_le hk⟩ * (Nat.log 2 x.length + 1)))),
          p.eval x [] [g.val] = C.evalLayer x k hk g := by
    intro k
    induction k with
    | zero => intro _; exact ⟨tc0Layer0Prog C, eval_tc0Layer0Prog C⟩
    | succ k ih =>
        intro hk
        obtain ⟨prevP, hPrev⟩ := ih (Nat.le_of_succ_le hk)
        exact ⟨tc0LayerStepProg C ⟨k, hk⟩ prevP, eval_tc0LayerStepProg C k hk prevP hPrev⟩
  obtain ⟨pRoot, hRoot⟩ := hLayerProg d (le_refl d)
  refine ⟨.withEnv1 (.const 0) pRoot, fun x => ?_⟩
  rw [← hC x]
  exact hRoot x ⟨0, Nat.two_pow_pos _⟩

end PNP.AW93ThresholdCircuitAndCHEquivCore
