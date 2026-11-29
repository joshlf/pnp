/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 / MIT license as described in the file LICENSE.
-/
import PNP.SecondOrderBoundedArithCounting
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.HeytingFPBinaryBridge

/-!
# Cook–Nguyen Second-Order Witnessing Foundations (`V⁰ → AC⁰`, `VTC⁰ → TC⁰`)

This module formalizes the uniform circuit/formula/machine complexity classes, choice-free unified
witness extraction (`SOWit` / `extractSOWitness`), and the `V⁰ → AC⁰` and `VTC⁰ → TC⁰` Cook–Nguyen
(2010, Chapters V–IX) `Σ^B_1` witnessing theorems atop `PNP.SecondOrderBoundedArithCounting`,
`PNP.ThresholdAndNaturalProofsFrontier`, and `PNP.HeytingFPBinaryBridge`:

1. **Circuit, Formula, & Clocked `BinaryMachine` Complexity Classes (`Section 1`):**
   - Defines `InAC0NoXor` / `AC0Witnessable` (constant-depth polynomial-size XOR-free `AC⁰`),
     `TC0Witnessable` (constant-depth polynomial-size polynomial-weight `TC0Circuit` witnesses),
     `NC1Formula` / `InNC1` / `NC1Witnessable` (`O(log n)`-depth polynomial-size fan-in-2 Boolean
     formulas), and `InUniformAC0`, `InUniformTC0`, `InUniformNC1`, `InBM_FP` (`BMPolyTimeFn`),
     `InBM_P` (`BMDecidableInP`), plus variable-length end-marker encoding `encodeVarWord` /
     `decodeVarWord` (`core_decodeVarWord`).
   - Defines the choice-free unified witness DAG `SOWit T` and proves constructive witness
     extraction `extractSOWitness` over `SecondOrderProof T L Γ Δ` for all four theories
     `T ∈ {V⁰, VTC⁰, VNC¹, V¹}`.
2. **`V⁰ → AC⁰` & `VTC⁰ → TC⁰` Witnessing (`Section 2`):**
   - `v0_witnessing_in_ac0` / `v0Calc_sigmaB1_witnessing_in_ac0`: every `V⁰`-provable `Σ^B_1`
     theorem is `AC0Witnessable`.
   - `vtc0_sigmaB1_witnessing_in_tc0`: every `VTC⁰`-provable `Σ^B_1` theorem is `TC0Witnessable`
     by constant-depth polynomial-size unit-weight `TC0Circuit`s via a flat depth-`+3` `NUMONES`
     threshold-gate compiler.

`VNC¹ → NC¹` balanced-formula witnessing, `V¹ ↔ FP` (`BinaryMachine` witnessing and converse
one-hot tableau definability), unconditional `V⁰ ⊊ VTC⁰`, reverse-math collapses, and the master
synthesis are built atop this module in `PNP.SecondOrderBoundedArithHierarchy`.
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word

/-! ## Section 1: Uniform Circuit / Machine Classes & Unified Witness Extraction (`SOWit`) -/

/-- Language class `InAC0NoXor`: constant-depth, polynomial-size, XOR-free `AC⁰` formula families. -/
def InAC0NoXor (L : Word → Bool) : Prop :=
  ∃ (d k : Nat) (F : (n : Nat) → AC02FregeWRPBarrier.AC02Formula n),
    (∀ n, (F n).hasNoXor = true) ∧
    (∀ n, (F n).depth ≤ d) ∧
    (∀ n, (F n).size ≤ (n + 2) ^ k) ∧
    (∀ (n : Nat) (x : Word), x.length = n →
      (F n).eval (ConstructiveKarpLipton.wordAssignment x) = L x)

/-- Multi-bit string function `G : Word → Word` of output length `lenFn |x|` whose bits are
computable by a constant-depth, polynomial-size family of XOR-free `AC⁰` formulas. -/
def AC0Witnessable (G : Word → Word) (lenFn : Nat → Nat) : Prop :=
  (∀ x : Word, (G x).length = lenFn x.length) ∧
  ∃ (d k : Nat) (F : (n : Nat) → Nat → AC02FregeWRPBarrier.AC02Formula n),
    ∀ (n i : Nat), i < lenFn n →
      (F n i).hasNoXor = true ∧
      (F n i).depth ≤ d ∧
      (F n i).size ≤ (n + 2) ^ k ∧
      ∀ x : Word, x.length = n →
        (F n i).eval (ConstructiveKarpLipton.wordAssignment x) = OracleCircuit.lookup (G x) i

/-- Reading output bit `idxFn |x|` from any `AC0Witnessable` string function yields a language in
`InAC0NoXor`. -/
theorem ac0Witnessable_lookup_inAC0NoXor {G : Word → Word} {lenFn idxFn : Nat → Nat}
    (hG : AC0Witnessable G lenFn) :
    InAC0NoXor (fun x => OracleCircuit.lookup (G x) (idxFn x.length)) := by
  obtain ⟨hlenG, d, k, F, hF⟩ := hG
  let D (n : Nat) : AC02FregeWRPBarrier.AC02Formula n :=
    if idxFn n < lenFn n then F n (idxFn n) else .const false
  refine ⟨d, k, D, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only [D]; split_ifs with hlt; exact (hF n (idxFn n) hlt).1; rfl
  · dsimp only [D]; split_ifs with hlt; exact (hF n (idxFn n) hlt).2.1; exact Nat.zero_le _
  · dsimp only [D]
    split_ifs with hlt
    · exact (hF n (idxFn n) hlt).2.2.1
    · exact Nat.pow_pos (by omega)
  · dsimp only [D]
    split_ifs with hlt
    · rw [hx, (hF n (idxFn n) hlt).2.2.2 x hx]
    · rw [hx]
      have hge : (G x).length ≤ idxFn n := by rw [hlenG x, hx]; omega
      dsimp only [OracleCircuit.lookup, AC02FregeWRPBarrier.AC02Formula.eval]
      rw [List.getElem?_eq_none hge]; rfl

/-- Every `InAC0NoXor` language is decided by a well-formed constant-depth polynomial-size
`AC0ParityLowerBound.AC0Circuit` family. -/
theorem inAC0NoXor_to_ac0Circuit {L : Word → Bool} (hL : InAC0NoXor L) :
    ∃ (d k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
      (∀ n, (C n).gates.length ≤ 1 * (n + 2) ^ k) ∧
      (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = L x) := by
  obtain ⟨d, k, F, hnox, hdep, hsz, heval⟩ := hL
  let C : Nat → AC0ParityLowerBound.AC0Circuit := fun n => (pwNoXorToAC0Circuit (F n) (hnox n)).1
  refine ⟨d, k, C,
    fun n => (pwNoXorToAC0Circuit (F n) (hnox n)).2.1,
    fun n => (pwNoXorToAC0Circuit (F n) (hnox n)).2.2.1,
    fun n => Nat.le_trans (pwNoXorToAC0Circuit (F n) (hnox n)).2.2.2.1 (hdep n),
    fun n => by rw [(pwNoXorToAC0Circuit (F n) (hnox n)).2.2.2.2.1, Nat.one_mul]; exact hsz n,
    fun n x hx => ?_⟩
  have hlen : x.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
  rw [(pwNoXorToAC0Circuit (F n) (hnox n)).2.2.2.2.2 x hlen, heval n x hlen]

/-- Unconditional `AC⁰` parity lower bound on `InAC0NoXor`: `parityWord ∉ InAC0NoXor`. -/
theorem parity_not_inAC0NoXor : ¬ InAC0NoXor AC0ParityLowerBound.parityWord := by
  intro h
  obtain ⟨d, k, C, hwf, hvc, hdep, hsz, heval⟩ := inAC0NoXor_to_ac0Circuit h
  exact AC0ParityLowerBound.parity_not_in_AC0 d 1 k C hwf hvc hdep hsz heval

/-- Multi-bit string function `G : Word → Word` of output length `lenFn |x|` whose bits are
computable by constant-depth, polynomial-size, polynomial-weight `TC0Circuit` families. -/
def TC0Witnessable (G : Word → Word) (lenFn : Nat → Nat) : Prop :=
  (∀ x : Word, (G x).length = lenFn x.length) ∧
  ∃ (d A k : Nat) (C : Nat → Nat → TC0Circuit),
    ∀ (n i : Nat), i < lenFn n →
      (C n i).WellFormed ∧
      (C n i).varCount = n ∧
      (C n i).depth ≤ d ∧
      (C n i).gates.length ≤ A * (n + 2) ^ k ∧
      (C n i).maxAbsWeight ≤ A * (n + 2) ^ k ∧
      ∀ x : Word, x.length = n → (C n i).eval x = OracleCircuit.lookup (G x) i

/-- Reading output bit `idxFn |x|` from any `TC0Witnessable` string function yields a language in
`ThresholdAndNaturalProofsFrontier.InTC0`. -/
theorem tc0Witnessable_lookup_inTC0 {G : Word → Word} {lenFn idxFn : Nat → Nat}
    (hG : TC0Witnessable G lenFn) :
    InTC0 (fun x => OracleCircuit.lookup (G x) (idxFn x.length)) := by
  obtain ⟨hlenG, d, A, k, C, hC⟩ := hG
  let falseCirc (n : Nat) : TC0Circuit := { varCount := n, gates := [.const false], output := 0 }
  let D (n : Nat) : TC0Circuit := if idxFn n < lenFn n then C n (idxFn n) else falseCirc n
  refine ⟨d, A + 1, k, D, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_,
    fun n x hx => ?_⟩
  · dsimp only [D]
    split_ifs with hlt
    · exact (hC n (idxFn n) hlt).1
    · exact ⟨by dsimp only [falseCirc]; decide, fun i => by dsimp only [falseCirc]; simp [TC0GateOp.valid]⟩
  · dsimp only [D]; split_ifs with hlt; exact (hC n (idxFn n) hlt).2.1; rfl
  · dsimp only [D]
    split_ifs with hlt
    · exact (hC n (idxFn n) hlt).2.2.1
    · simp [falseCirc, TC0Circuit.depth, tc0Depths, tc0GateDepth]
  · dsimp only [D]
    have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    split_ifs with hlt
    · exact Nat.le_trans (hC n (idxFn n) hlt).2.2.2.1
        (by rw [Nat.add_mul, Nat.one_mul]; omega)
    · simp only [falseCirc, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
  · dsimp only [D]
    split_ifs with hlt
    · exact Nat.le_trans (hC n (idxFn n) hlt).2.2.2.2.1
        (by rw [Nat.add_mul, Nat.one_mul]; omega)
    · simp [falseCirc, TC0Circuit.maxAbsWeight]
  · have hlen : x.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
    dsimp only [D]
    split_ifs with hlt
    · rw [hlen, (hC n (idxFn n) hlt).2.2.2.2.2 x hlen]
    · rw [hlen]
      have hge : (G x).length ≤ idxFn n := by rw [hlenG x, hlen]; omega
      have hlk : OracleCircuit.lookup (G x) (idxFn n) = false := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none hge]; rfl
      rw [hlk]; rfl

/-- Bounded fan-in-2 Boolean formula tree (`NC¹` syntax). -/
inductive NC1Formula : Type where
  | const (b : Bool) : NC1Formula
  | input (idx : Nat) : NC1Formula
  | neg (f : NC1Formula) : NC1Formula
  | and (f₁ f₂ : NC1Formula) : NC1Formula
  | or (f₁ f₂ : NC1Formula) : NC1Formula
  deriving DecidableEq, Repr

/-- Evaluates an `NC1Formula` on input word `x`. -/
def NC1Formula.eval (x : Word) : NC1Formula → Bool
  | .const b => b
  | .input idx => OracleCircuit.lookup x idx
  | .neg f => !(f.eval x)
  | .and f₁ f₂ => f₁.eval x && f₂.eval x
  | .or f₁ f₂ => f₁.eval x || f₂.eval x

/-- Checks that every input wire index in an `NC1Formula` is `< vc`. -/
def NC1Formula.valid (vc : Nat) : NC1Formula → Bool
  | .const _ => true
  | .input idx => decide (idx < vc)
  | .neg f => NC1Formula.valid vc f
  | .and f₁ f₂ | .or f₁ f₂ => NC1Formula.valid vc f₁ && NC1Formula.valid vc f₂

/-- Well-formedness of an `NC1Formula` over `n` input variables. -/
def NC1Formula.WellFormed (f : NC1Formula) (n : Nat) : Prop := f.valid n = true

/-- Binary gate depth of an `NC1Formula` (`const`/`input` = `0`, `neg` preserves depth,
`and`/`or` add `1`). -/
def NC1Formula.depth : NC1Formula → Nat
  | .const _ | .input _ => 0
  | .neg f => f.depth
  | .and f₁ f₂ | .or f₁ f₂ => 1 + max f₁.depth f₂.depth

/-- Total tree node size of an `NC1Formula`. -/
def NC1Formula.size : NC1Formula → Nat
  | .const _ | .input _ => 1
  | .neg f => 1 + f.size
  | .and f₁ f₂ | .or f₁ f₂ => 1 + f₁.size + f₂.size

/-- Every `NC1Formula` has positive size `1 ≤ f.size`. -/
theorem NC1Formula.size_pos : ∀ f : NC1Formula, 1 ≤ f.size
  | .const _ | .input _ => le_rfl
  | .neg _ | .and _ _ | .or _ _ => by dsimp only [NC1Formula.size]; omega

/-- Language class `InNC1`: `O(log n)`-depth, polynomial-size fan-in-2 Boolean formula families. -/
def InNC1 (L : Word → Bool) : Prop :=
  ∃ (c d A k : Nat) (F : Nat → NC1Formula),
    (∀ n, (F n).WellFormed n) ∧
    (∀ n, (F n).depth ≤ c * Nat.log2 (n + 2) + d) ∧
    (∀ n, (F n).size ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (F n).eval x = L x)

/-- Multi-bit string function `G : Word → Word` of output length `lenFn |x|` whose bits are
computable by `O(log n)`-depth, polynomial-size `NC1Formula` families. -/
def NC1Witnessable (G : Word → Word) (lenFn : Nat → Nat) : Prop :=
  (∀ x : Word, (G x).length = lenFn x.length) ∧
  ∃ (c d A k : Nat) (F : Nat → Nat → NC1Formula),
    ∀ (n i : Nat), i < lenFn n →
      (F n i).WellFormed n ∧
      (F n i).depth ≤ c * Nat.log2 (n + 2) + d ∧
      (F n i).size ≤ A * (n + 2) ^ k ∧
      ∀ x : Word, x.length = n → (F n i).eval x = OracleCircuit.lookup (G x) i

/-- Reading output bit `idxFn |x|` from any `NC1Witnessable` string function yields a language in
`InNC1`. -/
theorem nc1Witnessable_lookup_inNC1 {G : Word → Word} {lenFn idxFn : Nat → Nat}
    (hG : NC1Witnessable G lenFn) :
    InNC1 (fun x => OracleCircuit.lookup (G x) (idxFn x.length)) := by
  obtain ⟨hlenG, c, d, A, k, F, hF⟩ := hG
  let D (n : Nat) : NC1Formula := if idxFn n < lenFn n then F n (idxFn n) else .const false
  refine ⟨c, d, A + 1, k, D, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only [D]; split_ifs with hlt; exact (hF n (idxFn n) hlt).1; rfl
  · dsimp only [D]; split_ifs with hlt; exact (hF n (idxFn n) hlt).2.1; exact Nat.zero_le _
  · dsimp only [D]
    have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    split_ifs with hlt
    · exact Nat.le_trans (hF n (idxFn n) hlt).2.2.1 (by rw [Nat.add_mul, Nat.one_mul]; omega)
    · simp only [NC1Formula.size, Nat.add_mul, Nat.one_mul]; omega
  · have hlen : x.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
    dsimp only [D]
    split_ifs with hlt
    · rw [hlen, (hF n (idxFn n) hlt).2.2.2 x hlen]
    · rw [hlen]
      have hge : (G x).length ≤ idxFn n := by rw [hlenG x, hlen]; omega
      dsimp only [OracleCircuit.lookup, NC1Formula.eval]
      rw [List.getElem?_eq_none hge]; rfl

/-- Closed `Σ^B_1` provable Boolean language specification in second-order bounded arithmetic
theory `T`: `T` proves `∃ Y` of closed length `lenTerm(|X₀|)` satisfying `φ(X₀, Y)`, and every
satisfying witness string `Y` records `L(X₀)` at closed bit position `outTerm(|X₀|)`. -/
def ProvablyDefinesLang (T : BoundArithTheory) (L : Word → Bool) : Prop :=
  ∃ (lenTerm outTerm : NumTerm) (φ : SigmaB0Form),
    lenTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → lenTerm.hasStrVar U = false) ∧
    outTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → outTerm.hasStrVar U = false) ∧
    Nonempty (SecondOrderProof T [] [] [.bExStr 1 lenTerm φ]) ∧
    ∀ (x y : Word), y.length = lenTerm.eval (fun _ => 0) (singleStr x) →
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) φ = true →
      OracleCircuit.lookup y (outTerm.eval (fun _ => 0) (singleStr x)) = L x

/-- Cook–Nguyen `V⁰`-uniform `AC⁰` language class (`InAC0NoXor` certified in `V⁰`). -/
def InUniformAC0 (L : Word → Bool) : Prop := InAC0NoXor L ∧ ProvablyDefinesLang .v0 L

/-- Cook–Nguyen `VTC⁰`-uniform `TC⁰` language class (`InTC0` certified in `VTC⁰`). -/
def InUniformTC0 (L : Word → Bool) : Prop := InTC0 L ∧ ProvablyDefinesLang .vtc0 L

/-- Cook–Nguyen `VNC¹`-uniform `NC¹` language class (`InNC1` certified in `VNC¹`). -/
def InUniformNC1 (L : Word → Bool) : Prop := InNC1 L ∧ ProvablyDefinesLang .vnc1 L

/-- Uniform polynomial-time word-function class `FP` on clocked `BinaryMachine` transducers. -/
abbrev InBM_FP (f : Word → Word) : Prop := BMPolyTimeFn f

/-- Uniform polynomial-time Boolean language class `P` on clocked `BinaryMachine` deciders. -/
abbrev InBM_P (L : Word → Bool) : Prop := BMDecidableInP L

/-- Exact equivalence between singleton-word transducer computability `InBM_FP (fun x => [L x])`
and Boolean decidability `InBM_P L` on clocked `BinaryMachine`s. -/
theorem bmPolyTimeFn_singleton_iff_inBM_P (L : Word → Bool) :
    InBM_FP (fun x => [L x]) ↔ InBM_P L := by
  constructor
  · rintro ⟨w⟩
    refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
    have hs := w.spec x
    dsimp only [evalTransducer, haltWordOutput, isHaltConfig] at hs
    dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput]
    set c := (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
      (BinaryMachine.initial x)).1
    cases hl : BinaryMachine.lookup w.prog c.1 c.2.2.1 with
    | none => simp [hl] at hs
    | some ins =>
        simp only [hl, Option.bind_some] at hs ⊢
        by_cases ho : ins.2 = 0
        · simp only [ho, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs ⊢
          dsimp only [tapeWord] at hs
          cases hh : c.2.2.1 with
          | none => rw [hh] at hs; simp [readTapePrefix] at hs
          | some b =>
              rw [hh] at hs
              simp only [readTapePrefix, List.cons.injEq] at hs
              exact congrArg some hs.1
        · simp [ho] at hs
  · intro hL
    exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp (bmDecider_to_coreWordExpr_polyTimeFn hL)

/-! ### 1.1: One-Bit End-Marker Variable-Length Word Encoding (Cook–Nguyen §V.1) -/

/-- Encodes a variable-length word `w` (`|w| < B`) into a fixed-length-`B` word by appending a
single `true` end-marker bit followed by `B - |w| - 1` trailing `false` bits. -/
def encodeVarWord (w : Word) (B : Nat) : Word :=
  (w ++ [true] ++ List.replicate (B - w.length - 1) false).take B

/-- Decodes an end-marked word by stripping trailing `false` bits and removing the final `true`
marker bit. -/
def decodeVarWord (y : Word) : Word :=
  match y.reverse.dropWhile (!·) with
  | [] => []
  | _ :: rest => rest.reverse

/-- `encodeVarWord w B` has exact length `B` whenever `w.length < B`. -/
theorem encodeVarWord_length (w : Word) {B : Nat} (hB : w.length < B) :
    (encodeVarWord w B).length = B := by
  dsimp only [encodeVarWord]
  rw [List.length_take, List.length_append, List.length_append, List.length_singleton,
    List.length_replicate]
  omega

/-- Bit-level specification of `encodeVarWord w B` for `w.length < B`: bit `i` is `w[i]` for
`i < w.length`, `true` at `i = w.length`, and `false` for `w.length < i`. -/
theorem encodeVarWord_lookup (w : Word) {B : Nat} (hB : w.length < B) (i : Nat) :
    OracleCircuit.lookup (encodeVarWord w B) i =
      if i < w.length then OracleCircuit.lookup w i
      else if i = w.length then true
      else false := by
  have hraw_len : (w ++ [true] ++ List.replicate (B - w.length - 1) false).length = B := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
  have htake : encodeVarWord w B = w ++ [true] ++ List.replicate (B - w.length - 1) false := by
    dsimp only [encodeVarWord]; exact List.take_of_length_le (Nat.le_of_eq hraw_len)
  rw [htake]
  dsimp only [OracleCircuit.lookup]
  by_cases hi1 : i < w.length
  · simp only [hi1, ↓reduceIte]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hi1]
  · simp only [hi1, ↓reduceIte]
    by_cases hi2 : i = w.length
    · subst hi2; simp only [↓reduceIte]
      rw [List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · simp only [hi2, ↓reduceIte]
      rw [List.getElem?_append_right (by simp; omega)]
      by_cases hiB : i < B
      · have hlt : i - (w.length + 1) < B - w.length - 1 := by omega
        simp only [List.length_append, List.length_singleton, List.getElem?_replicate, hlt,
          ↓reduceIte, Option.getD_some]
      · simp only [List.length_append, List.length_singleton]
        rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl

private theorem dropWhile_not_replicate_false :
    ∀ (k : Nat) (rest : Word),
      (List.replicate k false ++ true :: rest).dropWhile (!·) = true :: rest
  | 0, rest => rfl
  | k + 1, rest => by
      rw [List.replicate_succ, List.cons_append, List.dropWhile_cons]
      exact dropWhile_not_replicate_false k rest

/-- Exact round-trip inversion: `decodeVarWord (encodeVarWord w B) = w` whenever `w.length < B`. -/
theorem decodeVarWord_encodeVarWord (w : Word) {B : Nat} (hB : w.length < B) :
    decodeVarWord (encodeVarWord w B) = w := by
  have hraw_len : (w ++ [true] ++ List.replicate (B - w.length - 1) false).length = B := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
  have htake : encodeVarWord w B = w ++ [true] ++ List.replicate (B - w.length - 1) false := by
    dsimp only [encodeVarWord]; exact List.take_of_length_le (Nat.le_of_eq hraw_len)
  dsimp only [decodeVarWord]
  rw [htake, List.reverse_append, List.reverse_replicate, List.reverse_append,
    List.reverse_singleton, List.singleton_append, dropWhile_not_replicate_false]
  exact List.reverse_reverse w

/-- Reverses a `Word` in `CorePolyTimeFn`. -/
theorem core_rev : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step2 : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc2 := core_fst_of core_snd
  have hrem := core_fst_of hacc2
  have hout := core_snd_of hacc2
  have hhead_rem := core_comp core_headBit hrem
  have hstep2 : CorePolyTimeFn (fun p =>
      step2 ((fstWord p).headD false)
        (fstWord (sndWord p))
        (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc2
      (core_pair (core_tailW_of hrem)
        (core_ite hhead_rem (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq
      fun p => by
        dsimp only [step2]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep2
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length)
    3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step2], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by simp [step2], by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold2 : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step2 b a u) (pairWord rem out) =
        pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out _ h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step2, fstWord_pairWord,
              sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h), List.reverse_cons, List.append_assoc,
              List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using
      congrArg sndWord (hfold2 x x [] x rfl)

/-- `decodeVarWord` is computable in `CorePolyTimeFn` (and hence `BMPolyTimeFn`). -/
theorem core_decodeVarWord : CorePolyTimeFn decodeVarWord := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let done := sndWord acc
    if rem.isEmpty then acc
    else if !done.isEmpty then acc
    else if rem.headD false then pairWord rem.tail [true]
    else pairWord rem.tail []
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hdone := core_snd_of hacc
  have hhead_rem := core_comp core_headBit hrem
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false)
        (fstWord (sndWord p))
        (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_ite (core_isNil_of hdone)
        (core_ite hhead_rem
          (core_pair (core_tailW_of hrem) (core_const [true]))
          (core_pair (core_tailW_of hrem) (core_const [])))
        hacc)).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ =>
          cases sndWord (fstWord (sndWord p)) with
          | nil => cases b <;> rfl
          | cons _ _ => rfl
  have hloop := core_loopBits_bounded core_rev (core_pair core_rev (core_const [])) hstep
    (fun u acc => ∃ rem done, acc = pairWord rem done ∧
      rem.length ≤ u.length ∧ done.length ≤ 1)
    4 1
    (fun u => ⟨u.reverse, [], rfl, by simp, Nat.zero_le 1⟩)
    (fun u _ acc ⟨rem, done, hacc_eq, hrl, hdl⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], done, by simp [step], hrl, hdl⟩
      | cons b rs =>
          cases done with
          | cons d ds => exact ⟨b :: rs, d :: ds, by simp [step], hrl, hdl⟩
          | nil =>
              cases b with
              | false =>
                  exact ⟨rs, [], by simp [step], by simp only [List.length_cons] at hrl; omega,
                    Nat.zero_le 1⟩
              | true =>
                  exact ⟨rs, [true], by simp [step], by simp only [List.length_cons] at hrl; omega,
                    le_rfl⟩)
  have hdone_stay : ∀ (xs rem u : Word) (d : Bool) (ds : Word),
      xs.foldl (fun a b => step b a u) (pairWord rem (d :: ds)) =
        pairWord rem (d :: ds) := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons b₀ xs ih =>
        intro rem u d ds
        rw [List.foldl_cons]
        have hst : step b₀ (pairWord rem (d :: ds)) u = pairWord rem (d :: ds) := by
          cases rem with
          | nil => simp [step]
          | cons _ _ => simp [step]
        rw [hst]; exact ih rem u d ds
  have hfold : ∀ (xs rem u : Word), rem.length = xs.length →
      fstWord (xs.foldl (fun a b => step b a u) (pairWord rem [])) =
        match rem.dropWhile (!·) with | [] => [] | _ :: rest => rest := by
    intro xs
    induction xs with
    | nil =>
        intro rem _ h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons b₀ xs ih =>
        intro rem u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            rw [List.foldl_cons]
            cases b with
            | false =>
                have hst : step b₀ (pairWord (false :: rs) []) u = pairWord rs [] := by simp [step]
                rw [hst, List.dropWhile_cons]
                exact ih rs u (Nat.succ.inj h)
            | true =>
                have hst : step b₀ (pairWord (true :: rs) []) u = pairWord rs [true] := by simp [step]
                rw [hst, hdone_stay xs rs u true [], fstWord_pairWord, List.dropWhile_cons]; rfl
  exact (core_comp core_rev (core_fst_of hloop)).of_eq fun y => by
    have hf := hfold y.reverse y.reverse y rfl
    dsimp only [decodeVarWord]
    rw [hf]
    cases y.reverse.dropWhile (!·) <;> rfl

/-! ### 1.2: Choice-Free Unified Witness Language (`SOWit`) & `extractSOWitness` -/

/-- Clamps or zero-pads `w` to exact length `L`. -/
def padToLen (w : Word) (L : Nat) : Word :=
  w.take L ++ List.replicate (L - w.length) false

/-- `padToLen w L` always has exact length `L`. -/
@[simp] theorem padToLen_length (w : Word) (L : Nat) : (padToLen w L).length = L := by
  dsimp only [padToLen]; rw [List.length_append, List.length_take, List.length_replicate]; omega

/-- When `w.length = L`, `padToLen w L = w`. -/
@[simp] theorem padToLen_of_eq {w : Word} {L : Nat} (h : w.length = L) : padToLen w L = w := by
  dsimp only [padToLen]; rw [← h, List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]

/-- For every `i < L`, `lookup (padToLen w L) i = lookup w i`. -/
theorem padToLen_lookup (w : Word) {L i : Nat} (hi : i < L) :
    OracleCircuit.lookup (padToLen w L) i = OracleCircuit.lookup w i := by
  dsimp only [padToLen, OracleCircuit.lookup]
  by_cases hlt : i < w.length
  · rw [List.getElem?_append_left (by rw [List.length_take]; omega),
      List.getElem?_take_of_lt hi]
  · rw [List.getElem?_append_right (by rw [List.length_take]; omega),
      List.length_take, Nat.min_eq_right (by omega), List.getElem?_replicate,
      List.getElem?_eq_none (by omega)]
    have hlt2 : i - w.length < L - w.length := by omega
    simp only [hlt2, ↓reduceIte]; rfl

/-- Choice-free unified witness DAG `SOWit T` extracted from `SecondOrderProof T`:
- `T = .v0`: uses only `constFalse`, `strVarClamp`, `strDef`, `ite`, `iteSat`, `letStr`.
- `T = .vtc0`: adds `numOnes`.
- `T = .vnc1`: adds `bfv`.
- `T = .v1`: adds `iterHead` and `iterTail` for `Σ^B_1-IND`. -/
inductive SOWit (T : BoundArithTheory) : Type where
  | constFalse (t : NumTerm) : SOWit T
  | strVarClamp (Z : Nat) (t : NumTerm) : SOWit T
  | strDef (F : SigmaB0StrDef) : SOWit T
  | ite (cond : SigmaB0Form) (t : NumTerm) (w₁ w₂ : SOWit T) : SOWit T
  | iteSat (Y : Nat) (cand : SOWit T) (φ : SigmaB0Form) (t : NumTerm) (w₁ w₂ : SOWit T) : SOWit T
  | letStr (Z : Nat) (t : NumTerm) (hZt : t.hasStrVar Z = false) (g body : SOWit T) : SOWit T
  | numOnes (hT : T = .vtc0) (X : Nat) (nTerm wTerm : NumTerm) : SOWit T
  | bfv (hT : T = .vnc1) (spec : BFVSpec) : SOWit T
  | iterHead (hT : T = .v1) (x Y Z : Nat) (boundTerm lenTerm : NumTerm) (φ : SigmaB0Form)
      (wBase wStep : SOWit T) : SOWit T
  | iterTail (hT : T = .v1) (x Y Z : Nat) (boundTerm lenTerm outLen : NumTerm) (φ : SigmaB0Form)
      (wBase wStep tBase tStep : SOWit T) : SOWit T

/-- Syntactic output length term `w.lenTerm` of a `SOWit T`. -/
def SOWit.lenTerm {T : BoundArithTheory} : SOWit T → NumTerm
  | .constFalse t => t
  | .strVarClamp _ t => t
  | .strDef F => F.lenTerm
  | .ite _ t _ _ => t
  | .iteSat _ _ _ t _ _ => t
  | .letStr _ t _ _ _ => t
  | .numOnes _ _ nTerm wTerm => .mul (.add nTerm .one) wTerm
  | .bfv _ spec => spec.lenTerm
  | .iterHead _ _ _ _ _ lenTerm _ _ _ => lenTerm
  | .iterTail _ _ _ _ _ _ outLen _ _ _ _ _ => outLen

/-- Iterated `(headWord, aliveFlag)` trajectory for `indSigmaB1` witness evaluation. -/
def evalIterState (x Y Z : Nat) (len : Nat) (φ : SigmaB0Form)
    (stepH : (Nat → Nat) → (Nat → Word) → Word)
    (ρ : Nat → Nat) (σ : Nat → Word) (baseH : Word) : Nat → Word × Bool
  | 0 => (padToLen baseH len, true)
  | m + 1 =>
      let prev := evalIterState x Y Z len φ stepH ρ σ baseH m
      let ok := prev.2 && satSigmaB0 (updateEnv ρ x m) (updateEnv σ Y prev.1) φ
      if ok then (padToLen (stepH (updateEnv ρ x m) (updateEnv σ Z prev.1)) len, true)
      else (prev.1, false)

/-- `evalIterState` always maintains exact length `len` on its first component. -/
theorem evalIterState_length (x Y Z len : Nat) (φ : SigmaB0Form)
    (stepH : (Nat → Nat) → (Nat → Word) → Word)
    (ρ : Nat → Nat) (σ : Nat → Word) (baseH : Word) :
    ∀ m : Nat, (evalIterState x Y Z len φ stepH ρ σ baseH m).1.length = len
  | 0 => padToLen_length baseH len
  | m + 1 => by
      dsimp only [evalIterState]
      split_ifs
      · exact padToLen_length _ len
      · exact evalIterState_length x Y Z len φ stepH ρ σ baseH m

/-- Iterated tail-slot witness trajectory synchronized with `evalIterState`. -/
def evalIterTailAux (x Y Z : Nat) (len outLen : Nat) (φ : SigmaB0Form)
    (stepH stepT : (Nat → Nat) → (Nat → Word) → Word)
    (ρ : Nat → Nat) (σ : Nat → Word) (baseH baseT : Word) : Nat → Word
  | 0 => padToLen baseT outLen
  | m + 1 =>
      let prev := evalIterState x Y Z len φ stepH ρ σ baseH m
      let prevT := evalIterTailAux x Y Z len outLen φ stepH stepT ρ σ baseH baseT m
      let ok := prev.2 && satSigmaB0 (updateEnv ρ x m) (updateEnv σ Y prev.1) φ
      if ok then padToLen (stepT (updateEnv ρ x m) (updateEnv σ Z prev.1)) outLen
      else prevT

/-- `evalIterTailAux` always maintains exact length `outLen`. -/
theorem evalIterTailAux_length (x Y Z len outLen : Nat) (φ : SigmaB0Form)
    (stepH stepT : (Nat → Nat) → (Nat → Word) → Word)
    (ρ : Nat → Nat) (σ : Nat → Word) (baseH baseT : Word) :
    ∀ m : Nat, (evalIterTailAux x Y Z len outLen φ stepH stepT ρ σ baseH baseT m).length = outLen
  | 0 => padToLen_length baseT outLen
  | m + 1 => by
      dsimp only [evalIterTailAux]
      split_ifs
      · exact padToLen_length _ outLen
      · exact evalIterTailAux_length x Y Z len outLen φ stepH stepT ρ σ baseH baseT m

/-- Standard two-sorted semantic evaluation of a `SOWit T` witness DAG. -/
def SOWit.eval {T : BoundArithTheory} : SOWit T → (Nat → Nat) → (Nat → Word) → Word
  | .constFalse t, ρ, σ => List.replicate (t.eval ρ σ) false
  | .strVarClamp Z t, ρ, σ => padToLen (σ Z) (t.eval ρ σ)
  | .strDef F, ρ, σ => F.eval ρ σ
  | .ite cond t w₁ w₂, ρ, σ =>
      padToLen (if satSigmaB0 ρ σ cond then w₁.eval ρ σ else w₂.eval ρ σ) (t.eval ρ σ)
  | .iteSat Y cand φ t w₁ w₂, ρ, σ =>
      padToLen (if satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ then w₁.eval ρ σ else w₂.eval ρ σ)
        (t.eval ρ σ)
  | .letStr Z t _ g body, ρ, σ =>
      padToLen (body.eval ρ (updateEnv σ Z (g.eval ρ σ))) (t.eval ρ σ)
  | .numOnes _ X nTerm wTerm, ρ, σ => evalNumOnes (σ X) (nTerm.eval ρ σ) (wTerm.eval ρ σ)
  | .bfv _ spec, ρ, σ => evalBFV spec ρ σ
  | .iterHead _ x Y Z boundTerm lenTerm φ wBase wStep, ρ, σ =>
      (evalIterState x Y Z (lenTerm.eval ρ σ) φ wStep.eval ρ σ (wBase.eval ρ σ)
        (boundTerm.eval ρ σ)).1
  | .iterTail _ x Y Z boundTerm lenTerm outLen φ wBase wStep tBase tStep, ρ, σ =>
      evalIterTailAux x Y Z (lenTerm.eval ρ σ) (outLen.eval ρ σ) φ wStep.eval tStep.eval ρ σ
        (wBase.eval ρ σ) (tBase.eval ρ σ) (boundTerm.eval ρ σ)

/-- Every `w : SOWit T` unconditionally evaluates to a word of exact length `w.lenTerm.eval ρ σ`. -/
@[simp] theorem SOWit.eval_length {T : BoundArithTheory} (w : SOWit T)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (w.eval ρ σ).length = w.lenTerm.eval ρ σ := by
  cases w with
  | constFalse t => exact List.length_replicate
  | strVarClamp Z t => exact padToLen_length _ _
  | strDef F => exact SigmaB0StrDef.eval_length ρ σ F
  | ite _ t _ _ => exact padToLen_length _ _
  | iteSat _ _ _ t _ _ => exact padToLen_length _ _
  | letStr _ t _ _ _ => exact padToLen_length _ _
  | numOnes _ X nTerm wTerm => exact evalNumOnes_length _ _ _
  | bfv _ spec => exact evalBFV_length spec ρ σ
  | iterHead _ x Y Z boundTerm lenTerm φ wBase wStep =>
      exact evalIterState_length x Y Z (lenTerm.eval ρ σ) φ wStep.eval ρ σ (wBase.eval ρ σ) _
  | iterTail _ x Y Z boundTerm lenTerm outLen φ wBase wStep tBase tStep =>
      exact evalIterTailAux_length x Y Z (lenTerm.eval ρ σ) (outLen.eval ρ σ) φ
        wStep.eval tStep.eval ρ σ (wBase.eval ρ σ) (tBase.eval ρ σ) _

/-- Tuple of `SOWit T` witnesses aligned with each `.bExStr` formula in succedent `Δ`. -/
def SOWitList (T : BoundArithTheory) : List SigmaB1Form → Type
  | [] => PUnit
  | .s0 _ :: Δ => SOWitList T Δ
  | .bExStr _ t _ :: Δ => { w : SOWit T // w.lenTerm = t } × SOWitList T Δ

/-- Semantic satisfaction of `Δ` witnessed by `W : SOWitList T Δ` at `(ρ, σ)`. -/
def satSOWitList {T : BoundArithTheory} (ρ : Nat → Nat) (σ : Nat → Word) :
    (Δ : List SigmaB1Form) → SOWitList T Δ → Prop
  | [], _ => False
  | .s0 φ :: Δ, W => satSigmaB0 ρ σ φ = true ∨ satSOWitList ρ σ Δ W
  | .bExStr Y _ φ :: Δ, (w, W) =>
      satSigmaB0 ρ (updateEnv σ Y (w.1.eval ρ σ)) φ = true ∨ satSOWitList ρ σ Δ W

private def SOWitList.ofS0 {T : BoundArithTheory} : (Δ : List SigmaB0Form) → SOWitList T (Δ.map .s0)
  | [] => PUnit.unit
  | _ :: Δ => SOWitList.ofS0 Δ

private theorem satSOWitList_ofS0 {T : BoundArithTheory} (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB0Form),
      (∃ δ ∈ Δ, satSigmaB0 ρ σ δ = true) →
      satSOWitList (T := T) ρ σ (Δ.map .s0) (SOWitList.ofS0 Δ)
  | [], ⟨_, h, _⟩ => by cases h
  | _ :: Δ, ⟨_, hψ, hψt⟩ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact Or.inl hψt
      · exact Or.inr (satSOWitList_ofS0 ρ σ Δ ⟨_, hr, hψt⟩)

private def SOWitList.ite {T : BoundArithTheory} (cond : SigmaB0Form) :
    (Δ : List SigmaB1Form) → SOWitList T Δ → SOWitList T Δ → SOWitList T Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, W₁, W₂ => SOWitList.ite cond Δ W₁ W₂
  | .bExStr _ t _ :: Δ, (w₁, W₁), (w₂, W₂) =>
      (⟨.ite cond t w₁.1 w₂.1, rfl⟩, SOWitList.ite cond Δ W₁ W₂)

private theorem satSOWitList_ite {T : BoundArithTheory} (cond : SigmaB0Form)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (W₁ W₂ : SOWitList T Δ),
      (satSigmaB0 ρ σ cond = true → satSOWitList ρ σ Δ W₁) →
      (satSigmaB0 ρ σ cond = false → satSOWitList ρ σ Δ W₂) →
      satSOWitList ρ σ Δ (SOWitList.ite cond Δ W₁ W₂)
  | [], _, _, h1, h2 => by
      cases hc : satSigmaB0 ρ σ cond with | true => exact h1 hc | false => exact h2 hc
  | .s0 _ :: Δ, W₁, W₂, h1, h2 => by
      cases hc : satSigmaB0 ρ σ cond with
      | true =>
          rcases h1 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satSOWitList_ite cond ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satSOWitList_ite cond ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))
  | .bExStr Y t φ :: Δ, (w₁, W₁), (w₂, W₂), h1, h2 => by
      cases hc : satSigmaB0 ρ σ cond with
      | true =>
          rcases h1 hc with hφ | hr
          · left
            dsimp only [SOWitList.ite, SOWit.eval]
            rw [hc]; simp only [↓reduceIte]
            rw [padToLen_of_eq (by rw [SOWit.eval_length, w₁.2])]
            exact hφ
          · exact Or.inr (satSOWitList_ite cond ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · left
            dsimp only [SOWitList.ite, SOWit.eval]
            rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [padToLen_of_eq (by rw [SOWit.eval_length, w₂.2])]
            exact hφ
          · exact Or.inr (satSOWitList_ite cond ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))

private def SOWitList.iteSat {T : BoundArithTheory} (Y : Nat) (cand : SOWit T) (φ : SigmaB0Form) :
    (Δ : List SigmaB1Form) → SOWitList T Δ → SOWitList T Δ → SOWitList T Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, W₁, W₂ => SOWitList.iteSat Y cand φ Δ W₁ W₂
  | .bExStr _ t _ :: Δ, (w₁, W₁), (w₂, W₂) =>
      (⟨.iteSat Y cand φ t w₁.1 w₂.1, rfl⟩, SOWitList.iteSat Y cand φ Δ W₁ W₂)

private theorem satSOWitList_iteSat {T : BoundArithTheory} (Y : Nat) (cand : SOWit T)
    (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (W₁ W₂ : SOWitList T Δ),
      (satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ = true → satSOWitList ρ σ Δ W₁) →
      (satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ = false → satSOWitList ρ σ Δ W₂) →
      satSOWitList ρ σ Δ (SOWitList.iteSat Y cand φ Δ W₁ W₂)
  | [], _, _, h1, h2 => by
      cases hc : satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ with
      | true => exact h1 hc
      | false => exact h2 hc
  | .s0 _ :: Δ, W₁, W₂, h1, h2 => by
      cases hc : satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ with
      | true =>
          rcases h1 hc with hψ | hr
          · exact Or.inl hψ
          · exact Or.inr (satSOWitList_iteSat Y cand φ ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hψ | hr
          · exact Or.inl hψ
          · exact Or.inr (satSOWitList_iteSat Y cand φ ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))
  | .bExStr V t ψ :: Δ, (w₁, W₁), (w₂, W₂), h1, h2 => by
      cases hc : satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ with
      | true =>
          rcases h1 hc with hψ | hr
          · left
            dsimp only [SOWitList.iteSat, SOWit.eval]
            rw [hc]; simp only [↓reduceIte]
            rw [padToLen_of_eq (by rw [SOWit.eval_length, w₁.2])]
            exact hψ
          · exact Or.inr (satSOWitList_iteSat Y cand φ ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hψ | hr
          · left
            dsimp only [SOWitList.iteSat, SOWit.eval]
            rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [padToLen_of_eq (by rw [SOWit.eval_length, w₂.2])]
            exact hψ
          · exact Or.inr (satSOWitList_iteSat Y cand φ ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))

private def SOWitList.letStr {T : BoundArithTheory} (Z : Nat) (g : SOWit T) :
    (Δ : List SigmaB1Form) → (∀ δ ∈ Δ, δ.hasStrVar Z = false) → SOWitList T Δ → SOWitList T Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, hΔ, W =>
      SOWitList.letStr Z g Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W
  | .bExStr V t ψ :: Δ, hΔ, (w, W) =>
      let h0 := hΔ (.bExStr V t ψ) List.mem_cons_self
      let htZ : t.hasStrVar Z = false := by
        simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at h0; exact h0.1.2
      (⟨.letStr Z t htZ g w.1, rfl⟩,
        SOWitList.letStr Z g Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W)

private theorem numTerm_eval_updateStr_unused_pub (Y : Nat) (w : Word)
    (ρ : Nat → Nat) (σ : Nat → Word) (t : NumTerm) (ht : t.hasStrVar Y = false) :
    t.eval ρ (updateEnv σ Y w) = t.eval ρ σ := by
  dsimp only [NumTerm.eval]
  have hfun : (fun X => (updateEnv σ Y w X).length) =
      updateEnv (fun X => (σ X).length) Y w.length := by
    funext X; by_cases hX : X = Y <;> simp [updateEnv, hX]
  rw [hfun]
  exact evalLen_updateStr_unused Y w.length ρ (fun X => (σ X).length) t ht

private theorem satSOWitList_letStr {T : BoundArithTheory} (Z : Nat) (g : SOWit T)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (hΔ : ∀ δ ∈ Δ, δ.hasStrVar Z = false) (W : SOWitList T Δ),
      satSOWitList ρ (updateEnv σ Z (g.eval ρ σ)) Δ W →
      satSOWitList ρ σ Δ (SOWitList.letStr Z g Δ hΔ W)
  | [], _, _, h => h
  | .s0 ψ :: Δ, hΔ, W, h => by
      rcases h with hψ | hr
      · left
        have h0 : ψ.hasStrVar Z = false := hΔ (.s0 ψ) List.mem_cons_self
        rwa [satSigmaB0_updateStr_unused Z (g.eval ρ σ) σ ψ ρ h0] at hψ
      · exact Or.inr (satSOWitList_letStr Z g ρ σ Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W hr)
  | .bExStr V t ψ :: Δ, hΔ, (w, W), h => by
      rcases h with hψ | hr
      · left
        have h0 := hΔ (.bExStr V t ψ) List.mem_cons_self
        simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h0
        rcases h0 with ⟨⟨hVZ, htZ⟩, hψZ⟩
        dsimp only [SOWitList.letStr, SOWit.eval]
        have hlen : (w.1.eval ρ (updateEnv σ Z (g.eval ρ σ))).length = t.eval ρ σ := by
          rw [SOWit.eval_length, w.2, numTerm_eval_updateStr_unused_pub Z _ ρ σ t htZ]
        rw [padToLen_of_eq hlen]
        have hcomm : updateEnv (updateEnv σ Z (g.eval ρ σ)) V
              (w.1.eval ρ (updateEnv σ Z (g.eval ρ σ))) =
            updateEnv (updateEnv σ V (w.1.eval ρ (updateEnv σ Z (g.eval ρ σ)))) Z (g.eval ρ σ) := by
          funext U
          by_cases hUV : U = V
          · subst hUV; rw [updateEnv_same, updateEnv_ne _ _ hVZ, updateEnv_same]
          · by_cases hUZ : U = Z
            · subst hUZ; rw [updateEnv_ne _ _ hUV, updateEnv_same, updateEnv_same]
            · rw [updateEnv_ne _ _ hUV, updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ,
                updateEnv_ne _ _ hUV]
        rw [hcomm, satSigmaB0_updateStr_unused Z (g.eval ρ σ) _ ψ ρ hψZ] at hψ
        exact hψ
      · exact Or.inr (satSOWitList_letStr Z g ρ σ Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W hr)

private def SOWitList.append {T : BoundArithTheory} {Δ₂ : List SigmaB1Form} :
    (Δ₁ : List SigmaB1Form) → SOWitList T Δ₁ → SOWitList T Δ₂ → SOWitList T (Δ₁ ++ Δ₂)
  | [], _, W₂ => W₂
  | .s0 _ :: Δ₁, W₁, W₂ => SOWitList.append Δ₁ W₁ W₂
  | .bExStr _ _ _ :: Δ₁, (w, W₁), W₂ => (w, SOWitList.append Δ₁ W₁ W₂)

private def SOWitList.split {T : BoundArithTheory} {Δ₂ : List SigmaB1Form} :
    (Δ₁ : List SigmaB1Form) → SOWitList T (Δ₁ ++ Δ₂) → SOWitList T Δ₁ × SOWitList T Δ₂
  | [], W => (PUnit.unit, W)
  | .s0 _ :: Δ₁, W => SOWitList.split Δ₁ W
  | .bExStr _ _ _ :: Δ₁, (w, W) =>
      let p := SOWitList.split Δ₁ W
      ((w, p.1), p.2)

private theorem satSOWitList_split {T : BoundArithTheory} (Δ₁ Δ₂ : List SigmaB1Form)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (W : SOWitList T (Δ₁ ++ Δ₂)),
      satSOWitList ρ σ (Δ₁ ++ Δ₂) W →
      satSOWitList ρ σ Δ₁ (SOWitList.split Δ₁ W).1 ∨
      satSOWitList ρ σ Δ₂ (SOWitList.split Δ₁ W).2 := by
  induction Δ₁ with
  | nil => intro W h; exact Or.inr h
  | cons δ Δ₁ ih =>
      cases δ with
      | s0 _ =>
          intro W h
          rcases h with hφ | hr
          · exact Or.inl (Or.inl hφ)
          · rcases ih W hr with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
      | bExStr _ _ _ =>
          intro ⟨_, W⟩ h
          rcases h with hφ | hr
          · exact Or.inl (Or.inl hφ)
          · rcases ih W hr with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2

private theorem satSOWitList_append {T : BoundArithTheory} (Δ₁ Δ₂ : List SigmaB1Form)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (W₁ : SOWitList T Δ₁) (W₂ : SOWitList T Δ₂),
      (satSOWitList ρ σ Δ₁ W₁ ∨ satSOWitList ρ σ Δ₂ W₂) →
      satSOWitList ρ σ (Δ₁ ++ Δ₂) (SOWitList.append Δ₁ W₁ W₂) := by
  induction Δ₁ with
  | nil => intro _ _ h; rcases h with h1 | h2; exact False.elim h1; exact h2
  | cons δ Δ₁ ih =>
      cases δ with
      | s0 _ =>
          intro W₁ W₂ h
          rcases h with (hφ | h1) | h2
          · exact Or.inl hφ
          · exact Or.inr (ih W₁ W₂ (Or.inl h1))
          · exact Or.inr (ih W₁ W₂ (Or.inr h2))
      | bExStr _ _ _ =>
          intro ⟨_, W₁⟩ W₂ h
          rcases h with (hφ | h1) | h2
          · exact Or.inl hφ
          · exact Or.inr (ih W₁ W₂ (Or.inl h1))
          · exact Or.inr (ih W₁ W₂ (Or.inr h2))

private def SOWitList.iterTail {T : BoundArithTheory} (hT : T = .v1)
    (x Y Z : Nat) (boundTerm lenTerm : NumTerm) (φ : SigmaB0Form) (wBase wStep : SOWit T) :
    (Δ : List SigmaB1Form) → SOWitList T Δ → SOWitList T Δ → SOWitList T Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, WB, WS => SOWitList.iterTail hT x Y Z boundTerm lenTerm φ wBase wStep Δ WB WS
  | .bExStr _ outLen _ :: Δ, (tB, WB), (tS, WS) =>
      (⟨.iterTail hT x Y Z boundTerm lenTerm outLen φ wBase wStep tB.1 tS.1, rfl⟩,
        SOWitList.iterTail hT x Y Z boundTerm lenTerm φ wBase wStep Δ WB WS)

private def satIterTailAt {T : BoundArithTheory} (x Y Z : Nat) (len : Nat) (φ : SigmaB0Form)
    (wBase wStep : SOWit T) (ρ : Nat → Nat) (σ : Nat → Word) (m : Nat) :
    (Δ : List SigmaB1Form) → SOWitList T Δ → SOWitList T Δ → Prop
  | [], _, _ => False
  | .s0 ψ :: Δ, WB, WS =>
      satSigmaB0 ρ σ ψ = true ∨ satIterTailAt x Y Z len φ wBase wStep ρ σ m Δ WB WS
  | .bExStr V outLen ψ :: Δ, (tB, WB), (tS, WS) =>
      let u := evalIterTailAux x Y Z len (outLen.eval ρ σ) φ wStep.eval tS.1.eval ρ σ
        (wBase.eval ρ σ) (tB.1.eval ρ σ) m
      satSigmaB0 ρ (updateEnv σ V u) ψ = true ∨
        satIterTailAt x Y Z len φ wBase wStep ρ σ m Δ WB WS

private theorem satIterTailAt_zero {T : BoundArithTheory} (x Y Z : Nat) (len : Nat)
    (φ : SigmaB0Form) (wBase wStep : SOWit T) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (WB WS : SOWitList T Δ),
      satSOWitList ρ σ Δ WB → satIterTailAt x Y Z len φ wBase wStep ρ σ 0 Δ WB WS
  | [], _, _, h => h
  | .s0 _ :: Δ, WB, WS, h =>
      h.elim Or.inl fun hr => Or.inr (satIterTailAt_zero x Y Z len φ wBase wStep ρ σ Δ WB WS hr)
  | .bExStr V outLen ψ :: Δ, (tB, WB), (_, WS), h => by
      rcases h with hψ | hr
      · left
        dsimp only [evalIterTailAux]
        rw [padToLen_of_eq (by rw [SOWit.eval_length, tB.2])]
        exact hψ
      · exact Or.inr (satIterTailAt_zero x Y Z len φ wBase wStep ρ σ Δ WB WS hr)

private theorem satIterTailAt_stay {T : BoundArithTheory} (x Y Z : Nat) (len : Nat)
    (φ : SigmaB0Form) (wBase wStep : SOWit T) (ρ : Nat → Nat) (σ : Nat → Word) (m : Nat)
    (hok : ((evalIterState x Y Z len φ wStep.eval ρ σ (wBase.eval ρ σ) m).2 &&
      satSigmaB0 (updateEnv ρ x m)
        (updateEnv σ Y (evalIterState x Y Z len φ wStep.eval ρ σ (wBase.eval ρ σ) m).1) φ) = false) :
    ∀ (Δ : List SigmaB1Form) (WB WS : SOWitList T Δ),
      satIterTailAt x Y Z len φ wBase wStep ρ σ m Δ WB WS →
      satIterTailAt x Y Z len φ wBase wStep ρ σ (m + 1) Δ WB WS
  | [], _, _, h => h
  | .s0 _ :: Δ, WB, WS, h =>
      h.elim Or.inl fun hr =>
        Or.inr (satIterTailAt_stay x Y Z len φ wBase wStep ρ σ m hok Δ WB WS hr)
  | .bExStr _ _ _ :: Δ, (_, WB), (_, WS), h => by
      rcases h with hψ | hr
      · left
        dsimp only [evalIterTailAux]
        rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hψ
      · exact Or.inr (satIterTailAt_stay x Y Z len φ wBase wStep ρ σ m hok Δ WB WS hr)

private theorem satIterTailAt_advance {T : BoundArithTheory} (x Y Z : Nat) (len : Nat)
    (φ : SigmaB0Form) (wBase wStep : SOWit T) (ρ : Nat → Nat) (σ : Nat → Word) (m : Nat)
    (hok : ((evalIterState x Y Z len φ wStep.eval ρ σ (wBase.eval ρ σ) m).2 &&
      satSigmaB0 (updateEnv ρ x m)
        (updateEnv σ Y (evalIterState x Y Z len φ wStep.eval ρ σ (wBase.eval ρ σ) m).1) φ) = true) :
    ∀ (Δ : List SigmaB1Form) (_ : ∀ δ ∈ Δ, sigmaB1MaxNumVar δ < x)
      (_ : ∀ δ ∈ Δ, δ.hasStrVar Z = false) (WB WS : SOWitList T Δ),
      satSOWitList (updateEnv ρ x m)
        (updateEnv σ Z (evalIterState x Y Z len φ wStep.eval ρ σ (wBase.eval ρ σ) m).1) Δ WS →
      satIterTailAt x Y Z len φ wBase wStep ρ σ (m + 1) Δ WB WS
  | [], _, _, _, _, h => h
  | .s0 ψ :: Δ, hx_Δ, hZ_Δ, WB, WS, h => by
      rcases h with hψ | hr
      · left
        have hZ0 : ψ.hasStrVar Z = false := hZ_Δ (.s0 ψ) List.mem_cons_self
        have hx0 : ψ.maxVar < x := hx_Δ (.s0 ψ) List.mem_cons_self
        rw [satSigmaB0_updateStr_unused Z _ σ ψ _ hZ0] at hψ
        rwa [satSigmaB0_congr_env σ ψ _ ρ fun y hy =>
          updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hx0))] at hψ
      · exact Or.inr (satIterTailAt_advance x Y Z len φ wBase wStep ρ σ m hok Δ
          (fun δ hδ => hx_Δ δ (List.mem_cons_of_mem _ hδ))
          (fun δ hδ => hZ_Δ δ (List.mem_cons_of_mem _ hδ)) WB WS hr)
  | .bExStr V outLen ψ :: Δ, hx_Δ, hZ_Δ, (tB, WB), (tS, WS), h => by
      rcases h with hψ | hr
      · left
        have hZ0 := hZ_Δ (.bExStr V outLen ψ) List.mem_cons_self
        simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ0
        rcases hZ0 with ⟨⟨hVZ, houtZ⟩, hψZ⟩
        have hx0 : max outLen.maxVar ψ.maxVar < x := hx_Δ (.bExStr V outLen ψ) List.mem_cons_self
        dsimp only [evalIterTailAux]
        rw [hok]; simp only [↓reduceIte]
        let prev1 := (evalIterState x Y Z len φ wStep.eval ρ σ (wBase.eval ρ σ) m).1
        let ρm := updateEnv ρ x m
        let σ' := updateEnv σ Z prev1
        have hout_eq : outLen.eval ρm σ' = outLen.eval ρ σ := by
          rw [numTerm_eval_updateStr_unused_pub Z _ ρm σ outLen houtZ]
          dsimp only [NumTerm.eval]
          exact evalLen_update_above outLen ρ _ x m (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx0)
        have hlen : (tS.1.eval ρm σ').length = outLen.eval ρ σ := by
          rw [SOWit.eval_length, tS.2, hout_eq]
        rw [padToLen_of_eq hlen]
        have hcomm : updateEnv σ' V (tS.1.eval ρm σ') =
            updateEnv (updateEnv σ V (tS.1.eval ρm σ')) Z prev1 := by
          funext U
          by_cases hUV : U = V
          · subst hUV; rw [updateEnv_same, updateEnv_ne _ _ hVZ, updateEnv_same]
          · by_cases hUZ : U = Z
            · subst hUZ; dsimp only [σ']; rw [updateEnv_ne _ _ hUV, updateEnv_same, updateEnv_same]
            · dsimp only [σ']
              rw [updateEnv_ne _ _ hUV, updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ,
                updateEnv_ne _ _ hUV]
        rw [hcomm, satSigmaB0_updateStr_unused Z _ _ ψ ρm hψZ] at hψ
        rwa [satSigmaB0_congr_env _ ψ ρm ρ fun y hy =>
          updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy
            (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hx0)))] at hψ
      · exact Or.inr (satIterTailAt_advance x Y Z len φ wBase wStep ρ σ m hok Δ
          (fun δ hδ => hx_Δ δ (List.mem_cons_of_mem _ hδ))
          (fun δ hδ => hZ_Δ δ (List.mem_cons_of_mem _ hδ)) WB WS hr)

private theorem satIterTailAt_to_satSOWitList {T : BoundArithTheory} (hT : T = .v1)
    (x Y Z : Nat) (boundTerm lenTerm : NumTerm) (φ : SigmaB0Form) (wBase wStep : SOWit T)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (WB WS : SOWitList T Δ),
      satIterTailAt x Y Z (lenTerm.eval ρ σ) φ wBase wStep ρ σ (boundTerm.eval ρ σ) Δ WB WS →
      satSOWitList ρ σ Δ (SOWitList.iterTail hT x Y Z boundTerm lenTerm φ wBase wStep Δ WB WS)
  | [], _, _, h => h
  | .s0 _ :: Δ, WB, WS, h =>
      h.elim Or.inl fun hr =>
        Or.inr (satIterTailAt_to_satSOWitList hT x Y Z boundTerm lenTerm φ wBase wStep ρ σ Δ WB WS hr)
  | .bExStr _ _ _ :: Δ, (_, WB), (_, WS), h =>
      h.elim Or.inl fun hr =>
        Or.inr (satIterTailAt_to_satSOWitList hT x Y Z boundTerm lenTerm φ wBase wStep ρ σ Δ WB WS hr)

private theorem mem_exch_form_so {α : Type} (Γ₁ Γ₂ : List α) (φ ψ γ : α)
    (h : γ ∈ Γ₁ ++ φ :: ψ :: Γ₂) : γ ∈ Γ₁ ++ ψ :: φ :: Γ₂ := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  rcases h with h1 | rfl | rfl | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr h2))

private def SOWitList.default {T : BoundArithTheory} : (Δ : List SigmaB1Form) → SOWitList T Δ
  | [] => PUnit.unit
  | .s0 _ :: Δ => SOWitList.default Δ
  | .bExStr _ t _ :: Δ => (⟨.constFalse t, rfl⟩, SOWitList.default Δ)

private def SecondOrderProof.proofSize {T : BoundArithTheory} :
    {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} →
    SecondOrderProof T L Γ Δ → Nat
  | _, _, _, .ofV0 _ | _, _, _, .ofV0Ext _ | _, _, _, .lenAx _ _ _
  | _, _, _, .comp _ _ _ _ _ _ _ | _, _, _, .numOnesAx _ _ _ _ _ _ _ _
  | _, _, _, .bfvAx _ _ _ _ => 1
  | _, _, _, .weakLen _ p | _, _, _, .weakL _ p | _, _, _, .weakR _ p
  | _, _, _, .contrL _ p | _, _, _, .contrR _ p | _, _, _, .exchL _ _ p
  | _, _, _, .exchR _ _ p | _, _, _, .exStrR _ _ _ _ _ p
  | _, _, _, .exStrRename _ _ _ _ _ p => p.proofSize + 1
  | _, _, _, .cutSigmaB0 _ p₁ p₂ | _, _, _, .cutSigmaB1 _ _ _ _ _ _ _ _ _ p₁ p₂
  | _, _, _, .indSigmaB1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p₁ p₂ =>
      p₁.proofSize + p₂.proofSize + 1

private theorem SecondOrderProof.proofSize_pos {T : BoundArithTheory}
    {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : SecondOrderProof T L Γ Δ) : 0 < π.proofSize := by
  cases π <;> exact Nat.succ_pos _

private def extractSOWitnessAux {T : BoundArithTheory} : (fuel : Nat) →
    {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} →
    (π : SecondOrderProof T L Γ Δ) → π.proofSize ≤ fuel →
    { W : SOWitList T Δ //
      ∀ (ρ : Nat → Nat) (σ : Nat → Word),
        (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSOWitList ρ σ Δ W }
  | 0, _, _, _, π, h => False.elim (Nat.not_lt_of_ge h π.proofSize_pos)
  | _ + 1, _, _, _, .ofV0 π₀, _ =>
      ⟨SOWitList.ofS0 _, fun ρ σ _ hΓ => satSOWitList_ofS0 ρ σ _ (v0Proof_sound π₀ ρ σ hΓ)⟩
  | _ + 1, _, _, _, .ofV0Ext π₀, _ =>
      ⟨SOWitList.ofS0 _, fun ρ σ _ hΓ => satSOWitList_ofS0 ρ σ _ (v0ExtProof_sound π₀ ρ σ hΓ)⟩
  | _ + 1, _, _, _, .lenAx X t hL, _ =>
      ⟨SOWitList.default _, fun ρ σ hLen _ => Or.inl (decide_eq_true (hLen (X, t) hL))⟩
  | fuel + 1, _, _, _, .weakLen _ p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => r.2 ρ σ (fun p hp => hLen p (List.mem_cons_of_mem _ hp)) hΓ⟩
  | fuel + 1, _, _, _, .weakL _ p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => r.2 ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))⟩
  | fuel + 1, _, _, _, .weakR (.s0 _) p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => Or.inr (r.2 ρ σ hLen hΓ)⟩
  | fuel + 1, _, _, _, .weakR (.bExStr _ t _) p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨(⟨.constFalse t, rfl⟩, r.1), fun ρ σ hLen hΓ => Or.inr (r.2 ρ σ hLen hΓ)⟩
  | fuel + 1, _, _, _, .contrL _ p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => r.2 ρ σ hLen fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact hΓ γ List.mem_cons_self
        · exact hΓ γ h1⟩
  | fuel + 1, _, _, _, .contrR (.s0 _) p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => by
        rcases r.2 ρ σ hLen hΓ with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr h3⟩
  | fuel + 1, _, _, _, .contrR (.bExStr Y t φ) p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let w₁ := r.1.1
      let w₂ := r.1.2.1
      let W := r.1.2.2
      ⟨(⟨.iteSat Y w₁.1 φ t w₁.1 w₂.1, rfl⟩, W), fun ρ σ hLen hΓ => by
        rcases r.2 ρ σ hLen hΓ with h1 | h2 | h3
        · left
          dsimp only [SOWit.eval]
          rw [h1]; simp only [↓reduceIte]
          rw [padToLen_of_eq (by rw [SOWit.eval_length, w₁.2])]
          exact h1
        · left
          dsimp only [SOWit.eval]
          cases hc : satSigmaB0 ρ (updateEnv σ Y (w₁.1.eval ρ σ)) φ with
          | true =>
              simp only [↓reduceIte]
              rw [padToLen_of_eq (by rw [SOWit.eval_length, w₁.2])]
              exact hc
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [padToLen_of_eq (by rw [SOWit.eval_length, w₂.2])]
              exact h2
        · exact Or.inr h3⟩
  | fuel + 1, _, _, _, .exchL _ _ p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => r.2 ρ σ hLen fun γ hγ => hΓ γ (mem_exch_form_so _ _ _ _ γ hγ)⟩
  | fuel + 1, _, _, _, @SecondOrderProof.exchR _ _ _ Δ₁ _ (.s0 _) (.s0 _) p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let sp := SOWitList.split Δ₁ r.1
      ⟨SOWitList.append Δ₁ sp.1 sp.2, fun ρ σ hLen hΓ => by
        apply satSOWitList_append Δ₁ _ ρ σ
        rcases satSOWitList_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hLen hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @SecondOrderProof.exchR _ _ _ Δ₁ _ (.s0 _) (.bExStr _ _ _) p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let sp := SOWitList.split Δ₁ r.1
      ⟨SOWitList.append Δ₁ sp.1 sp.2, fun ρ σ hLen hΓ => by
        apply satSOWitList_append Δ₁ _ ρ σ
        rcases satSOWitList_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hLen hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @SecondOrderProof.exchR _ _ _ Δ₁ _ (.bExStr _ _ _) (.s0 _) p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let sp := SOWitList.split Δ₁ r.1
      ⟨SOWitList.append Δ₁ sp.1 sp.2, fun ρ σ hLen hΓ => by
        apply satSOWitList_append Δ₁ _ ρ σ
        rcases satSOWitList_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hLen hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @SecondOrderProof.exchR _ _ _ Δ₁ _ (.bExStr _ _ _) (.bExStr _ _ _) p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let sp := SOWitList.split Δ₁ r.1
      ⟨SOWitList.append Δ₁ sp.1 (sp.2.2.1, sp.2.1, sp.2.2.2), fun ρ σ hLen hΓ => by
        apply satSOWitList_append Δ₁ _ ρ σ
        rcases satSOWitList_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hLen hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, .exStrR Y t φ F hlen p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨(⟨.strDef F, hlen⟩, r.1), fun ρ σ hLen hΓ => by
        rcases r.2 ρ σ hLen hΓ with h1 | h2
        · left; dsimp only [SOWit.eval]; rwa [satSigmaB0_substStr] at h1
        · exact Or.inr h2⟩
  | fuel + 1, _, _, _, .exStrRename Y Z t φ hL p₁, h =>
      let r := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨(⟨.strVarClamp Z t, rfl⟩, r.1), fun ρ σ hLen hΓ => by
        rcases r.2 ρ σ hLen hΓ with h1 | h2
        · left
          dsimp only [SOWit.eval]
          rw [padToLen_of_eq (hLen (Z, t) hL)]
          rwa [satSigmaB0_renameStr] at h1
        · exact Or.inr h2⟩
  | _ + 1, _, _, _, .comp Y t ψ x _ hY_t hY_ψ, _ =>
      let F : SigmaB0StrDef := { lenTerm := t, bitVar := x, bitForm := ψ }
      ⟨(⟨.strDef F, rfl⟩, SOWitList.default _), fun ρ σ _ _ => by
        left
        dsimp only [SOWit.eval, satSigmaB0]
        rw [numTerm_eval_updateStr_unused_pub Y _ ρ σ t hY_t, List.all_eq_true]
        intro k hk
        have hk_lt : k < t.eval ρ σ := List.mem_range.mp hk
        rw [satSigmaB0_iff]
        have hmem : satSigmaB0 (updateEnv ρ x k) (updateEnv σ Y (F.eval ρ σ)) (.mem (.var x) Y) =
            satSigmaB0 (updateEnv ρ x k) σ ψ := by
          dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, updateEnv_same, SigmaB0StrDef.eval_lookup]
          dsimp only [F]
          rw [decide_eq_true hk_lt, Bool.true_and]
        rw [hmem, satSigmaB0_updateStr_unused Y (F.eval ρ σ) σ ψ (updateEnv ρ x k) hY_ψ]
        cases satSigmaB0 (updateEnv ρ x k) σ ψ <;> rfl⟩
  | fuel + 1, _, _, Δ, .cutSigmaB0 φ p₁ p₂, h =>
      let r₁ := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let r₂ := extractSOWitnessAux fuel p₂ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      ⟨SOWitList.ite φ Δ r₂.1 r₁.1, fun ρ σ hLen hΓ => by
        refine satSOWitList_ite φ ρ σ Δ r₂.1 r₁.1 (fun hφ => ?_) (fun hφ => ?_)
        · exact r₂.2 ρ σ hLen fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hr; exact hφ; exact hΓ γ hr
        · rcases r₁.2 ρ σ hLen hΓ with h1 | h2
          · rw [hφ] at h1; cases h1
          · exact h2⟩
  | fuel + 1, Lc, Γc, Δc, .cutSigmaB1 Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ p₁ p₂, h =>
      let r₁ := extractSOWitnessAux fuel p₁ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let r₂ := extractSOWitnessAux fuel p₂ (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let g := r₁.1.1
      let W₁ := r₁.1.2
      let W₂' := SOWitList.letStr Z g.1 Δc hZ_Δ r₂.1
      ⟨SOWitList.iteSat Y g.1 φ Δc W₂' W₁, fun ρ σ hLen hΓ => by
        refine satSOWitList_iteSat Y g.1 φ ρ σ Δc W₂' W₁ (fun hc => ?_) (fun hc => ?_)
        · let u := g.1.eval ρ σ
          let σ' := updateEnv σ Z u
          have hLen' : ∀ p ∈ (Z, t) :: Lc, (σ' p.1).length = p.2.eval ρ σ' := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · dsimp only [σ', u]
              rw [updateEnv_same, SOWit.eval_length, g.2,
                numTerm_eval_updateStr_unused_pub Z _ ρ σ t hZ_t]
            · obtain ⟨hne, hnu⟩ := hZ_L p hp'
              dsimp only [σ']
              rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused_pub Z _ ρ σ p.2 hnu]
              exact hLen p hp'
          have hΓ' : ∀ γ ∈ sigmaB0RenameStr Y Z φ :: Γc, satSigmaB0 ρ σ' γ = true := by
            intro γ hγ
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · rw [satSigmaB0_renameStr_update Y Z u φ hZ_φ ρ σ]; exact hc
            · rw [satSigmaB0_updateStr_unused Z u σ γ ρ (hZ_Γ γ hγ')]; exact hΓ γ hγ'
          exact satSOWitList_letStr Z g.1 ρ σ Δc hZ_Δ r₂.1 (r₂.2 ρ σ' hLen' hΓ')
        · rcases r₁.2 ρ σ hLen hΓ with h1 | h2
          · dsimp only [g] at hc; rw [h1] at hc; cases hc
          · exact h2⟩
  | _ + 1, _, _, _, .numOnesAx hT X Y nTerm wTerm hY_X hY_n hY_w, _ =>
      ⟨(⟨.numOnes hT X nTerm wTerm, rfl⟩, SOWitList.default _), fun ρ σ _ _ =>
        Or.inl (sat_numOnesForm_evalNumOnes X Y nTerm wTerm (Ne.symm hY_X) hY_n hY_w ρ σ)⟩
  | _ + 1, _, _, _, .bfvAx hT spec Y hY, _ =>
      ⟨(⟨.bfv hT spec, rfl⟩, SOWitList.default _), fun ρ σ _ _ =>
        Or.inl (sat_bfvForm_evalBFV spec Y hY ρ σ)⟩
  | fuel + 1, _, _, _, @SecondOrderProof.indSigmaB1 _ Lc Γc Δc hT x boundTerm lenTerm Y Z φ
      hx_L hx_Γ hx_Δ hx_b hx_len hZ_L hZ_b hZ_len hZ_Γ hZ_Δ hZ_φ hY_b pB pS, h =>
      let rB := extractSOWitnessAux fuel pB (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let rS := extractSOWitnessAux fuel pS (by dsimp only [SecondOrderProof.proofSize] at h; omega)
      let wB := rB.1.1
      let WB := rB.1.2
      let wS := rS.1.1
      let WS := rS.1.2
      ⟨(⟨.iterHead hT x Y Z boundTerm lenTerm φ wB.1 wS.1, rfl⟩,
        SOWitList.iterTail hT x Y Z boundTerm lenTerm φ wB.1 wS.1 Δc WB WS),
      fun ρ σ hLen hΓ => by
        let B := boundTerm.eval ρ σ
        let len := lenTerm.eval ρ σ
        let st := fun m => evalIterState x Y Z len φ wS.1.eval ρ σ (wB.1.eval ρ σ) m
        have hsync : ∀ m ≤ B,
            ((st m).2 = true ∧ satSigmaB0 (updateEnv ρ x m) (updateEnv σ Y (st m).1) φ = true) ∨
            (((st m).2 = false ∨ satSigmaB0 (updateEnv ρ x m) (updateEnv σ Y (st m).1) φ = false) ∧
              satIterTailAt x Y Z len φ wB.1 wS.1 ρ σ m Δc WB WS) := by
          intro m hm
          induction m with
          | zero =>
              have h0_eq : (st 0).1 = wB.1.eval ρ σ := by
                dsimp only [st, evalIterState]
                exact padToLen_of_eq (by rw [SOWit.eval_length, wB.2])
              cases hc : satSigmaB0 (updateEnv ρ x 0) (updateEnv σ Y (st 0).1) φ with
              | true => exact Or.inl ⟨rfl, rfl⟩
              | false =>
                  right
                  refine ⟨Or.inr rfl, satIterTailAt_zero x Y Z len φ wB.1 wS.1 ρ σ Δc WB WS ?_⟩
                  rcases rB.2 ρ σ hLen hΓ with hhead | htail
                  · rw [satSigmaB0_substNum] at hhead
                    dsimp only [NumTerm.eval, NumTerm.evalLen] at hhead
                    rw [← h0_eq, hc] at hhead; cases hhead
                  · exact htail
          | succ m ihm =>
              rcases ihm (Nat.le_of_succ_le hm) with ⟨halive, hsat_m⟩ | ⟨hdead, htail_m⟩
              · have hok : ((st m).2 && satSigmaB0 (updateEnv ρ x m) (updateEnv σ Y (st m).1) φ) = true := by
                  rw [halive, hsat_m]; rfl
                let ρm := updateEnv ρ x m
                let σ' := updateEnv σ Z (st m).1
                have hlen_m : (st m).1.length = len := evalIterState_length _ _ _ _ _ _ _ _ _ m
                have hLen' : ∀ p ∈ (Z, lenTerm) :: Lc, (σ' p.1).length = p.2.eval ρm σ' := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · dsimp only [σ']
                    rw [updateEnv_same, numTerm_eval_updateStr_unused_pub Z _ ρm σ lenTerm hZ_len]
                    change (st m).1.length = lenTerm.evalLen ρm (fun U => (σ U).length)
                    rw [evalLen_update_above lenTerm ρ _ x m hx_len]; exact hlen_m
                  · obtain ⟨hne, hnu⟩ := hZ_L p hp'
                    dsimp only [σ']
                    rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused_pub Z _ ρm σ p.2 hnu]
                    change (σ p.1).length = p.2.evalLen ρm (fun U => (σ U).length)
                    rw [evalLen_update_above p.2 ρ _ x m (hx_L p hp')]; exact hLen p hp'
                have hΓ' : ∀ γ ∈ .lt (.var x) boundTerm :: sigmaB0RenameStr Y Z φ :: Γc,
                    satSigmaB0 ρm σ' γ = true := by
                  intro γ hγ
                  rcases List.mem_cons.mp hγ with rfl | h1
                  · dsimp only [satSigmaB0]
                    apply decide_eq_true
                    dsimp only [NumTerm.eval, NumTerm.evalLen, ρm, σ']
                    rw [updateEnv_same, evalLen_update_above boundTerm ρ _ x m hx_b]
                    have hbZ : boundTerm.evalLen ρ (fun U => (updateEnv σ Z (st m).1 U).length) = B :=
                      numTerm_eval_updateStr_unused_pub Z _ ρ σ boundTerm hZ_b
                    rw [hbZ]; omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · rw [satSigmaB0_renameStr_update Y Z (st m).1 φ hZ_φ ρm σ]; exact hsat_m
                    · rw [satSigmaB0_updateStr_unused Z _ σ γ ρm (hZ_Γ γ h2),
                        satSigmaB0_congr_env σ γ ρm ρ fun y hy =>
                          updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hx_Γ γ h2)))]
                      exact hΓ γ h2
                have hlen_wS : (wS.1.eval ρm σ').length = len := by
                  rw [SOWit.eval_length, wS.2,
                    numTerm_eval_updateStr_unused_pub Z _ ρm σ lenTerm hZ_len]
                  change lenTerm.evalLen ρm (fun U => (σ U).length) = len
                  exact evalLen_update_above lenTerm ρ _ x m hx_len
                have hst_succ : st (m + 1) = (wS.1.eval ρm σ', true) := by
                  dsimp only [st, evalIterState]
                  change (if ((st m).2 && satSigmaB0 (updateEnv ρ x m) (updateEnv σ Y (st m).1) φ)
                    then (padToLen (wS.1.eval ρm σ') len, true) else ((st m).1, false)) = _
                  rw [hok]; simp only [↓reduceIte, padToLen_of_eq hlen_wS]
                cases hc : satSigmaB0 (updateEnv ρ x (m + 1)) (updateEnv σ Y (st (m + 1)).1) φ with
                | true => exact Or.inl ⟨by rw [hst_succ], rfl⟩
                | false =>
                    right
                    refine ⟨Or.inr rfl, satIterTailAt_advance x Y Z len φ wB.1 wS.1 ρ σ m hok
                      Δc hx_Δ hZ_Δ WB WS ?_⟩
                    rcases rS.2 ρm σ' hLen' hΓ' with hhead | htail
                    · exfalso
                      rw [satSigmaB0_substNum] at hhead
                      have hupd : updateEnv ρm x ((NumTerm.add (.var x) .one).eval ρm
                          (updateEnv σ' Y (wS.1.eval ρm σ'))) = updateEnv ρ x (m + 1) := by
                        funext y; by_cases hy : y = x
                        · subst hy; simp [ρm, NumTerm.eval, NumTerm.evalLen, updateEnv]
                        · simp [ρm, updateEnv, hy]
                      rw [hupd] at hhead
                      have hw2 : satSigmaB0 (updateEnv ρ x (m + 1))
                          (updateEnv σ Y (wS.1.eval ρm σ')) φ = true := by
                        rcases hZ_φ with rfl | hZφ
                        · have heq : updateEnv σ' Z (wS.1.eval ρm σ') =
                              updateEnv σ Z (wS.1.eval ρm σ') := by
                            funext U; by_cases hU : U = Z <;> simp [σ', updateEnv, hU]
                          rwa [heq] at hhead
                        · by_cases hZY : Z = Y
                          · subst hZY
                            have heq : updateEnv σ' Z (wS.1.eval ρm σ') =
                                updateEnv σ Z (wS.1.eval ρm σ') := by
                              funext U; by_cases hU : U = Z <;> simp [σ', updateEnv, hU]
                            rwa [heq] at hhead
                          · have hswap : updateEnv σ' Y (wS.1.eval ρm σ') =
                                updateEnv (updateEnv σ Y (wS.1.eval ρm σ')) Z (st m).1 := by
                              funext U
                              by_cases hUY : U = Y
                              · subst hUY; rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hZY), updateEnv_same]
                              · by_cases hUZ : U = Z
                                · subst hUZ; simp [σ', updateEnv, hUY]
                                · simp [σ', updateEnv, hUY, hUZ]
                            rw [hswap, satSigmaB0_updateStr_unused Z _ _ φ _ hZφ] at hhead
                            exact hhead
                      rw [hst_succ] at hc; dsimp only at hc
                      rw [hw2] at hc; cases hc
                    · exact htail
              · have hok : ((st m).2 && satSigmaB0 (updateEnv ρ x m) (updateEnv σ Y (st m).1) φ) = false := by
                  rcases hdead with hf | hf <;> simp [hf]
                have hst_succ2 : (st (m + 1)).2 = false := by
                  dsimp only [st, evalIterState]
                  change (if ((st m).2 && satSigmaB0 (updateEnv ρ x m) (updateEnv σ Y (st m).1) φ)
                    then (padToLen _ len, true) else ((st m).1, false)).2 = false
                  rw [hok]; rfl
                exact Or.inr ⟨Or.inl hst_succ2,
                  satIterTailAt_stay x Y Z len φ wB.1 wS.1 ρ σ m hok Δc WB WS htail_m⟩
        rcases hsync B (Nat.le_refl B) with ⟨_, hsatB⟩ | ⟨_, htailB⟩
        · left
          dsimp only [SOWit.eval]
          rw [satSigmaB0_substNum, numTerm_eval_updateStr_unused_pub Y _ ρ σ boundTerm hY_b]
          exact hsatB
        · exact Or.inr (satIterTailAt_to_satSOWitList hT x Y Z boundTerm lenTerm φ wB.1 wS.1
            ρ σ Δc WB WS htailB)⟩

/-- **Constructive Unified Witness Extraction (`[propext, Quot.sound]`):**
Every `SecondOrderProof T L Γ Δ` constructively yields a witness tuple `W : SOWitList T Δ`
satisfying `Δ` at every `(ρ, σ)` meeting the length assumptions `L` and `Σ^B_0` hypotheses `Γ`. -/
def extractSOWitness {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} (π : SecondOrderProof T L Γ Δ) :
    { W : SOWitList T Δ //
      ∀ (ρ : Nat → Nat) (σ : Nat → Word),
        (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSOWitList ρ σ Δ W } :=
  extractSOWitnessAux π.proofSize π (Nat.le_refl _)


/-! ## Section 2: Exact Complexity-Class Witnessing (`AC⁰`, `TC⁰`, `NC¹`, `BinaryMachine FP`) -/

private theorem numTerm_evalLen_le_pow :
    ∀ (t : NumTerm) (B : Nat) (_ : 2 ≤ B) (ρ L : Nat → Nat),
      (∀ x, ρ x ≤ B) → (∀ U, L U ≤ B) → t.evalLen ρ L ≤ B ^ t.polyExp
  | .zero, B, hB, _, _, _, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; exact Nat.zero_le _
  | .one, B, hB, _, _, _, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; rw [Nat.pow_one]; omega
  | .var x, B, _, ρ, _, hρ, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; rw [Nat.pow_one]; exact hρ x
  | .len U, B, _, _, L, _, hL => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; rw [Nat.pow_one]; exact hL U
  | .add t₁ t₂, B, hB, ρ, L, hρ, hL => by
      have h1 := numTerm_evalLen_le_pow t₁ B hB ρ L hρ hL
      have h2 := numTerm_evalLen_le_pow t₂ B hB ρ L hρ hL
      let m := max t₁.polyExp t₂.polyExp
      have hm1 : B ^ t₁.polyExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm2 : B ^ t₂.polyExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      calc t₁.evalLen ρ L + t₂.evalLen ρ L ≤ 2 * B ^ m := by omega
        _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hB
        _ = B ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | .mul t₁ t₂, B, hB, ρ, L, hρ, hL => by
      have h1 := numTerm_evalLen_le_pow t₁ B hB ρ L hρ hL
      have h2 := numTerm_evalLen_le_pow t₂ B hB ρ L hρ hL
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      rw [Nat.pow_add]
      exact Nat.mul_le_mul h1 h2

/-! ### 2.1: `V⁰` `Σ^B_1` Witnessing in `AC⁰` -/

private def clampStrDef (F : SigmaB0StrDef) (t : NumTerm) : SigmaB0StrDef :=
  let v := max t.maxVar F.maxVar + 1
  { lenTerm := t
    bitVar := v
    bitForm := .and (.lt (.var v) F.lenTerm) (F.bitForm.substNum F.bitVar (.var v)) }

private theorem clampStrDef_eval (F : SigmaB0StrDef) (t : NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (clampStrDef F t).eval ρ σ = padToLen (F.eval ρ σ) (t.eval ρ σ) := by
  apply List.ext_getElem
  · rw [SigmaB0StrDef.eval_length, padToLen_length]; rfl
  · intro i h1 h2
    have hi : i < t.eval ρ σ := by rw [SigmaB0StrDef.eval_length] at h1; exact h1
    let l1 := (clampStrDef F t).eval ρ σ
    let l2 := padToLen (F.eval ρ σ) (t.eval ρ σ)
    have hL : l1[i]'h1 = OracleCircuit.lookup l1 i := by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h1, Option.getD_some]
    have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
    rw [hL, hR, padToLen_lookup _ hi, SigmaB0StrDef.eval_lookup, SigmaB0StrDef.eval_lookup]
    have hdec : decide (i < (clampStrDef F t).lenTerm.eval ρ σ) = true := decide_eq_true hi
    rw [hdec, Bool.true_and]
    dsimp only [clampStrDef]
    let v := max t.maxVar F.maxVar + 1
    have hvLen : F.lenTerm.maxVar < v := by dsimp only [v, SigmaB0StrDef.maxVar]; omega
    have hvBit : F.bitForm.maxVar < v := by dsimp only [v, SigmaB0StrDef.maxVar]; omega
    have hlt_eq : (F.lenTerm.eval (updateEnv ρ v i) σ) = F.lenTerm.eval ρ σ :=
      evalLen_update_above F.lenTerm ρ _ v i hvLen
    have hbit_eq : satSigmaB0 (updateEnv ρ v i) σ (F.bitForm.substNum F.bitVar (.var v)) =
        satSigmaB0 (updateEnv ρ F.bitVar i) σ F.bitForm := by
      rw [satSigmaB0_substNum]
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      refine satSigmaB0_congr_env σ F.bitForm _ _ fun y hy => ?_
      by_cases hyb : y = F.bitVar
      · subst hyb; simp
      · have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hvBit)
        simp [updateEnv, hyb, hyv]
    dsimp only [satSigmaB0, NumTerm.eval] at hlt_eq hbit_eq ⊢
    simp only [NumTerm.evalLen, updateEnv_same]
    rw [hlt_eq, hbit_eq]
    by_cases hlt : i < F.lenTerm.evalLen ρ (fun X => (σ X).length) <;> simp [hlt]

private def soWitV0ToStrDef : (w : SOWit .v0) →
    { F : SigmaB0StrDef // F.lenTerm = w.lenTerm ∧ ∀ ρ σ, F.eval ρ σ = w.eval ρ σ }
  | .constFalse t =>
      ⟨{ lenTerm := t, bitVar := 0, bitForm := .const false }, rfl, fun ρ σ => by
        apply List.ext_getElem (by simp [SOWit.eval])
        intro i _ _; simp [SigmaB0StrDef.eval, SOWit.eval, satSigmaB0]⟩
  | .strVarClamp Z t =>
      let v := t.maxVar + 1
      ⟨{ lenTerm := t, bitVar := v, bitForm := .mem (.var v) Z }, rfl, fun ρ σ => by
        apply List.ext_getElem (by simp [SOWit.eval])
        intro i h1 h2
        have hi : i < t.eval ρ σ := by rw [SigmaB0StrDef.eval_length] at h1; exact h1
        dsimp only [SOWit.eval] at h2 ⊢
        let l2 := padToLen (σ Z) (t.eval ρ σ)
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup (σ Z) hi]
        simp [SigmaB0StrDef.eval, satSigmaB0, NumTerm.eval, NumTerm.evalLen]⟩
  | .strDef F => ⟨F, rfl, fun _ _ => rfl⟩
  | .ite cond t w₁ w₂ =>
      let r₁ := soWitV0ToStrDef w₁
      let r₂ := soWitV0ToStrDef w₂
      let F₁ := clampStrDef r₁.1 t
      let F₂ := clampStrDef r₂.1 t
      ⟨SigmaB0StrDef.ite cond F₁ F₂, rfl, fun ρ σ => by
        rw [SigmaB0StrDef.eval_ite cond F₁ F₂ rfl ρ σ]
        dsimp only [SOWit.eval]
        cases satSigmaB0 ρ σ cond with
        | true => simp only [↓reduceIte, F₁, clampStrDef_eval, r₁.2.2]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, F₂, clampStrDef_eval, r₂.2.2]⟩
  | .iteSat Y cand φ t w₁ w₂ =>
      let rc := soWitV0ToStrDef cand
      let r₁ := soWitV0ToStrDef w₁
      let r₂ := soWitV0ToStrDef w₂
      let F₁ := clampStrDef r₁.1 t
      let F₂ := clampStrDef r₂.1 t
      ⟨SigmaB0StrDef.ite (φ.substStr Y rc.1) F₁ F₂, rfl, fun ρ σ => by
        rw [SigmaB0StrDef.eval_ite (φ.substStr Y rc.1) F₁ F₂ rfl ρ σ,
          satSigmaB0_substStr, rc.2.2]
        dsimp only [SOWit.eval]
        cases satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ with
        | true => simp only [↓reduceIte, F₁, clampStrDef_eval, r₁.2.2]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, F₂, clampStrDef_eval, r₂.2.2]⟩
  | .letStr Z t hZt g body =>
      let rg := soWitV0ToStrDef g
      let rb := soWitV0ToStrDef body
      let Fb := clampStrDef rb.1 t
      ⟨Fb.substStr Z rg.1,
        by dsimp only [SigmaB0StrDef.substStr, Fb, clampStrDef]
           exact NumTerm.substStrLen_unused Z rg.1.lenTerm t hZt,
        fun ρ σ => by
          rw [SigmaB0StrDef.eval_substStr, clampStrDef_eval, rg.2.2, rb.2.2,
            numTerm_eval_updateStr_unused_pub Z _ ρ σ t hZt]; rfl⟩
  | .numOnes hT .. => by cases hT
  | .bfv hT .. => by cases hT
  | .iterHead hT .. => by cases hT
  | .iterTail hT .. => by cases hT

/-- Every `SigmaB0StrDef` whose length term depends only on `|X₀|` defines an `AC0Witnessable`
multi-bit string function. -/
theorem sigmaB0StrDef_ac0Witnessable (F : SigmaB0StrDef) :
    AC0Witnessable (fun x => F.eval (fun _ => 0) (singleStr x))
      (fun n => F.lenTerm.evalLen (fun _ => 0) (singleLen n)) := by
  refine ⟨fun x => by rw [SigmaB0StrDef.eval_length]; dsimp only [NumTerm.eval]; rw [singleStr_len],
    F.bitForm.qdepth, F.lenTerm.polyExp * F.bitForm.sizeExp,
    fun n i => pwTranslate n (updateEnv (fun _ => 0) F.bitVar i) F.bitForm,
    fun n i hi => ?_⟩
  refine ⟨pwTranslate_hasNoXor n F.bitForm _, pwTranslate_depth_le n F.bitForm _, ?_, fun x hx => ?_⟩
  · let B := (n + 2) ^ F.lenTerm.polyExp
    have hB : n + 2 ≤ B := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) (n + 2)
    have hiB : i ≤ B := by
      have hlen : F.lenTerm.evalLen (fun _ => 0) (singleLen n) ≤ B :=
        numTerm_evalLen_le_pow F.lenTerm (n + 2) (by omega) _ _
          (fun _ => Nat.zero_le _) (fun U => by dsimp only [singleLen]; split_ifs <;> omega)
      dsimp only at hi; omega
    have hsz := pwTranslate_size_le_pow n F.bitForm B hB
      (updateEnv (fun _ => 0) F.bitVar i) fun y => by
        by_cases hy : y = F.bitVar
        · subst hy; rw [updateEnv_same]; exact hiB
        · rw [updateEnv_ne _ _ hy]; exact Nat.zero_le _
    rwa [← Nat.pow_mul] at hsz
  · rw [eval_pwTranslate_word hx, SigmaB0StrDef.eval_lookup]
    have hlen : F.lenTerm.eval (fun _ => 0) (singleStr x) =
        F.lenTerm.evalLen (fun _ => 0) (singleLen n) := by
      dsimp only [NumTerm.eval]; rw [singleStr_len, hx]
    rw [hlen, decide_eq_true hi, Bool.true_and]

/-- **Cook–Nguyen `V⁰` `Σ^B_1` Witnessing in `AC⁰` (`V0SigmaB1Proof` bridge):**
Every `V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) φ]` is witnessed by an `AC0Witnessable` string
function `G : Word → Word` of length `|X₀|`. -/
theorem v0_witnessing_in_ac0 (φ : SigmaB0Form)
    (π : V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) φ]) :
    ∃ G : Word → Word,
      AC0Witnessable G id ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  obtain ⟨F, hFlen, hFsat, d, k, hAC0⟩ := v0_sigma11_witnessing_in_ac0 φ π
  refine ⟨fun x => F.eval (fun _ => 0) (singleStr x), ⟨fun x => ?_, d, k,
    fun n i => pwTranslate n (updateEnv (fun _ => 0) F.bitVar i) F.bitForm, hAC0⟩, hFsat⟩
  rw [SigmaB0StrDef.eval_length, hFlen]; simp [NumTerm.eval, NumTerm.evalLen, singleStr]

/-- **Cook–Nguyen `V⁰` `Σ^B_1` Witnessing in `AC⁰` (Unified Calculus `V0CalcProof`):**
Every `V0CalcProof [] [] [.bExStr 1 lenTerm φ]` is witnessed by an `AC0Witnessable` string function
of length `lenTerm(|X₀|)`. -/
theorem v0Calc_sigmaB1_witnessing_in_ac0 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : V0CalcProof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      AC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  let r := extractSOWitness π
  let w := r.1.1
  let F := soWitV0ToStrDef w.1
  have hFlen : F.1.lenTerm = lenTerm := F.2.1.trans w.2
  refine ⟨fun x => F.1.eval (fun _ => 0) (singleStr x), ?_, fun x => ?_⟩
  · simpa only [hFlen] using sigmaB0StrDef_ac0Witnessable F.1
  · rcases r.2 (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h) with h1 | h2
    · dsimp only; rw [F.2.2]; exact h1
    · exact False.elim h2

/-! ### 2.2: `VTC⁰` `Σ^B_1` Witnessing in `TC⁰` (Constant-Depth Unit-Weight `TC0Circuit`s) -/

private theorem tc0Depths_length (gs : List TC0GateOp) : (tc0Depths gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
      unfold tc0Depths at ih ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_append, List.length_singleton, List.length_singleton, ih]

private theorem tc0EvalGates_length (x : Word) (gs : List TC0GateOp) (prev : List Bool) :
    (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [tc0EvalGates]
  | cons g gs ih =>
      simp only [tc0EvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem tc0EvalGates_append_eq (x : Word) (gs₁ gs₂ : List TC0GateOp) (prev : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ prev) :=
  List.foldl_append

private theorem tc0EvalGates_prefix_eq (x : Word) (gs₁ gs₂ : List TC0GateOp) (prev : List Bool) :
    ∃ sfx, tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₁ prev ++ sfx := by
  rw [tc0EvalGates_append_eq]
  generalize tc0EvalGates x gs₁ prev = p
  induction gs₂ generalizing p with
  | nil => exact ⟨[], (List.append_nil p).symm⟩
  | cons g gs ih =>
      obtain ⟨sfx, hsfx⟩ := ih (p ++ [g.eval x p])
      exact ⟨g.eval x p :: sfx, by simpa [tc0EvalGates, List.append_assoc] using hsfx⟩

private theorem tc0EvalGates_lookup_mono (x : Word) (gs₁ gs₂ : List TC0GateOp)
    {w : Nat} (hw : w < gs₁.length) :
    OracleCircuit.lookup (tc0EvalGates x (gs₁ ++ gs₂) []) w =
      OracleCircuit.lookup (tc0EvalGates x gs₁ []) w := by
  obtain ⟨sfx, hsfx⟩ := tc0EvalGates_prefix_eq x gs₁ gs₂ []
  rw [hsfx]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_left (by rw [tc0EvalGates_length]; simp; exact hw)]

private theorem tc0EvalGates_lookup_last (x : Word) (gs : List TC0GateOp) (g : TC0GateOp) :
    OracleCircuit.lookup (tc0EvalGates x (gs ++ [g]) []) gs.length =
      g.eval x (tc0EvalGates x gs []) := by
  rw [tc0EvalGates_append_eq]
  change OracleCircuit.lookup (tc0EvalGates x gs [] ++ [g.eval x (tc0EvalGates x gs [])]) gs.length = _
  dsimp only [OracleCircuit.lookup]
  have hlen : (tc0EvalGates x gs []).length = gs.length := by
    rw [tc0EvalGates_length]; simp
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

private theorem tc0Depths_prefix_eq (gs₁ gs₂ : List TC0GateOp) :
    ∃ sfx, tc0Depths (gs₁ ++ gs₂) = tc0Depths gs₁ ++ sfx := by
  unfold tc0Depths; rw [List.foldl_append]
  generalize gs₁.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) [] = ds₁
  induction gs₂ generalizing ds₁ with
  | nil => exact ⟨[], (List.append_nil ds₁).symm⟩
  | cons g gs ih =>
      obtain ⟨sfx, hsfx⟩ := ih (ds₁ ++ [tc0GateDepth ds₁ g])
      exact ⟨tc0GateDepth ds₁ g :: sfx, by simpa [List.append_assoc] using hsfx⟩

private theorem tc0Depths_getD_mono (gs₁ gs₂ : List TC0GateOp) {w : Nat} (hw : w < gs₁.length) :
    (tc0Depths (gs₁ ++ gs₂)).getD w 0 = (tc0Depths gs₁).getD w 0 := by
  obtain ⟨sfx, hsfx⟩ := tc0Depths_prefix_eq gs₁ gs₂
  rw [hsfx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [tc0Depths_length]; exact hw)]

private theorem tc0Depths_getD_last (gs : List TC0GateOp) (g : TC0GateOp) :
    (tc0Depths (gs ++ [g])).getD gs.length 0 = tc0GateDepth (tc0Depths gs) g := by
  have h : tc0Depths (gs ++ [g]) = tc0Depths gs ++ [tc0GateDepth (tc0Depths gs) g] := by
    unfold tc0Depths; rw [List.foldl_append]; rfl
  rw [h, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [tc0Depths_length]), tc0Depths_length, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private def tc0GateUnitWeight : TC0GateOp → Prop
  | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ 1
  | _ => True

private def TC0Inv (n D : Nat) (gs : List TC0GateOp) : Prop :=
  (∀ i : Fin gs.length, (gs[i.val]).valid n i.val = true) ∧
  (∀ i < gs.length, (tc0Depths gs).getD i 0 ≤ D) ∧
  (∀ g ∈ gs, tc0GateUnitWeight g)

private theorem TC0Inv.mono_depth {n D₁ D₂ : Nat} {gs : List TC0GateOp}
    (h : TC0Inv n D₁ gs) (hle : D₁ ≤ D₂) : TC0Inv n D₂ gs :=
  ⟨h.1, fun i hi => Nat.le_trans (h.2.1 i hi) hle, h.2.2⟩

private theorem unitWeights2 : ∀ w ∈ ([1, 1] : List Int), w.natAbs ≤ 1 := by decide

private theorem TC0Inv.push {n D : Nat} {gs : List TC0GateOp} (h : TC0Inv n D gs)
    (g : TC0GateOp) (hv : g.valid n gs.length = true)
    (hd : tc0GateDepth (tc0Depths gs) g ≤ D)
    (hw : tc0GateUnitWeight g) :
    TC0Inv n D (gs ++ [g]) := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun i hi => ?_, fun g' hg' => ?_⟩
  · by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]; exact h.1 ⟨i, hlt⟩
    · have heq : i = gs.length := by simp at hi; omega
      subst heq
      let gs1 := gs ++ [g]
      have hg_eq : gs1[gs.length]'hi = g := by
        dsimp only [gs1]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
      rw [hg_eq]; exact hv
  · by_cases hlt : i < gs.length
    · rw [tc0Depths_getD_mono gs [g] hlt]; exact h.2.1 i hlt
    · have heq : i = gs.length := by simp at hi; omega
      subst heq; rw [tc0Depths_getD_last]; exact hd
  · rcases List.mem_append.mp hg' with h1 | h2
    · exact h.2.2 g' h1
    · obtain rfl := List.mem_singleton.mp h2; exact hw

private theorem tc0GateDepth_ltf_le (ds : List Nat) (srcs : List Nat) (ws : List Int) (th : Int)
    (D : Nat) (hsrcs : ∀ s ∈ srcs, ds.getD s 0 ≤ D) :
    tc0GateDepth ds (.ltf srcs ws th) ≤ D + 1 := by
  dsimp only [tc0GateDepth]
  have hfold : ∀ (l : List Nat) (init : Nat), init ≤ D → (∀ s ∈ l, ds.getD s 0 ≤ D) →
      l.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ D := by
    intro l; induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
        intro init hi hl
        simp only [List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
          (fun b hb => hl b (List.mem_cons_of_mem _ hb))
  have hle := hfold srcs 0 (Nat.zero_le D) hsrcs
  omega

private theorem tc0Inv_depth_le {n D : Nat} {gs : List TC0GateOp} (h : TC0Inv n D gs) (out : Nat) :
    (TC0Circuit.mk n gs out).depth ≤ D := by
  dsimp only [TC0Circuit.depth]
  have hfold : ∀ (l : List Nat) (init : Nat), init ≤ D → (∀ d ∈ l, d ≤ D) →
      l.foldl max init ≤ D := by
    intro l; induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
        intro init hi hl
        simp only [List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
          (fun b hb => hl b (List.mem_cons_of_mem _ hb))
  refine hfold _ 0 (Nat.zero_le D) fun d hd => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have h1 := h.2.1 i (by rw [tc0Depths_length] at hi; exact hi)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1

private theorem tc0Inv_maxAbsWeight_le {n D : Nat} {gs : List TC0GateOp}
    (h : TC0Inv n D gs) (out : Nat) :
    (TC0Circuit.mk n gs out).maxAbsWeight ≤ 1 := by
  dsimp only [TC0Circuit.maxAbsWeight]
  have hfoldW : ∀ (ws : List Int) (init : Nat), init ≤ 1 → (∀ w ∈ ws, w.natAbs ≤ 1) →
      ws.foldl (fun m w => max m w.natAbs) init ≤ 1 := by
    intro ws; induction ws with
    | nil => intro init hi _; exact hi
    | cons a ws ih =>
        intro init hi hl
        simp only [List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
          (fun b hb => hl b (List.mem_cons_of_mem _ hb))
  have hfoldG : ∀ (l : List TC0GateOp) (init : Nat), init ≤ 1 →
      (∀ g ∈ l, match g with | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ 1 | _ => True) →
      l.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) init ≤ 1 := by
    intro l; induction l with
    | nil => intro init hi _; exact hi
    | cons g l ih =>
        intro init hi hl
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
        cases g with
        | const _ | input _ | neg _ | maj _ => exact hi
        | ltf _ ws _ =>
            exact Nat.max_le.mpr ⟨hi, hfoldW ws 0 (Nat.zero_le 1) (hl _ List.mem_cons_self)⟩
  exact hfoldG gs 0 (Nat.zero_le 1) h.2.2

private theorem ltfWireSum_ones (prev : List Bool) (ws : List Nat) :
    ltfWireSum prev ws (List.replicate ws.length (1 : Int)) =
      ((ws.filter (OracleCircuit.lookup prev)).length : Int) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [ltfWireSum, List.length_cons, List.replicate_succ, List.zip_cons_cons,
        intSum_cons, List.filter_cons] at ih ⊢
      cases OracleCircuit.lookup prev w
      · simp [ih]
      · simp [ih]; omega

private theorem ltfWireSum_negOnes (prev : List Bool) (ws : List Nat) :
    ltfWireSum prev ws (List.replicate ws.length (-1 : Int)) =
      -(((ws.filter (OracleCircuit.lookup prev)).length : Int)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [ltfWireSum, List.length_cons, List.replicate_succ, List.zip_cons_cons,
        intSum_cons, List.filter_cons] at ih ⊢
      cases OracleCircuit.lookup prev w
      · simp [ih]
      · simp [ih]

private theorem filter_lookup_take_eq_countOnesPrefix (prev : List Bool) (xs : List Nat) :
    ∀ i : Nat, ((xs.take i).filter (OracleCircuit.lookup prev)).length =
      countOnesPrefix (xs.map (OracleCircuit.lookup prev)) i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
      by_cases hi : i < xs.length
      · have htake : xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := by
          clear ih
          induction xs generalizing i with
          | nil => simp at hi
          | cons a xs ihx =>
              cases i with
              | zero => rfl
              | succ i =>
                  simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
                  exact congrArg (a :: ·) (ihx i (by simp at hi; omega))
        rw [htake, List.filter_append, List.length_append, ih]
        have hlu : OracleCircuit.lookup (xs.map (OracleCircuit.lookup prev)) i =
            OracleCircuit.lookup prev (xs[i]'hi) := by
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]; rfl
        simp only [countOnesPrefix, hlu]
        cases hb : OracleCircuit.lookup prev (xs[i]'hi) <;> simp [hb]
      · have hge : xs.length ≤ i := by omega
        rw [List.take_of_length_le hge] at ih
        rw [List.take_of_length_le (by omega), ih]
        simp only [countOnesPrefix, OracleCircuit.lookup,
          List.getElem?_eq_none (by simp; omega : (xs.map (OracleCircuit.lookup prev)).length ≤ i),
          Option.getD_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem ltfWireSum_and2 (prev : List Bool) (w₁ w₂ : Nat) :
    decide ((2 : Int) ≤ ltfWireSum prev [w₁, w₂] [1, 1]) =
      (OracleCircuit.lookup prev w₁ && OracleCircuit.lookup prev w₂) := by
  simp only [ltfWireSum, List.zip_cons_cons, List.zip_nil_right, intSum_cons, intSum_nil]
  cases OracleCircuit.lookup prev w₁ <;> cases OracleCircuit.lookup prev w₂ <;> decide

private theorem ltfWireSum_or2 (prev : List Bool) (w₁ w₂ : Nat) :
    decide ((1 : Int) ≤ ltfWireSum prev [w₁, w₂] [1, 1]) =
      (OracleCircuit.lookup prev w₁ || OracleCircuit.lookup prev w₂) := by
  simp only [ltfWireSum, List.zip_cons_cons, List.zip_nil_right, intSum_cons, intSum_nil]
  cases OracleCircuit.lookup prev w₁ <;> cases OracleCircuit.lookup prev w₂ <;> decide

private theorem ltfWireSum_all (prev : List Bool) (ws : List Nat) :
    decide ((ws.length : Int) ≤ ltfWireSum prev ws (List.replicate ws.length 1)) =
      ws.all (OracleCircuit.lookup prev) := by
  rw [ltfWireSum_ones]
  have hle : (ws.filter (OracleCircuit.lookup prev)).length ≤ ws.length := List.length_filter_le _ _
  have heq : (ws.filter (OracleCircuit.lookup prev)).length = ws.length ↔
      ws.all (OracleCircuit.lookup prev) = true := by
    induction ws with
    | nil => simp
    | cons a ws ih =>
        cases ha : OracleCircuit.lookup prev a with
        | true => simp [ha]
        | false =>
            simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              List.all_cons, Bool.false_and, iff_false]
            have := List.length_filter_le (OracleCircuit.lookup prev) ws; omega
  cases hall : ws.all (OracleCircuit.lookup prev) with
  | true => exact decide_eq_true (by rw [heq.mpr hall])
  | false =>
      apply decide_eq_false
      intro hge
      have hlen : (ws.filter (OracleCircuit.lookup prev)).length = ws.length := by omega
      rw [heq.mp hlen] at hall; cases hall

private theorem ltfWireSum_any (prev : List Bool) (ws : List Nat) :
    decide ((1 : Int) ≤ ltfWireSum prev ws (List.replicate ws.length 1)) =
      ws.any (OracleCircuit.lookup prev) := by
  rw [ltfWireSum_ones]
  have hiff : 0 < (ws.filter (OracleCircuit.lookup prev)).length ↔
      ws.any (OracleCircuit.lookup prev) = true := by
    induction ws with
    | nil => simp
    | cons a ws ih =>
        cases ha : OracleCircuit.lookup prev a with
        | true => simp [ha]
        | false => simp [ha, ih]
  cases hany : ws.any (OracleCircuit.lookup prev) with
  | true => exact decide_eq_true (by have := hiff.mpr hany; omega)
  | false =>
      apply decide_eq_false
      intro hge
      have hpos : 0 < (ws.filter (OracleCircuit.lookup prev)).length := by omega
      rw [hiff.mp hpos] at hany; cases hany

private def TC0EnvOk (n D : Nat) (gs : List TC0GateOp)
    (senv : Nat → List Nat) (σFn : Word → Nat → Word) : Prop :=
  (∀ U, ∀ w ∈ senv U, w < gs.length ∧ (tc0Depths gs).getD w 0 ≤ D) ∧
  (∀ x : Word, x.length = n → ∀ U,
    (senv U).map (OracleCircuit.lookup (tc0EvalGates x gs [])) = σFn x U)

private theorem TC0EnvOk.ext {n D : Nat} {gs₁ gs₂ : List TC0GateOp}
    {senv : Nat → List Nat} {σFn : Word → Nat → Word}
    (h : TC0EnvOk n D gs₁ senv σFn) :
    TC0EnvOk n D (gs₁ ++ gs₂) senv σFn := by
  refine ⟨fun U w hw => ?_, fun x hx U => ?_⟩
  · have ⟨hlt, hd⟩ := h.1 U w hw
    exact ⟨by rw [List.length_append]; omega, by rw [tc0Depths_getD_mono gs₁ gs₂ hlt]; exact hd⟩
  · rw [← h.2 x hx U]
    apply List.map_congr_left; intro w hw
    exact tc0EvalGates_lookup_mono x gs₁ gs₂ (h.1 U w hw).1

private theorem TC0EnvOk.len_eq {n D : Nat} {gs : List TC0GateOp}
    {senv : Nat → List Nat} {σFn : Word → Nat → Word}
    (h : TC0EnvOk n D gs senv σFn) {x : Word} (hx : x.length = n) (U : Nat) :
    (σFn x U).length = (senv U).length := by
  rw [← h.2 x hx U, List.length_map]

private theorem TC0EnvOk.evalTerm_eq {n D : Nat} {gs : List TC0GateOp}
    {senv : Nat → List Nat} {σFn : Word → Nat → Word}
    (h : TC0EnvOk n D gs senv σFn) {x : Word} (hx : x.length = n)
    (ρ : Nat → Nat) (t : NumTerm) :
    t.eval ρ (σFn x) = t.evalLen ρ (fun U => (senv U).length) := by
  dsimp only [NumTerm.eval]
  have hfun : (fun U => (σFn x U).length) = (fun U => (senv U).length) :=
    funext fun U => h.len_eq hx U
  rw [hfun]

/-- Compiles a `SigmaB0Form` into unit-weight constant-depth `TC0GateOp` gates extending `gs`. -/
def tc0CompileForm (ρ : Nat → Nat) (senv : Nat → List Nat) (gs : List TC0GateOp) :
    SigmaB0Form → List TC0GateOp × Nat
  | .eq t₁ t₂ =>
      let b := decide (t₁.evalLen ρ (fun U => (senv U).length) =
        t₂.evalLen ρ (fun U => (senv U).length))
      (gs ++ [.const b], gs.length)
  | .le t₁ t₂ =>
      let b := decide (t₁.evalLen ρ (fun U => (senv U).length) ≤
        t₂.evalLen ρ (fun U => (senv U).length))
      (gs ++ [.const b], gs.length)
  | .lt t₁ t₂ =>
      let b := decide (t₁.evalLen ρ (fun U => (senv U).length) <
        t₂.evalLen ρ (fun U => (senv U).length))
      (gs ++ [.const b], gs.length)
  | .const b => (gs ++ [.const b], gs.length)
  | .mem t U =>
      let idx := t.evalLen ρ (fun V => (senv V).length)
      if idx < (senv U).length then (gs, (senv U).getD idx 0)
      else (gs ++ [.const false], gs.length)
  | .neg φ =>
      let r := tc0CompileForm ρ senv gs φ
      (r.1 ++ [.neg r.2], r.1.length)
  | .and φ ψ =>
      let r₁ := tc0CompileForm ρ senv gs φ
      let r₂ := tc0CompileForm ρ senv r₁.1 ψ
      (r₂.1 ++ [.ltf [r₁.2, r₂.2] [1, 1] 2], r₂.1.length)
  | .or φ ψ =>
      let r₁ := tc0CompileForm ρ senv gs φ
      let r₂ := tc0CompileForm ρ senv r₁.1 ψ
      (r₂.1 ++ [.ltf [r₁.2, r₂.2] [1, 1] 1], r₂.1.length)
  | .bAll x b φ =>
      let bound := b.evalLen ρ (fun U => (senv U).length)
      let acc := (List.range bound).foldl (fun (p : List TC0GateOp × List Nat) k =>
        let r := tc0CompileForm (updateEnv ρ x k) senv p.1 φ
        (r.1, p.2 ++ [r.2])) (gs, [])
      (acc.1 ++ [.ltf acc.2 (List.replicate acc.2.length 1) (acc.2.length : Int)], acc.1.length)
  | .bEx x b φ =>
      let bound := b.evalLen ρ (fun U => (senv U).length)
      let acc := (List.range bound).foldl (fun (p : List TC0GateOp × List Nat) k =>
        let r := tc0CompileForm (updateEnv ρ x k) senv p.1 φ
        (r.1, p.2 ++ [r.2])) (gs, [])
      (acc.1 ++ [.ltf acc.2 (List.replicate acc.2.length 1) 1], acc.1.length)

private theorem tc0CompileForm_spec (φ : SigmaB0Form) :
    ∃ (dF kF : Nat), ∀ (n B D Dg : Nat) (_hB : 2 ≤ B) (_hD : D ≤ Dg)
      (ρ : Nat → Nat) (senv : Nat → List Nat) (gs : List TC0GateOp) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
      TC0Inv n Dg gs → TC0EnvOk n D gs senv σFn →
      let r := tc0CompileForm ρ senv gs φ
      (∃ ext, r.1 = gs ++ ext) ∧
      TC0Inv n (max Dg (D + dF)) r.1 ∧
      r.2 < r.1.length ∧
      (tc0Depths r.1).getD r.2 0 ≤ D + dF ∧
      r.1.length ≤ gs.length + B ^ kF ∧
      ∀ x : Word, x.length = n →
        OracleCircuit.lookup (tc0EvalGates x r.1 []) r.2 = satSigmaB0 ρ (σFn x) φ := by
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ | const b =>
      refine ⟨0, 1, fun n B D Dg hB _ ρ senv gs σFn _ _ hInv hEnv => ?_⟩
      dsimp only [tc0CompileForm]
      refine ⟨⟨[_], rfl⟩,
        (hInv.mono_depth (Nat.le_max_left _ _)).push _ rfl (Nat.zero_le _) trivial,
        by simp, ?_, by simp; omega, fun x hx => ?_⟩
      · rw [tc0Depths_getD_last]; exact Nat.zero_le _
      · rw [tc0EvalGates_lookup_last]; dsimp only [TC0GateOp.eval, satSigmaB0]
        try rw [hEnv.evalTerm_eq hx ρ t₁, hEnv.evalTerm_eq hx ρ t₂]
  | mem t U =>
      refine ⟨0, 1, fun n B D Dg hB _ ρ senv gs σFn _ _ hInv hEnv => ?_⟩
      dsimp only [tc0CompileForm]
      split_ifs with hlt
      · let xs := senv U
        let idx := t.evalLen ρ fun V => (senv V).length
        have hgd : xs.getD idx 0 = xs[idx]'hlt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        change (∃ ext, gs = gs ++ ext) ∧ _ ∧ xs.getD idx 0 < gs.length ∧
          (tc0Depths gs).getD (xs.getD idx 0) 0 ≤ D + 0 ∧ _ ∧
          ∀ x, x.length = n → OracleCircuit.lookup (tc0EvalGates x gs []) (xs.getD idx 0) = _
        rw [hgd]
        refine ⟨⟨[], (List.append_nil _).symm⟩, hInv.mono_depth (Nat.le_max_left _ _),
          (hEnv.1 U _ (List.getElem_mem hlt)).1, (hEnv.1 U _ (List.getElem_mem hlt)).2,
          Nat.le_add_right _ _, fun x hx => ?_⟩
        dsimp only [satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]; rfl
      · refine ⟨⟨[_], rfl⟩,
          (hInv.mono_depth (Nat.le_max_left _ _)).push _ rfl (Nat.zero_le _) trivial,
          by simp, by rw [tc0Depths_getD_last]; exact Nat.zero_le _, by simp; omega,
          fun x hx => ?_⟩
        rw [tc0EvalGates_lookup_last]; dsimp only [TC0GateOp.eval, satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | neg φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      refine ⟨d₁, k₁ + 1, fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      have r₁ := h₁ n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv
      obtain ⟨⟨e₁, he₁⟩, hInv₁, hw₁, hd₁, hlen₁, hev₁⟩ := r₁
      dsimp only [tc0CompileForm]
      set r := tc0CompileForm ρ senv gs φ
      have hpos : 1 ≤ B ^ k₁ := Nat.pow_pos (by omega)
      refine ⟨⟨e₁ ++ [.neg r.2], by rw [he₁, List.append_assoc]⟩,
        hInv₁.push (.neg r.2) (decide_eq_true hw₁)
          (Nat.le_trans hd₁ (Nat.le_max_right _ _)) trivial,
        by simp, by rw [tc0Depths_getD_last]; exact hd₁, ?_, fun x hx => ?_⟩
      · simp only [List.length_append, List.length_singleton]
        calc r.1.length + 1 ≤ gs.length + (2 * B ^ k₁) := by omega
          _ ≤ gs.length + (B * B ^ k₁) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _
          _ = gs.length + B ^ (k₁ + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      · rw [tc0EvalGates_lookup_last]; dsimp only [TC0GateOp.eval, satSigmaB0]
        rw [hev₁ x hx]
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, k₂, h₂⟩ := ih₂
      refine ⟨max d₁ d₂ + 1, max k₁ k₂ + 2, fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      obtain ⟨⟨e₁, he₁⟩, hInv₁, hw₁, hd₁, hlen₁, hev₁⟩ :=
        h₁ n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv
      set r₁ := tc0CompileForm ρ senv gs φ
      have hEnv₁ : TC0EnvOk n D r₁.1 senv σFn := he₁ ▸ hEnv.ext
      obtain ⟨⟨e₂, he₂⟩, hInv₂, hw₂, hd₂, hlen₂, hev₂⟩ :=
        h₂ n B D (max Dg (D + d₁)) hB (Nat.le_trans hD (Nat.le_max_left _ _))
          ρ senv r₁.1 σFn hρ hS hInv₁ hEnv₁
      set r₂ := tc0CompileForm ρ senv r₁.1 ψ
      have hDmax : max (max Dg (D + d₁)) (D + d₂) ≤ max Dg (D + (max d₁ d₂ + 1)) := by omega
      have hw₁' : r₁.2 < r₂.1.length := by rw [he₂, List.length_append]; omega
      have hd₁' : (tc0Depths r₂.1).getD r₁.2 0 ≤ D + max d₁ d₂ := by
        rw [he₂, tc0Depths_getD_mono r₁.1 e₂ hw₁]; omega
      dsimp only [tc0CompileForm]
      have hgateD : tc0GateDepth (tc0Depths r₂.1) (.ltf [r₁.2, r₂.2] [1, 1] 2) ≤
          D + (max d₁ d₂ + 1) := by
        have hg := tc0GateDepth_ltf_le (tc0Depths r₂.1) [r₁.2, r₂.2] [1, 1] 2 (D + max d₁ d₂)
          fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl; exact hd₁'; omega
        omega
      refine ⟨⟨e₁ ++ e₂ ++ [.ltf [r₁.2, r₂.2] [1, 1] 2], by
          calc r₂.1 ++ [TC0GateOp.ltf [r₁.2, r₂.2] [1, 1] 2]
                = (r₁.1 ++ e₂) ++ _ := congrArg (· ++ _) he₂
            _ = ((gs ++ e₁) ++ e₂) ++ _ := congrArg (fun l => (l ++ e₂) ++ _) he₁
            _ = gs ++ (e₁ ++ e₂ ++ _) := by simp [List.append_assoc]⟩,
        (hInv₂.mono_depth hDmax).push _
          (by simp [TC0GateOp.valid]; exact ⟨hw₁', hw₂⟩)
          (Nat.le_trans hgateD (Nat.le_max_right _ _))
          unitWeights2,
        by simp, by rw [tc0Depths_getD_last]; exact hgateD, ?_, fun x hx => ?_⟩
      · let m := max k₁ k₂
        have hm1 : B ^ k₁ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hm2 : B ^ k₂ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        have hp : 1 ≤ B ^ m := Nat.pow_pos (by omega)
        have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        simp only [List.length_append, List.length_singleton]
        calc r₂.1.length + 1 ≤ gs.length + 4 * B ^ m := by omega
          _ ≤ gs.length + B ^ 2 * B ^ m := Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
          _ = gs.length + B ^ (m + 2) := by rw [Nat.pow_add, Nat.mul_comm]
      · rw [tc0EvalGates_lookup_last]; dsimp only [TC0GateOp.eval, satSigmaB0]
        rw [ltfWireSum_and2, he₂, tc0EvalGates_lookup_mono x r₁.1 e₂ hw₁, ← he₂, hev₁ x hx, hev₂ x hx]
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, k₂, h₂⟩ := ih₂
      refine ⟨max d₁ d₂ + 1, max k₁ k₂ + 2, fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      obtain ⟨⟨e₁, he₁⟩, hInv₁, hw₁, hd₁, hlen₁, hev₁⟩ :=
        h₁ n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv
      set r₁ := tc0CompileForm ρ senv gs φ
      have hEnv₁ : TC0EnvOk n D r₁.1 senv σFn := he₁ ▸ hEnv.ext
      obtain ⟨⟨e₂, he₂⟩, hInv₂, hw₂, hd₂, hlen₂, hev₂⟩ :=
        h₂ n B D (max Dg (D + d₁)) hB (Nat.le_trans hD (Nat.le_max_left _ _))
          ρ senv r₁.1 σFn hρ hS hInv₁ hEnv₁
      set r₂ := tc0CompileForm ρ senv r₁.1 ψ
      have hDmax : max (max Dg (D + d₁)) (D + d₂) ≤ max Dg (D + (max d₁ d₂ + 1)) := by omega
      have hw₁' : r₁.2 < r₂.1.length := by rw [he₂, List.length_append]; omega
      have hd₁' : (tc0Depths r₂.1).getD r₁.2 0 ≤ D + max d₁ d₂ := by
        rw [he₂, tc0Depths_getD_mono r₁.1 e₂ hw₁]; omega
      dsimp only [tc0CompileForm]
      have hgateD : tc0GateDepth (tc0Depths r₂.1) (.ltf [r₁.2, r₂.2] [1, 1] 1) ≤
          D + (max d₁ d₂ + 1) := by
        have hg := tc0GateDepth_ltf_le (tc0Depths r₂.1) [r₁.2, r₂.2] [1, 1] 1 (D + max d₁ d₂)
          fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl; exact hd₁'; omega
        omega
      refine ⟨⟨e₁ ++ e₂ ++ [.ltf [r₁.2, r₂.2] [1, 1] 1], by
          calc r₂.1 ++ [TC0GateOp.ltf [r₁.2, r₂.2] [1, 1] 1]
                = (r₁.1 ++ e₂) ++ _ := congrArg (· ++ _) he₂
            _ = ((gs ++ e₁) ++ e₂) ++ _ := congrArg (fun l => (l ++ e₂) ++ _) he₁
            _ = gs ++ (e₁ ++ e₂ ++ _) := by simp [List.append_assoc]⟩,
        (hInv₂.mono_depth hDmax).push _
          (by simp [TC0GateOp.valid]; exact ⟨hw₁', hw₂⟩)
          (Nat.le_trans hgateD (Nat.le_max_right _ _))
          unitWeights2,
        by simp, by rw [tc0Depths_getD_last]; exact hgateD, ?_, fun x hx => ?_⟩
      · let m := max k₁ k₂
        have hm1 : B ^ k₁ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hm2 : B ^ k₂ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        have hp : 1 ≤ B ^ m := Nat.pow_pos (by omega)
        have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        simp only [List.length_append, List.length_singleton]
        calc r₂.1.length + 1 ≤ gs.length + 4 * B ^ m := by omega
          _ ≤ gs.length + B ^ 2 * B ^ m := Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
          _ = gs.length + B ^ (m + 2) := by rw [Nat.pow_add, Nat.mul_comm]
      · rw [tc0EvalGates_lookup_last]; dsimp only [TC0GateOp.eval, satSigmaB0]
        rw [ltfWireSum_or2, he₂, tc0EvalGates_lookup_mono x r₁.1 e₂ hw₁, ← he₂, hev₁ x hx, hev₂ x hx]
  | bAll x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      refine ⟨d₁ + 1, b.polyExp * (k₁ + 1) + 2,
        fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      let bound := b.evalLen ρ (fun U => (senv U).length)
      have hbound : bound ≤ B ^ b.polyExp := numTerm_evalLen_le_pow b B hB ρ _ hρ hS
      let B' := B ^ b.polyExp
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      let step := fun (p : List TC0GateOp × List Nat) (k : Nat) =>
        let r := tc0CompileForm (updateEnv ρ x k) senv p.1 φ
        (r.1, p.2 ++ [r.2])
      have hfold : ∀ m ≤ bound,
          let acc := (List.range m).foldl step (gs, [])
          (∃ ext, acc.1 = gs ++ ext) ∧
          TC0Inv n (max Dg (D + d₁)) acc.1 ∧
          acc.2.length = m ∧
          (∀ w ∈ acc.2, w < acc.1.length ∧ (tc0Depths acc.1).getD w 0 ≤ D + d₁) ∧
          acc.1.length ≤ gs.length + m * B' ^ k₁ ∧
          ∀ (w : Word) (_hw : w.length = n),
            acc.2.map (OracleCircuit.lookup (tc0EvalGates w acc.1 [])) =
              (List.range m).map fun k => satSigmaB0 (updateEnv ρ x k) (σFn w) φ := by
        intro m hm
        induction m with
        | zero =>
            exact ⟨⟨[], (List.append_nil _).symm⟩, hInv.mono_depth (Nat.le_max_left _ _),
              rfl, (fun _ h => by cases h), Nat.le_add_right _ _, fun _ _ => rfl⟩
        | succ m ihm =>
            obtain ⟨⟨em, hem⟩, hInvm, hlenm, hwm, hszm, hevm⟩ := ihm (Nat.le_of_succ_le hm)
            set accm := (List.range m).foldl step (gs, [])
            have hEnvm : TC0EnvOk n D accm.1 senv σFn := hem ▸ hEnv.ext
            have hρm : ∀ y, updateEnv ρ x m y ≤ B' := fun y => by
              by_cases hy : y = x
              · subst hy; rw [updateEnv_same]; omega
              · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
            have hSm : ∀ U, (senv U).length ≤ B' := fun U => Nat.le_trans (hS U) hBB'
            obtain ⟨⟨er, her⟩, hInvr, hwr, hdr, hszr, hevr⟩ :=
              h₁ n B' D (max Dg (D + d₁)) hB' (Nat.le_trans hD (Nat.le_max_left _ _))
                (updateEnv ρ x m) senv accm.1 σFn hρm hSm hInvm hEnvm
            have hmax_idem : max (max Dg (D + d₁)) (D + d₁) = max Dg (D + d₁) := by omega
            rw [hmax_idem] at hInvr
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [show (List.range m).foldl step (gs, []) = accm from rfl]
            dsimp only [step]
            set r := tc0CompileForm (updateEnv ρ x m) senv accm.1 φ
            refine ⟨⟨em ++ er, by rw [her, hem, List.append_assoc]⟩, hInvr,
              by simp [hlenm], fun w hw => ?_, ?_, fun xw hxw => ?_⟩
            · rcases List.mem_append.mp hw with h1 | h2
              · have ⟨hlt, hd⟩ := hwm w h1
                exact ⟨by rw [her, List.length_append]; omega,
                  by rw [her, tc0Depths_getD_mono accm.1 er hlt]; exact hd⟩
              · rcases List.mem_singleton.mp h2 with rfl; exact ⟨hwr, hdr⟩
            · rw [Nat.add_mul, Nat.one_mul]; omega
            · rw [List.map_append, List.map_cons, List.map_nil, List.map_append,
                List.map_cons, List.map_nil]
              congr 1
              · rw [← hevm xw hxw]
                apply List.map_congr_left; intro w hw
                rw [her, tc0EvalGates_lookup_mono xw accm.1 er (hwm w hw).1]
              · rw [hevr xw hxw]
      obtain ⟨⟨ef, hef⟩, hInvf, hlenf, hwf, hszf, hevf⟩ := hfold bound (Nat.le_refl _)
      dsimp only [tc0CompileForm]
      set acc := (List.range bound).foldl step (gs, [])
      have hgateD : tc0GateDepth (tc0Depths acc.1)
          (.ltf acc.2 (List.replicate acc.2.length 1) (acc.2.length : Int)) ≤ D + (d₁ + 1) := by
        have hg := tc0GateDepth_ltf_le (tc0Depths acc.1) acc.2 (List.replicate acc.2.length 1)
          (acc.2.length : Int) (D + d₁) fun s hs => (hwf s hs).2
        omega
      refine ⟨⟨ef ++ [_], by rw [hef, List.append_assoc]⟩,
        (hInvf.mono_depth (by omega)).push _
          (by simp [TC0GateOp.valid]; exact fun s hs => (hwf s hs).1)
          (Nat.le_trans hgateD (Nat.le_max_right _ _))
          (fun w hw => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; decide),
        by simp, by rw [tc0Depths_getD_last]; exact hgateD, ?_, fun xw hxw => ?_⟩
      · have hprod : bound * B' ^ k₁ ≤ B ^ (b.polyExp * (k₁ + 1)) := by
          have h1 : B' * B' ^ k₁ = B ^ (b.polyExp * (k₁ + 1)) := by
            dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right _ hbound) (Nat.le_of_eq h1)
        have hpos : 1 ≤ B ^ (b.polyExp * (k₁ + 1)) := Nat.pow_pos (by omega)
        have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        simp only [List.length_append, List.length_singleton]
        calc acc.1.length + 1 ≤ gs.length + 4 * B ^ (b.polyExp * (k₁ + 1)) := by omega
          _ ≤ gs.length + B ^ 2 * B ^ (b.polyExp * (k₁ + 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
          _ = gs.length + B ^ (b.polyExp * (k₁ + 1) + 2) := by rw [Nat.pow_add, Nat.mul_comm]
      · rw [tc0EvalGates_lookup_last]; dsimp only [TC0GateOp.eval, satSigmaB0]
        have hcomp : acc.2.all (OracleCircuit.lookup (tc0EvalGates xw acc.1 [])) =
            (acc.2.map (OracleCircuit.lookup (tc0EvalGates xw acc.1 []))).all id :=
          (List.all_map (f := OracleCircuit.lookup (tc0EvalGates xw acc.1 [])) (p := id)).symm
        rw [ltfWireSum_all, hcomp, hevf xw hxw, List.all_map, hEnv.evalTerm_eq hxw ρ b]; rfl
  | bEx x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      refine ⟨d₁ + 1, b.polyExp * (k₁ + 1) + 2,
        fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      let bound := b.evalLen ρ (fun U => (senv U).length)
      have hbound : bound ≤ B ^ b.polyExp := numTerm_evalLen_le_pow b B hB ρ _ hρ hS
      let B' := B ^ b.polyExp
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      let step := fun (p : List TC0GateOp × List Nat) (k : Nat) =>
        let r := tc0CompileForm (updateEnv ρ x k) senv p.1 φ
        (r.1, p.2 ++ [r.2])
      have hfold : ∀ m ≤ bound,
          let acc := (List.range m).foldl step (gs, [])
          (∃ ext, acc.1 = gs ++ ext) ∧
          TC0Inv n (max Dg (D + d₁)) acc.1 ∧
          acc.2.length = m ∧
          (∀ w ∈ acc.2, w < acc.1.length ∧ (tc0Depths acc.1).getD w 0 ≤ D + d₁) ∧
          acc.1.length ≤ gs.length + m * B' ^ k₁ ∧
          ∀ (w : Word) (_hw : w.length = n),
            acc.2.map (OracleCircuit.lookup (tc0EvalGates w acc.1 [])) =
              (List.range m).map fun k => satSigmaB0 (updateEnv ρ x k) (σFn w) φ := by
        intro m hm
        induction m with
        | zero =>
            exact ⟨⟨[], (List.append_nil _).symm⟩, hInv.mono_depth (Nat.le_max_left _ _),
              rfl, (fun _ h => by cases h), Nat.le_add_right _ _, fun _ _ => rfl⟩
        | succ m ihm =>
            obtain ⟨⟨em, hem⟩, hInvm, hlenm, hwm, hszm, hevm⟩ := ihm (Nat.le_of_succ_le hm)
            set accm := (List.range m).foldl step (gs, [])
            have hEnvm : TC0EnvOk n D accm.1 senv σFn := hem ▸ hEnv.ext
            have hρm : ∀ y, updateEnv ρ x m y ≤ B' := fun y => by
              by_cases hy : y = x
              · subst hy; rw [updateEnv_same]; omega
              · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
            have hSm : ∀ U, (senv U).length ≤ B' := fun U => Nat.le_trans (hS U) hBB'
            obtain ⟨⟨er, her⟩, hInvr, hwr, hdr, hszr, hevr⟩ :=
              h₁ n B' D (max Dg (D + d₁)) hB' (Nat.le_trans hD (Nat.le_max_left _ _))
                (updateEnv ρ x m) senv accm.1 σFn hρm hSm hInvm hEnvm
            have hmax_idem : max (max Dg (D + d₁)) (D + d₁) = max Dg (D + d₁) := by omega
            rw [hmax_idem] at hInvr
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [show (List.range m).foldl step (gs, []) = accm from rfl]
            dsimp only [step]
            set r := tc0CompileForm (updateEnv ρ x m) senv accm.1 φ
            refine ⟨⟨em ++ er, by rw [her, hem, List.append_assoc]⟩, hInvr,
              by simp [hlenm], fun w hw => ?_, ?_, fun xw hxw => ?_⟩
            · rcases List.mem_append.mp hw with h1 | h2
              · have ⟨hlt, hd⟩ := hwm w h1
                exact ⟨by rw [her, List.length_append]; omega,
                  by rw [her, tc0Depths_getD_mono accm.1 er hlt]; exact hd⟩
              · rcases List.mem_singleton.mp h2 with rfl; exact ⟨hwr, hdr⟩
            · rw [Nat.add_mul, Nat.one_mul]; omega
            · rw [List.map_append, List.map_cons, List.map_nil, List.map_append,
                List.map_cons, List.map_nil]
              congr 1
              · rw [← hevm xw hxw]
                apply List.map_congr_left; intro w hw
                rw [her, tc0EvalGates_lookup_mono xw accm.1 er (hwm w hw).1]
              · rw [hevr xw hxw]
      obtain ⟨⟨ef, hef⟩, hInvf, hlenf, hwf, hszf, hevf⟩ := hfold bound (Nat.le_refl _)
      dsimp only [tc0CompileForm]
      set acc := (List.range bound).foldl step (gs, [])
      have hgateD : tc0GateDepth (tc0Depths acc.1)
          (.ltf acc.2 (List.replicate acc.2.length 1) 1) ≤ D + (d₁ + 1) := by
        have hg := tc0GateDepth_ltf_le (tc0Depths acc.1) acc.2 (List.replicate acc.2.length 1)
          1 (D + d₁) fun s hs => (hwf s hs).2
        omega
      refine ⟨⟨ef ++ [_], by rw [hef, List.append_assoc]⟩,
        (hInvf.mono_depth (by omega)).push _
          (by simp [TC0GateOp.valid]; exact fun s hs => (hwf s hs).1)
          (Nat.le_trans hgateD (Nat.le_max_right _ _))
          (fun w hw => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; decide),
        by simp, by rw [tc0Depths_getD_last]; exact hgateD, ?_, fun xw hxw => ?_⟩
      · have hprod : bound * B' ^ k₁ ≤ B ^ (b.polyExp * (k₁ + 1)) := by
          have h1 : B' * B' ^ k₁ = B ^ (b.polyExp * (k₁ + 1)) := by
            dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right _ hbound) (Nat.le_of_eq h1)
        have hpos : 1 ≤ B ^ (b.polyExp * (k₁ + 1)) := Nat.pow_pos (by omega)
        have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        simp only [List.length_append, List.length_singleton]
        calc acc.1.length + 1 ≤ gs.length + 4 * B ^ (b.polyExp * (k₁ + 1)) := by omega
          _ ≤ gs.length + B ^ 2 * B ^ (b.polyExp * (k₁ + 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
          _ = gs.length + B ^ (b.polyExp * (k₁ + 1) + 2) := by rw [Nat.pow_add, Nat.mul_comm]
      · rw [tc0EvalGates_lookup_last]; dsimp only [TC0GateOp.eval, satSigmaB0]
        have hcomp : acc.2.any (OracleCircuit.lookup (tc0EvalGates xw acc.1 [])) =
            (acc.2.map (OracleCircuit.lookup (tc0EvalGates xw acc.1 []))).any id :=
          (List.any_map (f := OracleCircuit.lookup (tc0EvalGates xw acc.1 [])) (p := id)).symm
        rw [ltfWireSum_any, hcomp, hevf xw hxw, List.any_map, hEnv.evalTerm_eq hxw ρ b]; rfl

/-- Compiles a `NUMONES` table of `(N + 1)` `W`-bit prefix counts over wire list `xs` into a
depth-`+3`, unit-weight `TC0GateOp` layer extending `gs`. -/
def tc0CompileNumOnes (gs : List TC0GateOp) (xs : List Nat) (N W : Nat) :
    List TC0GateOp × List Nat :=
  (List.range (N + 1)).foldl (fun (p : List TC0GateOp × List Nat) i =>
    let pref := xs.take i
    let m := pref.length
    let eqAcc := (List.range (m + 1)).foldl (fun (q : List TC0GateOp × List Nat) (c : Nat) =>
      let gGe := TC0GateOp.ltf pref (List.replicate m 1) (Int.ofNat c)
      let gLe := TC0GateOp.ltf pref (List.replicate m (-1)) (-(Int.ofNat c))
      let wGe := q.1.length
      let wLe := q.1.length + 1
      let gEq := TC0GateOp.ltf [wGe, wLe] [1, 1] 2
      (q.1 ++ [gGe, gLe, gEq], q.2 ++ [q.1.length + 2])) (p.1, [])
    let rowAcc := (List.range W).foldl (fun (q : List TC0GateOp × List Nat) k =>
      let ones := ((List.range (m + 1)).filter fun c => c.testBit k).map fun c =>
        eqAcc.2.getD c 0
      let gBit := TC0GateOp.ltf ones (List.replicate ones.length 1) 1
      (q.1 ++ [gBit], q.2 ++ [q.1.length])) (eqAcc.1, [])
    (rowAcc.1, p.2 ++ rowAcc.2)) (gs, [])

private theorem tc0CompileNumOnes_spec (n D Dg : Nat) (_hD : D ≤ Dg)
    (gs : List TC0GateOp) (xs : List Nat) (N W : Nat)
    (hInv : TC0Inv n Dg gs)
    (hxs : ∀ w ∈ xs, w < gs.length ∧ (tc0Depths gs).getD w 0 ≤ D) :
    let r := tc0CompileNumOnes gs xs N W
    (∃ ext, r.1 = gs ++ ext) ∧
    TC0Inv n (max Dg (D + 3)) r.1 ∧
    r.2.length = (N + 1) * W ∧
    (∀ w ∈ r.2, w < r.1.length ∧ (tc0Depths r.1).getD w 0 ≤ D + 3) ∧
    r.1.length ≤ gs.length + (N + 1) * (3 * (xs.length + 1) + W) ∧
    ∀ x : Word,
      r.2.map (OracleCircuit.lookup (tc0EvalGates x r.1 [])) =
        evalNumOnes (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) N W := by
  let rowStep := fun (p : List TC0GateOp × List Nat) (i : Nat) =>
    let pref := xs.take i
    let m := pref.length
    let eqAcc := (List.range (m + 1)).foldl (fun (q : List TC0GateOp × List Nat) (c : Nat) =>
      let gGe := TC0GateOp.ltf pref (List.replicate m 1) (Int.ofNat c)
      let gLe := TC0GateOp.ltf pref (List.replicate m (-1)) (-(Int.ofNat c))
      let wGe := q.1.length
      let wLe := q.1.length + 1
      let gEq := TC0GateOp.ltf [wGe, wLe] [1, 1] 2
      (q.1 ++ [gGe, gLe, gEq], q.2 ++ [q.1.length + 2])) (p.1, [])
    let rowAcc := (List.range W).foldl (fun (q : List TC0GateOp × List Nat) k =>
      let ones := ((List.range (m + 1)).filter fun c => c.testBit k).map fun c =>
        eqAcc.2.getD c 0
      let gBit := TC0GateOp.ltf ones (List.replicate ones.length 1) 1
      (q.1 ++ [gBit], q.2 ++ [q.1.length])) (eqAcc.1, [])
    (rowAcc.1, p.2 ++ rowAcc.2)
  have hrow : ∀ (gs0 : List TC0GateOp) (i : Nat),
      (∃ ext, gs0 = gs ++ ext) → TC0Inv n (max Dg (D + 3)) gs0 →
      let out := rowStep (gs0, []) i
      (∃ ext, out.1 = gs0 ++ ext) ∧
      TC0Inv n (max Dg (D + 3)) out.1 ∧
      out.2.length = W ∧
      (∀ w ∈ out.2, w < out.1.length ∧ (tc0Depths out.1).getD w 0 ≤ D + 3) ∧
      out.1.length ≤ gs0.length + (3 * (xs.length + 1) + W) ∧
      ∀ x : Word,
        out.2.map (OracleCircuit.lookup (tc0EvalGates x out.1 [])) =
          (List.range W).map fun k =>
            (countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i).testBit k := by
    intro gs0 i ⟨e0, he0⟩ hInv0
    let pref := xs.take i
    let m := pref.length
    have hm_le : m ≤ xs.length := by dsimp only [m, pref]; rw [List.length_take]; exact Nat.min_le_right _ _
    have hpref : ∀ w ∈ pref, w < gs.length ∧ (tc0Depths gs).getD w 0 ≤ D :=
      fun w hw => hxs w (List.mem_of_mem_take hw)
    let eqStep := fun (q : List TC0GateOp × List Nat) (c : Nat) =>
      let gGe := TC0GateOp.ltf pref (List.replicate m 1) (Int.ofNat c)
      let gLe := TC0GateOp.ltf pref (List.replicate m (-1)) (-(Int.ofNat c))
      let wGe := q.1.length
      let wLe := q.1.length + 1
      let gEq := TC0GateOp.ltf [wGe, wLe] [1, 1] 2
      (q.1 ++ [gGe, gLe, gEq], q.2 ++ [q.1.length + 2])
    have heqLoop : ∀ s : Nat,
        let eqA := (List.range s).foldl eqStep (gs0, [])
        (∃ ext, eqA.1 = gs0 ++ ext) ∧
        TC0Inv n (max Dg (D + 3)) eqA.1 ∧
        eqA.2.length = s ∧
        (∀ w ∈ eqA.2, w < eqA.1.length ∧ (tc0Depths eqA.1).getD w 0 ≤ D + 2) ∧
        eqA.1.length = gs0.length + 3 * s ∧
        ∀ (x : Word) (c : Nat), c < s →
          OracleCircuit.lookup (tc0EvalGates x eqA.1 []) (eqA.2.getD c 0) =
            decide (countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i = c) := by
      intro s
      induction s with
      | zero =>
          exact ⟨⟨[], (List.append_nil _).symm⟩, hInv0, rfl, (fun _ h => by cases h), by simp,
            fun _ _ hc => by omega⟩
      | succ s ihs =>
          obtain ⟨⟨es, hes⟩, hInvs, hlens, hws, hszs, hevs⟩ := ihs
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [eqStep]
          set eqs := (List.range s).foldl eqStep (gs0, [])
          have heq_ext : eqs.1 = gs ++ (e0 ++ es) := by rw [hes, he0, List.append_assoc]
          have hpref_s : ∀ w ∈ pref, w < eqs.1.length ∧ (tc0Depths eqs.1).getD w 0 ≤ D := fun w hw => by
            have ⟨hlt, hd⟩ := hpref w hw
            exact ⟨by rw [heq_ext, List.length_append]; omega,
              by rw [heq_ext, tc0Depths_getD_mono gs _ hlt]; exact hd⟩
          let gGe := TC0GateOp.ltf pref (List.replicate m 1) (Int.ofNat s)
          let gLe := TC0GateOp.ltf pref (List.replicate m (-1)) (-(Int.ofNat s))
          let gEq := TC0GateOp.ltf [eqs.1.length, eqs.1.length + 1] [1, 1] 2
          have h3eq : eqs.1 ++ [gGe, gLe, gEq] = ((eqs.1 ++ [gGe]) ++ [gLe]) ++ [gEq] := by simp
          have hInv1 : TC0Inv n (max Dg (D + 3)) (eqs.1 ++ [gGe]) :=
            hInvs.push gGe
              (by simp [gGe, TC0GateOp.valid, m]; exact fun w hw => (hpref_s w hw).1)
              (Nat.le_trans (tc0GateDepth_ltf_le _ _ _ _ D fun w hw => (hpref_s w hw).2) (by omega))
              (fun w hw => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; decide)
          have hInv2 : TC0Inv n (max Dg (D + 3)) ((eqs.1 ++ [gGe]) ++ [gLe]) :=
            hInv1.push gLe
              (by simp [gLe, TC0GateOp.valid, m]; exact fun w hw => by have := (hpref_s w hw).1; omega)
              (Nat.le_trans (tc0GateDepth_ltf_le _ _ _ _ D fun w hw => by
                rw [tc0Depths_getD_mono eqs.1 [gGe] (hpref_s w hw).1]; exact (hpref_s w hw).2) (by omega))
              (fun w hw => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; decide)
          have hdGe : (tc0Depths ((eqs.1 ++ [gGe]) ++ [gLe])).getD eqs.1.length 0 ≤ D + 1 := by
            rw [tc0Depths_getD_mono (eqs.1 ++ [gGe]) [gLe] (by simp), tc0Depths_getD_last]
            exact tc0GateDepth_ltf_le _ _ _ _ D fun w hw => (hpref_s w hw).2
          have hdLe : (tc0Depths ((eqs.1 ++ [gGe]) ++ [gLe])).getD (eqs.1.length + 1) 0 ≤ D + 1 := by
            have hl1 : (eqs.1 ++ [gGe]).length = eqs.1.length + 1 := by simp
            rw [← hl1, tc0Depths_getD_last]
            exact tc0GateDepth_ltf_le _ _ _ _ D fun w hw => by
              rw [tc0Depths_getD_mono eqs.1 [gGe] (hpref_s w hw).1]; exact (hpref_s w hw).2
          have hdEq : tc0GateDepth (tc0Depths ((eqs.1 ++ [gGe]) ++ [gLe])) gEq ≤ D + 2 :=
            tc0GateDepth_ltf_le _ _ _ _ (D + 1) fun w hw => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl; exact hdGe; exact hdLe
          have hInv3 : TC0Inv n (max Dg (D + 3)) (eqs.1 ++ [gGe, gLe, gEq]) := by
            rw [h3eq]
            exact hInv2.push gEq
              (by simp [gEq, TC0GateOp.valid])
              (Nat.le_trans hdEq (by omega))
              unitWeights2
          refine ⟨⟨es ++ [gGe, gLe, gEq], by
              calc eqs.1 ++ [gGe, gLe, gEq]
                    = (gs0 ++ es) ++ [gGe, gLe, gEq] := congrArg (· ++ _) hes
                _ = gs0 ++ (es ++ [gGe, gLe, gEq]) := List.append_assoc _ _ _⟩, hInv3,
            by simp [hlens], fun w hw => ?_, by simp [hszs]; omega, fun x c hc => ?_⟩
          · rcases List.mem_append.mp hw with h1 | h2
            · have ⟨hlt, hd⟩ := hws w h1
              exact ⟨by simp; omega, by rw [tc0Depths_getD_mono eqs.1 _ hlt]; exact hd⟩
            · rcases List.mem_singleton.mp h2 with rfl
              refine ⟨by simp, ?_⟩
              rw [h3eq]
              have hl2 : ((eqs.1 ++ [gGe]) ++ [gLe]).length = eqs.1.length + 2 := by simp
              rw [← hl2, tc0Depths_getD_last]; exact hdEq
          · by_cases hcs : c < s
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD, tc0EvalGates_lookup_mono x eqs.1 _
                  (by have hmem : eqs.2.getD c 0 ∈ eqs.2 := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                          Option.getD_some]
                        exact List.getElem_mem _
                      exact (hws _ hmem).1)]
              exact hevs x c hcs
            · have hceq : c = s := by omega
              subst hceq
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlens,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, h3eq]
              have hl2 : ((eqs.1 ++ [gGe]) ++ [gLe]).length = eqs.1.length + 2 := by simp
              rw [← hl2, tc0EvalGates_lookup_last]
              dsimp only [gEq, TC0GateOp.eval]
              rw [ltfWireSum_and2]
              have hGe_ev : OracleCircuit.lookup (tc0EvalGates x ((eqs.1 ++ [gGe]) ++ [gLe]) [])
                  eqs.1.length = decide ((c : Int) ≤
                    (countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i : Int)) := by
                rw [tc0EvalGates_lookup_mono x (eqs.1 ++ [gGe]) [gLe] (by simp),
                  tc0EvalGates_lookup_last]
                dsimp only [gGe, TC0GateOp.eval]
                rw [ltfWireSum_ones, filter_lookup_take_eq_countOnesPrefix]
                have hmap : xs.map (OracleCircuit.lookup (tc0EvalGates x eqs.1 [])) =
                    xs.map (OracleCircuit.lookup (tc0EvalGates x gs [])) := by
                  apply List.map_congr_left; intro w hw
                  rw [heq_ext, tc0EvalGates_lookup_mono x gs _ (hxs w hw).1]
                rw [hmap]; rfl
              have hLe_ev : OracleCircuit.lookup (tc0EvalGates x ((eqs.1 ++ [gGe]) ++ [gLe]) [])
                  (eqs.1.length + 1) = decide ((-(c : Int)) ≤
                    -((countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i : Int))) := by
                have hl1 : (eqs.1 ++ [gGe]).length = eqs.1.length + 1 := by simp
                rw [← hl1, tc0EvalGates_lookup_last]
                dsimp only [gLe, TC0GateOp.eval]
                rw [ltfWireSum_negOnes, filter_lookup_take_eq_countOnesPrefix]
                have hmap : xs.map (OracleCircuit.lookup (tc0EvalGates x (eqs.1 ++ [gGe]) [])) =
                    xs.map (OracleCircuit.lookup (tc0EvalGates x gs [])) := by
                  apply List.map_congr_left; intro w hw
                  rw [heq_ext, List.append_assoc, tc0EvalGates_lookup_mono x gs _ (hxs w hw).1]
                rw [hmap]; rfl
              rw [hGe_ev, hLe_ev]
              set cnt := countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i
              by_cases hcc : cnt = c
              · subst hcc; simp
              · simp only [decide_eq_false hcc]
                by_cases hltc : cnt < c
                · rw [decide_eq_false (by omega)]; rfl
                · rw [decide_eq_false (show ¬(-(c : Int) ≤ -(cnt : Int)) by omega), Bool.and_false]
    obtain ⟨⟨eEq, heEq⟩, hInvEq, hlenEq, hwEq, hszEq, hevEq⟩ := heqLoop (m + 1)
    set eqAcc := (List.range (m + 1)).foldl eqStep (gs0, [])
    let bitStep := fun (q : List TC0GateOp × List Nat) (k : Nat) =>
      let ones := ((List.range (m + 1)).filter fun c => c.testBit k).map fun c => eqAcc.2.getD c 0
      let gBit := TC0GateOp.ltf ones (List.replicate ones.length 1) 1
      (q.1 ++ [gBit], q.2 ++ [q.1.length])
    have hbitLoop : ∀ K : Nat,
        let rowA := (List.range K).foldl bitStep (eqAcc.1, [])
        (∃ ext, rowA.1 = eqAcc.1 ++ ext) ∧
        TC0Inv n (max Dg (D + 3)) rowA.1 ∧
        rowA.2.length = K ∧
        (∀ w ∈ rowA.2, w < rowA.1.length ∧ (tc0Depths rowA.1).getD w 0 ≤ D + 3) ∧
        rowA.1.length = eqAcc.1.length + K ∧
        ∀ x : Word,
          rowA.2.map (OracleCircuit.lookup (tc0EvalGates x rowA.1 [])) =
            (List.range K).map fun k =>
              (countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i).testBit k := by
      intro K
      induction K with
      | zero =>
          exact ⟨⟨[], (List.append_nil _).symm⟩, hInvEq, rfl, (fun _ h => by cases h),
            by simp, fun _ => rfl⟩
      | succ K ihK =>
          obtain ⟨⟨eK, heK⟩, hInvK, hlenK, hwK, hszK, hevK⟩ := ihK
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [bitStep]
          set rowK := (List.range K).foldl bitStep (eqAcc.1, [])
          let ones := ((List.range (m + 1)).filter fun c => c.testBit K).map fun c => eqAcc.2.getD c 0
          let gBit := TC0GateOp.ltf ones (List.replicate ones.length 1) 1
          have hones_mem : ∀ w ∈ ones, w ∈ eqAcc.2 := fun w hw => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
            have hcm : c < m + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact List.getElem_mem _
          have hones_ok : ∀ w ∈ ones, w < rowK.1.length ∧ (tc0Depths rowK.1).getD w 0 ≤ D + 2 := fun w hw => by
            have ⟨hlt, hd⟩ := hwEq w (hones_mem w hw)
            exact ⟨by rw [heK, List.length_append]; omega,
              by rw [heK, tc0Depths_getD_mono eqAcc.1 eK hlt]; exact hd⟩
          have hdBit : tc0GateDepth (tc0Depths rowK.1) gBit ≤ D + 3 :=
            tc0GateDepth_ltf_le _ _ _ _ (D + 2) fun w hw => (hones_ok w hw).2
          refine ⟨⟨eK ++ [gBit], by rw [heK, List.append_assoc]⟩,
            hInvK.push gBit
              (by simp [gBit, TC0GateOp.valid]; exact fun w hw => (hones_ok w hw).1)
              (Nat.le_trans hdBit (Nat.le_max_right _ _))
              (fun w hw => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; decide),
            by simp [hlenK], fun w hw => ?_, by simp [hszK]; omega, fun x => ?_⟩
          · rcases List.mem_append.mp hw with h1 | h2
            · have ⟨hlt, hd⟩ := hwK w h1
              exact ⟨by simp; omega, by rw [tc0Depths_getD_mono rowK.1 [gBit] hlt]; exact hd⟩
            · rcases List.mem_singleton.mp h2 with rfl
              exact ⟨by simp, by rw [tc0Depths_getD_last]; exact hdBit⟩
          · rw [List.map_append, List.map_cons, List.map_nil, List.map_append,
              List.map_cons, List.map_nil]
            congr 1
            · rw [← hevK x]
              apply List.map_congr_left; intro w hw
              exact tc0EvalGates_lookup_mono x rowK.1 [gBit] (hwK w hw).1
            · congr 1
              change OracleCircuit.lookup (tc0EvalGates x (rowK.1 ++ [gBit]) []) rowK.1.length = _
              rw [tc0EvalGates_lookup_last]; dsimp only [gBit, TC0GateOp.eval]
              rw [ltfWireSum_any]
              set cnt := countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i
              have hcnt_le : cnt ≤ m := by
                have h1 := filter_lookup_take_eq_countOnesPrefix (tc0EvalGates x gs []) xs i
                have h2 := List.length_filter_le (OracleCircuit.lookup (tc0EvalGates x gs [])) (xs.take i)
                dsimp only [cnt, m, pref]; omega
              apply Bool.eq_iff_iff.mpr
              rw [List.any_eq_true]
              constructor
              · rintro ⟨w, hw, hwt⟩
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
                obtain ⟨hcr, hcbit⟩ := List.mem_filter.mp hc
                have hcm : c < m + 1 := List.mem_range.mp hcr
                have hw_eq : eqAcc.2.getD c 0 ∈ ones := hw
                rw [heK, tc0EvalGates_lookup_mono x eqAcc.1 eK (hwEq _ (hones_mem _ hw_eq)).1,
                  hevEq x c hcm] at hwt
                have hceq : cnt = c := of_decide_eq_true hwt
                rw [hceq]; exact hcbit
              · intro hbit
                refine ⟨eqAcc.2.getD cnt 0, List.mem_map.mpr ⟨cnt,
                  List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hbit⟩, rfl⟩, ?_⟩
                have hmem : eqAcc.2.getD cnt 0 ∈ eqAcc.2 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                  exact List.getElem_mem _
                rw [heK, tc0EvalGates_lookup_mono x eqAcc.1 eK (hwEq _ hmem).1,
                  hevEq x cnt (by omega)]
                exact decide_eq_true rfl
    obtain ⟨⟨eB, heB⟩, hInvB, hlenB, hwB, hszB, hevB⟩ := hbitLoop W
    change (∃ ext, ((List.range W).foldl bitStep (eqAcc.1, [])).1 = gs0 ++ ext) ∧
      TC0Inv n (max Dg (D + 3)) ((List.range W).foldl bitStep (eqAcc.1, [])).1 ∧
      ([] ++ ((List.range W).foldl bitStep (eqAcc.1, [])).2).length = W ∧
      (∀ w ∈ ([] ++ ((List.range W).foldl bitStep (eqAcc.1, [])).2),
        w < ((List.range W).foldl bitStep (eqAcc.1, [])).1.length ∧
          (tc0Depths ((List.range W).foldl bitStep (eqAcc.1, [])).1).getD w 0 ≤ D + 3) ∧
      ((List.range W).foldl bitStep (eqAcc.1, [])).1.length ≤ gs0.length + (3 * (xs.length + 1) + W) ∧
      ∀ x : Word,
        ([] ++ ((List.range W).foldl bitStep (eqAcc.1, [])).2).map
            (OracleCircuit.lookup (tc0EvalGates x ((List.range W).foldl bitStep (eqAcc.1, [])).1 [])) =
          (List.range W).map fun k =>
            (countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i).testBit k
    rw [List.nil_append]
    exact ⟨⟨eEq ++ eB, by rw [heB, heEq, List.append_assoc]⟩, hInvB, hlenB, hwB, by omega, hevB⟩
  have houter : ∀ S : Nat,
      let acc := (List.range S).foldl rowStep (gs, [])
      (∃ ext, acc.1 = gs ++ ext) ∧
      TC0Inv n (max Dg (D + 3)) acc.1 ∧
      acc.2.length = S * W ∧
      (∀ w ∈ acc.2, w < acc.1.length ∧ (tc0Depths acc.1).getD w 0 ≤ D + 3) ∧
      acc.1.length ≤ gs.length + S * (3 * (xs.length + 1) + W) ∧
      ∀ x : Word,
        acc.2.map (OracleCircuit.lookup (tc0EvalGates x acc.1 [])) =
          ((List.range S).map fun i => (List.range W).map fun k =>
            (countOnesPrefix (xs.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i).testBit k).flatten := by
    intro S
    induction S with
    | zero =>
        exact ⟨⟨[], (List.append_nil _).symm⟩, hInv.mono_depth (Nat.le_max_left _ _), by simp,
          (fun _ h => by cases h), Nat.le_add_right _ _, fun _ => rfl⟩
    | succ S ihS =>
        obtain ⟨⟨eS, heS⟩, hInvS, hlenS, hwS, hszS, hevS⟩ := ihS
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set accS := (List.range S).foldl rowStep (gs, [])
        obtain ⟨⟨eR, heR⟩, hInvR, hlenR, hwR, hszR, hevR⟩ := hrow accS.1 S ⟨eS, heS⟩ hInvS
        refine ⟨⟨eS ++ eR, by
            calc (rowStep (accS.1, accS.2) S).1
                  = (rowStep (accS.1, []) S).1 := rfl
              _ = accS.1 ++ eR := heR
              _ = (gs ++ eS) ++ eR := congrArg (· ++ eR) heS
              _ = gs ++ (eS ++ eR) := List.append_assoc _ _ _⟩, hInvR,
          by show (accS.2 ++ (rowStep (accS.1, []) S).2).length = (S + 1) * W
             rw [List.length_append, hlenS, hlenR, Nat.add_mul, Nat.one_mul],
          fun w hw => ?_,
          by rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_trans hszR (by omega),
          fun x => ?_⟩
        · rcases List.mem_append.mp hw with h1 | h2
          · have ⟨hlt, hd⟩ := hwS w h1
            exact ⟨by rw [heR, List.length_append]; omega,
              by rw [heR, tc0Depths_getD_mono accS.1 eR hlt]; exact hd⟩
          · exact hwR w h2
        · change (accS.2 ++ (rowStep (accS.1, []) S).2).map
              (OracleCircuit.lookup (tc0EvalGates x (rowStep (accS.1, []) S).1 [])) = _
          rw [List.map_append]
          conv_rhs => rw [List.map_append, List.map_cons, List.map_nil,
            List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          congr 1
          · rw [← hevS x]
            apply List.map_congr_left; intro w hw
            rw [heR, tc0EvalGates_lookup_mono x accS.1 eR (hwS w hw).1]
          · exact hevR x
  exact houter (N + 1)

private def tc0MuxWords (gs : List TC0GateOp) (wc : Nat) (o₁ o₂ : List Nat) (L : Nat) :
    List TC0GateOp × List Nat :=
  let wnc := gs.length
  let w0 := gs.length + 1
  let gs0 := gs ++ [.neg wc, .const false]
  (List.range L).foldl (fun (p : List TC0GateOp × List Nat) i =>
    let u₁ := o₁.getD i w0
    let u₂ := o₂.getD i w0
    let wA₁ := p.1.length
    let wA₂ := p.1.length + 1
    let gA₁ := TC0GateOp.ltf [wc, u₁] [1, 1] 2
    let gA₂ := TC0GateOp.ltf [wnc, u₂] [1, 1] 2
    let gOr := TC0GateOp.ltf [wA₁, wA₂] [1, 1] 1
    (p.1 ++ [gA₁, gA₂, gOr], p.2 ++ [p.1.length + 2])) (gs0, [])

private theorem tc0MuxWords_spec (n D Dg : Nat) (gs : List TC0GateOp) (wc : Nat)
    (o₁ o₂ : List Nat) (L : Nat)
    (hInv : TC0Inv n Dg gs)
    (hwc : wc < gs.length ∧ (tc0Depths gs).getD wc 0 ≤ D)
    (ho₁ : ∀ w ∈ o₁, w < gs.length ∧ (tc0Depths gs).getD w 0 ≤ D)
    (ho₂ : ∀ w ∈ o₂, w < gs.length ∧ (tc0Depths gs).getD w 0 ≤ D) :
    let r := tc0MuxWords gs wc o₁ o₂ L
    (∃ ext, r.1 = gs ++ ext) ∧
    TC0Inv n (max Dg (D + 2)) r.1 ∧
    r.2.length = L ∧
    (∀ w ∈ r.2, w < r.1.length ∧ (tc0Depths r.1).getD w 0 ≤ D + 2) ∧
    r.1.length = gs.length + 2 + 3 * L ∧
    ∀ x : Word,
      r.2.map (OracleCircuit.lookup (tc0EvalGates x r.1 [])) =
        padToLen
          (if OracleCircuit.lookup (tc0EvalGates x gs []) wc
           then o₁.map (OracleCircuit.lookup (tc0EvalGates x gs []))
           else o₂.map (OracleCircuit.lookup (tc0EvalGates x gs []))) L := by
  let wnc := gs.length
  let w0 := gs.length + 1
  let gs0 := gs ++ [.neg wc, .const false]
  have hgs0_eq : gs0 = (gs ++ [.neg wc]) ++ [.const false] := by simp [gs0]
  have hInv0 : TC0Inv n (max Dg (D + 2)) gs0 := by
    rw [hgs0_eq]
    have h1 := (hInv.mono_depth (Nat.le_max_left Dg (D + 2))).push (.neg wc)
      (decide_eq_true hwc.1) (by dsimp only [tc0GateDepth]; omega) trivial
    exact h1.push (.const false) rfl (Nat.zero_le _) trivial
  have hdwc0 : (tc0Depths gs0).getD wc 0 ≤ D := by
    dsimp only [gs0]; rw [tc0Depths_getD_mono gs _ hwc.1]; exact hwc.2
  have hdwnc0 : (tc0Depths gs0).getD wnc 0 ≤ D := by
    rw [hgs0_eq, tc0Depths_getD_mono (gs ++ [TC0GateOp.neg wc]) [TC0GateOp.const false] (by simp [wnc]),
      show wnc = gs.length from rfl, tc0Depths_getD_last]
    exact hwc.2
  have hdw0 : (tc0Depths gs0).getD w0 0 ≤ D := by
    rw [hgs0_eq, show w0 = (gs ++ [TC0GateOp.neg wc]).length by simp [w0], tc0Depths_getD_last]
    exact Nat.zero_le _
  let step := fun (p : List TC0GateOp × List Nat) (i : Nat) =>
    let u₁ := o₁.getD i w0; let u₂ := o₂.getD i w0
    let wA₁ := p.1.length; let wA₂ := p.1.length + 1
    (p.1 ++ [.ltf [wc, u₁] [1, 1] 2, .ltf [wnc, u₂] [1, 1] 2, .ltf [wA₁, wA₂] [1, 1] 1],
      p.2 ++ [p.1.length + 2])
  have hloop : ∀ m : Nat,
      let acc := (List.range m).foldl step (gs0, [])
      (∃ ext, acc.1 = gs0 ++ ext) ∧
      TC0Inv n (max Dg (D + 2)) acc.1 ∧
      acc.2.length = m ∧
      (∀ w ∈ acc.2, w < acc.1.length ∧ (tc0Depths acc.1).getD w 0 ≤ D + 2) ∧
      acc.1.length = gs0.length + 3 * m ∧
      ∀ (x : Word) (i : Nat), i < m →
        OracleCircuit.lookup (tc0EvalGates x acc.1 []) (acc.2.getD i 0) =
          if OracleCircuit.lookup (tc0EvalGates x gs []) wc
          then OracleCircuit.lookup (o₁.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i
          else OracleCircuit.lookup (o₂.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i := by
    intro m
    induction m with
    | zero =>
        exact ⟨⟨[], (List.append_nil _).symm⟩, hInv0, rfl, (fun _ h => by cases h), by simp,
          fun _ _ hi => by omega⟩
    | succ m ihm =>
        obtain ⟨⟨em, hem⟩, hInvm, hlenm, hwm, hszm, hevm⟩ := ihm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [step]
        set accm := (List.range m).foldl step (gs0, [])
        let u₁ := o₁.getD m w0; let u₂ := o₂.getD m w0
        have hu_ok : ∀ (o : List Nat), (∀ w ∈ o, w < gs.length ∧ (tc0Depths gs).getD w 0 ≤ D) →
            o.getD m w0 < accm.1.length ∧ (tc0Depths accm.1).getD (o.getD m w0) 0 ≤ D := fun o ho => by
          rw [List.getD_eq_getElem?_getD]
          by_cases hlt : m < o.length
          · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
            have ⟨h1, h2⟩ := ho _ (List.getElem_mem hlt)
            have hext : accm.1 = gs ++ ([.neg wc, .const false] ++ em) := by
              rw [hem]; dsimp only [gs0]; rw [List.append_assoc]
            exact ⟨by rw [hext, List.length_append]; omega,
              by rw [hext, tc0Depths_getD_mono gs _ h1]; exact h2⟩
          · rw [List.getElem?_eq_none (by omega), Option.getD_none]
            exact ⟨by rw [hem, List.length_append]; dsimp only [gs0, w0]; simp; omega,
              by rw [hem, tc0Depths_getD_mono gs0 em (by dsimp only [gs0, w0]; simp)]; exact hdw0⟩
        have hu₁ := hu_ok o₁ ho₁; have hu₂ := hu_ok o₂ ho₂
        have hwc_m : wc < accm.1.length ∧ (tc0Depths accm.1).getD wc 0 ≤ D :=
          ⟨by rw [hem, List.length_append]; dsimp only [gs0]; simp; omega,
           by rw [hem, tc0Depths_getD_mono gs0 em (by dsimp only [gs0]; simp; omega)]; exact hdwc0⟩
        have hwnc_m : wnc < accm.1.length ∧ (tc0Depths accm.1).getD wnc 0 ≤ D :=
          ⟨by rw [hem, List.length_append]; dsimp only [gs0, wnc]; simp; omega,
           by rw [hem, tc0Depths_getD_mono gs0 em (by dsimp only [gs0, wnc]; simp)]; exact hdwnc0⟩
        let gA₁ := TC0GateOp.ltf [wc, u₁] [1, 1] 2
        let gA₂ := TC0GateOp.ltf [wnc, u₂] [1, 1] 2
        let gOr := TC0GateOp.ltf [accm.1.length, accm.1.length + 1] [1, 1] 1
        have h3eq : accm.1 ++ [gA₁, gA₂, gOr] = ((accm.1 ++ [gA₁]) ++ [gA₂]) ++ [gOr] := by simp
        have hI1 := hInvm.push gA₁ (by simp [gA₁, TC0GateOp.valid]; exact ⟨hwc_m.1, hu₁.1⟩)
          (Nat.le_trans (tc0GateDepth_ltf_le _ _ _ _ D fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl; exact hwc_m.2; exact hu₁.2) (by omega))
          unitWeights2
        have hI2 := hI1.push gA₂ (by simp [gA₂, TC0GateOp.valid]; exact ⟨by omega, by omega⟩)
          (Nat.le_trans (tc0GateDepth_ltf_le _ _ _ _ D fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · rw [tc0Depths_getD_mono accm.1 [gA₁] hwnc_m.1]; exact hwnc_m.2
            · rw [tc0Depths_getD_mono accm.1 [gA₁] hu₂.1]; exact hu₂.2) (by omega))
          unitWeights2
        have hdA₁ : (tc0Depths ((accm.1 ++ [gA₁]) ++ [gA₂])).getD accm.1.length 0 ≤ D + 1 := by
          rw [tc0Depths_getD_mono (accm.1 ++ [gA₁]) [gA₂] (by simp), tc0Depths_getD_last]
          exact tc0GateDepth_ltf_le _ _ _ _ D fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl; exact hwc_m.2; exact hu₁.2
        have hdA₂ : (tc0Depths ((accm.1 ++ [gA₁]) ++ [gA₂])).getD (accm.1.length + 1) 0 ≤ D + 1 := by
          rw [show accm.1.length + 1 = (accm.1 ++ [gA₁]).length by simp, tc0Depths_getD_last]
          exact tc0GateDepth_ltf_le _ _ _ _ D fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · rw [tc0Depths_getD_mono accm.1 [gA₁] hwnc_m.1]; exact hwnc_m.2
            · rw [tc0Depths_getD_mono accm.1 [gA₁] hu₂.1]; exact hu₂.2
        have hdOr : tc0GateDepth (tc0Depths ((accm.1 ++ [gA₁]) ++ [gA₂])) gOr ≤ D + 2 :=
          tc0GateDepth_ltf_le _ _ _ _ (D + 1) fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl; exact hdA₁; exact hdA₂
        have hI3 : TC0Inv n (max Dg (D + 2)) (accm.1 ++ [gA₁, gA₂, gOr]) := by
          rw [h3eq]
          exact hI2.push gOr (by simp [gOr, TC0GateOp.valid])
            (Nat.le_trans hdOr (Nat.le_max_right _ _))
            unitWeights2
        refine ⟨⟨em ++ [gA₁, gA₂, gOr], by
            calc accm.1 ++ [gA₁, gA₂, gOr]
                  = (gs0 ++ em) ++ [gA₁, gA₂, gOr] := congrArg (· ++ _) hem
              _ = gs0 ++ (em ++ [gA₁, gA₂, gOr]) := List.append_assoc _ _ _⟩, hI3,
          by simp [hlenm], fun w hw => ?_, by simp [hszm]; omega, fun x i hi => ?_⟩
        · rcases List.mem_append.mp hw with h1 | h2
          · have ⟨hlt, hd⟩ := hwm w h1
            exact ⟨by simp; omega, by rw [tc0Depths_getD_mono accm.1 _ hlt]; exact hd⟩
          · rcases List.mem_singleton.mp h2 with rfl
            exact ⟨by simp, by rw [h3eq, show accm.1.length + 2 = ((accm.1 ++ [gA₁]) ++ [gA₂]).length by simp,
              tc0Depths_getD_last]; exact hdOr⟩
        · by_cases him : i < m
          · have hgi : (accm.2 ++ [accm.1.length + 2]).getD i 0 = accm.2.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
            rw [hgi, tc0EvalGates_lookup_mono x accm.1 _
                (by have hmem : accm.2.getD i 0 ∈ accm.2 := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                      exact List.getElem_mem _
                    exact (hwm _ hmem).1)]
            exact hevm x i him
          · have hieq : i = m := by omega
            subst hieq
            have hgi : (accm.2 ++ [accm.1.length + 2]).getD i 0 = accm.1.length + 2 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenm,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hgi, h3eq,
              show accm.1.length + 2 = ((accm.1 ++ [gA₁]) ++ [gA₂]).length by simp,
              tc0EvalGates_lookup_last]
            dsimp only [gOr, TC0GateOp.eval]
            rw [ltfWireSum_or2,
              tc0EvalGates_lookup_mono x (accm.1 ++ [gA₁]) [gA₂] (by simp),
              tc0EvalGates_lookup_last,
              show accm.1.length + 1 = (accm.1 ++ [gA₁]).length by simp,
              tc0EvalGates_lookup_last]
            dsimp only [gA₁, gA₂, TC0GateOp.eval]
            rw [ltfWireSum_and2, ltfWireSum_and2,
              tc0EvalGates_lookup_mono x accm.1 [gA₁] hwnc_m.1,
              tc0EvalGates_lookup_mono x accm.1 [gA₁] hu₂.1]
            have hext : accm.1 = gs ++ ([.neg wc, .const false] ++ em) := by
              rw [hem]; dsimp only [gs0]; rw [List.append_assoc]
            have hwc_v : OracleCircuit.lookup (tc0EvalGates x accm.1 []) wc =
                OracleCircuit.lookup (tc0EvalGates x gs []) wc := by
              rw [hext, tc0EvalGates_lookup_mono x gs _ hwc.1]
            have hwnc_v : OracleCircuit.lookup (tc0EvalGates x accm.1 []) wnc =
                !(OracleCircuit.lookup (tc0EvalGates x gs []) wc) := by
              rw [hem, tc0EvalGates_lookup_mono x gs0 em (by dsimp only [gs0, wnc]; simp),
                hgs0_eq, tc0EvalGates_lookup_mono x (gs ++ [TC0GateOp.neg wc]) [TC0GateOp.const false]
                  (by dsimp only [wnc]; simp),
                show wnc = gs.length from rfl, tc0EvalGates_lookup_last]; rfl
            have hu_v : ∀ (o : List Nat), (∀ w ∈ o, w < gs.length ∧ (tc0Depths gs).getD w 0 ≤ D) →
                OracleCircuit.lookup (tc0EvalGates x accm.1 []) (o.getD i w0) =
                  OracleCircuit.lookup (o.map (OracleCircuit.lookup (tc0EvalGates x gs []))) i := fun o ho => by
              rw [List.getD_eq_getElem?_getD]
              by_cases hlt : i < o.length
              · rw [List.getElem?_eq_getElem hlt, Option.getD_some, hext,
                  tc0EvalGates_lookup_mono x gs _ (ho _ (List.getElem_mem hlt)).1]
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]; rfl
              · rw [List.getElem?_eq_none (by omega), Option.getD_none, hem,
                  tc0EvalGates_lookup_mono x gs0 em (by dsimp only [gs0, w0]; simp),
                  hgs0_eq, show w0 = (gs ++ [TC0GateOp.neg wc]).length by simp [w0],
                  tc0EvalGates_lookup_last]
                dsimp only [TC0GateOp.eval, OracleCircuit.lookup]
                rw [List.getElem?_eq_none (by simp; omega)]; rfl
            rw [hwc_v, hwnc_v, hu_v o₁ ho₁, hu_v o₂ ho₂]
            cases OracleCircuit.lookup (tc0EvalGates x gs []) wc <;> simp
  obtain ⟨⟨eL, heL⟩, hInvL, hlenL, hwL, hszL, hevL⟩ := hloop L
  dsimp only [tc0MuxWords]
  set acc := (List.range L).foldl step (gs0, [])
  refine ⟨⟨[.neg wc, .const false] ++ eL, by rw [heL]; dsimp only [gs0]; rw [List.append_assoc]⟩,
    hInvL, hlenL, hwL, by rw [hszL]; dsimp only [gs0]; simp, fun x => ?_⟩
  apply List.ext_getElem (by simp [hlenL])
  intro i h1 h2
  have hi : i < L := by simp [hlenL] at h1; exact h1
  let lhs := acc.2.map (OracleCircuit.lookup (tc0EvalGates x acc.1 []))
  let rhs := padToLen
    (if OracleCircuit.lookup (tc0EvalGates x gs []) wc
     then o₁.map (OracleCircuit.lookup (tc0EvalGates x gs []))
     else o₂.map (OracleCircuit.lookup (tc0EvalGates x gs []))) L
  have hL_eq : lhs[i]'h1 = OracleCircuit.lookup (tc0EvalGates x acc.1 []) (acc.2.getD i 0) := by
    dsimp only [lhs]
    rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  have hR_eq : rhs[i]'h2 = OracleCircuit.lookup rhs i := by
    dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
  change lhs[i]'h1 = rhs[i]'h2
  rw [hL_eq, hR_eq, padToLen_lookup _ hi, hevL x i hi]
  cases OracleCircuit.lookup (tc0EvalGates x gs []) wc <;> rfl

/-- Compiles any `SOWit .vtc0` witness DAG into a flat unit-weight `TC0GateOp` gate list plus
output wire indices matching `w.eval ρ σ`. -/
def tc0CompileSOWit (ρ : Nat → Nat) (senv : Nat → List Nat) (gs : List TC0GateOp) :
    SOWit .vtc0 → List TC0GateOp × List Nat
  | .constFalse t =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      (gs ++ [.const false], List.replicate L gs.length)
  | .strVarClamp Z t =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let w0 := gs.length
      (gs ++ [.const false], (senv Z).take L ++ List.replicate (L - (senv Z).length) w0)
  | .strDef F =>
      let L := F.lenTerm.evalLen ρ (fun U => (senv U).length)
      (List.range L).foldl (fun (p : List TC0GateOp × List Nat) i =>
        let r := tc0CompileForm (updateEnv ρ F.bitVar i) senv p.1 F.bitForm
        (r.1, p.2 ++ [r.2])) (gs, [])
  | .ite cond t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let rc := tc0CompileForm ρ senv gs cond
      let r₁ := tc0CompileSOWit ρ senv rc.1 w₁
      let r₂ := tc0CompileSOWit ρ senv r₁.1 w₂
      tc0MuxWords r₂.1 rc.2 r₁.2 r₂.2 L
  | .iteSat Y cand φ t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let rC := tc0CompileSOWit ρ senv gs cand
      let rφ := tc0CompileForm ρ (updateEnv senv Y rC.2) rC.1 φ
      let r₁ := tc0CompileSOWit ρ senv rφ.1 w₁
      let r₂ := tc0CompileSOWit ρ senv r₁.1 w₂
      tc0MuxWords r₂.1 rφ.2 r₁.2 r₂.2 L
  | .letStr Z t _ g body =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let rg := tc0CompileSOWit ρ senv gs g
      let rb := tc0CompileSOWit ρ (updateEnv senv Z rg.2) rg.1 body
      let w0 := rb.1.length
      (rb.1 ++ [.const false], rb.2.take L ++ List.replicate (L - rb.2.length) w0)
  | .numOnes _ X nTerm wTerm =>
      tc0CompileNumOnes gs (senv X)
        (nTerm.evalLen ρ (fun U => (senv U).length))
        (wTerm.evalLen ρ (fun U => (senv U).length))
  | .bfv hT .. => by cases hT
  | .iterHead hT .. => by cases hT
  | .iterTail hT .. => by cases hT

private theorem tc0CompileSOWit_spec (w : SOWit .vtc0) :
    ∃ (dW lW kW : Nat), ∀ (n B D Dg : Nat) (_hB : 2 ≤ B) (_hD : D ≤ Dg)
      (ρ : Nat → Nat) (senv : Nat → List Nat) (gs : List TC0GateOp) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
      TC0Inv n Dg gs → TC0EnvOk n D gs senv σFn →
      let r := tc0CompileSOWit ρ senv gs w
      (∃ ext, r.1 = gs ++ ext) ∧
      TC0Inv n (max Dg (D + dW)) r.1 ∧
      r.2.length = w.lenTerm.evalLen ρ (fun U => (senv U).length) ∧
      r.2.length ≤ B ^ lW ∧
      (∀ u ∈ r.2, u < r.1.length ∧ (tc0Depths r.1).getD u 0 ≤ D + dW) ∧
      r.1.length ≤ gs.length + B ^ kW ∧
      ∀ x : Word, x.length = n →
        r.2.map (OracleCircuit.lookup (tc0EvalGates x r.1 [])) = w.eval ρ (σFn x) := by
  induction w with
  | constFalse t =>
      refine ⟨0, t.polyExp, 1, fun n B D Dg hB _ ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      dsimp only [tc0CompileSOWit, SOWit.lenTerm]
      refine ⟨⟨[_], rfl⟩,
        (hInv.mono_depth (Nat.le_max_left _ _)).push _ rfl (Nat.zero_le _) trivial,
        List.length_replicate, by rw [List.length_replicate]; exact numTerm_evalLen_le_pow t B hB ρ _ hρ hS,
        fun u hu => by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp hu
          exact ⟨by simp, by rw [tc0Depths_getD_last]; exact Nat.zero_le _⟩,
        by simp; omega, fun x hx => ?_⟩
      dsimp only [tc0CompileSOWit, SOWit.eval]
      rw [hEnv.evalTerm_eq hx ρ t, List.map_replicate, tc0EvalGates_lookup_last]; rfl
  | strVarClamp Z t =>
      refine ⟨0, t.polyExp, 1, fun n B D Dg hB _ ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      dsimp only [tc0CompileSOWit, SOWit.lenTerm]
      refine ⟨⟨[_], rfl⟩,
        (hInv.mono_depth (Nat.le_max_left _ _)).push _ rfl (Nat.zero_le _) trivial,
        by rw [List.length_append, List.length_take, List.length_replicate]; omega,
        by have hL := numTerm_evalLen_le_pow t B hB ρ _ hρ hS
           rw [List.length_append, List.length_take, List.length_replicate]; omega,
        fun u hu => ?_, by simp; omega, fun x hx => ?_⟩
      · rcases List.mem_append.mp hu with h1 | h2
        · have ⟨hlt, hd⟩ := hEnv.1 Z u (List.mem_of_mem_take h1)
          exact ⟨by simp; omega, by rw [tc0Depths_getD_mono gs _ hlt]; exact hd⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨by simp, by rw [tc0Depths_getD_last]; exact Nat.zero_le _⟩
      · dsimp only [tc0CompileSOWit, SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate,
          tc0EvalGates_lookup_last, hEnv.len_eq hx Z]
        congr 2
        rw [← hEnv.2 x hx Z]
        apply List.map_congr_left; intro u hu
        exact tc0EvalGates_lookup_mono x gs _ (hEnv.1 Z u hu).1
  | strDef F =>
      obtain ⟨dF, kF, hF⟩ := tc0CompileForm_spec F.bitForm
      refine ⟨dF, F.lenTerm.polyExp, F.lenTerm.polyExp * (kF + 1) + 1,
        fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      let L := F.lenTerm.evalLen ρ (fun U => (senv U).length)
      have hL : L ≤ B ^ F.lenTerm.polyExp := numTerm_evalLen_le_pow F.lenTerm B hB ρ _ hρ hS
      let B' := B ^ F.lenTerm.polyExp
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
      let step := fun (p : List TC0GateOp × List Nat) (i : Nat) =>
        let r := tc0CompileForm (updateEnv ρ F.bitVar i) senv p.1 F.bitForm
        (r.1, p.2 ++ [r.2])
      have hfold : ∀ m ≤ L,
          let acc := (List.range m).foldl step (gs, [])
          (∃ ext, acc.1 = gs ++ ext) ∧
          TC0Inv n (max Dg (D + dF)) acc.1 ∧
          acc.2.length = m ∧
          (∀ u ∈ acc.2, u < acc.1.length ∧ (tc0Depths acc.1).getD u 0 ≤ D + dF) ∧
          acc.1.length ≤ gs.length + m * B' ^ kF ∧
          ∀ x : Word, x.length = n →
            acc.2.map (OracleCircuit.lookup (tc0EvalGates x acc.1 [])) =
              (List.range m).map fun i => satSigmaB0 (updateEnv ρ F.bitVar i) (σFn x) F.bitForm := by
        intro m hm
        induction m with
        | zero =>
            exact ⟨⟨[], (List.append_nil _).symm⟩, hInv.mono_depth (Nat.le_max_left _ _), rfl,
              (fun _ h => by cases h), Nat.le_add_right _ _, fun _ _ => rfl⟩
        | succ m ihm =>
            obtain ⟨⟨em, hem⟩, hInvm, hlenm, hwm, hszm, hevm⟩ := ihm (Nat.le_of_succ_le hm)
            set accm := (List.range m).foldl step (gs, [])
            have hEnvm : TC0EnvOk n D accm.1 senv σFn := hem ▸ hEnv.ext
            have hρm : ∀ y, updateEnv ρ F.bitVar m y ≤ B' := fun y => by
              by_cases hy : y = F.bitVar
              · subst hy; rw [updateEnv_same]; omega
              · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
            obtain ⟨⟨er, her⟩, hInvr, hwr, hdr, hszr, hevr⟩ :=
              hF n B' D (max Dg (D + dF)) hB' (Nat.le_trans hD (Nat.le_max_left _ _))
                (updateEnv ρ F.bitVar m) senv accm.1 σFn hρm
                (fun U => Nat.le_trans (hS U) hBB') hInvm hEnvm
            have hidem : max (max Dg (D + dF)) (D + dF) = max Dg (D + dF) := by omega
            rw [hidem] at hInvr
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [show (List.range m).foldl step (gs, []) = accm from rfl]
            dsimp only [step]
            refine ⟨⟨em ++ er, by rw [her, hem, List.append_assoc]⟩, hInvr,
              by simp [hlenm], fun u hu => ?_, by rw [Nat.add_mul, Nat.one_mul]; omega,
              fun x hx => ?_⟩
            · rcases List.mem_append.mp hu with h1 | h2
              · have ⟨hlt, hd⟩ := hwm u h1
                exact ⟨by rw [her, List.length_append]; omega,
                  by rw [her, tc0Depths_getD_mono accm.1 er hlt]; exact hd⟩
              · rcases List.mem_singleton.mp h2 with rfl; exact ⟨hwr, hdr⟩
            · rw [List.map_append, List.map_cons, List.map_nil, List.map_append,
                List.map_cons, List.map_nil]
              congr 1
              · rw [← hevm x hx]
                apply List.map_congr_left; intro u hu
                rw [her, tc0EvalGates_lookup_mono x accm.1 er (hwm u hu).1]
              · rw [hevr x hx]
      obtain ⟨hext, hInvf, hlenf, hwf, hszf, hevf⟩ := hfold L (Nat.le_refl _)
      dsimp only [tc0CompileSOWit, SOWit.lenTerm]
      refine ⟨hext, hInvf, hlenf, hlenf.symm ▸ hL, hwf, ?_, fun x hx => ?_⟩
      · have hprod : L * B' ^ kF ≤ B ^ (F.lenTerm.polyExp * (kF + 1)) := by
          have h1 : B' * B' ^ kF = B ^ (F.lenTerm.polyExp * (kF + 1)) := by
            dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right _ hL) (Nat.le_of_eq h1)
        exact Nat.le_trans hszf (Nat.add_le_add_left
          (Nat.le_trans hprod (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))) _)
      · dsimp only [SOWit.eval, SigmaB0StrDef.eval]
        rw [hEnv.evalTerm_eq hx ρ F.lenTerm]; exact hevf x hx
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      obtain ⟨dc, kc, hc⟩ := tc0CompileForm_spec cond
      obtain ⟨d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, _, k₂, h₂⟩ := ih₂
      let dM := max dc (max d₁ d₂)
      let kM := max (max kc (max k₁ k₂)) t.polyExp + 3
      refine ⟨dM + 2, t.polyExp, kM, fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      obtain ⟨⟨ec, hec⟩, hInvc, hwc, hdc, hszc, hevc⟩ :=
        hc n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv
      set rc := tc0CompileForm ρ senv gs cond
      have hEnvc : TC0EnvOk n D rc.1 senv σFn := hec ▸ hEnv.ext
      obtain ⟨⟨e₁, he₁⟩, hInv₁, _, _, hw₁, hsz₁, hev₁⟩ :=
        h₁ n B D (max Dg (D + dc)) hB (Nat.le_trans hD (Nat.le_max_left _ _))
          ρ senv rc.1 σFn hρ hS hInvc hEnvc
      set r₁ := tc0CompileSOWit ρ senv rc.1 w₁
      have hEnv₁ : TC0EnvOk n D r₁.1 senv σFn := he₁ ▸ hEnvc.ext
      obtain ⟨⟨e₂, he₂⟩, hInv₂, _, _, hw₂, hsz₂, hev₂⟩ :=
        h₂ n B D (max (max Dg (D + dc)) (D + d₁)) hB (by omega)
          ρ senv r₁.1 σFn hρ hS hInv₁ hEnv₁
      set r₂ := tc0CompileSOWit ρ senv r₁.1 w₂
      let L := t.evalLen ρ (fun U => (senv U).length)
      have hL := numTerm_evalLen_le_pow t B hB ρ _ hρ hS
      have hInv2' : TC0Inv n (max Dg (D + dM)) r₂.1 := hInv₂.mono_depth (by omega)
      have hwc2 : rc.2 < r₂.1.length ∧ (tc0Depths r₂.1).getD rc.2 0 ≤ D + dM := by
        have he12 : r₂.1 = rc.1 ++ (e₁ ++ e₂) := by rw [he₂, he₁, List.append_assoc]
        exact ⟨by rw [he12, List.length_append]; omega,
          by rw [he12, tc0Depths_getD_mono rc.1 _ hwc]; omega⟩
      have ho₁2 : ∀ u ∈ r₁.2, u < r₂.1.length ∧ (tc0Depths r₂.1).getD u 0 ≤ D + dM := fun u hu => by
        have ⟨hlt, hd⟩ := hw₁ u hu
        exact ⟨by rw [he₂, List.length_append]; omega,
          by rw [he₂, tc0Depths_getD_mono r₁.1 e₂ hlt]; omega⟩
      have ho₂2 : ∀ u ∈ r₂.2, u < r₂.1.length ∧ (tc0Depths r₂.1).getD u 0 ≤ D + dM := fun u hu => by
        have ⟨hlt, hd⟩ := hw₂ u hu; exact ⟨hlt, by omega⟩
      obtain ⟨⟨eM, heM⟩, hInvM, hlenM, hwM, hszM, hevM⟩ :=
        tc0MuxWords_spec n (D + dM) (max Dg (D + dM)) r₂.1 rc.2 r₁.2 r₂.2 L
          hInv2' hwc2 ho₁2 ho₂2
      have hDfin : max (max Dg (D + dM)) (D + dM + 2) = max Dg (D + (dM + 2)) := by omega
      rw [hDfin] at hInvM
      dsimp only [tc0CompileSOWit, SOWit.lenTerm]
      refine ⟨⟨ec ++ e₁ ++ e₂ ++ eM, by rw [heM, he₂, he₁, hec]; simp [List.append_assoc]⟩,
        hInvM, hlenM, hlenM.symm ▸ hL, fun u hu => by have ⟨h1, h2⟩ := hwM u hu; exact ⟨h1, by omega⟩,
        ?_, fun x hx => ?_⟩
      · let m := max (max kc (max k₁ k₂)) t.polyExp
        have hpc : B ^ kc ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hp1 : B ^ k₁ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hp2 : B ^ k₂ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hpL : B ^ t.polyExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hp : 1 ≤ B ^ m := Nat.pow_pos (by omega)
        have h8 : 8 ≤ B ^ 3 := by
          have : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3; exact this
        calc (tc0MuxWords r₂.1 rc.2 r₁.2 r₂.2 L).1.length
              = r₂.1.length + 2 + 3 * L := hszM
          _ ≤ gs.length + 8 * B ^ m := by omega
          _ ≤ gs.length + B ^ 3 * B ^ m := Nat.add_le_add_left (Nat.mul_le_mul_right _ h8) _
          _ = gs.length + B ^ kM := by dsimp only [kM, m]; rw [Nat.pow_add, Nat.mul_comm]
      · dsimp only [tc0CompileSOWit, SOWit.eval]
        rw [hevM x, hEnv.evalTerm_eq hx ρ t]
        have he12 : r₂.1 = rc.1 ++ (e₁ ++ e₂) := by rw [he₂, he₁, List.append_assoc]
        have hc_eq : OracleCircuit.lookup (tc0EvalGates x r₂.1 []) rc.2 = satSigmaB0 ρ (σFn x) cond := by
          rw [he12, tc0EvalGates_lookup_mono x rc.1 _ hwc, hevc x hx]
        have h1_eq : r₁.2.map (OracleCircuit.lookup (tc0EvalGates x r₂.1 [])) = w₁.eval ρ (σFn x) := by
          rw [← hev₁ x hx]; apply List.map_congr_left; intro u hu
          rw [he₂, tc0EvalGates_lookup_mono x r₁.1 e₂ (hw₁ u hu).1]
        rw [hc_eq, h1_eq, hev₂ x hx]
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      obtain ⟨dC, lC, kC, hC⟩ := ihC
      obtain ⟨dφ, kφ, hφ⟩ := tc0CompileForm_spec φ
      obtain ⟨d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, _, k₂, h₂⟩ := ih₂
      let eC := max 1 lC
      let dM := max (dC + dφ) (max d₁ d₂)
      let kM := max (max kC (eC * kφ)) (max (max k₁ k₂) t.polyExp) + 4
      refine ⟨dM + 2, t.polyExp, kM, fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      obtain ⟨⟨eC_g, heC⟩, hInvC, _, hlC_le, hwC, hszC, hevC⟩ :=
        hC n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv
      set rC := tc0CompileSOWit ρ senv gs cand
      let B' := B ^ eC
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
      have hEnvC_old : TC0EnvOk n D rC.1 senv σFn := heC ▸ hEnv.ext
      have hEnvC : TC0EnvOk n (D + dC) rC.1 (updateEnv senv Y rC.2)
          (fun x => updateEnv (σFn x) Y (cand.eval ρ (σFn x))) := by
        refine ⟨fun U u hu => ?_, fun x hx U => ?_⟩
        · by_cases hUY : U = Y
          · subst hUY; rw [updateEnv_same] at hu; exact hwC u hu
          · rw [updateEnv_ne _ _ hUY] at hu
            have ⟨hlt, hd⟩ := hEnvC_old.1 U u hu; exact ⟨hlt, by omega⟩
        · by_cases hUY : U = Y
          · subst hUY; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevC x hx
          · dsimp only; rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]; exact hEnvC_old.2 x hx U
      have hSC : ∀ U, (updateEnv senv Y rC.2 U).length ≤ B' := fun U => by
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same]
          exact Nat.le_trans hlC_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 lC))
        · rw [updateEnv_ne _ _ hUY]; exact Nat.le_trans (hS U) hBB'
      obtain ⟨⟨eφ, heφ⟩, hInvφ, hwφ, hdφ, hszφ, hevφ⟩ :=
        hφ n B' (D + dC) (max Dg (D + dC)) hB' (Nat.le_max_right _ _)
          ρ (updateEnv senv Y rC.2) rC.1 _ (fun y => Nat.le_trans (hρ y) hBB') hSC hInvC hEnvC
      set rφ := tc0CompileForm ρ (updateEnv senv Y rC.2) rC.1 φ
      have hEnvφ : TC0EnvOk n D rφ.1 senv σFn := heφ ▸ hEnvC_old.ext
      obtain ⟨⟨e₁, he₁⟩, hInv₁, _, _, hw₁, hsz₁, hev₁⟩ :=
        h₁ n B D (max (max Dg (D + dC)) (D + dC + dφ)) hB (by omega)
          ρ senv rφ.1 σFn hρ hS hInvφ hEnvφ
      set r₁ := tc0CompileSOWit ρ senv rφ.1 w₁
      have hEnv₁ : TC0EnvOk n D r₁.1 senv σFn := he₁ ▸ hEnvφ.ext
      obtain ⟨⟨e₂, he₂⟩, hInv₂, _, _, hw₂, hsz₂, hev₂⟩ :=
        h₂ n B D (max (max (max Dg (D + dC)) (D + dC + dφ)) (D + d₁)) hB (by omega)
          ρ senv r₁.1 σFn hρ hS hInv₁ hEnv₁
      set r₂ := tc0CompileSOWit ρ senv r₁.1 w₂
      let L := t.evalLen ρ (fun U => (senv U).length)
      have hL := numTerm_evalLen_le_pow t B hB ρ _ hρ hS
      have hInv2' : TC0Inv n (max Dg (D + dM)) r₂.1 := hInv₂.mono_depth (by omega)
      have he12 : r₂.1 = rφ.1 ++ (e₁ ++ e₂) := by rw [he₂, he₁, List.append_assoc]
      have hwφ2 : rφ.2 < r₂.1.length ∧ (tc0Depths r₂.1).getD rφ.2 0 ≤ D + dM :=
        ⟨by rw [he12, List.length_append]; omega,
         by rw [he12, tc0Depths_getD_mono rφ.1 _ hwφ]; omega⟩
      have ho₁2 : ∀ u ∈ r₁.2, u < r₂.1.length ∧ (tc0Depths r₂.1).getD u 0 ≤ D + dM := fun u hu => by
        have ⟨hlt, hd⟩ := hw₁ u hu
        exact ⟨by rw [he₂, List.length_append]; omega,
          by rw [he₂, tc0Depths_getD_mono r₁.1 e₂ hlt]; omega⟩
      have ho₂2 : ∀ u ∈ r₂.2, u < r₂.1.length ∧ (tc0Depths r₂.1).getD u 0 ≤ D + dM := fun u hu => by
        have ⟨hlt, hd⟩ := hw₂ u hu; exact ⟨hlt, by omega⟩
      obtain ⟨⟨eM, heM⟩, hInvM, hlenM, hwM, hszM, hevM⟩ :=
        tc0MuxWords_spec n (D + dM) (max Dg (D + dM)) r₂.1 rφ.2 r₁.2 r₂.2 L
          hInv2' hwφ2 ho₁2 ho₂2
      have hDfin : max (max Dg (D + dM)) (D + dM + 2) = max Dg (D + (dM + 2)) := by omega
      rw [hDfin] at hInvM
      dsimp only [tc0CompileSOWit, SOWit.lenTerm]
      refine ⟨⟨eC_g ++ eφ ++ e₁ ++ e₂ ++ eM, by rw [heM, he₂, he₁, heφ, heC]; simp [List.append_assoc]⟩,
        hInvM, hlenM, hlenM.symm ▸ hL, fun u hu => by have ⟨h1, h2⟩ := hwM u hu; exact ⟨h1, by omega⟩,
        ?_, fun x hx => ?_⟩
      · let m := max (max kC (eC * kφ)) (max (max k₁ k₂) t.polyExp)
        have hB'k : B' ^ kφ = B ^ (eC * kφ) := by dsimp only [B']; rw [← Nat.pow_mul]
        have hpC : B ^ kC ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hpφ : B' ^ kφ ≤ B ^ m := by rw [hB'k]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hp1 : B ^ k₁ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hp2 : B ^ k₂ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hpL : B ^ t.polyExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hp : 1 ≤ B ^ m := Nat.pow_pos (by omega)
        have h16 : 9 ≤ B ^ 4 := by have : 2 ^ 4 ≤ B ^ 4 := Nat.pow_le_pow_left hB 4; omega
        calc (tc0MuxWords r₂.1 rφ.2 r₁.2 r₂.2 L).1.length
              = r₂.1.length + 2 + 3 * L := hszM
          _ ≤ gs.length + 9 * B ^ m := by omega
          _ ≤ gs.length + B ^ 4 * B ^ m := Nat.add_le_add_left (Nat.mul_le_mul_right _ h16) _
          _ = gs.length + B ^ kM := by dsimp only [kM, m]; rw [Nat.mul_comm, ← Nat.pow_add]
      · dsimp only [tc0CompileSOWit, SOWit.eval]
        rw [hevM x, hEnv.evalTerm_eq hx ρ t]
        have hφ_eq : OracleCircuit.lookup (tc0EvalGates x r₂.1 []) rφ.2 =
            satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ := by
          rw [he12, tc0EvalGates_lookup_mono x rφ.1 _ hwφ, hevφ x hx]
        have h1_eq : r₁.2.map (OracleCircuit.lookup (tc0EvalGates x r₂.1 [])) = w₁.eval ρ (σFn x) := by
          rw [← hev₁ x hx]; apply List.map_congr_left; intro u hu
          rw [he₂, tc0EvalGates_lookup_mono x r₁.1 e₂ (hw₁ u hu).1]
        rw [hφ_eq, h1_eq, hev₂ x hx]
  | letStr Z t hZt g body ihg ihb =>
      obtain ⟨dg, lg, kg, hg⟩ := ihg
      obtain ⟨db, _, kb, hb⟩ := ihb
      let eg := max 1 lg
      refine ⟨dg + db, t.polyExp, max kg (eg * kb) + 2,
        fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      obtain ⟨⟨eg_l, heg⟩, hInvg, _, hlg_le, hwg, hszg, hevg⟩ :=
        hg n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv
      set rg := tc0CompileSOWit ρ senv gs g
      let B' := B ^ eg
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
      have hEnvg_old : TC0EnvOk n D rg.1 senv σFn := heg ▸ hEnv.ext
      have hEnvg : TC0EnvOk n (D + dg) rg.1 (updateEnv senv Z rg.2)
          (fun x => updateEnv (σFn x) Z (g.eval ρ (σFn x))) := by
        refine ⟨fun U u hu => ?_, fun x hx U => ?_⟩
        · by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_same] at hu; exact hwg u hu
          · rw [updateEnv_ne _ _ hUZ] at hu
            have ⟨hlt, hd⟩ := hEnvg_old.1 U u hu; exact ⟨hlt, by omega⟩
        · by_cases hUZ : U = Z
          · subst hUZ; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevg x hx
          · dsimp only; rw [updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ]; exact hEnvg_old.2 x hx U
      have hSg : ∀ U, (updateEnv senv Z rg.2 U).length ≤ B' := fun U => by
        by_cases hUZ : U = Z
        · subst hUZ; rw [updateEnv_same]
          exact Nat.le_trans hlg_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 lg))
        · rw [updateEnv_ne _ _ hUZ]; exact Nat.le_trans (hS U) hBB'
      obtain ⟨⟨eb, heb⟩, hInvb, _, _, hwb, hszb, hevb⟩ :=
        hb n B' (D + dg) (max Dg (D + dg)) hB' (Nat.le_max_right _ _)
          ρ (updateEnv senv Z rg.2) rg.1 _ (fun y => Nat.le_trans (hρ y) hBB') hSg hInvg hEnvg
      set rb := tc0CompileSOWit ρ (updateEnv senv Z rg.2) rg.1 body
      let L := t.evalLen ρ (fun U => (senv U).length)
      have hL := numTerm_evalLen_le_pow t B hB ρ _ hρ hS
      have hDfin : max (max Dg (D + dg)) (D + dg + db) = max Dg (D + (dg + db)) := by omega
      rw [hDfin] at hInvb
      dsimp only [tc0CompileSOWit, SOWit.lenTerm]
      refine ⟨⟨eg_l ++ eb ++ [.const false], by
          calc rb.1 ++ [.const false]
                = (rg.1 ++ eb) ++ [.const false] := congrArg (· ++ _) heb
            _ = ((gs ++ eg_l) ++ eb) ++ [.const false] := congrArg (fun l => (l ++ eb) ++ _) heg
            _ = gs ++ (eg_l ++ eb ++ [.const false]) := by simp [List.append_assoc]⟩,
        hInvb.push (.const false) rfl (Nat.zero_le _) trivial,
        by rw [List.length_append, List.length_take, List.length_replicate]; omega,
        by rw [List.length_append, List.length_take, List.length_replicate]; omega,
        fun u hu => ?_, ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hu with h1 | h2
        · have ⟨hlt, hd⟩ := hwb u (List.mem_of_mem_take h1)
          exact ⟨by
            show u < (rb.1 ++ [TC0GateOp.const false]).length
            rw [List.length_append, List.length_singleton]; omega,
            by rw [tc0Depths_getD_mono rb.1 _ hlt]; exact Nat.le_trans hd (by omega)⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨by simp, by rw [tc0Depths_getD_last]; exact Nat.zero_le _⟩
      · let m := max kg (eg * kb)
        have hB'k : B' ^ kb = B ^ (eg * kb) := by dsimp only [B']; rw [← Nat.pow_mul]
        have hpg : B ^ kg ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hpb : B' ^ kb ≤ B ^ m := by rw [hB'k]; exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        have hp : 1 ≤ B ^ m := Nat.pow_pos (by omega)
        have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        simp only [List.length_append, List.length_singleton]
        calc rb.1.length + 1 ≤ gs.length + 4 * B ^ m := by omega
          _ ≤ gs.length + B ^ 2 * B ^ m := Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
          _ = gs.length + B ^ (m + 2) := by rw [Nat.pow_add, Nat.mul_comm]
      · dsimp only [tc0CompileSOWit, SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate,
          tc0EvalGates_lookup_last]
        have hbm : rb.2.map (OracleCircuit.lookup (tc0EvalGates x (rb.1 ++ [.const false]) [])) =
            body.eval ρ (updateEnv (σFn x) Z (g.eval ρ (σFn x))) := by
          rw [← hevb x hx]; apply List.map_congr_left; intro u hu
          exact tc0EvalGates_lookup_mono x rb.1 [.const false] (hwb u hu).1
        have hblen : (body.eval ρ (updateEnv (σFn x) Z (g.eval ρ (σFn x)))).length = rb.2.length := by
          rw [← hevb x hx, List.length_map]
        rw [hbm, hblen]; rfl
  | numOnes _ X nTerm wTerm =>
      refine ⟨3, nTerm.polyExp + wTerm.polyExp + 1, nTerm.polyExp + max 1 wTerm.polyExp + 4,
        fun n B D Dg hB hD ρ senv gs σFn hρ hS hInv hEnv => ?_⟩
      let N := nTerm.evalLen ρ (fun U => (senv U).length)
      let W := wTerm.evalLen ρ (fun U => (senv U).length)
      have hN := numTerm_evalLen_le_pow nTerm B hB ρ _ hρ hS
      have hW := numTerm_evalLen_le_pow wTerm B hB ρ _ hρ hS
      obtain ⟨hext, hInvN, hlenN, hwN, hszN, hevN⟩ :=
        tc0CompileNumOnes_spec n D Dg hD gs (senv X) N W hInv (hEnv.1 X)
      dsimp only [tc0CompileSOWit, SOWit.lenTerm, NumTerm.evalLen]
      refine ⟨hext, hInvN, hlenN, ?_, hwN, ?_, fun x hx => ?_⟩
      · have hpN : 1 ≤ B ^ nTerm.polyExp := Nat.pow_pos (by omega)
        have hN1 : N + 1 ≤ B ^ (nTerm.polyExp + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.le_trans (by omega : N + 1 ≤ 2 * B ^ nTerm.polyExp) (Nat.mul_le_mul_right _ hB)
        rw [hlenN, show nTerm.polyExp + wTerm.polyExp + 1 = (nTerm.polyExp + 1) + wTerm.polyExp by omega,
          Nat.pow_add]
        exact Nat.mul_le_mul hN1 hW
      · let m := max 1 wTerm.polyExp
        have hB1 : B ≤ B ^ m := Nat.le_self_pow (by omega) B
        have hWm : W ≤ B ^ m := Nat.le_trans hW (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
        have hpm : 1 ≤ B ^ m := Nat.pow_pos (by omega)
        have hX : (senv X).length ≤ B := hS X
        have hN1 : N + 1 ≤ 2 * B ^ nTerm.polyExp := by
          have := Nat.pow_pos (a := B) (n := nTerm.polyExp) (by omega); omega
        have hmid : 3 * ((senv X).length + 1) + W ≤ 7 * B ^ m := by omega
        have h16 : 14 ≤ B ^ 4 := by
          have : 2 ^ 4 ≤ B ^ 4 := Nat.pow_le_pow_left hB 4; omega
        have hprod : (N + 1) * (3 * ((senv X).length + 1) + W) ≤ B ^ (nTerm.polyExp + m + 4) := by
          calc (N + 1) * (3 * ((senv X).length + 1) + W)
                ≤ (2 * B ^ nTerm.polyExp) * (7 * B ^ m) := Nat.mul_le_mul hN1 hmid
            _ = 14 * (B ^ nTerm.polyExp * B ^ m) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (B ^ nTerm.polyExp), ← Nat.mul_assoc]
            _ ≤ B ^ 4 * B ^ (nTerm.polyExp + m) := by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h16
            _ = B ^ (nTerm.polyExp + m + 4) := by rw [Nat.mul_comm, ← Nat.pow_add]
        exact Nat.le_trans hszN (Nat.add_le_add_left hprod _)
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ nTerm, hEnv.evalTerm_eq hx ρ wTerm, hevN x, hEnv.2 x hx X]
  | bfv hT _ => cases hT
  | iterHead hT _ _ _ _ _ _ _ _ => cases hT
  | iterTail hT _ _ _ _ _ _ _ _ _ _ _ => cases hT

private theorem tc0Depths_inputs_len : ∀ m : Nat,
    tc0Depths ((List.range m).map TC0GateOp.input) = List.replicate m 0
  | 0 => rfl
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      have hpush : ∀ (l : List TC0GateOp) (g : TC0GateOp),
          tc0Depths (l ++ [g]) = tc0Depths l ++ [tc0GateDepth (tc0Depths l) g] := fun _ _ => by
        dsimp only [tc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hpush, tc0Depths_inputs_len m, tc0GateDepth, List.replicate_succ']

private theorem tc0EvalGates_inputs_len (x : Word) : ∀ m : Nat,
    tc0EvalGates x ((List.range m).map TC0GateOp.input) [] = (List.range m).map (OracleCircuit.lookup x)
  | 0 => rfl
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        tc0EvalGates_append_eq, tc0EvalGates_inputs_len x m, List.map_append]; rfl

/-- **Cook–Nguyen (`2010`) `VTC⁰` `Σ^B_1` Witnessing in `TC⁰` (`[propext, Quot.sound]`):**
Every `VTC⁰`-provable `∃Y` of closed length `lenTerm(|X₀|)` satisfying `φ(X₀, Y)` is witnessed
by a constant-depth, polynomial-size, unit-weight `TC0Circuit` family (`TC0Witnessable`). -/
theorem vtc0_sigmaB1_witnessing_in_tc0 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VTC0Proof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      TC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  let r := extractSOWitness π
  let w := r.1.1
  obtain ⟨dW, _, kW, hW⟩ := tc0CompileSOWit_spec w.1
  refine ⟨fun x => w.1.eval (fun _ => 0) (singleStr x), ⟨fun x => ?_, dW, 1, kW + 1,
    fun n i =>
      let gs0 := (List.range n).map TC0GateOp.input
      let senv0 : Nat → List Nat := fun U => if U = 0 then List.range n else []
      let res := tc0CompileSOWit (fun _ => 0) senv0 gs0 w.1
      { varCount := n, gates := res.1, output := res.2.getD i 0 },
    fun n i hi => ?_⟩, fun x => ?_⟩
  · rw [SOWit.eval_length, w.2]; dsimp only [NumTerm.eval]; rw [singleStr_len]
  · let gs0 := (List.range n).map TC0GateOp.input
    let senv0 : Nat → List Nat := fun U => if U = 0 then List.range n else []
    have hInv0 : TC0Inv n 0 gs0 := by
      refine ⟨fun ⟨j, hj⟩ => ?_, fun j hj => ?_, fun g hg => ?_⟩
      · have hjn : j < n := by simp [gs0] at hj; exact hj
        simp [gs0, TC0GateOp.valid, hjn]
      · have hjn : j < n := by simp [gs0] at hj; exact hj
        rw [tc0Depths_inputs_len n, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [hjn]
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial
    have hEnv0 : TC0EnvOk n 0 gs0 senv0 singleStr := by
      refine ⟨fun U u hu => ?_, fun x hx U => ?_⟩
      · dsimp only [senv0] at hu
        split_ifs at hu with hU
        · have hun : u < n := List.mem_range.mp hu
          exact ⟨by simp [gs0, hun], hInv0.2.1 u (by simp [gs0, hun])⟩
        · cases hu
      · dsimp only [senv0, singleStr]
        split_ifs with hU
        · rw [tc0EvalGates_inputs_len x n]
          apply List.ext_getElem (by simp [hx])
          intro j hj1 hj2
          have hjn : j < n := by simp at hj1; exact hj1
          simp only [List.getElem_map, List.getElem_range]
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_map, List.getElem?_range hjn, Option.map_some, Option.getD_some]
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_eq_getElem hj2, Option.getD_some]
        · rfl
    have hS0 : ∀ U, (senv0 U).length ≤ n + 2 := fun U => by
      dsimp only [senv0]; split_ifs <;> simp
    obtain ⟨_, hInvR, hlenR, _, hwR, hszR, hevR⟩ :=
      hW n (n + 2) 0 0 (by omega) (Nat.le_refl 0) (fun _ => 0) senv0 gs0 singleStr
        (fun _ => Nat.zero_le _) hS0 hInv0 hEnv0
    set res := tc0CompileSOWit (fun _ => 0) senv0 gs0 w.1
    have hlen_eq : res.2.length = lenTerm.evalLen (fun _ => 0) (singleLen n) := by
      rw [hlenR, w.2]
      have hfun : (fun U => (senv0 U).length) = singleLen n := by
        funext U; dsimp only [senv0, singleLen]; split_ifs <;> simp
      rw [hfun]
    have hi_res : i < res.2.length := by dsimp only at hi; omega
    have hmem : res.2.getD i 0 ∈ res.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_res, Option.getD_some]
      exact List.getElem_mem _
    have hmax0 : max 0 (0 + dW) = dW := by omega
    rw [hmax0] at hInvR
    refine ⟨⟨(hwR _ hmem).1, hInvR.1⟩, rfl, tc0Inv_depth_le hInvR _, ?_, ?_, fun x hx => ?_⟩
    · rw [Nat.one_mul, Nat.pow_succ, Nat.mul_comm]
      have hgs0 : gs0.length = n := by simp [gs0]
      have h2 : gs0.length + (n + 2) ^ kW ≤ (n + 2) * (n + 2) ^ kW := by
        cases kW with
        | zero => simp [hgs0]
        | succ k =>
            have hle : n ≤ (n + 2) ^ (k + 1) :=
              Nat.le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero k) (n + 2))
            have h2m : 2 * (n + 2) ^ (k + 1) ≤ (n + 2) * (n + 2) ^ (k + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
      exact Nat.le_trans hszR h2
    · rw [Nat.one_mul]
      exact Nat.le_trans (tc0Inv_maxAbsWeight_le hInvR _) (Nat.pow_pos (by omega))
    · dsimp only [TC0Circuit.eval]
      have hbit : OracleCircuit.lookup (res.2.map (OracleCircuit.lookup (tc0EvalGates x res.1 []))) i =
          OracleCircuit.lookup (tc0EvalGates x res.1 []) (res.2.getD i 0) := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_map, List.getElem?_eq_getElem hi_res, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_res, Option.getD_some]; rfl
      rw [← hbit, hevR x hx]
  · rcases r.2 (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h) with h1 | h2
    · exact h1
    · exact False.elim h2

end PNP.SecondOrderBoundedArith
