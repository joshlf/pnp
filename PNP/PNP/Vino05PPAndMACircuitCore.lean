/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.PolyTimeTransducerBridge

/-!
# Vinodchandran (2005) Core: Boolean Circuits, `PP`, `MA`, and Unconditional `MA ⊆ PP`

This module lays the concrete computational and circuit-theoretic foundation for
N. V. Vinodchandran, *"A note on the circuit complexity of `PP`"*,
*Theoretical Computer Science* **347**(1–2):415–418 (November 2005,
`doi:10.1016/j.tcs.2005.07.032`).

## Contents

1. **Concrete Polynomial-Time Combinators & Binary Arithmetic (`Section 1`):**
   - Syntactic polynomial expressions `PolyExpr` with `CorePolyTimeFn` unary-budget builders.
   - General prefix-bounded fold and iteration combinators (`core_foldl_prefix_bounded`,
     `core_natRepeat_bounded`) grounded directly in `CorePolyTimeFn` (provably equivalent to
     clocked `BinaryMachine` polynomial time via `PNP.PolyTimeTransducerBridge`).
   - Exact LSB-first fixed-width binary arithmetic (`natOfWord`, `wordOfNatLen`, `addBits`,
     `ltBits`, `leBits`, `subBits`) certified in `CorePolyTimeFn`.
2. **Concrete Fan-in-2 Boolean Circuits & Shannon Counting (`Section 2`):**
   - Fan-in-2 NAND Boolean circuits `BoolCircuit n` with constant wires `0 = false`, `1 = true`,
     and `n` input wires `2 .. n + 1`, proved functionally complete (`constFalse`, `constTrue`,
     `notGate`, `andGate`, `orGate`, `restrictTail`).
   - Asymptotic fixed-size circuit classes `InSize s L` and non-uniform polynomial-size circuits
     `InPPoly L := ∃ k, InSize (fun n => (n + 2) ^ k) L`.
   - Exact Shannon circuit-counting bound `card_circuits_size_le` proving that the number of
     distinct `m`-variable Boolean functions computable by `BoolCircuit m` of size at most `S` is
     at most `(S + m + 2) ^ (2 * S + 1) < (S + m + 2) ^ (2 * S + 2)`, yielding
     `exists_hard_truth_table`.
   - Fixed-width binary circuit encoding `encCircuit` and certified `CorePolyTimeFn` universal
     circuit evaluator `evalCircuitW`.
3. **Concrete Complexity Classes (`Section 3`):**
   - Deterministic polynomial time `InP` (proved equivalent to `SecondOrderBoundedArith.InBM_P`),
     `InNP` (with `inNP_implies_inBM_NP` for Cook–Levin reductions), `InSigma2`, `InSigma3`,
     `InSigma4`, `InPP` (strict majority `> 2 ^ (r - 1)` out of `2 ^ r`), `InMA` (`≥ 2/3` vs
     `≤ 1/3`), and `InPSharpP` (polynomial-time threshold-counting class).
4. **Flagship Theorem 1 — Unconditional `MA ⊆ PP` (`Section 4`):**
   - Pure-`Nat` moment-generating-function odd-majority amplification (`oddMaj_mgf_nat`,
     `(8/9)^6 < 1/2`), reducing `MA` error below `1 / 2 ^ (w + 2)` in `12 * (w + 2) + 1` trials.
   - Calibrated threshold-shift `PP` verifier using the exact bit predicate
     `!(y.all id && z.headD false)` (accepting `2 ^ (w + r') - 2 ^ (r' - 1)` coins on branch `1`).
   - Unconditional proof of `vino05_ma_subset_pp : ∀ {L}, InMA L → InPP L` and corollary
     `vino05_np_subset_pp : ∀ {L}, InNP L → InPP L`.
-/

set_option autoImplicit false

namespace PNP.Vino05PPAndMACircuitCore

open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord isPairWord
   pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
   fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge

/-- Binary word type `List Bool`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Unary length word consisting of `n` copies of `true`. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- Length of `unaryWord n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n := by
  simp [unaryWord]

/-! ## Section 1: Syntactic Polynomials, `CorePolyTimeFn` Combinators, and Binary Arithmetic -/

/-- Concrete syntactic polynomial expressions over `Nat`. -/
inductive PolyExpr : Type where
  | const : Nat → PolyExpr
  | var : PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr
  deriving DecidableEq, Repr

/-- Evaluates a `PolyExpr` at input length `n`. -/
def PolyExpr.eval : PolyExpr → Nat → Nat
  | .const c, _ => c
  | .var, n => n
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

/-- Exponentiation of a `PolyExpr` by a constant natural exponent. -/
def PolyExpr.pow (p : PolyExpr) : Nat → PolyExpr
  | 0 => .const 1
  | d + 1 => .mul p (p.pow d)

/-- Evaluation law for `PolyExpr.pow`. -/
@[simp] theorem PolyExpr.eval_pow (p : PolyExpr) (d n : Nat) :
    (p.pow d).eval n = (p.eval n) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [PolyExpr.pow, PolyExpr.eval, ih, Nat.pow_succ, Nat.mul_comm]

/-- Standard polynomial bound `c * (n + 1) ^ d`. -/
def PolyExpr.stdBound (c d : Nat) : PolyExpr :=
  PolyExpr.mul (PolyExpr.const c) ((PolyExpr.add PolyExpr.var (PolyExpr.const 1)).pow d)

/-- Evaluation law for `PolyExpr.stdBound`. -/
@[simp] theorem PolyExpr.eval_stdBound (c d n : Nat) :
    (PolyExpr.stdBound c d).eval n = c * (n + 1) ^ d := by
  simp [PolyExpr.stdBound, PolyExpr.eval]

/-- Substitution of `PolyExpr` `q` for `.var` inside `p`. -/
def PolyExpr.comp : PolyExpr → PolyExpr → PolyExpr
  | .const c, _ => .const c
  | .var, q => q
  | .add p₁ p₂, q => .add (p₁.comp q) (p₂.comp q)
  | .mul p₁ p₂, q => .mul (p₁.comp q) (p₂.comp q)

/-- Evaluation law for `PolyExpr.comp`. -/
@[simp] theorem PolyExpr.eval_comp (p q : PolyExpr) (n : Nat) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p with
  | const c => rfl
  | var => rfl
  | add p₁ p₂ ih₁ ih₂ => simp [PolyExpr.comp, PolyExpr.eval, ih₁, ih₂]
  | mul p₁ p₂ ih₁ ih₂ => simp [PolyExpr.comp, PolyExpr.eval, ih₁, ih₂]

/-- Monotonicity of `PolyExpr.eval`. -/
theorem PolyExpr.eval_mono (p : PolyExpr) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p with
  | const _ => exact Nat.le_refl _
  | var => exact h
  | add p₁ p₂ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | mul p₁ p₂ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂

/-- Every `PolyExpr` is dominated by some `c * (n + 1) ^ d`. -/
theorem PolyExpr.exists_stdBound (p : PolyExpr) :
    ∃ c d : Nat, ∀ n : Nat, p.eval n ≤ c * (n + 1) ^ d := by
  induction p with
  | const k =>
      exact ⟨k, 0, fun n => by simp [PolyExpr.eval]⟩
  | var =>
      exact ⟨1, 1, fun n => by simp [PolyExpr.eval]⟩
  | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, d₁, h₁⟩
      rcases ih₂ with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
      have hpos : 1 ≤ n + 1 := Nat.succ_pos _
      have hp₁ := Nat.le_trans (h₁ n)
        (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hpos (le_max_left d₁ d₂)))
      have hp₂ := Nat.le_trans (h₂ n)
        (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hpos (le_max_right d₁ d₂)))
      simpa [PolyExpr.eval, Nat.add_mul] using Nat.add_le_add hp₁ hp₂
  | mul p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, d₁, h₁⟩
      rcases ih₂ with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
      have hmul := Nat.mul_le_mul (h₁ n) (h₂ n)
      calc
        p₁.eval n * p₂.eval n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) := hmul
        _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring

/-- Polynomial output-length bound of any `CorePolyTimeFn`. -/
theorem core_length_bound {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ d := by
  rcases hf with ⟨wf⟩
  refine ⟨wf.coeff, wf.deg, fun x => ?_⟩
  rcases wf.spec x with ⟨rem, hrem⟩
  exact Nat.le_trans (PNP.HeytingRefutationLattice.evalExpr_length_le hrem) (Nat.sub_le _ _)

/-- Converts any `CorePolyTimeFn` output to its unary length encoding `unaryWord (f x).length`. -/
theorem core_toUnaryLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryWord (f x).length) := by
  have h := core_unaryLenMul hf (core_const [true])
  exact h.of_eq fun x => by
    simp only [unaryWord, List.length_singleton, Nat.mul_one]

/-- Every `PolyExpr` has `fun x => unaryWord (p.eval x.length)` in `CorePolyTimeFn`. -/
theorem core_polyExpr_unary (p : PolyExpr) :
    CorePolyTimeFn (fun x : Word => unaryWord (p.eval x.length)) := by
  induction p with
  | const k => exact core_const (unaryWord k)
  | var => exact core_toUnaryLen core_id
  | add p₁ p₂ ih₁ ih₂ =>
      exact (core_append ih₁ ih₂).of_eq fun x => by
        simp only [PolyExpr.eval, unaryWord, List.replicate_add]
  | mul p₁ p₂ ih₁ ih₂ =>
      exact (core_unaryLenMul ih₁ ih₂).of_eq fun x => by
        simp only [PolyExpr.eval, unaryWord, List.length_replicate]

/-- Boolean negation in `CorePolyTimeFn` on singleton Boolean words. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean conjunction in `CorePolyTimeFn` on singleton Boolean words. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean disjunction in `CorePolyTimeFn` on singleton Boolean words. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean exclusive-or in `CorePolyTimeFn` on singleton Boolean words. -/
theorem core_xorBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [xor (p x) (q x)]) :=
  (core_iteBool hp (core_notBool hq) hq).of_eq fun x => by
    cases p x <;> cases q x <;> rfl

/-- Boolean head bit defaulting to `false` on empty words, in `CorePolyTimeFn`. -/
theorem core_headDefFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_iteBool (core_isNil_of hf) (core_const [false]) (core_comp core_headBit hf)).of_eq fun x => by
    cases f x <;> rfl

/-- Prepends a computed Boolean bit onto a `CorePolyTimeFn` word. -/
theorem core_consComputedBit {b : Word → Bool} {f : Word → Word}
    (hb : CorePolyTimeFn (fun x => [b x])) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => b x :: f x) :=
  (core_iteBool hb (core_consBit_of hf true) (core_consBit_of hf false)).of_eq fun x => by
    cases b x <;> rfl

private theorem foldl_take_succ {α β : Type} (f : α → β → α) (init : α)
    (xs : List β) (k : Nat) (hk : k < xs.length) :
    (xs.take (k + 1)).foldl f init = f ((xs.take k).foldl f init) xs[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem drop_eq_getElem_cons {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    xs.drop k = xs[k] :: xs.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk]

/-- Prefix-bounded `List.foldl` combinator in `CorePolyTimeFn`: whenever every intermediate
accumulator after `k ≤ (xsFn u).length` steps has length at most `cB * (u.length + 1) ^ kB`,
the full fold `fun u => (xsFn u).foldl (fun a b => stepFn b a u) (initFn u)` is in
`CorePolyTimeFn`. -/
theorem core_foldl_prefix_bounded {xsFn initFn : Word → Word}
    {stepFn : Bool → Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (cB kB : Nat)
    (hbound : ∀ (u : Word) (k : Nat), k ≤ (xsFn u).length →
      (((xsFn u).take k).foldl (fun a b => stepFn b a u) (initFn u)).length ≤
        cB * (u.length + 1) ^ kB) :
    CorePolyTimeFn (fun u => (xsFn u).foldl (fun a b => stepFn b a u) (initFn u)) := by
  rcases core_length_bound hxs with ⟨cX, kX, hX⟩
  let stStep : Bool → Word → Word → Word := fun _ st u =>
    let rem := fstWord st; let acc := sndWord st
    if rem.isEmpty then st
    else pairWord rem.tail (stepFn (rem.headD false) acc u)
  have hstCore : CorePolyTimeFn (fun p =>
      stStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd; have hu := core_snd_of core_snd
    have hrem := core_fst_of hst; have hacc := core_snd_of hst
    have harg := core_pair (core_headDefFalse hrem) (core_pair hacc hu); have hnext := core_comp hstep harg
    have hnext' : CorePolyTimeFn (fun p =>
        stepFn ((fstWord (fstWord (sndWord p))).headD false)
          (sndWord (fstWord (sndWord p))) (sndWord (sndWord p))) :=
      hnext.of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
    exact (core_iteBool (core_isNil_of hrem) hst (core_pair (core_tailW_of hrem) hnext')).of_eq fun p => rfl
  let cTot := 2 * cX + cB + 1; let kTot := max kX kB
  have hloop := core_loopBits_bounded
    (xsFn := xsFn) (initFn := fun u => pairWord (xsFn u) (initFn u))
    (stepFn := stStep) hxs (core_pair hxs hinit) hstCore
    (fun u st => ∃ k : Nat, k ≤ (xsFn u).length ∧
      st = pairWord ((xsFn u).drop k)
        (((xsFn u).take k).foldl (fun a b => stepFn b a u) (initFn u)))
    cTot kTot
    (fun u => ⟨0, Nat.zero_le _, by simp⟩)
    (fun u _ st ⟨k, hk, hst⟩ => by
      have hpos : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : (xsFn u).length ≤ cX * (u.length + 1) ^ kTot :=
        Nat.le_trans (hX u) (Nat.mul_le_mul_left cX (Nat.pow_le_pow_right hpos (le_max_left _ _)))
      have h2 : (((xsFn u).take k).foldl (fun a b => stepFn b a u) (initFn u)).length ≤
          cB * (u.length + 1) ^ kTot :=
        Nat.le_trans (hbound u k hk)
          (Nat.mul_le_mul_left cB (Nat.pow_le_pow_right hpos (le_max_right _ _)))
      have hlen : st.length ≤ cTot * (u.length + 1) ^ kTot := by
        rw [hst, pairWord_length, List.length_drop]
        have hdrop : (xsFn u).length - k ≤ (xsFn u).length := Nat.sub_le _ _
        have h1pow : 1 ≤ (u.length + 1) ^ kTot := Nat.one_le_pow _ _ hpos; dsimp only [cTot]; nlinarith
      refine ⟨hlen, ?_⟩
      by_cases hlt : k < (xsFn u).length
      · refine ⟨k + 1, hlt, ?_⟩
        rw [hst]; simp only [stStep, fstWord_pairWord, sndWord_pairWord]; rw [drop_eq_getElem_cons (xsFn u) k hlt]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.headD_cons, foldl_take_succ _ _ (xsFn u) k hlt]
      · have hkeq : k = (xsFn u).length := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
        refine ⟨k, hk, ?_⟩
        rw [hst]
        simp only [stStep, fstWord_pairWord, hkeq, List.drop_length, List.isEmpty_nil, ↓reduceIte])
  have hsnd := core_snd_of hloop
  refine hsnd.of_eq fun u => ?_
  have hiter : ∀ (m : Nat) (bs : Word), bs.length = m → ∀ (k : Nat), k + m ≤ (xsFn u).length →
      bs.foldl (fun a b => stStep b a u)
        (pairWord ((xsFn u).drop k)
          (((xsFn u).take k).foldl (fun a b => stepFn b a u) (initFn u))) =
      pairWord ((xsFn u).drop (k + m))
        (((xsFn u).take (k + m)).foldl (fun a b => stepFn b a u) (initFn u)) := by
    intro m
    induction m with
    | zero =>
        intro bs hbs k _
        cases bs with
        | nil => simp
        | cons _ _ => simp at hbs
    | succ m ih =>
        intro bs hbs k hkm
        cases bs with
        | nil => simp at hbs
        | cons b bs =>
            have hlt : k < (xsFn u).length := by omega
            simp only [List.foldl_cons, stStep, fstWord_pairWord, sndWord_pairWord]
            rw [drop_eq_getElem_cons (xsFn u) k hlt]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [← foldl_take_succ (fun a b => stepFn b a u) (initFn u) (xsFn u) k hlt]
            have := ih bs (Nat.succ.inj hbs) (k + 1) (by omega)
            rw [Nat.add_assoc, Nat.add_comm 1 m] at this
            exact this
  have hfinal := hiter (xsFn u).length (xsFn u) rfl 0 (by omega)
  simp only [Nat.zero_add, List.drop_zero, List.take_zero, List.foldl_nil, List.take_length] at hfinal
  rw [hfinal, sndWord_pairWord]

/-- Helper lemma shifting one step of `Nat.repeat` to the left. -/
theorem natRepeat_succ_left {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (natRepeat_succ_left f n x)

/-- Bounded `Nat.repeat` combinator in `CorePolyTimeFn`: repeating `fun a => stepFn a u` for
`(fuelFn u).length` steps from `initFn u` is in `CorePolyTimeFn` whenever every iterate
`k ≤ (fuelFn u).length` has length at most `cB * (u.length + 1) ^ kB`. -/
theorem core_natRepeat_bounded {fuelFn initFn : Word → Word} {stepFn : Word → Word → Word}
    (hfuel : CorePolyTimeFn fuelFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (sndWord p)))
    (cB kB : Nat)
    (hbound : ∀ (u : Word) (k : Nat), k ≤ (fuelFn u).length →
      (Nat.repeat (fun a => stepFn a u) k (initFn u)).length ≤ cB * (u.length + 1) ^ kB) :
    CorePolyTimeFn (fun u => Nat.repeat (fun a => stepFn a u) (fuelFn u).length (initFn u)) := by
  have hfold_eq : ∀ (u : Word) (bs : Word) (a : Word),
      bs.foldl (fun acc _ => stepFn acc u) a = Nat.repeat (fun acc => stepFn acc u) bs.length a := by
    intro u bs
    induction bs with
    | nil => intro a; rfl
    | cons _ bs ih =>
        intro a; simp only [List.foldl_cons, List.length_cons, natRepeat_succ_left]; exact ih (stepFn a u)
  have hstep' : CorePolyTimeFn (fun p => stepFn (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp hstep core_snd).of_eq fun _ => rfl
  have h := core_foldl_prefix_bounded (xsFn := fuelFn) (initFn := initFn)
    (stepFn := fun _ a u => stepFn a u) hfuel hinit hstep' cB kB
    (fun u k hk => by
      rw [hfold_eq, List.length_take, Nat.min_eq_left hk]
      exact hbound u k hk)
  exact h.of_eq fun u => hfold_eq u (fuelFn u) (initFn u)

/-- Reversing a word is in `CorePolyTimeFn`. -/
theorem core_revWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) := by
  rcases core_length_bound hf with ⟨cB, kB, hB⟩
  have hstep : CorePolyTimeFn (fun p =>
      ((fstWord p).headD false) :: fstWord (sndWord p)) :=
    core_consComputedBit (core_headDefFalse core_fst) (core_fst_of core_snd)
  have hfold := core_foldl_prefix_bounded
    (xsFn := f) (initFn := fun _ => [])
    (stepFn := fun b acc _ => b :: acc)
    hf (core_const []) hstep cB kB
    (fun u k hk => by
      have hlen : ∀ (xs acc : Word), (xs.foldl (fun a b => b :: a) acc).length = xs.length + acc.length := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons _ xs ih => intro acc; simp only [List.foldl_cons, List.length_cons, ih]; omega
      rw [hlen, List.length_take, Nat.min_eq_left hk, List.length_nil, Nat.add_zero]
      exact Nat.le_trans hk (hB u))
  refine hfold.of_eq fun u => ?_
  have hrev : ∀ (xs acc : Word), xs.foldl (fun a b => b :: a) acc = xs.reverseAux acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons b xs ih => intro acc; exact ih (b :: acc)
  exact hrev (f u) []

/-- Dropping `(nFn x).length` leading bits from `wFn x` is in `CorePolyTimeFn`. -/
theorem core_dropLen {wFn nFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun x => (wFn x).drop (nFn x).length) := by
  rcases core_length_bound hw with ⟨cB, kB, hB⟩
  have hrep : ∀ (k : Nat) (w : Word), Nat.repeat List.tail k w = w.drop k := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
        intro w; rw [natRepeat_succ_left, ih]
        cases w <;> simp
  have h := core_natRepeat_bounded (fuelFn := nFn) (initFn := wFn)
    (stepFn := fun a _ => a.tail) hn hw (core_tailW_of core_fst) cB kB
    (fun u k _ => by
      rw [hrep, List.length_drop]
      exact Nat.le_trans (Nat.sub_le _ _) (hB u))
  exact h.of_eq fun x => hrep (nFn x).length (wFn x)

/-- Taking `(nFn x).length` leading bits from `wFn x` is in `CorePolyTimeFn`. -/
theorem core_takeLen {wFn nFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun x => (wFn x).take (nFn x).length) := by
  rcases core_length_bound hw with ⟨cB, kB, hB⟩
  let step : Word → Word → Word := fun st _ =>
    let rem := fstWord st; let acc := sndWord st
    if rem.isEmpty then st else pairWord rem.tail (rem.headD false :: acc)
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) := by
    have hst := core_fst; have hrem := core_fst_of hst
    have hacc := core_snd_of hst; have hcons := core_consComputedBit (core_headDefFalse hrem) hacc
    exact (core_iteBool (core_isNil_of hrem) hst (core_pair (core_tailW_of hrem) hcons)).of_eq fun _ => rfl
  have hrep : ∀ (k : Nat) (rem acc : Word),
      Nat.repeat (fun st => step st []) k (pairWord rem acc) =
        pairWord (rem.drop k) ((rem.take k).reverseAux acc) := by
    intro k
    induction k with
    | zero => intro rem acc; rfl
    | succ k ih =>
        intro rem acc; rw [natRepeat_succ_left]
        cases rem with
        | nil =>
            have hstep0 : step (pairWord [] acc) [] = pairWord [] acc := by simp [step, fstWord_pairWord]
            rw [hstep0]
            simpa using ih [] acc
        | cons b rem =>
            have hstep1 : step (pairWord (b :: rem) acc) [] = pairWord rem (b :: acc) := by
              simp [step, fstWord_pairWord, sndWord_pairWord]
            rw [hstep1]
            simpa [List.take_succ_cons, List.drop_succ_cons, List.reverseAux_cons] using
              ih rem (b :: acc)
  have hrep_u : ∀ (u : Word) (k : Nat) (rem acc : Word),
      Nat.repeat (fun st => step st u) k (pairWord rem acc) =
        pairWord (rem.drop k) ((rem.take k).reverseAux acc) := by
    intro u k rem acc
    have hfun : (fun st => step st u) = (fun st => step st []) := rfl
    rw [hfun]; exact hrep k rem acc
  have hloop := core_natRepeat_bounded (fuelFn := nFn)
    (initFn := fun u => pairWord (wFn u) [])
    (stepFn := step) hn (core_pair hw (core_const [])) hstep (3 * cB + 1) kB
    (fun u k _ => by
      rw [hrep_u u, pairWord_length, List.length_drop]
      have hrevLen : (((wFn u).take k).reverseAux []).length = ((wFn u).take k).length := by simp
      rw [hrevLen, List.length_take]
      have h1 : (wFn u).length - k ≤ cB * (u.length + 1) ^ kB :=
        Nat.le_trans (Nat.sub_le _ _) (hB u)
      have h2 : min k (wFn u).length ≤ cB * (u.length + 1) ^ kB :=
        Nat.le_trans (Nat.min_le_right _ _) (hB u)
      have hpos : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)
  have hrev := core_revWord (core_snd_of hloop)
  exact hrev.of_eq fun x => by
    rw [hrep_u x, sndWord_pairWord]; simp

/-- Chunk slicing `(w.drop (j * r)).take r`. -/
def sliceChunk (w : Word) (r j : Nat) : Word :=
  (w.drop (j * r)).take r

/-- Length of `sliceChunk w r j` when `(j + 1) * r ≤ w.length`. -/
theorem sliceChunk_length {w : Word} {r j : Nat} (h : (j + 1) * r ≤ w.length) :
    (sliceChunk w r j).length = r := by
  simp only [sliceChunk, List.length_take, List.length_drop]
  have : j * r + r ≤ w.length := by simpa [Nat.add_mul, Nat.one_mul] using h
  omega

/-- Chunk slicing is in `CorePolyTimeFn`. -/
theorem core_sliceChunk {wFn rFn jFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hr : CorePolyTimeFn rFn) (hj : CorePolyTimeFn jFn) :
    CorePolyTimeFn (fun x => sliceChunk (wFn x) (rFn x).length (jFn x).length) := by
  have hdrop := core_dropLen hw (core_unaryLenMul hj hr); have htake := core_takeLen hdrop hr
  exact htake.of_eq fun x => by
    simp only [sliceChunk, List.length_replicate]

/-- Testing whether every bit of a word is `true` is in `CorePolyTimeFn`. -/
theorem core_allTrue {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).all id]) := by
  have hstep : CorePolyTimeFn (fun p =>
      [(fstWord p).headD false && (fstWord (sndWord p)).headD false]) :=
    core_andBool (core_headDefFalse core_fst) (core_headDefFalse (core_fst_of core_snd))
  have hfold := core_foldl_prefix_bounded (xsFn := f) (initFn := fun _ => [true])
    (stepFn := fun b acc _ => [b && acc.headD false]) hf (core_const [true]) hstep 1 0
    (fun u k _ => by
      have hlen : ∀ (xs : Word) (b : Bool),
          (xs.foldl (fun acc bit => [bit && acc.headD false]) [b]).length = 1 := by
        intro xs
        induction xs with
        | nil => intro b; rfl
        | cons bit xs ih => intro b; exact ih (bit && b)
      rw [hlen]; norm_num)
  refine hfold.of_eq fun x => ?_
  have hall : ∀ (xs : Word) (b : Bool),
      xs.foldl (fun acc bit => [bit && acc.headD false]) [b] = [b && xs.all id] := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons bit xs ih =>
        intro b; simp only [List.foldl_cons, List.headD_cons, ih, List.all_cons, id_eq]
        cases b <;> cases bit <;> simp
  simpa using hall (f x) true

/-- Indexing bit `i` of a word (defaulting to `false`) is in `CorePolyTimeFn`. -/
theorem core_getBit {wFn iFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun x => [(wFn x).getD (iFn x).length false]) := by
  have h := core_headDefFalse (core_dropLen hw hi)
  exact h.of_eq fun x => by
    have hhd : ∀ (w : Word) (k : Nat), (w.drop k).headD false = w.getD k false := by
      intro w
      induction w with
      | nil => intro k; simp
      | cons b bs ih =>
          intro k
          cases k with
          | zero => rfl
          | succ k => exact ih k
    rw [hhd]

/-- Replicating `false` to the length of a `CorePolyTimeFn` output is in `CorePolyTimeFn`. -/
theorem core_replicateFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length false) := by
  rcases core_length_bound hf with ⟨cB, kB, hB⟩
  have hstep : CorePolyTimeFn (fun p => false :: fstWord (sndWord p)) :=
    core_consBit_of (core_fst_of core_snd) false
  have h := core_foldl_prefix_bounded (xsFn := f) (initFn := fun _ => [])
    (stepFn := fun _ acc _ => false :: acc) hf (core_const []) hstep cB kB
    (fun u k hk => by
      have hlen : ∀ (xs acc : Word), (xs.foldl (fun a _ => false :: a) acc).length = xs.length + acc.length := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons _ xs ih => intro acc; simp only [List.foldl_cons, List.length_cons, ih]; omega
      rw [hlen, List.length_take, Nat.min_eq_left hk, List.length_nil, Nat.add_zero]
      exact Nat.le_trans hk (hB u))
  refine h.of_eq fun x => ?_
  have hrep : ∀ (xs : Word) (n : Nat),
      xs.foldl (fun a _ => false :: a) (List.replicate n false) =
        List.replicate (xs.length + n) false := by
    intro xs
    induction xs with
    | nil => intro n; simp
    | cons _ xs ih =>
        intro n; simp only [List.foldl_cons, List.length_cons]
        have := ih (n + 1)
        simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1 n] using this
  have hrep0 := hrep (f x) 0
  simpa only [List.replicate_zero, Nat.add_zero] using hrep0

/-- Right-padding (or truncating) a word with `false` bits to exact length `B`. -/
def padWord (B : Nat) (w : Word) : Word :=
  (w ++ List.replicate B false).take B

/-- Length of `padWord B w` is always `B`. -/
@[simp] theorem padWord_length (B : Nat) (w : Word) : (padWord B w).length = B := by
  simp [padWord]

/-- `padWord` is in `CorePolyTimeFn`. -/
theorem core_padWord {bFn wFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun x => padWord (bFn x).length (wFn x)) :=
  core_takeLen (core_append hw (core_replicateFalse hb)) hb

/-! ### LSB-First Binary Natural Numbers and Finite-Coin Bijections -/

/-- LSB-first natural value of a binary word. -/
def natOfWord : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfWord bs

/-- Strict upper bound `natOfWord w < 2 ^ w.length`. -/
theorem natOfWord_lt (w : Word) : natOfWord w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
      simp only [natOfWord, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Concatenation formula for `natOfWord`. -/
theorem natOfWord_append (w₁ w₂ : Word) :
    natOfWord (w₁ ++ w₂) = natOfWord w₁ + 2 ^ w₁.length * natOfWord w₂ := by
  induction w₁ with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      simp only [List.cons_append, natOfWord, List.length_cons, ih, Nat.pow_succ]; ring

/-- Padding with trailing `false` bits preserves `natOfWord`. -/
theorem natOfWord_replicate_false (k : Nat) :
    natOfWord (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, natOfWord, ih]

/-- `natOfWord` of `padWord B w` equals `natOfWord w % 2 ^ B`. -/
theorem natOfWord_take (w : Word) (B : Nat) :
    natOfWord (w.take B) = natOfWord w % 2 ^ B := by
  induction w generalizing B with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      cases B with
      | zero => simp [natOfWord, Nat.mod_one]
      | succ B =>
          simp only [List.take_succ_cons, natOfWord, ih, Nat.pow_succ]
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              rw [Nat.mul_comm (2 ^ B) 2, Nat.mul_mod_mul_left]
          | true =>
              simp only [↓reduceIte]
              have hlt : 1 + 2 * (natOfWord bs % 2 ^ B) < 2 ^ B * 2 := by
                have := Nat.mod_lt (natOfWord bs) (Nat.two_pow_pos B)
                omega
              have hdiv : 1 + 2 * natOfWord bs =
                  (1 + 2 * (natOfWord bs % 2 ^ B)) + (2 ^ B * 2) * (natOfWord bs / 2 ^ B) := by
                have hd := Nat.div_add_mod (natOfWord bs) (2 ^ B); linarith
              rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- `natOfWord (padWord B w) = natOfWord w % 2 ^ B`. -/
@[simp] theorem natOfWord_padWord (B : Nat) (w : Word) :
    natOfWord (padWord B w) = natOfWord w % 2 ^ B := by
  simp only [padWord, natOfWord_take, natOfWord_append, natOfWord_replicate_false, Nat.mul_zero, Nat.add_zero]

/-- `natOfWord (padWord B w) = natOfWord w` when `w.length ≤ B`. -/
theorem natOfWord_padWord_eq {B : Nat} {w : Word} (h : w.length ≤ B) :
    natOfWord (padWord B w) = natOfWord w := by
  rw [natOfWord_padWord]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (natOfWord_lt w) (Nat.pow_le_pow_right (by omega) h))

/-- Canonical `b`-bit LSB-first binary representation of `n % 2 ^ b`. -/
def wordOfNatLen : Nat → Nat → Word
  | 0, _ => []
  | b + 1, n => (n % 2 = 1) :: wordOfNatLen b (n / 2)

/-- Length of `wordOfNatLen b n`. -/
@[simp] theorem wordOfNatLen_length (b n : Nat) : (wordOfNatLen b n).length = b := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih => simp [wordOfNatLen, ih]

/-- `natOfWord` inverts `wordOfNatLen b` modulo `2 ^ b`. -/
@[simp] theorem natOfWord_wordOfNatLen (b n : Nat) :
    natOfWord (wordOfNatLen b n) = n % 2 ^ b := by
  induction b generalizing n with
  | zero => simp [wordOfNatLen, natOfWord, Nat.mod_one]
  | succ b ih =>
      simp only [wordOfNatLen, natOfWord, ih, Nat.pow_succ]
      have h1 : n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
      have h2 : n / 2 = (n / 2) % 2 ^ b + 2 ^ b * ((n / 2) / 2 ^ b) :=
        (Nat.mod_add_div (n / 2) (2 ^ b)).symm
      have hlt : n % 2 + 2 * ((n / 2) % 2 ^ b) < 2 ^ b * 2 := by
        have ha : n % 2 < 2 := Nat.mod_lt n (by omega)
        have hb : (n / 2) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b); omega
      have hdec : (if decide (n % 2 = 1) = true then 1 else 0) = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1'
        · simp [h0]
        · simp [h1']
      rw [hdec]
      have hsplit : n = (n % 2 + 2 * ((n / 2) % 2 ^ b)) + (2 ^ b * 2) * ((n / 2) / 2 ^ b) := by linarith
      conv_rhs => rw [hsplit]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- `wordOfNatLen` recovers any word from its length and `natOfWord`. -/
theorem wordOfNatLen_natOfWord (w : Word) :
    wordOfNatLen w.length (natOfWord w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, natOfWord, wordOfNatLen]
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right,
            Nat.mul_div_right _ (by omega : 0 < 2), ih]
          rfl
      | true =>
          simp only [↓reduceIte]
          have hmod : (1 + 2 * natOfWord bs) % 2 = 1 := by omega
          have hdiv : (1 + 2 * natOfWord bs) / 2 = natOfWord bs := by omega
          simp [hmod, hdiv, ih]

/-- Canonical `r`-bit word associated to `i : Fin (2 ^ r)`. -/
def wordOfFin (r : Nat) (i : Fin (2 ^ r)) : Word :=
  wordOfNatLen r i.val

/-- Length of `wordOfFin r i`. -/
@[simp] theorem wordOfFin_length (r : Nat) (i : Fin (2 ^ r)) :
    (wordOfFin r i).length = r := wordOfNatLen_length r i.val

/-- `natOfWord (wordOfFin r i) = i.val`. -/
@[simp] theorem natOfWord_wordOfFin (r : Nat) (i : Fin (2 ^ r)) :
    natOfWord (wordOfFin r i) = i.val := by
  simp [wordOfFin, Nat.mod_eq_of_lt i.isLt]

/-- Canonical `Fin (2 ^ r)` index of an `r`-bit word. -/
def finOfWord (r : Nat) (w : Word) (hw : w.length = r) : Fin (2 ^ r) :=
  ⟨natOfWord w, hw ▸ natOfWord_lt w⟩

/-- `wordOfFin` is left-inverse to `finOfWord`. -/
@[simp] theorem wordOfFin_finOfWord (r : Nat) (w : Word) (hw : w.length = r) :
    wordOfFin r (finOfWord r w hw) = w := by
  simp only [wordOfFin, finOfWord]; rw [← hw]; exact wordOfNatLen_natOfWord w

/-- `finOfWord` is left-inverse to `wordOfFin`. -/
@[simp] theorem finOfWord_wordOfFin (r : Nat) (i : Fin (2 ^ r)) :
    finOfWord r (wordOfFin r i) (wordOfFin_length r i) = i := by
  ext
  simp [finOfWord]

/-- Injectivity of `wordOfFin r`. -/
theorem wordOfFin_injective (r : Nat) : Function.Injective (wordOfFin r) := by
  intro i j h
  have := congrArg natOfWord h
  simp only [natOfWord_wordOfFin] at this
  exact Fin.ext this

/-- Surjectivity of `wordOfFin r` onto length-`r` words. -/
theorem wordOfFin_surjective (r : Nat) (w : Word) (hw : w.length = r) :
    ∃ i : Fin (2 ^ r), wordOfFin r i = w :=
  ⟨finOfWord r w hw, wordOfFin_finOfWord r w hw⟩

/-- Product-space join bijection `Fin (2 ^ r₁) × Fin (2 ^ r₂) → Fin (2 ^ (r₁ + r₂))`. -/
def joinFin (r₁ r₂ : Nat) (p : Fin (2 ^ r₁) × Fin (2 ^ r₂)) : Fin (2 ^ (r₁ + r₂)) :=
  ⟨p.1.val + 2 ^ r₁ * p.2.val, by
    rw [Nat.pow_add]; have h1 := p.1.isLt; have h2 : p.2.val + 1 ≤ 2 ^ r₂ := p.2.isLt
    have hmul : 2 ^ r₁ * (p.2.val + 1) ≤ 2 ^ r₁ * 2 ^ r₂ := Nat.mul_le_mul_left _ h2
    linarith⟩

/-- Product-space split bijection `Fin (2 ^ (r₁ + r₂)) → Fin (2 ^ r₁) × Fin (2 ^ r₂)`. -/
def splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) : Fin (2 ^ r₁) × Fin (2 ^ r₂) :=
  (⟨i.val % 2 ^ r₁, Nat.mod_lt _ (Nat.two_pow_pos r₁)⟩,
   ⟨i.val / 2 ^ r₁, by
      have hi : i.val < 2 ^ r₁ * 2 ^ r₂ := by simpa [Nat.pow_add] using i.isLt
      exact Nat.div_lt_of_lt_mul hi⟩)

/-- Concatenation compatibility of `wordOfFin` with `joinFin`. -/
theorem wordOfFin_joinFin (r₁ r₂ : Nat) (i₁ : Fin (2 ^ r₁)) (i₂ : Fin (2 ^ r₂)) :
    wordOfFin (r₁ + r₂) (joinFin r₁ r₂ (i₁, i₂)) = wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂ := by
  have hlen : (wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂).length = r₁ + r₂ := by simp
  have hnat : natOfWord (wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂) = (joinFin r₁ r₂ (i₁, i₂)).val := by
    simp [natOfWord_append, joinFin]
  have hrec := wordOfNatLen_natOfWord (wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂)
  rw [hlen, hnat] at hrec
  exact hrec

/-- Bijection `Fin (2 ^ (r₁ + r₂)) ≃ Fin (2 ^ r₁) × Fin (2 ^ r₂)` corresponding to concatenation. -/
def concatFinEquiv (r₁ r₂ : Nat) : Fin (2 ^ (r₁ + r₂)) ≃ Fin (2 ^ r₁) × Fin (2 ^ r₂) where
  toFun := splitFin r₁ r₂
  invFun := joinFin r₁ r₂
  left_inv i := by
    ext
    exact Nat.mod_add_div i.val (2 ^ r₁)
  right_inv p := by
    ext
    · simp only [splitFin, joinFin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · simp only [splitFin, joinFin]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos r₁), Nat.div_eq_of_lt p.1.isLt, Nat.zero_add]

/-- Cast invariance of `wordOfFin` across equal bit-widths. -/
theorem wordOfFin_cast {a b : Nat} (h : a = b) (i : Fin (2 ^ a)) :
    wordOfFin b (Equiv.cast (by rw [h]) i) = wordOfFin a i := by
  subst h; rfl

/-- Splitting `wordOfFin (r₁ + r₂) i` along `splitFin`. -/
theorem wordOfFin_splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) :
    wordOfFin (r₁ + r₂) i =
      wordOfFin r₁ (splitFin r₁ r₂ i).1 ++ wordOfFin r₂ (splitFin r₁ r₂ i).2 := by
  have h := wordOfFin_joinFin r₁ r₂ (splitFin r₁ r₂ i).1 (splitFin r₁ r₂ i).2
  have hj : joinFin r₁ r₂ (splitFin r₁ r₂ i) = i := (concatFinEquiv r₁ r₂).left_inv i
  rwa [hj] at h

/-- Concatenation of `t` words. -/
def concatWords : ∀ (t : Nat), (Fin t → Word) → Word
  | 0, _ => []
  | t + 1, f => f 0 ++ concatWords t (fun j => f j.succ)

/-- Length of `concatWords t f` when every chunk has length `r`. -/
theorem concatWords_length : ∀ (t r : Nat) (f : Fin t → Word),
    (∀ j, (f j).length = r) → (concatWords t f).length = t * r
  | 0, _, _, _ => by simp [concatWords]
  | t + 1, r, f, hf => by
      simp only [concatWords, List.length_append, hf 0,
        concatWords_length t r (fun j => f j.succ) (fun j => hf j.succ)]
      ring

/-- Extracting chunk `j` from `concatWords t f`. -/
theorem sliceChunk_concatWords : ∀ (t r : Nat) (f : Fin t → Word),
    (∀ j, (f j).length = r) → ∀ j : Fin t, sliceChunk (concatWords t f) r j.val = f j
  | 0, _, _, _, j => Fin.elim0 j
  | t + 1, r, f, hf, j => by
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [sliceChunk, concatWords, hf 0]
      · simp only [Fin.val_succ, sliceChunk, concatWords]
        have hmul : (j'.val + 1) * r = r + j'.val * r := by ring
        rw [hmul, ← hf 0, ← List.drop_drop, List.drop_left, hf 0]
        exact sliceChunk_concatWords t r (fun i => f i.succ) (fun i => hf i.succ) j'

/-- Bijection `Fin (2 ^ (t * r)) ≃ (Fin t → Fin (2 ^ r))` for independent `t`-fold trials. -/
def tupleFinEquiv (r : Nat) : ∀ t : Nat, Fin (2 ^ (t * r)) ≃ (Fin t → Fin (2 ^ r))
  | 0 =>
      { toFun := fun _ j => Fin.elim0 j
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun i => by
          have hi : i.val < 1 := by simpa using i.isLt
          exact Fin.ext (by change 0 = i.val; omega)
        right_inv := fun f => funext fun j => Fin.elim0 j }
  | t + 1 =>
      let eCast : Fin (2 ^ ((t + 1) * r)) ≃ Fin (2 ^ (r + t * r)) :=
        Equiv.cast (by congr 1; ring)
      let eSplit := eCast.trans (concatFinEquiv r (t * r))
      let eRec := eSplit.trans (Equiv.prodCongr (Equiv.refl _) (tupleFinEquiv r t))
      eRec.trans
        { toFun := fun p j => Fin.cases p.1 p.2 j
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => funext fun j => Fin.cases rfl (fun _ => rfl) j }

/-- Compatibility of `tupleFinEquiv` with `concatWords` and `wordOfFin`. -/
theorem wordOfFin_tupleFinEquiv_symm (r : Nat) :
    ∀ (t : Nat) (f : Fin t → Fin (2 ^ r)),
      wordOfFin (t * r) ((tupleFinEquiv r t).symm f) =
        concatWords t (fun j => wordOfFin r (f j))
  | 0, f => by simp [wordOfFin, wordOfNatLen, concatWords]
  | t + 1, f => by
      have hrec := wordOfFin_tupleFinEquiv_symm r t (fun j => f j.succ)
      have hcast : ∀ {a b : Nat} (h : a = b) (i : Fin (2 ^ a)),
          wordOfFin b (Equiv.cast (by rw [h]) i) = wordOfFin a i := by
        intro a b h i; subst h; rfl
      change wordOfFin ((t + 1) * r)
          (Equiv.cast (by congr 1; ring)
            (joinFin r (t * r) (f 0, (tupleFinEquiv r t).symm (fun j => f j.succ)))) =
        wordOfFin r (f 0) ++ concatWords t (fun j => wordOfFin r (f j.succ))
      rw [hcast (show r + t * r = (t + 1) * r by ring), wordOfFin_joinFin, hrec]

/-- Slicing chunk `j` of `wordOfFin (t * r) i` recovers the `j`-th coordinate of `tupleFinEquiv`. -/
theorem sliceChunk_wordOfFin_tupleFinEquiv (r t : Nat) (i : Fin (2 ^ (t * r))) (j : Fin t) :
    sliceChunk (wordOfFin (t * r) i) r j.val = wordOfFin r (tupleFinEquiv r t i j) := by
  have h := wordOfFin_tupleFinEquiv_symm r t (tupleFinEquiv r t i)
  rw [Equiv.symm_apply_apply] at h
  rw [h]
  exact sliceChunk_concatWords t r (fun m => wordOfFin r (tupleFinEquiv r t i m))
    (fun m => wordOfFin_length r _) j

/-! ### Exact Fixed-Width Binary Arithmetic in `CorePolyTimeFn` -/

private def addStep (bitA : Bool) (st : Word) : Word :=
  let carry := (fstWord (fstWord st)).headD false; let bRem := sndWord (fstWord st)
  let revOut := sndWord st; let bitB := bRem.headD false
  let sumBit := xor (xor bitA bitB) carry; let carry' := (bitA && bitB) || (carry && xor bitA bitB)
  pairWord (pairWord [carry'] bRem.tail) (sumBit :: revOut)

/-- Fixed-width LSB-first binary addition modulo `2 ^ a.length`. -/
def addBits (a b : Word) : Word :=
  (sndWord (a.foldl (fun st bitA => addStep bitA st) (pairWord (pairWord [false] b) []))).reverse

private theorem foldl_addStep_spec :
    ∀ (a b rev : Word) (c : Bool), a.length = b.length →
      let res := a.foldl (fun st bitA => addStep bitA st) (pairWord (pairWord [c] b) rev)
      ∃ (c' : Bool) (out : Word),
        res = pairWord (pairWord [c'] []) (out.reverseAux rev) ∧
        out.length = a.length ∧
        natOfWord out + 2 ^ a.length * (if c' then 1 else 0) =
          natOfWord a + natOfWord b + (if c then 1 else 0)
  | [], [], rev, c, _ => ⟨c, [], by simp, rfl, by simp [natOfWord]⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | bitA :: a, bitB :: b, rev, c, h => by
      have hab : a.length = b.length := Nat.succ.inj h
      let sumBit := xor (xor bitA bitB) c; let c1 := (bitA && bitB) || (c && xor bitA bitB)
      have h1 : (if sumBit then 1 else 0) + 2 * (if c1 then 1 else 0) =
          (if bitA then 1 else 0) + (if bitB then 1 else 0) + (if c then 1 else 0) := by
        cases bitA <;> cases bitB <;> cases c <;> decide
      have hst : addStep bitA (pairWord (pairWord [c] (bitB :: b)) rev) =
          pairWord (pairWord [c1] b) (sumBit :: rev) := by
        simp [addStep, fstWord_pairWord, sndWord_pairWord, sumBit, c1]
      rcases foldl_addStep_spec a b (sumBit :: rev) c1 hab with ⟨c', out, hres, hlen, hsum⟩
      refine ⟨c', sumBit :: out, ?_, ?_, ?_⟩
      · simpa [List.foldl_cons, hst, List.reverseAux_cons] using hres
      · simp [hlen]
      · simp only [natOfWord, List.length_cons, Nat.pow_succ]
        linarith

/-- Length of `addBits a b` equals `a.length` when `a.length = b.length`. -/
theorem addBits_length {a b : Word} (h : a.length = b.length) :
    (addBits a b).length = a.length := by
  rcases foldl_addStep_spec a b [] false h with ⟨_, out, hres, hlen, _⟩
  simp only [addBits, hres, sndWord_pairWord]
  simpa [List.reverseAux_eq_append] using hlen

/-- Exact specification of `addBits`: `natOfWord (addBits a b) = (natOfWord a + natOfWord b) % 2 ^ a.length`. -/
theorem natOfWord_addBits {a b : Word} (h : a.length = b.length) :
    natOfWord (addBits a b) = (natOfWord a + natOfWord b) % 2 ^ a.length := by
  rcases foldl_addStep_spec a b [] false h with ⟨c', out, hres, hlen, hsum⟩
  have hout : addBits a b = out := by
    simp only [addBits, hres, sndWord_pairWord]; simp
  rw [hout]; have hlt : natOfWord out < 2 ^ a.length := hlen ▸ natOfWord_lt out
  have hsum' : natOfWord a + natOfWord b = natOfWord out + 2 ^ a.length * (if c' then 1 else 0) := by
    simpa using hsum.symm
  rw [hsum', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- `addBits` is in `CorePolyTimeFn`. -/
theorem core_addBits {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => addBits (fa x) (fb x)) := by
  rcases core_length_bound ha with ⟨cA, kA, hA⟩
  rcases core_length_bound hb with ⟨cB, kB, hB⟩
  have hstep : CorePolyTimeFn (fun p =>
      addStep ((fstWord p).headD false) (fstWord (sndWord p))) := by
    have hbitA := core_headDefFalse core_fst; have hst := core_fst_of core_snd
    have hcb := core_fst_of hst; have hcarry := core_headDefFalse (core_fst_of hcb)
    have hbRem := core_snd_of hcb; have hrev := core_snd_of hst
    have hbitB := core_headDefFalse hbRem; have hxorAB := core_xorBool hbitA hbitB
    have hsum := core_xorBool hxorAB hcarry
    have hcarry' := core_orBool (core_andBool hbitA hbitB) (core_andBool hcarry hxorAB)
    exact (core_pair (core_pair hcarry' (core_tailW_of hbRem))
      (core_consComputedBit hsum hrev)).of_eq fun _ => rfl
  have h1 : ∀ (ys : Word) (c : Bool) (bRem rev : Word),
      let res := ys.foldl (fun s b => addStep b s) (pairWord (pairWord [c] bRem) rev)
      ∃ c' b' r', res = pairWord (pairWord [c'] b') r' ∧
        b'.length ≤ bRem.length ∧ r'.length = rev.length + ys.length := by
    intro ys
    induction ys with
    | nil => intro c bRem rev; exact ⟨c, bRem, rev, rfl, Nat.le_refl _, by simp⟩
    | cons bitA ys ih =>
        intro c bRem rev; simp only [List.foldl_cons, addStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        rcases ih _ bRem.tail _ with ⟨c', b', r', hres, hb', hr'⟩
        refine ⟨c', b', r', hres, Nat.le_trans hb' (by cases bRem <;> simp), ?_⟩
        simp [hr']; omega
  have hfold := core_foldl_prefix_bounded
    (xsFn := fa) (initFn := fun u => pairWord (pairWord [false] (fb u)) [])
    (stepFn := fun bitA st _ => addStep bitA st)
    ha (core_pair (core_pair (core_const [false]) hb) (core_const [])) hstep
    (2 * cB + cA + 10) (max kA kB)
    (fun u k hk => by
      rcases h1 ((fa u).take k) false (fb u) [] with ⟨c', b', r', hres, hb', hr'⟩
      rw [hres, pairWord_length, pairWord_length, List.length_singleton, hr',
        List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hk]
      have hpos : 1 ≤ u.length + 1 := Nat.succ_pos _
      have ha' : (fa u).length ≤ cA * (u.length + 1) ^ max kA kB :=
        Nat.le_trans (hA u) (Nat.mul_le_mul_left cA (Nat.pow_le_pow_right hpos (le_max_left _ _)))
      have hb'' : (fb u).length ≤ cB * (u.length + 1) ^ max kA kB :=
        Nat.le_trans (hB u) (Nat.mul_le_mul_left cB (Nat.pow_le_pow_right hpos (le_max_right _ _)))
      have h1p : 1 ≤ (u.length + 1) ^ max kA kB := Nat.one_le_pow _ _ hpos
      nlinarith)
  exact core_revWord (core_snd_of hfold)

private def ltStep (bitA : Bool) (st : Word) : Word :=
  let lt := (fstWord st).headD false; let bRem := sndWord st
  let bitB := bRem.headD false; let lt' := if bitA == bitB then lt else !bitA
  pairWord [lt'] bRem.tail

/-- Fixed-width LSB-first strict inequality `natOfWord a < natOfWord b` (for `a.length = b.length`). -/
def ltBits (a b : Word) : Bool :=
  (fstWord (a.foldl (fun st bitA => ltStep bitA st) (pairWord [false] b))).headD false

private theorem foldl_ltStep_spec :
    ∀ (a b : Word) (lt : Bool), a.length = b.length →
      a.foldl (fun st bitA => ltStep bitA st) (pairWord [lt] b) =
        pairWord [decide (natOfWord a < natOfWord b ∨ (natOfWord a = natOfWord b ∧ lt = true))] []
  | [], [], lt, _ => by cases lt <;> simp [natOfWord]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | bitA :: a, bitB :: b, lt, h => by
      have hab : a.length = b.length := Nat.succ.inj h
      have hst : ltStep bitA (pairWord [lt] (bitB :: b)) =
          pairWord [if bitA == bitB then lt else !bitA] b := by
        simp [ltStep, fstWord_pairWord, sndWord_pairWord]
      rw [List.foldl_cons, hst, foldl_ltStep_spec a b _ hab]
      congr 1; congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, natOfWord]
      cases bitA <;> cases bitB <;> cases lt <;> simp <;> omega

/-- Exact specification of `ltBits`: `ltBits a b = true ↔ natOfWord a < natOfWord b`. -/
theorem ltBits_eq_decide {a b : Word} (h : a.length = b.length) :
    ltBits a b = decide (natOfWord a < natOfWord b) := by
  simp [ltBits, foldl_ltStep_spec a b false h, fstWord_pairWord]

/-- Fixed-width LSB-first non-strict inequality `natOfWord a ≤ natOfWord b`. -/
def leBits (a b : Word) : Bool := !ltBits b a

/-- Exact specification of `leBits`: `leBits a b = true ↔ natOfWord a ≤ natOfWord b`. -/
theorem leBits_eq_decide {a b : Word} (h : a.length = b.length) :
    leBits a b = decide (natOfWord a ≤ natOfWord b) := by
  rw [leBits, ltBits_eq_decide h.symm]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega

/-- `ltBits` is in `CorePolyTimeFn`. -/
theorem core_ltBits {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [ltBits (fa x) (fb x)]) := by
  rcases core_length_bound hb with ⟨cB, kB, hB⟩
  have hstep : CorePolyTimeFn (fun p =>
      ltStep ((fstWord p).headD false) (fstWord (sndWord p))) := by
    have hbitA := core_headDefFalse core_fst; have hst := core_fst_of core_snd
    have hlt := core_headDefFalse (core_fst_of hst); have hbRem := core_snd_of hst
    have hbitB := core_headDefFalse hbRem; have heq := core_notBool (core_xorBool hbitA hbitB)
    have hlt' := core_iteBool heq hlt (core_notBool hbitA)
    exact (core_pair hlt' (core_tailW_of hbRem)).of_eq fun p => by
      simp only [ltStep]
      cases (fstWord p).headD false <;> cases (sndWord (fstWord (sndWord p))).headD false <;> rfl
  have hlen : ∀ (ys : Word) (lt : Bool) (bRem : Word),
      ∃ lt' b', ys.foldl (fun s b => ltStep b s) (pairWord [lt] bRem) = pairWord [lt'] b' ∧
        b'.length ≤ bRem.length := by
    intro ys
    induction ys with
    | nil => intro lt bRem; exact ⟨lt, bRem, rfl, Nat.le_refl _⟩
    | cons bitA ys ih =>
        intro lt bRem; simp only [List.foldl_cons, ltStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        rcases ih _ bRem.tail with ⟨lt', b', hres, hb'⟩
        exact ⟨lt', b', hres, Nat.le_trans hb' (by cases bRem <;> simp)⟩
  have hfold := core_foldl_prefix_bounded
    (xsFn := fa) (initFn := fun u => pairWord [false] (fb u))
    (stepFn := fun bitA st _ => ltStep bitA st)
    ha (core_pair (core_const [false]) hb) hstep (cB + 4) kB
    (fun u k _ => by
      rcases hlen ((fa u).take k) false (fb u) with ⟨lt', b', hres, hb'⟩
      rw [hres, pairWord_length, List.length_singleton]
      have h1p : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have := hB u
      nlinarith)
  exact core_headDefFalse (core_fst_of hfold)

/-- `leBits` is in `CorePolyTimeFn`. -/
theorem core_leBits {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [leBits (fa x) (fb x)]) :=
  core_notBool (core_ltBits hb ha)

private def subStep (bitA : Bool) (st : Word) : Word :=
  let borrow := (fstWord (fstWord st)).headD false; let bRem := sndWord (fstWord st)
  let revOut := sndWord st; let bitB := bRem.headD false
  let diffBit := xor (xor bitA bitB) borrow; let borrow' := (!bitA && bitB) || (borrow && !(xor bitA bitB))
  pairWord (pairWord [borrow'] bRem.tail) (diffBit :: revOut)

/-- Fixed-width LSB-first binary subtraction `natOfWord a - natOfWord b` (when `b ≤ a`). -/
def subBits (a b : Word) : Word :=
  (sndWord (a.foldl (fun st bitA => subStep bitA st) (pairWord (pairWord [false] b) []))).reverse

private theorem foldl_subStep_spec :
    ∀ (a b rev : Word) (br : Bool), a.length = b.length →
      let res := a.foldl (fun st bitA => subStep bitA st) (pairWord (pairWord [br] b) rev)
      ∃ (br' : Bool) (out : Word),
        res = pairWord (pairWord [br'] []) (out.reverseAux rev) ∧
        out.length = a.length ∧
        natOfWord a + 2 ^ a.length * (if br' then 1 else 0) =
          natOfWord out + natOfWord b + (if br then 1 else 0)
  | [], [], rev, br, _ => ⟨br, [], by simp, rfl, by simp [natOfWord]⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | bitA :: a, bitB :: b, rev, br, h => by
      have hab : a.length = b.length := Nat.succ.inj h
      let diffBit := xor (xor bitA bitB) br; let br1 := (!bitA && bitB) || (br && !(xor bitA bitB))
      have h1 : (if bitA then 1 else 0) + 2 * (if br1 then 1 else 0) =
          (if diffBit then 1 else 0) + (if bitB then 1 else 0) + (if br then 1 else 0) := by
        cases bitA <;> cases bitB <;> cases br <;> decide
      have hst : subStep bitA (pairWord (pairWord [br] (bitB :: b)) rev) =
          pairWord (pairWord [br1] b) (diffBit :: rev) := by
        simp [subStep, fstWord_pairWord, sndWord_pairWord, diffBit, br1]
      rcases foldl_subStep_spec a b (diffBit :: rev) br1 hab with ⟨br', out, hres, hlen, hsum⟩
      refine ⟨br', diffBit :: out, ?_, ?_, ?_⟩
      · simpa [List.foldl_cons, hst, List.reverseAux_cons] using hres
      · simp [hlen]
      · simp only [natOfWord, List.length_cons, Nat.pow_succ]
        linarith

/-- Length of `subBits a b` equals `a.length` when `a.length = b.length`. -/
theorem subBits_length {a b : Word} (h : a.length = b.length) :
    (subBits a b).length = a.length := by
  rcases foldl_subStep_spec a b [] false h with ⟨_, out, hres, hlen, _⟩
  simp only [subBits, hres, sndWord_pairWord]
  simpa [List.reverseAux_eq_append] using hlen

/-- Exact specification of `subBits` when `natOfWord b ≤ natOfWord a`. -/
theorem natOfWord_subBits {a b : Word} (h : a.length = b.length)
    (hle : natOfWord b ≤ natOfWord a) :
    natOfWord (subBits a b) = natOfWord a - natOfWord b := by
  rcases foldl_subStep_spec a b [] false h with ⟨br', out, hres, hlen, hsum⟩
  have hout : subBits a b = out := by
    simp only [subBits, hres, sndWord_pairWord]; simp
  rw [hout]
  have hsum' : natOfWord a + 2 ^ a.length * (if br' then 1 else 0) =
      natOfWord out + natOfWord b := by simpa using hsum
  cases br' with
  | false => simp at hsum'; omega
  | true =>
      have hltA : natOfWord a < 2 ^ a.length := natOfWord_lt a
      have hltO : natOfWord out < 2 ^ a.length := hlen ▸ natOfWord_lt out
      simp only [↓reduceIte, Nat.mul_one] at hsum'
      omega

/-- `subBits` is in `CorePolyTimeFn`. -/
theorem core_subBits {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => subBits (fa x) (fb x)) := by
  rcases core_length_bound ha with ⟨cA, kA, hA⟩
  rcases core_length_bound hb with ⟨cB, kB, hB⟩
  have hstep : CorePolyTimeFn (fun p =>
      subStep ((fstWord p).headD false) (fstWord (sndWord p))) := by
    have hbitA := core_headDefFalse core_fst; have hst := core_fst_of core_snd
    have hcb := core_fst_of hst; have hbr := core_headDefFalse (core_fst_of hcb)
    have hbRem := core_snd_of hcb; have hrev := core_snd_of hst
    have hbitB := core_headDefFalse hbRem; have hxorAB := core_xorBool hbitA hbitB
    have hdiff := core_xorBool hxorAB hbr
    have hbr' := core_orBool (core_andBool (core_notBool hbitA) hbitB)
      (core_andBool hbr (core_notBool hxorAB))
    exact (core_pair (core_pair hbr' (core_tailW_of hbRem))
      (core_consComputedBit hdiff hrev)).of_eq fun _ => rfl
  have h1 : ∀ (ys : Word) (br : Bool) (bRem rev : Word),
      let res := ys.foldl (fun s b => subStep b s) (pairWord (pairWord [br] bRem) rev)
      ∃ br' b' r', res = pairWord (pairWord [br'] b') r' ∧
        b'.length ≤ bRem.length ∧ r'.length = rev.length + ys.length := by
    intro ys
    induction ys with
    | nil => intro br bRem rev; exact ⟨br, bRem, rev, rfl, Nat.le_refl _, by simp⟩
    | cons bitA ys ih =>
        intro br bRem rev; simp only [List.foldl_cons, subStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        rcases ih _ bRem.tail _ with ⟨br', b', r', hres, hb', hr'⟩
        refine ⟨br', b', r', hres, Nat.le_trans hb' (by cases bRem <;> simp), ?_⟩
        simp [hr']; omega
  have hfold := core_foldl_prefix_bounded
    (xsFn := fa) (initFn := fun u => pairWord (pairWord [false] (fb u)) [])
    (stepFn := fun bitA st _ => subStep bitA st)
    ha (core_pair (core_pair (core_const [false]) hb) (core_const [])) hstep
    (2 * cB + cA + 10) (max kA kB)
    (fun u k hk => by
      rcases h1 ((fa u).take k) false (fb u) [] with ⟨br', b', r', hres, hb', hr'⟩
      rw [hres, pairWord_length, pairWord_length, List.length_singleton, hr',
        List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hk]
      have hpos : 1 ≤ u.length + 1 := Nat.succ_pos _
      have ha' : (fa u).length ≤ cA * (u.length + 1) ^ max kA kB :=
        Nat.le_trans (hA u) (Nat.mul_le_mul_left cA (Nat.pow_le_pow_right hpos (le_max_left _ _)))
      have hb'' : (fb u).length ≤ cB * (u.length + 1) ^ max kA kB :=
        Nat.le_trans (hB u) (Nat.mul_le_mul_left cB (Nat.pow_le_pow_right hpos (le_max_right _ _)))
      have h1p : 1 ≤ (u.length + 1) ^ max kA kB := Nat.one_le_pow _ _ hpos
      nlinarith)
  exact core_revWord (core_snd_of hfold)

/-! ## Section 2: Concrete Fan-in-2 Boolean Circuits, `InSize`, `InPPoly`, and Shannon Counting -/

/-- Concrete fan-in-2 NAND Boolean circuit on `n` input wires.
Wires `0` and `1` hold constants `false` and `true`, wires `2 .. n + 1` hold the `n` input
bits, and gate `i` (`0 ≤ i < gates.length`) computes `!(w[in1] && w[in2])` on wire `n + 2 + i`. -/
structure BoolCircuit (n : Nat) where
  -- Topological list of fan-in-2 NAND gates `(in1, in2)`.
  gates : List (Nat × Nat)
  -- Designated output wire index.
  out : Nat
  -- Topological acyclicity: every gate reads strictly earlier wires.
  wf : ∀ (i : Nat) (hi : i < gates.length),
    gates[i].1 < n + 2 + i ∧ gates[i].2 < n + 2 + i
  -- Output wire lies within the wire range `0 .. n + 1 + gates.length`.
  out_lt : out < n + 2 + gates.length

/-- Gate-count size of a `BoolCircuit`. -/
def BoolCircuit.size {n : Nat} (C : BoolCircuit n) : Nat := C.gates.length

/-- Evaluates a topological list of NAND gates sequentially, appending each new wire value. -/
def evalGateList (wires : Word) : List (Nat × Nat) → Word
  | [] => wires
  | g :: gs =>
      let b := !(wires.getD g.1 false && wires.getD g.2 false)
      evalGateList (wires ++ [b]) gs

/-- Length of `evalGateList wires gs` equals `wires.length + gs.length`. -/
theorem evalGateList_length (wires : Word) (gs : List (Nat × Nat)) :
    (evalGateList wires gs).length = wires.length + gs.length := by
  induction gs generalizing wires with
  | nil => simp [evalGateList]
  | cons g gs ih =>
      simp only [evalGateList, ih, List.length_append, List.length_cons, List.length_nil]; omega

/-- Prefix preservation of `evalGateList`: appending gates never alters earlier wire values. -/
theorem evalGateList_getD_prefix (wires : Word) (gs : List (Nat × Nat))
    {idx : Nat} (hidx : idx < wires.length) :
    (evalGateList wires gs).getD idx false = wires.getD idx false := by
  induction gs generalizing wires with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalGateList]; rw [ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left hidx]

/-- Evaluates a `BoolCircuit n` on an input word `x` (padded/truncated to length `n`). -/
def BoolCircuit.eval {n : Nat} (C : BoolCircuit n) (x : Word) : Bool :=
  (evalGateList (false :: true :: padWord n x) C.gates).getD C.out false

/-- Constant-`false` circuit of size `0`. -/
def BoolCircuit.constFalse (n : Nat) : BoolCircuit n where
  gates := []
  out := 0
  wf := fun _ hi => absurd hi (Nat.not_lt_zero _)
  out_lt := by omega

/-- Constant-`true` circuit of size `0`. -/
def BoolCircuit.constTrue (n : Nat) : BoolCircuit n where
  gates := []
  out := 1
  wf := fun _ hi => absurd hi (Nat.not_lt_zero _)
  out_lt := by omega

/-- Projection circuit reading input wire `i < n` with size `0`. -/
def BoolCircuit.inputWire {n : Nat} (i : Fin n) : BoolCircuit n where
  gates := []
  out := i.val + 2
  wf := fun _ hi => absurd hi (Nat.not_lt_zero _)
  out_lt := by omega

/-- Negation gate `NOT(C)` via a single self-NAND gate (`size + 1`). -/
def BoolCircuit.notGate {n : Nat} (C : BoolCircuit n) : BoolCircuit n where
  gates := C.gates ++ [(C.out, C.out)]
  out := n + 2 + C.gates.length
  wf := fun i hi => by
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < C.gates.length
    · rw [List.getElem_append_left hlt]
      exact C.wf i hlt
    · have hiEq : i = C.gates.length := by omega
      subst hiEq; rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]; exact ⟨C.out_lt, C.out_lt⟩
  out_lt := by simp

/-- Helper: `evalGateList` distributes over list concatenation. -/
theorem evalGateList_append (wires : Word) (gs₁ gs₂ : List (Nat × Nat)) :
    evalGateList wires (gs₁ ++ gs₂) = evalGateList (evalGateList wires gs₁) gs₂ := by
  induction gs₁ generalizing wires with
  | nil => rfl
  | cons g gs₁ ih => exact ih _

/-- Semantic correctness of `BoolCircuit.constFalse`. -/
@[simp] theorem BoolCircuit.eval_constFalse (n : Nat) (x : Word) :
    (BoolCircuit.constFalse n).eval x = false := rfl

/-- Semantic correctness of `BoolCircuit.constTrue`. -/
@[simp] theorem BoolCircuit.eval_constTrue (n : Nat) (x : Word) :
    (BoolCircuit.constTrue n).eval x = true := rfl

/-- Semantic correctness of `BoolCircuit.notGate`. -/
@[simp] theorem BoolCircuit.eval_notGate {n : Nat} (C : BoolCircuit n) (x : Word) :
    C.notGate.eval x = !C.eval x := by
  simp only [BoolCircuit.eval, BoolCircuit.notGate, evalGateList_append, evalGateList]
  have hlen : (evalGateList (false :: true :: padWord n x) C.gates).length = n + 2 + C.gates.length := by
    rw [evalGateList_length]; simp
  rw [← hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Bool.and_self]

/-- Remaps a wire index from `n` inputs to `m ≤ n` inputs by clamping trailing inputs `m + 2 .. n + 1`
to constant wire `0 = false` and shifting gate indices down by `n - m`. -/
def remapTailWire (m n j : Nat) : Nat :=
  if j < m + 2 then j
  else if j < n + 2 then 0
  else j - (n - m)

/-- Restricts a `BoolCircuit n` to its first `m ≤ n` inputs by hard-wiring inputs `m .. n - 1`
to `false`, preserving exact circuit size `C.size`. -/
def BoolCircuit.restrictTail {m n : Nat} (hmn : m ≤ n) (C : BoolCircuit n) : BoolCircuit m where
  gates := C.gates.map fun g => (remapTailWire m n g.1, remapTailWire m n g.2)
  out := remapTailWire m n C.out
  wf := fun i hi => by
    simp only [List.length_map] at hi
    rw [List.getElem_map]
    rcases C.wf i hi with ⟨h1, h2⟩
    constructor
    · simp only [remapTailWire]; split_ifs <;> omega
    · simp only [remapTailWire]; split_ifs <;> omega
  out_lt := by
    simp only [List.length_map]; have hout := C.out_lt; simp only [remapTailWire]
    split_ifs <;> omega

/-- Exact size preservation of `BoolCircuit.restrictTail`. -/
@[simp] theorem BoolCircuit.restrictTail_size {m n : Nat} (hmn : m ≤ n) (C : BoolCircuit n) :
    (C.restrictTail hmn).size = C.size := by
  simp [BoolCircuit.restrictTail, BoolCircuit.size]

/-- Semantic equivalence of `BoolCircuit.restrictTail` with zero-padded inputs. -/
theorem BoolCircuit.eval_restrictTail {m n : Nat} (hmn : m ≤ n) (C : BoolCircuit n)
    (z : Word) (hz : z.length = m) :
    (C.restrictTail hmn).eval z = C.eval (z ++ List.replicate (n - m) false) := by
  have hpadM : padWord m z = z := by
    simp only [padWord, List.take_append_of_le_length (le_of_eq hz.symm), List.take_of_length_le (le_of_eq hz)]
  have hpadN : padWord n (z ++ List.replicate (n - m) false) = z ++ List.replicate (n - m) false := by
    have hlen : (z ++ List.replicate (n - m) false).length = n := by simp [hz]; omega
    simp only [padWord, List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
  have hsim : ∀ (gs : List (Nat × Nat)) (wM wN : Word),
      wM.length ≥ m + 2 → wN.length = wM.length + (n - m) →
      (∀ j < wN.length, wM.getD (remapTailWire m n j) false = wN.getD j false) →
      ∀ j < wN.length + gs.length,
        (evalGateList wM (gs.map fun g => (remapTailWire m n g.1, remapTailWire m n g.2))).getD
            (remapTailWire m n j) false =
          (evalGateList wN gs).getD j false := by
    intro gs
    induction gs with
    | nil =>
        intro wM wN _ _ hagree j hj; exact hagree j (by simpa using hj)
    | cons g gs ih =>
        intro wM wN hwM hwN hagree j hj; simp only [List.map_cons, evalGateList]
        have hbEq : (!(wM.getD (remapTailWire m n g.1) false && wM.getD (remapTailWire m n g.2) false)) =
            (!(wN.getD g.1 false && wN.getD g.2 false)) := by
          by_cases h1 : g.1 < wN.length <;> by_cases h2 : g.2 < wN.length
          · rw [hagree g.1 h1, hagree g.2 h2]
          · have hr2 : wM.length ≤ remapTailWire m n g.2 := by
              simp only [remapTailWire]; split_ifs <;> omega
            have hg2M : wM.getD (remapTailWire m n g.2) false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hr2]
            have hg2N : wN.getD g.2 false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp h2)]
            rw [hg2M, hg2N]; simp
          · have hr1 : wM.length ≤ remapTailWire m n g.1 := by
              simp only [remapTailWire]; split_ifs <;> omega
            have hg1M : wM.getD (remapTailWire m n g.1) false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hr1]
            have hg1N : wN.getD g.1 false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp h1)]
            rw [hg1M, hg1N]; simp
          · have hr1 : wM.length ≤ remapTailWire m n g.1 := by
              simp only [remapTailWire]; split_ifs <;> omega
            have hg1M : wM.getD (remapTailWire m n g.1) false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hr1]
            have hg1N : wN.getD g.1 false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp h1)]
            rw [hg1M, hg1N]; simp
        rw [hbEq]
        refine ih (wM ++ [_]) (wN ++ [_]) (by simp; omega) (by simp [hwN]; omega) (fun k hk => ?_)
          j (by simp only [List.length_append, List.length_cons, List.length_nil] at hj ⊢; omega)
        simp only [List.length_append, List.length_cons, List.length_nil] at hk
        by_cases hklt : k < wN.length
        · have hrlt : remapTailWire m n k < wM.length := by
            simp only [remapTailWire]; split_ifs <;> omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hrlt, List.getElem?_append_left hklt]
          simpa [List.getD_eq_getElem?_getD] using hagree k hklt
        · have hkEq : k = wN.length := by omega
          subst hkEq
          have hrEq : remapTailWire m n wN.length = wM.length := by
            simp only [remapTailWire]; split_ifs <;> omega
          rw [hrEq]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_singleton]
  simp only [BoolCircuit.eval, BoolCircuit.restrictTail, hpadM, hpadN]
  refine hsim C.gates (false :: true :: z) (false :: true :: (z ++ List.replicate (n - m) false))
    (by simp [hz]) (by simp [hz]; omega) (fun j hj => ?_) C.out (by simp [hz]; have := C.out_lt; omega)
  simp only [List.length_cons, List.length_append, List.length_replicate, hz] at hj
  rcases j with _ | _ | j'
  · rfl
  · rfl
  · by_cases hjm : j' < m
    · have hr : remapTailWire m n (j' + 2) = j' + 2 := by
        simp only [remapTailWire]; split_ifs <;> omega
      rw [hr]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega : j' < z.length)]
    · have hr : remapTailWire m n (j' + 2) = 0 := by
        simp only [remapTailWire]; split_ifs <;> omega
      rw [hr]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_append_right (by omega : z.length ≤ j'), Option.getD_some]
      have hsub : j' - z.length < n - m := by omega
      simp [hsub]

/-- Asymptotic circuit-size class `SIZE(s(n))`: for all sufficiently large `n`, there exists a
`BoolCircuit n` of size at most `s n` deciding `L` on all `n`-bit inputs. -/
def InSize (s : Nat → Nat) (L : Lang) : Prop :=
  ∃ N₀ : Nat, ∀ n ≥ N₀, ∃ C : BoolCircuit n,
    C.size ≤ s n ∧ ∀ x : Word, x.length = n → C.eval x = L x

/-- Non-uniform polynomial-size Boolean circuits `P/poly`. -/
def InPPoly (L : Lang) : Prop :=
  ∃ k : Nat, InSize (fun n => (n + 2) ^ k) L

/-- Monotonicity of `InSize` under pointwise size dominance. -/
theorem inSize_mono {s₁ s₂ : Nat → Nat} {L : Lang}
    (h : InSize s₁ L) (hle : ∀ n, s₁ n ≤ s₂ n) : InSize s₂ L := by
  rcases h with ⟨N₀, hN₀⟩
  exact ⟨N₀, fun n hn => by
    rcases hN₀ n hn with ⟨C, hsz, hev⟩
    exact ⟨C, Nat.le_trans hsz (hle n), hev⟩⟩

/-- Every fixed-polynomial circuit class `SIZE(n^k)` is contained in `P/poly`. -/
theorem inSize_pow_implies_inPPoly {k : Nat} {L : Lang}
    (h : InSize (fun n => n ^ k) L) : InPPoly L :=
  ⟨k, inSize_mono h (fun n => Nat.pow_le_pow_left (by omega) k)⟩

/-! ### Exact Shannon Circuit-Counting Bound (`card_circuits_size_le`) -/

/-- Finite specification of a padded `m`-input size-`S` NAND circuit. -/
abbrev RawCircuitSpec (m S : Nat) :=
  Fin (m + S + 2) × (Fin S → Fin (m + S + 2) × Fin (m + S + 2))

/-- Evaluates a `RawCircuitSpec m S` on input `i : Fin (2 ^ m)` by reading its `S` NAND gates. -/
def evalRawSpec (m S : Nat) (spec : RawCircuitSpec m S) (i : Fin (2 ^ m)) : Bool :=
  let gs := (List.finRange S).map fun j => ((spec.2 j).1.val, (spec.2 j).2.val)
  (evalGateList (false :: true :: wordOfFin m i) gs).getD spec.1.val false

/-- Exact cardinality of `RawCircuitSpec m S`: `(S + m + 2) ^ (2 * S + 1)`. -/
theorem card_rawCircuitSpec (m S : Nat) :
    Fintype.card (RawCircuitSpec m S) = (S + m + 2) ^ (2 * S + 1) := by
  simp only [RawCircuitSpec, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : m + S + 2 = S + m + 2 := by omega
  rw [h1, ← pow_two, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]

/-- Every `BoolCircuit m` of size at most `S` is realized by some `RawCircuitSpec m S`. -/
theorem exists_rawCircuitSpec_of_boolCircuit {m S : Nat} (C : BoolCircuit m) (hsz : C.size ≤ S) :
    ∃ spec : RawCircuitSpec m S, ∀ i : Fin (2 ^ m), evalRawSpec m S spec i = C.eval (wordOfFin m i) := by
  have hout : C.out < m + S + 2 := by
    have := C.out_lt; simp only [BoolCircuit.size] at hsz; omega
  let outFin : Fin (m + S + 2) := ⟨C.out, hout⟩
  let gateFn : Fin S → Fin (m + S + 2) × Fin (m + S + 2) := fun j =>
    if hj : j.val < C.gates.length then
      (⟨C.gates[j.val].1, by have := (C.wf j.val hj).1; simp only [BoolCircuit.size] at hsz; omega⟩,
       ⟨C.gates[j.val].2, by have := (C.wf j.val hj).2; simp only [BoolCircuit.size] at hsz; omega⟩)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine ⟨(outFin, gateFn), fun i => ?_⟩
  have hpad : padWord m (wordOfFin m i) = wordOfFin m i := by
    have hlen := wordOfFin_length m i
    simp only [padWord, List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
  simp only [evalRawSpec, BoolCircuit.eval, hpad]
  let gs := (List.finRange S).map fun j => ((gateFn j).1.val, (gateFn j).2.val)
  have htake : gs.take C.gates.length = C.gates := by
    apply List.ext_getElem
    · simp only [gs, List.length_take, List.length_map, List.length_finRange]
      simp only [BoolCircuit.size] at hsz
      omega
    · intro k hk1 hk2
      simp only [gs, List.getElem_take, List.getElem_map, List.getElem_finRange]; simp [gateFn, hk2]
  have hsplit : gs = C.gates ++ gs.drop C.gates.length := by
    conv_lhs => rw [← List.take_append_drop C.gates.length gs]
    rw [htake]
  change (evalGateList (false :: true :: wordOfFin m i) gs).getD C.out false = _
  rw [hsplit, evalGateList_append]
  refine evalGateList_getD_prefix _ _ ?_
  rw [evalGateList_length]; simp only [List.length_cons, wordOfFin_length]
  have := C.out_lt; omega

open Classical in
/-- **Shannon's Exact Circuit-Counting Bound (`card_circuits_size_le`):**
The number of `m`-variable Boolean functions computable by a `BoolCircuit m` of size at most `S`
is at most `(S + m + 2) ^ (2 * S + 1)` (and strictly less than `(S + m + 2) ^ (2 * S + 2)`). -/
theorem card_circuits_size_le (m S : Nat) :
    ((Finset.univ : Finset (Fin (2 ^ m) → Bool)).filter
      (fun f : Fin (2 ^ m) → Bool =>
        ∃ C : BoolCircuit m, C.size ≤ S ∧ ∀ i, C.eval (wordOfFin m i) = f i)).card ≤
      (S + m + 2) ^ (2 * S + 1) := by
  have hsub :
      ((Finset.univ : Finset (Fin (2 ^ m) → Bool)).filter
        (fun f : Fin (2 ^ m) → Bool =>
          ∃ C : BoolCircuit m, C.size ≤ S ∧ ∀ i, C.eval (wordOfFin m i) = f i)) ⊆
      Finset.univ.image (evalRawSpec m S) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨C, hsz, hC⟩
    rcases exists_rawCircuitSpec_of_boolCircuit C hsz with ⟨spec, hspec⟩
    exact Finset.mem_image.mpr ⟨spec, Finset.mem_univ _, funext fun i => (hspec i).trans (hC i)⟩
  calc
    ((Finset.univ : Finset (Fin (2 ^ m) → Bool)).filter
        (fun f : Fin (2 ^ m) → Bool =>
          ∃ C : BoolCircuit m, C.size ≤ S ∧ ∀ i, C.eval (wordOfFin m i) = f i)).card
        ≤ (Finset.univ.image (evalRawSpec m S)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (RawCircuitSpec m S)).card := Finset.card_image_le
    _ = (S + m + 2) ^ (2 * S + 1) := card_rawCircuitSpec m S

open Classical in
/-- Strict form of Shannon's circuit-counting bound using exponent `2 * S + 2`. -/
theorem card_circuits_size_lt (m S : Nat) :
    ((Finset.univ : Finset (Fin (2 ^ m) → Bool)).filter
      (fun f : Fin (2 ^ m) → Bool =>
        ∃ C : BoolCircuit m, C.size ≤ S ∧ ∀ i, C.eval (wordOfFin m i) = f i)).card <
      (S + m + 2) ^ (2 * S + 2) := by
  have hle := card_circuits_size_le m S; have hpos : 0 < (S + m + 2) ^ (2 * S + 1) := Nat.pow_pos (by omega)
  have hgt : 1 < S + m + 2 := by omega
  have hlt : (S + m + 2) ^ (2 * S + 1) < (S + m + 2) ^ (2 * S + 2) := by
    rw [show 2 * S + 2 = (2 * S + 1) + 1 by omega, Nat.pow_succ]
    exact lt_mul_of_one_lt_right hpos hgt
  exact Nat.lt_of_le_of_lt hle hlt

/-- **Shannon Hard Truth-Table Existence (`exists_hard_truth_table`):**
Whenever `(S + m + 2) ^ (2 * S + 2) < 2 ^ (2 ^ m)`, there exists a truth table `T : Word` of
length `2 ^ m` not computed by any `BoolCircuit m` of size at most `S`. -/
theorem exists_hard_truth_table {m S : Nat} (h : (S + m + 2) ^ (2 * S + 2) < 2 ^ (2 ^ m)) :
    ∃ T : Word, T.length = 2 ^ m ∧
      ∀ C : BoolCircuit m, C.size ≤ S →
        ∃ i : Fin (2 ^ m), C.eval (wordOfFin m i) ≠ T.getD i.val false := by
  classical
  let good : Finset (Fin (2 ^ m) → Bool) :=
    Finset.univ.filter (fun f : Fin (2 ^ m) → Bool =>
      ∃ C : BoolCircuit m, C.size ≤ S ∧ ∀ i, C.eval (wordOfFin m i) = f i)
  have hcardAll : (Finset.univ : Finset (Fin (2 ^ m) → Bool)).card = 2 ^ (2 ^ m) := by simp
  have hcardGood : good.card < (Finset.univ : Finset (Fin (2 ^ m) → Bool)).card := by
    rw [hcardAll]; exact Nat.lt_trans (card_circuits_size_lt m S) h
  have hne : (Finset.univ \ good).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hsub : (Finset.univ : Finset (Fin (2 ^ m) → Bool)) ⊆ good := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hge := Finset.card_le_card hsub; omega
  rcases hne with ⟨f, hf⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, good, Finset.mem_filter] at hf
  push Not at hf
  refine ⟨(List.finRange (2 ^ m)).map f, by simp, fun C hsz => ?_⟩
  rcases hf C hsz with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hget : ((List.finRange (2 ^ m)).map f).getD i.val false = f i := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
      (by simp : i.val < (List.finRange (2 ^ m)).length), List.getElem_finRange, Option.map_some,
      Option.getD_some]
    rfl
  rw [hget]; exact hi

/-! ### Fixed-Width Binary Circuit Codec & `CorePolyTimeFn` Universal Evaluator -/

/-- Encodes a `BoolCircuit n` of size `≤ S` as a fixed-width bitstring of length `w + S * (2 * w)`:
`w`-bit output wire index followed by `S` gate pairs `(in1, in2)` of `2 * w` bits each. -/
def encCircuit {n : Nat} (S w : Nat) (C : BoolCircuit n) : Word :=
  let padGates := (C.gates ++ List.replicate S (0, 0)).take S
  wordOfNatLen w C.out ++
    padGates.flatMap (fun g => wordOfNatLen w g.1 ++ wordOfNatLen w g.2)

/-- Exact bit-length of `encCircuit S w C`. -/
theorem encCircuit_length {n : Nat} (S w : Nat) (C : BoolCircuit n) :
    (encCircuit S w C).length = w + S * (2 * w) := by
  have hflat : ∀ (gs : List (Nat × Nat)),
      (gs.flatMap (fun g => wordOfNatLen w g.1 ++ wordOfNatLen w g.2)).length = gs.length * (2 * w) := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
        simp only [List.flatMap_cons, List.length_append, wordOfNatLen_length, ih, List.length_cons]; ring
  have htakeLen : ((C.gates ++ List.replicate S (0, 0)).take S).length = S := by simp
  simp only [encCircuit, List.length_append, wordOfNatLen_length, hflat, htakeLen]

private def getBitByBinStep (idxBits one : Word) (bit : Bool) (st : Word) : Word :=
  let cnt := fstWord st; let ans := (sndWord st).headD false; let ans' := if cnt == idxBits then bit else ans
  pairWord (addBits cnt one) [ans']

/-- Indexes bit `natOfWord idxBits` of `wires` (defaulting to `false`) in polynomial time by
scanning `wires` with a fixed-width binary counter of width `idxBits.length`. -/
def getBitByBin (wires idxBits : Word) : Bool :=
  let w := idxBits.length; let one := padWord w [true]
  let st := wires.foldl (fun s b => getBitByBinStep idxBits one b s)
    (pairWord (List.replicate w false) [false])
  (sndWord st).headD false

/-- Exact specification of `getBitByBin` when `1 ≤ idxBits.length` and `wires.length ≤ 2 ^ idxBits.length`. -/
theorem getBitByBin_eq_getD {wires idxBits : Word} (hw : 1 ≤ idxBits.length)
    (hlen : wires.length ≤ 2 ^ idxBits.length) :
    getBitByBin wires idxBits = wires.getD (natOfWord idxBits) false := by
  let w := idxBits.length; let one := padWord w [true]
  have honeLen : one.length = w := padWord_length w [true]
  have honeVal : natOfWord one = 1 := by
    rw [natOfWord_padWord_eq (by simp [w, hw])]; rfl
  have hfold : ∀ (ys : Word) (k : Nat) (ans : Bool),
      k + ys.length ≤ 2 ^ w →
      let st := ys.foldl (fun s b => getBitByBinStep idxBits one b s)
        (pairWord (wordOfNatLen w k) [ans])
      st = pairWord (wordOfNatLen w (k + ys.length))
        [if k ≤ natOfWord idxBits ∧ natOfWord idxBits < k + ys.length then
           ys.getD (natOfWord idxBits - k) false
         else ans] := by
    intro ys
    induction ys with
    | nil =>
        intro k ans _; simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
        have hnot : ¬ (k ≤ natOfWord idxBits ∧ natOfWord idxBits < k) := by omega
        simp [hnot]
    | cons b ys ih =>
        intro k ans hky
        have hkLt : k < 2 ^ w := by simp at hky; omega
        have heq : (wordOfNatLen w k == idxBits) = decide (k = natOfWord idxBits) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq]
          constructor
          · intro h
            have := congrArg natOfWord h
            rw [natOfWord_wordOfNatLen, Nat.mod_eq_of_lt hkLt] at this
            exact this
          · intro h
            rw [h]; exact wordOfNatLen_natOfWord idxBits
        have hadd : addBits (wordOfNatLen w k) one = wordOfNatLen w (k + 1) := by
          have hL : (addBits (wordOfNatLen w k) one).length = w := by
            rw [addBits_length (by rw [wordOfNatLen_length, honeLen]), wordOfNatLen_length]
          have hN : natOfWord (addBits (wordOfNatLen w k) one) = (k + 1) % 2 ^ w := by
            rw [natOfWord_addBits (by rw [wordOfNatLen_length, honeLen]), wordOfNatLen_length,
              natOfWord_wordOfNatLen, honeVal, Nat.mod_eq_of_lt hkLt]
          have hrec := wordOfNatLen_natOfWord (addBits (wordOfNatLen w k) one)
          rw [hL, hN] at hrec
          rw [← hrec]
          have hmodEq : wordOfNatLen w ((k + 1) % 2 ^ w) = wordOfNatLen w (k + 1) := by
            have h1 := wordOfNatLen_natOfWord (wordOfNatLen w (k + 1))
            rw [wordOfNatLen_length, natOfWord_wordOfNatLen] at h1
            exact h1
          exact hmodEq
        have hstep1 : getBitByBinStep idxBits one b (pairWord (wordOfNatLen w k) [ans]) =
            pairWord (wordOfNatLen w (k + 1))
              [if decide (k = natOfWord idxBits) = true then b else ans] := by
          simp only [getBitByBinStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons, hadd, heq]
        rw [List.foldl_cons, hstep1]
        have hih := ih (k + 1) (if decide (k = natOfWord idxBits) = true then b else ans)
          (by simp at hky ⊢; omega)
        have hlenEq : k + 1 + ys.length = k + (b :: ys).length := by simp; omega
        rw [hih, hlenEq]
        congr 1; congr 1
        by_cases hkeq : k = natOfWord idxBits
        · rw [← hkeq]
          simp
        · by_cases hin : k + 1 ≤ natOfWord idxBits ∧ natOfWord idxBits < k + (b :: ys).length
          · have h2 : k ≤ natOfWord idxBits ∧ natOfWord idxBits < k + (b :: ys).length := by omega
            have hsub : natOfWord idxBits - k = (natOfWord idxBits - (k + 1)) + 1 := by omega
            simp only [hin, h2, hsub]; rfl
          · have h2 : ¬ (k ≤ natOfWord idxBits ∧ natOfWord idxBits < k + (b :: ys).length) := by omega
            simp only [hin, h2, ↓reduceIte, hkeq, decide_false, Bool.false_eq_true]
  have hzero : wordOfNatLen w 0 = List.replicate w false := by
    have hz : ∀ n : Nat, wordOfNatLen n 0 = List.replicate n false := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn => simp [wordOfNatLen, List.replicate_succ, ihn]
    exact hz w
  have hmain := hfold wires 0 false (by simpa [w] using hlen); dsimp only [getBitByBin]
  change (sndWord (wires.foldl (fun s b => getBitByBinStep idxBits one b s)
    (pairWord (List.replicate w false) [false]))).headD false = _
  rw [← hzero, hmain, sndWord_pairWord, List.headD_cons]
  simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero]
  by_cases hlt : natOfWord idxBits < wires.length
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    symm
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt)]

/-- `getBitByBin` is in `CorePolyTimeFn`. -/
theorem core_getBitByBin {wFn idxFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun x => [getBitByBin (wFn x) (idxFn x)]) := by
  rcases core_length_bound hidx with ⟨cI, kI, hI⟩
  have hstep : CorePolyTimeFn (fun p =>
      getBitByBinStep (idxFn (sndWord (sndWord p)))
        (padWord (idxFn (sndWord (sndWord p))).length [true])
        ((fstWord p).headD false) (fstWord (sndWord p))) := by
    have hbit := core_headDefFalse core_fst; have hst := core_fst_of core_snd
    have hu := core_snd_of core_snd; have hidxU := core_comp hidx hu
    have hone := core_padWord hidxU (core_const [true]); have hcnt := core_fst_of hst
    have hans := core_headDefFalse (core_snd_of hst); have hcond := core_eq hcnt hidxU
    have hans' := core_iteBool hcond hbit hans
    exact (core_pair (core_addBits hcnt hone) hans').of_eq fun p => by
      simp only [getBitByBinStep]
      cases (fstWord (fstWord (sndWord p)) == idxFn (sndWord (sndWord p))) <;> rfl
  have hlen : ∀ (idx one ys cnt : Word) (ans : Bool), cnt.length = idx.length → one.length = idx.length →
      ∃ cnt' ans', ys.foldl (fun s b => getBitByBinStep idx one b s) (pairWord cnt [ans]) =
        pairWord cnt' [ans'] ∧ cnt'.length = idx.length := by
    intro idx one ys
    induction ys with
    | nil => intro cnt ans hc _; exact ⟨cnt, ans, rfl, hc⟩
    | cons b ys ih =>
        intro cnt ans hc ho
        simp only [List.foldl_cons, getBitByBinStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        have haddLen : (addBits cnt one).length = idx.length := by rw [addBits_length (by rw [hc, ho]), hc]
        exact ih _ _ haddLen ho
  have hfold := core_foldl_prefix_bounded (xsFn := wFn)
    (initFn := fun u => pairWord (List.replicate (idxFn u).length false) [false])
    (stepFn := fun b s u => getBitByBinStep (idxFn u) (padWord (idxFn u).length [true]) b s)
    hw (core_pair (core_replicateFalse hidx) (core_const [false])) hstep (2 * cI + 2) kI
    (fun u k _ => by
      rcases hlen (idxFn u) (padWord (idxFn u).length [true]) ((wFn u).take k)
          (List.replicate (idxFn u).length false) false List.length_replicate
          (padWord_length _ _) with ⟨cnt', ans', hres, hc'⟩
      rw [hres, pairWord_length, hc', List.length_singleton]
      have h1p : 1 ≤ (u.length + 1) ^ kI := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have := hI u
      nlinarith)
  exact core_headDefFalse (core_snd_of hfold)

private def evalCircuitStep (w : Nat) (gatesWord : Word) (st : Word) : Word :=
  let idxU := fstWord st; let wires := sndWord st
  let chunk := sliceChunk gatesWord (2 * w) idxU.length; let in1Bits := padWord w (chunk.take w)
  let in2Bits := padWord w (chunk.drop w); let b := !(getBitByBin wires in1Bits && getBitByBin wires in2Bits)
  pairWord (true :: idxU) (wires ++ [b])

/-- Universal fixed-width Boolean circuit evaluator on an encoded circuit `code` with `n` inputs,
`S` gates, and `w`-bit wire indices. -/
def evalCircuitRaw (n S w : Nat) (code x : Word) : Bool :=
  let outBits := padWord w (code.take w); let gatesWord := code.drop w
  let initWires := false :: true :: padWord n x
  let finalSt := Nat.repeat (evalCircuitStep w gatesWord) S (pairWord [] initWires)
  getBitByBin (sndWord finalSt) outBits

/-- Decodes any bitstring `code` into a valid `BoolCircuit n` of exact size `S` (clamping any
out-of-range wire reference to constant wire `0 = false`). -/
def circuitOfCode (n S w : Nat) (code : Word) : BoolCircuit n where
  gates := (List.range S).map fun i =>
    let chunk := sliceChunk (code.drop w) (2 * w) i; let in1 := natOfWord (padWord w (chunk.take w))
    let in2 := natOfWord (padWord w (chunk.drop w))
    (if in1 < n + 2 + i then in1 else 0, if in2 < n + 2 + i then in2 else 0)
  out := let o := natOfWord (padWord w (code.take w)); if o < n + 2 + S then o else 0
  wf := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    constructor <;> split_ifs <;> omega
  out_lt := by
    simp only [List.length_map, List.length_range]
    split_ifs <;> omega

/-- Exact size of `circuitOfCode n S w code` is `S`. -/
@[simp] theorem circuitOfCode_size (n S w : Nat) (code : Word) :
    (circuitOfCode n S w code).size = S := by
  simp [circuitOfCode, BoolCircuit.size]

/-- Soundness of `evalCircuitRaw`: whenever `1 ≤ w` and `n + 2 + S ≤ 2 ^ w`, every code string
evaluates identically to the valid size-`S` circuit `circuitOfCode n S w code`. -/
theorem evalCircuitRaw_eq_circuitOfCode {n S w : Nat} (hw : 1 ≤ w) (hcap : n + 2 + S ≤ 2 ^ w)
    (code x : Word) :
    evalCircuitRaw n S w code x = (circuitOfCode n S w code).eval x := by
  have hrep : ∀ (k : Nat) (idxU wires : Word),
      idxU.length + k ≤ S → wires.length = n + 2 + idxU.length → wires.headD false = false →
      Nat.repeat (evalCircuitStep w (code.drop w)) k (pairWord idxU wires) =
        pairWord (List.replicate k true ++ idxU)
          (evalGateList wires ((List.range k).map fun j =>
            let chunk := sliceChunk (code.drop w) (2 * w) (idxU.length + j)
            let in1 := natOfWord (padWord w (chunk.take w)); let in2 := natOfWord (padWord w (chunk.drop w))
            (if in1 < n + 2 + (idxU.length + j) then in1 else 0,
             if in2 < n + 2 + (idxU.length + j) then in2 else 0))) := by
    intro k
    induction k with
    | zero => intro idxU wires _ _ _; rfl
    | succ k ih =>
        intro idxU wires hks hlen hhd; rw [natRepeat_succ_left]
        have hclamp : ∀ (bits : Word), bits.length = w →
            getBitByBin wires bits =
              wires.getD (if natOfWord bits < n + 2 + idxU.length then natOfWord bits else 0) false := by
          intro bits hbits; rw [getBitByBin_eq_getD (by omega) (by rw [hbits, hlen]; omega)]
          by_cases hlt : natOfWord bits < n + 2 + idxU.length
          · simp [hlt]
          · simp only [hlt, ↓reduceIte]
            have hge : wires.length ≤ natOfWord bits := by omega
            have hnone : wires.getD (natOfWord bits) false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
            have hzero : wires.getD 0 false = false := by
              cases wires with
              | nil => rfl
              | cons b bs => simpa using hhd
            rw [hnone, hzero]
        let chunk := sliceChunk (code.drop w) (2 * w) idxU.length
        let b := !(wires.getD (if natOfWord (padWord w (chunk.take w)) < n + 2 + idxU.length then
            natOfWord (padWord w (chunk.take w)) else 0) false &&
          wires.getD (if natOfWord (padWord w (chunk.drop w)) < n + 2 + idxU.length then
            natOfWord (padWord w (chunk.drop w)) else 0) false)
        have hstepEq : evalCircuitStep w (code.drop w) (pairWord idxU wires) =
            pairWord (true :: idxU) (wires ++ [b]) := by
          simp only [evalCircuitStep, fstWord_pairWord, sndWord_pairWord]
          rw [hclamp _ (padWord_length w _), hclamp _ (padWord_length w _)]
        rw [hstepEq]
        have hhd' : (wires ++ [b]).headD false = false := by
          cases wires with
          | nil => simp at hlen; omega
          | cons a as => simpa using hhd
        rw [ih (true :: idxU) (wires ++ [b]) (by simp; omega) (by simp [hlen]; omega) hhd']
        have hrepCons : List.replicate k true ++ true :: idxU = List.replicate (k + 1) true ++ idxU := by
          have : List.replicate k true ++ [true] = List.replicate (k + 1) true :=
            (List.replicate_succ' (n := k) (a := true)).symm
          rw [← List.singleton_append, ← List.append_assoc, this]
        rw [hrepCons]
        congr 1
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalGateList]
        have hhead : (let chunk := sliceChunk (code.drop w) (2 * w) (idxU.length + 0);
            let in1 := natOfWord (padWord w (chunk.take w));
            let in2 := natOfWord (padWord w (chunk.drop w));
            !(wires.getD (if in1 < n + 2 + (idxU.length + 0) then in1 else 0) false &&
              wires.getD (if in2 < n + 2 + (idxU.length + 0) then in2 else 0) false)) = b := by
          simp [b, chunk]
        rw [hhead]
        congr 1
        apply List.map_congr_left
        intro j _; simp only [Function.comp_apply, List.length_cons]
        have hj : idxU.length + 1 + j = idxU.length + (j + 1) := by omega
        rw [hj]
  have hmain := hrep S [] (false :: true :: padWord n x) (by simp) (by simp) rfl
  let gsC := (List.range S).map fun j =>
    let chunk := sliceChunk (code.drop w) (2 * w) j; let in1 := natOfWord (padWord w (chunk.take w))
    let in2 := natOfWord (padWord w (chunk.drop w))
    (if in1 < n + 2 + j then in1 else 0, if in2 < n + 2 + j then in2 else 0)
  have hmain' : sndWord (Nat.repeat (evalCircuitStep w (code.drop w)) S
      (pairWord [] (false :: true :: padWord n x))) =
      evalGateList (false :: true :: padWord n x) gsC := by
    rw [hmain, sndWord_pairWord]; simp [gsC]
  have hfinalLen : (evalGateList (false :: true :: padWord n x) gsC).length = n + 2 + S := by
    rw [evalGateList_length]; simp [gsC]
  dsimp only [evalCircuitRaw, BoolCircuit.eval, circuitOfCode]; rw [hmain']
  rw [getBitByBin_eq_getD (by rw [padWord_length]; exact hw) (by rw [padWord_length, hfinalLen]; exact hcap)]
  by_cases ho : natOfWord (padWord w (code.take w)) < n + 2 + S
  · simp only [ho, ↓reduceIte]; rfl
  · simp only [ho, ↓reduceIte]
    have hge : (evalGateList (false :: true :: padWord n x) gsC).length ≤
        natOfWord (padWord w (code.take w)) := by rw [hfinalLen]; omega
    have hnone : (evalGateList (false :: true :: padWord n x) gsC).getD
        (natOfWord (padWord w (code.take w))) false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    have hzero : (evalGateList (false :: true :: padWord n x) gsC).getD 0 false = false := by
      rw [evalGateList_getD_prefix _ _ (by simp)]; rfl
    change (evalGateList (false :: true :: padWord n x) gsC).getD
        (natOfWord (padWord w (code.take w))) false =
      (evalGateList (false :: true :: padWord n x) gsC).getD 0 false
    rw [hnone, hzero]

/-- Completeness of `encCircuit`: whenever `C.size ≤ S`, `1 ≤ w`, and `n + 2 + S ≤ 2 ^ w`,
`evalCircuitRaw n S w (encCircuit S w C) x = C.eval x`. -/
theorem evalCircuitRaw_encCircuit {n S w : Nat} (C : BoolCircuit n) (hsz : C.size ≤ S)
    (hw : 1 ≤ w) (hcap : n + 2 + S ≤ 2 ^ w) (x : Word) :
    evalCircuitRaw n S w (encCircuit S w C) x = C.eval x := by
  rw [evalCircuitRaw_eq_circuitOfCode hw hcap]
  have hflatChunk : ∀ (gs : List (Nat × Nat)) (i : Nat) (hi : i < gs.length),
      sliceChunk (gs.flatMap fun g => wordOfNatLen w g.1 ++ wordOfNatLen w g.2) (2 * w) i =
        wordOfNatLen w (gs[i]'hi).1 ++ wordOfNatLen w (gs[i]'hi).2 := by
    intro gs
    induction gs with
    | nil => intro i hi; cases hi
    | cons g gs ih =>
        intro i hi
        cases i with
        | zero =>
            simp only [List.flatMap_cons, sliceChunk, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
            have hlen : (wordOfNatLen w g.1 ++ wordOfNatLen w g.2).length = 2 * w := by
              simp; omega
            rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
        | succ i =>
            simp only [List.flatMap_cons, sliceChunk, List.getElem_cons_succ]
            have hmul : (i + 1) * (2 * w) = (wordOfNatLen w g.1 ++ wordOfNatLen w g.2).length +
                i * (2 * w) := by simp; ring
            rw [hmul, ← List.drop_drop, List.drop_left]; exact ih i (by simpa using hi)
  have houtTake : (encCircuit S w C).take w = wordOfNatLen w C.out := by
    simp only [encCircuit]; rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hgatesDrop : (encCircuit S w C).drop w =
      ((C.gates ++ List.replicate S (0, 0)).take S).flatMap
        (fun g : Nat × Nat => wordOfNatLen w g.1 ++ wordOfNatLen w g.2) := by
    simp only [encCircuit]; exact List.drop_left' (wordOfNatLen_length w C.out)
  have houtVal : natOfWord (padWord w ((encCircuit S w C).take w)) = C.out := by
    rw [houtTake, natOfWord_padWord_eq (by simp), natOfWord_wordOfNatLen]
    have hlt : C.out < 2 ^ w := by
      have := C.out_lt; simp only [BoolCircuit.size] at hsz; omega
    exact Nat.mod_eq_of_lt hlt
  have houtLtS : C.out < n + 2 + S := by
    have := C.out_lt; simp only [BoolCircuit.size] at hsz; omega
  have hgatesTake : (circuitOfCode n S w (encCircuit S w C)).gates.take C.gates.length = C.gates := by
    apply List.ext_getElem
    · simp only [circuitOfCode, List.length_take, List.length_map, List.length_range]
      simp only [BoolCircuit.size] at hsz; omega
    · intro i hi1 hi2
      have hiS : i < S := by simp only [BoolCircuit.size] at hsz; omega
      simp only [circuitOfCode, List.getElem_take, List.getElem_map, List.getElem_range, hgatesDrop]
      let padG := (C.gates ++ List.replicate S (0, 0)).take S
      have hpadLen : padG.length = S := by simp [padG]
      have hch := hflatChunk padG i (by omega); rw [hch]
      have hget : padG[i]'(by omega) = C.gates[i] := by
        simp only [padG, List.getElem_take, List.getElem_append_left hi2]
      rw [hget]
      have ht : (wordOfNatLen w C.gates[i].1 ++ wordOfNatLen w C.gates[i].2).take w =
          wordOfNatLen w C.gates[i].1 := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hd : (wordOfNatLen w C.gates[i].1 ++ wordOfNatLen w C.gates[i].2).drop w =
          wordOfNatLen w C.gates[i].2 :=
        List.drop_left' (wordOfNatLen_length w C.gates[i].1)
      rcases C.wf i hi2 with ⟨h1, h2⟩
      have h1lt : C.gates[i].1 < 2 ^ w := by omega
      have h2lt : C.gates[i].2 < 2 ^ w := by omega
      rw [ht, hd, natOfWord_padWord_eq (by simp), natOfWord_padWord_eq (by simp),
        natOfWord_wordOfNatLen, natOfWord_wordOfNatLen, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt]
      simp [h1, h2]
  simp only [BoolCircuit.eval]
  have houtEq : (circuitOfCode n S w (encCircuit S w C)).out = C.out := by simp [circuitOfCode, houtVal, houtLtS]
  rw [houtEq]
  have hsplit : (circuitOfCode n S w (encCircuit S w C)).gates =
      C.gates ++ (circuitOfCode n S w (encCircuit S w C)).gates.drop C.gates.length := by
    conv_lhs => rw [← List.take_append_drop C.gates.length (circuitOfCode n S w (encCircuit S w C)).gates]
    rw [hgatesTake]
  rw [hsplit, evalGateList_append]
  refine evalGateList_getD_prefix _ _ ?_
  rw [evalGateList_length]; simp only [List.length_cons, padWord_length]
  have := C.out_lt; omega

/-- Universal circuit evaluation `evalCircuitRaw` is in `CorePolyTimeFn`. -/
theorem core_evalCircuitRaw {nFn sFn wFn codeFn xFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hs : CorePolyTimeFn sFn) (hw : CorePolyTimeFn wFn)
    (hcode : CorePolyTimeFn codeFn) (hx : CorePolyTimeFn xFn) :
    CorePolyTimeFn (fun u =>
      [evalCircuitRaw (nFn u).length (sFn u).length (wFn u).length (codeFn u) (xFn u)]) := by
  rcases core_length_bound hn with ⟨cN, kN, hN⟩
  rcases core_length_bound hs with ⟨cS, kS, hS⟩
  have hstep : CorePolyTimeFn (fun p =>
      evalCircuitStep (wFn (sndWord p)).length ((codeFn (sndWord p)).drop (wFn (sndWord p)).length)
        (fstWord p)) := by
    have hst := core_fst; have hu := core_snd; have hidxU := core_fst_of hst; have hwires := core_snd_of hst
    have hwU := core_comp hw hu
    have h2wU : CorePolyTimeFn (fun p => wFn (sndWord p) ++ wFn (sndWord p)) :=
      core_append hwU hwU
    have hgatesU := core_dropLen (core_comp hcode hu) hwU
    have hchunk : CorePolyTimeFn (fun p =>
        sliceChunk ((codeFn (sndWord p)).drop (wFn (sndWord p)).length)
          (2 * (wFn (sndWord p)).length) (fstWord (fstWord p)).length) :=
      (core_sliceChunk hgatesU h2wU hidxU).of_eq fun p => by simp [Nat.two_mul]
    have hin1 := core_padWord hwU (core_takeLen hchunk hwU); have hin2 := core_padWord hwU (core_dropLen hchunk hwU)
    have hb1 := core_getBitByBin hwires hin1; have hb2 := core_getBitByBin hwires hin2
    have hnand := core_notBool (core_andBool hb1 hb2)
    exact (core_pair (core_consBit_of hidxU true) (core_append hwires hnand)).of_eq fun _ => rfl
  have hrepLen : ∀ (w : Nat) (gw : Word) (k : Nat) (idxU wires : Word),
      ∃ idx' wires', Nat.repeat (evalCircuitStep w gw) k (pairWord idxU wires) = pairWord idx' wires' ∧
        idx'.length = idxU.length + k ∧ wires'.length = wires.length + k := by
    intro w gw k
    induction k with
    | zero => intro idxU wires; exact ⟨idxU, wires, rfl, by simp, by simp⟩
    | succ k ih =>
        intro idxU wires; rw [natRepeat_succ_left]; simp only [evalCircuitStep, fstWord_pairWord, sndWord_pairWord]
        rcases ih (true :: idxU) (wires ++ [_]) with ⟨i', w', hres, hi', hw'⟩
        exact ⟨i', w', hres, by simp [hi']; omega, by simp [hw']; omega⟩
  have hinit : CorePolyTimeFn (fun u => pairWord [] (false :: true :: padWord (nFn u).length (xFn u))) :=
    core_pair (core_const []) (core_consBit_of (core_consBit_of (core_padWord hn hx) true) false)
  have hloop := core_natRepeat_bounded (fuelFn := sFn)
    (initFn := fun u => pairWord [] (false :: true :: padWord (nFn u).length (xFn u)))
    (stepFn := fun st u => evalCircuitStep (wFn u).length ((codeFn u).drop (wFn u).length) st)
    hs hinit hstep (3 * cS + cN + 4) (max kS kN)
    (fun u k hk => by
      rcases hrepLen (wFn u).length ((codeFn u).drop (wFn u).length) k []
          (false :: true :: padWord (nFn u).length (xFn u)) with ⟨i', w', hres, hi', hw'⟩
      rw [hres, pairWord_length, hi', hw']
      simp only [List.length_nil, Nat.zero_add, List.length_cons, padWord_length]
      have hpos : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hs' : (sFn u).length ≤ cS * (u.length + 1) ^ max kS kN :=
        Nat.le_trans (hS u) (Nat.mul_le_mul_left cS (Nat.pow_le_pow_right hpos (le_max_left _ _)))
      have hn' : (nFn u).length ≤ cN * (u.length + 1) ^ max kS kN :=
        Nat.le_trans (hN u) (Nat.mul_le_mul_left cN (Nat.pow_le_pow_right hpos (le_max_right _ _)))
      have h1p : 1 ≤ (u.length + 1) ^ max kS kN := Nat.one_le_pow _ _ hpos
      nlinarith)
  exact core_getBitByBin (core_snd_of hloop) (core_padWord hw (core_takeLen hcode hw))

/-! ## Section 3: Concrete Complexity Classes (`InP`, `InNP`, `InPP`, `InMA`, `InSigma2/3/4`, `InPSharpP`) -/

/-- Exact number of accepting `r`-bit coin strings for `R` on input `x`. -/
def acceptCount (R : Word → Word → Bool) (x : Word) (r : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true).card

/-- Trivial upper bound `acceptCount R x r ≤ 2 ^ r`. -/
theorem acceptCount_le (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptCount R x r ≤ 2 ^ r := by
  calc
    acceptCount R x r ≤ (Finset.univ : Finset (Fin (2 ^ r))).card := Finset.card_filter_le _ _
    _ = 2 ^ r := by simp

private theorem card_filter_add_compl {α : Type} [Fintype α] [DecidableEq α] (p : α → Bool) :
    (Finset.univ.filter fun a : α => (!p a) = true).card +
      (Finset.univ.filter fun a : α => p a = true).card = Fintype.card α := by
  have hdisj : Disjoint (Finset.univ.filter fun a : α => (!p a) = true)
      (Finset.univ.filter fun a : α => p a = true) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2] at h1; cases h1
  have hunion : (Finset.univ.filter fun a : α => (!p a) = true) ∪
      (Finset.univ.filter fun a : α => p a = true) = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases p a <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Complement counting identity: `acceptCount (!R) + acceptCount R = 2 ^ r`. -/
theorem acceptCount_compl (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptCount (fun u c => !R u c) x r + acceptCount R x r = 2 ^ r := by
  simpa [acceptCount] using card_filter_add_compl (fun i : Fin (2 ^ r) => R x (wordOfFin r i))

/-- Extensional congruence for `acceptCount`. -/
theorem acceptCount_congr {R₁ R₂ : Word → Word → Bool} {x : Word} {r : Nat}
    (h : ∀ c : Word, c.length = r → R₁ x c = R₂ x c) :
    acceptCount R₁ x r = acceptCount R₂ x r := by
  simp only [acceptCount]
  congr 1
  ext i
  simp [h (wordOfFin r i) (wordOfFin_length r i)]

/-- Concrete deterministic polynomial time `P`, grounded in `CorePolyTimeFn`. -/
def InP (L : Lang) : Prop :=
  CorePolyTimeFn (fun x : Word => [L x])

/-- Exact equivalence between `InP` and physical clocked `BinaryMachine` `InBM_P`. -/
theorem inP_iff_inBM_P (L : Lang) :
    InP L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- Concrete nondeterministic polynomial time `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (m : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = true ↔
      ∃ y : Word, y.length = m.eval x.length ∧ V (pairWord x y) = true

/-- Concrete second level of the polynomial hierarchy `Σ₂^P`. -/
def InSigma2 (L : Lang) : Prop :=
  ∃ (m₁ m₂ : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length = m₁.eval x.length ∧
        ∀ v : Word, v.length = m₂.eval x.length → V (pairWord x (pairWord u v)) = true

/-- Concrete third level of the polynomial hierarchy `Σ₃^P`. -/
def InSigma3 (L : Lang) : Prop :=
  ∃ (m₁ m₂ m₃ : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length = m₁.eval x.length ∧
        ∀ v : Word, v.length = m₂.eval x.length →
          ∃ w : Word, w.length = m₃.eval x.length ∧
            V (pairWord x (pairWord u (pairWord v w))) = true

/-- Concrete fourth level of the polynomial hierarchy `Σ₄^P`. -/
def InSigma4 (L : Lang) : Prop :=
  ∃ (m₁ m₂ m₃ m₄ : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length = m₁.eval x.length ∧
        ∀ v : Word, v.length = m₂.eval x.length →
          ∃ w : Word, w.length = m₃.eval x.length ∧
            ∀ z : Word, z.length = m₄.eval x.length →
              V (pairWord x (pairWord u (pairWord v (pairWord w z)))) = true

/-- Concrete probabilistic polynomial time `PP` (strict majority `> 2 ^ (r - 1)` accepting coins
out of `2 ^ r`, equivalently `2 * acceptCount > 2 ^ r`). -/
def InPP (L : Lang) : Prop :=
  ∃ (r : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word,
      L x = true ↔
        2 ^ (r.eval x.length) < acceptCount (fun u c => V (pairWord u c)) x (r.eval x.length + 1)

/-- Concrete Merlin–Arthur class `MA` (`≥ 2/3` completeness vs `≤ 1/3` soundness). -/
def InMA (L : Lang) : Prop :=
  ∃ (w r : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word,
      (L x = true → ∃ y : Word, y.length = w.eval x.length ∧
        2 * 2 ^ (r.eval x.length) ≤
          3 * acceptCount (fun u c => V (pairWord u (pairWord y c))) x (r.eval x.length)) ∧
      (L x = false → ∀ y : Word, y.length = w.eval x.length →
        3 * acceptCount (fun u c => V (pairWord u (pairWord y c))) x (r.eval x.length) ≤
          2 ^ (r.eval x.length))

/-- Concrete counting-oracle class `P^{#P}` (represented via `CorePolyTimeFn` many-one reduction
to exact `#P` threshold counting `acceptCount V u r ≥ t`). -/
def InPSharpP (L : Lang) : Prop :=
  ∃ (r : PolyExpr) (V : Lang) (tFn : Word → Word),
    InP V ∧ CorePolyTimeFn tFn ∧
    ∀ x : Word,
      L x = true ↔
        natOfWord (tFn x) ≤ acceptCount (fun u c => V (pairWord u c)) x (r.eval x.length)

/-- Every `InP` language belongs to `InNP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  refine ⟨.const 0, fun p => L (fstWord p), core_comp hL core_fst, fun x => ?_⟩
  constructor
  · intro h; exact ⟨[], rfl, by simpa [fstWord_pairWord] using h⟩
  · rintro ⟨_, _, h⟩; simpa [fstWord_pairWord] using h

/-- Every `InNP` language belongs to `InMA` (using `0` random coins: probability `1 ≥ 2/3` vs `0 ≤ 1/3`). -/
theorem inNP_subset_inMA {L : Lang} (hL : InNP L) : InMA L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  refine ⟨m, .const 0, fun p => V (pairWord (fstWord p) (fstWord (sndWord p))),
    core_comp hV (core_pair core_fst (core_fst_of core_snd)), fun x => ?_⟩
  have hcnt : ∀ y : Word,
      acceptCount (fun u c => V (pairWord (fstWord (pairWord u (pairWord y c)))
        (fstWord (sndWord (pairWord u (pairWord y c)))))) x 0 =
      if V (pairWord x y) = true then 1 else 0 := by
    intro y; simp only [acceptCount, fstWord_pairWord, sndWord_pairWord]
    cases hVy : V (pairWord x y) <;> simp [Finset.filter_true, Finset.filter_false]
  constructor
  · intro hLx
    rcases (hspec x).mp hLx with ⟨y, hy, hVy⟩
    refine ⟨y, hy, ?_⟩
    simp only [PolyExpr.eval, hcnt, hVy, ↓reduceIte]; omega
  · intro hLx y hy
    have hVy : V (pairWord x y) = false := by
      cases h : V (pairWord x y)
      · rfl
      · exfalso
        have ht := (hspec x).mpr ⟨y, hy, h⟩
        rw [hLx] at ht; cases ht
    simp only [PolyExpr.eval, hcnt, hVy, Bool.false_eq_true, ↓reduceIte]; omega

/-- Every `InSigma3` language belongs to `InSigma4` (dummy universal quantifier of length `0`). -/
theorem inSigma3_subset_inSigma4 {L : Lang} (hL : InSigma3 L) : InSigma4 L := by
  rcases hL with ⟨m₁, m₂, m₃, V, hV, hspec⟩
  let V' : Lang := fun p =>
    let x := fstWord p; let r1 := sndWord p; let u := fstWord r1; let r2 := sndWord r1
    let v := fstWord r2; let w := fstWord (sndWord r2)
    V (pairWord x (pairWord u (pairWord v w)))
  have hV' : InP V' :=
    core_comp hV (core_pair core_fst
      (core_pair (core_fst_of core_snd)
        (core_pair (core_fst_of (core_snd_of core_snd))
          (core_fst_of (core_snd_of (core_snd_of core_snd))))))
  refine ⟨m₁, m₂, m₃, .const 0, V', hV', fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨u, hu, hvu⟩
    exact ⟨u, hu, fun v hv => by
      rcases hvu v hv with ⟨w, hw, hVxyz⟩
      exact ⟨w, hw, fun z _ => by simpa [V', fstWord_pairWord, sndWord_pairWord] using hVxyz⟩⟩
  · rintro ⟨u, hu, hvu⟩
    exact ⟨u, hu, fun v hv => by
      rcases hvu v hv with ⟨w, hw, hVz⟩
      exact ⟨w, hw, by simpa [V', fstWord_pairWord, sndWord_pairWord] using hVz [] rfl⟩⟩

/-- Bridge from `InNP` to physical clocked `UniversalMachineNKt.InBM_NP`, enabling direct use of
the constructive Cook–Levin reduction `PolyTimeTransducerBridge.inBM_NP_cookLevin_reduction`. -/
theorem inNP_implies_inBM_NP {L : Lang} (hL : InNP L) :
    PNP.UniversalMachineNKt.InBM_NP L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  rcases m.exists_stdBound with ⟨cw, kw, hcw⟩
  -- For any `z = x ++ w` with `w.length = cw * (x.length + 1) ^ kw`, `x.length` is the unique
  -- `n ≤ z.length` satisfying `n + cw * (n + 1) ^ kw = z.length`.
  let checkN : Word → Word → Bool := fun nU z =>
    (nU ++ unaryWord (cw * (nU.length + 1) ^ kw)) == unaryWord z.length
  let scanStep : Word → Word → Word := fun st z =>
    let curU := fstWord st; let found := sndWord st
    if checkN curU z then pairWord (true :: curU) curU
    else pairWord (true :: curU) found
  let findSplit : Word → Word := fun z =>
    sndWord (Nat.repeat (fun st => scanStep st z) (z.length + 1) (pairWord [] []))
  have hcheckCore : CorePolyTimeFn (fun p => [checkN (fstWord p) (sndWord p)]) := by
    have hpoly : CorePolyTimeFn (fun p => unaryWord (cw * ((fstWord p).length + 1) ^ kw)) :=
      (core_comp (core_polyExpr_unary (PolyExpr.stdBound cw kw)) core_fst).of_eq fun p => by
        simp [PolyExpr.eval_stdBound]
    exact core_eq (core_append core_fst hpoly) (core_toUnaryLen core_snd)
  have hscanStepCore : CorePolyTimeFn (fun p => scanStep (fstWord p) (sndWord p)) := by
    have hst := core_fst; have hz := core_snd; have hcur := core_fst_of hst; have hfound := core_snd_of hst
    have hcond := core_comp hcheckCore (core_pair hcur hz)
    have hcond' : CorePolyTimeFn (fun p => [checkN (fstWord (fstWord p)) (sndWord p)]) :=
      hcond.of_eq fun p => by simp [fstWord_pairWord, sndWord_pairWord]
    exact (core_iteBool hcond' (core_pair (core_consBit_of hcur true) hcur)
      (core_pair (core_consBit_of hcur true) hfound)).of_eq fun _ => rfl
  have hscanLen : ∀ (z : Word) (k : Nat),
      ∃ found, Nat.repeat (fun st => scanStep st z) k (pairWord [] []) =
        pairWord (List.replicate k true) found ∧ found.length ≤ k := by
    intro z k
    induction k with
    | zero => exact ⟨[], rfl, Nat.le_refl 0⟩
    | succ k ih =>
        rcases ih with ⟨found, hres, hlen⟩
        have hstep : Nat.repeat (fun st => scanStep st z) (k + 1) (pairWord [] []) =
            scanStep (Nat.repeat (fun st => scanStep st z) k (pairWord [] [])) z := rfl
        rw [hstep, hres]; simp only [scanStep, fstWord_pairWord, sndWord_pairWord]
        by_cases hc : checkN (List.replicate k true) z = true
        · refine ⟨List.replicate k true, ?_, by simp⟩
          simp [hc, List.replicate_succ]
        · refine ⟨found, ?_, by omega⟩
          simp [hc, List.replicate_succ]
  have hfindCore : CorePolyTimeFn findSplit := by
    have hloop := core_natRepeat_bounded (fuelFn := fun z => true :: z)
      (initFn := fun _ => pairWord [] []) (stepFn := scanStep)
      (core_consBit_of core_id true) (core_const (pairWord [] [])) hscanStepCore 4 1
      (fun u k hk => by
        rcases hscanLen u k with ⟨found, hres, hlen⟩
        rw [hres, pairWord_length, List.length_replicate]
        simp only [List.length_cons] at hk
        nlinarith)
    exact (core_snd_of hloop).of_eq fun z => by simp [findSplit]
  have hfindSpec : ∀ (x w : Word), w.length = cw * (x.length + 1) ^ kw →
      (findSplit (x ++ w)).length = x.length := by
    intro x w hw
    let z := x ++ w
    have hzLen : z.length = x.length + cw * (x.length + 1) ^ kw := by simp [z, hw]
    have huniq : ∀ j : Nat, checkN (List.replicate j true) z = true ↔ j = x.length := by
      intro j; simp only [checkN, beq_iff_eq]
      constructor
      · intro h
        have hlenEq := congrArg List.length h
        simp only [List.length_append, List.length_replicate, unaryWord_length, hzLen] at hlenEq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hp : cw * (j + 1) ^ kw ≤ cw * (x.length + 1) ^ kw :=
            Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw)
          omega
        · have hp : cw * (x.length + 1) ^ kw ≤ cw * (j + 1) ^ kw :=
            Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw)
          omega
      · rintro rfl
        simp only [unaryWord, ← List.replicate_add, List.length_replicate, hzLen]
    have hiter : ∀ k : Nat, k ≤ z.length + 1 →
        (sndWord (Nat.repeat (fun st => scanStep st z) k (pairWord [] []))).length =
          if x.length < k then x.length else 0 := by
      intro k hk
      induction k with
      | zero => simp [Nat.repeat, sndWord_pairWord]
      | succ k ih =>
          rcases hscanLen z k with ⟨found, hres, _⟩
          have hih := ih (by omega)
          rw [hres, sndWord_pairWord] at hih
          have hstep : Nat.repeat (fun st => scanStep st z) (k + 1) (pairWord [] []) =
              scanStep (Nat.repeat (fun st => scanStep st z) k (pairWord [] [])) z := rfl
          rw [hstep, hres]; simp only [scanStep, fstWord_pairWord, sndWord_pairWord]
          by_cases hkx : k = x.length
          · have hc : checkN (List.replicate k true) z = true := (huniq k).mpr hkx
            rw [hc]; simp only [↓reduceIte, sndWord_pairWord, List.length_replicate, hkx, Nat.lt_succ_self]
          · have hc : checkN (List.replicate k true) z = false := by
              cases h : checkN (List.replicate k true) z
              · rfl
              · exact absurd ((huniq k).mp h) hkx
            simp only [hc, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord, hih]
            by_cases hlt : x.length < k
            · have : x.length < k + 1 := by omega
              simp [hlt, this]
            · have : ¬ (x.length < k + 1) := by omega
              simp [hlt, this]
    have hltz : x.length < z.length + 1 := by omega
    have hf := hiter (z.length + 1) (Nat.le_refl _)
    simpa only [findSplit, hltz, ↓reduceIte] using hf
  -- Combined `InBM_P` decider on `z = x ++ w`: split into `x = z.take n`, `w' = (z.drop n).take (m.eval n)`.
  let decL : Lang := fun z =>
    let x := z.take (findSplit z).length; let w := (z.drop (findSplit z).length).take (m.eval x.length)
    V (pairWord x w)
  have hdecCore : CorePolyTimeFn (fun z => [decL z]) := by
    have hx := core_takeLen core_id hfindCore; have hm := core_comp (core_polyExpr_unary m) hx
    have hw := core_takeLen (core_dropLen core_id hfindCore) hm
    exact (core_comp hV (core_pair hx hw)).of_eq fun z => by
      simp [decL, unaryWord_length]
  have hdecP : PNP.SATCertificate.InP decL :=
    (inBM_P_iff_satInP decL).mp ((inBM_P_iff_corePolyTimeFn_singleton decL).mpr hdecCore)
  rcases hdecP with ⟨prog, ct, kt, hprog⟩
  -- Clock polynomial upper bound `ct * ((n + cw * (n + 1)^kw) + 1)^kt ≤ ct' * (n + 1)^kt'`.
  let C1 := cw + 2; let D1 := max kw 1
  have hlenBound : ∀ n : Nat, (n + cw * (n + 1) ^ kw) + 1 ≤ C1 * (n + 1) ^ D1 := by
    intro n; have hpos : 1 ≤ n + 1 := Nat.succ_pos _
    have h1 : n + 1 ≤ (n + 1) ^ D1 := Nat.le_self_pow (by omega) (n + 1)
    have h2 : (n + 1) ^ kw ≤ (n + 1) ^ D1 := Nat.pow_le_pow_right hpos (le_max_left _ _)
    have h3 : cw * (n + 1) ^ kw ≤ cw * (n + 1) ^ D1 := Nat.mul_le_mul_left cw h2; dsimp only [C1]; nlinarith
  refine (PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mpr
    ⟨prog, cw, kw, ct * C1 ^ kt, D1 * kt, fun x => ?_⟩
  have hmono : ∀ (w : Word), w.length = cw * (x.length + 1) ^ kw →
      PNP.BinaryMachine.evaluate prog (x ++ w) (ct * C1 ^ kt * (x.length + 1) ^ (D1 * kt)) =
        some (decL (x ++ w)) := by
    intro w hw
    have htLe : ct * ((x ++ w).length + 1) ^ kt ≤ ct * C1 ^ kt * (x.length + 1) ^ (D1 * kt) := by
      have hlen : (x ++ w).length + 1 ≤ C1 * (x.length + 1) ^ D1 := by
        simpa [List.length_append, hw] using hlenBound x.length
      calc
        ct * ((x ++ w).length + 1) ^ kt ≤ ct * (C1 * (x.length + 1) ^ D1) ^ kt :=
          Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hlen kt)
        _ = ct * C1 ^ kt * (x.length + 1) ^ (D1 * kt) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    rcases (PNP.BinaryMachine.evaluate_spec prog (x ++ w) _ _).mp (hprog (x ++ w)) with
      ⟨t, ht, final, hexec, hhalt⟩
    exact (PNP.BinaryMachine.evaluate_spec prog (x ++ w) _ _).mpr
      ⟨t, Nat.le_trans ht htLe, final, hexec, hhalt⟩
  rw [hspec x]
  constructor
  · rintro ⟨y, hy, hVy⟩
    let pad := List.replicate (cw * (x.length + 1) ^ kw - y.length) false; let w := y ++ pad
    have hyle : y.length ≤ cw * (x.length + 1) ^ kw := by rw [hy]; exact hcw x.length
    have hwLen : w.length = cw * (x.length + 1) ^ kw := by simp [w, pad]; omega
    refine ⟨w, hwLen, ?_⟩
    rw [hmono w hwLen]; have hfs := hfindSpec x w hwLen
    have hxEq : (x ++ w).take (findSplit (x ++ w)).length = x := by rw [hfs, List.take_left]
    have hwEq : ((x ++ w).drop (findSplit (x ++ w)).length).take (m.eval x.length) = y := by
      rw [hfs, List.drop_left]; simp only [w]; rw [← hy, List.take_left]
    simp only [decL, hxEq, hwEq, hVy]
  · rintro ⟨w, hwLen, hev⟩
    rw [hmono w hwLen] at hev
    have hdecTrue : decL (x ++ w) = true := Option.some.inj hev
    have hfs := hfindSpec x w hwLen
    have hxEq : (x ++ w).take (findSplit (x ++ w)).length = x := by rw [hfs, List.take_left]
    let y := ((x ++ w).drop (findSplit (x ++ w)).length).take (m.eval x.length)
    have hyLen : y.length = m.eval x.length := by
      simp only [y, hfs, List.drop_left, List.length_take, hwLen]; exact Nat.min_eq_left (hcw x.length)
    refine ⟨y, hyLen, ?_⟩
    change V (pairWord ((x ++ w).take (findSplit (x ++ w)).length)
      (((x ++ w).drop (findSplit (x ++ w)).length).take
        (m.eval ((x ++ w).take (findSplit (x ++ w)).length).length))) = true at hdecTrue
    rwa [hxEq] at hdecTrue

/-! ## Section 4: Flagship Theorem 1 — Unconditional `MA ⊆ PP` (`vino05_ma_subset_pp`) -/

/-- Counts how many of the `t` chunks of length `r` in `c` satisfy `R x chunk = true`. -/
def chunkHits (R : Word → Word → Bool) (x c : Word) (r t : Nat) : Nat :=
  (Finset.univ.filter fun j : Fin t => R x (sliceChunk c r j.val) = true).card

/-- Odd-majority amplification predicate over `2 * u + 1` independent `r`-bit coin chunks. -/
def oddMajPred (R : Word → Word → Bool) (r u : Nat) (x c : Word) : Bool :=
  decide (u + 1 ≤ chunkHits R x c r (2 * u + 1))

/-- Product-of-sums identity for independent trials over `Fin t → Fin N`. -/
theorem sum_prod_fin_pow {N : Nat} (t : Nat) (g : Fin N → Nat) :
    (∑ f : Fin t → Fin N, ∏ j : Fin t, g (f j)) = (∑ a : Fin N, g a) ^ t := by
  simpa [Fintype.piFinset_univ] using (Fintype.sum_pow (fun a : Fin N => g a) t).symm

/-- Pure-`Nat` MGF bound for odd-majority amplification: if `3 * acceptCount R x r ≤ 2 ^ r`, then
`3 ^ (2 * u + 1) * 2 ^ (u + 1) * acceptCount (oddMajPred R r u) x ((2 * u + 1) * r) ≤
  4 ^ (2 * u + 1) * (2 ^ r) ^ (2 * u + 1)`. -/
theorem oddMaj_mgf_nat (R : Word → Word → Bool) (x : Word) (r u : Nat)
    (hlo : 3 * acceptCount R x r ≤ 2 ^ r) :
    3 ^ (2 * u + 1) * 2 ^ (u + 1) * acceptCount (oddMajPred R r u) x ((2 * u + 1) * r) ≤
      4 ^ (2 * u + 1) * (2 ^ r) ^ (2 * u + 1) := by
  let t := 2 * u + 1; let e := tupleFinEquiv r t
  let g : Fin (2 ^ r) → Nat := fun a => if R x (wordOfFin r a) = true then 2 else 1
  have hsumG : ∑ a : Fin (2 ^ r), g a = 2 ^ r + acceptCount R x r := by
    have hsplit : ∀ a : Fin (2 ^ r),
        g a = 1 + (if R x (wordOfFin r a) = true then 1 else 0) := by
      intro a; simp only [g]; split_ifs <;> omega
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
    rfl
  have hprodPow : ∀ f : Fin t → Fin (2 ^ r),
      ∏ j : Fin t, g (f j) = 2 ^ (Finset.univ.filter fun j : Fin t => R x (wordOfFin r (f j)) = true).card := by
    intro f
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin t))
      (fun j => R x (wordOfFin r (f j)) = true) (fun j => g (f j))
    rw [← hsplit]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => R x (wordOfFin r (f j)) = true), g (f j) =
        2 ^ (Finset.univ.filter fun j : Fin t => R x (wordOfFin r (f j)) = true).card := by
      trans (∏ _j ∈ Finset.univ.filter (fun j : Fin t => R x (wordOfFin r (f j)) = true), (2 : Nat))
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter] at hj
        simp [g, hj.2]
      · simp
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => ¬(R x (wordOfFin r (f j)) = true)), g (f j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp only [Finset.mem_filter] at hj
      simp [g, hj.2]
    rw [h1, h2, Nat.mul_one]
  have hcardEq : acceptCount (oddMajPred R r u) x (t * r) =
      (Finset.univ.filter fun f : Fin t → Fin (2 ^ r) =>
        u + 1 ≤ (Finset.univ.filter fun j : Fin t => R x (wordOfFin r (f j)) = true).card).card := by
    simp only [acceptCount, oddMajPred, decide_eq_true_eq]
    refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_) (fun i₁ _ i₂ _ h => e.injective h)
      (fun f hf => ⟨e.symm f, ?_, e.apply_symm_apply f⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hch : chunkHits R x (wordOfFin (t * r) i) r t =
          (Finset.univ.filter fun j : Fin t => R x (wordOfFin r (e i j)) = true).card := by
        simp only [chunkHits]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [sliceChunk_wordOfFin_tupleFinEquiv]
      rwa [← hch]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hch : chunkHits R x (wordOfFin (t * r) (e.symm f)) r t =
          (Finset.univ.filter fun j : Fin t => R x (wordOfFin r (f j)) = true).card := by
        simp only [chunkHits]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [sliceChunk_wordOfFin_tupleFinEquiv, Equiv.apply_symm_apply]
      rwa [hch]
  have hmarkov : 2 ^ (u + 1) * acceptCount (oddMajPred R r u) x (t * r) ≤
      (2 ^ r + acceptCount R x r) ^ t := by
    rw [hcardEq, ← hsumG, ← sum_prod_fin_pow t g]
    let S := Finset.univ.filter fun f : Fin t → Fin (2 ^ r) =>
      u + 1 ≤ (Finset.univ.filter fun j : Fin t => R x (wordOfFin r (f j)) = true).card
    calc
      2 ^ (u + 1) * S.card = ∑ _f ∈ S, 2 ^ (u + 1) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ f ∈ S, ∏ j : Fin t, g (f j) := by
        refine Finset.sum_le_sum fun f hf => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rw [hprodPow f]; exact Nat.pow_le_pow_right (by omega) hf
      _ ≤ ∑ f : Fin t → Fin (2 ^ r), ∏ j : Fin t, g (f j) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h3le : 3 * (2 ^ r + acceptCount R x r) ≤ 4 * 2 ^ r := by omega
  calc
    3 ^ t * 2 ^ (u + 1) * acceptCount (oddMajPred R r u) x (t * r)
        = 3 ^ t * (2 ^ (u + 1) * acceptCount (oddMajPred R r u) x (t * r)) := by ring
    _ ≤ 3 ^ t * (2 ^ r + acceptCount R x r) ^ t := Nat.mul_le_mul_left _ hmarkov
    _ = (3 * (2 ^ r + acceptCount R x r)) ^ t := (Nat.mul_pow _ _ _).symm
    _ ≤ (4 * 2 ^ r) ^ t := Nat.pow_le_pow_left h3le t
    _ = 4 ^ t * (2 ^ r) ^ t := Nat.mul_pow _ _ _

/-- Pure-`Nat` exponential decay: for `u = 6 * k`, `2 ^ k * acceptCount (oddMajPred R r u) < 2 ^ ((2*u+1)*r)`. -/
theorem oddMaj_error_lt_pow (R : Word → Word → Bool) (x : Word) (r k : Nat)
    (hlo : 3 * acceptCount R x r ≤ 2 ^ r) :
    2 ^ k * acceptCount (oddMajPred R r (6 * k)) x ((2 * (6 * k) + 1) * r) <
      2 ^ ((2 * (6 * k) + 1) * r) := by
  let u := 6 * k; let t := 2 * u + 1
  have hmgf := oddMaj_mgf_nat R x r u hlo
  have hpowN : (2 ^ r) ^ t = 2 ^ (t * r) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hpowN] at hmgf
  -- Compare `3^t * 2^(u+1) = 6 * 18^u` vs `4^t = 4 * 16^u`, and `2 * 8^6 < 9^6` (`524288 < 531441`).
  have h89 : 2 * 8 ^ 6 ≤ 9 ^ 6 := by decide
  have h89k : 2 ^ k * 8 ^ (6 * k) ≤ 9 ^ (6 * k) := by
    calc
      2 ^ k * 8 ^ (6 * k) = 2 ^ k * (8 ^ 6) ^ k := by rw [Nat.pow_mul]
      _ = (2 * 8 ^ 6) ^ k := (Nat.mul_pow _ _ _).symm
      _ ≤ (9 ^ 6) ^ k := Nat.pow_le_pow_left h89 k
      _ = 9 ^ (6 * k) := (Nat.pow_mul _ _ _).symm
  have h4t : 4 ^ t = 4 * 2 ^ u * 8 ^ u := by
    dsimp only [t]; rw [Nat.pow_succ, Nat.pow_mul]
    have : 4 ^ 2 = 2 * 8 := by decide
    rw [this, Nat.mul_pow]; ring
  have h3t : 3 ^ t * 2 ^ (u + 1) = 6 * 2 ^ u * 9 ^ u := by
    dsimp only [t]
    have hpow : 3 ^ (2 * u + 1) * 2 ^ (u + 1) = 6 * (3 ^ 2 * 2) ^ u := by
      calc
        3 ^ (2 * u + 1) * 2 ^ (u + 1) = (3 ^ 2) ^ u * 3 * (2 ^ u * 2) := by
          rw [Nat.pow_succ 3 (2 * u), Nat.pow_mul 3 2 u, Nat.pow_succ 2 u]
        _ = 6 * ((3 ^ 2) ^ u * 2 ^ u) := by ring
        _ = 6 * (3 ^ 2 * 2) ^ u := by rw [Nat.mul_pow]
    have h18 : 3 ^ 2 * 2 = 2 * 9 := by decide
    rw [hpow, h18, Nat.mul_pow]; ring
  have hpos : 0 < 2 ^ (t * r) := Nat.two_pow_pos _
  have hcmp : 2 ^ k * 4 ^ t < 3 ^ t * 2 ^ (u + 1) := by
    rw [h4t, h3t]
    have hmul : 2 ^ k * (4 * 2 ^ u * 8 ^ u) = 4 * 2 ^ u * (2 ^ k * 8 ^ u) := by ring
    rw [hmul]
    have hle : 4 * 2 ^ u * (2 ^ k * 8 ^ u) ≤ 4 * 2 ^ u * 9 ^ u :=
      Nat.mul_le_mul_left _ h89k
    have h9pos : 0 < 2 ^ u * 9 ^ u := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by omega)); nlinarith
  have hfin : 3 ^ t * 2 ^ (u + 1) * (2 ^ k * acceptCount (oddMajPred R r u) x (t * r)) <
      3 ^ t * 2 ^ (u + 1) * 2 ^ (t * r) := by
    calc
      3 ^ t * 2 ^ (u + 1) * (2 ^ k * acceptCount (oddMajPred R r u) x (t * r))
          = 2 ^ k * (3 ^ t * 2 ^ (u + 1) * acceptCount (oddMajPred R r u) x (t * r)) := by ring
      _ ≤ 2 ^ k * (4 ^ t * 2 ^ (t * r)) := Nat.mul_le_mul_left _ hmgf
      _ = (2 ^ k * 4 ^ t) * 2 ^ (t * r) := by ring
      _ < (3 ^ t * 2 ^ (u + 1)) * 2 ^ (t * r) := Nat.mul_lt_mul_of_pos_right hcmp hpos
  exact Nat.lt_of_mul_lt_mul_left hfin

/-- Dual completeness amplification: if `2 * 2 ^ r ≤ 3 * acceptCount R x r`, then
`2 ^ k * (2 ^ ((2*u+1)*r) - acceptCount (oddMajPred R r u)) < 2 ^ ((2*u+1)*r)` (for `u = 6 * k`). -/
theorem oddMaj_yes_gt_pow (R : Word → Word → Bool) (x : Word) (r k : Nat)
    (hhi : 2 * 2 ^ r ≤ 3 * acceptCount R x r) :
    (2 ^ k - 1) * 2 ^ ((2 * (6 * k) + 1) * r) <
      2 ^ k * acceptCount (oddMajPred R r (6 * k)) x ((2 * (6 * k) + 1) * r) := by
  let u := 6 * k; let t := 2 * u + 1
  have hcomp := acceptCount_compl R x r
  have hlo : 3 * acceptCount (fun v c => !R v c) x r ≤ 2 ^ r := by omega
  have herr := oddMaj_error_lt_pow (fun v c => !R v c) x r k hlo
  have hdual : ∀ c : Word, oddMajPred (fun v w => !R v w) r u x c = !oddMajPred R r u x c := by
    intro c
    have hsum : (Finset.univ.filter fun j : Fin (2 * u + 1) => (!R x (sliceChunk c r j.val)) = true).card +
        (Finset.univ.filter fun j : Fin (2 * u + 1) => R x (sliceChunk c r j.val) = true).card = 2 * u + 1 := by
      simpa using card_filter_add_compl (fun j : Fin (2 * u + 1) => R x (sliceChunk c r j.val))
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true']; unfold oddMajPred chunkHits; dsimp only; rw [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  have hcntDual : acceptCount (oddMajPred (fun v w => !R v w) r u) x (t * r) =
      acceptCount (fun v c => !oddMajPred R r u v c) x (t * r) :=
    acceptCount_congr fun c _ => hdual c
  rw [hcntDual] at herr
  have hcompT := acceptCount_compl (oddMajPred R r u) x (t * r)
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hmulSub : (2 ^ k - 1) * 2 ^ (t * r) + 2 ^ (t * r) = 2 ^ k * 2 ^ (t * r) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel h2k]
  nlinarith

/-- Certified `CorePolyTimeFn` computability of `oddMajPred` for polynomial chunk count and width. -/
theorem core_oddMajPred {V : Lang} (hV : InP V) {xFn cFn rFn uFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hc : CorePolyTimeFn cFn)
    (hr : CorePolyTimeFn rFn) (hu : CorePolyTimeFn uFn) :
    CorePolyTimeFn (fun p =>
      [oddMajPred (fun u c => V (pairWord u c)) (rFn p).length (uFn p).length (xFn p) (cFn p)]) := by
  rcases core_length_bound hu with ⟨cU, kU, hU⟩
  let tFn : Word → Word := fun p => true :: (uFn p ++ uFn p)
  have htFn : CorePolyTimeFn tFn := core_consBit_of (core_append hu hu) true
  let step : Word → Word → Word := fun st p =>
    let jU := fstWord st; let hitsU := sndWord st
    let ch := sliceChunk (cFn p) (rFn p).length jU.length; let ok := V (pairWord (xFn p) ch)
    pairWord (true :: jU) (if ok then true :: hitsU else hitsU)
  have hstep : CorePolyTimeFn (fun q => step (fstWord q) (sndWord q)) := by
    have hst := core_fst; have hp := core_snd; have hjU := core_fst_of hst; have hhits := core_snd_of hst
    have hch := core_sliceChunk (core_comp hc hp) (core_comp hr hp) hjU
    have hok := core_comp hV (core_pair (core_comp hx hp) hch)
    have hnextHits := core_iteBool hok (core_consBit_of hhits true) hhits
    exact (core_pair (core_consBit_of hjU true) hnextHits).of_eq fun _ => rfl
  have hrep : ∀ (p : Word) (k : Nat),
      ∃ hitsU : Word,
        Nat.repeat (fun st => step st p) k (pairWord [] []) =
          pairWord (List.replicate k true) hitsU ∧
        hitsU.length =
          (Finset.univ.filter fun j : Fin k =>
            V (pairWord (xFn p) (sliceChunk (cFn p) (rFn p).length j.val)) = true).card := by
    intro p k
    induction k with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ k ih =>
        rcases ih with ⟨hitsU, hres, hlen⟩
        have hstep : Nat.repeat (fun st => step st p) (k + 1) (pairWord [] []) =
            step (Nat.repeat (fun st => step st p) k (pairWord [] [])) p := rfl
        rw [hstep, hres]; simp only [step, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        let ok := V (pairWord (xFn p) (sliceChunk (cFn p) (rFn p).length k))
        refine ⟨if ok then true :: hitsU else hitsU, ?_, ?_⟩
        · simp [List.replicate_succ, ok]
        · have hsplit :
              (Finset.univ.filter fun j : Fin (k + 1) =>
                V (pairWord (xFn p) (sliceChunk (cFn p) (rFn p).length j.val)) = true).card =
              (Finset.univ.filter fun j : Fin k =>
                V (pairWord (xFn p) (sliceChunk (cFn p) (rFn p).length j.val)) = true).card +
              (if ok = true then 1 else 0) := by
            simp only [Finset.card_filter]; rw [Fin.sum_univ_castSucc]; rfl
          rw [hsplit, ← hlen]
          cases ok <;> simp
  have hloop := core_natRepeat_bounded (fuelFn := tFn) (initFn := fun _ => pairWord [] [])
    (stepFn := step) htFn (core_const (pairWord [] [])) hstep (6 * cU + 4) kU
    (fun p k hk => by
      rcases hrep p k with ⟨hitsU, hres, hlen⟩
      rw [hres, pairWord_length, List.length_replicate, hlen]
      have hcardLe : (Finset.univ.filter fun j : Fin k =>
          V (pairWord (xFn p) (sliceChunk (cFn p) (rFn p).length j.val)) = true).card ≤ k := by
        calc
          _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
          _ = k := by simp
      have hkLe : k ≤ 2 * (uFn p).length + 1 := by
        simp only [tFn, List.length_cons, List.length_append] at hk; omega
      have h1p : 1 ≤ (p.length + 1) ^ kU := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have := hU p
      nlinarith)
  have hhits : CorePolyTimeFn (fun p => sndWord (Nat.repeat (fun st => step st p) (tFn p).length (pairWord [] []))) :=
    core_snd_of hloop
  -- `u + 1 ≤ hits.length` iff `!(hits.drop u).isEmpty`.
  have hcmp := core_notBool (core_isNil_of (core_dropLen hhits hu))
  refine hcmp.of_eq fun p => ?_
  have htLen : (tFn p).length = 2 * (uFn p).length + 1 := by
    simp only [tFn, List.length_cons, List.length_append]; omega
  rcases hrep p (tFn p).length with ⟨hitsU, hres, hlen⟩
  change [!((sndWord (Nat.repeat (fun st => step st p) (tFn p).length (pairWord [] []))).drop
      (uFn p).length).isEmpty] = _
  rw [hres, sndWord_pairWord]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hdrop : ((!(hitsU.drop (uFn p).length).isEmpty) = true) ↔ (uFn p).length + 1 ≤ hitsU.length := by
    cases hd : hitsU.drop (uFn p).length with
    | nil =>
        have hle : hitsU.length ≤ (uFn p).length := List.drop_eq_nil_iff.mp hd
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff]; omega
    | cons _ _ =>
        have hlenD : 0 < (hitsU.drop (uFn p).length).length := by rw [hd]; simp
        rw [List.length_drop] at hlenD
        simp only [List.isEmpty_cons, Bool.not_false, true_iff]; omega
  rw [hdrop]; simp only [oddMajPred, chunkHits, decide_eq_true_eq]
  have hcardEq : hitsU.length =
      (Finset.univ.filter fun j : Fin (2 * (uFn p).length + 1) =>
        V (pairWord (xFn p) (sliceChunk (cFn p) (rFn p).length j.val)) = true).card := by
    rw [hlen]
    exact Finset.card_bij (fun j _ => ⟨j.val, by omega⟩)
      (fun j hj => by simpa using hj)
      (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.val, by omega⟩, by simpa using hj, rfl⟩)
  rw [hcardEq]

/-- Exact count of pairs `(y, z) ∈ {0,1}^w × {0,1}^{r'}` (with `r' ≥ 1`) satisfying
`!(y.all id && z.headD false)` equals `2 ^ (w + r') - 2 ^ (r' - 1)`. -/
theorem threshold_offset_count (w r' : Nat) (hr' : 1 ≤ r') :
    acceptCount (fun _ c =>
      let y := c.take w; let z := c.drop w
      !(y.all id && z.headD false)) [] (w + r') = 2 ^ (w + r') - 2 ^ (r' - 1) := by
  have hcomp := acceptCount_compl (fun _ c =>
    let y := c.take w; let z := c.drop w
    y.all id && z.headD false) [] (w + r')
  have hbad : acceptCount (fun _ c =>
      let y := c.take w; let z := c.drop w
      y.all id && z.headD false) [] (w + r') = 2 ^ (r' - 1) := by
    have hsplit : r' = 1 + (r' - 1) := by omega
    let eCast : Fin (2 ^ r') ≃ Fin (2 ^ (1 + (r' - 1))) := Equiv.cast (by rw [← hsplit])
    let e := (concatFinEquiv w r').trans
      (Equiv.prodCongr (Equiv.refl _) (eCast.trans (concatFinEquiv 1 (r' - 1))))
    have heWord : ∀ i : Fin (2 ^ (w + r')),
        wordOfFin (w + r') i = wordOfFin w (e i).1 ++
          (wordOfFin 1 (e i).2.1 ++ wordOfFin (r' - 1) (e i).2.2) := by
      intro i; rw [wordOfFin_splitFin w r' i]
      congr 1
      have h2 := wordOfFin_splitFin 1 (r' - 1) (eCast (splitFin w r' i).2)
      rw [wordOfFin_cast hsplit] at h2
      exact h2
    have hcard : acceptCount (fun _ c => (c.take w).all id && (c.drop w).headD false) [] (w + r') =
        (Finset.univ.filter fun q : Fin (2 ^ w) × (Fin (2 ^ 1) × Fin (2 ^ (r' - 1))) =>
          (wordOfFin w q.1).all id = true ∧ (wordOfFin 1 q.2.1).headD false = true).card := by
      simp only [acceptCount]
      refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_) (fun _ _ _ _ h => e.injective h)
        (fun q hq => ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hi ⊢
        rw [heWord i] at hi
        have ht : (wordOfFin w (e i).1 ++ (wordOfFin 1 (e i).2.1 ++ wordOfFin (r' - 1) (e i).2.2)).take w =
            wordOfFin w (e i).1 := by
          rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have hd : (wordOfFin w (e i).1 ++ (wordOfFin 1 (e i).2.1 ++ wordOfFin (r' - 1) (e i).2.2)).drop w =
            wordOfFin 1 (e i).2.1 ++ wordOfFin (r' - 1) (e i).2.2 :=
          List.drop_left' (wordOfFin_length w (e i).1)
        rw [ht, hd] at hi
        have hhd : (wordOfFin 1 (e i).2.1 ++ wordOfFin (r' - 1) (e i).2.2).headD false =
            (wordOfFin 1 (e i).2.1).headD false := by
          cases h1w : wordOfFin 1 (e i).2.1 with
          | nil => have := wordOfFin_length 1 (e i).2.1; rw [h1w] at this; simp at this
          | cons b bs => rfl
        rwa [hhd] at hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hq ⊢
        have hw1 := heWord (e.symm q)
        rw [e.apply_symm_apply q] at hw1
        rw [hw1]
        have ht : (wordOfFin w q.1 ++ (wordOfFin 1 q.2.1 ++ wordOfFin (r' - 1) q.2.2)).take w =
            wordOfFin w q.1 := by
          rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have hd : (wordOfFin w q.1 ++ (wordOfFin 1 q.2.1 ++ wordOfFin (r' - 1) q.2.2)).drop w =
            wordOfFin 1 q.2.1 ++ wordOfFin (r' - 1) q.2.2 :=
          List.drop_left' (wordOfFin_length w q.1)
        rw [ht, hd]
        have hhd : (wordOfFin 1 q.2.1 ++ wordOfFin (r' - 1) q.2.2).headD false =
            (wordOfFin 1 q.2.1).headD false := by
          cases h1w : wordOfFin 1 q.2.1 with
          | nil => have := wordOfFin_length 1 q.2.1; rw [h1w] at this; simp at this
          | cons b bs => rfl
        rwa [hhd]
    rw [hcard]
    -- Exactly one `q.1` has all bits `true`, and exactly one `q.2.1` has head bit `true`.
    have hall1 : ∀ a : Fin (2 ^ w),
        (wordOfFin w a).all id = true ↔
          a = finOfWord w (List.replicate w true) List.length_replicate := by
      intro a
      constructor
      · intro ha
        let wa := wordOfFin w a
        have hword : wa = List.replicate w true := by
          apply List.ext_getElem
          · simp [wa]
          · intro idx hi1 hi2
            simp only [List.getElem_replicate]; have hmem : wa[idx] ∈ wa := List.getElem_mem hi1
            simpa using (List.all_eq_true.mp ha) _ hmem
        have hfin : finOfWord w wa (wordOfFin_length w a) =
            finOfWord w (List.replicate w true) List.length_replicate := by
          apply Fin.ext
          simp only [finOfWord, hword]
        simpa [wa, finOfWord_wordOfFin] using hfin
      · rintro rfl
        rw [wordOfFin_finOfWord]; simp
    have hhd1 : ∀ b : Fin (2 ^ 1), (wordOfFin 1 b).headD false = true ↔ b = ⟨1, by decide⟩ := by
      intro b
      rcases b with ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · simp [wordOfFin, wordOfNatLen]
      · simp [wordOfFin, wordOfNatLen]
    have hbij : (Finset.univ.filter fun q : Fin (2 ^ w) × (Fin (2 ^ 1) × Fin (2 ^ (r' - 1))) =>
        (wordOfFin w q.1).all id = true ∧ (wordOfFin 1 q.2.1).headD false = true).card =
        (Finset.univ : Finset (Fin (2 ^ (r' - 1)))).card := by
      refine Finset.card_bij (fun q _ => q.2.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall1, hhd1] at hq₁ hq₂
        cases q₁ with | mk a₁ bc₁ =>
        cases bc₁ with | mk b₁ c₁ =>
        cases q₂ with | mk a₂ bc₂ =>
        cases bc₂ with | mk b₂ c₂ =>
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨hq₁.1.trans hq₂.1.symm, hq₁.2.trans hq₂.2.symm, heq⟩
      · intro k _
        refine ⟨(finOfWord w (List.replicate w true) List.length_replicate, (⟨1, by decide⟩, k)), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, hall1, hhd1, and_self]
    rw [hbij]; simp
  have hcomp' : acceptCount (fun _ c => !((c.take w).all id && (c.drop w).headD false)) [] (w + r') +
      acceptCount (fun _ c => (c.take w).all id && (c.drop w).headD false) [] (w + r') = 2 ^ (w + r') := hcomp
  exact Nat.eq_sub_of_add_eq (hbad ▸ hcomp')

private theorem vino05_pp_split_branch (F₀ F₁ : Word → Bool) (m : Nat) :
    acceptCount (fun _ c => if !(c.headD false) then F₀ c.tail else F₁ c.tail) [] (m + 1) =
      acceptCount (fun _ rest => F₀ rest) [] m + acceptCount (fun _ rest => F₁ rest) [] m := by
  have hm1 : m + 1 = 1 + m := by omega
  let e1Cast : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ (1 + m)) := Equiv.cast (by rw [hm1])
  let e1 : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ 1) × Fin (2 ^ m) := e1Cast.trans (concatFinEquiv 1 m)
  have he1Word : ∀ i : Fin (2 ^ (m + 1)),
      wordOfFin (m + 1) i = wordOfFin 1 (e1 i).1 ++ wordOfFin m (e1 i).2 := by
    intro i; have h := wordOfFin_splitFin 1 m (e1Cast i)
    rw [wordOfFin_cast hm1] at h
    exact h
  let P : Fin (2 ^ 1) × Fin (2 ^ m) → Bool := fun q =>
    if q.1.val = 0 then F₀ (wordOfFin m q.2) else F₁ (wordOfFin m q.2)
  have hbij : acceptCount (fun _ c => if !(c.headD false) then F₀ c.tail else F₁ c.tail) [] (m + 1) =
      (Finset.univ.filter fun q : Fin (2 ^ 1) × Fin (2 ^ m) => P q = true).card := by
    simp only [acceptCount]
    refine Finset.card_bij (fun i _ => e1 i) (fun i hi => ?_) (fun _ _ _ _ h => e1.injective h)
      (fun q hq => ⟨e1.symm q, ?_, e1.apply_symm_apply q⟩)
    · have hword := he1Word i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hword] at hi ⊢
      rcases h01 : (e1 i).1 with ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl <;> simpa [P, h01, wordOfFin, wordOfNatLen] using hi
    · have hword := he1Word (e1.symm q)
      rw [e1.apply_symm_apply q] at hword
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hword] at hq ⊢
      rcases h01 : q.1 with ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl <;> simpa [P, h01, wordOfFin, wordOfNatLen] using hq
  rw [hbij]
  let emb0 : Fin (2 ^ m) ↪ Fin (2 ^ 1) × Fin (2 ^ m) :=
    ⟨fun j => (⟨0, by decide⟩, j), fun _ _ h => congrArg Prod.snd h⟩
  let emb1 : Fin (2 ^ m) ↪ Fin (2 ^ 1) × Fin (2 ^ m) :=
    ⟨fun j => (⟨1, by decide⟩, j), fun _ _ h => congrArg Prod.snd h⟩
  have huniv : (Finset.univ : Finset (Fin (2 ^ 1) × Fin (2 ^ m))) =
      (Finset.univ.map emb0) ∪ (Finset.univ.map emb1) := by
    ext ⟨⟨v, hv⟩, j⟩
    have hv' : v = 0 ∨ v = 1 := by
      have hv2 : v < 2 := hv; omega
    rcases hv' with rfl | rfl
    · rw [Finset.mem_union]
      exact iff_of_true (Finset.mem_univ _) (Or.inl (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    · rw [Finset.mem_union]
      exact iff_of_true (Finset.mem_univ _) (Or.inr (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  have hdisj : Disjoint (Finset.univ.map emb0) (Finset.univ.map emb1) := by
    rw [Finset.disjoint_left]; intro q hq0 hq1
    simp only [Finset.mem_map, Finset.mem_univ, emb0, emb1, true_and] at hq0 hq1
    rcases hq0 with ⟨_, rfl⟩
    rcases hq1 with ⟨_, h⟩
    simp at h
  rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  rfl

private theorem vino05_pp_branch0_count (G : Word → Word → Bool) (w tr : Nat) :
    acceptCount (fun _ rest => G (rest.take w) ((rest.drop w).take tr)) [] (w + (tr + 1)) =
      2 * ∑ yi : Fin (2 ^ w), acceptCount G (wordOfFin w yi) tr := by
  let e2 : Fin (2 ^ (w + (tr + 1))) ≃ Fin (2 ^ w) × (Fin (2 ^ tr) × Fin (2 ^ 1)) :=
    (concatFinEquiv w (tr + 1)).trans (Equiv.prodCongr (Equiv.refl _) (concatFinEquiv tr 1))
  have he2Word : ∀ i : Fin (2 ^ (w + (tr + 1))),
      wordOfFin (w + (tr + 1)) i =
        wordOfFin w (e2 i).1 ++ (wordOfFin tr (e2 i).2.1 ++ wordOfFin 1 (e2 i).2.2) := by
    intro i; rw [wordOfFin_splitFin w (tr + 1) i]
    congr 1
    exact wordOfFin_splitFin tr 1 (splitFin w (tr + 1) i).2
  have hbij : acceptCount (fun _ rest => G (rest.take w) ((rest.drop w).take tr)) [] (w + (tr + 1)) =
      (Finset.univ.filter fun q : Fin (2 ^ w) × (Fin (2 ^ tr) × Fin (2 ^ 1)) =>
        G (wordOfFin w q.1) (wordOfFin tr q.2.1) = true).card := by
    simp only [acceptCount]
    refine Finset.card_bij (fun i _ => e2 i) (fun i hi => ?_) (fun _ _ _ _ h => e2.injective h)
      (fun q hq => ⟨e2.symm q, ?_, e2.apply_symm_apply q⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [he2Word i] at hi
      have ht1 : (wordOfFin w (e2 i).1 ++ (wordOfFin tr (e2 i).2.1 ++ wordOfFin 1 (e2 i).2.2)).take w =
          wordOfFin w (e2 i).1 := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hd1 : (wordOfFin w (e2 i).1 ++ (wordOfFin tr (e2 i).2.1 ++ wordOfFin 1 (e2 i).2.2)).drop w =
          wordOfFin tr (e2 i).2.1 ++ wordOfFin 1 (e2 i).2.2 :=
        List.drop_left' (wordOfFin_length w (e2 i).1)
      have ht2 : (wordOfFin tr (e2 i).2.1 ++ wordOfFin 1 (e2 i).2.2).take tr =
          wordOfFin tr (e2 i).2.1 := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rwa [ht1, hd1, ht2] at hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hword := he2Word (e2.symm q)
      rw [e2.apply_symm_apply q] at hword
      rw [hword]
      have ht1 : (wordOfFin w q.1 ++ (wordOfFin tr q.2.1 ++ wordOfFin 1 q.2.2)).take w =
          wordOfFin w q.1 := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hd1 : (wordOfFin w q.1 ++ (wordOfFin tr q.2.1 ++ wordOfFin 1 q.2.2)).drop w =
          wordOfFin tr q.2.1 ++ wordOfFin 1 q.2.2 :=
        List.drop_left' (wordOfFin_length w q.1)
      have ht2 : (wordOfFin tr q.2.1 ++ wordOfFin 1 q.2.2).take tr =
          wordOfFin tr q.2.1 := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rwa [ht1, hd1, ht2]
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ yi : Fin (2 ^ w),
      (∑ p : Fin (2 ^ tr) × Fin (2 ^ 1),
        if G (wordOfFin w yi) (wordOfFin tr p.1) = true then 1 else 0) =
      2 * acceptCount G (wordOfFin w yi) tr := by
    intro yi; rw [Fintype.sum_prod_type]
    have hconst : ∀ a : Fin (2 ^ tr),
        (∑ _b : Fin (2 ^ 1), if G (wordOfFin w yi) (wordOfFin tr a) = true then 1 else 0) =
          2 * (if G (wordOfFin w yi) (wordOfFin tr a) = true then 1 else 0) := by
      intro a; simp [Finset.sum_const]
    simp only [hconst, ← Finset.mul_sum, acceptCount, Finset.card_filter]
  simp only [hinner, ← Finset.mul_sum]

private def maAmpU (wP : PolyExpr) : PolyExpr :=
  PolyExpr.mul (.const 6) (PolyExpr.add wP (.const 2))

private def maAmpT (wP : PolyExpr) : PolyExpr :=
  PolyExpr.add (PolyExpr.mul (.const 2) (maAmpU wP)) (.const 1)

private def maAmpR' (wP rP : PolyExpr) : PolyExpr :=
  PolyExpr.add (PolyExpr.mul (maAmpT wP) rP) (.const 1)

private def maToPPR (wP rP : PolyExpr) : PolyExpr :=
  PolyExpr.add wP (maAmpR' wP rP)

private def maWrapV (V : Lang) : Lang := fun q =>
  V (pairWord (fstWord (fstWord q)) (pairWord (sndWord (fstWord q)) (sndWord q)))

private def maToPPVerifier (wP rP : PolyExpr) (V : Lang) : Lang := fun p =>
  let x := fstWord p; let c := sndWord p; let b := c.headD false; let rest := c.tail
  let y := rest.take (wP.eval x.length); let z := rest.drop (wP.eval x.length)
  if !b then
    oddMajPred (fun q rbits => maWrapV V (pairWord q rbits))
      (rP.eval x.length) ((maAmpU wP).eval x.length)
      (pairWord x y) (z.take ((maAmpT wP).eval x.length * rP.eval x.length))
  else
    !(y.all id && z.headD false)

private theorem maToPPVerifier_inP (wP rP : PolyExpr) {V : Lang} (hV : InP V) :
    InP (maToPPVerifier wP rP V) := by
  have hVwrap : InP (maWrapV V) :=
    core_comp hV (core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) core_snd))
  have hx := core_fst; have hc := core_snd; have hb := core_headDefFalse hc; have hrest := core_tailW_of hc
  have hwU := core_comp (core_polyExpr_unary wP) hx; have hrU := core_comp (core_polyExpr_unary rP) hx
  have huU := core_comp (core_polyExpr_unary (maAmpU wP)) hx
  have htrU := core_comp (core_polyExpr_unary (PolyExpr.mul (maAmpT wP) rP)) hx
  have hy : CorePolyTimeFn (fun p => (sndWord p).tail.take (wP.eval (fstWord p).length)) :=
    (core_takeLen hrest hwU).of_eq fun p => by simp only [unaryWord_length]
  have hz : CorePolyTimeFn (fun p => (sndWord p).tail.drop (wP.eval (fstWord p).length)) :=
    (core_dropLen hrest hwU).of_eq fun p => by simp only [unaryWord_length]
  have hzTake : CorePolyTimeFn (fun p =>
      ((sndWord p).tail.drop (wP.eval (fstWord p).length)).take
        ((maAmpT wP).eval (fstWord p).length * rP.eval (fstWord p).length)) :=
    (core_takeLen hz htrU).of_eq fun p => by
      have hlen : (unaryWord ((PolyExpr.mul (maAmpT wP) rP).eval (fstWord p).length)).length =
          (maAmpT wP).eval (fstWord p).length * rP.eval (fstWord p).length := by
        rw [unaryWord_length]; rfl
      exact congrArg (fun k => ((sndWord p).tail.drop (wP.eval (fstWord p).length)).take k) hlen
  have hbranch0 : CorePolyTimeFn (fun p =>
      [oddMajPred (fun q rbits => maWrapV V (pairWord q rbits))
        (rP.eval (fstWord p).length) ((maAmpU wP).eval (fstWord p).length)
        (pairWord (fstWord p) ((sndWord p).tail.take (wP.eval (fstWord p).length)))
        (((sndWord p).tail.drop (wP.eval (fstWord p).length)).take
          ((maAmpT wP).eval (fstWord p).length * rP.eval (fstWord p).length))]) :=
    (core_oddMajPred hVwrap (core_pair hx hy) hzTake hrU huU).of_eq fun p => by
      simp only [unaryWord_length]
  have hbranch1 := core_notBool (core_andBool (core_allTrue hy) (core_headDefFalse hz))
  exact (core_iteBool (core_notBool hb) hbranch0 hbranch1).of_eq fun p => by
    simp only [maToPPVerifier]
    cases (sndWord p).headD false <;> rfl

private theorem acceptCount_congr_gen {V₁ V₂ : Word → Word → Bool} {x₁ x₂ : Word} {r : Nat}
    (h : ∀ c : Word, c.length = r → V₁ x₁ c = V₂ x₂ c) :
    acceptCount V₁ x₁ r = acceptCount V₂ x₂ r := by
  simp only [acceptCount]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h (wordOfFin r i) (wordOfFin_length r i)]

private theorem vino05_ma_subset_pp_pointwise (w r : Nat) (V : Lang) (x : Word) (b : Bool)
    (hYes : b = true → ∃ y : Word, y.length = w ∧
      2 * 2 ^ r ≤ 3 * acceptCount (fun u c => V (pairWord u (pairWord y c))) x r)
    (hNo : b = false → ∀ y : Word, y.length = w →
      3 * acceptCount (fun u c => V (pairWord u (pairWord y c))) x r ≤ 2 ^ r) :
    b = true ↔
      2 ^ (w + ((2 * (6 * (w + 2)) + 1) * r + 1)) <
        acceptCount (fun _ c =>
          if !(c.headD false) then
            oddMajPred (fun q' rb => maWrapV V (pairWord q' rb)) r (6 * (w + 2))
              (pairWord x (c.tail.take w)) ((c.tail.drop w).take ((2 * (6 * (w + 2)) + 1) * r))
          else !((c.tail.take w).all id && (c.tail.drop w).headD false))
          [] (w + ((2 * (6 * (w + 2)) + 1) * r + 1) + 1) := by
  let u := 6 * (w + 2); let t := 2 * u + 1; let r' := t * r + 1
  have hVwrapEq : ∀ y c : Word, maWrapV V (pairWord (pairWord x y) c) = V (pairWord x (pairWord y c)) := by
    intro y c; simp [maWrapV, fstWord_pairWord, sndWord_pairWord]
  let G : Word → Word → Bool := fun y z =>
    oddMajPred (fun q' rb => maWrapV V (pairWord q' rb)) r u (pairWord x y) z
  let F₀ : Word → Bool := fun rest => G (rest.take w) ((rest.drop w).take (t * r))
  let F₁ : Word → Bool := fun rest => !((rest.take w).all id && (rest.drop w).headD false)
  have hsplit : acceptCount (fun _ c => if !(c.headD false) then F₀ c.tail else F₁ c.tail) [] (w + r' + 1) =
      acceptCount (fun _ rest => F₀ rest) [] (w + r') + acceptCount (fun _ rest => F₁ rest) [] (w + r') :=
    vino05_pp_split_branch F₀ F₁ (w + r')
  have hbranch1 : acceptCount (fun _ rest => F₁ rest) [] (w + r') = 2 ^ (w + r') - 2 ^ (t * r) :=
    (threshold_offset_count w r' (by omega)).trans (by rw [show r' - 1 = t * r by omega])
  have hbranch0 : acceptCount (fun _ rest => F₀ rest) [] (w + r') =
      2 * ∑ yi : Fin (2 ^ w), acceptCount G (wordOfFin w yi) (t * r) :=
    vino05_pp_branch0_count G w (t * r)
  have hpowGe : 2 ^ (t * r) ≤ 2 ^ (w + r') := Nat.pow_le_pow_right (by omega) (by omega)
  change b = true ↔
    2 ^ (w + r') < acceptCount (fun _ c => if !(c.headD false) then F₀ c.tail else F₁ c.tail) [] (w + r' + 1)
  rw [hsplit, hbranch0, hbranch1]
  constructor
  · intro hLx
    rcases hYes hLx with ⟨y, hy, hacc⟩
    have hwy : wordOfFin w (finOfWord w y hy) = y := wordOfFin_finOfWord w y hy
    have hhi : 2 * 2 ^ r ≤
        3 * acceptCount (fun q' rb => maWrapV V (pairWord q' rb))
          (pairWord x (wordOfFin w (finOfWord w y hy))) r := by
      rw [hwy]
      have heq : acceptCount (fun q' rb => maWrapV V (pairWord q' rb)) (pairWord x y) r =
          acceptCount (fun q c => V (pairWord q (pairWord y c))) x r :=
        acceptCount_congr_gen fun c _ => hVwrapEq y c
      rw [heq]; exact hacc
    have hyes0 := oddMaj_yes_gt_pow (fun q' rb => maWrapV V (pairWord q' rb))
      (pairWord x (wordOfFin w (finOfWord w y hy))) r (w + 2) hhi
    have hGeq1 : acceptCount (oddMajPred (fun q' rb => maWrapV V (pairWord q' rb)) r (6 * (w + 2)))
        (pairWord x (wordOfFin w (finOfWord w y hy))) (t * r) =
        acceptCount G (wordOfFin w (finOfWord w y hy)) (t * r) :=
      acceptCount_congr_gen fun _ _ => rfl
    have hyes : (2 ^ (w + 2) - 1) * 2 ^ (t * r) <
        2 ^ (w + 2) * acceptCount G (wordOfFin w (finOfWord w y hy)) (t * r) := by
      rw [← hGeq1]; exact hyes0
    have hterm : acceptCount G (wordOfFin w (finOfWord w y hy)) (t * r) ≤
        ∑ j : Fin (2 ^ w), acceptCount G (wordOfFin w j) (t * r) :=
      Finset.single_le_sum (f := fun j : Fin (2 ^ w) => acceptCount G (wordOfFin w j) (t * r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (finOfWord w y hy))
    have h4 : 4 ≤ 2 ^ (w + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (w + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hgt : 2 ^ (t * r) < 2 * acceptCount G (wordOfFin w (finOfWord w y hy)) (t * r) := by
      have hmul2 : 2 ^ (w + 2) * 2 ^ (t * r) <
          2 ^ (w + 2) * (2 * acceptCount G (wordOfFin w (finOfWord w y hy)) (t * r)) := by
        have hge2 : 2 ^ (w + 2) ≤ 2 * (2 ^ (w + 2) - 1) := by omega
        calc
          2 ^ (w + 2) * 2 ^ (t * r) ≤ 2 * (2 ^ (w + 2) - 1) * 2 ^ (t * r) :=
            Nat.mul_le_mul_right _ hge2
          _ = 2 * ((2 ^ (w + 2) - 1) * 2 ^ (t * r)) := by ring
          _ < 2 * (2 ^ (w + 2) * acceptCount G (wordOfFin w (finOfWord w y hy)) (t * r)) :=
            Nat.mul_lt_mul_of_pos_left hyes (by omega)
          _ = 2 ^ (w + 2) * (2 * acceptCount G (wordOfFin w (finOfWord w y hy)) (t * r)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul2
    omega
  · intro hgt
    by_contra hLx
    have hLxF : b = false := Bool.eq_false_iff.mpr hLx
    have hEach : ∀ yi : Fin (2 ^ w),
        2 ^ (w + 2) * acceptCount G (wordOfFin w yi) (t * r) < 2 ^ (t * r) := by
      intro yi; have hlo0 := hNo hLxF (wordOfFin w yi) (wordOfFin_length w yi)
      have hlo : 3 * acceptCount (fun q' rb => maWrapV V (pairWord q' rb))
          (pairWord x (wordOfFin w yi)) r ≤ 2 ^ r := by
        have heq : acceptCount (fun q' rb => maWrapV V (pairWord q' rb))
            (pairWord x (wordOfFin w yi)) r =
            acceptCount (fun q c => V (pairWord q (pairWord (wordOfFin w yi) c))) x r :=
          acceptCount_congr_gen fun c _ => hVwrapEq (wordOfFin w yi) c
        rw [heq]; exact hlo0
      have hlo_err := oddMaj_error_lt_pow (fun q' rb => maWrapV V (pairWord q' rb))
        (pairWord x (wordOfFin w yi)) r (w + 2) hlo
      have hGeq2 : acceptCount (oddMajPred (fun q' rb => maWrapV V (pairWord q' rb)) r (6 * (w + 2)))
          (pairWord x (wordOfFin w yi)) (t * r) =
          acceptCount G (wordOfFin w yi) (t * r) :=
        acceptCount_congr_gen fun _ _ => rfl
      rw [← hGeq2]; exact hlo_err
    have hsumLt : 2 ^ (w + 2) * (∑ yi : Fin (2 ^ w), acceptCount G (wordOfFin w yi) (t * r)) <
        2 ^ w * 2 ^ (t * r) := by
      rw [Finset.mul_sum]
      calc
        ∑ yi : Fin (2 ^ w), 2 ^ (w + 2) * acceptCount G (wordOfFin w yi) (t * r)
            < ∑ _yi : Fin (2 ^ w), 2 ^ (t * r) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun yi _ => hEach yi)
        _ = 2 ^ w * 2 ^ (t * r) := by simp
    have h2sum : 2 * (∑ yi : Fin (2 ^ w), acceptCount G (wordOfFin w yi) (t * r)) < 2 ^ (t * r) := by
      have hpow : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [Nat.pow_add]; ring
      rw [hpow] at hsumLt
      have hmul : 2 ^ w * (4 * ∑ yi : Fin (2 ^ w), acceptCount G (wordOfFin w yi) (t * r)) <
          2 ^ w * 2 ^ (t * r) := by linarith
      have h4lt := Nat.lt_of_mul_lt_mul_left hmul; omega
    omega

/-- **Flagship Theorem 1 (`vino05_ma_subset_pp`):**
Unconditional inclusion `MA ⊆ PP` via odd-majority amplification (`12 * (w + 2) + 1` repetitions,
pure-`Nat` MGF error `< 1 / 2 ^ (w + 2)`) and calibrated threshold-offset witness counting. -/
theorem vino05_ma_subset_pp {L : Lang} (hL : InMA L) : InPP L := by
  rcases hL with ⟨wP, rP, V, hV, hspec⟩
  refine ⟨maToPPR wP rP, maToPPVerifier wP rP V, maToPPVerifier_inP wP rP hV, fun x => ?_⟩
  have hpt := vino05_ma_subset_pp_pointwise (wP.eval x.length) (rP.eval x.length) V x (L x)
    (hspec x).1 (hspec x).2
  have hcongr : acceptCount (fun q c => maToPPVerifier wP rP V (pairWord q c)) x
        (wP.eval x.length + ((2 * (6 * (wP.eval x.length + 2)) + 1) * rP.eval x.length + 1) + 1) =
      acceptCount (fun _ c =>
        if !(c.headD false) then
          oddMajPred (fun q' rb => maWrapV V (pairWord q' rb)) (rP.eval x.length) (6 * (wP.eval x.length + 2))
            (pairWord x (c.tail.take (wP.eval x.length)))
            ((c.tail.drop (wP.eval x.length)).take ((2 * (6 * (wP.eval x.length + 2)) + 1) * rP.eval x.length))
        else !((c.tail.take (wP.eval x.length)).all id && (c.tail.drop (wP.eval x.length)).headD false))
        [] (wP.eval x.length + ((2 * (6 * (wP.eval x.length + 2)) + 1) * rP.eval x.length + 1) + 1) :=
    acceptCount_congr_gen fun c _ => by
      simp only [maToPPVerifier, fstWord_pairWord, sndWord_pairWord, maAmpU, maAmpT, PolyExpr.eval]
  change L x = true ↔
    2 ^ (wP.eval x.length + ((2 * (6 * (wP.eval x.length + 2)) + 1) * rP.eval x.length + 1)) <
      acceptCount (fun q c => maToPPVerifier wP rP V (pairWord q c)) x
        (wP.eval x.length + ((2 * (6 * (wP.eval x.length + 2)) + 1) * rP.eval x.length + 1) + 1)
  rw [hcongr]; exact hpt

/-- Unconditional corollary `NP ⊆ PP`. -/
theorem vino05_np_subset_pp {L : Lang} (hL : InNP L) : InPP L :=
  vino05_ma_subset_pp (inNP_subset_inMA hL)


/-! ## Section 5: Range Combinators, Chunk Expansion, and Shannon-Expansion Circuits -/

/-- Certified `CorePolyTimeFn` fold over `List.range (nFn x).length` with polynomial intermediate
state length bound. -/
theorem core_rangeFold {nFn initFn : Word → Word} {step : Word → Word → Nat → Word}
    (hn : CorePolyTimeFn nFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun q =>
      step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q)).length))
    (cS kS : Nat)
    (hbound : ∀ x j, j ≤ (nFn x).length →
      ((List.range j).foldl (step x) (initFn x)).length ≤ cS * (x.length + 1) ^ kS) :
    CorePolyTimeFn (fun x => (List.range (nFn x).length).foldl (step x) (initFn x)) := by
  rcases core_length_bound hn with ⟨cN, kN, hN⟩
  let stStep : Word → Word → Word := fun st x =>
    let idxU := fstWord st; let acc := sndWord st
    pairWord (true :: idxU) (step x acc idxU.length)
  have hstStep : CorePolyTimeFn (fun p => stStep (fstWord p) (sndWord p)) := by
    have hidx := core_fst_of core_fst; have hacc := core_snd_of core_fst
    have hx := core_snd; have hnext := core_comp hstep (core_pair hx (core_pair hacc hidx))
    exact (core_pair (core_consBit_of hidx true) hnext).of_eq fun p => by
      simp only [stStep, fstWord_pairWord, sndWord_pairWord]
  have hrep : ∀ (x : Word) (j : Nat),
      Nat.repeat (fun st => stStep st x) j (pairWord [] (initFn x)) =
        pairWord (unaryWord j) ((List.range j).foldl (step x) (initFn x)) := by
    intro x j
    induction j with
    | zero => rfl
    | succ j ih =>
        change stStep (Nat.repeat (fun st => stStep st x) j _) x = _
        rw [ih]; simp only [stStep, fstWord_pairWord, sndWord_pairWord, unaryWord_length]
        have hcons : true :: unaryWord j = unaryWord (j + 1) := by simp [unaryWord, List.replicate_succ]
        rw [hcons, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  let K := max kN kS
  have hloop := core_natRepeat_bounded (fuelFn := nFn) (initFn := fun x => pairWord [] (initFn x))
    (stepFn := stStep) hn (core_pair (core_const []) hinit) hstStep (2 * cN + cS + 2) K
    (fun x j hj => by
      rw [hrep x j, pairWord_length, unaryWord_length]
      have h1 : (x.length + 1) ^ kN ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have h2 : (x.length + 1) ^ kS ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have h0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hj' : j ≤ cN * (x.length + 1) ^ K :=
        Nat.le_trans hj (Nat.le_trans (hN x) (Nat.mul_le_mul_left cN h1))
      have hb' : ((List.range j).foldl (step x) (initFn x)).length ≤ cS * (x.length + 1) ^ K :=
        Nat.le_trans (hbound x j hj) (Nat.mul_le_mul_left cS h2)
      nlinarith)
  exact (core_snd_of hloop).of_eq fun x => by rw [hrep x (nFn x).length, sndWord_pairWord]

/-- Certified `CorePolyTimeFn` universal quantification over `List.range (nFn x).length`. -/
theorem core_rangeAll {nFn : Word → Word} {P : Word → Nat → Bool}
    (hn : CorePolyTimeFn nFn)
    (hP : CorePolyTimeFn (fun q => [P (fstWord q) (sndWord q).length])) :
    CorePolyTimeFn (fun x => [(List.range (nFn x).length).all (P x)]) := by
  have hP' : CorePolyTimeFn (fun q => [P (fstWord q) (sndWord (sndWord q)).length]) :=
    (core_comp hP (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun q =>
      [(fstWord (sndWord q)).headD false && P (fstWord q) (sndWord (sndWord q)).length]) :=
    core_andBool (core_headDefFalse (core_fst_of core_snd)) hP'
  have hfoldEq : ∀ (x : Word) (j : Nat),
      (List.range j).foldl (fun acc i => [acc.headD false && P x i]) [true] =
        [(List.range j).all (P x)] := by
    intro x j
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
          List.headD_cons, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  exact (core_rangeFold hn (core_const [true]) hstep 1 0 (fun x j _ => by
    rw [hfoldEq x j]; simp)).of_eq fun x => hfoldEq x (nFn x).length

/-- Certified `CorePolyTimeFn` existential quantification over `List.range (nFn x).length`. -/
theorem core_rangeAny {nFn : Word → Word} {P : Word → Nat → Bool}
    (hn : CorePolyTimeFn nFn)
    (hP : CorePolyTimeFn (fun q => [P (fstWord q) (sndWord q).length])) :
    CorePolyTimeFn (fun x => [(List.range (nFn x).length).any (P x)]) := by
  have hnotP : CorePolyTimeFn (fun q => [!(P (fstWord q) (sndWord q).length)]) := core_notBool hP
  exact (core_notBool (core_rangeAll hn hnotP)).of_eq fun x => by
    simp only [List.any_eq_not_all_not]; rfl

/-- Certified `CorePolyTimeFn` Boolean word equality `[fa x == fb x]`. -/
theorem core_eqBool {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [fa x == fb x]) :=
  (core_eq ha hb).of_eq fun x => by
    by_cases h : fa x = fb x
    · simp only [h, beq_self_eq_true]
    · simp only [beq_eq_false_iff_ne.mpr h]

/-- Expands each Boolean bit in `b` into a `B`-bit little-endian `{0, 1}` word `padWord B [bit]`. -/
def expandBoolBits (B : Nat) (b : Word) : Word :=
  (List.range b.length).foldl (fun acc j => acc ++ padWord B [b.getD j false]) []

/-- Length invariant for appending fixed-width `B`-bit chunks via `List.foldl`. -/
theorem foldl_append_chunks_length (B : Nat) (f : Nat → Word) (hf : ∀ j, (f j).length = B) :
    ∀ (k : Nat) (init : Word),
      ((List.range k).foldl (fun acc j => acc ++ f j) init).length = init.length + k * B
  | 0, init => by simp
  | k + 1, init => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_append, foldl_append_chunks_length B f hf k init, hf k]
      ring

/-- Chunk extraction lemma for fixed-width `B`-bit chunks appended via `List.foldl`. -/
theorem sliceChunk_foldl_append_chunks (B : Nat) (f : Nat → Word) (hf : ∀ j, (f j).length = B) :
    ∀ (k j : Nat), j < k →
      sliceChunk ((List.range k).foldl (fun acc t => acc ++ f t) []) B j = f j
  | 0, _, hj => by omega
  | k + 1, j, hj => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hlen : ((List.range k).foldl (fun acc t => acc ++ f t) []).length = k * B := by
        simpa using foldl_append_chunks_length B f hf k []
      by_cases hlt : j < k
      · have hle : (j + 1) * B ≤ k * B := Nat.mul_le_mul_right B hlt
        have hjb : (j + 1) * B = j * B + B := by ring
        unfold sliceChunk
        rw [List.drop_append_of_le_length (by rw [hlen]; omega),
          List.take_append_of_le_length (by rw [List.length_drop, hlen]; omega)]
        exact sliceChunk_foldl_append_chunks B f hf k j hlt
      · have heq : j = k := by omega
        subst heq; unfold sliceChunk
        rw [List.drop_append_of_le_length (by rw [hlen]), List.drop_eq_nil_of_le (by rw [hlen]), List.nil_append]
        exact List.take_of_length_le (le_of_eq (hf j))

/-- Exact length of `expandBoolBits B b`. -/
theorem expandBoolBits_length (B : Nat) (b : Word) :
    (expandBoolBits B b).length = b.length * B := by
  simpa [expandBoolBits] using foldl_append_chunks_length B (fun j => padWord B [b.getD j false])
    (fun _ => padWord_length B _) b.length []

/-- Extracting the `j`-th `B`-bit chunk of `expandBoolBits B b`. -/
theorem sliceChunk_expandBoolBits (B : Nat) (b : Word) {j : Nat} (hj : j < b.length) :
    sliceChunk (expandBoolBits B b) B j = padWord B [b.getD j false] :=
  sliceChunk_foldl_append_chunks B (fun t => padWord B [b.getD t false])
    (fun _ => padWord_length B _) b.length j hj

/-- Certified `CorePolyTimeFn` computability of `expandBoolBits`. -/
theorem core_expandBoolBits {bLenFn fb : Word → Word}
    (hb : CorePolyTimeFn bLenFn) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => expandBoolBits (bLenFn x).length (fb x)) := by
  rcases core_length_bound hb with ⟨cB, kB, hB⟩
  rcases core_length_bound hfb with ⟨cF, kF, hF⟩
  have hstep : CorePolyTimeFn (fun q =>
      fstWord (sndWord q) ++
        padWord (bLenFn (fstWord q)).length [(fb (fstWord q)).getD (sndWord (sndWord q)).length false]) := by
    have hbit := core_headDefFalse (core_dropLen (core_comp hfb core_fst) (core_snd_of core_snd))
    have hpad := core_padWord (core_comp hb core_fst) hbit
    exact (core_append (core_fst_of core_snd) hpad).of_eq fun q => by
      simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?, List.head?_drop]
  exact core_rangeFold (nFn := fb) (initFn := fun _ => [])
    (step := fun x acc j => acc ++ padWord (bLenFn x).length [(fb x).getD j false])
    hfb (core_const []) hstep (cF * cB + 1) (kF + kB) (fun x j hj => by
      have hlen := foldl_append_chunks_length (bLenFn x).length
        (fun t => padWord (bLenFn x).length [(fb x).getD t false])
        (fun _ => padWord_length _ _) j []
      simp only [List.length_nil, Nat.zero_add] at hlen
      rw [hlen]
      have h1 : j * (bLenFn x).length ≤ (fb x).length * (bLenFn x).length :=
        Nat.mul_le_mul_right _ hj
      have h2 := Nat.mul_le_mul (hF x) (hB x)
      have h3 : (cF * (x.length + 1) ^ kF) * (cB * (x.length + 1) ^ kB) =
          cF * cB * (x.length + 1) ^ (kF + kB) := by rw [Nat.pow_add]; ring
      have h4 : 1 ≤ (x.length + 1) ^ (kF + kB) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)

/-- Shifts internal gate wire indices `≥ n + 2` by `off` while keeping constants and inputs fixed. -/
def shiftCircuitWire (n off j : Nat) : Nat :=
  if j < n + 2 then j else j + off

/-- Combines two `BoolCircuit n` circuits via a 4-NAND multiplexer selecting `C₁` when input wire
`sel` is `true` and `C₀` when `sel` is `false`. -/
def BoolCircuit.iteWire {n : Nat} (sel : Nat) (hsel : sel < n + 2)
    (C₁ C₀ : BoolCircuit n) : BoolCircuit n where
  gates :=
    let off := C₁.gates.length
    let gs₀ := C₀.gates.map fun g => (shiftCircuitWire n off g.1, shiftCircuitWire n off g.2)
    let g0 := n + 2 + off + C₀.gates.length
    C₁.gates ++ gs₀ ++ [(sel, sel), (sel, C₁.out), (g0, shiftCircuitWire n off C₀.out), (g0 + 1, g0 + 2)]
  out := n + 2 + C₁.gates.length + C₀.gates.length + 3
  wf := fun i hi => by
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hi
    by_cases h1 : i < C₁.gates.length
    · simp only [List.append_assoc, List.getElem_append_left h1]
      exact C₁.wf i h1
    · by_cases h2 : i < C₁.gates.length + C₀.gates.length
      · have hlen12 : (C₁.gates ++ C₀.gates.map fun g =>
            (shiftCircuitWire n C₁.gates.length g.1, shiftCircuitWire n C₁.gates.length g.2)).length =
            C₁.gates.length + C₀.gates.length := by simp
        rw [List.getElem_append_left (by rw [hlen12]; exact h2),
          List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_map]
        have hwf := C₀.wf (i - C₁.gates.length) (by omega)
        constructor <;> (unfold shiftCircuitWire; split_ifs <;> omega)
      · have hlen12 : (C₁.gates ++ C₀.gates.map fun g =>
            (shiftCircuitWire n C₁.gates.length g.1, shiftCircuitWire n C₁.gates.length g.2)).length =
            C₁.gates.length + C₀.gates.length := by simp
        rw [List.getElem_append_right (by rw [hlen12]; omega)]; simp only [hlen12]
        have h0 := C₁.out_lt; have h0' := C₀.out_lt
        have hshift : shiftCircuitWire n C₁.gates.length C₀.out < n + 2 + C₁.gates.length + C₀.gates.length := by
          unfold shiftCircuitWire; split_ifs <;> omega
        have hi4 : i = C₁.gates.length + C₀.gates.length ∨ i = C₁.gates.length + C₀.gates.length + 1 ∨
            i = C₁.gates.length + C₀.gates.length + 2 ∨ i = C₁.gates.length + C₀.gates.length + 3 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
  out_lt := by simp; omega

private theorem evalGateList_shift {n : Nat} (base extra : Word) (hbase : base.length = n + 2)
    (gs : List (Nat × Nat))
    (hwf : ∀ (i : Nat) (hi : i < gs.length), gs[i].1 < n + 2 + i ∧ gs[i].2 < n + 2 + i) :
    evalGateList (base ++ extra) (gs.map fun g => (shiftCircuitWire n extra.length g.1,
      shiftCircuitWire n extra.length g.2)) =
      base ++ extra ++ (evalGateList base gs).drop (n + 2) := by
  have hgen : ∀ (l : List (Nat × Nat)) (acc : Word),
      (∀ (i : Nat) (hi : i < l.length),
        l[i].1 < n + 2 + acc.length + i ∧ l[i].2 < n + 2 + acc.length + i) →
      evalGateList (base ++ extra ++ acc)
        (l.map fun g => (shiftCircuitWire n extra.length g.1, shiftCircuitWire n extra.length g.2)) =
        base ++ extra ++ (evalGateList (base ++ acc) l).drop (n + 2) := by
    intro l
    induction l with
    | nil =>
        intro acc _; simp only [List.map_nil, evalGateList]
        rw [List.drop_append, hbase, Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le (le_of_eq hbase), List.nil_append]
    | cons g gs ih =>
        intro acc hwf'
        have h0 := hwf' 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        have hbit : ∀ j, j < n + 2 + acc.length →
            (base ++ extra ++ acc).getD (shiftCircuitWire n extra.length j) false =
              (base ++ acc).getD j false := by
          intro j hj; unfold shiftCircuitWire
          split_ifs with hlt
          · simp only [List.getD_eq_getElem?_getD, List.append_assoc,
              List.getElem?_append_left (by rw [hbase]; exact hlt)]
          · simp only [List.getD_eq_getElem?_getD]
            have hge : n + 2 ≤ j := Nat.le_of_not_lt hlt
            have hle1 : (base ++ extra).length ≤ j + extra.length := by simp [hbase]; omega
            have hle2 : base.length ≤ j := by rw [hbase]; exact hge
            rw [List.getElem?_append_right hle1, List.getElem?_append_right hle2]
            congr 2; rw [List.length_append, hbase]; omega
        simp only [List.map_cons, evalGateList, hbit g.1 h0.1, hbit g.2 h0.2]
        have hnext := ih (acc ++ [!(List.getD (base ++ acc) g.1 false && List.getD (base ++ acc) g.2 false)])
          (fun i hi => by
            have h' := hwf' (i + 1) (by simp; omega)
            simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at h' ⊢
            omega)
        simpa [List.append_assoc] using hnext
  simpa using hgen gs [] (fun i hi => by simpa using hwf i hi)

/-- Exact evaluation semantics of `BoolCircuit.iteWire`. -/
theorem BoolCircuit.eval_iteWire {n : Nat} (sel : Nat) (hsel : sel < n + 2)
    (C₁ C₀ : BoolCircuit n) (x : Word) :
    (BoolCircuit.iteWire sel hsel C₁ C₀).eval x =
      if (false :: true :: padWord n x).getD sel false then C₁.eval x else C₀.eval x := by
  set base := false :: true :: padWord n x
  have hbase : base.length = n + 2 := by simp [base, padWord_length]
  set w1 := evalGateList base C₁.gates
  have hw1Len : w1.length = n + 2 + C₁.gates.length := by rw [evalGateList_length, hbase]
  set extra := w1.drop (n + 2)
  have hextraLen : extra.length = C₁.gates.length := by rw [List.length_drop, hw1Len]; omega
  have hw1Eq : w1 = base ++ extra := by
    have hpre : w1.take (n + 2) = base := by
      refine List.ext_getElem (by rw [List.length_take, hw1Len, hbase]; omega) fun t ht _ => ?_
      have ht' : t < n + 2 := by rw [List.length_take, hw1Len] at ht; omega
      rw [List.getElem_take]
      have hg := evalGateList_getD_prefix base C₁.gates (by rw [hbase]; exact ht')
      change w1.getD t false = base.getD t false at hg
      rwa [List.getD_eq_getElem _ _ (by rw [hw1Len]; omega),
        List.getD_eq_getElem _ _ (by rw [hbase]; omega)] at hg
    rw [← List.take_append_drop (n + 2) w1, hpre]
  set w2 := evalGateList w1 (C₀.gates.map fun g =>
    (shiftCircuitWire n C₁.gates.length g.1, shiftCircuitWire n C₁.gates.length g.2))
  have hw2Eq : w2 = w1 ++ (evalGateList base C₀.gates).drop (n + 2) := by
    simp only [w2, hw1Eq, ← hextraLen]; rw [evalGateList_shift base extra hbase C₀.gates C₀.wf, List.append_assoc]
  have hw2Len : w2.length = n + 2 + C₁.gates.length + C₀.gates.length := by
    rw [evalGateList_length, hw1Len, List.length_map]
  have hsVal : w2.getD sel false = base.getD sel false := by
    rw [hw2Eq, hw1Eq]; simp only [List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left (by rw [hbase]; exact hsel)]
  have hc1Val : w2.getD C₁.out false = C₁.eval x := by
    rw [hw2Eq]; simp only [BoolCircuit.eval, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hw1Len]; exact C₁.out_lt)]; rfl
  have hc0Val : w2.getD (shiftCircuitWire n C₁.gates.length C₀.out) false = C₀.eval x := by
    unfold shiftCircuitWire BoolCircuit.eval
    split_ifs with hlt
    · rw [hw2Eq, hw1Eq]; simp only [List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_left (by rw [hbase]; exact hlt)]
      exact (evalGateList_getD_prefix base C₀.gates (by rw [hbase]; exact hlt)).symm
    · have hge0 : n + 2 ≤ C₀.out := Nat.le_of_not_lt hlt
      rw [hw2Eq]; simp only [List.getD_eq_getElem?_getD]
      have hge1 : w1.length ≤ C₀.out + C₁.gates.length := by rw [hw1Len]; omega
      rw [List.getElem?_append_right hge1, List.getElem?_drop]
      congr 2; rw [hw1Len]; omega
  conv_lhs => unfold BoolCircuit.eval BoolCircuit.iteWire
  dsimp only; rw [evalGateList_append, evalGateList_append]
  change (evalGateList w2 [(sel, sel), (sel, C₁.out),
    (n + 2 + C₁.gates.length + C₀.gates.length, shiftCircuitWire n C₁.gates.length C₀.out),
    (n + 2 + C₁.gates.length + C₀.gates.length + 1, n + 2 + C₁.gates.length + C₀.gates.length + 2)]).getD
    (n + 2 + C₁.gates.length + C₀.gates.length + 3) false = _
  have hgetL : ∀ (ws : Word) (a : Bool) (idx : Nat), idx < ws.length →
      (ws ++ [a]).getD idx false = ws.getD idx false := fun ws a idx h => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  have hgetE : ∀ (ws : Word) (a : Bool), (ws ++ [a]).getD ws.length false = a := fun ws a => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have hL : w2.length = n + 2 + C₁.gates.length + C₀.gates.length := hw2Len
  have hsh : shiftCircuitWire n C₁.gates.length C₀.out < w2.length := by
    rw [hL]; unfold shiftCircuitWire; have := C₀.out_lt; split_ifs <;> omega
  set b0 := !(w2.getD sel false && w2.getD sel false); set w3 := w2 ++ [b0]
  have hw3Len : w3.length = w2.length + 1 := by simp [w3]
  set b1 := !(w3.getD sel false && w3.getD C₁.out false); set w4 := w3 ++ [b1]
  have hw4Len : w4.length = w2.length + 2 := by simp [w4, hw3Len]
  set b2 := !(w4.getD w2.length false && w4.getD (shiftCircuitWire n C₁.gates.length C₀.out) false)
  set w5 := w4 ++ [b2]
  have hw5Len : w5.length = w2.length + 3 := by simp [w5, hw4Len]
  set b3 := !(w5.getD (w2.length + 1) false && w5.getD (w2.length + 2) false)
  have hstep : evalGateList w2 [(sel, sel), (sel, C₁.out),
      (n + 2 + C₁.gates.length + C₀.gates.length, shiftCircuitWire n C₁.gates.length C₀.out),
      (n + 2 + C₁.gates.length + C₀.gates.length + 1, n + 2 + C₁.gates.length + C₀.gates.length + 2)] =
      w5 ++ [b3] := by
    simp only [evalGateList, ← hL]; rfl
  rw [hstep, ← hL, ← hw5Len, hgetE w5 b3]
  have hb0 : b0 = !(base.getD sel false && base.getD sel false) := by
    dsimp only [b0]; rw [hsVal]
  have hb1 : b1 = !(base.getD sel false && C₁.eval x) := by
    simp only [b1, w3, hgetL w2 b0 sel (by rw [hL]; omega),
      hgetL w2 b0 C₁.out (by rw [hL]; have := C₁.out_lt; omega), hsVal, hc1Val]
  have hb2 : b2 = !(b0 && C₀.eval x) := by
    simp only [b2, w4, hgetL w3 b1 w2.length (by rw [hw3Len]; omega),
      hgetL w3 b1 (shiftCircuitWire n C₁.gates.length C₀.out) (by rw [hw3Len]; omega),
      w3, hgetE w2 b0, hgetL w2 b0 (shiftCircuitWire n C₁.gates.length C₀.out) hsh, hc0Val]
  have hb3 : b3 = !(b1 && b2) := by
    dsimp only [b3]
    rw [show w5 = w4 ++ [b2] from rfl, hgetL w4 b2 (w2.length + 1) (by rw [hw4Len]; omega),
      ← hw4Len, hgetE w4 b2, show w4 = w3 ++ [b1] from rfl, ← hw3Len, hgetE w3 b1]
  rw [hb3, hb1, hb2, hb0]
  change (!(!(base.getD sel false && C₁.eval x) &&
    !(!(base.getD sel false && base.getD sel false) && C₀.eval x))) =
    if base.getD sel false = true then C₁.eval x else C₀.eval x
  cases base.getD sel false <;> cases C₁.eval x <;> cases C₀.eval x <;> rfl

/-- Shannon-expansion Boolean circuit of size `≤ 4 * 2 ^ m` computing `T.getD (natOfWord (x.take m)) false`
for any truth table `T` and any `m ≤ n`. -/
def circuitOfTT (n : Nat) : ∀ (m : Nat), m ≤ n → Word → BoolCircuit n
  | 0, _, T => if T.headD false then BoolCircuit.constTrue n else BoolCircuit.constFalse n
  | m + 1, hm, T =>
      BoolCircuit.iteWire (m + 2) (by omega)
        (circuitOfTT n m (by omega) (List.drop (2 ^ m) T))
        (circuitOfTT n m (by omega) (List.take (2 ^ m) T))

private theorem circuitOfTT_size_add4 (n : Nat) : ∀ (m : Nat) (hm : m ≤ n) (T : Word),
    (circuitOfTT n m hm T).size + 4 ≤ 4 * 2 ^ m
  | 0, _, T => by
      unfold circuitOfTT
      split_ifs <;> simp [BoolCircuit.size, BoolCircuit.constTrue, BoolCircuit.constFalse]
  | m + 1, hm, T => by
      simp only [circuitOfTT, BoolCircuit.size, BoolCircuit.iteWire, List.length_append,
        List.length_map, List.length_cons, List.length_nil]
      have h1 := circuitOfTT_size_add4 n m (by omega) (List.drop (2 ^ m) T)
      have h2 := circuitOfTT_size_add4 n m (by omega) (List.take (2 ^ m) T)
      simp only [BoolCircuit.size] at h1 h2
      rw [Nat.pow_succ]; omega

/-- Size upper bound: `(circuitOfTT n m hm T).size ≤ 4 * 2 ^ m`. -/
theorem circuitOfTT_size (n : Nat) (m : Nat) (hm : m ≤ n) (T : Word) :
    (circuitOfTT n m hm T).size ≤ 4 * 2 ^ m :=
  Nat.le_trans (Nat.le_add_right _ 4) (circuitOfTT_size_add4 n m hm T)

/-- Exact evaluation semantics of `circuitOfTT`: on any `x` of length `n`, `(circuitOfTT n m hm T).eval x`
equals `T.getD (natOfWord (List.take m x)) false`. -/
theorem circuitOfTT_eval (n : Nat) : ∀ (m : Nat) (hm : m ≤ n) (T x : Word),
    x.length = n → (circuitOfTT n m hm T).eval x = T.getD (natOfWord (List.take m x)) false
  | 0, _, T, x, _ => by
      unfold circuitOfTT
      cases T with
      | nil => simp [BoolCircuit.eval, BoolCircuit.constFalse, evalGateList, natOfWord]
      | cons b bs =>
          cases b <;>
            simp [BoolCircuit.eval, BoolCircuit.constTrue, BoolCircuit.constFalse, evalGateList, natOfWord]
  | m + 1, hm, T, x, hx => by
      simp only [circuitOfTT, BoolCircuit.eval_iteWire]
      rw [circuitOfTT_eval n m (by omega) _ x hx, circuitOfTT_eval n m (by omega) _ x hx]
      have hbit : (false :: true :: padWord n x).getD (m + 2) false = x.getD m false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        rw [show padWord n x = x by simp [padWord, hx]]
      have htk : List.take (m + 1) x = List.take m x ++ [x.getD m false] := by
        have hlt : m < x.length := by omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.getD_eq_getElem _ _ hlt]
      have hnat : natOfWord (List.take (m + 1) x) =
          natOfWord (List.take m x) + 2 ^ m * (if x.getD m false then 1 else 0) := by
        rw [htk, natOfWord_append, List.length_take_of_le (by omega)]
        cases x.getD m false <;> simp [natOfWord]
      have hlt2m : natOfWord (List.take m x) < 2 ^ m := by
        have h := natOfWord_lt (List.take m x)
        rwa [List.length_take_of_le (by omega)] at h
      rw [hbit, hnat]
      cases x.getD m false with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero,
            List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt2m]
      | true =>
          simp only [↓reduceIte, Nat.mul_one, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]


private def mulStep (B : Nat) (a : Word) (acc : Word) (bitB : Bool) : Word :=
  let shifted := (false :: acc).take B
  if bitB then addBits shifted (padWord B a) else shifted

/-- Fixed-width `B`-bit binary multiplication modulo `2 ^ B` via MSB-to-LSB Horner folding. -/
def mulBits (B : Nat) (a b : Word) : Word :=
  b.reverse.foldl (mulStep B a) (List.replicate B false)

private theorem mulStep_length (B : Nat) (a acc : Word) (hacc : acc.length = B) (bitB : Bool) :
    (mulStep B a acc bitB).length = B := by
  have hsh : ((false :: acc).take B).length = B := by simp [hacc]
  simp only [mulStep]
  cases bitB with
  | false => exact hsh
  | true =>
      have hlen : (addBits ((false :: acc).take B) (padWord B a)).length =
          ((false :: acc).take B).length :=
        addBits_length (by rw [hsh, padWord_length])
      simpa [hsh] using hlen

private theorem natOfWord_mulStep (B : Nat) (a acc : Word) (hacc : acc.length = B) (bitB : Bool) :
    natOfWord (mulStep B a acc bitB) =
      (2 * natOfWord acc + (if bitB then natOfWord a else 0)) % 2 ^ B := by
  have hshLen : ((false :: acc).take B).length = B := by simp [hacc]
  have hshNat : natOfWord ((false :: acc).take B) = (2 * natOfWord acc) % 2 ^ B := by
    rw [natOfWord_take]; simp [natOfWord]
  simp only [mulStep]
  cases bitB with
  | false => simp [hshNat]
  | true =>
      simp only [↓reduceIte]
      rw [natOfWord_addBits (by rw [hshLen, padWord_length]), hshLen, hshNat, natOfWord_padWord]; simp [Nat.add_mod]

/-- Length of `mulBits B a b` is always `B`. -/
theorem mulBits_length (B : Nat) (a b : Word) : (mulBits B a b).length = B := by
  have h : ∀ (ys acc : Word), acc.length = B → (ys.foldl (mulStep B a) acc).length = B := by
    intro ys
    induction ys with
    | nil => intro acc hacc; exact hacc
    | cons bitB ys ih => intro acc hacc; exact ih _ (mulStep_length B a acc hacc bitB)
  exact h b.reverse (List.replicate B false) (List.length_replicate)

/-- Exact specification of `mulBits`: `natOfWord (mulBits B a b) = (natOfWord a * natOfWord b) % 2 ^ B`. -/
theorem natOfWord_mulBits (B : Nat) (a b : Word) :
    natOfWord (mulBits B a b) = (natOfWord a * natOfWord b) % 2 ^ B := by
  have h : ∀ (ys acc : Word), acc.length = B →
      natOfWord (ys.foldl (mulStep B a) acc) =
        (2 ^ ys.length * natOfWord acc + natOfWord a * natOfWord ys.reverse) % 2 ^ B := by
    intro ys
    induction ys with
    | nil =>
        intro acc hacc
        simp only [List.foldl_nil, List.length_nil, Nat.pow_zero, Nat.one_mul, List.reverse_nil,
          natOfWord, Nat.mul_zero, Nat.add_zero]
        exact (Nat.mod_eq_of_lt (hacc ▸ natOfWord_lt acc)).symm
    | cons bitB ys ih =>
        intro acc hacc; simp only [List.foldl_cons, List.length_cons, List.reverse_cons]
        rw [ih _ (mulStep_length B a acc hacc bitB), natOfWord_mulStep B a acc hacc bitB,
          natOfWord_append, List.length_reverse]
        have hbit : natOfWord [bitB] = if bitB then 1 else 0 := by cases bitB <;> rfl
        rw [hbit]
        have hmod :
            (2 ^ ys.length * ((2 * natOfWord acc + (if bitB then natOfWord a else 0)) % 2 ^ B) +
              natOfWord a * natOfWord ys.reverse) % 2 ^ B =
            (2 ^ ys.length * (2 * natOfWord acc + (if bitB then natOfWord a else 0)) +
              natOfWord a * natOfWord ys.reverse) % 2 ^ B := by
          conv_lhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hmod]
        congr 1
        cases bitB <;> simp [Nat.pow_succ] <;> ring
  have := h b.reverse (List.replicate B false) List.length_replicate
  simpa [mulBits, natOfWord_replicate_false] using this

/-- `mulBits` is in `CorePolyTimeFn`. -/
theorem core_mulBits {bLenFn fa fb : Word → Word}
    (hbLen : CorePolyTimeFn bLenFn) (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => mulBits (bLenFn x).length (fa x) (fb x)) := by
  rcases core_length_bound hbLen with ⟨cL, kL, hL⟩
  have hstep : CorePolyTimeFn (fun p =>
      mulStep (bLenFn (sndWord (sndWord p))).length (fa (sndWord (sndWord p)))
        (fstWord (sndWord p)) ((fstWord p).headD false)) := by
    have hbit := core_headDefFalse core_fst; have hacc := core_fst_of core_snd
    have hu := core_snd_of core_snd; have hB := core_comp hbLen hu
    have haU := core_comp ha hu; have hsh := core_takeLen (core_consBit_of hacc false) hB
    have hpad := core_padWord hB haU; exact (core_iteBool hbit (core_addBits hsh hpad) hsh).of_eq fun _ => rfl
  exact core_foldl_prefix_bounded (xsFn := fun x => (fb x).reverse)
    (initFn := fun x => List.replicate (bLenFn x).length false)
    (stepFn := fun bit acc u => mulStep (bLenFn u).length (fa u) acc bit)
    (core_revWord hb) (core_replicateFalse hbLen) hstep cL kL
    (fun u k _ => by
      have hlen : ∀ (ys acc : Word), acc.length = (bLenFn u).length →
          (ys.foldl (mulStep (bLenFn u).length (fa u)) acc).length = (bLenFn u).length := by
        intro ys
        induction ys with
        | nil => intro acc hacc; exact hacc
        | cons bit ys ih => intro acc hacc; exact ih _ (mulStep_length _ _ acc hacc bit)
      rw [hlen _ _ List.length_replicate]
      exact hL u)

end PNP.Vino05PPAndMACircuitCore
