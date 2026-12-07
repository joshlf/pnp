/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.PolyTimeTransducerBridge
import PNP.OgiwaraWatanabePeqNPTheorem

/-!
# Cai (2001) Core: Symmetric Alternation (`S_2^P`), Zero-Error `ZPP^{NP}`, and Matrix Games

This module builds the concrete complexity-theoretic foundation for Jin-Yi Cai,
*"`S_2^P ⊆ ZPP^{NP}`"*, *Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science
(FOCS '01)*, pp. 620–628 (2001, `doi:10.1109/sfcs.2001.959938`).

## Contents

1. **Syntactic Polynomials & Clocked `CorePolyTimeFn` Grounding (`Section 1`):**
   - `PolyExpr` (syntactic polynomials over `Nat` closed under constants, input length, addition,
     multiplication, powers, composition, and `pairWord` lengths) and `PolyBound`.
   - Certified `CorePolyTimeFn` word combinators (`core_polyExpr_unary`, `core_notBool`,
     `core_andBool`, `core_orBool`, `core_xorBool`, `core_headDefFalse`, `core_xorWords`,
     `core_sliceChunk`, `core_unaryAdd`, `core_unaryMul`, `core_unaryDivMod`).
   - Concrete deterministic polynomial time `InP` grounded on `CorePolyTimeFn` and proved
     equivalent to physical clocked `BinaryMachine` `InBM_P`.
2. **Exact Finite-Coin Probability Calculus (`Section 2`):**
   - Canonical bijection `wordOfFin` / `finOfWord` between `Fin (2 ^ r)` and `{0,1}^r`, product
     splitting `splitFin` / `joinFin`, and coordinatewise XOR shift `xorFin`.
   - Exact rational acceptance probability `acceptFrac` with complement, monotonicity,
     coin-independence, XOR invariance, union bound, Fubini factorization, independent product
     factorization, prefix projection, and 3-trial majority amplification (`maj3`).
3. **Symmetric Alternation `InSym2P` (`S_2^P`), Matrix Games, & Class Inclusions (`Section 3`):**
   - Concrete classes `InNP`, `InCoNP`, `InBPP`, `InMA`, `InSigmaK`, `InPiK`, `InSigma2`, `InPi2`,
     `InPH`, and `InSym2P`, with exact equivalence `InNP ↔ UniversalMachineNKt.InBM_NP`,
     `InNP satWord`, and constructive Cook–Levin reductions.
   - Exact zero-sum Boolean matrix-game characterization of `S_2^P`: an `N × N` Boolean matrix `M`
     satisfies `Sym2GamePromise M` iff it has either an all-`1` row or an all-`0` column (mutually
     exclusive).
   - Structural inclusions `InP ⊆ InNP ∪ InCoNP ⊆ InMA ⊆ InSym2P ⊆ InSigma2 ∩ InPi2`, exact
     complement symmetry `co-S_2^P = S_2^P`, and polynomial-hierarchy collapse
     `InSigma2 ⊆ InPi2 → InPH = InSigma2`.
4. **Zero-Error Probabilistic `NP`-Oracle Computation (`InZPPNP`, `Section 4`):**
   - Concrete adaptive polynomial-time `NP`-oracle machine model `ZPPNPWitness` / `InZPPNP`
     outputting `Option Bool` (`some true`, `some false`, or `none`) with unconditional zero-error
     soundness (`never_lies`) and abstention probability `≤ 1 / 2`.
   - Exact complement closure `co-ZPP^{NP} = ZPP^{NP}`, independent-trial error amplification
     reducing abstention probability to `≤ 2^{-t}`, and base inclusions
     `InP ⊆ InNP ∪ InCoNP ⊆ InZPPNP`.
-/

set_option autoImplicit false

namespace PNP.Cai01SymAltAndZPPNPCore

open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord pairWord_length
  unpairWord_pairWord fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyWitness CorePolyTimeFn core_id core_const core_consBit
  core_headBit core_tailW core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of
  core_isNil_of core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded core_unaryLenMul core_polyBudget)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_clockedInBM_P
  inBM_NP_cookLevin_reduction)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryWord_inj
  core_loopN_bounded dropUnaryW dropUnaryW_eq core_dropUnaryW takeUnaryW takeUnaryW_eq
  core_takeUnaryW unaryLeW unaryLeW_eq core_unaryLeW)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-- Boolean decision language on binary words. -/
abbrev Lang := Word → Bool

/-- A complexity class of Boolean languages. -/
abbrev CompClass := Lang → Prop

/-! ## Section 1: Syntactic Polynomials, Certified `CorePolyTimeFn` Combinators, and `InP` -/

/-- A function `f : Nat → Nat` is polynomially bounded (`f n ≤ c * n^d + c`). -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, f n ≤ c * n ^ d + c

/-- Syntactic univariate polynomials over `Nat` with non-negative coefficients. -/
inductive PolyExpr : Type where
  -- Constant polynomial `k`.
  | const (k : Nat) : PolyExpr
  -- Input-length variable `n`.
  | var : PolyExpr
  -- Sum of two polynomials `p + q`.
  | add (p q : PolyExpr) : PolyExpr
  -- Product of two polynomials `p * q`.
  | mul (p q : PolyExpr) : PolyExpr
  deriving Repr, DecidableEq

/-- Evaluates a syntactic polynomial `PolyExpr` at `n : Nat`. -/
def PolyExpr.eval : PolyExpr → Nat → Nat
  | .const k, _ => k
  | .var, n => n
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

/-- Composes two syntactic polynomials `(p.comp q).eval n = p.eval (q.eval n)`. -/
def PolyExpr.comp : PolyExpr → PolyExpr → PolyExpr
  | .const k, _ => .const k
  | .var, q => q
  | .add p₁ p₂, q => .add (p₁.comp q) (p₂.comp q)
  | .mul p₁ p₂, q => .mul (p₁.comp q) (p₂.comp q)

/-- Exact evaluation law for `PolyExpr.comp`. -/
@[simp]
theorem PolyExpr.eval_comp (p q : PolyExpr) (n : Nat) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p with
  | const k => rfl
  | var => rfl
  | add p₁ p₂ ih₁ ih₂ => simp [PolyExpr.comp, PolyExpr.eval, ih₁, ih₂]
  | mul p₁ p₂ ih₁ ih₂ => simp [PolyExpr.comp, PolyExpr.eval, ih₁, ih₂]

/-- Raises a syntactic polynomial to a constant `Nat` power `d`. -/
def PolyExpr.pow (p : PolyExpr) : Nat → PolyExpr
  | 0 => .const 1
  | d + 1 => .mul (p.pow d) p

/-- Exact evaluation law for `PolyExpr.pow`. -/
@[simp]
theorem PolyExpr.eval_pow (p : PolyExpr) (d n : Nat) :
    (p.pow d).eval n = (p.eval n) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [PolyExpr.pow, PolyExpr.eval, ih, Nat.pow_succ]

/-- Exact polynomial expression for `(pairWord x y).length` when `y.length = m.eval x.length`. -/
def PolyExpr.pairLen (m : PolyExpr) : PolyExpr :=
  .add (.add (.mul (.const 2) .var) m) (.const 1)

/-- Evaluation of `PolyExpr.pairLen m` matches `pairWord_length`. -/
@[simp]
theorem PolyExpr.eval_pairLen (m : PolyExpr) (n : Nat) :
    (PolyExpr.pairLen m).eval n = 2 * n + m.eval n + 1 := by
  simp [PolyExpr.pairLen, PolyExpr.eval]

/-- Standard `c * (n + 1)^d` polynomial expression. -/
def PolyExpr.stdBound (c d : Nat) : PolyExpr :=
  .mul (.const c) ((PolyExpr.add .var (.const 1)).pow d)

/-- Exact evaluation of `PolyExpr.stdBound c d`. -/
@[simp]
theorem PolyExpr.eval_stdBound (c d n : Nat) :
    (PolyExpr.stdBound c d).eval n = c * (n + 1) ^ d := by
  simp [PolyExpr.stdBound, PolyExpr.eval]

/-- Every syntactic polynomial `PolyExpr` is monotone in `n`. -/
theorem PolyExpr.eval_mono (p : PolyExpr) {a b : Nat} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p with
  | const k => exact Nat.le_refl k
  | var => exact hab
  | add p₁ p₂ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | mul p₁ p₂ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂

/-- Every `PolyExpr` satisfies `p.eval n ≤ c * (n + 1) ^ d` for explicit `c, d : Nat`. -/
theorem PolyExpr.le_stdBound (p : PolyExpr) :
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
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have h₁' : p₁.eval n ≤ c₁ * (n + 1) ^ max d₁ d₂ :=
        le_trans (h₁ n) (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
      have h₂' : p₂.eval n ≤ c₂ * (n + 1) ^ max d₁ d₂ :=
        le_trans (h₂ n) (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
      simp only [PolyExpr.eval, Nat.add_mul]
      exact Nat.add_le_add h₁' h₂'
  | mul p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, d₁, h₁⟩
      rcases ih₂ with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
      calc
        p₁.eval n * p₂.eval n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) :=
          Nat.mul_le_mul (h₁ n) (h₂ n)
        _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring

/-- Every `PolyExpr` has a `PolyBound`. -/
theorem PolyExpr.polyBound (p : PolyExpr) : PolyBound p.eval := by
  rcases p.le_stdBound with ⟨c, d, h⟩
  refine ⟨c * 2 ^ d, d, fun n => ?_⟩
  cases n with
  | zero =>
      have h0 := h 0
      simp only [Nat.zero_add, one_pow, mul_one] at h0
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      calc
        p.eval 0 ≤ c := h0
        _ ≤ c * 2 ^ d := Nat.le_mul_of_pos_right c h1
        _ ≤ c * 2 ^ d * 0 ^ d + c * 2 ^ d := Nat.le_add_left _ _
  | succ m =>
      have hle : m + 1 + 1 ≤ 2 * (m + 1) := by omega
      have hpow : (m + 1 + 1) ^ d ≤ (2 * (m + 1)) ^ d := Nat.pow_le_pow_left hle d
      calc
        p.eval (m + 1) ≤ c * (m + 1 + 1) ^ d := h (m + 1)
        _ ≤ c * (2 * (m + 1)) ^ d := Nat.mul_le_mul_left c hpow
        _ = c * 2 ^ d * (m + 1) ^ d := by rw [Nat.mul_pow]; ring
        _ ≤ c * 2 ^ d * (m + 1) ^ d + c * 2 ^ d := Nat.le_add_right _ _

/-- Unary word `unaryWord (p.eval x.length)` is computable in `CorePolyTimeFn`. -/
theorem core_polyExpr_unary (p : PolyExpr) :
    CorePolyTimeFn (fun x : Word => unaryWord (p.eval x.length)) := by
  induction p with
  | const k =>
      exact core_const (unaryWord k)
  | var =>
      exact (core_unaryLenMul core_id (core_const [true])).of_eq fun x => by
        simp [unaryWord, PolyExpr.eval]
  | add p₁ p₂ ih₁ ih₂ =>
      exact (core_append ih₁ ih₂).of_eq fun x => by
        rw [PolyExpr.eval, unaryWord, unaryWord, unaryWord, List.replicate_add]
  | mul p₁ p₂ ih₁ ih₂ =>
      exact (core_unaryLenMul ih₁ ih₂).of_eq fun x => by
        simp [unaryWord, PolyExpr.eval]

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

/-- Word reversal in `CorePolyTimeFn`. -/
theorem core_revWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) :=
  core_comp PNP.SecondOrderBoundedArith.core_rev hf

/-- Coordinatewise XOR of two Boolean words (truncated to the shorter length). -/
def xorWords (a b : Word) : Word :=
  List.zipWith xor a b

/-- Exact length of `xorWords a b`. -/
@[simp]
theorem xorWords_length (a b : Word) : (xorWords a b).length = min a.length b.length := by
  simp [xorWords]

/-- Coordinatewise XOR is commutative. -/
theorem xorWords_comm (a b : Word) : xorWords a b = xorWords b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
          simp only [xorWords, List.zipWith_cons_cons, Bool.xor_comm x y]
          exact congrArg (xor y x :: ·) (ih ys)

/-- Coordinatewise XOR is self-inverse on equal-length words. -/
theorem xorWords_right_cancel {a b : Word} (h : a.length = b.length) :
    xorWords (xorWords a b) b = a := by
  induction a generalizing b with
  | nil => cases b <;> simp at h ⊢; rfl
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp only [xorWords, List.zipWith_cons_cons]
          have hx : xor (xor x y) y = x := by cases x <;> cases y <;> rfl
          rw [hx]
          exact congrArg (x :: ·) (ih h)

private theorem repeat_succ_left {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_succ_left f n x)

private def xorStep (st : Word) : Word :=
  let a := fstWord st
  let rest := sndWord st
  let b := fstWord rest
  let acc := sndWord rest
  if a.isEmpty || b.isEmpty then st
  else pairWord a.tail (pairWord b.tail (xor (a.headD false) (b.headD false) :: acc))

private theorem repeat_xorStep : ∀ (n : Nat) (a b acc : Word),
    a.length = n →
    Nat.repeat xorStep n (pairWord a (pairWord b acc)) =
      pairWord (a.drop b.length) (pairWord (b.drop a.length) ((xorWords a b).reverse ++ acc))
  | 0, [], b, acc, _ => by simp [xorWords, Nat.repeat]
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h
  | n + 1, x :: xs, [], acc, h => by
      have hstep : xorStep (pairWord (x :: xs) (pairWord [] acc)) =
          pairWord (x :: xs) (pairWord [] acc) := by
        simp [xorStep, fstWord_pairWord, sndWord_pairWord]
      have hrep : ∀ k : Nat, Nat.repeat xorStep k (pairWord (x :: xs) (pairWord [] acc)) =
          pairWord (x :: xs) (pairWord [] acc) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [repeat_succ_left, hstep, ih]
      simpa [xorWords] using hrep (n + 1)
  | n + 1, x :: xs, y :: ys, acc, h => by
      have hstep : xorStep (pairWord (x :: xs) (pairWord (y :: ys) acc)) =
          pairWord xs (pairWord ys (xor x y :: acc)) := by
        simp [xorStep, fstWord_pairWord, sndWord_pairWord]
      rw [repeat_succ_left, hstep, repeat_xorStep n xs ys (xor x y :: acc) (Nat.succ.inj h)]
      simp [xorWords, List.reverse_cons, List.append_assoc]

/-- Coordinatewise XOR of two words is computable in `CorePolyTimeFn`. -/
theorem core_xorWords {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => xorWords (f x) (g x)) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  have hst := core_fst_of core_snd
  have ha := core_fst_of hst
  have hrest := core_snd_of hst
  have hb := core_fst_of hrest
  have hacc := core_snd_of hrest
  have hbit := core_xorBool (core_headDefFalse ha) (core_headDefFalse hb)
  have hcons := core_iteBool hbit (core_consBit_of hacc true) (core_consBit_of hacc false)
  have hdone := core_orBool (core_isNil_of ha) (core_isNil_of hb)
  have hstep : CorePolyTimeFn (fun p => xorStep (fstWord (sndWord p))) :=
    (core_iteBool hdone hst
      (core_pair (core_tailW_of ha) (core_pair (core_tailW_of hb) hcons))).of_eq fun p => by
        simp only [xorStep]
        cases h1 : (fstWord (fstWord (sndWord p))).isEmpty with
        | true => simp
        | false =>
            cases h2 : (fstWord (sndWord (fstWord (sndWord p)))).isEmpty with
            | true => simp
            | false =>
                simp only [Bool.false_or]
                cases xor ((fstWord (fstWord (sndWord p))).headD false)
                    ((fstWord (sndWord (fstWord (sndWord p)))).headD false) <;> rfl
  let D := max wf.deg wg.deg
  let C := 2 * wf.coeff + 2 * wg.coeff + wf.coeff + 2
  have hloop := @core_loopN_bounded f (fun u => pairWord (f u) (pairWord (g u) []))
    (fun st _ => xorStep st)
    ⟨wf⟩ (core_pair ⟨wf⟩ (core_pair ⟨wg⟩ (core_const []))) hstep
    (fun u st => ∃ a b acc, st = pairWord a (pairWord b acc) ∧
      a.length + acc.length ≤ (f u).length ∧ b.length ≤ (g u).length)
    C D
    (fun u => ⟨f u, g u, [], rfl, by simp, le_rfl⟩)
    (fun u st hinv => by
      rcases hinv with ⟨a, b, acc, rfl, ha_le, hb_le⟩
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos u.length)
      have hpowf : (u.length + 1) ^ wf.deg ≤ (u.length + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_left _ _)
      have hpowg : (u.length + 1) ^ wg.deg ≤ (u.length + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_right _ _)
      have hf_le : (f u).length ≤ wf.coeff * (u.length + 1) ^ D :=
        le_trans (wf.len_le u) (Nat.mul_le_mul_left _ hpowf)
      have hg_le : (g u).length ≤ wg.coeff * (u.length + 1) ^ D :=
        le_trans (wg.len_le u) (Nat.mul_le_mul_left _ hpowg)
      have hbd : (pairWord a (pairWord b acc)).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length]
        have hsum : 2 * a.length + (2 * b.length + acc.length + 1) + 1 ≤
            (2 * wf.coeff + 2 * wg.coeff + wf.coeff + 2) * (u.length + 1) ^ D := by
          have ha2 : 2 * a.length + acc.length ≤ 3 * (wf.coeff * (u.length + 1) ^ D) := by omega
          have hb2 : 2 * b.length ≤ 2 * (wg.coeff * (u.length + 1) ^ D) := by omega
          have h2 : 2 ≤ 2 * (u.length + 1) ^ D := by omega
          calc
            2 * a.length + (2 * b.length + acc.length + 1) + 1
                = (2 * a.length + acc.length) + 2 * b.length + 2 := by omega
            _ ≤ 3 * (wf.coeff * (u.length + 1) ^ D) + 2 * (wg.coeff * (u.length + 1) ^ D) +
                2 * (u.length + 1) ^ D := by omega
            _ = (2 * wf.coeff + 2 * wg.coeff + wf.coeff + 2) * (u.length + 1) ^ D := by ring
        exact hsum
      refine ⟨hbd, ?_⟩
      cases a with
      | nil => exact ⟨[], b, acc, by simp [xorStep, fstWord_pairWord], ha_le, hb_le⟩
      | cons x xs =>
          cases b with
          | nil => exact ⟨x :: xs, [], acc, by simp [xorStep, fstWord_pairWord, sndWord_pairWord],
              ha_le, hb_le⟩
          | cons y ys =>
              refine ⟨xs, ys, xor x y :: acc,
                by simp [xorStep, fstWord_pairWord, sndWord_pairWord], ?_, ?_⟩
              · simp only [List.length_cons] at ha_le ⊢; omega
              · simp only [List.length_cons] at hb_le ⊢; omega)
  exact (core_revWord (core_snd_of (core_snd_of hloop))).of_eq fun u => by
    rw [repeat_xorStep (f u).length (f u) (g u) [] rfl, sndWord_pairWord, sndWord_pairWord,
      List.append_nil, List.reverse_reverse]

/-- Extracts a contiguous slice `(w.drop off.length).take len.length` in `CorePolyTimeFn`. -/
theorem core_sliceChunk {wFn offFn lenFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hoff : CorePolyTimeFn offFn) (hlen : CorePolyTimeFn lenFn) :
    CorePolyTimeFn (fun u => ((wFn u).drop (offFn u).length).take (lenFn u).length) :=
  (core_takeUnaryW hlen (core_dropUnaryW hoff hw)).of_eq fun u => by
    simp [takeUnaryW_eq, dropUnaryW_eq]

/-- Unary multiplication of two unary words in `CorePolyTimeFn`. -/
theorem core_unaryMul {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => unaryWord ((aFn u).length * (bFn u).length)) :=
  (core_unaryLenMul ha hb).of_eq fun u => by
    simp [unaryWord]

/-- Unary addition via concatenation in `CorePolyTimeFn`. -/
theorem core_unaryAdd {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => unaryWord ((aFn u).length + (bFn u).length)) :=
  (core_unaryLenMul (core_append ha hb) (core_const [true])).of_eq fun u => by
    simp [unaryWord]

/-- Unary equality of word lengths `decide (a.length = b.length)` in `CorePolyTimeFn`. -/
theorem core_unaryEqLen {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => [decide ((aFn u).length = (bFn u).length)]) :=
  (core_andBool (core_unaryLeW ha hb) (core_unaryLeW hb ha)).of_eq fun u => by
    simp only [unaryLeW_eq]
    congr 1
    by_cases h : (aFn u).length = (bFn u).length
    · simp [h]
    · cases h1 : decide ((aFn u).length ≤ (bFn u).length) <;>
        cases h2 : decide ((bFn u).length ≤ (aFn u).length) <;> (simp_all; try omega)

/-- Unary division/modulo step: subtracts `d` from `rem` and increments `q` when `d ≤ rem` and
`0 < d`. -/
private def divModStep (d st : Word) : Word :=
  let q := fstWord st
  let rem := sndWord st
  if d.isEmpty then st
  else if unaryLeW d rem then pairWord (true :: q) (dropUnaryW d rem)
  else st

private theorem repeat_divModStep_spec (d : Word) (hd : 0 < d.length) :
    ∀ (steps : Nat) (q rem : Word),
      rem.length ≤ steps →
      Nat.repeat (divModStep d) steps (pairWord q rem) =
        pairWord (unaryWord (rem.length / d.length) ++ q) (rem.drop ((rem.length / d.length) * d.length))
  | 0, q, rem, hle => by
      have hr : rem.length = 0 := Nat.eq_zero_of_le_zero hle
      have hdiv : rem.length / d.length = 0 := by rw [hr]; exact Nat.zero_div _
      simp [hdiv, unaryWord, Nat.repeat]
  | steps + 1, q, rem, hle => by
      rw [repeat_succ_left]
      have hd_ne : d.isEmpty = false := by
        cases d with
        | nil => simp at hd
        | cons _ _ => rfl
      by_cases hge : d.length ≤ rem.length
      · have hstep : divModStep d (pairWord q rem) =
            pairWord (true :: q) (rem.drop d.length) := by
          simp [divModStep, fstWord_pairWord, sndWord_pairWord, hd_ne, unaryLeW_eq, hge,
            dropUnaryW_eq]
        rw [hstep]
        have hrem' : (rem.drop d.length).length ≤ steps := by
          rw [List.length_drop]; omega
        rw [repeat_divModStep_spec d hd steps (true :: q) (rem.drop d.length) hrem']
        have hdiv : rem.length / d.length = (rem.length - d.length) / d.length + 1 := by
          rw [Nat.div_eq_sub_div hd hge]
        rw [List.length_drop, hdiv, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm d.length]
        simp [unaryWord, List.replicate_succ', List.append_assoc]
      · have hlt : rem.length < d.length := Nat.lt_of_not_ge hge
        have hdiv : rem.length / d.length = 0 := Nat.div_eq_of_lt hlt
        have hstep : divModStep d (pairWord q rem) = pairWord q rem := by
          simp [divModStep, sndWord_pairWord, hd_ne, unaryLeW_eq, hge]
        have hfix : ∀ k : Nat, Nat.repeat (divModStep d) k (pairWord q rem) = pairWord q rem := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [repeat_succ_left, hstep, ih]
        rw [hstep, hfix steps]
        simp [hdiv, unaryWord]

/-- Computes unary quotient and remainder `(unaryWord (a / d), unaryWord (a % d))` in
`CorePolyTimeFn` when `0 < d.length`. -/
theorem core_unaryDivMod {aFn dFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hd : CorePolyTimeFn dFn)
    (hd_pos : ∀ u, 0 < (dFn u).length) :
    CorePolyTimeFn (fun u =>
      pairWord (unaryWord ((aFn u).length / (dFn u).length))
        (unaryWord ((aFn u).length % (dFn u).length))) := by
  rcases ha with ⟨wa⟩
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hq := core_fst_of hst
  have hrem := core_snd_of hst
  have hd_u := core_comp hd hu
  have hstep : CorePolyTimeFn (fun p => divModStep (dFn (sndWord (sndWord p))) (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hd_u) hst
      (core_iteBool (core_unaryLeW hd_u hrem)
        (core_pair (core_consBit_of hq true) (core_dropUnaryW hd_u hrem))
        hst)).of_eq fun p => by
      simp only [divModStep]
  have hloop := @core_loopN_bounded aFn (fun u => pairWord [] (aFn u))
    (fun st u => divModStep (dFn u) st)
    ⟨wa⟩ (core_pair (core_const []) ⟨wa⟩) hstep
    (fun u st => ∃ q rem, st = pairWord q rem ∧ q.length + rem.length ≤ (aFn u).length)
    (2 * wa.coeff + 1) wa.deg
    (fun u => ⟨[], aFn u, rfl, by simp⟩)
    (fun u st ⟨q, rem, hst_eq, hlen⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ wa.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have ha_le := wa.len_le u
      have hbd : (pairWord q rem).length ≤ (2 * wa.coeff + 1) * (u.length + 1) ^ wa.deg := by
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hbd, ?_⟩
      simp only [divModStep, fstWord_pairWord, sndWord_pairWord]
      split_ifs with hnil hle
      · exact ⟨q, rem, rfl, hlen⟩
      · refine ⟨true :: q, dropUnaryW (dFn u) rem, rfl, ?_⟩
        rw [dropUnaryW_eq, List.length_drop, List.length_cons]
        have hpos := hd_pos u
        have hle' : (dFn u).length ≤ rem.length := by simpa [unaryLeW_eq] using hle
        omega
      · exact ⟨q, rem, rfl, hlen⟩)
  have hqOut := core_fst_of hloop
  have hremOut := core_unaryLenMul (core_snd_of hloop) (core_const [true])
  exact (core_pair hqOut hremOut).of_eq fun u => by
    rw [repeat_divModStep_spec (dFn u) (hd_pos u) (aFn u).length [] (aFn u) le_rfl]
    simp only [fstWord_pairWord, sndWord_pairWord, List.append_nil, List.length_cons,
      List.length_nil, List.length_drop]
    congr 1
    have hmod : (aFn u).length - (aFn u).length / (dFn u).length * (dFn u).length =
        (aFn u).length % (dFn u).length := by
      have hdm := Nat.div_add_mod (aFn u).length (dFn u).length
      rw [Nat.mul_comm] at hdm
      omega
    simp [unaryWord, hmod]

/-- Bounded counter step: pops one unary tick from `rem`, advances `idx`, and increments `cnt`
when `pred idx u = true`. -/
private def countLoopStep (pred : Word → Word → Bool) (st u : Word) : Word :=
  let rem := fstWord st
  let rest := sndWord st
  let idx := fstWord rest
  let cnt := sndWord rest
  if rem.isEmpty then st
  else pairWord rem.tail (pairWord (true :: idx) (if pred idx u then true :: cnt else cnt))

private theorem repeat_countLoopStep (pred : Word → Word → Bool) (u : Word) :
    ∀ (k : Nat) (idx cnt : Word),
      Nat.repeat (fun st => countLoopStep pred st u) k (pairWord (unaryWord k) (pairWord idx cnt)) =
        pairWord []
          (pairWord (unaryWord k ++ idx)
            (unaryWord ((Finset.univ.filter fun j : Fin k =>
              pred (unaryWord j.val ++ idx) u = true).card) ++ cnt))
  | 0, idx, cnt => by simp [unaryWord, Nat.repeat]
  | k + 1, idx, cnt => by
      rw [repeat_succ_left]
      have hstep : countLoopStep pred (pairWord (unaryWord (k + 1)) (pairWord idx cnt)) u =
          pairWord (unaryWord k) (pairWord (true :: idx) (if pred idx u then true :: cnt else cnt)) := by
        simp [countLoopStep, unaryWord, List.replicate_succ, fstWord_pairWord, sndWord_pairWord]
      rw [hstep, repeat_countLoopStep pred u k (true :: idx)]
      have hcard :
          (Finset.univ.filter fun j : Fin (k + 1) =>
            pred (unaryWord j.val ++ idx) u = true).card =
          (Finset.univ.filter fun j : Fin k =>
            pred (unaryWord j.val ++ (true :: idx)) u = true).card +
          if pred idx u = true then 1 else 0 := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, unaryWord, List.replicate_zero, List.nil_append,
          List.replicate_succ', List.append_assoc, List.singleton_append]
        exact Nat.add_comm _ _
      congr 1
      congr 1
      · simp [unaryWord, List.replicate_succ', List.append_assoc]
      · cases hb : pred idx u with
        | true =>
            simp only [hb, ↓reduceIte] at hcard ⊢
            rw [hcard]
            simp [unaryWord, List.replicate_succ', List.append_assoc]
        | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard ⊢
            rw [hcard]

/-- Counts `{j : Fin (nFn u).length | pred (unaryWord j.val) u = true}` in unary inside
`CorePolyTimeFn`. -/
theorem core_countLoop {nFn : Word → Word} {pred : Word → Word → Bool}
    (hn : CorePolyTimeFn nFn)
    (hpred : CorePolyTimeFn (fun p => [pred (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun u =>
      unaryWord ((Finset.univ.filter fun j : Fin (nFn u).length =>
        pred (unaryWord j.val) u = true).card)) := by
  rcases hn with ⟨wn⟩
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hidx := core_fst_of hrest
  have hcnt := core_snd_of hrest
  have hbit := core_comp hpred (core_pair hidx hu)
  have hstep : CorePolyTimeFn (fun p => countLoopStep pred (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem)
        (core_pair (core_consBit_of hidx true)
          (core_iteBool hbit (core_consBit_of hcnt true) hcnt)))).of_eq fun p => by
      simp only [countLoopStep]
      cases (fstWord (fstWord (sndWord p))).isEmpty with
      | true => rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
  have hinit : CorePolyTimeFn (fun u => pairWord (unaryWord (nFn u).length) (pairWord [] [])) :=
    core_pair ((core_unaryLenMul ⟨wn⟩ (core_const [true])).of_eq fun u => by simp [unaryWord])
      (core_const (pairWord [] []))
  have hloop := @core_loopN_bounded nFn
    (fun u => pairWord (unaryWord (nFn u).length) (pairWord [] []))
    (fun st u => countLoopStep pred st u)
    ⟨wn⟩ hinit hstep
    (fun u st => ∃ rem idx cnt, st = pairWord rem (pairWord idx cnt) ∧
      rem.length + idx.length = (nFn u).length ∧ cnt.length ≤ idx.length)
    (5 * wn.coeff + 2) wn.deg
    (fun u => ⟨unaryWord (nFn u).length, [], [], rfl, by simp [unaryWord_length], Nat.zero_le _⟩)
    (fun u st ⟨rem, idx, cnt, hst_eq, hsum, hcnt_le⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ wn.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have hn_le := wn.len_le u
      have hbd : (pairWord rem (pairWord idx cnt)).length ≤ (5 * wn.coeff + 2) * (u.length + 1) ^ wn.deg := by
        rw [pairWord_length, pairWord_length]
        have htot : 2 * rem.length + (2 * idx.length + cnt.length + 1) + 1 ≤
            5 * (wn.coeff * (u.length + 1) ^ wn.deg) + 2 * (u.length + 1) ^ wn.deg := by omega
        calc
          _ ≤ 5 * (wn.coeff * (u.length + 1) ^ wn.deg) + 2 * (u.length + 1) ^ wn.deg := htot
          _ = (5 * wn.coeff + 2) * (u.length + 1) ^ wn.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], idx, cnt, by simp [countLoopStep, fstWord_pairWord], hsum, hcnt_le⟩
      | cons b bs =>
          refine ⟨bs, true :: idx, if pred idx u then true :: cnt else cnt,
            by simp [countLoopStep, fstWord_pairWord, sndWord_pairWord], ?_, ?_⟩
          · simp only [List.length_cons] at hsum ⊢; omega
          · cases pred idx u <;> simp <;> omega)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    rw [repeat_countLoopStep pred u (nFn u).length [] []]
    simp

/-- Bounded universal check `decide (∀ j : Fin (nFn u).length, pred (unaryWord j.val) u = true)`
in `CorePolyTimeFn`. -/
theorem core_forallLoop {nFn : Word → Word} {pred : Word → Word → Bool}
    (hn : CorePolyTimeFn nFn)
    (hpred : CorePolyTimeFn (fun p => [pred (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun u =>
      [decide (∀ j : Fin (nFn u).length, pred (unaryWord j.val) u = true)]) := by
  have hcnt := core_countLoop hn hpred
  exact (core_unaryEqLen hcnt hn).of_eq fun u => by
    congr 1
    rw [unaryWord_length, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hcard := Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin (nFn u).length)))
      (p := fun j => pred (unaryWord j.val) u = true)
    simpa [Finset.card_univ, Fintype.card_fin] using hcard

/-- Concrete deterministic polynomial time `P` grounded on `CorePolyTimeFn`. -/
def InP : CompClass :=
  fun L => CorePolyTimeFn (fun x : Word => [L x])

/-- Exact equivalence between `InP` and physical `BinaryMachine` `InBM_P`. -/
theorem inP_iff_inBM_P (L : Lang) :
    InP L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- Exact equivalence between `InP` and `ClockedAlternationCore.InBM_P`. -/
theorem inP_iff_clockedInBM_P (L : Lang) :
    InP L ↔ PNP.ClockedAlternationCore.InBM_P L :=
  (inP_iff_inBM_P L).trans (inBM_P_iff_clockedInBM_P L)

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (fun x => !L x) :=
  core_notBool hL

/-- `InP` is closed under `CorePolyTimeFn` precomposition. -/
theorem inP_comp {L : Lang} {f : Word → Word} (hL : InP L) (hf : CorePolyTimeFn f) :
    InP (fun x => L (f x)) :=
  core_comp hL hf

/-! ## Section 2: Exact Finite-Coin Probability Calculus over `Fin (2 ^ r)` -/

/-- Decodes a natural number `n` into its little-endian `r`-bit binary word. -/
def wordOfNat : Nat → Nat → Word
  | 0, _ => []
  | r + 1, n => (n % 2 == 1) :: wordOfNat r (n / 2)

/-- Exact length of `wordOfNat r n`. -/
@[simp]
theorem wordOfNat_length (r n : Nat) : (wordOfNat r n).length = r := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => simp [wordOfNat, ih]

/-- Encodes a binary word into a natural number (little-endian). -/
def natOfWord : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfWord bs

/-- Upper bound `natOfWord w < 2 ^ w.length`. -/
theorem natOfWord_lt (w : Word) : natOfWord w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      simp only [natOfWord, List.length_cons, Nat.pow_succ']
      cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)

/-- Left inverse `natOfWord (wordOfNat r n) = n` for `n < 2 ^ r`. -/
theorem natOfWord_wordOfNat : ∀ (r n : Nat), n < 2 ^ r → natOfWord (wordOfNat r n) = n
  | 0, n, hn => by simp [wordOfNat, natOfWord]; omega
  | r + 1, n, hn => by
      have hhalf : n / 2 < 2 ^ r := by
        rw [Nat.pow_succ] at hn; omega
      simp only [wordOfNat, natOfWord, natOfWord_wordOfNat r (n / 2) hhalf]
      cases hmod : n % 2 with
      | zero => simp; omega
      | succ k =>
          have hk : k = 0 := by omega
          subst hk
          simp; omega

/-- Right inverse `wordOfNat w.length (natOfWord w) = w`. -/
theorem wordOfNat_natOfWord (w : Word) : wordOfNat w.length (natOfWord w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, wordOfNat, natOfWord]
      cases b with
      | false =>
          simp [ih]
      | true =>
          have h1 : (1 + 2 * natOfWord bs) % 2 = 1 := by omega
          have h2 : (1 + 2 * natOfWord bs) / 2 = natOfWord bs := by omega
          simp [h1, h2, ih]

/-- Canonical binary word corresponding to `i : Fin (2 ^ r)`. -/
def wordOfFin (r : Nat) (i : Fin (2 ^ r)) : Word :=
  wordOfNat r i.val

/-- Length of `wordOfFin r i`. -/
@[simp]
theorem wordOfFin_length (r : Nat) (i : Fin (2 ^ r)) : (wordOfFin r i).length = r :=
  wordOfNat_length r i.val

/-- Canonical `Fin (2 ^ r)` index corresponding to a length-`r` binary word. -/
def finOfWord (r : Nat) (w : Word) (hw : w.length = r) : Fin (2 ^ r) :=
  ⟨natOfWord w, by rw [← hw]; exact natOfWord_lt w⟩

/-- Round-trip `wordOfFin r (finOfWord r w hw) = w`. -/
@[simp]
theorem wordOfFin_finOfWord (r : Nat) (w : Word) (hw : w.length = r) :
    wordOfFin r (finOfWord r w hw) = w := by
  subst hw
  exact wordOfNat_natOfWord w

/-- Round-trip `finOfWord r (wordOfFin r i) = i`. -/
@[simp]
theorem finOfWord_wordOfFin (r : Nat) (i : Fin (2 ^ r)) :
    finOfWord r (wordOfFin r i) (wordOfFin_length r i) = i := by
  apply Fin.ext
  exact natOfWord_wordOfNat r i.val i.isLt

/-- `wordOfFin r` is injective. -/
theorem wordOfFin_inj (r : Nat) {i j : Fin (2 ^ r)} (h : wordOfFin r i = wordOfFin r j) :
    i = j := by
  have hi := finOfWord_wordOfFin r i
  have hj := finOfWord_wordOfFin r j
  rw [← hi, ← hj]
  apply Fin.ext
  simp [finOfWord, h]

/-- Concatenates two finite-coin indices into `Fin (2 ^ (r₁ + r₂))`. -/
def joinFin (r₁ r₂ : Nat) (p : Fin (2 ^ r₁) × Fin (2 ^ r₂)) : Fin (2 ^ (r₁ + r₂)) :=
  finOfWord (r₁ + r₂) (wordOfFin r₁ p.1 ++ wordOfFin r₂ p.2) (by simp)

/-- Splits a finite-coin index in `Fin (2 ^ (r₁ + r₂))` into prefix and suffix indices. -/
def splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) : Fin (2 ^ r₁) × Fin (2 ^ r₂) :=
  (finOfWord r₁ ((wordOfFin (r₁ + r₂) i).take r₁) (by simp),
   finOfWord r₂ ((wordOfFin (r₁ + r₂) i).drop r₁) (by simp))

/-- Word concatenation identity for `joinFin`. -/
@[simp]
theorem wordOfFin_joinFin (r₁ r₂ : Nat) (i₁ : Fin (2 ^ r₁)) (i₂ : Fin (2 ^ r₂)) :
    wordOfFin (r₁ + r₂) (joinFin r₁ r₂ (i₁, i₂)) = wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂ :=
  wordOfFin_finOfWord (r₁ + r₂) _ _

/-- Left inverse `splitFin r₁ r₂ (joinFin r₁ r₂ p) = p`. -/
@[simp]
theorem splitFin_joinFin (r₁ r₂ : Nat) (p : Fin (2 ^ r₁) × Fin (2 ^ r₂)) :
    splitFin r₁ r₂ (joinFin r₁ r₂ p) = p := by
  rcases p with ⟨i₁, i₂⟩
  ext
  · have h := wordOfFin_joinFin r₁ r₂ i₁ i₂
    simp only [splitFin, h, List.take_left' (wordOfFin_length r₁ i₁), finOfWord_wordOfFin]
  · have h := wordOfFin_joinFin r₁ r₂ i₁ i₂
    simp only [splitFin, h, List.drop_left' (wordOfFin_length r₁ i₁), finOfWord_wordOfFin]

/-- Right inverse `joinFin r₁ r₂ (splitFin r₁ r₂ i) = i`. -/
@[simp]
theorem joinFin_splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) :
    joinFin r₁ r₂ (splitFin r₁ r₂ i) = i := by
  apply wordOfFin_inj (r₁ + r₂)
  simp only [wordOfFin_joinFin, splitFin, wordOfFin_finOfWord, List.take_append_drop]

/-- XOR-shift on `Fin (2 ^ r)` by a fixed length-`r` shift word `s`. -/
def xorFin (r : Nat) (s : Word) (hs : s.length = r) (i : Fin (2 ^ r)) : Fin (2 ^ r) :=
  finOfWord r (xorWords (wordOfFin r i) s) (by simp [hs])

/-- Word image under `xorFin`. -/
@[simp]
theorem wordOfFin_xorFin (r : Nat) (s : Word) (hs : s.length = r) (i : Fin (2 ^ r)) :
    wordOfFin r (xorFin r s hs i) = xorWords (wordOfFin r i) s :=
  wordOfFin_finOfWord r _ _

/-- `xorFin r s hs` is an involution on `Fin (2 ^ r)`. -/
theorem xorFin_involutive (r : Nat) (s : Word) (hs : s.length = r) :
    Function.Involutive (xorFin r s hs) := by
  intro i
  apply wordOfFin_inj r
  rw [wordOfFin_xorFin, wordOfFin_xorFin, xorWords_right_cancel (by simp [hs])]

/-- Exact count of accepting length-`r` coins for predicate `R : Word → Word → Bool` on `x`. -/
def acceptCount (R : Word → Word → Bool) (x : Word) (r : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card

/-- Exact rational acceptance probability `acceptCount R x r / 2^r` over `Fin (2 ^ r)`. -/
def acceptFrac (R : Word → Word → Bool) (x : Word) (r : Nat) : ℚ :=
  (acceptCount R x r : ℚ) / ((2 ^ r : Nat) : ℚ)

/-- Positivity of `((2 ^ r : Nat) : ℚ)`. -/
theorem two_pow_rat_pos (r : Nat) : (0 : ℚ) < ((2 ^ r : Nat) : ℚ) := by
  exact_mod_cast (Nat.pow_pos (by omega : 0 < 2) (n := r))

/-- Non-negativity of `acceptFrac`. -/
theorem acceptFrac_nonneg (R : Word → Word → Bool) (x : Word) (r : Nat) :
    0 ≤ acceptFrac R x r := by
  unfold acceptFrac
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (two_pow_rat_pos r))

/-- Upper bound `acceptFrac R x r ≤ 1`. -/
theorem acceptFrac_le_one (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptFrac R x r ≤ 1 := by
  unfold acceptFrac acceptCount
  have hle : (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card ≤
      2 ^ r := by
    calc
      _ ≤ (Finset.univ : Finset (Fin (2 ^ r))).card := Finset.card_filter_le _ _
      _ = 2 ^ r := by simp
  have hle' : ((Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card : ℚ) ≤
      ((2 ^ r : Nat) : ℚ) := by exact_mod_cast hle
  exact (div_le_one (two_pow_rat_pos r)).mpr hle'

/-- Exact complement law `acceptFrac (!R) x r = 1 - acceptFrac R x r`. -/
theorem acceptFrac_not (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptFrac (fun u c => !R u c) x r = 1 - acceptFrac R x r := by
  unfold acceptFrac acceptCount
  have hsum :
      (Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true)).card +
        (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card = 2 ^ r := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true))
        (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      simp [h2] at h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true) ∪
          Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases R x (wordOfFin r i) <;> simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hpos := ne_of_gt (two_pow_rat_pos r)
  have hq :
      ((Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true)).card : ℚ) +
        ((Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card : ℚ) =
        ((2 ^ r : Nat) : ℚ) := by exact_mod_cast hsum
  field_simp [hpos]
  linarith

/-- Pointwise implication yields monotonicity of `acceptFrac`. -/
theorem acceptFrac_mono {R₁ R₂ : Word → Word → Bool} {x : Word} {r : Nat}
    (himp : ∀ c : Word, c.length = r → R₁ x c = true → R₂ x c = true) :
    acceptFrac R₁ x r ≤ acceptFrac R₂ x r := by
  unfold acceptFrac acceptCount
  apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_rat_pos r))
  have hsub : Finset.univ.filter (fun i : Fin (2 ^ r) => R₁ x (wordOfFin r i) = true) ⊆
      Finset.univ.filter (fun i : Fin (2 ^ r) => R₂ x (wordOfFin r i) = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact himp (wordOfFin r i) (wordOfFin_length r i) hi
  exact_mod_cast Finset.card_le_card hsub

/-- Extensional equality of `acceptFrac` for predicates agreeing on length-`r` coins. -/
theorem acceptFrac_congr {R₁ R₂ : Word → Word → Bool} {x : Word} {r : Nat}
    (heq : ∀ c : Word, c.length = r → R₁ x c = R₂ x c) :
    acceptFrac R₁ x r = acceptFrac R₂ x r :=
  le_antisymm (acceptFrac_mono fun c hc h => by rw [← heq c hc]; exact h)
    (acceptFrac_mono fun c hc h => by rw [heq c hc]; exact h)

/-- Coin-independent predicate has `acceptFrac` equal to `1` or `0`. -/
theorem acceptFrac_independent_of_coin {R : Word → Word → Bool} {x : Word} {r : Nat} {b : Bool}
    (hconst : ∀ c : Word, c.length = r → R x c = b) :
    acceptFrac R x r = if b = true then 1 else 0 := by
  unfold acceptFrac acceptCount
  cases b with
  | true =>
      have hf : Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true) =
          Finset.univ := by
        ext i; simp [hconst (wordOfFin r i) (wordOfFin_length r i)]
      rw [hf, Finset.card_univ, Fintype.card_fin]
      simp
  | false =>
      have hf : Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true) = ∅ := by
        ext i; simp [hconst (wordOfFin r i) (wordOfFin_length r i)]
      rw [hf, Finset.card_empty]
      simp

/-- XOR-shift invariance of `acceptFrac`. -/
theorem acceptFrac_xor_invariant (R : Word → Word → Bool) (x : Word) (r : Nat)
    (s : Word) (hs : s.length = r) :
    acceptFrac (fun u c => R u (xorWords c s)) x r = acceptFrac R x r := by
  unfold acceptFrac
  congr 1
  exact_mod_cast (by
    unfold acceptCount
    refine Finset.card_bij (fun i _ => xorFin r s hs i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordOfFin_xorFin] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact (xorFin_involutive r s hs).injective h
    · intro j hj
      refine ⟨xorFin r s hs j, ?_, xorFin_involutive r s hs j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordOfFin_xorFin] at hj ⊢
      rw [xorWords_right_cancel (by simp [hs])]
      exact hj : acceptCount (fun u c => R u (xorWords c s)) x r = acceptCount R x r)

/-- Exact finite Union Bound over any finite index type `ι` for `acceptFrac`. -/
theorem acceptFrac_union_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : ι → Word → Word → Bool) (U : Word → Word → Bool) (x : Word) (r : Nat)
    (hcover : ∀ c : Word, c.length = r → U x c = true → ∃ a : ι, R a x c = true) :
    acceptFrac U x r ≤ ∑ a : ι, acceptFrac (R a) x r := by
  unfold acceptFrac
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_rat_pos r))
  have hsub :
      Finset.univ.filter (fun i : Fin (2 ^ r) => U x (wordOfFin r i) = true) ⊆
        Finset.univ.biUnion
          (fun a : ι => Finset.univ.filter (fun i : Fin (2 ^ r) => R a x (wordOfFin r i) = true)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hcover (wordOfFin r i) (wordOfFin_length r i) hi with ⟨a, ha⟩
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by simp [ha]⟩
  have hcard : acceptCount U x r ≤ ∑ a : ι, acceptCount (R a) x r :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  exact_mod_cast hcard

/-- Exact Fubini / Law of Total Probability for concatenated coin spaces `{0,1}^{r₁ + r₂}`. -/
theorem acceptFrac_fubini (R : Word → Word → Word → Bool) (x : Word) (r₁ r₂ : Nat) :
    acceptFrac (fun u c => R u (c.take r₁) (c.drop r₁)) x (r₁ + r₂) =
      (∑ i₁ : Fin (2 ^ r₁), acceptFrac (fun u c₂ => R u (wordOfFin r₁ i₁) c₂) x r₂) /
        ((2 ^ r₁ : Nat) : ℚ) := by
  have hcnt :
      acceptCount (fun u c => R u (c.take r₁) (c.drop r₁)) x (r₁ + r₂) =
        ∑ i₁ : Fin (2 ^ r₁), acceptCount (fun u c₂ => R u (wordOfFin r₁ i₁) c₂) x r₂ := by
    unfold acceptCount
    have hbij :
        (Finset.univ.filter (fun i : Fin (2 ^ (r₁ + r₂)) =>
          R x ((wordOfFin (r₁ + r₂) i).take r₁) ((wordOfFin (r₁ + r₂) i).drop r₁) = true)).card =
        (Finset.univ.filter (fun p : Fin (2 ^ r₁) × Fin (2 ^ r₂) =>
          R x (wordOfFin r₁ p.1) (wordOfFin r₂ p.2) = true)).card := by
      refine Finset.card_bij (fun i _ => splitFin r₁ r₂ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hw : wordOfFin (r₁ + r₂) i =
            wordOfFin r₁ (splitFin r₁ r₂ i).1 ++ wordOfFin r₂ (splitFin r₁ r₂ i).2 := by
          have hwf := wordOfFin_joinFin r₁ r₂ (splitFin r₁ r₂ i).1 (splitFin r₁ r₂ i).2
          simpa only [Prod.mk.eta, joinFin_splitFin] using hwf
        rw [hw, List.take_left' (wordOfFin_length r₁ _),
          List.drop_left' (wordOfFin_length r₁ _)] at hi
        exact hi
      · intro i₁ _ i₂ _ h
        have := congrArg (joinFin r₁ r₂) h
        simpa only [joinFin_splitFin] using this
      · intro p hp
        refine ⟨joinFin r₁ r₂ p, ?_, splitFin_joinFin r₁ r₂ p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [wordOfFin_joinFin, List.take_left' (wordOfFin_length r₁ _),
          List.drop_left' (wordOfFin_length r₁ _)]
        exact hp
    rw [hbij]
    have hprod :
        (Finset.univ.filter (fun p : Fin (2 ^ r₁) × Fin (2 ^ r₂) =>
          R x (wordOfFin r₁ p.1) (wordOfFin r₂ p.2) = true)).card =
        ∑ i₁ : Fin (2 ^ r₁),
          (Finset.univ.filter (fun i₂ : Fin (2 ^ r₂) =>
            R x (wordOfFin r₁ i₁) (wordOfFin r₂ i₂) = true)).card := by
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      congr 1
      funext i₁
      rw [Finset.card_filter]
    exact hprod
  unfold acceptFrac
  rw [hcnt, Nat.cast_sum, ← Finset.sum_div, div_div]
  have hmul : ((2 ^ (r₁ + r₂) : Nat) : ℚ) = ((2 ^ r₂ : Nat) : ℚ) * ((2 ^ r₁ : Nat) : ℚ) := by
    rw [Nat.pow_add, Nat.mul_comm]; push_cast; rfl
  rw [hmul]

/-- Exact independence factorization for conjunction on disjoint coin halves `{0,1}^{r₁ + r₂}`. -/
theorem acceptFrac_prod_indep (R₁ R₂ : Word → Word → Bool) (x : Word) (r₁ r₂ : Nat) :
    acceptFrac (fun u c => R₁ u (c.take r₁) && R₂ u (c.drop r₁)) x (r₁ + r₂) =
      acceptFrac R₁ x r₁ * acceptFrac R₂ x r₂ := by
  rw [acceptFrac_fubini (fun u c₁ c₂ => R₁ u c₁ && R₂ u c₂) x r₁ r₂]
  have hterm : ∀ i₁ : Fin (2 ^ r₁),
      acceptFrac (fun u c₂ => R₁ u (wordOfFin r₁ i₁) && R₂ u c₂) x r₂ =
        if R₁ x (wordOfFin r₁ i₁) = true then acceptFrac R₂ x r₂ else 0 := by
    intro i₁
    cases h : R₁ x (wordOfFin r₁ i₁) with
    | true =>
        simp only [↓reduceIte]
        exact acceptFrac_congr fun c₂ _ => by simp [h]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simpa using acceptFrac_independent_of_coin (R := fun u c₂ => R₁ u (wordOfFin r₁ i₁) && R₂ u c₂)
          (x := x) (r := r₂) (b := false) (fun c₂ _ => by simp [h])
  simp only [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  unfold acceptFrac acceptCount
  ring

/-- Taking a length-`r₁` prefix of a uniform `r₂`-bit coin (`r₁ ≤ r₂`) preserves `acceptFrac`. -/
theorem acceptFrac_take_prefix (R : Word → Word → Bool) (x : Word) {r₁ r₂ : Nat}
    (hle : r₁ ≤ r₂) :
    acceptFrac (fun u c => R u (c.take r₁)) x r₂ = acceptFrac R x r₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h := acceptFrac_prod_indep R (fun _ _ => true) x r₁ k
  have htrue : acceptFrac (fun _ _ => true) x k = 1 :=
    acceptFrac_independent_of_coin (b := true) (fun _ _ => rfl)
  rw [htrue, mul_one] at h
  rw [← h]
  exact acceptFrac_congr fun c _ => by simp

/-- Probabilistic existence: if `acceptFrac R x r < 1`, then some length-`r` coin makes `R x c = false`. -/
theorem exists_false_of_acceptFrac_lt_one {R : Word → Word → Bool} {x : Word} {r : Nat}
    (hlt : acceptFrac R x r < 1) :
    ∃ c : Word, c.length = r ∧ R x c = false := by
  by_contra hall
  push Not at hall
  have h1 : acceptFrac R x r = 1 :=
    acceptFrac_independent_of_coin (b := true) fun c hc => by
      cases h : R x c with
      | true => rfl
      | false => exact absurd h (hall c hc)
  linarith

/-- Three-way Boolean majority gate `maj3 a b c`. -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- De Morgan symmetry of `maj3`: `(!maj3 a b c) = maj3 (!a) (!b) (!c)`. -/
theorem maj3_not (a b c : Bool) : (!maj3 a b c) = maj3 (!a) (!b) (!c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Three-trial majority on a `3 * r`-bit coin string. -/
def maj3Pred (R : Word → Word → Bool) (r : Nat) (x c : Word) : Bool :=
  maj3 (R x (c.take r)) (R x ((c.drop r).take r)) (R x (c.drop (2 * r)))

/-- Exact cubic polynomial law for 3-trial majority: `Pr[maj3] = 3 p^2 - 2 p^3`. -/
theorem acceptFrac_maj3_eq (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptFrac (maj3Pred R r) x (3 * r) =
      3 * (acceptFrac R x r) ^ 2 - 2 * (acceptFrac R x r) ^ 3 := by
  set p := acceptFrac R x r
  have hsplit : 3 * r = r + (r + r) := by omega
  rw [hsplit]
  have hcongr :
      acceptFrac (maj3Pred R r) x (r + (r + r)) =
        acceptFrac (fun u c =>
          let c₁ := c.take r
          let c₂₃ := c.drop r
          maj3 (R u c₁) (R u (c₂₃.take r)) (R u (c₂₃.drop r))) x (r + (r + r)) := by
    refine acceptFrac_congr fun c _ => ?_
    simp only [maj3Pred, List.drop_drop, Nat.two_mul]
  rw [hcongr]
  rw [acceptFrac_fubini (fun u c₁ c₂₃ =>
    maj3 (R u c₁) (R u (c₂₃.take r)) (R u (c₂₃.drop r))) x r (r + r)]
  have hinner : ∀ i₁ : Fin (2 ^ r),
      acceptFrac (fun u c₂₃ =>
        maj3 (R u (wordOfFin r i₁)) (R u (c₂₃.take r)) (R u (c₂₃.drop r))) x (r + r) =
        if R x (wordOfFin r i₁) = true then 2 * p - p ^ 2 else p ^ 2 := by
    intro i₁
    cases h1 : R x (wordOfFin r i₁) with
    | true =>
        simp only [↓reduceIte]
        have hor :
            acceptFrac (fun u c₂₃ =>
              maj3 (R u (wordOfFin r i₁)) (R u (c₂₃.take r)) (R u (c₂₃.drop r))) x (r + r) =
            1 - acceptFrac (fun u c₂₃ =>
              (!R u (c₂₃.take r)) && (!R u (c₂₃.drop r))) x (r + r) := by
          rw [← acceptFrac_not]
          refine acceptFrac_congr fun c₂₃ _ => ?_
          simp only [h1, maj3]
          cases R x (c₂₃.take r) <;> cases R x (c₂₃.drop r) <;> rfl
        rw [hor, acceptFrac_prod_indep (fun u c => !R u c) (fun u c => !R u c) x r r,
          acceptFrac_not]
        dsimp [p]; ring
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hand :
            acceptFrac (fun u c₂₃ =>
              maj3 (R u (wordOfFin r i₁)) (R u (c₂₃.take r)) (R u (c₂₃.drop r))) x (r + r) =
            acceptFrac (fun u c₂₃ => R u (c₂₃.take r) && R u (c₂₃.drop r)) x (r + r) := by
          refine acceptFrac_congr fun c₂₃ _ => ?_
          simp only [h1, maj3]
          cases R x (c₂₃.take r) <;> cases R x (c₂₃.drop r) <;> rfl
        rw [hand, acceptFrac_prod_indep R R x r r]
        dsimp [p]; ring
  have hsum :
      (∑ i₁ : Fin (2 ^ r),
        acceptFrac (fun u c₂₃ =>
          maj3 (R u (wordOfFin r i₁)) (R u (c₂₃.take r)) (R u (c₂₃.drop r))) x (r + r)) =
        (acceptCount R x r : ℚ) * (2 * p - p ^ 2) +
          (((2 ^ r : Nat) : ℚ) - (acceptCount R x r : ℚ)) * p ^ 2 := by
    simp only [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcomp :
        ((Finset.univ.filter (fun i₁ : Fin (2 ^ r) => ¬R x (wordOfFin r i₁) = true)).card : ℚ) =
          ((2 ^ r : Nat) : ℚ) - (acceptCount R x r : ℚ) := by
      have htot : acceptCount R x r +
          (Finset.univ.filter (fun i₁ : Fin (2 ^ r) => ¬R x (wordOfFin r i₁) = true)).card = 2 ^ r := by
        unfold acceptCount
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ i₁ : Fin (2 ^ r),
            (if R x (wordOfFin r i₁) = true then 1 else 0) +
              (if ¬R x (wordOfFin r i₁) = true then 1 else 0) = 1 := fun i₁ => by
          split_ifs <;> omega
        rw [Finset.sum_congr rfl fun i₁ _ => h1 i₁]
        simp
      have htot' : (acceptCount R x r : ℚ) +
          ((Finset.univ.filter (fun i₁ : Fin (2 ^ r) => ¬R x (wordOfFin r i₁) = true)).card : ℚ) =
          ((2 ^ r : Nat) : ℚ) := by exact_mod_cast htot
      linarith
    rw [hcomp]
    rfl
  rw [hsum]
  have hpos := ne_of_gt (two_pow_rat_pos r)
  have hpdef : p = (acceptCount R x r : ℚ) / ((2 ^ r : Nat) : ℚ) := rfl
  rw [hpdef]
  field_simp [hpos]
  ring

/-- Upper-bound amplification of `maj3`: `p ≤ q → 0 ≤ p → 3 p^2 - 2 p^3 ≤ 3 q^2 - 2 q^3` for `q ≤ 1/2`. -/
theorem maj3_poly_mono {p q : ℚ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    3 * p ^ 2 - 2 * p ^ 3 ≤ 3 * q ^ 2 - 2 * q ^ 3 := by
  have hdiff : (3 * q ^ 2 - 2 * q ^ 3) - (3 * p ^ 2 - 2 * p ^ 3) =
      (q - p) * (3 * (q + p) - 2 * (q ^ 2 + q * p + p ^ 2)) := by ring
  have h1 : 0 ≤ q - p := by linarith
  have h2 : 0 ≤ 3 * (q + p) - 2 * (q ^ 2 + q * p + p ^ 2) := by
    have hq2 : q ^ 2 ≤ q := by nlinarith
    have hp2 : p ^ 2 ≤ p := by nlinarith
    have hqp : q * p ≤ p := by nlinarith
    nlinarith
  nlinarith

/-- Three-level iterated `maj3` (27 independent trials) shrinks error from `1/3` to `≤ 1/8`. -/
def maj27Pred (R : Word → Word → Bool) (r : Nat) (x c : Word) : Bool :=
  maj3Pred (maj3Pred (maj3Pred R r) (3 * r)) (9 * r) x c

/-- `maj27Pred` shrinks small acceptance probability `≤ 1/3` down to `≤ 1/8`. -/
theorem acceptFrac_maj27_le_eighth {R : Word → Word → Bool} {x : Word} {r : Nat}
    (hle : acceptFrac R x r ≤ (1 : ℚ) / 3) :
    acceptFrac (maj27Pred R r) x (27 * r) ≤ (1 : ℚ) / 8 := by
  have hstep1 : acceptFrac (maj3Pred R r) x (3 * r) ≤ (7 : ℚ) / 27 := by
    rw [acceptFrac_maj3_eq]
    have hm := maj3_poly_mono (acceptFrac_nonneg R x r) hle (by norm_num)
    linarith [show (3 * ((1 : ℚ) / 3) ^ 2 - 2 * ((1 : ℚ) / 3) ^ 3 : ℚ) = 7 / 27 by norm_num]
  have hstep2 : acceptFrac (maj3Pred (maj3Pred R r) (3 * r)) x (9 * r) ≤ (1 : ℚ) / 5 := by
    have h9 : 9 * r = 3 * (3 * r) := by omega
    rw [h9, acceptFrac_maj3_eq]
    have hm := maj3_poly_mono (acceptFrac_nonneg _ x _) hstep1 (by norm_num)
    linarith [show (3 * ((7 : ℚ) / 27) ^ 2 - 2 * ((7 : ℚ) / 27) ^ 3 : ℚ) ≤ 1 / 5 by norm_num]
  have h27 : 27 * r = 3 * (9 * r) := by omega
  rw [h27]
  change acceptFrac (maj3Pred (maj3Pred (maj3Pred R r) (3 * r)) (9 * r)) x (3 * (9 * r)) ≤ 1 / 8
  rw [acceptFrac_maj3_eq]
  have hm := maj3_poly_mono (acceptFrac_nonneg _ x _) hstep2 (by norm_num)
  linarith [show (3 * ((1 : ℚ) / 5) ^ 2 - 2 * ((1 : ℚ) / 5) ^ 3 : ℚ) ≤ 1 / 8 by norm_num]

/-- `maj27Pred` boosts high acceptance probability `≥ 2/3` up to `≥ 7/8`. -/
theorem acceptFrac_maj27_ge_seven_eighths {R : Word → Word → Bool} {x : Word} {r : Nat}
    (hge : (2 : ℚ) / 3 ≤ acceptFrac R x r) :
    (7 : ℚ) / 8 ≤ acceptFrac (maj27Pred R r) x (27 * r) := by
  have hnot_le : acceptFrac (fun u c => !R u c) x r ≤ (1 : ℚ) / 3 := by
    rw [acceptFrac_not]; linarith
  have h27 := acceptFrac_maj27_le_eighth hnot_le
  have hflip : ∀ c : Word, (!maj27Pred R r x c) = maj27Pred (fun u d => !R u d) r x c := by
    intro c
    have h1 : ∀ (P : Word → Word → Bool) (k : Nat) (d : Word),
        (!maj3Pred P k x d) = maj3Pred (fun u e => !P u e) k x d := fun P k d => by
      dsimp only [maj3Pred]
      exact maj3_not _ _ _
    have hcong : ∀ (P Q : Word → Word → Bool) (k : Nat) (d : Word),
        (∀ e, P x e = Q x e) → maj3Pred P k x d = maj3Pred Q k x d := fun P Q k d hPQ => by
      simp only [maj3Pred, hPQ]
    dsimp only [maj27Pred]
    rw [h1]
    refine hcong _ _ (9 * r) c fun d => ?_
    rw [h1]
    refine hcong _ _ (3 * r) d fun e => ?_
    exact h1 R r e
  have hceq : acceptFrac (fun u c => !maj27Pred R r u c) x (27 * r) =
      acceptFrac (maj27Pred (fun u d => !R u d) r) x (27 * r) :=
    acceptFrac_congr fun c _ => hflip c
  rw [acceptFrac_not] at hceq
  linarith

/-! ## Section 3: Concrete Classes (`InNP`, `InMA`, `InSym2P`, `InPH`) and Matrix Games -/

/-- Concrete nondeterministic polynomial time `NP`. -/
def InNP : CompClass :=
  fun L =>
    ∃ (m : PolyExpr) (V : Lang), InP V ∧
      ∀ x : Word, L x = true ↔
        ∃ y : Word, y.length = m.eval x.length ∧ V (pairWord x y) = true

/-- Concrete co-nondeterministic polynomial time `co-NP`. -/
def InCoNP : CompClass :=
  fun L => InNP (fun x => !L x)

/-- Concrete bounded-error probabilistic polynomial time `BPP`. -/
def InBPP : CompClass :=
  fun L =>
    ∃ (r : PolyExpr) (V : Lang), InP V ∧
      ∀ x : Word,
        (L x = true → (2 : ℚ) / 3 ≤ acceptFrac (fun u c => V (pairWord u c)) x (r.eval x.length)) ∧
        (L x = false → acceptFrac (fun u c => V (pairWord u c)) x (r.eval x.length) ≤ (1 : ℚ) / 3)

/-- Concrete Merlin–Arthur class `MA`. -/
def InMA : CompClass :=
  fun L =>
    ∃ (m r : PolyExpr) (V : Lang), InP V ∧
      ∀ x : Word,
        (L x = true →
          ∃ y : Word, y.length = m.eval x.length ∧
            (2 : ℚ) / 3 ≤ acceptFrac (fun u c => V (pairWord (pairWord u y) c)) x (r.eval x.length)) ∧
        (L x = false →
          ∀ y : Word, y.length = m.eval x.length →
            acceptFrac (fun u c => V (pairWord (pairWord u y) c)) x (r.eval x.length) ≤ (1 : ℚ) / 3)

mutual
  /-- Concrete level-`k` existential polynomial hierarchy class `Σ_k^P`. -/
  def InSigmaK : Nat → CompClass
    | 0 => InP
    | k + 1 => fun L =>
        ∃ (m : PolyExpr) (A : Lang), InPiK k A ∧
          ∀ x : Word, L x = true ↔
            ∃ y : Word, y.length = m.eval x.length ∧ A (pairWord x y) = true

  /-- Concrete level-`k` universal polynomial hierarchy class `Π_k^P`. -/
  def InPiK : Nat → CompClass
    | 0 => InP
    | k + 1 => fun L =>
        ∃ (m : PolyExpr) (A : Lang), InSigmaK k A ∧
          ∀ x : Word, L x = true ↔
            ∀ y : Word, y.length = m.eval x.length → A (pairWord x y) = true
end

/-- Concrete second-level existential polynomial hierarchy `Σ_2^P`. -/
abbrev InSigma2 : CompClass := InSigmaK 2

/-- Concrete second-level universal polynomial hierarchy `Π_2^P`. -/
abbrev InPi2 : CompClass := InPiK 2

/-- Concrete polynomial-time hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH : CompClass :=
  fun L => ∃ k : Nat, InSigmaK k L

/-- Concrete **Symmetric Alternation** `S_2^P` (`InSym2P`, Russell–Sundaram / Canetti / Cai):
a polynomial-time predicate `V(x, y, z)` (`|y| = |z| = m(|x|)`) admitting an irrefutable
Yes-witness `y*` when `L x = true` and an irrefutable No-witness `z*` when `L x = false`. -/
def InSym2P : CompClass :=
  fun L =>
    ∃ (m : PolyExpr) (V : Lang), InP V ∧
      ∀ x : Word,
        (L x = true →
          ∃ y : Word, y.length = m.eval x.length ∧
            ∀ z : Word, z.length = m.eval x.length → V (pairWord (pairWord x y) z) = true) ∧
        (L x = false →
          ∃ z : Word, z.length = m.eval x.length ∧
            ∀ y : Word, y.length = m.eval x.length → V (pairWord (pairWord x y) z) = false)

/-- Finite `N × N` Boolean game matrix. -/
abbrev BoolMatrix (N : Nat) := Fin N → Fin N → Bool

/-- Matrix `M` has an all-`1` row `y*`. -/
def HasAllOneRow {N : Nat} (M : BoolMatrix N) : Prop :=
  ∃ y : Fin N, ∀ z : Fin N, M y z = true

/-- Matrix `M` has an all-`0` column `z*`. -/
def HasAllZeroCol {N : Nat} (M : BoolMatrix N) : Prop :=
  ∃ z : Fin N, ∀ y : Fin N, M y z = false

/-- Mutual exclusion: a Boolean matrix cannot simultaneously have an all-`1` row and an all-`0`
column. -/
theorem not_allOneRow_and_allZeroCol {N : Nat} (M : BoolMatrix N) :
    ¬(HasAllOneRow M ∧ HasAllZeroCol M) := by
  rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
  have h1 := hy z
  have h0 := hz y
  rw [h1] at h0
  cases h0

/-- The `S_2^P` zero-sum game promise on an `N × N` Boolean matrix `M`: either an all-`1` row
or an all-`0` column exists. -/
def Sym2GamePromise {N : Nat} (M : BoolMatrix N) : Prop :=
  HasAllOneRow M ∨ HasAllZeroCol M

/-- Induced `2^m × 2^m` Boolean game matrix of a verifier `V` at input `x` and witness length `m`. -/
def gameMatrix (V : Lang) (x : Word) (m : Nat) : BoolMatrix (2 ^ m) :=
  fun y z => V (pairWord (pairWord x (wordOfFin m y)) (wordOfFin m z))

/-- Exact zero-sum Boolean matrix-game characterization of `InSym2P`:
`L ∈ InSym2P` iff there is a `PolyExpr` `m` and `InP` verifier `V` whose `2^{m(|x|)} × 2^{m(|x|)}`
matrix `gameMatrix V x (m.eval x.length)` has an all-`1` row on YES instances and an all-`0`
column on NO instances (hence satisfies `Sym2GamePromise` everywhere). -/
theorem inSym2P_iff_matrixGame (L : Lang) :
    InSym2P L ↔
      ∃ (m : PolyExpr) (V : Lang), InP V ∧
        ∀ x : Word,
          let M := gameMatrix V x (m.eval x.length)
          Sym2GamePromise M ∧ (L x = true ↔ HasAllOneRow M) ∧ (L x = false ↔ HasAllZeroCol M) := by
  constructor
  · rintro ⟨m, V, hV, hspec⟩
    refine ⟨m, V, hV, fun x => ?_⟩
    dsimp only
    have hY : L x = true → HasAllOneRow (gameMatrix V x (m.eval x.length)) := by
      intro hLx
      rcases (hspec x).1 hLx with ⟨y, hylen, hy⟩
      refine ⟨finOfWord (m.eval x.length) y hylen, fun z => ?_⟩
      simpa [gameMatrix, wordOfFin_finOfWord] using hy (wordOfFin _ z) (wordOfFin_length _ z)
    have hN : L x = false → HasAllZeroCol (gameMatrix V x (m.eval x.length)) := by
      intro hLx
      rcases (hspec x).2 hLx with ⟨z, hzlen, hz⟩
      refine ⟨finOfWord (m.eval x.length) z hzlen, fun y => ?_⟩
      simpa [gameMatrix, wordOfFin_finOfWord] using hz (wordOfFin _ y) (wordOfFin_length _ y)
    have hprom : Sym2GamePromise (gameMatrix V x (m.eval x.length)) := by
      cases hLx : L x with
      | true => exact Or.inl (hY hLx)
      | false => exact Or.inr (hN hLx)
    refine ⟨hprom, ⟨hY, fun h1 => ?_⟩, ⟨hN, fun h0 => ?_⟩⟩
    · cases hLx : L x with
      | true => rfl
      | false => exact absurd ⟨h1, hN hLx⟩ (not_allOneRow_and_allZeroCol _)
    · cases hLx : L x with
      | false => rfl
      | true => exact absurd ⟨hY hLx, h0⟩ (not_allOneRow_and_allZeroCol _)
  · rintro ⟨m, V, hV, hspec⟩
    refine ⟨m, V, hV, fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
    · rcases (hspec x).2.1.mp hLx with ⟨y, hy⟩
      refine ⟨wordOfFin _ y, wordOfFin_length _ y, fun z hz => ?_⟩
      have h := hy (finOfWord _ z hz)
      simpa [gameMatrix, wordOfFin_finOfWord] using h
    · rcases (hspec x).2.2.mp hLx with ⟨z, hz⟩
      refine ⟨wordOfFin _ z, wordOfFin_length _ z, fun y hy => ?_⟩
      have h := hz (finOfWord _ y hy)
      simpa [gameMatrix, wordOfFin_finOfWord] using h

/-- Exact complement symmetry of symmetric alternation: `co-S_2^P = S_2^P`. -/
theorem inSym2P_compl {L : Lang} (hL : InSym2P L) : InSym2P (fun x => !L x) := by
  rcases hL with ⟨m, V, hV, hspec⟩
  let V' : Lang := fun p =>
    let xy := fstWord p
    let z := sndWord p
    !V (pairWord (pairWord (fstWord xy) z) (sndWord xy))
  have hV' : InP V' := by
    have hxy := core_fst
    have hz := core_snd
    have hx := core_fst_of hxy
    have hy := core_snd_of hxy
    exact core_notBool (inP_comp hV (core_pair (core_pair hx hz) hy))
  refine ⟨m, V', hV', fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
  · have hF : L x = false := by cases h : L x <;> simp_all
    rcases (hspec x).2 hF with ⟨z, hzlen, hz⟩
    refine ⟨z, hzlen, fun y hylen => ?_⟩
    simp only [V', fstWord_pairWord, sndWord_pairWord, hz y hylen, Bool.not_false]
  · have hT : L x = true := by cases h : L x <;> simp_all
    rcases (hspec x).1 hT with ⟨y, hylen, hy⟩
    refine ⟨y, hylen, fun z hzlen => ?_⟩
    simp only [V', fstWord_pairWord, sndWord_pairWord, hy z hzlen, Bool.not_true]

/-- Exact bi-implication `InSym2P (fun x => !L x) ↔ InSym2P L`. -/
theorem inSym2P_compl_iff (L : Lang) : InSym2P (fun x => !L x) ↔ InSym2P L :=
  ⟨fun h => by
    have h' := inSym2P_compl h
    simpa [Bool.not_not] using h', inSym2P_compl⟩

/-- `InP ⊆ InNP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L :=
  ⟨.const 0, fun p => L (fstWord p), inP_comp hL core_fst, fun x =>
    ⟨fun h => ⟨[], rfl, by simpa [fstWord_pairWord] using h⟩,
     fun ⟨_, _, h⟩ => by simpa [fstWord_pairWord] using h⟩⟩

/-- `InP ⊆ InCoNP`. -/
theorem inP_subset_inCoNP {L : Lang} (hL : InP L) : InCoNP L :=
  inP_subset_inNP (inP_compl hL)

/-- `InP ⊆ InBPP`. -/
theorem inP_subset_inBPP {L : Lang} (hL : InP L) : InBPP L := by
  refine ⟨.const 0, fun p => L (fstWord p), inP_comp hL core_fst, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [acceptFrac_independent_of_coin (b := true) (fun c _ => by simp [fstWord_pairWord, h])]
    norm_num
  · rw [acceptFrac_independent_of_coin (b := false) (fun c _ => by simp [fstWord_pairWord, h])]
    norm_num

/-- `InBPP ⊆ InMA`. -/
theorem inBPP_subset_inMA {L : Lang} (hL : InBPP L) : InMA L := by
  rcases hL with ⟨r, V, hV, hspec⟩
  let V' : Lang := fun p => V (pairWord (fstWord (fstWord p)) (sndWord p))
  have hV' : InP V' := inP_comp hV (core_pair (core_fst_of core_fst) core_snd)
  refine ⟨.const 0, r, V', hV', fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine ⟨[], rfl, ?_⟩
    simpa [V', fstWord_pairWord, sndWord_pairWord] using (hspec x).1 h
  · intro y _
    simpa [V', fstWord_pairWord, sndWord_pairWord] using (hspec x).2 h

/-- `InNP ⊆ InMA`. -/
theorem inNP_subset_inMA {L : Lang} (hL : InNP L) : InMA L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  let V' : Lang := fun p => V (fstWord p)
  have hV' : InP V' := inP_comp hV core_fst
  refine ⟨m, .const 0, V', hV', fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases (hspec x).mp h with ⟨y, hylen, hy⟩
    refine ⟨y, hylen, ?_⟩
    rw [acceptFrac_independent_of_coin (b := true) (fun c _ => by simp [V', fstWord_pairWord, hy])]
    norm_num
  · intro y hylen
    have hf : V (pairWord x y) = false := by
      cases hv : V (pairWord x y) with
      | false => rfl
      | true =>
          have ht := (hspec x).mpr ⟨y, hylen, hv⟩
          rw [h] at ht; cases ht
    rw [acceptFrac_independent_of_coin (b := false) (fun c _ => by simp [V', fstWord_pairWord, hf])]
    norm_num

/-- `InNP ⊆ InSym2P`. -/
theorem inNP_subset_inSym2P {L : Lang} (hL : InNP L) : InSym2P L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  refine ⟨m, fun p => V (fstWord p), inP_comp hV core_fst, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases (hspec x).mp h with ⟨y, hylen, hy⟩
    exact ⟨y, hylen, fun _ _ => by simp [fstWord_pairWord, hy]⟩
  · refine ⟨List.replicate (m.eval x.length) false, by simp, fun y hylen => ?_⟩
    simp only [fstWord_pairWord]
    cases hv : V (pairWord x y) with
    | false => rfl
    | true =>
        have ht := (hspec x).mpr ⟨y, hylen, hv⟩
        rw [h] at ht; cases ht

/-- `InCoNP ⊆ InSym2P`. -/
theorem inCoNP_subset_inSym2P {L : Lang} (hL : InCoNP L) : InSym2P L :=
  (inSym2P_compl_iff L).mp (inNP_subset_inSym2P hL)

/-! ### Russell–Sundaram Inclusion `MA ⊆ S_2^P` via `maj27` & `2k`-Shift XOR-Majority -/

/-- Probability that `k` or more of `2 * k` independent trials succeed is at most `4^k * δ^k`
when each trial has probability `≤ δ`. -/
private theorem prob_at_least_half_of_2k_trials {Q : Word → Bool} {r : Nat} {δ : ℚ}
    (hδ0 : 0 ≤ δ) (hQ : acceptFrac (fun _ c => Q c) [] r ≤ δ) (k : Nat) :
    acceptFrac (fun _ c =>
      decide (k ≤ (Finset.univ.filter fun j : Fin (2 * k) =>
        Q ((c.drop (j.val * r)).take r) = true).card)) [] (2 * k * r) ≤
      (4 * δ) ^ k := by
  let S_k : Finset (Finset (Fin (2 * k))) :=
    Finset.univ.filter (fun A : Finset (Fin (2 * k)) => A.card = k)
  let evA : S_k → Word → Word → Bool := fun A _ c =>
    decide (∀ j ∈ A.1, Q ((c.drop (j.val * r)).take r) = true)
  have hcover : ∀ c : Word, c.length = 2 * k * r →
      decide (k ≤ (Finset.univ.filter fun j : Fin (2 * k) =>
        Q ((c.drop (j.val * r)).take r) = true).card) = true →
      ∃ A : S_k, evA A [] c = true := by
    intro c _ hge
    simp only [decide_eq_true_eq] at hge
    rcases Finset.exists_subset_card_eq hge with ⟨A, hAsub, hAcard⟩
    refine ⟨⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAcard⟩⟩, ?_⟩
    simp only [evA, decide_eq_true_eq]
    intro j hj
    exact (Finset.mem_filter.mp (hAsub hj)).2
  have hunion := acceptFrac_union_bound evA
    (fun _ c => decide (k ≤ (Finset.univ.filter fun j : Fin (2 * k) =>
      Q ((c.drop (j.val * r)).take r) = true).card)) [] (2 * k * r) hcover
  have hsingle : ∀ (n : Nat) (A : Finset (Fin n)),
      acceptFrac (fun _ c => decide (∀ j ∈ A, Q ((c.drop (j.val * r)).take r) = true)) [] (n * r) =
        (acceptFrac (fun _ c => Q c) [] r) ^ A.card := by
    intro n
    induction n with
    | zero =>
        intro A
        have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
        subst hA
        rw [Finset.card_empty, pow_zero]
        exact acceptFrac_independent_of_coin (b := true) (fun _ _ => by simp)
    | succ n ih =>
        intro A
        have hmul : (n + 1) * r = r + n * r := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hmul]
        let A_tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.succ ∈ A)
        have hsplit :
            acceptFrac (fun _ c => decide (∀ j ∈ A, Q ((c.drop (j.val * r)).take r) = true))
              [] (r + n * r) =
            acceptFrac (fun _ c =>
              (if (0 : Fin (n + 1)) ∈ A then Q (c.take r) else true) &&
              decide (∀ j ∈ A_tail, Q (((c.drop r).drop (j.val * r)).take r) = true))
              [] (r + n * r) := by
          refine acceptFrac_congr fun c _ => ?_
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.and_eq_true, Finset.mem_filter, Finset.mem_univ,
            true_and, A_tail]
          constructor
          · intro hall
            refine ⟨?_, fun j hj => ?_⟩
            · split_ifs with h0
              · simpa using hall 0 h0
              · rfl
            · have h := hall j.succ hj
              simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using h
          · rintro ⟨h0, htail⟩ j hj
            refine Fin.cases ?_ (fun j' => ?_) j hj
            · intro h0A
              simp only [h0A, ↓reduceIte] at h0
              simpa using h0
            · intro hj'A
              have h := htail j' hj'A
              simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using h
        rw [hsplit, acceptFrac_prod_indep
          (fun _ c => if (0 : Fin (n + 1)) ∈ A then Q c else true)
          (fun _ c => decide (∀ j ∈ A_tail, Q ((c.drop (j.val * r)).take r) = true))
          [] r (n * r), ih A_tail]
        have hcard_tail : A.card = (if (0 : Fin (n + 1)) ∈ A then 1 else 0) + A_tail.card := by
          have hbij : A_tail.card = (A.erase (0 : Fin (n + 1))).card := by
            refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
            · intro j hj
              simp only [A_tail, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩
            · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
            · intro x hx
              rcases Finset.mem_erase.mp hx with ⟨hne, hxA⟩
              refine ⟨x.pred hne, ?_, Fin.succ_pred x hne⟩
              simp [A_tail, hxA]
          rw [hbij]
          by_cases h0 : (0 : Fin (n + 1)) ∈ A
          · simp only [h0, ↓reduceIte]
            have := Finset.card_erase_add_one h0
            omega
          · simp only [h0, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem h0]
        by_cases h0 : (0 : Fin (n + 1)) ∈ A
        · simp only [h0, ↓reduceIte] at hcard_tail ⊢
          rw [hcard_tail, pow_add, pow_one]
        · simp only [h0, ↓reduceIte, zero_add] at hcard_tail ⊢
          have h1 : acceptFrac (fun _ _ => true) [] r = 1 :=
            acceptFrac_independent_of_coin (b := true) (fun _ _ => rfl)
          rw [h1, one_mul, hcard_tail]
  have hterm_le : ∀ A : S_k, acceptFrac (evA A) [] (2 * k * r) ≤ δ ^ k := by
    intro A
    have hAcard : A.1.card = k := (Finset.mem_filter.mp A.2).2
    rw [hsingle (2 * k) A.1, hAcard]
    exact pow_le_pow_left₀ (acceptFrac_nonneg _ _ _) hQ k
  have hcard_le : (S_k.card : ℚ) ≤ (4 : ℚ) ^ k := by
    have hsub : S_k.card ≤ (Finset.univ : Finset (Finset (Fin (2 * k)))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have h2k : (Finset.univ : Finset (Finset (Fin (2 * k)))).card = 4 ^ k := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, pow_mul]
      rfl
    have : S_k.card ≤ 4 ^ k := le_trans hsub (le_of_eq h2k)
    exact_mod_cast this
  calc
    acceptFrac (fun _ c => decide (k ≤ (Finset.univ.filter fun j : Fin (2 * k) =>
        Q ((c.drop (j.val * r)).take r) = true).card)) [] (2 * k * r)
        ≤ ∑ A : S_k, acceptFrac (evA A) [] (2 * k * r) := hunion
    _ ≤ ∑ _A : S_k, δ ^ k := Finset.sum_le_sum fun A _ => hterm_le A
    _ = (S_k.card : ℚ) * δ ^ k := by simp
    _ ≤ (4 : ℚ) ^ k * δ ^ k := mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hδ0 k)
    _ = (4 * δ) ^ k := (mul_pow 4 δ k).symm

/-- `CorePolyTimeFn` compilation of `maj3Pred` for any `CorePolyTimeFn` predicate `V` and coin
length `r : PolyExpr`. -/
private theorem core_maj3Pred {V : Lang} (hV : InP V) (r : PolyExpr) :
    InP (fun p => maj3Pred (fun u c => V (pairWord u c)) (r.eval (fstWord (fstWord p)).length)
      (fstWord p) (sndWord p)) := by
  have hxy := core_fst
  have hc := core_snd
  have hx := core_fst_of hxy
  have hr := core_comp (core_polyExpr_unary r) hx
  have h2r := core_unaryAdd hr hr
  have hc1 := core_takeUnaryW hr hc
  have hc2 := core_takeUnaryW hr (core_dropUnaryW hr hc)
  have hc3 := core_dropUnaryW h2r hc
  have hv1 := inP_comp hV (core_pair hxy hc1)
  have hv2 := inP_comp hV (core_pair hxy hc2)
  have hv3 := inP_comp hV (core_pair hxy hc3)
  exact (core_orBool (core_orBool (core_andBool hv1 hv2) (core_andBool hv1 hv3))
    (core_andBool hv2 hv3)).of_eq fun p => by
      simp only [maj3Pred, maj3, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length]
      congr 1
      have h2 : r.eval (fstWord (fstWord p)).length + r.eval (fstWord (fstWord p)).length =
          2 * r.eval (fstWord (fstWord p)).length := by omega
      rw [h2]

/-- `CorePolyTimeFn` compilation of `maj27Pred` for `MA` verifiers. -/
private theorem core_maj27Pred {V : Lang} (hV : InP V) (r : PolyExpr) :
    InP (fun p =>
      maj27Pred (fun u c => V (pairWord u c)) (r.eval (fstWord (fstWord p)).length)
        (fstWord p) (sndWord p)) := by
  have h1 := core_maj3Pred hV r
  have h2 := core_maj3Pred h1 (.mul (.const 3) r)
  have h3 := core_maj3Pred h2 (.mul (.const 9) r)
  exact h3.of_eq fun p => by
    simp only [maj27Pred, maj3Pred, PolyExpr.eval, fstWord_pairWord, sndWord_pairWord]

/-- Cardinality of a `Fin n` filter depends only on `n` and the underlying `Nat → Bool` predicate. -/
private theorem card_filter_fin_eq {n₁ n₂ : Nat} (h : n₁ = n₂) (p : Nat → Bool) :
    (Finset.univ.filter fun t : Fin n₁ => p t.val = true).card =
      (Finset.univ.filter fun t : Fin n₂ => p t.val = true).card := by
  subst h; rfl

/-- Amplified `MA` (`≥ 7/8` vs `≤ 1/8`) embeds into `InSym2P` via `2k`-shift XOR-majority. -/
private theorem inMA_amp_subset_inSym2P {L : Lang} (m r : PolyExpr) (V : Lang) (hV : InP V)
    (hspec : ∀ x : Word,
      (L x = true →
        ∃ y : Word, y.length = m.eval x.length ∧
          (7 : ℚ) / 8 ≤ acceptFrac (fun _ c => V (pairWord (pairWord x y) c)) [] (r.eval x.length)) ∧
      (L x = false →
        ∀ y : Word, y.length = m.eval x.length →
          acceptFrac (fun _ c => V (pairWord (pairWord x y) c)) [] (r.eval x.length) ≤ (1 : ℚ) / 8)) :
    InSym2P L := by
  -- Set `k = m + r + 1`, `k2 = 2 * k ≥ 2`, witness length `witP = m + k2 * r`.
  let kP : PolyExpr := .add (.add m r) (.const 1)
  let k2P : PolyExpr := .mul (.const 2) kP
  let k2SqP : PolyExpr := .mul k2P k2P
  let threshP : PolyExpr := .mul k2P kP
  let witP : PolyExpr := .add m (.mul k2P r)
  have hk2_pos : ∀ n : Nat, 0 < k2P.eval n := fun n => by
    simp only [k2P, kP, PolyExpr.eval]; omega
  -- Verifier counts `{t : Fin (k2 * k2) | V(x, y, s_{t / k2} ⊕ z_{t % k2}) = true} ≥ k2 * k`.
  let cellHit : Word → Word → Bool := fun tU p =>
    let x := fstWord (fstWord p)
    let yArg := sndWord (fstWord p)
    let zArg := sndWord p
    let mN := m.eval x.length
    let rN := r.eval x.length
    let k2N := k2P.eval x.length
    let y := yArg.take mN
    let sVec := yArg.drop mN
    let zVec := zArg.take (k2N * rN)
    let i := tU.length / k2N
    let j := tU.length % k2N
    let si := (sVec.drop (i * rN)).take rN
    let zj := (zVec.drop (j * rN)).take rN
    V (pairWord (pairWord x y) (xorWords si zj))
  let V_S2 : Lang := fun p =>
    let x := fstWord (fstWord p)
    let kN := kP.eval x.length
    let k2N := k2P.eval x.length
    decide (k2N * kN ≤ (Finset.univ.filter fun t : Fin (k2N * k2N) =>
      cellHit (unaryWord t.val) p = true).card)
  have hcellHit : CorePolyTimeFn (fun q => [cellHit (fstWord q) (sndWord q)]) := by
    have htU := core_fst
    have hp := core_snd
    have hx := core_fst_of (core_fst_of hp)
    have hyArg := core_snd_of (core_fst_of hp)
    have hzArg := core_snd_of hp
    have hmU := core_comp (core_polyExpr_unary m) hx
    have hrU := core_comp (core_polyExpr_unary r) hx
    have hk2U := core_comp (core_polyExpr_unary k2P) hx
    have hy := core_takeUnaryW hmU hyArg
    have hsVec := core_dropUnaryW hmU hyArg
    have hzVec := core_takeUnaryW (core_unaryMul hk2U hrU) hzArg
    have hdm := core_unaryDivMod htU hk2U (fun q => by
      rw [unaryWord_length]; exact hk2_pos _)
    have hiU := core_fst_of hdm
    have hjU := core_snd_of hdm
    have hsi := core_sliceChunk hsVec (core_unaryMul hiU hrU) hrU
    have hzj := core_sliceChunk hzVec (core_unaryMul hjU hrU) hrU
    exact (inP_comp hV (core_pair (core_pair hx hy) (core_xorWords hsi hzj))).of_eq fun q => by
      simp only [cellHit, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length,
        fstWord_pairWord, sndWord_pairWord]
  have hV_S2 : InP V_S2 := by
    have hx := core_fst_of core_fst
    have hbound := core_comp (core_polyExpr_unary k2SqP) hx
    have hthr := core_comp (core_polyExpr_unary threshP) hx
    have hcnt := core_countLoop hbound hcellHit
    exact (core_unaryLeW hthr hcnt).of_eq fun p => by
      simp only [V_S2, k2SqP, threshP, PolyExpr.eval, unaryLeW_eq, unaryWord_length]
      congr 1; congr 1; congr 1
      exact card_filter_fin_eq (unaryWord_length _) (fun t => cellHit (unaryWord t) p)
  -- Helper bijection between `Fin (k2 * k2)` and `Fin k2 × Fin k2` via `div`/`mod`.
  have hcard_sum : ∀ (k2 : Nat) (f : Nat → Nat → Bool), 0 < k2 →
      (Finset.univ.filter fun t : Fin (k2 * k2) => f (t.val / k2) (t.val % k2) = true).card =
        ∑ i : Fin k2, (Finset.univ.filter fun j : Fin k2 => f i.val j.val = true).card := by
    intro k2 f hk2
    have hbij :
        (Finset.univ.filter fun t : Fin (k2 * k2) => f (t.val / k2) (t.val % k2) = true).card =
        (Finset.univ.filter fun p : Fin k2 × Fin k2 => f p.1.val p.2.val = true).card := by
      refine Finset.card_bij
        (fun t _ => (⟨t.val / k2, Nat.div_lt_of_lt_mul t.isLt⟩, ⟨t.val % k2, Nat.mod_lt _ hk2⟩))
        ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht
      · intro t₁ _ t₂ _ h
        have h1 : t₁.val / k2 = t₂.val / k2 := congrArg (fun p => p.1.val) h
        have h2 : t₁.val % k2 = t₂.val % k2 := congrArg (fun p => p.2.val) h
        apply Fin.ext
        have e1 := Nat.div_add_mod t₁.val k2
        have e2 := Nat.div_add_mod t₂.val k2
        rw [← e1, ← e2, h1, h2]
      · intro p hp
        have hlt : p.1.val * k2 + p.2.val < k2 * k2 := by
          calc
            p.1.val * k2 + p.2.val < p.1.val * k2 + k2 := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * k2 := by ring
            _ ≤ k2 * k2 := Nat.mul_le_mul_right k2 p.1.isLt
        refine ⟨⟨p.1.val * k2 + p.2.val, hlt⟩, ?_, ?_⟩
        · have hdiv : (p.1.val * k2 + p.2.val) / k2 = p.1.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hk2, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
          have hmod : (p.1.val * k2 + p.2.val) % k2 = p.2.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [hdiv, hmod]; exact hp
        · have hdiv : (p.1.val * k2 + p.2.val) / k2 = p.1.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hk2, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
          have hmod : (p.1.val * k2 + p.2.val) % k2 = p.2.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
          ext <;> simp [hdiv, hmod]
    rw [hbij, ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    congr 1; funext i; rw [Finset.card_filter]
  -- Now prove both `S_2^P` directions using the probabilistic method!
  refine ⟨witP, V_S2, hV_S2, fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
  · -- YES case: `∃ y*` with error `≤ 1/8`; pick `2k` shifts `s_1..s_{2k}` hitting every `z` at least `k` times!
    rcases (hspec x).1 hLx with ⟨y, hylen, hy_ge⟩
    set mN := m.eval x.length
    set rN := r.eval x.length
    set kN := kP.eval x.length
    set k2N := k2P.eval x.length
    have hfail_le : acceptFrac (fun _ c => !V (pairWord (pairWord x y) c)) [] rN ≤ (1 : ℚ) / 8 := by
      have h1 := acceptFrac_not (fun _ c => V (pairWord (pairWord x y) c)) [] rN
      linarith
    -- Bad event for a single `z ∈ Fin (2^rN)`: `kN + 1` or more misses among the `2*kN` shifts
    -- (so `≥ kN` misses has probability `≤ (1/2)^kN`, and union over `2^rN` values of `z` is `< 1`!).
    let badZ : Fin (2 ^ rN) → Word → Word → Bool := fun zIdx _ sVec =>
      decide (kN ≤ (Finset.univ.filter fun i : Fin (2 * kN) =>
        (!V (pairWord (pairWord x y) (xorWords ((sVec.drop (i.val * rN)).take rN)
          (wordOfFin rN zIdx)))) = true).card)
    let badAny : Word → Word → Bool := fun _ sVec =>
      decide (∃ zIdx : Fin (2 ^ rN), badZ zIdx [] sVec = true)
    have hbad_z : ∀ zIdx : Fin (2 ^ rN), acceptFrac (badZ zIdx) [] (2 * kN * rN) ≤ ((1 : ℚ) / 2) ^ kN := by
      intro zIdx
      have hQ : acceptFrac (fun _ c =>
          !V (pairWord (pairWord x y) (xorWords c (wordOfFin rN zIdx)))) [] rN ≤ (1 : ℚ) / 8 := by
        rw [acceptFrac_xor_invariant (fun _ c => !V (pairWord (pairWord x y) c)) [] rN
          (wordOfFin rN zIdx) (wordOfFin_length rN zIdx)]
        exact hfail_le
      have hprob := prob_at_least_half_of_2k_trials (by norm_num : (0 : ℚ) ≤ 1 / 8) hQ kN
      have h4 : (4 * ((1 : ℚ) / 8)) ^ kN = ((1 : ℚ) / 2) ^ kN := by norm_num
      rw [h4] at hprob
      exact hprob
    have hunion : acceptFrac badAny [] (2 * kN * rN) < 1 := by
      have hu := acceptFrac_union_bound badZ badAny [] (2 * kN * rN) fun sVec _ h => by
        simpa [badAny, decide_eq_true_eq] using h
      have hsum : (∑ zIdx : Fin (2 ^ rN), acceptFrac (badZ zIdx) [] (2 * kN * rN)) ≤
          ((2 ^ rN : Nat) : ℚ) * ((1 : ℚ) / 2) ^ kN := by
        calc
          _ ≤ ∑ _zIdx : Fin (2 ^ rN), ((1 : ℚ) / 2) ^ kN :=
            Finset.sum_le_sum fun zIdx _ => hbad_z zIdx
          _ = ((2 ^ rN : Nat) : ℚ) * ((1 : ℚ) / 2) ^ kN := by simp
      have hlt : ((2 ^ rN : Nat) : ℚ) * ((1 : ℚ) / 2) ^ kN < 1 := by
        have hkgt : rN < kN := by simp only [kN, kP, PolyExpr.eval, rN]; omega
        have hpow_lt : (2 ^ rN : Nat) < 2 ^ kN := Nat.pow_lt_pow_right (by omega) hkgt
        have hpow_ltq : ((2 ^ rN : Nat) : ℚ) < ((2 ^ kN : Nat) : ℚ) := by exact_mod_cast hpow_lt
        have h2pos := two_pow_rat_pos kN
        have hhalf : ((1 : ℚ) / 2) ^ kN = 1 / ((2 ^ kN : Nat) : ℚ) := by
          rw [one_div, inv_pow, one_div]; push_cast; rfl
        rw [hhalf, mul_one_div, div_lt_one h2pos]
        exact hpow_ltq
      linarith
    rcases exists_false_of_acceptFrac_lt_one hunion with ⟨sVec, hsLen, hsGood⟩
    have hallZ : ∀ zIdx : Fin (2 ^ rN),
        (Finset.univ.filter fun i : Fin k2N =>
          V (pairWord (pairWord x y) (xorWords ((sVec.drop (i.val * rN)).take rN)
            (wordOfFin rN zIdx))) = true).card ≥ kN := by
      intro zIdx
      have hnot : badZ zIdx [] sVec = false := by
        cases h : badZ zIdx [] sVec with
        | false => rfl
        | true =>
            have ht : badAny [] sVec = true := by
              simp only [badAny, decide_eq_true_eq]; exact ⟨zIdx, h⟩
            rw [hsGood] at ht; cases ht
      have hlt : (Finset.univ.filter fun i : Fin (2 * kN) =>
          (!V (pairWord (pairWord x y) (xorWords ((sVec.drop (i.val * rN)).take rN)
            (wordOfFin rN zIdx)))) = true).card < kN := by
        simp only [badZ, decide_eq_false_iff_not, not_le] at hnot
        exact hnot
      have htot :
          (Finset.univ.filter fun i : Fin (2 * kN) =>
            V (pairWord (pairWord x y)
              (xorWords ((sVec.drop (i.val * rN)).take rN) (wordOfFin rN zIdx))) = true).card +
          (Finset.univ.filter fun i : Fin (2 * kN) =>
            (!V (pairWord (pairWord x y)
              (xorWords ((sVec.drop (i.val * rN)).take rN) (wordOfFin rN zIdx)))) = true).card =
          2 * kN := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ i : Fin (2 * kN),
            (if V (pairWord (pairWord x y)
              (xorWords ((sVec.drop (i.val * rN)).take rN) (wordOfFin rN zIdx))) = true then 1 else 0) +
            (if (!V (pairWord (pairWord x y)
              (xorWords ((sVec.drop (i.val * rN)).take rN) (wordOfFin rN zIdx)))) = true then 1 else 0) =
            1 := fun i => by
          cases V (pairWord (pairWord x y)
            (xorWords ((sVec.drop (i.val * rN)).take rN) (wordOfFin rN zIdx))) <;> rfl
        rw [Finset.sum_congr rfl fun i _ => h1 i]
        simp
      have hge2 : kN ≤ (Finset.univ.filter fun i : Fin (2 * kN) =>
          V (pairWord (pairWord x y)
            (xorWords ((sVec.drop (i.val * rN)).take rN) (wordOfFin rN zIdx))) = true).card := by
        omega
      have hk2_eq : k2N = 2 * kN := by simp [k2N, k2P, kN, PolyExpr.eval]
      rw [card_filter_fin_eq hk2_eq
        (fun i => V (pairWord (pairWord x y) (xorWords ((sVec.drop (i * rN)).take rN)
          (wordOfFin rN zIdx))))]
      exact hge2
    refine ⟨y ++ sVec, ?_, fun zArg hzLen => ?_⟩
    · simp only [List.length_append, hylen, hsLen, witP, k2P, PolyExpr.eval, mN, rN, kN]
    · dsimp only [V_S2]
      rw [fstWord_pairWord, fstWord_pairWord, decide_eq_true_eq]
      have hy_tk : (y ++ sVec).take mN = y := by rw [List.take_left' hylen]
      have hs_dr : (y ++ sVec).drop mN = sVec := by rw [List.drop_left' hylen]
      have hcell : ∀ t : Fin (k2N * k2N),
          cellHit (unaryWord t.val) (pairWord (pairWord x (y ++ sVec)) zArg) =
          V (pairWord (pairWord x y)
            (xorWords ((sVec.drop ((t.val / k2N) * rN)).take rN)
              (((zArg.take (k2N * rN)).drop ((t.val % k2N) * rN)).take rN))) := fun t => by
        dsimp only [cellHit]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          unaryWord_length]
        change V (pairWord (pairWord x ((y ++ sVec).take mN))
            (xorWords ((((y ++ sVec).drop mN).drop ((t.val / k2N) * rN)).take rN)
              (((zArg.take (k2N * rN)).drop ((t.val % k2N) * rN)).take rN))) = _
        rw [hy_tk, hs_dr]
      have hcardEq : (Finset.univ.filter fun t : Fin (k2N * k2N) =>
          cellHit (unaryWord t.val) (pairWord (pairWord x (y ++ sVec)) zArg) = true).card =
          ∑ i : Fin k2N, (Finset.univ.filter fun j : Fin k2N =>
            V (pairWord (pairWord x y)
              (xorWords ((sVec.drop (i.val * rN)).take rN)
                (((zArg.take (k2N * rN)).drop (j.val * rN)).take rN))) = true).card := by
        have h1 : (Finset.univ.filter fun t : Fin (k2N * k2N) =>
            cellHit (unaryWord t.val) (pairWord (pairWord x (y ++ sVec)) zArg) = true) =
            (Finset.univ.filter fun t : Fin (k2N * k2N) =>
              V (pairWord (pairWord x y)
                (xorWords ((sVec.drop ((t.val / k2N) * rN)).take rN)
                  (((zArg.take (k2N * rN)).drop ((t.val % k2N) * rN)).take rN))) = true) :=
          Finset.filter_congr fun t _ => by rw [hcell t]
        rw [h1]
        exact hcard_sum k2N (fun i j =>
          V (pairWord (pairWord x y)
            (xorWords ((sVec.drop (i * rN)).take rN)
              (((zArg.take (k2N * rN)).drop (j * rN)).take rN)))) (hk2_pos x.length)
      rw [hcardEq]
      -- Swap order of summation `∑ i ∑ j = ∑ j ∑ i`!
      have hswap :
          (∑ i : Fin k2N, (Finset.univ.filter fun j : Fin k2N =>
            V (pairWord (pairWord x y)
              (xorWords ((sVec.drop (i.val * rN)).take rN)
                (((zArg.take (k2N * rN)).drop (j.val * rN)).take rN))) = true).card) =
          ∑ j : Fin k2N, (Finset.univ.filter fun i : Fin k2N =>
            V (pairWord (pairWord x y)
              (xorWords ((sVec.drop (i.val * rN)).take rN)
                (((zArg.take (k2N * rN)).drop (j.val * rN)).take rN))) = true).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hle_j : ∀ j : Fin k2N, kN ≤ (Finset.univ.filter fun i : Fin k2N =>
          V (pairWord (pairWord x y)
            (xorWords ((sVec.drop (i.val * rN)).take rN)
              (((zArg.take (k2N * rN)).drop (j.val * rN)).take rN))) = true).card := by
        intro j
        have hzj_len : (((zArg.take (k2N * rN)).drop (j.val * rN)).take rN).length = rN := by
          have hz_ge : k2N * rN ≤ zArg.length := by
            rw [hzLen]; simp only [witP, PolyExpr.eval, rN, k2N]; omega
          have hj_le : j.val * rN + rN ≤ k2N * rN := by
            calc
              j.val * rN + rN = (j.val + 1) * rN := by ring
              _ ≤ k2N * rN := Nat.mul_le_mul_right rN j.isLt
          simp only [List.length_take, List.length_drop]
          omega
        let zIdx := finOfWord rN (((zArg.take (k2N * rN)).drop (j.val * rN)).take rN) hzj_len
        have hwf : wordOfFin rN zIdx = ((zArg.take (k2N * rN)).drop (j.val * rN)).take rN :=
          wordOfFin_finOfWord rN _ hzj_len
        have h := hallZ zIdx
        rw [hwf] at h
        exact h
      calc
        k2N * kN = ∑ _j : Fin k2N, kN := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hle_j j
  · -- NO case: `∀ y`, error `≤ 1/8`; pick `2k` shifts `z_1..z_{2k}` beating every `(y, s)`!
    set mN := m.eval x.length
    set rN := r.eval x.length
    set kN := kP.eval x.length
    set k2N := k2P.eval x.length
    let badYS : Fin (2 ^ mN) × Fin (2 ^ rN) → Word → Word → Bool := fun p _ zVec =>
      decide (kN ≤ (Finset.univ.filter fun j : Fin (2 * kN) =>
        V (pairWord (pairWord x (wordOfFin mN p.1))
          (xorWords (wordOfFin rN p.2) ((zVec.drop (j.val * rN)).take rN))) = true).card)
    let badAny : Word → Word → Bool := fun _ zVec =>
      decide (∃ p : Fin (2 ^ mN) × Fin (2 ^ rN), badYS p [] zVec = true)
    have hbad_ys : ∀ p : Fin (2 ^ mN) × Fin (2 ^ rN),
        acceptFrac (badYS p) [] (2 * kN * rN) ≤ ((1 : ℚ) / 2) ^ kN := by
      intro p
      have hQ : acceptFrac (fun _ c =>
          V (pairWord (pairWord x (wordOfFin mN p.1))
            (xorWords (wordOfFin rN p.2) c))) [] rN ≤ (1 : ℚ) / 8 := by
        have hcomm : acceptFrac (fun _ c =>
            V (pairWord (pairWord x (wordOfFin mN p.1)) (xorWords (wordOfFin rN p.2) c))) [] rN =
          acceptFrac (fun _ c =>
            V (pairWord (pairWord x (wordOfFin mN p.1)) (xorWords c (wordOfFin rN p.2)))) [] rN :=
          acceptFrac_congr fun c _ => by rw [xorWords_comm]
        rw [hcomm, acceptFrac_xor_invariant
          (fun _ c => V (pairWord (pairWord x (wordOfFin mN p.1)) c)) [] rN
          (wordOfFin rN p.2) (wordOfFin_length rN p.2)]
        exact (hspec x).2 hLx (wordOfFin mN p.1) (wordOfFin_length mN p.1)
      have hprob := prob_at_least_half_of_2k_trials (by norm_num : (0 : ℚ) ≤ 1 / 8) hQ kN
      have h4 : (4 * ((1 : ℚ) / 8)) ^ kN = ((1 : ℚ) / 2) ^ kN := by norm_num
      rw [h4] at hprob
      exact hprob
    have hunion : acceptFrac badAny [] (2 * kN * rN) < 1 := by
      have hu := acceptFrac_union_bound badYS badAny [] (2 * kN * rN) fun zVec _ h => by
        simpa [badAny, decide_eq_true_eq] using h
      have hsum : (∑ p : Fin (2 ^ mN) × Fin (2 ^ rN), acceptFrac (badYS p) [] (2 * kN * rN)) ≤
          ((2 ^ (mN + rN) : Nat) : ℚ) * ((1 : ℚ) / 2) ^ kN := by
        calc
          _ ≤ ∑ _p : Fin (2 ^ mN) × Fin (2 ^ rN), ((1 : ℚ) / 2) ^ kN :=
            Finset.sum_le_sum fun p _ => hbad_ys p
          _ = ((Fintype.card (Fin (2 ^ mN) × Fin (2 ^ rN)) : Nat) : ℚ) * ((1 : ℚ) / 2) ^ kN := by
            simp
          _ = ((2 ^ (mN + rN) : Nat) : ℚ) * ((1 : ℚ) / 2) ^ kN := by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.pow_add]
      have hlt : ((2 ^ (mN + rN) : Nat) : ℚ) * ((1 : ℚ) / 2) ^ kN < 1 := by
        have hkgt : mN + rN < kN := by simp only [kN, kP, PolyExpr.eval, mN, rN]; omega
        have hpow_lt : (2 ^ (mN + rN) : Nat) < 2 ^ kN := Nat.pow_lt_pow_right (by omega) hkgt
        have hpow_ltq : ((2 ^ (mN + rN) : Nat) : ℚ) < ((2 ^ kN : Nat) : ℚ) := by
          exact_mod_cast hpow_lt
        have h2pos := two_pow_rat_pos kN
        have hhalf : ((1 : ℚ) / 2) ^ kN = 1 / ((2 ^ kN : Nat) : ℚ) := by
          rw [one_div, inv_pow, one_div]; push_cast; rfl
        rw [hhalf, mul_one_div, div_lt_one h2pos]
        exact hpow_ltq
      linarith
    rcases exists_false_of_acceptFrac_lt_one hunion with ⟨zVec, hzVecLen, hzGood⟩
    have hallYS : ∀ (y : Word) (hy : y.length = mN) (s : Word) (hs : s.length = rN),
        (Finset.univ.filter fun j : Fin k2N =>
          V (pairWord (pairWord x y)
            (xorWords s ((zVec.drop (j.val * rN)).take rN))) = true).card < kN := by
      intro y hy s hs
      let p : Fin (2 ^ mN) × Fin (2 ^ rN) := (finOfWord mN y hy, finOfWord rN s hs)
      have hnot : badYS p [] zVec = false := by
        cases h : badYS p [] zVec with
        | false => rfl
        | true =>
            have ht : badAny [] zVec = true := by
              simp only [badAny, decide_eq_true_eq]; exact ⟨p, h⟩
            rw [hzGood] at ht; cases ht
      simp only [badYS, p, wordOfFin_finOfWord, decide_eq_false_iff_not, not_le] at hnot
      have hk2_eq : k2N = 2 * kN := by simp [k2N, k2P, kN, PolyExpr.eval]
      rw [card_filter_fin_eq hk2_eq
        (fun j => V (pairWord (pairWord x y) (xorWords s ((zVec.drop (j * rN)).take rN))))]
      exact hnot
    refine ⟨zVec ++ List.replicate mN false, ?_, fun yArg hyArgLen => ?_⟩
    · simp only [List.length_append, hzVecLen, List.length_replicate, witP, k2P, PolyExpr.eval,
        mN, rN, kN]
      omega
    · dsimp only [V_S2]
      rw [fstWord_pairWord, fstWord_pairWord, decide_eq_false_iff_not, not_le]
      have hz_tk : (zVec ++ List.replicate mN false).take (k2N * rN) = zVec := by
        rw [List.take_left']
        simpa [k2N, k2P, kN, PolyExpr.eval] using hzVecLen
      have hcell : ∀ t : Fin (k2N * k2N),
          cellHit (unaryWord t.val) (pairWord (pairWord x yArg) (zVec ++ List.replicate mN false)) =
          V (pairWord (pairWord x (yArg.take mN))
            (xorWords (((yArg.drop mN).drop ((t.val / k2N) * rN)).take rN)
              ((zVec.drop ((t.val % k2N) * rN)).take rN))) := fun t => by
        dsimp only [cellHit]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          unaryWord_length]
        change V (pairWord (pairWord x (yArg.take mN))
            (xorWords (((yArg.drop mN).drop ((t.val / k2N) * rN)).take rN)
              ((((zVec ++ List.replicate mN false).take (k2N * rN)).drop ((t.val % k2N) * rN)).take rN))) = _
        rw [hz_tk]
      have hcardEq : (Finset.univ.filter fun t : Fin (k2N * k2N) =>
          cellHit (unaryWord t.val)
            (pairWord (pairWord x yArg) (zVec ++ List.replicate mN false)) = true).card =
          ∑ i : Fin k2N, (Finset.univ.filter fun j : Fin k2N =>
            V (pairWord (pairWord x (yArg.take mN))
              (xorWords (((yArg.drop mN).drop (i.val * rN)).take rN)
                ((zVec.drop (j.val * rN)).take rN))) = true).card := by
        have h1 : (Finset.univ.filter fun t : Fin (k2N * k2N) =>
            cellHit (unaryWord t.val)
              (pairWord (pairWord x yArg) (zVec ++ List.replicate mN false)) = true) =
            (Finset.univ.filter fun t : Fin (k2N * k2N) =>
              V (pairWord (pairWord x (yArg.take mN))
                (xorWords (((yArg.drop mN).drop ((t.val / k2N) * rN)).take rN)
                  ((zVec.drop ((t.val % k2N) * rN)).take rN))) = true) :=
          Finset.filter_congr fun t _ => by rw [hcell t]
        rw [h1]
        exact hcard_sum k2N (fun i j =>
          V (pairWord (pairWord x (yArg.take mN))
            (xorWords (((yArg.drop mN).drop (i * rN)).take rN)
              ((zVec.drop (j * rN)).take rN)))) (hk2_pos x.length)
      rw [hcardEq]
      have hy_len : (yArg.take mN).length = mN := by
        rw [List.length_take, hyArgLen]; simp [witP, PolyExpr.eval, mN]
      have hlt_i : ∀ i : Fin k2N,
          (Finset.univ.filter fun j : Fin k2N =>
            V (pairWord (pairWord x (yArg.take mN))
              (xorWords (((yArg.drop mN).drop (i.val * rN)).take rN)
                ((zVec.drop (j.val * rN)).take rN))) = true).card < kN := by
        intro i
        have hsi_len : (((yArg.drop mN).drop (i.val * rN)).take rN).length = rN := by
          have hi_le : i.val * rN + rN ≤ k2N * rN := by
            calc
              i.val * rN + rN = (i.val + 1) * rN := by ring
              _ ≤ k2N * rN := Nat.mul_le_mul_right rN i.isLt
          have hyArgLen' : yArg.length = mN + k2N * rN := by
            simpa only [witP, PolyExpr.eval, mN, rN, k2N] using hyArgLen
          simp only [List.length_take, List.length_drop, hyArgLen']
          omega
        exact hallYS (yArg.take mN) hy_len (((yArg.drop mN).drop (i.val * rN)).take rN) hsi_len
      calc
        (∑ i : Fin k2N, (Finset.univ.filter fun j : Fin k2N =>
            V (pairWord (pairWord x (yArg.take mN))
              (xorWords (((yArg.drop mN).drop (i.val * rN)).take rN)
                ((zVec.drop (j.val * rN)).take rN))) = true).card)
            < ∑ _i : Fin k2N, kN :=
          Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hk2_pos x.length⟩, Finset.mem_univ _⟩
            fun i _ => hlt_i i
        _ = k2N * kN := by simp

/-- **Russell–Sundaram (1998) Inclusion (`MA ⊆ S_2^P`):** Every language in concrete `InMA`
lies in concrete `InSym2P`, proved via `maj27` amplification (`δ ≤ 1/8`) and `2k`-shift
XOR-majority counting in `CorePolyTimeFn`. -/
theorem inMA_subset_inSym2P {L : Lang} (hL : InMA L) : InSym2P L := by
  rcases hL with ⟨m, r₀, V₀, hV₀, hspec₀⟩
  let r : PolyExpr := .mul (.const 27) r₀
  let V : Lang := fun p =>
    maj27Pred (fun u c => V₀ (pairWord u c)) (r₀.eval (fstWord (fstWord p)).length)
      (fstWord p) (sndWord p)
  have hV : InP V := core_maj27Pred hV₀ r₀
  refine inMA_amp_subset_inSym2P m r V hV fun x => ?_
  have hr_eq : r.eval x.length = 27 * r₀.eval x.length := rfl
  have heq_f : ∀ y : Word,
      acceptFrac (fun _ c => V (pairWord (pairWord x y) c)) [] (r.eval x.length) =
      acceptFrac (maj27Pred (fun u c => V₀ (pairWord u c)) (r₀.eval x.length))
        (pairWord x y) (27 * r₀.eval x.length) := by
    intro y
    rw [hr_eq]
    unfold acceptFrac acceptCount
    have hfil :
        (Finset.univ.filter fun i : Fin (2 ^ (27 * r₀.eval x.length)) =>
          V (pairWord (pairWord x y) (wordOfFin (27 * r₀.eval x.length) i)) = true) =
        (Finset.univ.filter fun i : Fin (2 ^ (27 * r₀.eval x.length)) =>
          maj27Pred (fun u c => V₀ (pairWord u c)) (r₀.eval x.length)
            (pairWord x y) (wordOfFin (27 * r₀.eval x.length) i) = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, fstWord_pairWord, sndWord_pairWord]
    rw [hfil]
  constructor
  · intro hLx
    rcases (hspec₀ x).1 hLx with ⟨y, hylen, hy⟩
    refine ⟨y, hylen, ?_⟩
    rw [heq_f y]
    exact acceptFrac_maj27_ge_seven_eighths (R := fun u c => V₀ (pairWord u c)) (x := pairWord x y) hy
  · intro hLx y hylen
    rw [heq_f y]
    exact acceptFrac_maj27_le_eighth (R := fun u c => V₀ (pairWord u c)) (x := pairWord x y)
      ((hspec₀ x).2 hLx y hylen)

/-- `InSym2P ⊆ InSigma2`. -/
theorem inSym2P_subset_inSigma2 {L : Lang} (hL : InSym2P L) : InSigma2 L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  let A : Lang := fun p =>
    let x := fstWord p
    decide (∀ z : Fin (2 ^ m.eval x.length), V (pairWord p (wordOfFin (m.eval x.length) z)) = true)
  have hA_pi1 : InPiK 1 A := by
    refine ⟨.comp m .var, fun q => V (pairWord (fstWord q) ((sndWord q).take (m.eval (fstWord (fstWord q)).length))),
      ?_, fun p => ?_⟩
    · have hp := core_fst
      have hz := core_snd
      have hx := core_fst_of hp
      have hm := core_comp (core_polyExpr_unary m) hx
      exact (inP_comp hV (core_pair hp (core_takeUnaryW hm hz))).of_eq fun q => by
        simp [takeUnaryW_eq, unaryWord_length]
    · simp only [A, decide_eq_true_eq, PolyExpr.eval_comp, PolyExpr.eval]
      constructor
      · intro hall z hzLen
        have hle : m.eval (fstWord p).length ≤ m.eval p.length :=
          m.eval_mono (fstWord_length_le p)
        have htk : (z.take (m.eval (fstWord p).length)).length = m.eval (fstWord p).length := by
          rw [List.length_take, hzLen]; exact Nat.min_eq_left hle
        have h := hall (finOfWord _ (z.take (m.eval (fstWord p).length)) htk)
        simpa [fstWord_pairWord, sndWord_pairWord, wordOfFin_finOfWord] using h
      · intro hall z
        have hle : m.eval (fstWord p).length ≤ m.eval p.length :=
          m.eval_mono (fstWord_length_le p)
        let zPad := wordOfFin (m.eval (fstWord p).length) z ++
          List.replicate (m.eval p.length - m.eval (fstWord p).length) false
        have hpadLen : zPad.length = m.eval p.length := by
          simp only [zPad, List.length_append, wordOfFin_length, List.length_replicate]; omega
        have htk : zPad.take (m.eval (fstWord p).length) = wordOfFin (m.eval (fstWord p).length) z := by
          simp only [zPad]
          rw [List.take_left' (wordOfFin_length _ _)]
        have h := hall zPad hpadLen
        simpa [fstWord_pairWord, sndWord_pairWord, htk] using h
  refine ⟨m, A, hA_pi1, fun x => ?_⟩
  constructor
  · intro hLx
    rcases (hspec x).1 hLx with ⟨y, hylen, hy⟩
    refine ⟨y, hylen, ?_⟩
    dsimp only [A]
    rw [fstWord_pairWord, decide_eq_true_eq]
    intro z
    exact hy (wordOfFin (m.eval x.length) z) (wordOfFin_length (m.eval x.length) z)
  · rintro ⟨y, hylen, hy⟩
    dsimp only [A] at hy
    rw [fstWord_pairWord, decide_eq_true_eq] at hy
    cases hLx : L x with
    | true => rfl
    | false =>
        rcases (hspec x).2 hLx with ⟨z, hzlen, hz⟩
        have h1 := hy (finOfWord (m.eval x.length) z hzlen)
        rw [wordOfFin_finOfWord] at h1
        have h0 := hz y hylen
        rw [h1] at h0; cases h0

/-- Exact duality between `InSigmaK k` and `InPiK k` under complement. -/
theorem inSigmaK_compl_iff_inPiK :
    ∀ (k : Nat) (L : Lang),
      (InSigmaK k (fun x => !L x) ↔ InPiK k L) ∧
      (InPiK k (fun x => !L x) ↔ InSigmaK k L)
  | 0, L => by
      simp only [InSigmaK, InPiK]
      exact ⟨⟨fun h => by simpa [Bool.not_not] using inP_compl h, fun h => inP_compl h⟩,
       ⟨fun h => by simpa [Bool.not_not] using inP_compl h, fun h => inP_compl h⟩⟩
  | k + 1, L => by
      have ih := inSigmaK_compl_iff_inPiK k
      simp only [InSigmaK, InPiK]
      constructor
      · constructor
        · rintro ⟨m, A, hA, hspec⟩
          refine ⟨m, fun q => !A q, (ih A).1.mpr hA, fun x => ?_⟩
          have h := hspec x
          constructor
          · intro hLx y hylen
            cases hAxy : A (pairWord x y) with
            | false => simp [hAxy]
            | true =>
                have ht := h.mpr ⟨y, hylen, hAxy⟩
                simp [hLx] at ht
          · intro hall
            cases hLx : L x with
            | true => rfl
            | false =>
                have hf : (!L x) = true := by simp [hLx]
                rcases h.mp hf with ⟨y, hylen, hy⟩
                have hno := hall y hylen
                simp [hy] at hno
        · rintro ⟨m, A, hA, hspec⟩
          refine ⟨m, fun q => !A q, (ih A).2.mpr hA, fun x => ?_⟩
          have h := hspec x
          constructor
          · intro hnotL
            have hF : L x = false := by cases hLx : L x <;> simp_all
            by_contra hnone
            push Not at hnone
            have hT : L x = true := h.mpr fun y hylen => by
              cases hAxy : A (pairWord x y) with
              | true => rfl
              | false =>
                  have hne := hnone y hylen
                  simp [hAxy] at hne
            rw [hF] at hT; cases hT
          · rintro ⟨y, hylen, hy⟩
            cases hLx : L x with
            | false => rfl
            | true =>
                have ht := h.mp hLx y hylen
                simp [ht] at hy
      · constructor
        · rintro ⟨m, A, hA, hspec⟩
          refine ⟨m, fun q => !A q, (ih A).2.mpr hA, fun x => ?_⟩
          have h := hspec x
          constructor
          · intro hLx
            by_contra hnone
            push Not at hnone
            have hF : (!L x) = true := h.mpr fun y hylen => by
              cases hAxy : A (pairWord x y) with
              | true => rfl
              | false =>
                  have hne := hnone y hylen
                  simp [hAxy] at hne
            simp [hLx] at hF
          · rintro ⟨y, hylen, hy⟩
            cases hLx : L x with
            | true => rfl
            | false =>
                have ht := h.mp (by simp [hLx]) y hylen
                simp [ht] at hy
        · rintro ⟨m, A, hA, hspec⟩
          refine ⟨m, fun q => !A q, (ih A).1.mpr hA, fun x => ?_⟩
          have h := hspec x
          constructor
          · intro hnotL y hylen
            have hF : L x = false := by cases hLx : L x <;> simp_all
            cases hAxy : A (pairWord x y) with
            | false => simp [hAxy]
            | true =>
                have ht := h.mpr ⟨y, hylen, hAxy⟩
                rw [hF] at ht; cases ht
          · intro hall
            cases hLx : L x with
            | false => rfl
            | true =>
                rcases h.mp hLx with ⟨y, hylen, hy⟩
                have hno := hall y hylen
                simp [hy] at hno

/-- `InSym2P ⊆ InPi2`. -/
theorem inSym2P_subset_inPi2 {L : Lang} (hL : InSym2P L) : InPi2 L :=
  (inSigmaK_compl_iff_inPiK 2 L).1.mp (inSym2P_subset_inSigma2 (inSym2P_compl hL))

/-- `InSym2P ⊆ InSigma2 ∩ InPi2`. -/
theorem inSym2P_subset_sigma2_inter_pi2 {L : Lang} (hL : InSym2P L) :
    InSigma2 L ∧ InPi2 L :=
  ⟨inSym2P_subset_inSigma2 hL, inSym2P_subset_inPi2 hL⟩

/-- Closure of `InSigmaK k` and `InPiK k` under `CorePolyTimeFn` precomposition. -/
theorem inPH_pullback :
    ∀ (k : Nat) (L : Lang) (f : Word → Word),
      CorePolyTimeFn f →
      (InSigmaK k L → InSigmaK k (fun x => L (f x))) ∧
      (InPiK k L → InPiK k (fun x => L (f x)))
  | 0, L, f, hf => ⟨fun h => inP_comp h hf, fun h => inP_comp h hf⟩
  | k + 1, L, f, hf => by
      rcases hf with ⟨wf⟩
      let pf : PolyExpr := PolyExpr.stdBound wf.coeff wf.deg
      have hflen : ∀ x : Word, (f x).length ≤ pf.eval x.length := fun x => by
        simpa [pf] using wf.len_le x
      constructor
      · rintro ⟨m, A, hA, hspec⟩
        let m' : PolyExpr := m.comp pf
        let g : Word → Word := fun q =>
          let x := fstWord q
          let yPad := sndWord q
          pairWord (f x) (yPad.take (m.eval (f x).length))
        have hg : CorePolyTimeFn g := by
          have hx := core_fst
          have hy := core_snd
          have hfx := core_comp ⟨wf⟩ hx
          have hmU := core_comp (core_polyExpr_unary m) hfx
          exact (core_pair hfx (core_takeUnaryW hmU hy)).of_eq fun q => by
            simp [g, takeUnaryW_eq, unaryWord_length]
        have hAg := (inPH_pullback k A g hg).2 hA
        refine ⟨m', fun q => A (g q), hAg, fun x => ?_⟩
        rw [hspec (f x)]
        have hmle : m.eval (f x).length ≤ m'.eval x.length := by
          simpa [m'] using m.eval_mono (hflen x)
        constructor
        · rintro ⟨y, hylen, hy⟩
          let yPad := y ++ List.replicate (m'.eval x.length - m.eval (f x).length) false
          refine ⟨yPad, ?_, ?_⟩
          · simp only [yPad, List.length_append, hylen, List.length_replicate]; omega
          · have htk : yPad.take (m.eval (f x).length) = y := by
              simp only [yPad]; rw [List.take_left' hylen]
            simpa [g, fstWord_pairWord, sndWord_pairWord, htk] using hy
        · rintro ⟨yPad, hyPadLen, hyPad⟩
          refine ⟨yPad.take (m.eval (f x).length), ?_, ?_⟩
          · rw [List.length_take, hyPadLen]; exact Nat.min_eq_left hmle
          · simpa [g, fstWord_pairWord, sndWord_pairWord] using hyPad
      · rintro ⟨m, A, hA, hspec⟩
        let m' : PolyExpr := m.comp pf
        let g : Word → Word := fun q =>
          let x := fstWord q
          let yPad := sndWord q
          pairWord (f x) (yPad.take (m.eval (f x).length))
        have hg : CorePolyTimeFn g := by
          have hx := core_fst
          have hy := core_snd
          have hfx := core_comp ⟨wf⟩ hx
          have hmU := core_comp (core_polyExpr_unary m) hfx
          exact (core_pair hfx (core_takeUnaryW hmU hy)).of_eq fun q => by
            simp [g, takeUnaryW_eq, unaryWord_length]
        have hAg := (inPH_pullback k A g hg).1 hA
        refine ⟨m', fun q => A (g q), hAg, fun x => ?_⟩
        rw [hspec (f x)]
        have hmle : m.eval (f x).length ≤ m'.eval x.length := by
          simpa [m'] using m.eval_mono (hflen x)
        constructor
        · intro hall yPad hyPadLen
          have htkLen : (yPad.take (m.eval (f x).length)).length = m.eval (f x).length := by
            rw [List.length_take, hyPadLen]; exact Nat.min_eq_left hmle
          simpa [g, fstWord_pairWord, sndWord_pairWord] using hall _ htkLen
        · intro hall y hylen
          let yPad := y ++ List.replicate (m'.eval x.length - m.eval (f x).length) false
          have hpadLen : yPad.length = m'.eval x.length := by
            simp only [yPad, List.length_append, hylen, List.length_replicate]; omega
          have htk : yPad.take (m.eval (f x).length) = y := by
            simp only [yPad]; rw [List.take_left' hylen]
          have h := hall yPad hpadLen
          simpa [g, fstWord_pairWord, sndWord_pairWord, htk] using h

/-- Existential quantifier contraction: `∃·(InSigmaK (k + 1)) ⊆ InSigmaK (k + 1)`. -/
theorem exists_sigmaK_succ_subset {k : Nat} {L : Lang} {m₁ : PolyExpr} {A : Lang}
    (hA : InSigmaK (k + 1) A)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ y₁ : Word, y₁.length = m₁.eval x.length ∧ A (pairWord x y₁) = true) :
    InSigmaK (k + 1) L := by
  rcases hA with ⟨m₂, B, hB, hAspec⟩
  let m₂' : PolyExpr := m₂.comp (PolyExpr.pairLen m₁)
  let mComb : PolyExpr := .add m₁ m₂'
  let g : Word → Word := fun q =>
    let x := fstWord q
    let y := sndWord q
    let y₁ := y.take (m₁.eval x.length)
    let y₂ := y.drop (m₁.eval x.length)
    pairWord (pairWord x y₁) y₂
  have hg : CorePolyTimeFn g := by
    have hx := core_fst
    have hy := core_snd
    have hm₁ := core_comp (core_polyExpr_unary m₁) hx
    exact (core_pair (core_pair hx (core_takeUnaryW hm₁ hy)) (core_dropUnaryW hm₁ hy)).of_eq fun q => by
      simp [g, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length]
  have hBg := (inPH_pullback k B g hg).2 hB
  refine ⟨mComb, fun q => B (g q), hBg, fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨y₁, hy₁Len, hy₁⟩
    rcases (hAspec (pairWord x y₁)).mp hy₁ with ⟨y₂, hy₂Len, hy₂⟩
    have hpLen : (pairWord x y₁).length = (PolyExpr.pairLen m₁).eval x.length := by
      rw [pairWord_length, hy₁Len, PolyExpr.eval_pairLen]
    refine ⟨y₁ ++ y₂, ?_, ?_⟩
    · simp only [List.length_append, hy₁Len, hy₂Len, hpLen, mComb, m₂', PolyExpr.eval,
        PolyExpr.eval_comp]
    · have htk : (y₁ ++ y₂).take (m₁.eval x.length) = y₁ := List.take_left' hy₁Len
      have hdr : (y₁ ++ y₂).drop (m₁.eval x.length) = y₂ := List.drop_left' hy₁Len
      simpa [g, fstWord_pairWord, sndWord_pairWord, htk, hdr] using hy₂
  · rintro ⟨y, hyLen, hy⟩
    have hy₁Len : (y.take (m₁.eval x.length)).length = m₁.eval x.length := by
      rw [List.length_take, hyLen]; simp [mComb, PolyExpr.eval]
    have hpLen : (pairWord x (y.take (m₁.eval x.length))).length = (PolyExpr.pairLen m₁).eval x.length := by
      rw [pairWord_length, hy₁Len, PolyExpr.eval_pairLen]
    have hy₂Len : (y.drop (m₁.eval x.length)).length = m₂.eval (pairWord x (y.take (m₁.eval x.length))).length := by
      rw [List.length_drop, hyLen, hpLen]
      simp only [mComb, m₂', PolyExpr.eval, PolyExpr.eval_comp]; omega
    refine ⟨y.take (m₁.eval x.length), hy₁Len, (hAspec _).mpr ⟨y.drop (m₁.eval x.length), hy₂Len, ?_⟩⟩
    simpa [g, fstWord_pairWord, sndWord_pairWord] using hy

/-- Monotonicity of the polynomial hierarchy: `InSigmaK k ⊆ InSigmaK (k + 1)` and
`InPiK k ⊆ InPiK (k + 1)` (as well as `InSigmaK k ⊆ InPiK (k + 1)` and `InPiK k ⊆ InSigmaK (k + 1)`). -/
theorem inPH_level_mono (k : Nat) (L : Lang) :
    (InPiK k L → InSigmaK (k + 1) L) ∧
    (InSigmaK k L → InPiK (k + 1) L) := by
  constructor
  · intro hL
    have hpull := (inPH_pullback k L fstWord core_fst).2 hL
    exact ⟨.const 0, fun q => L (fstWord q), hpull, fun x =>
      ⟨fun h => ⟨[], rfl, by simpa [fstWord_pairWord] using h⟩,
       fun ⟨_, _, h⟩ => by simpa [fstWord_pairWord] using h⟩⟩
  · intro hL
    have hpull := (inPH_pullback k L fstWord core_fst).1 hL
    exact ⟨.const 0, fun q => L (fstWord q), hpull, fun x =>
      ⟨fun h _ _ => by simpa [fstWord_pairWord] using h,
       fun h => by simpa [fstWord_pairWord] using h [] rfl⟩⟩

/-- Every level `Σ_0^P, Σ_1^P, Π_0^P, Π_1^P` sits inside `Σ_2^P`. -/
theorem inSigmaK_le_two_subset_inSigma2 :
    ∀ k ≤ 2, ∀ L : Lang, InSigmaK k L → InSigma2 L := by
  intro k hk L hL
  match k with
  | 0 =>
      exact (inPH_level_mono 1 L).1 ((inPH_level_mono 0 L).2 hL)
  | 1 =>
      have hPi1 : InPiK 1 (fun x => !L x) := (inSigmaK_compl_iff_inPiK 1 L).2.mpr hL
      -- `Σ_1^P = ∃·P ⊆ ∃·Π_1^P = Σ_2^P`:
      rcases hL with ⟨m, A, hA, hspec⟩
      exact ⟨m, A, (inPH_level_mono 0 A).2 hA, hspec⟩
  | 2 => exact hL

/-- **Polynomial-Hierarchy Collapse at Level 2:** If `InSigma2 ⊆ InPi2`, then `InPH = InSigma2`
(every `Σ_k^P` collapses into `Σ_2^P`). -/
theorem ph_collapse_of_sigma2_subset_pi2 (hcol : ∀ L : Lang, InSigma2 L → InPi2 L) :
    ∀ L : Lang, InPH L ↔ InSigma2 L := by
  have hpi2_sub : ∀ L : Lang, InPi2 L → InSigma2 L := fun L hL => by
    have hS : InSigma2 (fun x => !L x) := (inSigmaK_compl_iff_inPiK 2 L).1.mpr hL
    have hP : InPi2 (fun x => !L x) := hcol _ hS
    exact (inSigmaK_compl_iff_inPiK 2 L).2.mp hP
  have hlevel : ∀ k : Nat, ∀ L : Lang,
      (InSigmaK k L → InSigma2 L) ∧ (InPiK k L → InSigma2 L) := by
    intro k
    induction k with
    | zero =>
        intro L
        exact ⟨inSigmaK_le_two_subset_inSigma2 0 (by omega) L,
          inSigmaK_le_two_subset_inSigma2 0 (by omega) L⟩
    | succ k ih =>
        intro L
        constructor
        · rintro ⟨m, A, hA, hspec⟩
          exact exists_sigmaK_succ_subset ((ih A).2 hA) hspec
        · intro hPi
          have hSig : InSigmaK (k + 1) (fun x => !L x) :=
            (inSigmaK_compl_iff_inPiK (k + 1) L).1.mpr hPi
          rcases hSig with ⟨m, A, hA, hspec⟩
          have hS2 : InSigma2 (fun x => !L x) := exists_sigmaK_succ_subset ((ih A).2 hA) hspec
          exact hpi2_sub L ((inSigmaK_compl_iff_inPiK 2 L).1.mp hS2)
  intro L
  exact ⟨fun ⟨k, hk⟩ => (hlevel k L).1 hk, fun h => ⟨2, h⟩⟩

/-! ### Exact Equivalence `InNP ↔ UniversalMachineNKt.InBM_NP`, `InNP satWord`, and Cook–Levin -/

/-- Exact search step finding the unique `n ≤ totalLen` with `n + cw * (n + 1)^kw = totalLen`. -/
private def findInputLen (cw kw totalLen : Nat) : Nat :=
  (List.range (totalLen + 1)).find? (fun n => n + cw * (n + 1) ^ kw == totalLen) |>.getD 0

private theorem findInputLen_eq (cw kw n : Nat) :
    findInputLen cw kw (n + cw * (n + 1) ^ kw) = n := by
  have hstrict : ∀ a b : Nat, a < b → a + cw * (a + 1) ^ kw < b + cw * (b + 1) ^ kw := by
    intro a b hab
    have hpow : (a + 1) ^ kw ≤ (b + 1) ^ kw := Nat.pow_le_pow_left (by omega) kw
    have hmul : cw * (a + 1) ^ kw ≤ cw * (b + 1) ^ kw := Nat.mul_le_mul_left cw hpow
    omega
  have hinj : ∀ a : Nat, a + cw * (a + 1) ^ kw = n + cw * (n + 1) ^ kw → a = n := by
    intro a ha
    rcases lt_trichotomy a n with hlt | rfl | hgt
    · exact absurd ha (ne_of_lt (hstrict a n hlt))
    · rfl
    · exact absurd ha (ne_of_gt (hstrict n a hgt))
  unfold findInputLen
  cases hf : (List.range (n + cw * (n + 1) ^ kw + 1)).find?
      (fun a => a + cw * (a + 1) ^ kw == n + cw * (n + 1) ^ kw) with
  | some a =>
      have ha := List.find?_some hf
      simp only [beq_iff_eq] at ha
      simpa using hinj a ha
  | none =>
      have hmem : n ∈ List.range (n + cw * (n + 1) ^ kw + 1) := by
        rw [List.mem_range]; omega
      have hno := List.find?_eq_none.mp hf n hmem
      simp at hno

/-- Computing `unaryWord (findInputLen cw kw u.length)` is in `CorePolyTimeFn`. -/
private theorem core_findInputLen (cw kw : Nat) :
    CorePolyTimeFn (fun u : Word => unaryWord (findInputLen cw kw u.length)) := by
  let polyLen : PolyExpr := .add .var (PolyExpr.stdBound cw kw)
  -- Track `(rem, idx, foundFlag, ans)` while scanning `idx = 0 .. u.length`.
  let stepFn : Word → Word → Word := fun st u =>
    let rem := fstWord st
    let r1 := sndWord st
    let idx := fstWord r1
    let r2 := sndWord r1
    let found := fstWord r2
    let ans := sndWord r2
    if rem.isEmpty then st
    else
      let isHit := decide (polyLen.eval idx.length = u.length)
      if found.isEmpty && isHit then
        pairWord rem.tail (pairWord (true :: idx) (pairWord [true] idx))
      else
        pairWord rem.tail (pairWord (true :: idx) (pairWord found ans))
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hu := core_snd_of core_snd
    have hrem := core_fst_of hst
    have hr1 := core_snd_of hst
    have hidx := core_fst_of hr1
    have hr2 := core_snd_of hr1
    have hfound := core_fst_of hr2
    have hans := core_snd_of hr2
    have hpoly := core_comp (core_polyExpr_unary polyLen) hidx
    have hisHit := core_unaryEqLen hpoly hu
    have hcond := core_andBool (core_isNil_of hfound) hisHit
    exact (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool hcond
        (core_pair (core_tailW_of hrem)
          (core_pair (core_consBit_of hidx true) (core_pair (core_const [true]) hidx)))
        (core_pair (core_tailW_of hrem)
          (core_pair (core_consBit_of hidx true) (core_pair hfound hans))))).of_eq fun p => by
      simp only [stepFn, unaryWord_length]
  have hloop := @core_loopN_bounded
    (fun u => true :: u)
    (fun u => pairWord (unaryWord (u.length + 1)) (pairWord [] (pairWord [] [])))
    stepFn
    (core_consBit_of core_id true)
    (core_pair
      ((core_consBit_of (core_unaryLenMul core_id (core_const [true])) true).of_eq fun u => by
        simp [unaryWord, List.replicate_succ])
      (core_const (pairWord [] (pairWord [] []))))
    hstep
    (fun u st => ∃ rem idx found ans,
      st = pairWord rem (pairWord idx (pairWord found ans)) ∧
      rem.length + idx.length = u.length + 1 ∧
      found.length ≤ 1 ∧ ans.length ≤ u.length + 1)
    12 1
    (fun u => ⟨unaryWord (u.length + 1), [], [], [], rfl, by simp [unaryWord_length],
      Nat.zero_le _, Nat.zero_le _⟩)
    (fun u st ⟨rem, idx, found, ans, hst_eq, hsum, hf_le, ha_le⟩ => by
      subst hst_eq
      have hbd : (pairWord rem (pairWord idx (pairWord found ans))).length ≤
          12 * (u.length + 1) ^ 1 := by
        rw [pairWord_length, pairWord_length, pairWord_length, pow_one]; omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], idx, found, ans, by simp [stepFn, fstWord_pairWord], hsum, hf_le, ha_le⟩
      | cons b bs =>
          simp only [stepFn, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          split_ifs
          · refine ⟨bs, true :: idx, [true], idx, rfl, ?_, le_rfl, ?_⟩
            · simp only [List.length_cons] at hsum ⊢; omega
            · simp only [List.length_cons] at hsum; omega
          · refine ⟨bs, true :: idx, found, ans, rfl, ?_, hf_le, ha_le⟩
            simp only [List.length_cons] at hsum ⊢; omega)
  have hspec : ∀ (u : Word) (k : Nat) (idx : Word),
      ∀ (found ans : Word),
        (found = [] →
          Nat.repeat (fun st => stepFn st u) k
            (pairWord (unaryWord k) (pairWord idx (pairWord found ans))) =
          match (List.range k).find? (fun j => polyLen.eval (j + idx.length) == u.length) with
          | none => pairWord [] (pairWord (unaryWord k ++ idx) (pairWord [] ans))
          | some j => pairWord [] (pairWord (unaryWord k ++ idx) (pairWord [true] (unaryWord j ++ idx)))) ∧
        (found ≠ [] →
          Nat.repeat (fun st => stepFn st u) k
            (pairWord (unaryWord k) (pairWord idx (pairWord found ans))) =
          pairWord [] (pairWord (unaryWord k ++ idx) (pairWord found ans))) := by
    intro u k
    induction k with
    | zero =>
        intro idx found ans
        exact ⟨fun hf => by subst hf; simp [unaryWord, Nat.repeat],
          fun _ => by simp [unaryWord, Nat.repeat]⟩
    | succ k ih =>
        intro idx found ans
        have hstep_ne : ∀ (f' a' : Word), f' ≠ [] →
            stepFn (pairWord (unaryWord (k + 1)) (pairWord idx (pairWord f' a'))) u =
              pairWord (unaryWord k) (pairWord (true :: idx) (pairWord f' a')) := by
          intro f' a' hf'
          have hfe : f'.isEmpty = false := by cases f' with | nil => exact absurd rfl hf' | cons _ _ => rfl
          dsimp only [stepFn]
          simp [unaryWord, List.replicate_succ, hfe]
        constructor
        · intro hf; subst hf
          rw [repeat_succ_left]
          have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
            rw [List.range_succ_eq_map]
          rw [hrange, List.find?_cons]
          by_cases hhit : polyLen.eval idx.length = u.length
          · have hst0 : stepFn (pairWord (unaryWord (k + 1)) (pairWord idx (pairWord [] ans))) u =
                pairWord (unaryWord k) (pairWord (true :: idx) (pairWord [true] idx)) := by
              simp [stepFn, unaryWord, List.replicate_succ, fstWord_pairWord, sndWord_pairWord, hhit]
            rw [hst0, (ih (true :: idx) [true] idx).2 (by simp)]
            simp [hhit, unaryWord, List.replicate_succ', List.append_assoc]
          · have hst0 : stepFn (pairWord (unaryWord (k + 1)) (pairWord idx (pairWord [] ans))) u =
                pairWord (unaryWord k) (pairWord (true :: idx) (pairWord [] ans)) := by
              simp [stepFn, unaryWord, List.replicate_succ, fstWord_pairWord, sndWord_pairWord, hhit]
            rw [hst0, (ih (true :: idx) [] ans).1 rfl]
            have hbeq : (polyLen.eval (0 + idx.length) == u.length) = false := by
              simp [hhit]
            rw [hbeq]
            have hmap : ((List.range k).map (· + 1)).find?
                (fun j => polyLen.eval (j + idx.length) == u.length) =
                ((List.range k).find? (fun j => polyLen.eval (j + (true :: idx).length) == u.length)).map (· + 1) := by
              have hcomp : ∀ l : List Nat,
                  (l.map (· + 1)).find? (fun j => polyLen.eval (j + idx.length) == u.length) =
                  (l.find? (fun j => polyLen.eval (j + (true :: idx).length) == u.length)).map (· + 1) := by
                intro l
                induction l with
                | nil => rfl
                | cons a as ihl =>
                    simp only [List.map_cons, List.find?_cons, List.length_cons]
                    have ha : a + 1 + idx.length = a + (idx.length + 1) := by omega
                    rw [ha]
                    cases polyLen.eval (a + (idx.length + 1)) == u.length <;> simp [ihl]
              exact hcomp (List.range k)
            rw [hmap]
            cases (List.range k).find? (fun j => polyLen.eval (j + (true :: idx).length) == u.length) with
            | none => simp [unaryWord, List.replicate_succ', List.append_assoc]
            | some j => simp [unaryWord, List.replicate_succ', List.append_assoc]
        · intro hf
          rw [repeat_succ_left, hstep_ne found ans hf, (ih (true :: idx) found ans).2 hf]
          simp [unaryWord, List.replicate_succ', List.append_assoc]
  exact (core_snd_of (core_snd_of (core_snd_of hloop))).of_eq fun u => by
    have hsp := (hspec u (u.length + 1) [] [] []).1 rfl
    simp only [List.length_cons, List.length_nil, Nat.add_zero, List.append_nil] at hsp ⊢
    rw [hsp]
    unfold findInputLen
    have heq : (List.range (u.length + 1)).find? (fun j => polyLen.eval j == u.length) =
        (List.range (u.length + 1)).find? (fun n => n + cw * (n + 1) ^ kw == u.length) := by
      congr 1; funext j; simp [polyLen, PolyExpr.eval]
    rw [heq]
    cases (List.range (u.length + 1)).find? (fun n => n + cw * (n + 1) ^ kw == u.length) with
    | none => simp [unaryWord, sndWord_pairWord]
    | some j => simp [sndWord_pairWord]

/-- Exact equivalence between concrete `InNP` and `UniversalMachineNKt.InBM_NP`. -/
theorem inNP_iff_inBM_NP (L : Lang) :
    InNP L ↔ PNP.UniversalMachineNKt.InBM_NP L := by
  constructor
  · rintro ⟨m, V, hV, hspec⟩
    rcases m.le_stdBound with ⟨cw, kw, hmbd⟩
    -- Build an `InP` decider on `u = x ++ w` recovering `x = u.take (findInputLen cw kw u.length)`.
    let dec : Lang := fun u =>
      let n := findInputLen cw kw u.length
      let x := u.take n
      let w := u.drop n
      V (pairWord x (w.take (m.eval n)))
    have hdec : InP dec := by
      have hnU := core_findInputLen cw kw
      have hx := core_takeUnaryW hnU core_id
      have hw := core_dropUnaryW hnU core_id
      have hmU := core_comp (core_polyExpr_unary m) hx
      exact (inP_comp hV (core_pair hx (core_takeUnaryW hmU hw))).of_eq fun u => by
        have hlen : (u.take (findInputLen cw kw u.length)).length =
            min (findInputLen cw kw u.length) u.length := List.length_take
        -- Wait: `findInputLen cw kw u.length ≤ u.length` always!
        have hle : findInputLen cw kw u.length ≤ u.length := by
          unfold findInputLen
          cases hf : (List.range (u.length + 1)).find?
              (fun n => n + cw * (n + 1) ^ kw == u.length) with
          | none => exact Nat.zero_le _
          | some n =>
              have hmem := List.mem_of_find?_eq_some hf
              rw [List.mem_range] at hmem
              simpa using Nat.lt_succ_iff.mp hmem
        simp only [dec, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length, List.length_take,
          Nat.min_eq_left hle]
    obtain ⟨p, ct, kt, hp⟩ := (PNP.PolyTimeTransducerBridge.inBM_P_iff_satInP dec).mp
      ((inP_iff_inBM_P dec).mp hdec)
    -- Bound `(x ++ w).length + 1 ≤ (cw + 1) * (x.length + 1) ^ (kw + 1)` so `ct * ((x++w).length + 1)^kt`
    -- is dominated by `C * (x.length + 1) ^ K`.
    let K := (kw + 1) * kt
    let C := ct * (cw + 1) ^ kt
    refine (PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mpr ⟨p, cw, kw, C, K, fun x => ?_⟩
    rw [hspec x]
    have hfuel : ∀ w : Word, w.length = cw * (x.length + 1) ^ kw →
        ct * ((x ++ w).length + 1) ^ kt ≤ C * (x.length + 1) ^ K := by
      intro w hw
      have hlen1 : (x ++ w).length + 1 ≤ (cw + 1) * (x.length + 1) ^ (kw + 1) := by
        rw [List.length_append, hw]
        have hx1 : x.length + 1 ≤ (x.length + 1) ^ (kw + 1) := by
          simpa using Nat.le_self_pow (by omega : kw + 1 ≠ 0) (x.length + 1)
        have hpow : (x.length + 1) ^ kw ≤ (x.length + 1) ^ (kw + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        calc
          x.length + cw * (x.length + 1) ^ kw + 1
              = (x.length + 1) + cw * (x.length + 1) ^ kw := by omega
          _ ≤ (x.length + 1) ^ (kw + 1) + cw * (x.length + 1) ^ (kw + 1) :=
            Nat.add_le_add hx1 (Nat.mul_le_mul_left cw hpow)
          _ = (cw + 1) * (x.length + 1) ^ (kw + 1) := by ring
      calc
        ct * ((x ++ w).length + 1) ^ kt
            ≤ ct * ((cw + 1) * (x.length + 1) ^ (kw + 1)) ^ kt :=
          Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hlen1 kt)
        _ = ct * ((cw + 1) ^ kt * ((x.length + 1) ^ (kw + 1)) ^ kt) := by rw [Nat.mul_pow]
        _ = C * (x.length + 1) ^ K := by rw [← Nat.pow_mul]; dsimp [C, K]; ring
    have hev_eq : ∀ w : Word, w.length = cw * (x.length + 1) ^ kw →
        PNP.BinaryMachine.evaluate p (x ++ w) (C * (x.length + 1) ^ K) = some (dec (x ++ w)) := by
      intro w hw
      rw [← PNP.UniversalMachineNKt.bmEvaluate_eq_evaluate]
      refine PNP.UniversalMachineNKt.bmEvaluate_mono (hfuel w hw) ?_
      rw [PNP.UniversalMachineNKt.bmEvaluate_eq_evaluate]
      exact hp (x ++ w)
    have hdec_eq : ∀ w : Word, w.length = cw * (x.length + 1) ^ kw →
        dec (x ++ w) = V (pairWord x (w.take (m.eval x.length))) := by
      intro w hw
      have hlen : (x ++ w).length = x.length + cw * (x.length + 1) ^ kw := by
        rw [List.length_append, hw]
      simp only [dec, hlen, findInputLen_eq, List.take_left, List.drop_left]
    constructor
    · rintro ⟨y, hylen, hy⟩
      have hle := hmbd x.length
      let w := y ++ List.replicate (cw * (x.length + 1) ^ kw - m.eval x.length) false
      have hw : w.length = cw * (x.length + 1) ^ kw := by
        simp only [w, List.length_append, hylen, List.length_replicate]; omega
      have htk : w.take (m.eval x.length) = y := by
        simp only [w]; rw [List.take_left' hylen]
      refine ⟨w, hw, ?_⟩
      rw [hev_eq w hw, hdec_eq w hw, htk, hy]
    · rintro ⟨w, hw, hev⟩
      rw [hev_eq w hw, hdec_eq w hw] at hev
      have hVtrue : V (pairWord x (w.take (m.eval x.length))) = true := Option.some.inj hev
      have htkLen : (w.take (m.eval x.length)).length = m.eval x.length := by
        rw [List.length_take, hw]; exact Nat.min_eq_left (hmbd x.length)
      exact ⟨w.take (m.eval x.length), htkLen, hVtrue⟩
  · intro hBM
    obtain ⟨V, cw, kw, ct, kt, hV⟩ :=
      (PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mp hBM
    let m : PolyExpr := PolyExpr.stdBound cw kw
    let dec : Lang := fun q =>
      let x := fstWord q
      let w := sndWord q
      PNP.UniversalMachineNKt.runBMAccept V (x ++ w) (ct * (x.length + 1) ^ kt)
    -- Build `dec` directly as a `ClockedAlternationCore.InBM_P` / `InP` language? Even simpler:
    -- use `inBM_NP_cookLevin_reduction hBM` to get `f : Word → Word` with `CorePolyTimeFn f` and
    -- `L x = satWord (f x)`, then check `bmEvalRawFormula (f x) y` via `bmEvalRawFormula_inBM_P`!
    obtain ⟨f, hf, hf_eq⟩ := inBM_NP_cookLevin_reduction hBM
    rcases hf with ⟨wf⟩
    -- `bmEvalRawFormulaPacket` is in `ClockedAlternationCore.InBM_P`, hence in `InP`!
    have hEvalP : InP PNP.ClockedAlternationSelfReduce.bmEvalRawFormulaPacket :=
      (inP_iff_clockedInBM_P _).mpr PNP.ClockedAlternationSelfReduce.bmEvalRawFormula_inBM_P
    let mSat : PolyExpr := PolyExpr.stdBound wf.coeff wf.deg
    let VSat : Lang := fun q =>
      PNP.ClockedAlternationSelfReduce.bmEvalRawFormulaPacket (pairWord (f (fstWord q)) (sndWord q))
    have hVSat : InP VSat :=
      inP_comp hEvalP (core_pair (core_comp ⟨wf⟩ core_fst) core_snd)
    refine ⟨mSat, VSat, hVSat, fun x => ?_⟩
    rw [hf_eq x]
    have hfx_le : (f x).length ≤ mSat.eval x.length := by
      simpa [mSat] using wf.len_le x
    constructor
    · intro hsat
      unfold PNP.SATCertificate.satWord at hsat
      cases hd : PNP.SATCertificate.decodeFormula (f x) with
      | none => simp [hd] at hsat
      | some nf =>
          rcases nf with ⟨n, φ⟩
          simp only [hd] at hsat
          have hfx_enc : f x = PNP.SATCertificate.encodeFormula φ :=
            (PNP.SATCertificate.decodeFormula_eq_some_iff (f x) n φ).mp hd
          rcases (PNP.FiniteSearch.sat_iff_satisfiable φ).mp hsat with ⟨σ, hσ⟩
          have hn_le : n ≤ (f x).length := by
            rw [hfx_enc]; simp [PNP.SATCertificate.encodeFormula, PNP.SATCertificate.unary_length]
            omega
          let yCore : Word := (List.range n).map fun i => if h : i < n then σ ⟨i, h⟩ else false
          let y : Word := yCore ++ List.replicate (mSat.eval x.length - n) false
          have hyLen : y.length = mSat.eval x.length := by
            simp only [y, yCore, List.length_append, List.length_map, List.length_range,
              List.length_replicate]; omega
          refine ⟨y, hyLen, ?_⟩
          dsimp only [VSat, PNP.ClockedAlternationSelfReduce.bmEvalRawFormulaPacket]
          rw [fstWord_pairWord, sndWord_pairWord, PNP.PolyTimeTransducerBridge.pairWord_eq_pairProof,
            PNP.OptimalProofSystems.unpackPairProof_pairProof, hfx_enc]
          dsimp only
          rw [PNP.ClockedAlternationSelfReduce.bmEvalRawFormula_encodeFormula]
          have hwa : PNP.ConstructiveKarpLipton.wordAssignment y = σ := by
            funext ⟨i, hi⟩
            have hi_core : i < yCore.length := by simp [yCore, hi]
            have hi_y : i < y.length := by simp [y]; omega
            simp only [PNP.ConstructiveKarpLipton.wordAssignment, PNP.OracleCircuit.lookup,
              List.getElem?_eq_getElem hi_y, Option.getD_some, y, List.getElem_append_left hi_core,
              yCore, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
          rw [hwa]; exact hσ
    · rintro ⟨y, _, hy⟩
      dsimp only [VSat, PNP.ClockedAlternationSelfReduce.bmEvalRawFormulaPacket] at hy
      rw [fstWord_pairWord, sndWord_pairWord, PNP.PolyTimeTransducerBridge.pairWord_eq_pairProof,
        PNP.OptimalProofSystems.unpackPairProof_pairProof] at hy
      obtain ⟨n, φ, hfx_enc, hσ⟩ :=
        PNP.ClockedAlternationSelfReduce.bmEvalRawFormula_eq_true_imp_exists hy
      rw [hfx_enc, PNP.SATCertificate.satWord_encodeFormula_iff]
      exact ⟨_, hσ⟩

/-- `SATCertificate.satWord` belongs to concrete `InNP`. -/
theorem inNP_satWord : InNP PNP.SATCertificate.satWord :=
  (inNP_iff_inBM_NP _).mpr PNP.UniversalMachineNKt.inBM_NP_satWord

/-- Constructive Cook–Levin reduction for concrete `InNP`: every `L ∈ InNP` reduces via a
`CorePolyTimeFn` function `f` to `SATCertificate.satWord`. -/
theorem inNP_cookLevin_reduction {L : Lang} (hL : InNP L) :
    ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x : Word, L x = PNP.SATCertificate.satWord (f x) :=
  inBM_NP_cookLevin_reduction ((inNP_iff_inBM_NP L).mp hL)

/-! ## Section 4: Concrete Zero-Error Probabilistic `NP`-Oracle Computation (`InZPPNP`) -/

/-- Decodes a response word into `Option Bool`: `[true] ↦ some true`, `[false] ↦ some false`,
and every other word (in particular `[]`) `↦ none` (`"?"`). -/
def decodeOptBool : Word → Option Bool
  | [true] => some true
  | [false] => some false
  | _ => none

/-- Executes `t` adaptive oracle queries to oracle `O : Lang`, prepending each answer bit onto
the history word `hist` (`hist.length = t`). -/
def runOracleHist (O : Lang) (nextQuery : Word → Word) (x c : Word) : Nat → Word
  | 0 => []
  | t + 1 =>
      let hist := runOracleHist O nextQuery x c t
      O (nextQuery (pairWord (pairWord x c) hist)) :: hist

/-- Exact length of the oracle transcript after `t` queries. -/
@[simp]
theorem runOracleHist_length (O : Lang) (nextQuery : Word → Word) (x c : Word) (t : Nat) :
    (runOracleHist O nextQuery x c t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runOracleHist, ih]

/-- Evaluates a concrete adaptive `NP`-oracle randomized machine on input `x` and coin string `c`. -/
def evalZPPNP (O : Lang) (nextQuery decideOut : Word → Word) (Q : PolyExpr) (x c : Word) :
    Option Bool :=
  decodeOptBool (decideOut (pairWord (pairWord x c) (runOracleHist O nextQuery x c (Q.eval x.length))))

/-- Concrete zero-error randomized polynomial-time `NP`-oracle machine witness for `L : Lang`. -/
structure ZPPNPWitness (L : Lang) where
  -- Concrete `NP` oracle language.
  oracle : Lang
  -- Proof that `oracle` belongs to concrete `InNP`.
  oracle_inNP : InNP oracle
  -- Polynomial coin length `r(|x|)`.
  coinLen : PolyExpr
  -- Polynomial adaptive query count `Q(|x|)`.
  queryBound : PolyExpr
  -- Polynomial-time next-query generator `nextQuery (pairWord (pairWord x c) hist)`.
  nextQuery : Word → Word
  -- Proof that `nextQuery` is computable in `CorePolyTimeFn`.
  nextQuery_core : CorePolyTimeFn nextQuery
  -- Polynomial-time final output decoder `decideOut (pairWord (pairWord x c) hist)`.
  decideOut : Word → Word
  -- Proof that `decideOut` is computable in `CorePolyTimeFn`.
  decideOut_core : CorePolyTimeFn decideOut
  -- Zero-error soundness (`never_lies`): any emitted Boolean answer `some b` equals `L x`.
  never_lies : ∀ (x c : Word), c.length = coinLen.eval x.length →
    ∀ b : Bool, evalZPPNP oracle nextQuery decideOut queryBound x c = some b → L x = b
  -- Bounded abstention: the probability of outputting `none` (`"?"`) is at most `1 / 2`.
  none_prob_le : ∀ x : Word,
    acceptFrac (fun u c => (evalZPPNP oracle nextQuery decideOut queryBound u c).isNone)
      x (coinLen.eval x.length) ≤ (1 : ℚ) / 2

/-- Concrete complexity class `ZPP^{NP}` (`InZPPNP`). -/
def InZPPNP : CompClass :=
  fun L => Nonempty (ZPPNPWitness L)

/-- Complement closure `co-ZPP^{NP} = ZPP^{NP}`. -/
theorem inZPPNP_compl {L : Lang} (hL : InZPPNP L) : InZPPNP (fun x => !L x) := by
  rcases hL with ⟨W⟩
  let dec' : Word → Word := fun p =>
    let out := W.decideOut p
    if out == [true] then [false]
    else if out == [false] then [true]
    else []
  have hdec' : CorePolyTimeFn dec' :=
    (core_iteBool (core_eq W.decideOut_core (core_const [true])) (core_const [false])
      (core_iteBool (core_eq W.decideOut_core (core_const [false])) (core_const [true])
        (core_const []))).of_eq fun p => by
      simp only [dec']
  have heval' : ∀ x c : Word,
      evalZPPNP W.oracle W.nextQuery dec' W.queryBound x c =
        (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound x c).map (!·) := by
    intro x c
    simp only [evalZPPNP, dec']
    let hist := runOracleHist W.oracle W.nextQuery x c (W.queryBound.eval x.length)
    cases h : W.decideOut (pairWord (pairWord x c) hist) with
    | nil => rfl
    | cons b bs =>
        cases bs with
        | nil => cases b <;> rfl
        | cons b' bs' => simp [decodeOptBool]
  refine ⟨⟨W.oracle, W.oracle_inNP, W.coinLen, W.queryBound, W.nextQuery, W.nextQuery_core,
    dec', hdec', ?_, ?_⟩⟩
  · intro x c hc b hb
    rw [heval'] at hb
    cases h0 : evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound x c with
    | none => simp [h0] at hb
    | some b0 =>
        simp only [h0, Option.map_some, Option.some.injEq] at hb
        rw [W.never_lies x c hc b0 h0, hb]
  · intro x
    have hcongr :
        acceptFrac (fun u c => (evalZPPNP W.oracle W.nextQuery dec' W.queryBound u c).isNone)
          x (W.coinLen.eval x.length) =
        acceptFrac (fun u c => (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u c).isNone)
          x (W.coinLen.eval x.length) :=
      acceptFrac_congr fun c _ => by
        rw [heval']
        cases evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound x c <;> rfl
    rw [hcongr]
    exact W.none_prob_le x

/-- Exact bi-implication `InZPPNP (fun x => !L x) ↔ InZPPNP L`. -/
theorem inZPPNP_compl_iff (L : Lang) : InZPPNP (fun x => !L x) ↔ InZPPNP L :=
  ⟨fun h => by
    have h' := inZPPNP_compl h
    simpa [Bool.not_not] using h', inZPPNP_compl⟩

/-- Every language in `InP` belongs to `InZPPNP` with `0` coins, `0` queries, and `0` abstention. -/
theorem inP_subset_inZPPNP {L : Lang} (hL : InP L) : InZPPNP L := by
  let emptyO : Lang := fun _ => false
  have hO : InNP emptyO := inP_subset_inNP (core_const [false])
  refine ⟨⟨emptyO, hO, .const 0, .const 0, fun _ => [], core_const [],
    fun p => [L (fstWord (fstWord p))], inP_comp hL (core_fst_of core_fst), ?_, ?_⟩⟩
  · intro x c _ b hb
    simp only [evalZPPNP, PolyExpr.eval, runOracleHist, fstWord_pairWord, decodeOptBool] at hb
    cases hLx : L x with
    | true => simp [hLx] at hb; exact hb.symm
    | false => simp [hLx] at hb; exact hb.symm
  · intro x
    have h0 : acceptFrac (fun u c =>
        (evalZPPNP emptyO (fun _ => []) (fun p => [L (fstWord (fstWord p))]) (.const 0) u c).isNone)
        x 0 = 0 := by
      refine acceptFrac_independent_of_coin (b := false) fun c _ => ?_
      simp only [evalZPPNP, PolyExpr.eval, runOracleHist, fstWord_pairWord, decodeOptBool]
      cases L x <;> rfl
    simp only [PolyExpr.eval]
    rw [h0]; norm_num

/-- Every language in `InNP` belongs to `InZPPNP` with `0` coins, `1` oracle query, and `0` abstention. -/
theorem inNP_subset_inZPPNP {L : Lang} (hL : InNP L) : InZPPNP L := by
  refine ⟨⟨L, hL, .const 0, .const 1, fun p => fstWord (fstWord p), core_fst_of core_fst,
    fun p => [(sndWord p).headD false], core_headDefFalse core_snd, ?_, ?_⟩⟩
  · intro x c _ b hb
    simp only [evalZPPNP, PolyExpr.eval, runOracleHist, fstWord_pairWord, sndWord_pairWord,
      List.headD_cons, decodeOptBool] at hb
    cases hLx : L x with
    | true => simp [hLx] at hb; exact hb.symm
    | false => simp [hLx] at hb; exact hb.symm
  · intro x
    have h0 : acceptFrac (fun u c =>
        (evalZPPNP L (fun p => fstWord (fstWord p)) (fun p => [(sndWord p).headD false])
          (.const 1) u c).isNone) x 0 = 0 := by
      refine acceptFrac_independent_of_coin (b := false) fun c _ => ?_
      simp only [evalZPPNP, PolyExpr.eval, runOracleHist, fstWord_pairWord, sndWord_pairWord,
        List.headD_cons, decodeOptBool]
      cases L x <;> rfl
    simp only [PolyExpr.eval]
    rw [h0]; norm_num

/-- Every language in `InCoNP` belongs to `InZPPNP`. -/
theorem inCoNP_subset_inZPPNP {L : Lang} (hL : InCoNP L) : InZPPNP L :=
  (inZPPNP_compl_iff L).mp (inNP_subset_inZPPNP hL)

/-- **Error Amplification for `ZPP^{NP}`:** For any `L ∈ InZPPNP` and any repetition count
`t ≥ 1`, repeating the machine `t` times on independent coin chunks yields a concrete
zero-error `NP`-oracle machine (same oracle `O`, `t * r(|x|)` coins, `t * (Q(|x|) + 1)` queries)
with abstention probability `≤ (1 / 2) ^ t`. -/
theorem inZPPNP_amplify {L : Lang} (hL : InZPPNP L) (t : Nat) (_ht : 1 ≤ t) :
    ∃ (O : Lang) (rA QA : PolyExpr) (nextQ decO : Word → Word),
      InNP O ∧ CorePolyTimeFn nextQ ∧ CorePolyTimeFn decO ∧
      (∀ (x c : Word), c.length = rA.eval x.length →
        ∀ b : Bool, evalZPPNP O nextQ decO QA x c = some b → L x = b) ∧
      (∀ x : Word,
        acceptFrac (fun u c => (evalZPPNP O nextQ decO QA u c).isNone) x (rA.eval x.length) ≤
          ((1 : ℚ) / 2) ^ t) := by
  rcases hL with ⟨W⟩
  -- Pad per-trial query count to `Q1 = Q + 1 ≥ 1` so `div`/`mod` is always well-defined.
  let Q1 : PolyExpr := .add W.queryBound (.const 1)
  have hQ1_pos : ∀ n, 0 < Q1.eval n := fun n => by simp [Q1, PolyExpr.eval]
  let rA : PolyExpr := .mul (.const t) W.coinLen
  let QA : PolyExpr := .mul (.const t) Q1
  -- At transcript length `len = s * Q1 + i`, extract coin chunk `s` and trial-`s` sub-history
  -- (`hist.take i`), calling `W.nextQuery` for `i < Q` and dummy query `[]` for `i = Q`.
  let nextQ : Word → Word := fun p =>
    let xc := fstWord p
    let hist := sndWord p
    let x := fstWord xc
    let c := sndWord xc
    let rN := W.coinLen.eval x.length
    let qN := W.queryBound.eval x.length
    let q1N := Q1.eval x.length
    let s := hist.length / q1N
    let i := hist.length % q1N
    let c_s := (c.drop (s * rN)).take rN
    if i < qN then W.nextQuery (pairWord (pairWord x c_s) (hist.take i)) else []
  have hnextQ : CorePolyTimeFn nextQ := by
    have hxc := core_fst
    have hhist := core_snd
    have hx := core_fst_of hxc
    have hc := core_snd_of hxc
    have hrU := core_comp (core_polyExpr_unary W.coinLen) hx
    have hqU := core_comp (core_polyExpr_unary W.queryBound) hx
    have hq1U := core_comp (core_polyExpr_unary Q1) hx
    have hdm := core_unaryDivMod hhist hq1U (fun p => by rw [unaryWord_length]; exact hQ1_pos _)
    have hsU := core_fst_of hdm
    have hiU := core_snd_of hdm
    have hcs := core_sliceChunk hc (core_unaryMul hsU hrU) hrU
    have hsubH := core_takeUnaryW hiU hhist
    have hlt := core_unaryLeW (core_consBit_of hiU true) hqU
    have hcall := core_comp W.nextQuery_core (core_pair (core_pair hx hcs) hsubH)
    exact (core_iteBool hlt hcall (core_const [])).of_eq fun p => by
      simp only [nextQ, takeUnaryW_eq, unaryLeW_eq, unaryWord_length, List.length_cons,
        fstWord_pairWord, sndWord_pairWord]
      by_cases hi : (sndWord p).length % Q1.eval (fstWord (fstWord p)).length <
          W.queryBound.eval (fstWord (fstWord p)).length
      · have hle : (sndWord p).length % Q1.eval (fstWord (fstWord p)).length + 1 ≤
            W.queryBound.eval (fstWord (fstWord p)).length := hi
        simp [hi, hle]
      · have hnle : ¬((sndWord p).length % Q1.eval (fstWord (fstWord p)).length + 1 ≤
            W.queryBound.eval (fstWord (fstWord p)).length) := by omega
        simp [hi, hnle]
  -- Trial-`s` output extractor from full `t * Q1`-bit transcript `hist` (newest first!).
  -- Note: trial `s` occupies positions `(t - 1 - s) * Q1 + 1 .. (t - 1 - s) * Q1 + Q` from front.
  let trialDec : Nat → Word → Word → Word → Word := fun s x c hist =>
    let rN := W.coinLen.eval x.length
    let qN := W.queryBound.eval x.length
    let q1N := Q1.eval x.length
    let c_s := (c.drop (s * rN)).take rN
    let h_s := (hist.drop ((t - 1 - s) * q1N + 1)).take qN
    W.decideOut (pairWord (pairWord x c_s) h_s)
  let combineTrials : Nat → Word → Word → Word → Word :=
    Nat.rec (fun _ _ _ => []) fun s ih x c hist =>
      let prev := ih x c hist
      if (decodeOptBool prev).isSome then prev
      else trialDec s x c hist
  let decO : Word → Word := fun p =>
    let xc := fstWord p
    combineTrials t (fstWord xc) (sndWord xc) (sndWord p)
  have hdecO : CorePolyTimeFn decO := by
    have htrial_core : ∀ s : Nat, CorePolyTimeFn (fun p =>
        trialDec s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)) := by
      intro s
      have hxc := core_fst
      have hhist := core_snd
      have hx := core_fst_of hxc
      have hc := core_snd_of hxc
      have hrU := core_comp (core_polyExpr_unary W.coinLen) hx
      have hqU := core_comp (core_polyExpr_unary W.queryBound) hx
      have hq1U := core_comp (core_polyExpr_unary Q1) hx
      have hcs := core_sliceChunk hc (core_unaryMul (core_const (unaryWord s)) hrU) hrU
      have hoff := core_consBit_of (core_unaryMul (core_const (unaryWord (t - 1 - s))) hq1U) true
      have hhs := core_sliceChunk hhist hoff hqU
      exact (core_comp W.decideOut_core (core_pair (core_pair hx hcs) hhs)).of_eq fun p => by
        simp only [trialDec, unaryWord_length, List.length_cons]
    have hcomb_core : ∀ k : Nat, CorePolyTimeFn (fun p =>
        combineTrials k (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)) := by
      intro k
      induction k with
      | zero => exact core_const []
      | succ s ih =>
          have hisSome := core_orBool (core_eq ih (core_const [true])) (core_eq ih (core_const [false]))
          exact (core_iteBool hisSome ih (htrial_core s)).of_eq fun p => by
            change (if (combineTrials s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p) == [true]) ||
                (combineTrials s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p) == [false])
              then combineTrials s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)
              else trialDec s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)) =
              (if (decodeOptBool (combineTrials s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p))).isSome
              then combineTrials s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)
              else trialDec s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p))
            cases combineTrials s (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p) with
            | nil => rfl
            | cons b bs =>
                cases bs with
                | nil => cases b <;> rfl
                | cons b' bs' => simp [decodeOptBool]
    exact hcomb_core t
  -- Exact transcript alignment lemma: after `s * Q1 + i` steps (`i ≤ Q`), the prefix of length `i`
  -- of `runOracleHist W.oracle nextQ x c (s * Q1 + i)` equals `runOracleHist W.oracle W.nextQuery x c_s i`!
  have hhist_align : ∀ (x c : Word) (s i : Nat), i ≤ W.queryBound.eval x.length →
      let rN := W.coinLen.eval x.length
      let q1N := Q1.eval x.length
      let c_s := (c.drop (s * rN)).take rN
      (runOracleHist W.oracle nextQ x c (s * q1N + i)).take i =
        runOracleHist W.oracle W.nextQuery x c_s i := by
    intro x c s i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        have hq1 : Q1.eval x.length = W.queryBound.eval x.length + 1 := rfl
        have hlt : i < W.queryBound.eval x.length := by omega
        have hlt1 : i < Q1.eval x.length := by omega
        have hlen : (runOracleHist W.oracle nextQ x c (s * Q1.eval x.length + i)).length =
            s * Q1.eval x.length + i := runOracleHist_length _ _ _ _ _
        have hdiv : (s * Q1.eval x.length + i) / Q1.eval x.length = s := by
          rw [Nat.mul_comm, Nat.mul_add_div (hQ1_pos x.length), Nat.div_eq_of_lt hlt1, Nat.add_zero]
        have hmod : (s * Q1.eval x.length + i) % Q1.eval x.length = i := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
        have hprev := ih (by omega)
        change (W.oracle (nextQ (pairWord (pairWord x c)
            (runOracleHist W.oracle nextQ x c (s * Q1.eval x.length + i)))) ::
          runOracleHist W.oracle nextQ x c (s * Q1.eval x.length + i)).take (i + 1) = _
        rw [List.take_succ_cons, hprev]
        simp only [nextQ, fstWord_pairWord, sndWord_pairWord, hlen, hdiv, hmod, hlt, ↓reduceIte,
          hprev, runOracleHist]
  -- Extract trial `s` (`s < t`) from the full `t * Q1` transcript!
  have hhist_slice : ∀ (x c : Word) (s : Nat), s < t →
      let rN := W.coinLen.eval x.length
      let qN := W.queryBound.eval x.length
      let q1N := Q1.eval x.length
      let c_s := (c.drop (s * rN)).take rN
      ((runOracleHist W.oracle nextQ x c (t * q1N)).drop ((t - 1 - s) * q1N + 1)).take qN =
        runOracleHist W.oracle W.nextQuery x c_s qN := by
    intro x c s hs
    have hdrop_hist : ∀ (a b : Nat),
        (runOracleHist W.oracle nextQ x c (a + b)).drop b =
          runOracleHist W.oracle nextQ x c a := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
          rw [show a + (b + 1) = (a + b) + 1 by omega, runOracleHist, List.drop_succ_cons]
          exact ih
    have hsplit : t * Q1.eval x.length =
        (s * Q1.eval x.length + W.queryBound.eval x.length) + ((t - 1 - s) * Q1.eval x.length + 1) := by
      have hq1 : Q1.eval x.length = W.queryBound.eval x.length + 1 := rfl
      have hs1 : s + 1 + (t - 1 - s) = t := by omega
      calc
        t * Q1.eval x.length = (s + 1 + (t - 1 - s)) * Q1.eval x.length := by rw [hs1]
        _ = s * Q1.eval x.length + Q1.eval x.length + (t - 1 - s) * Q1.eval x.length := by ring
        _ = (s * Q1.eval x.length + W.queryBound.eval x.length) +
              ((t - 1 - s) * Q1.eval x.length + 1) := by rw [hq1]; omega
    dsimp only
    rw [hsplit, hdrop_hist]
    exact hhist_align x c s (W.queryBound.eval x.length) le_rfl
  -- Characterize `combineTrials k`: returns `some b` iff some trial `s < k` returns `some b`!
  have hcomb_spec : ∀ (k : Nat) (x c : Word), k ≤ t →
      let hist := runOracleHist W.oracle nextQ x c (QA.eval x.length)
      (∀ b : Bool, decodeOptBool (combineTrials k x c hist) = some b →
        ∃ s < k, evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound x
          ((c.drop (s * W.coinLen.eval x.length)).take (W.coinLen.eval x.length)) = some b) ∧
      ((decodeOptBool (combineTrials k x c hist)).isNone = true ↔
        ∀ s < k, (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound x
          ((c.drop (s * W.coinLen.eval x.length)).take (W.coinLen.eval x.length))).isNone = true) := by
    intro k x c
    induction k with
    | zero =>
        intro _
        exact ⟨fun b hb => by simp [combineTrials, decodeOptBool] at hb,
          ⟨fun _ s hs => absurd hs (Nat.not_lt_zero _), fun _ => rfl⟩⟩
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have htrial_eq :
            decodeOptBool (trialDec k x c (runOracleHist W.oracle nextQ x c (QA.eval x.length))) =
            evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound x
              ((c.drop (k * W.coinLen.eval x.length)).take (W.coinLen.eval x.length)) := by
          simp only [trialDec, evalZPPNP, QA, PolyExpr.eval]
          rw [hhist_slice x c k hk]
        have hcomb_succ :
            combineTrials (k + 1) x c (runOracleHist W.oracle nextQ x c (QA.eval x.length)) =
            if (decodeOptBool (combineTrials k x c (runOracleHist W.oracle nextQ x c (QA.eval x.length)))).isSome
            then combineTrials k x c (runOracleHist W.oracle nextQ x c (QA.eval x.length))
            else trialDec k x c (runOracleHist W.oracle nextQ x c (QA.eval x.length)) := rfl
        constructor
        · intro b hb
          rw [hcomb_succ] at hb
          cases hp : decodeOptBool (combineTrials k x c (runOracleHist W.oracle nextQ x c (QA.eval x.length))) with
          | some b0 =>
              simp only [hp, Option.isSome_some, ↓reduceIte] at hb
              cases hb
              rcases hih.1 b hp with ⟨s, hsk, hs⟩
              exact ⟨s, by omega, hs⟩
          | none =>
              simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb
              rw [htrial_eq] at hb
              exact ⟨k, Nat.lt_succ_self k, hb⟩
        · rw [hcomb_succ]
          cases hp : decodeOptBool (combineTrials k x c (runOracleHist W.oracle nextQ x c (QA.eval x.length))) with
          | some b0 =>
              simp only [hp, Option.isSome_some, ↓reduceIte, Option.isNone_some,
                Bool.false_eq_true, false_iff]
              intro hall
              rcases hih.1 b0 hp with ⟨s, hsk, hs⟩
              have hnone := hall s (by omega)
              rw [hs] at hnone; cases hnone
          | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, htrial_eq]
              have hprev_all : ∀ s < k,
                  (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound x
                    ((c.drop (s * W.coinLen.eval x.length)).take (W.coinLen.eval x.length))).isNone = true :=
                hih.2.mp (by simp [hp])
              constructor
              · intro hkN s hs
                rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
                · exact hprev_all s hlt
                · exact hkN
              · intro hall
                exact hall k (Nat.lt_succ_self k)
  -- Product independence for `k` independent coin chunks!
  have hprod_none : ∀ (x : Word) (k : Nat),
      acceptFrac (fun u c =>
        decide (∀ s : Fin k,
          (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u
            ((c.drop (s.val * W.coinLen.eval u.length)).take (W.coinLen.eval u.length))).isNone = true))
        x (k * W.coinLen.eval x.length) =
      (acceptFrac (fun u c =>
        (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u c).isNone)
        x (W.coinLen.eval x.length)) ^ k := by
    intro x k
    induction k with
    | zero =>
        rw [Nat.zero_mul, pow_zero]
        exact acceptFrac_independent_of_coin (b := true) fun _ _ => by simp
    | succ k ih =>
        set rN := W.coinLen.eval x.length
        have hmul : (k + 1) * rN = rN + k * rN := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hmul]
        have hsplit :
            acceptFrac (fun u c =>
              decide (∀ s : Fin (k + 1),
                (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u
                  ((c.drop (s.val * W.coinLen.eval u.length)).take (W.coinLen.eval u.length))).isNone = true))
              x (rN + k * rN) =
            acceptFrac (fun u c =>
              (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u (c.take rN)).isNone &&
              decide (∀ s : Fin k,
                (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u
                  (((c.drop rN).drop (s.val * W.coinLen.eval u.length)).take (W.coinLen.eval u.length))).isNone = true))
              x (rN + k * rN) := by
          refine acceptFrac_congr fun c _ => ?_
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.and_eq_true]
          constructor
          · intro hall
            refine ⟨by simpa using hall 0, fun s => ?_⟩
            have h := hall s.succ
            simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm, rN] using h
          · rintro ⟨h0, htl⟩ s
            refine Fin.cases ?_ (fun s' => ?_) s
            · simpa using h0
            · have h := htl s'
              simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm, rN] using h
        rw [hsplit, acceptFrac_prod_indep
          (fun u c => (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u c).isNone)
          (fun u c => decide (∀ s : Fin k,
            (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u
              ((c.drop (s.val * W.coinLen.eval u.length)).take (W.coinLen.eval u.length))).isNone = true))
          x rN (k * rN), ih, pow_succ']
  refine ⟨W.oracle, rA, QA, nextQ, decO, W.oracle_inNP, hnextQ, hdecO, ?_, ?_⟩
  · intro x c hc b hb
    simp only [evalZPPNP, decO, fstWord_pairWord, sndWord_pairWord] at hb
    rcases (hcomb_spec t x c le_rfl).1 b hb with ⟨s, hst, hs⟩
    have hcsLen : ((c.drop (s * W.coinLen.eval x.length)).take (W.coinLen.eval x.length)).length =
        W.coinLen.eval x.length := by
      have hs_le : s * W.coinLen.eval x.length + W.coinLen.eval x.length ≤ t * W.coinLen.eval x.length := by
        calc
          _ = (s + 1) * W.coinLen.eval x.length := by ring
          _ ≤ t * W.coinLen.eval x.length := Nat.mul_le_mul_right _ hst
      simp only [List.length_take, List.length_drop, hc, rA, PolyExpr.eval]
      omega
    exact W.never_lies x _ hcsLen b hs
  · intro x
    have hcongr :
        acceptFrac (fun u c => (evalZPPNP W.oracle nextQ decO QA u c).isNone) x (rA.eval x.length) =
        acceptFrac (fun u c =>
          decide (∀ s : Fin t,
            (evalZPPNP W.oracle W.nextQuery W.decideOut W.queryBound u
              ((c.drop (s.val * W.coinLen.eval u.length)).take (W.coinLen.eval u.length))).isNone = true))
          x (t * W.coinLen.eval x.length) := by
      refine acceptFrac_congr fun c _ => ?_
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [evalZPPNP, decO, fstWord_pairWord, sndWord_pairWord]
      rw [(hcomb_spec t x c le_rfl).2]
      exact ⟨fun h s => h s.val s.isLt, fun h s hs => h ⟨s, hs⟩⟩
    rw [hcongr, hprod_none x t]
    exact pow_le_pow_left₀ (acceptFrac_nonneg _ _ _) (W.none_prob_le x) t

end PNP.Cai01SymAltAndZPPNPCore
