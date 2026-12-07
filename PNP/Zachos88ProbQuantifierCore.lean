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
# Zachos (1988) Core: Concrete Finite-Coin Probabilistic Quantifiers and Operator Calculus

This module establishes the concrete complexity-theoretic foundation for Stathis Zachos,
*"Probabilistic quantifiers and games"*, *Journal of Computer and System Sciences* **36**(3):433–451
(June 1988, `doi:10.1016/0022-0000(88)90037-2`).

## Contents

1. **Concrete Polynomial Expressions and Word Combinators (`Section 1`):**
   - `PolyBound` (general polynomial upper bounds) and `PolyExpr` (concrete syntactic polynomials
     over `Nat` closed under constants, input length, addition, multiplication, exponentiation,
     composition, and self-delimiting `pairWord` lengths).
   - Certified `CorePolyTimeFn` combinators (`core_polyExpr_unary`, `core_notBool`, `core_andBool`,
     `core_orBool`, `core_revWord`, `core_xorWords`, `core_sliceChunk`) over the pure functional
     `WordExpr` model, which is provably equivalent to physical clocked `BinaryMachine` polynomial
     time.
2. **Exact Finite-Coin Probability Calculus (`Section 2`):**
   - Canonical bijection between `Fin (2 ^ r)` and length-`r` binary words `{0,1}^r`
     (`wordOfFin`, `finOfWord`), product-space concatenation bijection (`splitFin`, `joinFin`),
     and coordinatewise XOR-shift bijection (`xorFin`).
   - Exact rational acceptance probability `acceptFrac R x r : ℚ` over `Fin (2 ^ r)`, with
     exact laws for complement (`acceptFrac_not`), monotonicity (`acceptFrac_mono`),
     coin-independence (`acceptFrac_independent_of_coin`), XOR-shift invariance
     (`acceptFrac_xor_invariant`), finite union bound (`acceptFrac_union_bound`), exact
     Fubini/total-probability factorization (`acceptFrac_fubini`), and prefix-projection
     invariance (`acceptFrac_take_prefix`).
3. **Zachos Quantifier Operators and Complexity Classes (`Section 3`):**
   - Concrete deterministic polynomial time `PClass` (proved equivalent to physical
     `SecondOrderBoundedArith.InBM_P` and `ClockedAlternationCore.InBM_P`), together with the
     operator calculus `ComplOp` (`co-`), `ExistsOp` (`∃·`), `ForallOp` (`∀·`), `BPOp` (`BP·`),
     `ProbQuantOverwhelming`, and `OverwhelmingOp` (`∃⁺·`).
   - Concrete classes `NPClass`, `CoNPClass`, `BPPClass`, `AMClass`, `CoAMClass`, `MAClass`,
     `SigmaK`, `PiK`, `PHClass`, and constant-round Arthur–Merlin hierarchy `AMRound`.
4. **Pullback Closure, Complement Dualities, and Base Inclusions (`Section 4`):**
   - `ClosedUnderPolyPullback` proved inductively for `PClass`, `ComplOp`, `ExistsOp`,
     `ForallOp`, `BPOp`, `OverwhelmingOp`, `SigmaK`, `PiK`, and `AMRound`.
   - Operator monotonicity, exact De Morgan / complement dualities (`co-(BP·𝒞) = BP·(co-𝒞)`,
     `co-(∃⁺·𝒞) = ∃⁺·(co-𝒞)`, `co-BPP = BPP`, `co-AM = BP·co-NP`), `∃⁺·𝒞 ⊆ BP·𝒞`, and base
     inclusions `P ⊆ BPP ⊆ MA`, `NP ⊆ MA`, `NP ⊆ AM`, and `co-NP ⊆ co-AM`.
-/

set_option autoImplicit false

namespace PNP.Zachos88ProbQuantifierCore

open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord pairWord_length
  unpairWord_pairWord fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyWitness CorePolyTimeFn core_id core_const core_consBit
  core_headBit core_tailW core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of
  core_isNil_of core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded core_unaryLenMul core_polyBudget)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_clockedInBM_P)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryWord_inj
  core_loopN_bounded dropUnaryW dropUnaryW_eq core_dropUnaryW takeUnaryW takeUnaryW_eq
  core_takeUnaryW unaryLeW unaryLeW_eq core_unaryLeW)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-- Boolean decision language on binary words. -/
abbrev Lang := Word → Bool

/-- A complexity class of Boolean languages. -/
abbrev CompClass := Lang → Prop

/-! ## Section 1: Concrete Polynomial Expressions and Certified Word Combinators -/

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

/-- Evaluation of `PolyExpr.stdBound c d`. -/
@[simp]
theorem PolyExpr.eval_stdBound (c d n : Nat) :
    (PolyExpr.stdBound c d).eval n = c * (n + 1) ^ d := by
  simp [PolyExpr.stdBound, PolyExpr.eval]

/-- Every `PolyExpr` is monotone in `n : Nat`. -/
theorem PolyExpr.eval_mono (p : PolyExpr) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p with
  | const k => exact Nat.le_refl k
  | var => exact h
  | add p₁ p₂ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | mul p₁ p₂ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂

/-- Elementary domination `(n + 1)^d ≤ 2^d * n^d + 2^d`. -/
theorem succ_pow_le_two_pow (d n : Nat) :
    (n + 1) ^ d ≤ 2 ^ d * n ^ d + 2 ^ d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [Nat.zero_add, Nat.one_pow]
    omega
  · have hle : n + 1 ≤ 2 * n := by omega
    have hp : (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left hle d
    rw [Nat.mul_pow] at hp
    exact le_trans hp (Nat.le_add_right _ _)

/-- Every `PolyBound` function is dominated by `c * (n + 1)^d`, and conversely. -/
theorem polyBound_iff_std (f : Nat → Nat) :
    PolyBound f ↔ ∃ c d : Nat, ∀ n : Nat, f n ≤ c * (n + 1) ^ d := by
  constructor
  · rintro ⟨c, d, h⟩
    refine ⟨2 * c, d, fun n => ?_⟩
    have hn1 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ n) d
    have h1 : 1 ≤ (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
    have hle1 : c * n ^ d ≤ c * (n + 1) ^ d := Nat.mul_le_mul_left c hn1
    have hle2 : c ≤ c * (n + 1) ^ d := by simpa using Nat.mul_le_mul_left c h1
    calc
      f n ≤ c * n ^ d + c := h n
      _ ≤ c * (n + 1) ^ d + c * (n + 1) ^ d := Nat.add_le_add hle1 hle2
      _ = 2 * c * (n + 1) ^ d := by ring
  · rintro ⟨c, d, h⟩
    refine ⟨c * 2 ^ d, d, fun n => ?_⟩
    calc
      f n ≤ c * (n + 1) ^ d := h n
      _ ≤ c * (2 ^ d * n ^ d + 2 ^ d) := Nat.mul_le_mul_left c (succ_pow_le_two_pow d n)
      _ = (c * 2 ^ d) * n ^ d + c * 2 ^ d := by ring

private theorem polyExpr_le_std (p : PolyExpr) :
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
      have hpos : 1 ≤ n + 1 := Nat.succ_pos n
      have hp1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
        Nat.pow_le_pow_right hpos (Nat.le_max_left d₁ d₂)
      have hp2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
        Nat.pow_le_pow_right hpos (Nat.le_max_right d₁ d₂)
      calc
        p₁.eval n + p₂.eval n ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ :=
          Nat.add_le_add (h₁ n) (h₂ n)
        _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left c₁ hp1) (Nat.mul_le_mul_left c₂ hp2)
        _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := (Nat.add_mul c₁ c₂ _).symm
  | mul p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, d₁, h₁⟩
      rcases ih₂ with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
      calc
        p₁.eval n * p₂.eval n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) :=
          Nat.mul_le_mul (h₁ n) (h₂ n)
        _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by
          rw [Nat.pow_add]; ring

/-- Every `PolyExpr.eval` satisfies `PolyBound`. -/
theorem PolyExpr.polyBound (p : PolyExpr) : PolyBound p.eval :=
  (polyBound_iff_std p.eval).mpr (polyExpr_le_std p)

/-- Every `PolyBound` function is dominated by a concrete `PolyExpr`. -/
theorem exists_polyExpr_ge_of_polyBound {f : Nat → Nat} (hf : PolyBound f) :
    ∃ p : PolyExpr, ∀ n : Nat, f n ≤ p.eval n := by
  rcases hf with ⟨c, d, h⟩
  refine ⟨.add (.mul (.const c) ((PolyExpr.var).pow d)) (.const c), fun n => ?_⟩
  simpa [PolyExpr.eval] using h n

/-- Constant functions are polynomially bounded. -/
theorem polyBound_const (k : Nat) : PolyBound (fun _ => k) :=
  ⟨k, 0, fun _ => by simp⟩

/-- Sum of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  rw [polyBound_iff_std] at hf hg ⊢
  rcases hf with ⟨c₁, d₁, h₁⟩
  rcases hg with ⟨c₂, d₂, h₂⟩
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have hpos : 1 ≤ n + 1 := Nat.succ_pos n
  calc
    f n + g n ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ := Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
      Nat.add_le_add (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)))
        (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)))
    _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := (Nat.add_mul c₁ c₂ _).symm

/-- Product of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  rw [polyBound_iff_std] at hf hg ⊢
  rcases hf with ⟨c₁, d₁, h₁⟩
  rcases hg with ⟨c₂, d₂, h₂⟩
  refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
  calc
    f n * g n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring

/-- Converts any `CorePolyTimeFn` output to its unary length encoding `unaryWord (f x).length`. -/
theorem core_toUnaryLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryWord (f x).length) := by
  have h := core_unaryLenMul hf (core_const [true])
  exact h.of_eq fun x => by
    simp only [unaryWord, List.length_singleton, Nat.mul_one]

/-- Every syntactic polynomial `p : PolyExpr` has `fun x => unaryWord (p.eval x.length)` in
`CorePolyTimeFn`. -/
theorem core_polyExpr_unary (p : PolyExpr) :
    CorePolyTimeFn (fun x : Word => unaryWord (p.eval x.length)) := by
  induction p with
  | const k =>
      exact core_const (unaryWord k)
  | var =>
      exact core_toUnaryLen core_id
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

private theorem repeat_succ_left {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_succ_left f n x)

private def revStep (st : Word) : Word :=
  let rem := fstWord st
  let acc := sndWord st
  if rem.isEmpty then st else pairWord rem.tail (rem.headD false :: acc)

private theorem repeat_revStep : ∀ (n : Nat) (rem acc : Word),
    rem.length = n →
    Nat.repeat revStep n (pairWord rem acc) = pairWord [] (rem.reverseAux acc)
  | 0, [], acc, _ => rfl
  | 0, _ :: _, _, h => by simp at h
  | _ + 1, [], _, h => by simp at h
  | n + 1, b :: bs, acc, h => by
      have hstep : revStep (pairWord (b :: bs) acc) = pairWord bs (b :: acc) := by
        simp [revStep, fstWord_pairWord, sndWord_pairWord]
      rw [repeat_succ_left, hstep]
      exact repeat_revStep n bs (b :: acc) (Nat.succ.inj h)

/-- Reverses a word in `CorePolyTimeFn`. -/
theorem core_revWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) := by
  rcases hf with ⟨wf⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  have hcons := core_iteBool (core_headDefFalse hrem)
    (core_consBit_of hacc true) (core_consBit_of hacc false)
  have hstep : CorePolyTimeFn (fun p => revStep (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst (core_pair (core_tailW_of hrem) hcons)).of_eq fun p => by
      simp only [revStep]
      cases h : (fstWord (fstWord (sndWord p))).isEmpty with
      | true => rfl
      | false =>
          cases (fstWord (fstWord (sndWord p))).headD false <;> rfl
  have hloop := @core_loopN_bounded f (fun u => pairWord (f u) []) (fun st _ => revStep st)
    ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u st => ∃ rem acc, st = pairWord rem acc ∧ rem.length + acc.length = (f u).length)
    (2 * wf.coeff + 1) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u st hinv => by
      rcases hinv with ⟨rem, acc, rfl, hlen⟩
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have hf_le := wf.len_le u
      have hbd : (pairWord rem acc).length ≤ (2 * wf.coeff + 1) * (u.length + 1) ^ wf.deg := by
        rw [pairWord_length]
        have h1' : 2 * rem.length + acc.length ≤ 2 * (wf.coeff * (u.length + 1) ^ wf.deg) := by omega
        calc
          2 * rem.length + acc.length + 1
              ≤ 2 * (wf.coeff * (u.length + 1) ^ wf.deg) + 1 := by omega
          _ ≤ 2 * wf.coeff * (u.length + 1) ^ wf.deg + (u.length + 1) ^ wf.deg := by
              rw [Nat.mul_assoc]; omega
          _ = (2 * wf.coeff + 1) * (u.length + 1) ^ wf.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], acc, by simp [revStep, fstWord_pairWord], hlen⟩
      | cons b bs =>
          refine ⟨bs, b :: acc, by simp [revStep, fstWord_pairWord, sndWord_pairWord], ?_⟩
          simp only [List.length_cons] at hlen ⊢; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [repeat_revStep (f u).length (f u) [] rfl, sndWord_pairWord]
    rfl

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
          simp only [xorWords, List.zipWith_cons_cons, Bool.xor_comm]
          congr 1
          exact ih ys

/-- Coordinatewise XOR is associative. -/
theorem xorWords_assoc (a b c : Word) : xorWords (xorWords a b) c = xorWords a (xorWords b c) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
          cases c with
          | nil => rfl
          | cons z zs =>
              simp only [xorWords, List.zipWith_cons_cons, Bool.xor_assoc]
              congr 1
              exact ih ys zs

/-- Right cancellation for equal-length `xorWords`. -/
theorem xorWords_right_cancel {a b : Word} (h : a.length = b.length) :
    xorWords (xorWords a b) b = a := by
  induction a generalizing b with
  | nil => cases b <;> simp [xorWords] at h ⊢
  | cons x xs ih =>
      cases b with
      | nil => cases h
      | cons y ys =>
          simp only [xorWords, List.zipWith_cons_cons, Bool.xor_assoc, bne_self_eq_false,
            Bool.xor_false]
          congr 1
          exact ih (Nat.succ.inj h)

/-- Left cancellation for equal-length `xorWords`. -/
theorem xorWords_left_cancel {a b : Word} (h : a.length = b.length) :
    xorWords a (xorWords a b) = b := by
  rw [xorWords_comm a (xorWords a b), xorWords_comm a b]
  exact xorWords_right_cancel h.symm

/-- `xorWords` distributes over equal-length concatenation. -/
theorem xorWords_append {a₁ a₂ b₁ b₂ : Word} (h : a₁.length = b₁.length) :
    xorWords (a₁ ++ a₂) (b₁ ++ b₂) = xorWords a₁ b₁ ++ xorWords a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
      cases b₁ with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      cases b₁ with
      | nil => cases h
      | cons y ys =>
          simp only [List.cons_append, xorWords, List.zipWith_cons_cons]
          congr 1
          exact ih (Nat.succ.inj h)

private def xorStep (st : Word) : Word :=
  let ab := fstWord st
  let a := fstWord ab
  let b := sndWord ab
  let rev := sndWord st
  if a.isEmpty || b.isEmpty then st
  else pairWord (pairWord a.tail b.tail) (xor (a.headD false) (b.headD false) :: rev)

private theorem repeat_xorStep : ∀ (n : Nat) (a b rev : Word),
    a.length ≤ n →
    Nat.repeat xorStep n (pairWord (pairWord a b) rev) =
      pairWord (pairWord (a.drop (min a.length b.length)) (b.drop (min a.length b.length)))
        ((xorWords a b).reverseAux rev)
  | 0, a, b, rev, ha => by
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha)
      subst ha0; rfl
  | n + 1, a, b, rev, ha => by
      cases a with
      | nil =>
          have hfix : xorStep (pairWord (pairWord [] b) rev) = pairWord (pairWord [] b) rev := by
            simp [xorStep, fstWord_pairWord, sndWord_pairWord]
          rw [repeat_succ_left, hfix]
          simpa [xorWords] using repeat_xorStep n [] b rev (Nat.zero_le n)
      | cons x xs =>
          cases b with
          | nil =>
              have hfix : xorStep (pairWord (pairWord (x :: xs) []) rev) =
                  pairWord (pairWord (x :: xs) []) rev := by
                simp [xorStep, fstWord_pairWord, sndWord_pairWord]
              rw [repeat_succ_left, hfix]
              have hrep : ∀ k : Nat, Nat.repeat xorStep k (pairWord (pairWord (x :: xs) []) rev) =
                  pairWord (pairWord (x :: xs) []) rev := by
                intro k; induction k with
                | zero => rfl
                | succ k ih => rw [repeat_succ_left, hfix, ih]
              rw [hrep n]
              simp [xorWords]
          | cons y ys =>
              have hstep : xorStep (pairWord (pairWord (x :: xs) (y :: ys)) rev) =
                  pairWord (pairWord xs ys) (xor x y :: rev) := by
                simp [xorStep, fstWord_pairWord, sndWord_pairWord]
              rw [repeat_succ_left, hstep]
              simp only [List.length_cons] at ha
              rw [repeat_xorStep n xs ys (xor x y :: rev) (Nat.le_of_succ_le_succ ha)]
              simp [xorWords, Nat.succ_min_succ]

/-- Coordinatewise XOR of two `CorePolyTimeFn` words is in `CorePolyTimeFn`. -/
theorem core_xorWords {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => xorWords (f u) (g u)) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  have hst := core_fst_of core_snd
  have hab := core_fst_of hst
  have ha := core_fst_of hab
  have hb := core_snd_of hab
  have hrev := core_snd_of hst
  have hbit := core_xorBool (core_headDefFalse ha) (core_headDefFalse hb)
  have hcons := core_iteBool hbit (core_consBit_of hrev true) (core_consBit_of hrev false)
  have hcond := core_orBool (core_isNil_of ha) (core_isNil_of hb)
  have hstep : CorePolyTimeFn (fun p => xorStep (fstWord (sndWord p))) :=
    (core_iteBool hcond hst
      (core_pair (core_pair (core_tailW_of ha) (core_tailW_of hb)) hcons)).of_eq fun p => by
        simp only [xorStep]
        cases h1 : (fstWord (fstWord (fstWord (sndWord p)))).isEmpty <;>
          cases h2 : (sndWord (fstWord (fstWord (sndWord p)))).isEmpty <;>
          simp only [Bool.or_true, Bool.or_false, ↓reduceIte]
        cases xor ((fstWord (fstWord (fstWord (sndWord p)))).headD false)
            ((sndWord (fstWord (fstWord (sndWord p)))).headD false) <;> rfl
  let cB := 5 * wf.coeff + 2 * wg.coeff + 4
  let kB := max wf.deg wg.deg
  have hloop := @core_loopN_bounded f (fun u => pairWord (pairWord (f u) (g u)) [])
    (fun st _ => xorStep st) ⟨wf⟩ (core_pair (core_pair ⟨wf⟩ ⟨wg⟩) (core_const [])) hstep
    (fun u st => ∃ a b rev, st = pairWord (pairWord a b) rev ∧
      a.length + rev.length ≤ (f u).length ∧ b.length ≤ (g u).length)
    cB kB
    (fun u => ⟨f u, g u, [], rfl, by simp, Nat.le_refl _⟩)
    (fun u st hinv => by
      rcases hinv with ⟨a, b, rev, rfl, har, hbl⟩
      have hpos : 1 ≤ u.length + 1 := Nat.succ_pos u.length
      have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.pow_pos hpos
      have hf_le : (f u).length ≤ wf.coeff * (u.length + 1) ^ kB :=
        le_trans (wf.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (le_max_left _ _)))
      have hg_le : (g u).length ≤ wg.coeff * (u.length + 1) ^ kB :=
        le_trans (wg.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (le_max_right _ _)))
      have hbd : (pairWord (pairWord a b) rev).length ≤ cB * (u.length + 1) ^ kB := by
        simp only [pairWord_length]
        have hlen1 : 4 * a.length + rev.length ≤ 5 * (wf.coeff * (u.length + 1) ^ kB) := by omega
        have hlen2 : 2 * b.length ≤ 2 * (wg.coeff * (u.length + 1) ^ kB) := by omega
        have h3 : 3 ≤ 4 * (u.length + 1) ^ kB := by omega
        calc
          2 * (2 * a.length + b.length + 1) + rev.length + 1
              = (4 * a.length + rev.length) + 2 * b.length + 3 := by ring
          _ ≤ 5 * (wf.coeff * (u.length + 1) ^ kB) + 2 * (wg.coeff * (u.length + 1) ^ kB) +
                4 * (u.length + 1) ^ kB := by omega
          _ = cB * (u.length + 1) ^ kB := by dsimp only [cB]; ring
      refine ⟨hbd, ?_⟩
      cases a with
      | nil =>
          exact ⟨[], b, rev, by simp [xorStep, fstWord_pairWord, sndWord_pairWord], har, hbl⟩
      | cons x xs =>
          cases b with
          | nil =>
              exact ⟨x :: xs, [], rev, by simp [xorStep, fstWord_pairWord, sndWord_pairWord],
                har, hbl⟩
          | cons y ys =>
              refine ⟨xs, ys, xor x y :: rev,
                by simp [xorStep, fstWord_pairWord, sndWord_pairWord], ?_, ?_⟩
              · simp only [List.length_cons] at har ⊢; omega
              · simp only [List.length_cons] at hbl; omega)
  exact (core_revWord (core_snd_of hloop)).of_eq fun u => by
    rw [repeat_xorStep (f u).length (f u) (g u) [] (Nat.le_refl _), sndWord_pairWord]
    change (xorWords (f u) (g u)).reverse.reverse = xorWords (f u) (g u)
    exact List.reverse_reverse _

/-- Extracts the `j`-th contiguous chunk of length `r` from `w`. -/
def sliceChunk (w : Word) (r j : Nat) : Word :=
  (w.drop (j * r)).take r

/-- Length of `sliceChunk w r j` when `(j + 1) * r ≤ w.length`. -/
theorem sliceChunk_length {w : Word} {r j : Nat} (h : (j + 1) * r ≤ w.length) :
    (sliceChunk w r j).length = r := by
  simp only [sliceChunk, List.length_take, List.length_drop]
  have : r ≤ w.length - j * r := by
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  exact Nat.min_eq_left this

/-- `sliceChunk` in `CorePolyTimeFn` given unary chunk-size and chunk-index functions. -/
theorem core_sliceChunk {wFn rFn jFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hr : CorePolyTimeFn rFn) (hj : CorePolyTimeFn jFn) :
    CorePolyTimeFn (fun u => sliceChunk (wFn u) (rFn u).length (jFn u).length) := by
  have hmul : CorePolyTimeFn (fun u => unaryWord ((jFn u).length * (rFn u).length)) :=
    (core_unaryLenMul hj hr).of_eq fun _ => rfl
  have hdrop := core_dropUnaryW hmul hw
  have htake := core_takeUnaryW hr hdrop
  exact htake.of_eq fun u => by
    simp only [takeUnaryW_eq, dropUnaryW_eq, unaryWord_length, sliceChunk]

/-! ## Section 2: Finite-Coin Bijections (`Fin (2 ^ r)` ↔ `{0,1}^r`) and `acceptFrac` -/

/-- Decodes `i : Fin (2 ^ r)` into its little-endian length-`r` binary word. -/
def wordOfFin (r : Nat) (i : Fin (2 ^ r)) : Word :=
  List.ofFn (fun j : Fin r => i.val.testBit j.val)

/-- Length of `wordOfFin r i` is always `r`. -/
@[simp]
theorem wordOfFin_length (r : Nat) (i : Fin (2 ^ r)) :
    (wordOfFin r i).length = r := by
  simp [wordOfFin]

/-- Little-endian binary integer value of a Boolean word. -/
def natOfWord : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfWord bs

/-- `natOfWord w` is strictly below `2 ^ w.length`. -/
theorem natOfWord_lt (w : Word) : natOfWord w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      simp only [natOfWord, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Encodes a word `w` of length `r` into `Fin (2 ^ r)`. -/
def finOfWord (r : Nat) (w : Word) (hw : w.length = r) : Fin (2 ^ r) :=
  ⟨natOfWord w, hw ▸ natOfWord_lt w⟩

/-- Bit `j` of `natOfWord w` is the `j`-th bit of `w` (defaulting to `false` past `w.length`). -/
theorem natOfWord_testBit (w : Word) (j : Nat) :
    (natOfWord w).testBit j = w.getD j false := by
  induction w generalizing j with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      cases j with
      | zero =>
          cases b <;> simp [natOfWord, Nat.testBit_zero]
      | succ k =>
          rw [Nat.testBit_succ]
          have hdiv : ((if b then 1 else 0) + 2 * natOfWord bs) / 2 = natOfWord bs := by
            cases b with
            | false => simp
            | true => simp; omega
          simp only [natOfWord, hdiv, ih k, List.getD_cons_succ]

/-- `wordOfFin` is a left inverse to `finOfWord`. -/
@[simp]
theorem wordOfFin_finOfWord (r : Nat) (w : Word) (hw : w.length = r) :
    wordOfFin r (finOfWord r w hw) = w := by
  apply List.ext_getElem
  · simp [wordOfFin, hw]
  · intro j hj1 hj2
    simp only [wordOfFin, List.getElem_ofFn, finOfWord, natOfWord_testBit]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]

/-- `finOfWord` is a left inverse to `wordOfFin`. -/
@[simp]
theorem finOfWord_wordOfFin (r : Nat) (i : Fin (2 ^ r)) :
    finOfWord r (wordOfFin r i) (wordOfFin_length r i) = i := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [finOfWord, natOfWord_testBit]
  by_cases hj : j < r
  · have hlen : j < (wordOfFin r i).length := by simp [hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    simp [wordOfFin]
  · have hge : (wordOfFin r i).length ≤ j := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    simp only [Option.getD_none]
    have hlt : i.val < 2 ^ j := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

/-- `wordOfFin r` is injective. -/
theorem wordOfFin_injective (r : Nat) : Function.Injective (wordOfFin r) := by
  intro i₁ i₂ h
  have h1 := congrArg (fun w : { w : Word // w.length = r } => finOfWord r w.1 w.2)
    (Subtype.ext h : (⟨wordOfFin r i₁, wordOfFin_length r i₁⟩ : { w : Word // w.length = r }) =
      ⟨wordOfFin r i₂, wordOfFin_length r i₂⟩)
  simpa only [finOfWord_wordOfFin] using h1

/-- Every length-`r` word is in the image of `wordOfFin r`. -/
theorem wordOfFin_surjective (r : Nat) (w : Word) (hw : w.length = r) :
    ∃ i : Fin (2 ^ r), wordOfFin r i = w :=
  ⟨finOfWord r w hw, wordOfFin_finOfWord r w hw⟩

/-- `natOfWord` turns word concatenation into radix-`2^|w₁|` combination. -/
theorem natOfWord_append (w₁ w₂ : Word) :
    natOfWord (w₁ ++ w₂) = natOfWord w₁ + 2 ^ w₁.length * natOfWord w₂ := by
  induction w₁ with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      simp only [List.cons_append, natOfWord, ih, List.length_cons, Nat.pow_succ]
      ring

/-- Joins a pair of coin indices into a concatenated coin index in `Fin (2 ^ (r₁ + r₂))`. -/
def joinFin (r₁ r₂ : Nat) (p : Fin (2 ^ r₁) × Fin (2 ^ r₂)) : Fin (2 ^ (r₁ + r₂)) :=
  ⟨p.1.val + 2 ^ r₁ * p.2.val, by
    rw [Nat.pow_add]
    have h1 := p.1.isLt
    have h2 : p.2.val + 1 ≤ 2 ^ r₂ := p.2.isLt
    calc
      p.1.val + 2 ^ r₁ * p.2.val < 2 ^ r₁ + 2 ^ r₁ * p.2.val := by omega
      _ = 2 ^ r₁ * (p.2.val + 1) := by ring
      _ ≤ 2 ^ r₁ * 2 ^ r₂ := Nat.mul_le_mul_left _ h2⟩

/-- Splits a concatenated coin index in `Fin (2 ^ (r₁ + r₂))` into `Fin (2 ^ r₁) × Fin (2 ^ r₂)`. -/
def splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) : Fin (2 ^ r₁) × Fin (2 ^ r₂) :=
  (⟨i.val % 2 ^ r₁, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩,
   ⟨i.val / 2 ^ r₁, by
     rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
     simpa [Nat.pow_add, Nat.mul_comm] using i.isLt⟩)

/-- `splitFin` is a left inverse to `joinFin`. -/
@[simp]
theorem splitFin_joinFin (r₁ r₂ : Nat) (p : Fin (2 ^ r₁) × Fin (2 ^ r₂)) :
    splitFin r₁ r₂ (joinFin r₁ r₂ p) = p := by
  rcases p with ⟨i₁, i₂⟩
  ext
  · simp [splitFin, joinFin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₁.isLt]
  · simp [splitFin, joinFin, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)),
      Nat.div_eq_of_lt i₁.isLt]

/-- `joinFin` is a left inverse to `splitFin`. -/
@[simp]
theorem joinFin_splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) :
    joinFin r₁ r₂ (splitFin r₁ r₂ i) = i := by
  ext
  simp only [joinFin, splitFin]
  rw [Nat.mod_add_div]

/-- `wordOfFin` maps `joinFin` to exact word concatenation. -/
theorem wordOfFin_joinFin (r₁ r₂ : Nat) (i₁ : Fin (2 ^ r₁)) (i₂ : Fin (2 ^ r₂)) :
    wordOfFin (r₁ + r₂) (joinFin r₁ r₂ (i₁, i₂)) = wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂ := by
  have hlen : (wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂).length = r₁ + r₂ := by simp
  have hval : finOfWord (r₁ + r₂) (wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂) hlen =
      joinFin r₁ r₂ (i₁, i₂) := by
    apply Fin.ext
    simp only [finOfWord, joinFin, natOfWord_append, wordOfFin_length]
    have hv1 : natOfWord (wordOfFin r₁ i₁) = i₁.val :=
      congrArg Fin.val (finOfWord_wordOfFin r₁ i₁)
    have hv2 : natOfWord (wordOfFin r₂ i₂) = i₂.val :=
      congrArg Fin.val (finOfWord_wordOfFin r₂ i₂)
    rw [hv1, hv2]
  rw [← hval, wordOfFin_finOfWord]

/-- Canonical equivalence between `Fin (2 ^ (r₁ + r₂))` and `Fin (2 ^ r₁) × Fin (2 ^ r₂)`. -/
def concatFinEquiv (r₁ r₂ : Nat) : Fin (2 ^ (r₁ + r₂)) ≃ Fin (2 ^ r₁) × Fin (2 ^ r₂) where
  toFun := splitFin r₁ r₂
  invFun := joinFin r₁ r₂
  left_inv := joinFin_splitFin r₁ r₂
  right_inv := splitFin_joinFin r₁ r₂

/-- XOR shift on `Fin (2 ^ r)` by a fixed length-`r` shift word `s`. -/
def xorFin (r : Nat) (s : Word) (hs : s.length = r) (i : Fin (2 ^ r)) : Fin (2 ^ r) :=
  finOfWord r (xorWords (wordOfFin r i) s) (by simp [hs])

/-- `wordOfFin` intertwines `xorFin` with `xorWords`. -/
@[simp]
theorem wordOfFin_xorFin (r : Nat) (s : Word) (hs : s.length = r) (i : Fin (2 ^ r)) :
    wordOfFin r (xorFin r s hs i) = xorWords (wordOfFin r i) s :=
  wordOfFin_finOfWord r _ _

/-- `xorFin r s hs` is an involution on `Fin (2 ^ r)`. -/
theorem xorFin_involutive (r : Nat) (s : Word) (hs : s.length = r) :
    Function.Involutive (xorFin r s hs) := by
  intro i
  apply wordOfFin_injective r
  rw [wordOfFin_xorFin, wordOfFin_xorFin]
  exact xorWords_right_cancel (by simp [hs])

/-- Exact equivalence on `Fin (2 ^ r)` induced by XOR-shifting with `s`. -/
def xorFinEquiv (r : Nat) (s : Word) (hs : s.length = r) : Fin (2 ^ r) ≃ Fin (2 ^ r) :=
  (xorFin_involutive r s hs).toPerm

/-- Number of `r`-bit coin strings on which predicate `R x c` accepts. -/
def acceptCount (R : Word → Word → Bool) (x : Word) (r : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card

/-- Exact rational acceptance fraction of `R x c` over uniform `c ∈ {0,1}^r`. -/
def acceptFrac (R : Word → Word → Bool) (x : Word) (r : Nat) : ℚ :=
  (acceptCount R x r : ℚ) / ((2 ^ r : Nat) : ℚ)

/-- Denominator `((2 ^ r : Nat) : ℚ)` is strictly positive. -/
theorem two_pow_rat_pos (r : Nat) : (0 : ℚ) < ((2 ^ r : Nat) : ℚ) := by
  exact_mod_cast (Nat.pow_pos (by omega : 0 < 2) (n := r))

/-- `acceptCount R x r` is at most `2 ^ r`. -/
theorem acceptCount_le (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptCount R x r ≤ 2 ^ r := by
  simpa [acceptCount] using
    Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ r)))
      (fun i => R x (wordOfFin r i) = true)

/-- `acceptFrac` is always non-negative. -/
theorem acceptFrac_nonneg (R : Word → Word → Bool) (x : Word) (r : Nat) :
    0 ≤ acceptFrac R x r := by
  unfold acceptFrac
  positivity

/-- `acceptFrac` is always at most `1`. -/
theorem acceptFrac_le_one (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptFrac R x r ≤ 1 := by
  unfold acceptFrac
  rw [div_le_one (two_pow_rat_pos r)]
  exact_mod_cast acceptCount_le R x r

/-- Exact complementation law: `acceptFrac (!R) = 1 - acceptFrac R`. -/
theorem acceptFrac_not (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptFrac (fun u c => !R u c) x r = 1 - acceptFrac R x r := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true))
      (Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    cases h2
  have hunion :
      Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true) ∪
      Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases R x (wordOfFin r i) <;> simp
  have hsum : acceptCount R x r + acceptCount (fun u c => !R u c) x r = 2 ^ r := by
    unfold acceptCount
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpos : ((2 ^ r : Nat) : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos r)
  have hsumQ : (acceptCount R x r : ℚ) + (acceptCount (fun u c => !R u c) x r : ℚ) =
      ((2 ^ r : Nat) : ℚ) := by
    exact_mod_cast hsum
  unfold acceptFrac
  field_simp [hpos]
  linarith

/-- Pointwise implication on length-`r` coins gives monotonicity of `acceptFrac`. -/
theorem acceptFrac_mono {R₁ R₂ : Word → Word → Bool} {x : Word} {r : Nat}
    (h : ∀ c : Word, c.length = r → R₁ x c = true → R₂ x c = true) :
    acceptFrac R₁ x r ≤ acceptFrac R₂ x r := by
  unfold acceptFrac
  apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_rat_pos r))
  exact_mod_cast Finset.card_le_card (by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h (wordOfFin r i) (wordOfFin_length r i) hi)

/-- Pointwise agreement on length-`r` coins gives equality of `acceptFrac`. -/
theorem acceptFrac_congr {R₁ R₂ : Word → Word → Bool} {x : Word} {r : Nat}
    (h : ∀ c : Word, c.length = r → R₁ x c = R₂ x c) :
    acceptFrac R₁ x r = acceptFrac R₂ x r :=
  le_antisymm
    (acceptFrac_mono fun c hc h1 => (h c hc).symm ▸ h1)
    (acceptFrac_mono fun c hc h2 => (h c hc) ▸ h2)

/-- A predicate independent of the coin string has `acceptFrac` equal to `1` or `0`. -/
theorem acceptFrac_independent_of_coin {R : Word → Word → Bool} {x : Word} {r : Nat} {b : Bool}
    (h : ∀ c : Word, c.length = r → R x c = b) :
    acceptFrac R x r = if b then 1 else 0 := by
  have hpos : ((2 ^ r : Nat) : ℚ) ≠ 0 := ne_of_gt (two_pow_rat_pos r)
  cases b with
  | true =>
      have hcnt : acceptCount R x r = 2 ^ r := by
        unfold acceptCount
        have hfilt : Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true) =
            Finset.univ := by
          ext i
          simp [h (wordOfFin r i) (wordOfFin_length r i)]
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
      simp [acceptFrac, hcnt]
  | false =>
      have hcnt : acceptCount R x r = 0 := by
        unfold acceptCount
        have hfilt : Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true) = ∅ := by
          ext i
          simp [h (wordOfFin r i) (wordOfFin_length r i)]
        rw [hfilt, Finset.card_empty]
      simp [acceptFrac, hcnt]

/-- `acceptFrac` is strictly invariant under coordinatewise XOR shift by any length-`r` word `s`. -/
theorem acceptFrac_xor_invariant (R : Word → Word → Bool) (x s : Word) (r : Nat)
    (hs : s.length = r) :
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

/-- Taking a length-`r₁` prefix of a uniform `r₂`-bit coin (`r₁ ≤ r₂`) preserves `acceptFrac`. -/
theorem acceptFrac_take_prefix (R : Word → Word → Bool) (x : Word) {r₁ r₂ : Nat}
    (hle : r₁ ≤ r₂) :
    acceptFrac (fun u c => R u (c.take r₁)) x r₂ = acceptFrac R x r₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hfub := acceptFrac_fubini (fun u c₁ _ => R u c₁) x r₁ k
  rw [hfub]
  have hsum :
      (∑ i₁ : Fin (2 ^ r₁), acceptFrac (fun u _ => R u (wordOfFin r₁ i₁)) x k) =
        (acceptCount R x r₁ : ℚ) := by
    have hterm : ∀ i₁ : Fin (2 ^ r₁),
        acceptFrac (fun u _ => R u (wordOfFin r₁ i₁)) x k =
          if R x (wordOfFin r₁ i₁) = true then (1 : ℚ) else 0 := by
      intro i₁
      exact acceptFrac_independent_of_coin (R := fun u _ => R u (wordOfFin r₁ i₁))
        (x := x) (r := k) (b := R x (wordOfFin r₁ i₁)) (fun _ _ => rfl)
    simp only [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, acceptCount]
  rw [hsum]
  rfl

/-! ## Section 3: Concrete Zachos (1988) Quantifier Operators and Complexity Classes -/

/-- Concrete deterministic polynomial time (`CorePolyTimeFn` singleton Boolean decider). -/
def PClass : CompClass :=
  fun L => CorePolyTimeFn (fun x : Word => [L x])

/-- Exact equivalence between `PClass` and physical `BinaryMachine` `InBM_P`. -/
theorem pClass_iff_inBM_P (L : Lang) :
    PClass L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- Exact equivalence between `PClass` and `ClockedAlternationCore.InBM_P`. -/
theorem pClass_iff_clockedInBM_P (L : Lang) :
    PClass L ↔ PNP.ClockedAlternationCore.InBM_P L :=
  (pClass_iff_inBM_P L).trans (inBM_P_iff_clockedInBM_P L)

/-- Complement operator `co-𝒞`. -/
def ComplOp (𝒞 : CompClass) : CompClass :=
  fun L => 𝒞 (fun x => !L x)

/-- Existential polynomial-witness quantifier operator `∃·𝒞`. -/
def ExistsOp (𝒞 : CompClass) : CompClass :=
  fun L =>
    ∃ (m : PolyExpr) (A : Lang), 𝒞 A ∧
      ∀ x : Word, L x = true ↔
        ∃ y : Word, y.length = m.eval x.length ∧ A (pairWord x y) = true

/-- Universal polynomial-witness quantifier operator `∀·𝒞`. -/
def ForallOp (𝒞 : CompClass) : CompClass :=
  fun L =>
    ∃ (m : PolyExpr) (A : Lang), 𝒞 A ∧
      ∀ x : Word, L x = true ↔
        ∀ y : Word, y.length = m.eval x.length → A (pairWord x y) = true

/-- Bounded-error probabilistic quantifier operator `BP·𝒞` (threshold `≥ 2/3` vs `≤ 1/3`). -/
def BPOp (𝒞 : CompClass) : CompClass :=
  fun L =>
    ∃ (r : PolyExpr) (A : Lang), 𝒞 A ∧
      ∀ x : Word,
        (L x = true → (2 : ℚ) / 3 ≤ acceptFrac (fun u c => A (pairWord u c)) x (r.eval x.length)) ∧
        (L x = false → acceptFrac (fun u c => A (pairWord u c)) x (r.eval x.length) ≤ (1 : ℚ) / 3)

/-- Overwhelming-majority finite-coin quantifier `∃⁺` with error at most `2^{-q(|x|)}`. -/
def ProbQuantOverwhelming (R : Word → Word → Bool) (r q : Nat → Nat) (L : Lang) : Prop :=
  ∀ x : Word,
    (L x = true →
      1 - (1 : ℚ) / ((2 ^ q x.length : Nat) : ℚ) ≤ acceptFrac R x (r x.length)) ∧
    (L x = false →
      acceptFrac R x (r x.length) ≤ (1 : ℚ) / ((2 ^ q x.length : Nat) : ℚ))

/-- Overwhelming-majority operator `∃⁺·𝒞`: for every polynomial error exponent `q`, there is a
polynomial coin length `r` and base language `A ∈ 𝒞` achieving error `≤ 2^{-q(|x|)}`. -/
def OverwhelmingOp (𝒞 : CompClass) : CompClass :=
  fun L =>
    ∀ q : Nat → Nat, PolyBound q →
      ∃ (r : PolyExpr) (A : Lang), 𝒞 A ∧
        ProbQuantOverwhelming (fun u c => A (pairWord u c)) r.eval q L

/-- Nondeterministic polynomial time `NP = ∃·P`. -/
def NPClass : CompClass := ExistsOp PClass

/-- Co-nondeterministic polynomial time `co-NP = co-(∃·P)`. -/
def CoNPClass : CompClass := ComplOp NPClass

/-- Bounded-error probabilistic polynomial time `BPP = BP·P`. -/
def BPPClass : CompClass := BPOp PClass

/-- Arthur–Merlin class `AM = BP·NP`. -/
def AMClass : CompClass := BPOp NPClass

/-- Complement of Arthur–Merlin `co-AM = co-(BP·NP)`. -/
def CoAMClass : CompClass := ComplOp AMClass

/-- Merlin–Arthur class `MA = ∃·BP·P = ∃·BPP`. -/
def MAClass : CompClass := ExistsOp BPPClass

mutual
  /-- Level `k` existential polynomial hierarchy class `Σ_k^P`. -/
  def SigmaK : Nat → CompClass
    | 0 => PClass
    | k + 1 => ExistsOp (PiK k)

  /-- Level `k` universal polynomial hierarchy class `Π_k^P`. -/
  def PiK : Nat → CompClass
    | 0 => PClass
    | k + 1 => ForallOp (SigmaK k)
end

/-- Polynomial-time hierarchy `PH = ⋃_k Σ_k^P`. -/
def PHClass : CompClass :=
  fun L => ∃ k : Nat, SigmaK k L

/-- Constant-round Arthur–Merlin hierarchy `AM[k]`:
`AM[0] = P`, `AM[1] = NP`, `AM[2] = BP·NP = AM`, `AM[3] = ∃·AM = MAM`,
`AM[4] = BP·MAM = AMAM`, alternating `BP·` on even levels and `∃·` on odd levels. -/
def AMRound : Nat → CompClass
  | 0 => PClass
  | 1 => NPClass
  | k + 2 =>
      if k % 2 = 0 then BPOp (AMRound (k + 1)) else ExistsOp (AMRound (k + 1))

/-! ## Section 4: Pullback Closure, Operator Laws, Dualities, and Base Inclusions -/

/-- A class `𝒞` is closed under polynomial-time many-one pullback if precomposing any `A ∈ 𝒞`
with a `CorePolyTimeFn` preserves membership in `𝒞`. -/
def ClosedUnderPolyPullback (𝒞 : CompClass) : Prop :=
  ∀ {A : Lang} {f : Word → Word}, 𝒞 A → CorePolyTimeFn f → 𝒞 (fun x => A (f x))

/-- `PClass` is closed under `CorePolyTimeFn` pullback. -/
theorem pClass_closedUnderPolyPullback : ClosedUnderPolyPullback PClass :=
  fun hA hf => core_comp hA hf

/-- `PClass` is closed under complement (`co-P = P`). -/
theorem pClass_compl {L : Lang} (hL : PClass L) : PClass (fun x => !L x) :=
  core_notBool hL

/-- `ComplOp PClass` coincides with `PClass`. -/
theorem complOp_pClass_iff (L : Lang) : ComplOp PClass L ↔ PClass L :=
  ⟨fun h => by
    have h' := pClass_compl h
    exact h'.of_eq fun x => by simp,
   fun h => pClass_compl h⟩

/-- `PClass` is closed under Boolean conjunction. -/
theorem pClass_and {L₁ L₂ : Lang} (h₁ : PClass L₁) (h₂ : PClass L₂) :
    PClass (fun x => L₁ x && L₂ x) :=
  core_andBool h₁ h₂

/-- `PClass` is closed under Boolean disjunction. -/
theorem pClass_or {L₁ L₂ : Lang} (h₁ : PClass L₁) (h₂ : PClass L₂) :
    PClass (fun x => L₁ x || L₂ x) :=
  core_orBool h₁ h₂

/-- `ComplOp` preserves `ClosedUnderPolyPullback`. -/
theorem complOp_closedUnderPolyPullback {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞) :
    ClosedUnderPolyPullback (ComplOp 𝒞) :=
  fun hA hf => h𝒞 hA hf

/-- `ExistsOp` preserves `ClosedUnderPolyPullback`. -/
theorem existsOp_closedUnderPolyPullback {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞) :
    ClosedUnderPolyPullback (ExistsOp 𝒞) := by
  intro L f hL hf
  rcases hL with ⟨m, A, hA, hspec⟩
  rcases hf with ⟨wf⟩
  let M : PolyExpr := m.comp (PolyExpr.stdBound wf.coeff wf.deg)
  let g : Word → Word := fun p =>
    pairWord (f (fstWord p))
      (takeUnaryW (unaryWord (m.eval (f (fstWord p)).length)) (sndWord p))
  have hm_f : CorePolyTimeFn (fun p => unaryWord (m.eval (f (fstWord p)).length)) :=
    core_comp (core_polyExpr_unary m) (core_comp ⟨wf⟩ core_fst)
  have hg : CorePolyTimeFn g :=
    core_pair (core_comp ⟨wf⟩ core_fst) (core_takeUnaryW hm_f core_snd)
  refine ⟨M, fun p => A (g p), h𝒞 hA hg, fun x => ?_⟩
  rw [hspec (f x)]
  have hle : m.eval (f x).length ≤ M.eval x.length := by
    simp only [M, PolyExpr.eval_comp, PolyExpr.eval_stdBound]
    exact m.eval_mono (wf.len_le x)
  constructor
  · rintro ⟨y, hy, hAy⟩
    refine ⟨y ++ List.replicate (M.eval x.length - m.eval (f x).length) false, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, hy]; omega
    · simp only [g, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length]
      rw [List.take_left' hy]
      exact hAy
  · rintro ⟨y', hy', hAy'⟩
    refine ⟨y'.take (m.eval (f x).length), ?_, ?_⟩
    · rw [List.length_take, hy', Nat.min_eq_left hle]
    · simpa only [g, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length] using hAy'

/-- `ForallOp` preserves `ClosedUnderPolyPullback`. -/
theorem forallOp_closedUnderPolyPullback {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞) :
    ClosedUnderPolyPullback (ForallOp 𝒞) := by
  intro L f hL hf
  rcases hL with ⟨m, A, hA, hspec⟩
  rcases hf with ⟨wf⟩
  let M : PolyExpr := m.comp (PolyExpr.stdBound wf.coeff wf.deg)
  let g : Word → Word := fun p =>
    pairWord (f (fstWord p))
      (takeUnaryW (unaryWord (m.eval (f (fstWord p)).length)) (sndWord p))
  have hm_f : CorePolyTimeFn (fun p => unaryWord (m.eval (f (fstWord p)).length)) :=
    core_comp (core_polyExpr_unary m) (core_comp ⟨wf⟩ core_fst)
  have hg : CorePolyTimeFn g :=
    core_pair (core_comp ⟨wf⟩ core_fst) (core_takeUnaryW hm_f core_snd)
  refine ⟨M, fun p => A (g p), h𝒞 hA hg, fun x => ?_⟩
  rw [hspec (f x)]
  have hle : m.eval (f x).length ≤ M.eval x.length := by
    simp only [M, PolyExpr.eval_comp, PolyExpr.eval_stdBound]
    exact m.eval_mono (wf.len_le x)
  constructor
  · intro hall y' hy'
    simp only [g, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length]
    exact hall (y'.take (m.eval (f x).length)) (by rw [List.length_take, hy', Nat.min_eq_left hle])
  · intro hall y hy
    have hmem := hall (y ++ List.replicate (M.eval x.length - m.eval (f x).length) false)
      (by simp only [List.length_append, List.length_replicate, hy]; omega)
    simpa only [g, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length,
      List.take_left' hy] using hmem

/-- `BPOp` preserves `ClosedUnderPolyPullback` (via prefix-projection invariance). -/
theorem bpOp_closedUnderPolyPullback {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞) :
    ClosedUnderPolyPullback (BPOp 𝒞) := by
  intro L f hL hf
  rcases hL with ⟨r, A, hA, hspec⟩
  rcases hf with ⟨wf⟩
  let R : PolyExpr := r.comp (PolyExpr.stdBound wf.coeff wf.deg)
  let g : Word → Word := fun p =>
    pairWord (f (fstWord p))
      (takeUnaryW (unaryWord (r.eval (f (fstWord p)).length)) (sndWord p))
  have hr_f : CorePolyTimeFn (fun p => unaryWord (r.eval (f (fstWord p)).length)) :=
    core_comp (core_polyExpr_unary r) (core_comp ⟨wf⟩ core_fst)
  have hg : CorePolyTimeFn g :=
    core_pair (core_comp ⟨wf⟩ core_fst) (core_takeUnaryW hr_f core_snd)
  refine ⟨R, fun p => A (g p), h𝒞 hA hg, fun x => ?_⟩
  have hle : r.eval (f x).length ≤ R.eval x.length := by
    simp only [R, PolyExpr.eval_comp, PolyExpr.eval_stdBound]
    exact r.eval_mono (wf.len_le x)
  have hfrac :
      acceptFrac (fun u c => A (g (pairWord u c))) x (R.eval x.length) =
        acceptFrac (fun u c => A (pairWord u c)) (f x) (r.eval (f x).length) := by
    have hstep :
        acceptFrac (fun u c => A (g (pairWord u c))) x (R.eval x.length) =
        acceptFrac (fun u c => A (pairWord (f u) (c.take (r.eval (f u).length))))
          x (R.eval x.length) := by
      apply acceptFrac_congr
      intro c _
      simp [g, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length]
    rw [hstep]
    have hpref := acceptFrac_take_prefix (fun u c => A (pairWord (f u) c)) x hle
    exact hpref.trans (acceptFrac_congr fun _ _ => rfl)
  rw [hfrac]
  exact hspec (f x)

/-- `OverwhelmingOp` is preserved under length-non-shrinking `CorePolyTimeFn` pullbacks. -/
theorem overwhelmingOp_pullback_of_len_ge {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞)
    {L : Lang} {f : Word → Word} (hL : OverwhelmingOp 𝒞 L) (hf : CorePolyTimeFn f)
    (hge : ∀ x : Word, x.length ≤ (f x).length) :
    OverwhelmingOp 𝒞 (fun x => L (f x)) := by
  intro q hq
  rcases hf with ⟨wf⟩
  rcases exists_polyExpr_ge_of_polyBound hq with ⟨qP, hqP⟩
  rcases hL qP.eval qP.polyBound with ⟨r, A, hA, hspec⟩
  let R : PolyExpr := r.comp (PolyExpr.stdBound wf.coeff wf.deg)
  let g : Word → Word := fun p =>
    pairWord (f (fstWord p))
      (takeUnaryW (unaryWord (r.eval (f (fstWord p)).length)) (sndWord p))
  have hr_f : CorePolyTimeFn (fun p => unaryWord (r.eval (f (fstWord p)).length)) :=
    core_comp (core_polyExpr_unary r) (core_comp ⟨wf⟩ core_fst)
  have hg : CorePolyTimeFn g :=
    core_pair (core_comp ⟨wf⟩ core_fst) (core_takeUnaryW hr_f core_snd)
  refine ⟨R, fun p => A (g p), h𝒞 hA hg, fun x => ?_⟩
  have hle : r.eval (f x).length ≤ R.eval x.length := by
    simp only [R, PolyExpr.eval_comp, PolyExpr.eval_stdBound]
    exact r.eval_mono (wf.len_le x)
  have hfrac :
      acceptFrac (fun u c => A (g (pairWord u c))) x (R.eval x.length) =
        acceptFrac (fun u c => A (pairWord u c)) (f x) (r.eval (f x).length) := by
    have hstep :
        acceptFrac (fun u c => A (g (pairWord u c))) x (R.eval x.length) =
        acceptFrac (fun u c => A (pairWord (f u) (c.take (r.eval (f u).length))))
          x (R.eval x.length) := by
      apply acceptFrac_congr
      intro c _
      simp [g, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length]
    rw [hstep]
    exact (acceptFrac_take_prefix (fun u c => A (pairWord (f u) c)) x hle).trans
      (acceptFrac_congr fun _ _ => rfl)
  have hqle : q x.length ≤ qP.eval (f x).length :=
    le_trans (hqP x.length) (qP.eval_mono (hge x))
  have hpow : ((2 ^ q x.length : Nat) : ℚ) ≤ ((2 ^ qP.eval (f x).length : Nat) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hqle
  have hinv : (1 : ℚ) / ((2 ^ qP.eval (f x).length : Nat) : ℚ) ≤
      (1 : ℚ) / ((2 ^ q x.length : Nat) : ℚ) :=
    one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
  rw [hfrac]
  have hx := hspec (f x)
  exact ⟨fun hLt => by linarith [hx.1 hLt], fun hLf => le_trans (hx.2 hLf) hinv⟩

/-- `SigmaK k` and `PiK k` are closed under `CorePolyTimeFn` pullback for every `k : Nat`. -/
theorem sigmaK_piK_closedUnderPolyPullback :
    ∀ k : Nat, ClosedUnderPolyPullback (SigmaK k) ∧ ClosedUnderPolyPullback (PiK k)
  | 0 => ⟨pClass_closedUnderPolyPullback, pClass_closedUnderPolyPullback⟩
  | k + 1 =>
      let ⟨hS, hP⟩ := sigmaK_piK_closedUnderPolyPullback k
      ⟨existsOp_closedUnderPolyPullback hP, forallOp_closedUnderPolyPullback hS⟩

/-- `NPClass` is closed under `CorePolyTimeFn` pullback. -/
theorem npClass_closedUnderPolyPullback : ClosedUnderPolyPullback NPClass :=
  existsOp_closedUnderPolyPullback pClass_closedUnderPolyPullback

/-- `CoNPClass` is closed under `CorePolyTimeFn` pullback. -/
theorem coNPClass_closedUnderPolyPullback : ClosedUnderPolyPullback CoNPClass :=
  complOp_closedUnderPolyPullback npClass_closedUnderPolyPullback

/-- `BPPClass` is closed under `CorePolyTimeFn` pullback. -/
theorem bppClass_closedUnderPolyPullback : ClosedUnderPolyPullback BPPClass :=
  bpOp_closedUnderPolyPullback pClass_closedUnderPolyPullback

/-- `AMClass` is closed under `CorePolyTimeFn` pullback. -/
theorem amClass_closedUnderPolyPullback : ClosedUnderPolyPullback AMClass :=
  bpOp_closedUnderPolyPullback npClass_closedUnderPolyPullback

/-- `AMRound k` is closed under `CorePolyTimeFn` pullback for every `k : Nat`. -/
theorem amRound_closedUnderPolyPullback : ∀ k : Nat, ClosedUnderPolyPullback (AMRound k)
  | 0 => pClass_closedUnderPolyPullback
  | 1 => npClass_closedUnderPolyPullback
  | k + 2 => by
      dsimp only [AMRound]
      split_ifs
      · exact bpOp_closedUnderPolyPullback (amRound_closedUnderPolyPullback (k + 1))
      · exact existsOp_closedUnderPolyPullback (amRound_closedUnderPolyPullback (k + 1))

/-! ### Operator Monotonicity and Complement Dualities -/

/-- `ComplOp` is monotone with respect to class inclusion. -/
theorem complOp_mono {𝒞₁ 𝒞₂ : CompClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) {L : Lang}
    (hL : ComplOp 𝒞₁ L) : ComplOp 𝒞₂ L :=
  h _ hL

/-- `ExistsOp` is monotone with respect to class inclusion. -/
theorem existsOp_mono {𝒞₁ 𝒞₂ : CompClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) {L : Lang}
    (hL : ExistsOp 𝒞₁ L) : ExistsOp 𝒞₂ L :=
  let ⟨m, A, hA, hspec⟩ := hL; ⟨m, A, h A hA, hspec⟩

/-- `ForallOp` is monotone with respect to class inclusion. -/
theorem forallOp_mono {𝒞₁ 𝒞₂ : CompClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) {L : Lang}
    (hL : ForallOp 𝒞₁ L) : ForallOp 𝒞₂ L :=
  let ⟨m, A, hA, hspec⟩ := hL; ⟨m, A, h A hA, hspec⟩

/-- `BPOp` is monotone with respect to class inclusion. -/
theorem bpOp_mono {𝒞₁ 𝒞₂ : CompClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) {L : Lang}
    (hL : BPOp 𝒞₁ L) : BPOp 𝒞₂ L :=
  let ⟨r, A, hA, hspec⟩ := hL; ⟨r, A, h A hA, hspec⟩

/-- `OverwhelmingOp` is monotone with respect to class inclusion. -/
theorem overwhelmingOp_mono {𝒞₁ 𝒞₂ : CompClass} (h : ∀ L, 𝒞₁ L → 𝒞₂ L) {L : Lang}
    (hL : OverwhelmingOp 𝒞₁ L) : OverwhelmingOp 𝒞₂ L :=
  fun q hq => let ⟨r, A, hA, hspec⟩ := hL q hq; ⟨r, A, h A hA, hspec⟩

/-- Double complement is the identity: `co-(co-𝒞) = 𝒞`. -/
theorem complOp_complOp_iff (𝒞 : CompClass) (L : Lang) :
    ComplOp (ComplOp 𝒞) L ↔ 𝒞 L := by
  have heq : (fun x => !(!L x)) = L := funext fun x => Bool.not_not (L x)
  simp only [ComplOp, heq]

/-- De Morgan duality: `co-(∃·𝒞) = ∀·(co-𝒞)`. -/
theorem complOp_existsOp_iff (𝒞 : CompClass) (L : Lang) :
    ComplOp (ExistsOp 𝒞) L ↔ ForallOp (ComplOp 𝒞) L := by
  constructor
  · rintro ⟨m, A, hA, hspec⟩
    refine ⟨m, fun z => !A z, ?_, fun x => ?_⟩
    · change 𝒞 (fun z => !(!A z))
      simpa only [Bool.not_not] using hA
    · have hx := hspec x
      cases hLx : L x with
      | true =>
          simp only [hLx, Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and] at hx
          simp only [true_iff]
          intro y hy
          cases hAy : A (pairWord x y) with
          | false => rfl
          | true => exact absurd hAy (hx y hy)
      | false =>
          simp only [hLx, Bool.not_false, true_iff] at hx
          rcases hx with ⟨y, hy, hAy⟩
          simp only [Bool.false_eq_true, false_iff, not_forall]
          exact ⟨y, hy, by simp [hAy]⟩
  · rintro ⟨m, A, hA, hspec⟩
    refine ⟨m, fun z => !A z, hA, fun x => ?_⟩
    have hx := hspec x
    cases hLx : L x with
    | true =>
        simp only [hLx, true_iff] at hx
        simp only [hLx, Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro y hy hnot
        rw [hx y hy] at hnot
        cases hnot
    | false =>
        simp only [hLx, Bool.false_eq_true, false_iff, not_forall] at hx
        rcases hx with ⟨y, hy, hne⟩
        simp only [hLx, Bool.not_false, true_iff]
        refine ⟨y, hy, ?_⟩
        cases hAy : A (pairWord x y) with
        | false => rfl
        | true => exact absurd hAy hne

/-- Dual De Morgan law: `co-(∀·𝒞) = ∃·(co-𝒞)`. -/
theorem complOp_forallOp_iff (𝒞 : CompClass) (L : Lang) :
    ComplOp (ForallOp 𝒞) L ↔ ExistsOp (ComplOp 𝒞) L := by
  have h1 : ComplOp (ForallOp 𝒞) L ↔ ComplOp (ForallOp (ComplOp (ComplOp 𝒞))) L := by
    have hcc : ComplOp (ComplOp 𝒞) = 𝒞 := funext fun A => propext (complOp_complOp_iff 𝒞 A)
    rw [hcc]
  have h2 : ForallOp (ComplOp (ComplOp 𝒞)) = ComplOp (ExistsOp (ComplOp 𝒞)) :=
    funext fun A => propext (complOp_existsOp_iff (ComplOp 𝒞) A).symm
  rw [h1, h2, complOp_complOp_iff]

/-- Exact probabilistic complement duality: `co-(BP·𝒞) = BP·(co-𝒞)`. -/
theorem complOp_bpOp_iff (𝒞 : CompClass) (L : Lang) :
    ComplOp (BPOp 𝒞) L ↔ BPOp (ComplOp 𝒞) L := by
  constructor
  · rintro ⟨r, A, hA, hspec⟩
    refine ⟨r, fun z => !A z, ?_, fun x => ?_⟩
    · change 𝒞 (fun z => !(!A z))
      simpa only [Bool.not_not] using hA
    · have hx := hspec x
      have hnot := acceptFrac_not (fun u c => A (pairWord u c)) x (r.eval x.length)
      constructor
      · intro hLt
        have hLf : (!L x) = false := by simp [hLt]
        have hle := hx.2 hLf
        linarith
      · intro hLf
        have hLt : (!L x) = true := by simp [hLf]
        have hge := hx.1 hLt
        linarith
  · rintro ⟨r, A, hA, hspec⟩
    refine ⟨r, fun z => !A z, hA, fun x => ?_⟩
    have hx := hspec x
    have hnot := acceptFrac_not (fun u c => A (pairWord u c)) x (r.eval x.length)
    constructor
    · intro hnt
      have hLf : L x = false := by cases h : L x <;> simp_all
      have hle := hx.2 hLf
      linarith
    · intro hnf
      have hLt : L x = true := by cases h : L x <;> simp_all
      have hge := hx.1 hLt
      linarith

/-- Exact overwhelming complement duality: `co-(∃⁺·𝒞) = ∃⁺·(co-𝒞)`. -/
theorem complOp_overwhelmingOp_iff (𝒞 : CompClass) (L : Lang) :
    ComplOp (OverwhelmingOp 𝒞) L ↔ OverwhelmingOp (ComplOp 𝒞) L := by
  constructor
  · intro h q hq
    rcases h q hq with ⟨r, A, hA, hspec⟩
    refine ⟨r, fun z => !A z, ?_, fun x => ?_⟩
    · change 𝒞 (fun z => !(!A z))
      simpa only [Bool.not_not] using hA
    · have hx := hspec x
      have hnot := acceptFrac_not (fun u c => A (pairWord u c)) x (r.eval x.length)
      constructor
      · intro hLt
        have hle := hx.2 (by simp [hLt])
        linarith
      · intro hLf
        have hge := hx.1 (by simp [hLf])
        linarith
  · intro h q hq
    rcases h q hq with ⟨r, A, hA, hspec⟩
    refine ⟨r, fun z => !A z, hA, fun x => ?_⟩
    have hx := hspec x
    have hnot := acceptFrac_not (fun u c => A (pairWord u c)) x (r.eval x.length)
    constructor
    · intro hnt
      have hLf : L x = false := by cases h : L x <;> simp_all
      have hle := hx.2 hLf
      linarith
    · intro hnf
      have hLt : L x = true := by cases h : L x <;> simp_all
      have hge := hx.1 hLt
      linarith

/-- `co-NP = ∀·P`. -/
theorem coNP_eq_forall_p (L : Lang) : CoNPClass L ↔ ForallOp PClass L := by
  calc
    CoNPClass L ↔ ForallOp (ComplOp PClass) L := complOp_existsOp_iff PClass L
    _ ↔ ForallOp PClass L := by
      have h : ComplOp PClass = PClass := funext fun A => propext (complOp_pClass_iff A)
      rw [h]

/-- `co-BPP = BPP`. -/
theorem coBPP_eq_bpp (L : Lang) : ComplOp BPPClass L ↔ BPPClass L := by
  calc
    ComplOp BPPClass L ↔ BPOp (ComplOp PClass) L := complOp_bpOp_iff PClass L
    _ ↔ BPPClass L := by
      have h : ComplOp PClass = PClass := funext fun A => propext (complOp_pClass_iff A)
      rw [h]; rfl

/-- `co-AM = BP·(co-NP)`. -/
theorem coAM_eq_bp_coNP (L : Lang) : CoAMClass L ↔ BPOp CoNPClass L :=
  complOp_bpOp_iff NPClass L

/-- Exact polynomial-hierarchy duality: `Π_k^P = co-Σ_k^P` for every `k : Nat`. -/
theorem piK_iff_compl_sigmaK : ∀ (k : Nat) (L : Lang), PiK k L ↔ ComplOp (SigmaK k) L
  | 0, L => (complOp_pClass_iff L).symm
  | k + 1, L => by
      have ih : PiK k = ComplOp (SigmaK k) := funext fun A => propext (piK_iff_compl_sigmaK k A)
      have hS : SigmaK k = ComplOp (PiK k) := by
        rw [ih]
        exact (funext fun A => propext (complOp_complOp_iff (SigmaK k) A)).symm
      calc
        PiK (k + 1) L ↔ ForallOp (SigmaK k) L := Iff.rfl
        _ ↔ ForallOp (ComplOp (PiK k)) L := by rw [hS]
        _ ↔ ComplOp (ExistsOp (PiK k)) L := (complOp_existsOp_iff (PiK k) L).symm
        _ ↔ ComplOp (SigmaK (k + 1)) L := Iff.rfl

/-- `Σ_1^P = NP`. -/
theorem sigmaK_one_iff_np (L : Lang) : SigmaK 1 L ↔ NPClass L := Iff.rfl

/-- `Π_1^P = co-NP`. -/
theorem piK_one_iff_coNP (L : Lang) : PiK 1 L ↔ CoNPClass L :=
  (coNP_eq_forall_p L).symm

/-- `Σ_2^P = ∃·co-NP`. -/
theorem sigmaK_two_iff_exists_coNP (L : Lang) : SigmaK 2 L ↔ ExistsOp CoNPClass L := by
  have h : PiK 1 = CoNPClass := funext fun A => propext (piK_one_iff_coNP A)
  simp only [SigmaK, h]

/-- `Π_2^P = ∀·NP`. -/
theorem piK_two_iff_forall_np (L : Lang) : PiK 2 L ↔ ForallOp NPClass L := Iff.rfl

/-! ### Base Operator Embeddings and Basic Hierarchy Inclusions -/

/-- Every overwhelming-majority language lies in `BP·𝒞`: `∃⁺·𝒞 ⊆ BP·𝒞`. -/
theorem overwhelmingOp_subset_bpOp {𝒞 : CompClass} {L : Lang} (hL : OverwhelmingOp 𝒞 L) :
    BPOp 𝒞 L := by
  rcases hL (fun _ => 2) (polyBound_const 2) with ⟨r, A, hA, hspec⟩
  refine ⟨r, A, hA, fun x => ?_⟩
  have hx := hspec x
  constructor
  · intro hLt
    have hge := hx.1 hLt
    norm_num at hge
    linarith
  · intro hLf
    have hle := hx.2 hLf
    norm_num at hle
    linarith

/-- Any class closed under `fstWord` pullback embeds into `ExistsOp 𝒞` with `m = 0`. -/
theorem class_subset_existsOp {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞) {L : Lang}
    (hL : 𝒞 L) : ExistsOp 𝒞 L := by
  refine ⟨.const 0, fun p => L (fstWord p), h𝒞 hL core_fst, fun x => ?_⟩
  constructor
  · intro hLt
    exact ⟨[], rfl, by simpa [fstWord_pairWord] using hLt⟩
  · rintro ⟨y, _, hy⟩
    simpa [fstWord_pairWord] using hy

/-- Any class closed under `fstWord` pullback embeds into `ForallOp 𝒞` with `m = 0`. -/
theorem class_subset_forallOp {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞) {L : Lang}
    (hL : 𝒞 L) : ForallOp 𝒞 L := by
  refine ⟨.const 0, fun p => L (fstWord p), h𝒞 hL core_fst, fun x => ?_⟩
  constructor
  · intro hLt y _
    simpa [fstWord_pairWord] using hLt
  · intro hall
    simpa [fstWord_pairWord] using hall [] rfl

/-- Any class closed under `fstWord` pullback embeds into `OverwhelmingOp 𝒞` (zero error, `r = 0`). -/
theorem class_subset_overwhelmingOp {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞) {L : Lang}
    (hL : 𝒞 L) : OverwhelmingOp 𝒞 L := by
  intro q _
  refine ⟨.const 0, fun p => L (fstWord p), h𝒞 hL core_fst, fun x => ?_⟩
  have hind := acceptFrac_independent_of_coin
    (R := fun u c => L (fstWord (pairWord u c))) (x := x) (r := 0) (b := L x)
    (fun c _ => by simp [fstWord_pairWord])
  have hpos : (0 : ℚ) ≤ (1 : ℚ) / ((2 ^ q x.length : Nat) : ℚ) := by
    positivity
  constructor
  · intro hLt
    simp only [PolyExpr.eval, hind, hLt, ↓reduceIte]
    linarith
  · intro hLf
    simp only [PolyExpr.eval, hind, hLf, Bool.false_eq_true, ↓reduceIte]
    exact hpos

/-- Any class closed under `fstWord` pullback embeds into `BPOp 𝒞` (zero error, `r = 0`). -/
theorem class_subset_bpOp {𝒞 : CompClass} (h𝒞 : ClosedUnderPolyPullback 𝒞) {L : Lang}
    (hL : 𝒞 L) : BPOp 𝒞 L :=
  overwhelmingOp_subset_bpOp (class_subset_overwhelmingOp h𝒞 hL)

/-- `P ⊆ BPP`. -/
theorem pClass_subset_bpp {L : Lang} (hL : PClass L) : BPPClass L :=
  class_subset_bpOp pClass_closedUnderPolyPullback hL

/-- `P ⊆ NP`. -/
theorem pClass_subset_np {L : Lang} (hL : PClass L) : NPClass L :=
  class_subset_existsOp pClass_closedUnderPolyPullback hL

/-- `P ⊆ co-NP`. -/
theorem pClass_subset_coNP {L : Lang} (hL : PClass L) : CoNPClass L :=
  (coNP_eq_forall_p L).mpr (class_subset_forallOp pClass_closedUnderPolyPullback hL)

/-- `BPP ⊆ MA`. -/
theorem bpp_subset_ma {L : Lang} (hL : BPPClass L) : MAClass L :=
  class_subset_existsOp bppClass_closedUnderPolyPullback hL

/-- `NP ⊆ MA`. -/
theorem np_subset_ma {L : Lang} (hL : NPClass L) : MAClass L :=
  existsOp_mono (fun _ => pClass_subset_bpp) hL

/-- `NP ⊆ AM`. -/
theorem np_subset_am {L : Lang} (hL : NPClass L) : AMClass L :=
  class_subset_bpOp npClass_closedUnderPolyPullback hL

/-- `co-NP ⊆ co-AM`. -/
theorem coNP_subset_coAM {L : Lang} (hL : CoNPClass L) : CoAMClass L :=
  (coAM_eq_bp_coNP L).mpr (class_subset_bpOp coNPClass_closedUnderPolyPullback hL)

/-- Monotonicity of the polynomial hierarchy: `Σ_k^P ⊆ Σ_{k+1}^P` and `Π_k^P ⊆ Π_{k+1}^P`. -/
theorem sigmaK_subset_piK_succ (k : Nat) {L : Lang} (hL : SigmaK k L) : PiK (k + 1) L :=
  class_subset_forallOp (sigmaK_piK_closedUnderPolyPullback k).1 hL

/-- `Π_k^P ⊆ Σ_{k+1}^P`. -/
theorem piK_subset_sigmaK_succ (k : Nat) {L : Lang} (hL : PiK k L) : SigmaK (k + 1) L :=
  class_subset_existsOp (sigmaK_piK_closedUnderPolyPullback k).2 hL

/-- Mutual monotonicity of the polynomial hierarchy: `Σ_k^P ⊆ Σ_{k+1}^P` and `Π_k^P ⊆ Π_{k+1}^P`. -/
theorem sigmaK_piK_subset_succ :
    ∀ k : Nat, (∀ L, SigmaK k L → SigmaK (k + 1) L) ∧ (∀ L, PiK k L → PiK (k + 1) L)
  | 0 => ⟨fun _ => pClass_subset_np, fun _ h => (coNP_eq_forall_p _).mp (pClass_subset_coNP h)⟩
  | k + 1 =>
      let ⟨hS, hP⟩ := sigmaK_piK_subset_succ k
      ⟨fun _ hL => existsOp_mono hP hL, fun _ hL => forallOp_mono hS hL⟩

/-- `Σ_k^P ⊆ Σ_{k+1}^P` for every `k : Nat`. -/
theorem sigmaK_subset_succ (k : Nat) {L : Lang} (hL : SigmaK k L) : SigmaK (k + 1) L :=
  (sigmaK_piK_subset_succ k).1 L hL

/-- `Π_k^P ⊆ Π_{k+1}^P` for every `k : Nat`. -/
theorem piK_subset_succ (k : Nat) {L : Lang} (hL : PiK k L) : PiK (k + 1) L :=
  (sigmaK_piK_subset_succ k).2 L hL

/-- `Σ_k^P ⊆ Σ_m^P` whenever `k ≤ m`. -/
theorem sigmaK_mono {k m : Nat} (hkm : k ≤ m) {L : Lang} (hL : SigmaK k L) : SigmaK m L := by
  induction hkm with
  | refl => exact hL
  | step _ ih => exact sigmaK_subset_succ _ ih

end PNP.Zachos88ProbQuantifierCore
