/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.PolyTimeTransducerBridge
import PNP.OgiwaraWatanabePeqNPTheorem

/-!
# Toda–Ogiwara (1992) Core: Counting Classes, `GapP` Closures, and the `BP` Operator Calculus

This module establishes the concrete clocked computational model, counting classes, `GapP`
closure theorems, and pure-`Nat` probabilistic operator amplification calculus underlying
Seinosuke Toda and Mitsunori Ogiwara, *"Counting Classes Are at Least as Hard as the
Polynomial-Time Hierarchy"*, *SIAM Journal on Computing* **21**(2):316–328 (1992,
`doi:10.1137/0221023`; preliminary version in *6th IEEE Structure in Complexity Theory
Conference*, 1991, pp. 2–12, `doi:10.1109/sct.1991.160238`).

## Contents

1. **Concrete Clocked Programs (`WordProg`), `PolyBound`, and `PolyExpr` (`Section 1`):**
   - `WordProg` wraps the pure functional fragment of `WordExpr` (`CorePolyWitness`) with explicit
     polynomial fuel budgets, proving exact equivalence between `InP` and physical clocked
     single-tape `BinaryMachine` polynomial time (`inP_iff_inBM_P`).
   - Certified `CorePolyTimeFn` combinators for syntactic polynomial unary lengths
     (`core_polyExpr_unary`), Booleans, zero-padding checks (`core_allFalse`), unary-prefix
     indexing (`core_isUnaryPrefix`, `core_leadingTrues`), bit-parity folding (`core_xorFold`),
     chunk slicing (`core_sliceChunk`), and exact odd-majority counting (`core_oddMajBits`).
2. **Fixed-Length Binary Word Bijections (`Section 2`):**
   - Canonical LSB-first bijections `wordOfFin`/`finOfWord` between `Fin (2 ^ r)` and
     `{w : Word // w.length = r}`, concatenation bijection `joinFinEquiv`, and `t`-tuple
     concatenation bijection `tupleFinEquiv`.
3. **Polynomial Hierarchy, Counting Classes, and Probabilistic Operators (`Section 3`):**
   - `InP`, `InNP`, `InCoNP`, `InSigmaP k`, `InPiP k`, `InPH`, `#P` (`InSharpP`), `GapP`
     (`InGapP`), `Mod_p P` (`InModP p`, with `InParityP := InModP 2`), `C=P` (`InCeqP`),
     `co-C=P` (`InCoCeqP`), `PP` (`InPP`), and pure-`Nat` probabilistic operators `InBP`,
     `OverwhelmingOp`, `InR`, and `InCoR`.
4. **Ring, Sum, and Product Closures of `#P` and `GapP` (`Section 4`):**
   - Exact `#P` and `GapP` closures under constants, polynomial-time pullbacks, addition,
     subtraction, negation, multiplication, constant powers, squares, polynomial-length sums
     (`gapP_poly_sum`), exponential sums (`gapP_exp_sum`), and polynomial-length products
     (`gapP_poly_prod`), plus the `#P`/`GapP` equivalence modulo `p` (`inModP_iff_gapP`).
5. **Counting-Class Structural Closures (`Section 5`):**
   - For every prime `p`: Fermat's Little Theorem indicator (`modP_fermat_indicator`), complement,
     conjunction, disjunction, polynomial-time truth-table closure (`modP_poly_truth_table`), and
     odd-majority closure (`modP_closedUnderPolyOddMaj`).
   - For `C=P`: polynomial conjunction (`∑ f_i^2 = 0`), polynomial disjunction (`∏ f_i = 0`), and
     deterministic exponential universal absorption (`ceqP_closed_under_exp_forall`).
   - For `PP`: exact complement closure (`1 - 2 * f > 0`) and `C=P ∪ co-C=P ⊆ PP`
     (`ceqP_subset_pp`, `coCeqP_subset_pp`).
6. **Pure-`Nat` Majority Amplification and `BP` Operator Algebra (`Section 6`):**
   - Exact pure-`Nat` exponential-moment Chernoff bound with weight `3^{bad}` over `2u + 1`
     independent trials (`pure_nat_oddMaj_chernoff`), amplifying error `1/4` to `2^{-q}` in
     `6q + 1` repetitions without rationals or real analysis.
   - `bp_amplification`, `bp_compl`, `overwhelming_compl`, `bp_mono`, `overwhelming_mono`,
     `inR_subset_bp`, `inCoR_subset_bp`, and `bp_pullback`. -/

set_option autoImplicit false

namespace PNP.TO92CountingOperatorsAndAmplificationCore

open PNP.HeytingRefutationLattice (WordExpr IsClosed evalExpr evalExpr_length_le pairWord
  unpairWord fstWord sndWord pairWord_length unpairWord_pairWord fstWord_pairWord
  sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (IsCoreWordExpr CorePolyWitness CorePolyTimeFn core_id core_const
  core_consBit core_headBit core_tailW core_isNil core_fst core_snd core_comp core_consBit_of
  core_tailW_of core_isNil_of core_fst_of core_snd_of core_pair core_append core_eq core_ite
  core_iteBool core_loopBits_bounded core_unaryLenMul core_polyBudget)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_clockedInBM_P)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryWord_inj core_loopN_bounded
  dropUnaryW dropUnaryW_eq dropUnaryW_length_le core_dropUnaryW takeUnaryW takeUnaryW_eq
  takeUnaryW_length_le core_takeUnaryW unaryLeW unaryLeW_eq core_unaryLeW)

/-- Binary word over `{0, 1}` represented as `List Bool`. -/
abbrev Word := List Bool

/-- Boolean decision language on binary words. -/
abbrev Lang := Word → Bool

/-- A complexity class of Boolean languages. -/
abbrev CompClass := Lang → Prop

/-! ## Section 1: Concrete Clocked Programs (`WordProg`), `PolyBound`, and `PolyExpr` -/

/-- A function `f : Nat → Nat` is polynomially bounded if `∃ c d, ∀ n, f n ≤ c * n ^ d + c`. -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, f n ≤ c * n ^ d + c

/-- Syntactic univariate polynomials over `Nat` built from constants, `n`, `+`, and `*`. -/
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

/-- Composes two syntactic polynomials so `(p.comp q).eval n = p.eval (q.eval n)`. -/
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

/-- Exact syntactic polynomial for `(pairWord x y).length` when `y.length = m.eval x.length`. -/
def PolyExpr.pairLen (m : PolyExpr) : PolyExpr :=
  .add (.add (.mul (.const 2) .var) m) (.const 1)

/-- Evaluation of `PolyExpr.pairLen m` matches `pairWord_length`. -/
@[simp]
theorem PolyExpr.eval_pairLen (m : PolyExpr) (n : Nat) :
    (PolyExpr.pairLen m).eval n = 2 * n + m.eval n + 1 := by
  simp [PolyExpr.pairLen, PolyExpr.eval]

/-- Standard `c * (n + 1) ^ d` syntactic polynomial. -/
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

/-- Elementary domination `(n + 1) ^ d ≤ 2 ^ d * n ^ d + 2 ^ d`. -/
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

/-- Equivalence between `PolyBound f` and `∃ c d, ∀ n, f n ≤ c * (n + 1) ^ d`. -/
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
  | const k => exact ⟨k, 0, fun n => by simp [PolyExpr.eval]⟩
  | var => exact ⟨1, 1, fun n => by simp [PolyExpr.eval]⟩
  | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, d₁, h₁⟩
      rcases ih₂ with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
      have hpos : 1 ≤ n + 1 := Nat.succ_pos n
      have hp1 := Nat.pow_le_pow_right hpos (Nat.le_max_left d₁ d₂)
      have hp2 := Nat.pow_le_pow_right hpos (Nat.le_max_right d₁ d₂)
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
        _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring

/-- Every syntactic polynomial satisfies `PolyBound`. -/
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

/-- Concrete clocked syntactic word program in the pure functional fragment of `WordExpr`,
packaged with an explicit polynomial fuel bound `(coeff, deg)`. -/
structure WordProg where
  -- Syntactic pure functional word expression.
  prog : WordExpr
  -- Free-variable closure under a single input variable.
  closed : IsClosed 1 prog = true
  -- Purity check excluding external VM escape hatches.
  core : IsCoreWordExpr prog = true
  -- Polynomial fuel coefficient.
  coeff : Nat
  -- Polynomial fuel degree.
  deg : Nat
  -- Semantic function computed within the polynomial fuel clock.
  fn : Word → Word
  -- Exact clocked execution receipt on every input word.
  spec : ∀ x : Word, ∃ r, evalExpr (coeff * (x.length + 1) ^ deg) [x] prog = some (fn x, r)

/-- Every `WordProg` certifies `CorePolyTimeFn` for its computed function `fn`. -/
theorem WordProg.toCorePolyTimeFn (P : WordProg) : CorePolyTimeFn P.fn :=
  ⟨⟨⟨P.prog, P.closed, P.coeff, P.deg, P.spec⟩, P.core⟩⟩

/-- Every `CorePolyTimeFn` is realized by a concrete `WordProg`. -/
theorem exists_wordProg_of_corePolyTimeFn {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ P : WordProg, P.fn = f := by
  rcases hf with ⟨w⟩
  exact ⟨⟨w.prog, w.closed, w.core, w.coeff, w.deg, f, w.spec⟩, rfl⟩

/-- Output-length polynomial bound for any `WordProg`. -/
theorem WordProg.length_le (P : WordProg) (x : Word) :
    (P.fn x).length ≤ P.coeff * (x.length + 1) ^ P.deg := by
  rcases P.spec x with ⟨r, hr⟩
  exact le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)

/-- Every `CorePolyTimeFn` has an explicit `PolyExpr` upper bound on its output length. -/
theorem corePolyTimeFn_length_polyExpr {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ p : PolyExpr, ∀ x : Word, (f x).length ≤ p.eval x.length := by
  rcases exists_wordProg_of_corePolyTimeFn hf with ⟨P, rfl⟩
  refine ⟨PolyExpr.stdBound P.coeff P.deg, fun x => ?_⟩
  simpa [PolyExpr.eval_stdBound] using P.length_le x

/-- Converts any `CorePolyTimeFn` output to its unary length `unaryWord (f x).length`. -/
theorem core_toUnaryLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryWord (f x).length) :=
  (core_unaryLenMul hf (core_const [true])).of_eq fun x => by
    simp only [unaryWord, List.length_singleton, Nat.mul_one]

/-- Every syntactic polynomial `p : PolyExpr` has `fun x => unaryWord (p.eval x.length)` in
`CorePolyTimeFn`. -/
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

private theorem repeat_succ_left {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_succ_left f n x)

/-- Predicate checking that every bit of a word is `false`. -/
def allFalse (w : Word) : Bool :=
  w.all (fun b => !b)

/-- Characterization of `allFalse w = true` as equality with `List.replicate w.length false`. -/
theorem allFalse_eq_true_iff (w : Word) :
    allFalse w = true ↔ w = List.replicate w.length false := by
  induction w with
  | nil => simp [allFalse]
  | cons b bs ih =>
      cases b with
      | true => simp [allFalse, List.replicate_succ]
      | false =>
          simp only [allFalse, List.all_cons, Bool.not_false, Bool.true_and, List.length_cons,
            List.replicate_succ, List.cons.injEq, true_and]
          exact ih

private theorem foldl_allFalse (w : Word) (init : Bool) :
    w.foldl (fun acc b => [acc.headD false && !b]) [init] = [init && allFalse w] := by
  induction w generalizing init with
  | nil => simp [allFalse]
  | cons b bs ih =>
      simp only [List.foldl_cons, List.headD_cons, ih, allFalse, List.all_cons, Bool.and_assoc]

/-- Checking `[allFalse (f x)]` lies in `CorePolyTimeFn`. -/
theorem core_allFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [allFalse (f x)]) := by
  have hstep : CorePolyTimeFn (fun p =>
      [(fstWord (sndWord p)).headD false && !((fstWord p).headD false)]) :=
    core_andBool (core_headDefFalse (core_fst_of core_snd))
      (core_notBool (core_headDefFalse core_fst))
  have hloop := @core_loopBits_bounded f (fun _ => [true])
    (fun b acc _ => [acc.headD false && !b])
    hf (core_const [true]) hstep
    (fun _ acc => acc.length = 1) 1 0
    (fun _ => rfl)
    (fun _ _ _ hacc => ⟨by simp [hacc], rfl⟩)
  exact hloop.of_eq fun x => by
    rw [foldl_allFalse]
    simp

/-- Parity (XOR-fold) of all bits in a word (`true` iff the number of `true` bits is odd). -/
def xorFold (w : Word) : Bool :=
  w.foldl xor false

private theorem foldl_xorFold (w : Word) (init : Bool) :
    w.foldl (fun acc b => [xor (acc.headD false) b]) [init] = [w.foldl xor init] := by
  induction w generalizing init with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons, List.headD_cons, ih]

/-- Computing `[xorFold (f x)]` lies in `CorePolyTimeFn`. -/
theorem core_xorFold {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [xorFold (f x)]) := by
  have hstep : CorePolyTimeFn (fun p =>
      [xor ((fstWord (sndWord p)).headD false) ((fstWord p).headD false)]) :=
    core_xorBool (core_headDefFalse (core_fst_of core_snd)) (core_headDefFalse core_fst)
  have hloop := @core_loopBits_bounded f (fun _ => [false])
    (fun b acc _ => [xor (acc.headD false) b])
    hf (core_const [false]) hstep
    (fun _ acc => acc.length = 1) 1 0
    (fun _ => rfl)
    (fun _ _ _ hacc => ⟨by simp [hacc], rfl⟩)
  exact hloop.of_eq fun x => by
    rw [foldl_xorFold]
    rfl

/-- Strict unary-prefix recognizer: `true` iff `w` has the form `true^i ++ false^(k + 1)`
(a contiguous prefix of `true` bits followed by at least one `false` bit and no further `true`s). -/
def isUnaryPrefixAux : Word → Bool → Bool → Bool
  | [], seenFalse, ok => seenFalse && ok
  | true :: bs, seenFalse, ok => isUnaryPrefixAux bs seenFalse (ok && !seenFalse)
  | false :: bs, _, ok => isUnaryPrefixAux bs true ok

/-- Checks whether `w` encodes a strict index `i < w.length` as `true^i ++ false^(w.length - i)`. -/
def isUnaryPrefix (w : Word) : Bool :=
  isUnaryPrefixAux w false true

/-- Leading contiguous `true` prefix of a word (`unaryWord i` when `w = true^i ++ false^k`). -/
def leadingTrues : Word → Word
  | [] => []
  | true :: bs => true :: leadingTrues bs
  | false :: _ => []

/-- Every `leadingTrues w` is a unary word of its own length. -/
theorem leadingTrues_eq_unary (w : Word) :
    leadingTrues w = unaryWord (leadingTrues w).length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => rfl
      | true =>
          simp only [leadingTrues, List.length_cons, unaryWord, List.replicate_succ]
          exact congrArg (true :: ·) ih

/-- `isUnaryPrefix` characterizes words of the form `unaryWord i ++ replicate (t - i) false`
for `i < t`. -/
theorem isUnaryPrefix_iff (t : Nat) (w : Word) (hw : w.length = t) :
    isUnaryPrefix w = true ↔
      ∃ i : Fin t, w = unaryWord i.val ++ List.replicate (t - i.val) false := by
  have haux : ∀ (u : Word) (sf ok : Bool),
      isUnaryPrefixAux u sf ok = true ↔
        ok = true ∧
          ((sf = true ∧ u = List.replicate u.length false) ∨
            (sf = false ∧ ∃ i : Fin u.length,
              u = unaryWord i.val ++ List.replicate (u.length - i.val) false)) := by
    intro u
    induction u with
    | nil =>
        intro sf ok
        cases sf <;> cases ok <;> simp [isUnaryPrefixAux]
    | cons b bs ih =>
        intro sf ok
        cases b with
        | false =>
            simp only [isUnaryPrefixAux, ih true ok]
            constructor
            · rintro ⟨hok, ⟨_, hrep⟩ | ⟨habs, _⟩⟩
              · refine ⟨hok, ?_⟩
                cases sf with
                | true =>
                    left
                    refine ⟨rfl, ?_⟩
                    simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
                    exact hrep
                | false =>
                    right
                    refine ⟨rfl, ⟨0, Nat.succ_pos _⟩, ?_⟩
                    simp only [unaryWord, List.replicate_zero, List.nil_append, Nat.sub_zero,
                      List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
                    exact hrep
              · cases habs
            · rintro ⟨hok, ⟨hsf, hrep⟩ | ⟨hsf, ⟨i, hi⟩⟩⟩
              · refine ⟨hok, Or.inl ⟨trivial, ?_⟩⟩
                simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at hrep
                exact hrep
              · cases hi_val : i.val with
                | zero =>
                    simp only [hi_val, unaryWord, List.replicate_zero, List.nil_append,
                      Nat.sub_zero, List.length_cons, List.replicate_succ, List.cons.injEq,
                      true_and] at hi
                    exact ⟨hok, Or.inl ⟨trivial, hi⟩⟩
                | succ j =>
                    simp [hi_val, unaryWord, List.replicate_succ] at hi
        | true =>
            simp only [isUnaryPrefixAux, ih sf (ok && !sf)]
            cases sf with
            | true =>
                simp [List.replicate_succ]
            | false =>
                simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
                  true_and]
                constructor
                · rintro ⟨hok, ⟨i, hi⟩⟩
                  refine ⟨hok, ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩⟩
                  simp only [unaryWord, List.replicate_succ, List.cons_append, List.length_cons,
                    Nat.succ_sub_succ_eq_sub, List.cons.injEq, true_and]
                  exact hi
                · rintro ⟨hok, ⟨i, hi⟩⟩
                  cases hi_val : i.val with
                  | zero =>
                      simp [hi_val, unaryWord, List.replicate_succ] at hi
                  | succ j =>
                      have hj : j < bs.length := by have := i.isLt; simp at this; omega
                      refine ⟨hok, ⟨⟨j, hj⟩, ?_⟩⟩
                      simp only [hi_val, unaryWord, List.replicate_succ, List.cons_append,
                        List.length_cons, Nat.succ_sub_succ_eq_sub, List.cons.injEq,
                        true_and] at hi
                      exact hi
  subst hw
  have h0 := haux w false true
  simpa [isUnaryPrefix] using h0

/-- On a canonical strict unary prefix `unaryWord i ++ replicate (t - i) false` (`i < t`),
`leadingTrues` recovers `unaryWord i`. -/
theorem leadingTrues_unaryPrefix {t i : Nat} (hi : i < t) :
    leadingTrues (unaryWord i ++ List.replicate (t - i) false) = unaryWord i := by
  induction i generalizing t with
  | zero =>
      cases t with
      | zero => omega
      | succ t' => simp [unaryWord, List.replicate_succ, leadingTrues]
  | succ i ih =>
      cases t with
      | zero => omega
      | succ t' =>
          simp only [unaryWord, List.replicate_succ, List.cons_append, leadingTrues,
            Nat.succ_sub_succ_eq_sub]
          exact congrArg (true :: ·) (ih (by omega))

private def unaryPrefStep (b : Bool) (acc : Word) : Word :=
  let sf := (fstWord acc).headD false
  let ok := (sndWord acc).headD false
  if b then pairWord [sf] [ok && !sf] else pairWord [true] [ok]

private theorem foldl_unaryPrefStep (w : Word) (sf ok : Bool) :
    let res := w.foldl (fun acc b => unaryPrefStep b acc) (pairWord [sf] [ok])
    ((fstWord res).headD false && (sndWord res).headD false) = isUnaryPrefixAux w sf ok := by
  induction w generalizing sf ok with
  | nil => simp [isUnaryPrefixAux, fstWord_pairWord, sndWord_pairWord]
  | cons b bs ih =>
      cases b with
      | true =>
          have hs : unaryPrefStep true (pairWord [sf] [ok]) = pairWord [sf] [ok && !sf] := by
            simp [unaryPrefStep, fstWord_pairWord, sndWord_pairWord]
          simpa only [List.foldl_cons, hs, isUnaryPrefixAux] using ih sf (ok && !sf)
      | false =>
          have hs : unaryPrefStep false (pairWord [sf] [ok]) = pairWord [true] [ok] := by
            simp [unaryPrefStep, sndWord_pairWord]
          simpa only [List.foldl_cons, hs, isUnaryPrefixAux] using ih true ok

/-- Checking `[isUnaryPrefix (f x)]` lies in `CorePolyTimeFn`. -/
theorem core_isUnaryPrefix {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isUnaryPrefix (f x)]) := by
  have hacc := core_fst_of core_snd
  have hsf := core_headDefFalse (core_fst_of hacc)
  have hok := core_headDefFalse (core_snd_of hacc)
  have hstep : CorePolyTimeFn (fun p => unaryPrefStep ((fstWord p).headD false) (fstWord (sndWord p))) :=
    (core_iteBool (core_headDefFalse core_fst)
      (core_pair hsf (core_andBool hok (core_notBool hsf)))
      (core_pair (core_const [true]) hok)).of_eq fun p => rfl
  have hloop := @core_loopBits_bounded f (fun _ => pairWord [false] [true])
    (fun b acc _ => unaryPrefStep b acc)
    hf (core_const (pairWord [false] [true])) hstep
    (fun _ acc => ∃ sf ok : Bool, acc = pairWord [sf] [ok]) 4 0
    (fun _ => ⟨false, true, rfl⟩)
    (fun _ b acc hinv => by
      rcases hinv with ⟨sf, ok, rfl⟩
      refine ⟨by rw [pairWord_length]; simp, ?_⟩
      cases b with
      | true => exact ⟨sf, ok && !sf, by simp [unaryPrefStep, fstWord_pairWord, sndWord_pairWord]⟩
      | false => exact ⟨true, ok, by simp [unaryPrefStep, sndWord_pairWord]⟩)
  exact (core_andBool (core_headDefFalse (core_fst_of hloop))
    (core_headDefFalse (core_snd_of hloop))).of_eq fun x => by
      congr 1
      exact foldl_unaryPrefStep (f x) false true

private def leadTrueStep (st : Word) : Word :=
  let rem := fstWord st
  let rest := sndWord st
  let sf := (fstWord rest).headD false
  let acc := sndWord rest
  if rem.isEmpty then st
  else if sf || !rem.headD false then pairWord rem.tail (pairWord [true] acc)
  else pairWord rem.tail (pairWord [false] (true :: acc))

private theorem repeat_leadTrueStep : ∀ (n : Nat) (rem : Word) (sf : Bool) (acc : Word),
    rem.length = n →
    sndWord (sndWord (Nat.repeat leadTrueStep n (pairWord rem (pairWord [sf] acc)))) =
      if sf then acc else leadingTrues rem ++ acc
  | 0, [], sf, acc, _ => by
      cases sf <;> simp [Nat.repeat, sndWord_pairWord, leadingTrues]
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h
  | n + 1, b :: bs, sf, acc, h => by
      rw [repeat_succ_left]
      cases sf with
      | true =>
          have hs : leadTrueStep (pairWord (b :: bs) (pairWord [true] acc)) =
              pairWord bs (pairWord [true] acc) := by
            simp [leadTrueStep, fstWord_pairWord, sndWord_pairWord]
          rw [hs]
          simpa using repeat_leadTrueStep n bs true acc (Nat.succ.inj h)
      | false =>
          cases b with
          | false =>
              have hs : leadTrueStep (pairWord (false :: bs) (pairWord [false] acc)) =
                  pairWord bs (pairWord [true] acc) := by
                simp [leadTrueStep, fstWord_pairWord, sndWord_pairWord]
              rw [hs]
              simpa [leadingTrues] using repeat_leadTrueStep n bs true acc (Nat.succ.inj h)
          | true =>
              have hs : leadTrueStep (pairWord (true :: bs) (pairWord [false] acc)) =
                  pairWord bs (pairWord [false] (true :: acc)) := by
                simp [leadTrueStep, fstWord_pairWord, sndWord_pairWord]
              rw [hs]
              have ih := repeat_leadTrueStep n bs false (true :: acc) (Nat.succ.inj h)
              simp only [Bool.false_eq_true, ↓reduceIte] at ih
              rw [ih]
              simp [leadingTrues]
              have hcomm : ∀ k : Nat, unaryWord k ++ true :: acc = true :: (unaryWord k ++ acc) := by
                intro k
                induction k with
                | zero => rfl
                | succ k ihk =>
                    simp only [unaryWord, List.replicate_succ, List.cons_append]
                    exact congrArg (true :: ·) ihk
              have hlt := leadingTrues_eq_unary bs
              rw [hlt]
              exact hcomm (leadingTrues bs).length

/-- Computing `leadingTrues (f x)` lies in `CorePolyTimeFn`. -/
theorem core_leadingTrues {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => leadingTrues (f x)) := by
  rcases exists_wordProg_of_corePolyTimeFn hf with ⟨Pf, hPf⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hsf := core_headDefFalse (core_fst_of hrest)
  have hacc := core_snd_of hrest
  have hcond := core_orBool hsf (core_notBool (core_headDefFalse hrem))
  have hstep : CorePolyTimeFn (fun p => leadTrueStep (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool hcond
        (core_pair (core_tailW_of hrem) (core_pair (core_const [true]) hacc))
        (core_pair (core_tailW_of hrem) (core_pair (core_const [false]) (core_consBit_of hacc true))))).of_eq
    fun p => rfl
  have hloop := @core_loopN_bounded f
    (fun u => pairWord (f u) (pairWord [false] []))
    (fun st _ => leadTrueStep st)
    hf (core_pair hf (core_const (pairWord [false] []))) hstep
    (fun u st => ∃ rem acc : Word, ∃ sf : Bool,
      st = pairWord rem (pairWord [sf] acc) ∧ rem.length + acc.length ≤ (f u).length)
    (2 * Pf.coeff + 5) Pf.deg
    (fun u => ⟨f u, [], false, rfl, by simp⟩)
    (fun u st hinv => by
      rcases hinv with ⟨rem, acc, sf, rfl, hsum⟩
      have hlen_f : (f u).length ≤ Pf.coeff * (u.length + 1) ^ Pf.deg := by
        rw [← hPf]; exact Pf.length_le u
      have h1 : 1 ≤ (u.length + 1) ^ Pf.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have hbd : (pairWord rem (pairWord [sf] acc)).length ≤
          (2 * Pf.coeff + 5) * (u.length + 1) ^ Pf.deg := by
        rw [pairWord_length, pairWord_length]
        simp only [List.length_singleton]
        have hstep1 : 2 * rem.length + (2 * 1 + acc.length + 1) + 1 ≤
            2 * (Pf.coeff * (u.length + 1) ^ Pf.deg) + 4 := by omega
        calc
          2 * rem.length + (2 * 1 + acc.length + 1) + 1
              ≤ 2 * (Pf.coeff * (u.length + 1) ^ Pf.deg) + 4 := hstep1
          _ ≤ 2 * Pf.coeff * (u.length + 1) ^ Pf.deg + 5 * (u.length + 1) ^ Pf.deg := by
              have hmul_eq : 2 * (Pf.coeff * (u.length + 1) ^ Pf.deg) =
                  2 * Pf.coeff * (u.length + 1) ^ Pf.deg := by ring
              omega
          _ = (2 * Pf.coeff + 5) * (u.length + 1) ^ Pf.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], acc, sf, by simp [leadTrueStep, fstWord_pairWord], hsum⟩
      | cons b bs =>
          by_cases hc : sf || !b
          · refine ⟨bs, acc, true, ?_, by simp at hsum ⊢; omega⟩
            simp [leadTrueStep, fstWord_pairWord, sndWord_pairWord, hc]
          · refine ⟨bs, true :: acc, false, ?_, by simp at hsum ⊢; omega⟩
            simp [leadTrueStep, fstWord_pairWord, sndWord_pairWord, hc])
  exact (core_snd_of (core_snd_of hloop)).of_eq fun x => by
    have h := repeat_leadTrueStep (f x).length (f x) false [] rfl
    simpa using h

/-- Extracts the `i`-th contiguous chunk of length `r` from `w`, where `i = idxU.length` and
`r = rU.length`. -/
def sliceChunk (idxU rU w : Word) : Word :=
  takeUnaryW rU (dropUnaryW (List.replicate (idxU.length * rU.length) true) w)

/-- Exact list formula for `sliceChunk`. -/
theorem sliceChunk_eq (idxU rU w : Word) :
    sliceChunk idxU rU w = (w.drop (idxU.length * rU.length)).take rU.length := by
  simp only [sliceChunk, takeUnaryW_eq, dropUnaryW_eq, List.length_replicate]

/-- Computing `sliceChunk` lies in `CorePolyTimeFn`. -/
theorem core_sliceChunk {idxFn rFn wFn : Word → Word}
    (hidx : CorePolyTimeFn idxFn) (hr : CorePolyTimeFn rFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun x => sliceChunk (idxFn x) (rFn x) (wFn x)) :=
  core_takeUnaryW hr (core_dropUnaryW (core_unaryLenMul hidx hr) hw)

/-- Counts the number of `true` bits in a word. -/
def trueCount (w : Word) : Nat :=
  w.count true

/-- Counts the number of `false` bits in a word. -/
def falseCount (w : Word) : Nat :=
  w.count false

/-- Sum of `true` and `false` bit counts equals the word length. -/
theorem trueCount_add_falseCount (w : Word) :
    trueCount w + falseCount w = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [trueCount, falseCount] at ih ⊢ <;> omega

/-- Strict majority predicate on a bitstring: `true` iff `falseCount w < trueCount w`. -/
def oddMajBits (w : Word) : Bool :=
  decide (falseCount w < trueCount w)

private def countStep (st : Word) : Word :=
  let rem := fstWord st
  let rest := sndWord st
  let ts := fstWord rest
  let fs := sndWord rest
  if rem.isEmpty then st
  else if rem.headD false then pairWord rem.tail (pairWord (true :: ts) fs)
  else pairWord rem.tail (pairWord ts (true :: fs))

private theorem repeat_countStep : ∀ (n : Nat) (rem : Word) (t f : Nat),
    rem.length = n →
    sndWord (Nat.repeat countStep n (pairWord rem (pairWord (unaryWord t) (unaryWord f)))) =
      pairWord (unaryWord (t + trueCount rem)) (unaryWord (f + falseCount rem))
  | 0, [], t, f, _ => by simp [Nat.repeat, sndWord_pairWord, trueCount, falseCount]
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h
  | n + 1, b :: bs, t, f, h => by
      rw [repeat_succ_left]
      cases b with
      | true =>
          have hs : countStep (pairWord (true :: bs) (pairWord (unaryWord t) (unaryWord f))) =
              pairWord bs (pairWord (unaryWord (t + 1)) (unaryWord f)) := by
            simp [countStep, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ]
          rw [hs, repeat_countStep n bs (t + 1) f (Nat.succ.inj h)]
          have hct : trueCount (true :: bs) = trueCount bs + 1 := by simp [trueCount]
          have hcf : falseCount (true :: bs) = falseCount bs := by simp [falseCount]
          rw [hct, hcf, Nat.add_assoc, Nat.add_comm 1]
      | false =>
          have hs : countStep (pairWord (false :: bs) (pairWord (unaryWord t) (unaryWord f))) =
              pairWord bs (pairWord (unaryWord t) (unaryWord (f + 1))) := by
            simp [countStep, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ]
          rw [hs, repeat_countStep n bs t (f + 1) (Nat.succ.inj h)]
          have hct : trueCount (false :: bs) = trueCount bs := by simp [trueCount]
          have hcf : falseCount (false :: bs) = falseCount bs + 1 := by simp [falseCount]
          rw [hct, hcf, Nat.add_assoc, Nat.add_comm 1]

/-- Computing `[oddMajBits (f x)]` lies in `CorePolyTimeFn`. -/
theorem core_oddMajBits {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [oddMajBits (f x)]) := by
  rcases exists_wordProg_of_corePolyTimeFn hf with ⟨Pf, hPf⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hts := core_fst_of hrest
  have hfs := core_snd_of hrest
  have hstep : CorePolyTimeFn (fun p => countStep (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool (core_headDefFalse hrem)
        (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hts true) hfs))
        (core_pair (core_tailW_of hrem) (core_pair hts (core_consBit_of hfs true))))).of_eq
    fun p => rfl
  have hloop := @core_loopN_bounded f
    (fun u => pairWord (f u) (pairWord [] []))
    (fun st _ => countStep st)
    hf (core_pair hf (core_const (pairWord [] []))) hstep
    (fun u st => ∃ rem : Word, ∃ t k : Nat,
      st = pairWord rem (pairWord (unaryWord t) (unaryWord k)) ∧
        rem.length + t + k = (f u).length)
    (2 * Pf.coeff + 3) Pf.deg
    (fun u => ⟨f u, 0, 0, rfl, by simp⟩)
    (fun u st hinv => by
      rcases hinv with ⟨rem, t, k, rfl, hsum⟩
      have hlen_f : (f u).length ≤ Pf.coeff * (u.length + 1) ^ Pf.deg := by
        rw [← hPf]; exact Pf.length_le u
      have h1 : 1 ≤ (u.length + 1) ^ Pf.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have hbd : (pairWord rem (pairWord (unaryWord t) (unaryWord k))).length ≤
          (2 * Pf.coeff + 3) * (u.length + 1) ^ Pf.deg := by
        rw [pairWord_length, pairWord_length, unaryWord_length, unaryWord_length]
        have h2 : 2 * rem.length + (2 * t + k + 1) + 1 ≤
            2 * (Pf.coeff * (u.length + 1) ^ Pf.deg) + 2 := by omega
        calc
          2 * rem.length + (2 * t + k + 1) + 1
              ≤ 2 * (Pf.coeff * (u.length + 1) ^ Pf.deg) + 2 := h2
          _ ≤ 2 * Pf.coeff * (u.length + 1) ^ Pf.deg + 3 * (u.length + 1) ^ Pf.deg := by
              have hmul_eq : 2 * (Pf.coeff * (u.length + 1) ^ Pf.deg) =
                  2 * Pf.coeff * (u.length + 1) ^ Pf.deg := by ring
              omega
          _ = (2 * Pf.coeff + 3) * (u.length + 1) ^ Pf.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], t, k, by simp [countStep, fstWord_pairWord], hsum⟩
      | cons b bs =>
          cases b with
          | true =>
              refine ⟨bs, t + 1, k, ?_, by simp at hsum ⊢; omega⟩
              simp [countStep, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ]
          | false =>
              refine ⟨bs, t, k + 1, ?_, by simp at hsum ⊢; omega⟩
              simp [countStep, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ])
  have hres := core_snd_of hloop
  exact (core_notBool (core_unaryLeW (core_fst_of hres) (core_snd_of hres))).of_eq fun x => by
    congr 1
    have h := repeat_countStep (f x).length (f x) 0 0 rfl
    simp only [Nat.zero_add] at h
    have h0 : pairWord (unaryWord 0) (unaryWord 0) = pairWord [] [] := rfl
    rw [h0] at h
    rw [h, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, unaryWord_length]
    simp only [oddMajBits]
    by_cases hlt : falseCount (f x) < trueCount (f x)
    · have hnot : ¬(trueCount (f x) ≤ falseCount (f x)) := by omega
      simp [hlt, hnot]
    · have hle : trueCount (f x) ≤ falseCount (f x) := by omega
      simp [hlt, hle]

/-! ## Section 2: Canonical Fixed-Length Binary Words and Exact Bijections -/

/-- Decodes `i : Fin (2 ^ r)` into an LSB-first binary word of exact length `r`. -/
def wordOfFin : (r : Nat) → Fin (2 ^ r) → Word
  | 0, _ => []
  | r + 1, i =>
      decide (i.val % 2 = 1) ::
        wordOfFin r ⟨i.val / 2, by
          have hi := i.isLt
          have hp := Nat.pow_succ 2 r
          omega⟩

/-- Exact length of `wordOfFin r i`. -/
@[simp]
theorem wordOfFin_length : ∀ (r : Nat) (i : Fin (2 ^ r)), (wordOfFin r i).length = r
  | 0, _ => rfl
  | r + 1, i => by simp [wordOfFin, wordOfFin_length r]

/-- Encodes a binary word as its LSB-first natural number value `< 2 ^ w.length`. -/
def natOfWord : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfWord bs

/-- `natOfWord w` is strictly below `2 ^ w.length`. -/
theorem natOfWord_lt : ∀ w : Word, natOfWord w < 2 ^ w.length
  | [] => by simp [natOfWord]
  | b :: bs => by
      have ih := natOfWord_lt bs
      cases b <;> simp [natOfWord, Nat.pow_succ] <;> omega

/-- Encodes a word `w` of exact length `r` into `Fin (2 ^ r)`. -/
def finOfWord (r : Nat) (w : Word) (hw : w.length = r) : Fin (2 ^ r) :=
  ⟨natOfWord w, hw ▸ natOfWord_lt w⟩

/-- Left inverse: `wordOfFin r (finOfWord r w hw) = w`. -/
theorem wordOfFin_finOfWord : ∀ (r : Nat) (w : Word) (hw : w.length = r),
    wordOfFin r (finOfWord r w hw) = w
  | 0, [], _ => rfl
  | 0, _ :: _, hw => by simp at hw
  | _ + 1, [], hw => by simp at hw
  | r + 1, b :: bs, hw => by
      have hbs : bs.length = r := Nat.succ.inj hw
      have hdiv : natOfWord (b :: bs) / 2 = natOfWord bs := by
        cases b <;> (simp [natOfWord]; try omega)
      have hmod : decide (natOfWord (b :: bs) % 2 = 1) = b := by
        cases b <;> simp [natOfWord]
      simp only [wordOfFin, finOfWord]
      refine congrArg₂ List.cons hmod ?_
      have hfin : (⟨natOfWord (b :: bs) / 2, by
          have hi := (finOfWord (r + 1) (b :: bs) hw).isLt
          have hp := Nat.pow_succ 2 r
          simp only [finOfWord] at hi
          omega⟩ : Fin (2 ^ r)) = finOfWord r bs hbs := by
        ext; exact hdiv
      rw [hfin]
      exact wordOfFin_finOfWord r bs hbs

/-- Right inverse: `natOfWord (wordOfFin r i) = i.val`. -/
theorem natOfWord_wordOfFin : ∀ (r : Nat) (i : Fin (2 ^ r)),
    natOfWord (wordOfFin r i) = i.val
  | 0, i => by
      simp [wordOfFin, natOfWord]
  | r + 1, i => by
      simp only [wordOfFin, natOfWord, natOfWord_wordOfFin r]
      by_cases h : i.val % 2 = 1
      · simp [h]; omega
      · simp [h]; omega

/-- Right inverse on `Fin (2 ^ r)`. -/
theorem finOfWord_wordOfFin (r : Nat) (i : Fin (2 ^ r)) :
    finOfWord r (wordOfFin r i) (wordOfFin_length r i) = i := by
  ext
  exact natOfWord_wordOfFin r i

/-- Injectivity of `wordOfFin r`. -/
theorem wordOfFin_injective (r : Nat) : Function.Injective (wordOfFin r) := by
  intro a b h
  have ha := finOfWord_wordOfFin r a
  have hb := finOfWord_wordOfFin r b
  rw [← ha, ← hb]
  ext
  simp [finOfWord, h]

/-- LSB-first concatenation index `a + 2 ^ r₁ * b : Fin (2 ^ (r₁ + r₂))`. -/
def joinFin (r₁ r₂ : Nat) (p : Fin (2 ^ r₁) × Fin (2 ^ r₂)) : Fin (2 ^ (r₁ + r₂)) :=
  ⟨p.1.val + 2 ^ r₁ * p.2.val, by
    rw [Nat.pow_add]
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hmul : 2 ^ r₁ * (p.2.val + 1) ≤ 2 ^ r₁ * 2 ^ r₂ := Nat.mul_le_mul_left _ h2
    nlinarith⟩

/-- Inverse of `joinFin`: splits an index in `Fin (2 ^ (r₁ + r₂))` into low `r₁` and high `r₂` bits. -/
def splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) : Fin (2 ^ r₁) × Fin (2 ^ r₂) :=
  (⟨i.val % 2 ^ r₁, Nat.mod_lt _ (Nat.two_pow_pos r₁)⟩,
   ⟨i.val / 2 ^ r₁, by
     have hi : i.val < 2 ^ r₁ * 2 ^ r₂ := by
       simpa [Nat.pow_add] using i.isLt
     exact Nat.div_lt_of_lt_mul hi⟩)

/-- Canonical bijection `Fin (2 ^ r₁) × Fin (2 ^ r₂) ≃ Fin (2 ^ (r₁ + r₂))`. -/
def joinFinEquiv (r₁ r₂ : Nat) : Fin (2 ^ r₁) × Fin (2 ^ r₂) ≃ Fin (2 ^ (r₁ + r₂)) where
  toFun := joinFin r₁ r₂
  invFun := splitFin r₁ r₂
  left_inv := fun ⟨a, b⟩ => by
    ext
    · simp only [splitFin, joinFin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    · simp only [splitFin, joinFin]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos r₁), Nat.div_eq_of_lt a.isLt, Nat.zero_add]
  right_inv := fun i => by
    ext
    simp only [joinFin, splitFin]
    exact Nat.mod_add_div i.val (2 ^ r₁)

/-- `wordOfFin` turns `joinFin r₁ r₂` into exact word concatenation `++`. -/
theorem wordOfFin_joinFin : ∀ (r₁ r₂ : Nat) (a : Fin (2 ^ r₁)) (b : Fin (2 ^ r₂)),
    wordOfFin (r₁ + r₂) (joinFin r₁ r₂ (a, b)) = wordOfFin r₁ a ++ wordOfFin r₂ b
  | 0, r₂, a, b => by
      have hcast : ∀ {m n : Nat} (h : m = n) (i : Fin (2 ^ m)),
          wordOfFin n (Fin.cast (congrArg (2 ^ ·) h) i) = wordOfFin m i := by
        intro m n h i; subst h; rfl
      have h0 : r₂ = 0 + r₂ := (Nat.zero_add r₂).symm
      have hfin : joinFin 0 r₂ (a, b) = Fin.cast (congrArg (2 ^ ·) h0) b := by
        ext; simp [joinFin]
      rw [hfin, hcast h0 b]
      rfl
  | r₁ + 1, r₂, a, b => by
      have hadd : (r₁ + 1) + r₂ = (r₁ + r₂) + 1 := by omega
      have hcast : ∀ {m n : Nat} (h : m = n) (i : Fin (2 ^ m)),
          wordOfFin n (Fin.cast (by rw [h]) i) = wordOfFin m i := by
        intro m n h i; subst h; rfl
      have hmul : 2 ^ (r₁ + 1) * b.val = 2 * (2 ^ r₁ * b.val) := by
        rw [Nat.pow_succ]; ring
      have hmod : (a.val + 2 ^ (r₁ + 1) * b.val) % 2 = a.val % 2 := by
        rw [hmul, Nat.add_mul_mod_self_left]
      have hdiv : (a.val + 2 ^ (r₁ + 1) * b.val) / 2 = a.val / 2 + 2 ^ r₁ * b.val := by
        rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
      rw [← hcast hadd (joinFin (r₁ + 1) r₂ (a, b))]
      simp only [wordOfFin, Fin.val_cast, joinFin, hmod, List.cons_append]
      congr 1
      have hfin : (⟨(a.val + 2 ^ (r₁ + 1) * b.val) / 2, by
          have hi : a.val + 2 ^ (r₁ + 1) * b.val < 2 ^ (r₁ + r₂) * 2 := by
            have hj := (joinFin (r₁ + 1) r₂ (a, b)).isLt
            simp only [joinFin] at hj
            have hpow : 2 ^ ((r₁ + 1) + r₂) = 2 ^ (r₁ + r₂) * 2 := by
              rw [hadd, Nat.pow_succ]
            omega
          omega⟩ : Fin (2 ^ (r₁ + r₂))) =
        joinFin r₁ r₂ (⟨a.val / 2, by
          have ha := a.isLt
          have hp := Nat.pow_succ 2 r₁
          omega⟩, b) := by
        ext; exact hdiv
      rw [hfin]
      exact wordOfFin_joinFin r₁ r₂ _ b

/-- `wordOfFin` of all-`false` zero index `0 : Fin (2 ^ r)` is `List.replicate r false`. -/
theorem wordOfFin_zero (r : Nat) :
    wordOfFin r ⟨0, Nat.two_pow_pos r⟩ = List.replicate r false := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [wordOfFin, Nat.zero_mod, zero_ne_one, decide_false, Nat.zero_div,
        List.replicate_succ]
      exact congrArg (false :: ·) ih

/-- Canonical bijection `(Fin t → Fin (2 ^ r)) ≃ Fin (2 ^ (t * r))` packing `t` words of length `r`. -/
def tupleFinEquiv : (t r : Nat) → (Fin t → Fin (2 ^ r)) ≃ Fin (2 ^ (t * r))
  | 0, r =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun x => by
          ext
          have hx : x.val < 1 := by simpa using x.isLt
          simp only
          omega }
  | t + 1, r =>
      let eHeadTail : (Fin (t + 1) → Fin (2 ^ r)) ≃ Fin (2 ^ r) × (Fin t → Fin (2 ^ r)) :=
        { toFun := fun f => (f 0, fun j => f j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, g⟩ => by simp }
      let eRec := (Equiv.prodCongr (Equiv.refl _) (tupleFinEquiv t r)).trans (joinFinEquiv r (t * r))
      let eCast : Fin (2 ^ (r + t * r)) ≃ Fin (2 ^ ((t + 1) * r)) :=
        finCongr (by rw [Nat.succ_mul, Nat.add_comm])
      eHeadTail.trans (eRec.trans eCast)

/-- Exact casting congruence for `wordOfFin` across equal bit-widths. -/
theorem wordOfFin_finCongr {m n : Nat} (h : m = n) (i : Fin (2 ^ m)) :
    wordOfFin n (finCongr (congrArg (2 ^ ·) h) i) = wordOfFin m i := by
  subst h; rfl

/-- Exact bit lookup `dropUnaryW (unaryWord j) s` equals `s.getD j false`. -/
theorem dropUnaryW_headD_eq_getD (s : Word) (j : Nat) :
    (dropUnaryW (unaryWord j) s).headD false = s.getD j false := by
  rw [dropUnaryW_eq, unaryWord_length]
  induction j generalizing s with
  | zero => cases s <;> rfl
  | succ j ih =>
      cases s with
      | nil => rfl
      | cons _ cs => rw [List.drop_succ_cons]; exact ih cs

private theorem map_finRange_add (a k : Nat) (f : Nat → Bool) :
    (List.finRange (a + k)).map (fun j => f j.val) =
      (List.finRange a).map (fun j => f j.val) ++ (List.finRange k).map (fun j => f (a + j.val)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, List.finRange_succ_last, List.map_append, List.map_singleton,
        List.map_map]
      have hcast : ((List.finRange (a + k)).map ((fun j : Fin (a + k + 1) => f j.val) ∘
          Fin.castSucc)) = (List.finRange (a + k)).map (fun j => f j.val) := by
        refine List.map_congr_left fun _ _ => rfl
      rw [hcast, ih, List.finRange_succ_last, List.map_append, List.map_singleton,
        List.map_map, List.append_assoc]
      congr 2

private theorem map_finRange_reverse_cast {a b : Nat} (h : a = b) (g : Nat → Bool) :
    ((List.finRange a).map (fun j => g j.val)).reverse =
    ((List.finRange b).map (fun j => g j.val)).reverse := by
  subst h; rfl

/-- Word produced by `tupleFinEquiv t r f` is the concatenation of `wordOfFin r (f j)` over
`j : Fin t`. -/
theorem wordOfFin_tupleFinEquiv : ∀ (t r : Nat) (f : Fin t → Fin (2 ^ r)),
    wordOfFin (t * r) (tupleFinEquiv t r f) =
      (List.finRange t).flatMap (fun j => wordOfFin r (f j))
  | 0, r, f => by
      have hlen := wordOfFin_length (0 * r) (tupleFinEquiv 0 r f)
      simp only [Nat.zero_mul, List.length_eq_zero_iff] at hlen
      rw [hlen]; rfl
  | t + 1, r, f => by
      have hcomm : r + t * r = (t + 1) * r := by rw [Nat.succ_mul, Nat.add_comm]
      simp only [tupleFinEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
      rw [wordOfFin_finCongr hcomm]
      change wordOfFin (r + t * r) (joinFin r (t * r) (f 0, tupleFinEquiv t r (fun j => f j.succ))) = _
      rw [wordOfFin_joinFin, wordOfFin_tupleFinEquiv t r (fun j => f j.succ)]
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

/-- Slicing chunk `j : Fin t` of `wordOfFin (t * r) (tupleFinEquiv t r f)` recovers
`wordOfFin r (f j)`. -/
theorem sliceChunk_tupleFinEquiv (t r : Nat) (f : Fin t → Fin (2 ^ r)) (j : Fin t) :
    sliceChunk (unaryWord j.val) (unaryWord r) (wordOfFin (t * r) (tupleFinEquiv t r f)) =
      wordOfFin r (f j) := by
  rw [sliceChunk_eq, unaryWord_length, unaryWord_length, wordOfFin_tupleFinEquiv]
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      refine Fin.cases ?_ ?_ j
      · simp [List.take_left' (wordOfFin_length r (f 0))]
      · intro k
        have hdrop :
            (wordOfFin r (f 0) ++ (List.finRange t).flatMap (fun i => wordOfFin r (f i.succ))).drop
              ((k.val + 1) * r) =
            ((List.finRange t).flatMap (fun i => wordOfFin r (f i.succ))).drop (k.val * r) := by
          rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
            List.drop_left' (wordOfFin_length r (f 0))]
        rw [Fin.val_succ, hdrop]
        exact ih (fun i => f i.succ) k

/-- Bit `j : Fin t` of `wordOfFin t s` equals `s_j` under `tupleFinEquiv t 1`. -/
theorem wordOfFin_getBit (t : Nat) (s : Fin t → Fin (2 ^ 1)) (j : Fin t) :
    (sliceChunk (unaryWord j.val) (unaryWord 1) (wordOfFin (t * 1) (tupleFinEquiv t 1 s))).headD
      false = decide ((s j).val = 1) := by
  rw [sliceChunk_tupleFinEquiv]
  simp only [wordOfFin, List.headD_cons]
  have hs : (s j).val < 2 := by simpa using (s j).isLt
  have hmod : (s j).val % 2 = (s j).val := Nat.mod_eq_of_lt hs
  rw [hmod]

/-! ## Section 3: Polynomial Hierarchy, Counting Classes, and Probabilistic Operators -/

/-- Concrete deterministic polynomial time (`P`) defined via `CorePolyTimeFn`. -/
def InP (L : Lang) : Prop :=
  CorePolyTimeFn (fun x => [L x])

/-- Exact equivalence between `InP` and physical clocked `BinaryMachine` polynomial time. -/
theorem inP_iff_inBM_P (L : Lang) :
    InP L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- Exact equivalence between `InP` and the clocked `BinaryMachine` decider class. -/
theorem inP_iff_clockedInBM_P (L : Lang) :
    InP L ↔ PNP.ClockedAlternationCore.InBM_P L :=
  (inP_iff_inBM_P L).trans (inBM_P_iff_clockedInBM_P L)

/-- Exact equivalence between `InP` and existence of a concrete `WordProg` computing `[L x]`. -/
theorem inP_iff_exists_wordProg (L : Lang) :
    InP L ↔ ∃ P : WordProg, ∀ x : Word, P.fn x = [L x] := by
  constructor
  · intro h
    rcases exists_wordProg_of_corePolyTimeFn h with ⟨P, hP⟩
    exact ⟨P, fun x => congrFun hP x⟩
  · rintro ⟨P, hP⟩
    exact P.toCorePolyTimeFn.of_eq hP

/-- Complement operator `co-C`. -/
def ComplOp (C : CompClass) (L : Lang) : Prop :=
  C (fun x => !L x)

/-- Polynomial-length existential quantifier operator `∃·C`. -/
def ExistsOp (C : CompClass) (L : Lang) : Prop :=
  ∃ m : PolyExpr, ∃ L' : Lang, C L' ∧
    ∀ x : Word, L x = true ↔
      ∃ y : Fin (2 ^ m.eval x.length), L' (pairWord x (wordOfFin (m.eval x.length) y)) = true

/-- Polynomial-length universal quantifier operator `∀·C`. -/
def ForallOp (C : CompClass) (L : Lang) : Prop :=
  ∃ m : PolyExpr, ∃ L' : Lang, C L' ∧
    ∀ x : Word, L x = true ↔
      ∀ y : Fin (2 ^ m.eval x.length), L' (pairWord x (wordOfFin (m.eval x.length) y)) = true

/-- Nondeterministic polynomial time `NP := ∃·P`. -/
def InNP : CompClass := ExistsOp InP

/-- Complement of nondeterministic polynomial time `co-NP := ∀·P`. -/
def InCoNP : CompClass := ForallOp InP

mutual
  /-- Level `Σ_k^P` of the Polynomial-Time Hierarchy (`Σ_0^P = P`, `Σ_{k+1}^P = ∃·Π_k^P`). -/
  def InSigmaP : Nat → CompClass
    | 0 => InP
    | k + 1 => ExistsOp (InPiP k)

  /-- Level `Π_k^P` of the Polynomial-Time Hierarchy (`Π_0^P = P`, `Π_{k+1}^P = ∀·Σ_k^P`). -/
  def InPiP : Nat → CompClass
    | 0 => InP
    | k + 1 => ForallOp (InSigmaP k)
end

/-- The Polynomial-Time Hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (L : Lang) : Prop :=
  ∃ k : Nat, InSigmaP k L

/-- `InP` is closed under Boolean complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (fun x => !L x) :=
  core_notBool hL

/-- De Morgan duality `ComplOp (ExistsOp C) L ↔ ForallOp (ComplOp C) L`. -/
theorem complOp_existsOp_iff (C : CompClass) (L : Lang) :
    ComplOp (ExistsOp C) L ↔ ForallOp (ComplOp C) L := by
  constructor <;> rintro ⟨m, L', hL', hspec⟩ <;> refine ⟨m, fun z => !L' z, ?_, fun x => ?_⟩
  · simpa [ComplOp] using hL'
  · have hx := (hspec x).not
    simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, not_exists] at hx ⊢
    exact hx
  · exact hL'
  · have hx := (hspec x).not
    simp only [Bool.not_eq_true', Bool.eq_false_iff, not_forall] at hx ⊢
    exact hx

/-- De Morgan duality `ComplOp (ForallOp C) L ↔ ExistsOp (ComplOp C) L`. -/
theorem complOp_forallOp_iff (C : CompClass) (L : Lang) :
    ComplOp (ForallOp C) L ↔ ExistsOp (ComplOp C) L := by
  constructor <;> rintro ⟨m, L', hL', hspec⟩ <;> refine ⟨m, fun z => !L' z, ?_, fun x => ?_⟩
  · simpa [ComplOp] using hL'
  · have hx := (hspec x).not
    simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, not_forall] at hx ⊢
    exact hx
  · exact hL'
  · have hx := (hspec x).not
    simp only [Bool.not_eq_true', Bool.eq_false_iff, not_exists] at hx ⊢
    exact hx

/-- Exact levelwise complement duality `co-Σ_k^P = Π_k^P` and `co-Π_k^P = Σ_k^P`. -/
theorem inSigmaP_piP_compl_duality :
    ∀ k : Nat, (∀ L : Lang, InSigmaP k (fun x => !L x) ↔ InPiP k L) ∧
      (∀ L : Lang, InPiP k (fun x => !L x) ↔ InSigmaP k L)
  | 0 => ⟨fun _ => ⟨fun h => (inP_compl h).of_eq fun x => by simp, inP_compl⟩,
          fun _ => ⟨fun h => (inP_compl h).of_eq fun x => by simp, inP_compl⟩⟩
  | k + 1 => by
      rcases inSigmaP_piP_compl_duality k with ⟨ihS, ihP⟩
      constructor
      · intro L
        change ComplOp (ExistsOp (InPiP k)) L ↔ ForallOp (InSigmaP k) L
        rw [complOp_existsOp_iff]
        constructor
        · rintro ⟨m, L', hL', hspec⟩
          exact ⟨m, L', (ihP L').mp hL', hspec⟩
        · rintro ⟨m, L', hL', hspec⟩
          exact ⟨m, L', (ihP L').mpr hL', hspec⟩
      · intro L
        change ComplOp (ForallOp (InSigmaP k)) L ↔ ExistsOp (InPiP k) L
        rw [complOp_forallOp_iff]
        constructor
        · rintro ⟨m, L', hL', hspec⟩
          exact ⟨m, L', (ihS L').mp hL', hspec⟩
        · rintro ⟨m, L', hL', hspec⟩
          exact ⟨m, L', (ihS L').mpr hL', hspec⟩

/-- Counting function `sharpCount V q x` = number of witness words `w ∈ {0, 1}^{q(|x|)}`
accepted by verifier `V` on `pairWord x w`. -/
def sharpCount (V : Lang) (q : PolyExpr) (x : Word) : Nat :=
  (Finset.univ.filter (fun w : Fin (2 ^ q.eval x.length) =>
    V (pairWord x (wordOfFin (q.eval x.length) w)) = true)).card

/-- Valiant's counting class `#P`: functions equal to `sharpCount V q` for some `V ∈ P`. -/
def InSharpP (f : Word → Nat) : Prop :=
  ∃ q : PolyExpr, ∃ V : Lang, InP V ∧ ∀ x : Word, f x = sharpCount V q x

/-- Fenner–Fortnow–Kurtz class `GapP = #P - #P` of integer-valued polynomial-time path gaps. -/
def InGapP (g : Word → Int) : Prop :=
  ∃ f₁ f₂ : Word → Nat, InSharpP f₁ ∧ InSharpP f₂ ∧ ∀ x : Word, g x = (f₁ x : Int) - (f₂ x : Int)

/-- Modular counting class `Mod_p P`: `L x = true ↔ f x % p ≠ 0` for some `f ∈ #P`. -/
def InModP (p : Nat) (L : Lang) : Prop :=
  ∃ f : Word → Nat, InSharpP f ∧ ∀ x : Word, L x = true ↔ f x % p ≠ 0

/-- Parity polynomial time `⊕P := Mod_2 P`. -/
def InParityP : CompClass := InModP 2

/-- Exact counting class `C=P`: `L x = true ↔ g x = 0` for some `g ∈ GapP`. -/
def InCeqP (L : Lang) : Prop :=
  ∃ g : Word → Int, InGapP g ∧ ∀ x : Word, L x = true ↔ g x = 0

/-- Complement exact counting class `co-C=P`: `L x = true ↔ g x ≠ 0` for some `g ∈ GapP`. -/
def InCoCeqP (L : Lang) : Prop :=
  ∃ g : Word → Int, InGapP g ∧ ∀ x : Word, L x = true ↔ g x ≠ 0

/-- Probabilistic polynomial time `PP`: `L x = true ↔ g x > 0` for some `g ∈ GapP`. -/
def InPP (L : Lang) : Prop :=
  ∃ g : Word → Int, InGapP g ∧ ∀ x : Word, L x = true ↔ 0 < g x

/-- Number of random coins `ρ ∈ Fin (2 ^ r(|x|))` on which `A (pairWord x ρ) = true`. -/
def acceptCount (A : Lang) (r : PolyExpr) (x : Word) : Nat :=
  (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
    A (pairWord x (wordOfFin (r.eval x.length) ρ)) = true)).card

/-- Number of random coins `ρ ∈ Fin (2 ^ r(|x|))` on which `A (pairWord x ρ) = L x`. -/
def agreeCount (A : Lang) (r : PolyExpr) (L : Lang) (x : Word) : Nat :=
  (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
    A (pairWord x (wordOfFin (r.eval x.length) ρ)) = L x)).card

/-- Number of random coins `ρ ∈ Fin (2 ^ r(|x|))` on which `A (pairWord x ρ) ≠ L x`. -/
def errCount (A : Lang) (r : PolyExpr) (L : Lang) (x : Word) : Nat :=
  (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) =>
    A (pairWord x (wordOfFin (r.eval x.length) ρ)) ≠ L x)).card

/-- Exact partition identity `agreeCount + errCount = 2 ^ r(|x|)`. -/
theorem agreeCount_add_errCount (A : Lang) (r : PolyExpr) (L : Lang) (x : Word) :
    agreeCount A r L x + errCount A r L x = 2 ^ r.eval x.length := by
  unfold agreeCount errCount
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ ρ : Fin (2 ^ r.eval x.length),
      (if A (pairWord x (wordOfFin (r.eval x.length) ρ)) = L x then 1 else 0) +
      (if A (pairWord x (wordOfFin (r.eval x.length) ρ)) ≠ L x then 1 else 0) = 1 := by
    intro ρ
    by_cases h : A (pairWord x (wordOfFin (r.eval x.length) ρ)) = L x <;> simp [h]
  simp_rw [h1]
  simp

/-- Schöning–Zachos bounded-error probabilistic operator `BP·C` in pure `Nat` counting
(`Pr_ρ[A(x, ρ) = L(x)] ≥ 3 / 4`, i.e., `3 * 2 ^ r ≤ 4 * agreeCount`). -/
def InBP (C : CompClass) (L : Lang) : Prop :=
  ∃ r : PolyExpr, ∃ A : Lang, C A ∧
    ∀ x : Word, 3 * 2 ^ r.eval x.length ≤ 4 * agreeCount A r L x

/-- Equivalent error-count characterization of `InBP`: `4 * errCount ≤ 2 ^ r`. -/
theorem inBP_iff_errCount (C : CompClass) (L : Lang) :
    InBP C L ↔ ∃ r : PolyExpr, ∃ A : Lang, C A ∧
      ∀ x : Word, 4 * errCount A r L x ≤ 2 ^ r.eval x.length := by
  constructor <;> rintro ⟨r, A, hA, hspec⟩ <;> refine ⟨r, A, hA, fun x => ?_⟩
  · have hpart := agreeCount_add_errCount A r L x
    have hx := hspec x
    omega
  · have hpart := agreeCount_add_errCount A r L x
    have hx := hspec x
    omega

/-- Overwhelming-agreement probabilistic operator `∃⁺·C`: for every polynomial error exponent `q`,
some `A ∈ C` agrees with `L` on all but at most a `2^{-q(|x|)}` fraction of coins. -/
def OverwhelmingOp (C : CompClass) (L : Lang) : Prop :=
  ∀ q : PolyExpr, ∃ r : PolyExpr, ∃ A : Lang, C A ∧
    ∀ x : Word, 2 ^ q.eval x.length * errCount A r L x ≤ 2 ^ r.eval x.length

/-- One-sided YES-error randomized operator `R·C` (zero false positives, `≥ 3/4` YES rate). -/
def InR (C : CompClass) (L : Lang) : Prop :=
  ∃ r : PolyExpr, ∃ A : Lang, C A ∧
    ∀ x : Word,
      (L x = true → 3 * 2 ^ r.eval x.length ≤ 4 * acceptCount A r x) ∧
      (L x = false → ∀ ρ : Fin (2 ^ r.eval x.length),
        A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)

/-- One-sided NO-error randomized operator `co-R·C` (zero false negatives, `≤ 1/4` NO rate). -/
def InCoR (C : CompClass) (L : Lang) : Prop :=
  ∃ r : PolyExpr, ∃ A : Lang, C A ∧
    ∀ x : Word,
      (L x = true → ∀ ρ : Fin (2 ^ r.eval x.length),
        A (pairWord x (wordOfFin (r.eval x.length) ρ)) = true) ∧
      (L x = false → 4 * acceptCount A r x ≤ 2 ^ r.eval x.length)

/-- Overwhelming one-sided YES-error operator `R⁺·C` (zero false positives, `≤ 2^{-q}` YES error). -/
def OverwhelmingR (C : CompClass) (L : Lang) : Prop :=
  ∀ q : PolyExpr, ∃ r : PolyExpr, ∃ A : Lang, C A ∧
    ∀ x : Word,
      (L x = true → 2 ^ q.eval x.length * errCount A r L x ≤ 2 ^ r.eval x.length) ∧
      (L x = false → ∀ ρ : Fin (2 ^ r.eval x.length),
        A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false)

/-- Overwhelming one-sided NO-error operator `co-R⁺·C` (zero false negatives, `≤ 2^{-q}` NO error). -/
def OverwhelmingCoR (C : CompClass) (L : Lang) : Prop :=
  ∀ q : PolyExpr, ∃ r : PolyExpr, ∃ A : Lang, C A ∧
    ∀ x : Word,
      (L x = true → ∀ ρ : Fin (2 ^ r.eval x.length),
        A (pairWord x (wordOfFin (r.eval x.length) ρ)) = true) ∧
      (L x = false → 2 ^ q.eval x.length * errCount A r L x ≤ 2 ^ r.eval x.length)

/-! ## Section 4: Ring, Sum, and Product Closures of `#P` and `GapP` -/

/-- Bounded universal loop over `j : Fin (t.eval x.length)` in `CorePolyTimeFn`. -/
theorem core_forall_fin_poly (t : PolyExpr) {check : Word → Word → Bool}
    (hcheck : CorePolyTimeFn (fun p => [check (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun x =>
      [decide (∀ j : Fin (t.eval x.length), check x (unaryWord j.val) = true)]) := by
  let step : Word → Word → Word := fun st u =>
    let rem := fstWord st
    let rest := sndWord st
    let idx := fstWord rest
    let ok := (sndWord rest).headD false
    if rem.isEmpty then st else pairWord rem.tail (pairWord (true :: idx) [ok && check u idx])
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hidx := core_fst_of hrest
  have hok := core_headDefFalse (core_snd_of hrest)
  have hck : CorePolyTimeFn (fun p => [check (sndWord (sndWord p)) (fstWord (sndWord (fstWord (sndWord p))))]) :=
    (core_comp hcheck (core_pair hu hidx)).of_eq fun p => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun p => step (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem)
        (core_pair (core_consBit_of hidx true) (core_andBool hok hck)))).of_eq fun p => rfl
  rcases polyExpr_le_std t with ⟨ct, dt, hct⟩
  have hbdFn : CorePolyTimeFn (fun u => unaryWord (t.eval u.length)) := core_polyExpr_unary t
  have hrep : ∀ (n k : Nat) (ok : Bool) (u : Word),
      sndWord (sndWord (Nat.repeat (fun st => step st u) n
        (pairWord (unaryWord n) (pairWord (unaryWord k) [ok])))) =
      [ok && decide (∀ j : Fin n, check u (unaryWord (k + j.val)) = true)] := by
    intro n
    induction n with
    | zero =>
        intro k ok u
        simp [Nat.repeat, sndWord_pairWord]
    | succ n ih =>
        intro k ok u
        rw [repeat_succ_left]
        have hs : step (pairWord (unaryWord (n + 1)) (pairWord (unaryWord k) [ok])) u =
            pairWord (unaryWord n) (pairWord (unaryWord (k + 1)) [ok && check u (unaryWord k)]) := by
          simp [step, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ]
        rw [hs, ih (k + 1) (ok && check u (unaryWord k)) u]
        congr 1
        by_cases hall : ∀ j : Fin (n + 1), check u (unaryWord (k + j.val)) = true
        · have h0 : check u (unaryWord k) = true := by simpa using hall 0
          have htail : ∀ j : Fin n, check u (unaryWord (k + 1 + j.val)) = true := by
            intro j
            have hj := hall j.succ
            have hadd : k + (j.val + 1) = k + 1 + j.val := by omega
            simpa [Fin.val_succ, hadd] using hj
          simp [hall, h0, htail]
        · simp only [hall, decide_false, Bool.and_false]
          by_cases h0 : check u (unaryWord k) = true
          · have hntail : ¬(∀ j : Fin n, check u (unaryWord (k + 1 + j.val)) = true) := by
              intro htail
              apply hall
              intro j
              refine Fin.cases ?_ ?_ j
              · simpa using h0
              · intro i
                have hadd : k + (i.val + 1) = k + 1 + i.val := by omega
                simpa [Fin.val_succ, hadd] using htail i
            simp [h0, hntail]
          · have hf : check u (unaryWord k) = false := by
              cases hc : check u (unaryWord k) <;> simp [hc] at h0 ⊢
            simp [hf]
  have hloop := @core_loopN_bounded (fun u => unaryWord (t.eval u.length))
    (fun u => pairWord (unaryWord (t.eval u.length)) (pairWord [] [true])) step
    hbdFn (core_pair hbdFn (core_const (pairWord [] [true]))) hstep
    (fun u st => ∃ rem : Word, ∃ k : Nat, ∃ ok : Bool,
      st = pairWord rem (pairWord (unaryWord k) [ok]) ∧ rem.length + k = t.eval u.length)
    (2 * ct + 4) dt
    (fun u => ⟨unaryWord (t.eval u.length), 0, true, rfl, by simp [unaryWord_length]⟩)
    (fun u st hinv => by
      rcases hinv with ⟨rem, k, ok, rfl, hsum⟩
      have h1 : 1 ≤ (u.length + 1) ^ dt := Nat.pow_pos (Nat.succ_pos u.length)
      have ht := hct u.length
      have hbd : (pairWord rem (pairWord (unaryWord k) [ok])).length ≤
          (2 * ct + 4) * (u.length + 1) ^ dt := by
        rw [pairWord_length, pairWord_length, unaryWord_length, List.length_singleton]
        have hmul : 2 * (ct * (u.length + 1) ^ dt) = 2 * ct * (u.length + 1) ^ dt := by ring
        calc
          2 * rem.length + (2 * k + 1 + 1) + 1 ≤ 2 * (ct * (u.length + 1) ^ dt) + 3 := by omega
          _ ≤ 2 * ct * (u.length + 1) ^ dt + 4 * (u.length + 1) ^ dt := by omega
          _ = (2 * ct + 4) * (u.length + 1) ^ dt := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], k, ok, by simp [step, fstWord_pairWord], hsum⟩
      | cons b bs =>
          refine ⟨bs, k + 1, ok && check u (unaryWord k), ?_, by simp at hsum ⊢; omega⟩
          simp [step, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ])
  exact (core_snd_of (core_snd_of hloop)).of_eq fun x => by
    rw [unaryWord_length]
    have h0 : pairWord (unaryWord 0) [true] = pairWord [] [true] := rfl
    have h := hrep (t.eval x.length) 0 true x
    rw [h0] at h
    simpa using h

/-- Bounded bit-vector map over `j : Fin (t.eval x.length)` in `CorePolyTimeFn`:
produces the word of length `t.eval x.length` whose entries are `[bitFn x (unaryWord j)]`
in reverse order (sufficient for order-invariant `oddMajBits`). -/
theorem core_map_fin_poly_rev (t : PolyExpr) {bitFn : Word → Word → Bool}
    (hbit : CorePolyTimeFn (fun p => [bitFn (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun x =>
      ((List.finRange (t.eval x.length)).map (fun j => bitFn x (unaryWord j.val))).reverse) := by
  let step : Word → Word → Word := fun st u =>
    let rem := fstWord st
    let rest := sndWord st
    let idx := fstWord rest
    let acc := sndWord rest
    if rem.isEmpty then st else pairWord rem.tail (pairWord (true :: idx) (bitFn u idx :: acc))
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hidx := core_fst_of hrest
  have hacc := core_snd_of hrest
  have hbf : CorePolyTimeFn (fun p => [bitFn (sndWord (sndWord p)) (fstWord (sndWord (fstWord (sndWord p))))]) :=
    (core_comp hbit (core_pair hu hidx)).of_eq fun p => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hcons := core_iteBool hbf (core_consBit_of hacc true) (core_consBit_of hacc false)
  have hstep : CorePolyTimeFn (fun p => step (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hidx true) hcons))).of_eq fun p => by
      simp only [step]
      cases (fstWord (fstWord (sndWord p))).isEmpty with
      | true => rfl
      | false =>
          cases bitFn (sndWord (sndWord p)) (fstWord (sndWord (fstWord (sndWord p)))) <;> rfl
  rcases polyExpr_le_std t with ⟨ct, dt, hct⟩
  have hbdFn : CorePolyTimeFn (fun u => unaryWord (t.eval u.length)) := core_polyExpr_unary t
  have hrep : ∀ (n k : Nat) (acc u : Word),
      sndWord (sndWord (Nat.repeat (fun st => step st u) n
        (pairWord (unaryWord n) (pairWord (unaryWord k) acc)))) =
      ((List.finRange n).map (fun j => bitFn u (unaryWord (k + j.val)))).reverse ++ acc := by
    intro n
    induction n with
    | zero =>
        intro k acc u
        simp [Nat.repeat, sndWord_pairWord]
    | succ n ih =>
        intro k acc u
        rw [repeat_succ_left]
        have hs : step (pairWord (unaryWord (n + 1)) (pairWord (unaryWord k) acc)) u =
            pairWord (unaryWord n)
              (pairWord (unaryWord (k + 1)) (bitFn u (unaryWord k) :: acc)) := by
          simp [step, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ]
        rw [hs, ih (k + 1) (bitFn u (unaryWord k) :: acc) u]
        rw [List.finRange_succ, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.map_map]
        congr 2
        refine List.map_congr_left fun j _ => ?_
        have hadd : k + 1 + j.val = k + (j.val + 1) := by omega
        simp [Fin.val_succ, hadd]
  have hloop := @core_loopN_bounded (fun u => unaryWord (t.eval u.length))
    (fun u => pairWord (unaryWord (t.eval u.length)) (pairWord [] [])) step
    hbdFn (core_pair hbdFn (core_const (pairWord [] []))) hstep
    (fun u st => ∃ rem acc : Word, ∃ k : Nat,
      st = pairWord rem (pairWord (unaryWord k) acc) ∧
        rem.length + k = t.eval u.length ∧ acc.length = k)
    (3 * ct + 3) dt
    (fun u => ⟨unaryWord (t.eval u.length), [], 0, rfl, by simp [unaryWord_length], rfl⟩)
    (fun u st hinv => by
      rcases hinv with ⟨rem, acc, k, rfl, hsum, hacc_len⟩
      have h1 : 1 ≤ (u.length + 1) ^ dt := Nat.pow_pos (Nat.succ_pos u.length)
      have ht := hct u.length
      have hbd : (pairWord rem (pairWord (unaryWord k) acc)).length ≤
          (3 * ct + 3) * (u.length + 1) ^ dt := by
        rw [pairWord_length, pairWord_length, unaryWord_length]
        have hmul : 3 * (ct * (u.length + 1) ^ dt) = 3 * ct * (u.length + 1) ^ dt := by ring
        calc
          2 * rem.length + (2 * k + acc.length + 1) + 1 ≤ 3 * (ct * (u.length + 1) ^ dt) + 2 := by
            omega
          _ ≤ 3 * ct * (u.length + 1) ^ dt + 3 * (u.length + 1) ^ dt := by omega
          _ = (3 * ct + 3) * (u.length + 1) ^ dt := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], acc, k, by simp [step, fstWord_pairWord], hsum, hacc_len⟩
      | cons b bs =>
          refine ⟨bs, bitFn u (unaryWord k) :: acc, k + 1, ?_, by simp at hsum ⊢; omega,
            by simp [hacc_len]⟩
          simp [step, fstWord_pairWord, sndWord_pairWord, unaryWord, List.replicate_succ])
  exact (core_snd_of (core_snd_of hloop)).of_eq fun x => by
    rw [unaryWord_length]
    have h0 : pairWord (unaryWord 0) [] = pairWord [] [] := rfl
    have h := hrep (t.eval x.length) 0 [] x
    rw [h0] at h
    simpa using h

/-- Padded witness counting lemma: fixing a prefix of length `m ≤ Q` and requiring the remaining
`Q - m` bits to be `allFalse` preserves exact `#P` acceptance counts. -/
theorem card_filter_pad_allFalse {m Q : Nat} (hmQ : m ≤ Q) (P : Word → Bool) :
    (Finset.univ.filter (fun w : Fin (2 ^ Q) =>
      P ((wordOfFin Q w).take m) = true ∧ allFalse ((wordOfFin Q w).drop m) = true)).card =
    (Finset.univ.filter (fun u : Fin (2 ^ m) => P (wordOfFin m u) = true)).card := by
  have hQ : m + (Q - m) = Q := Nat.add_sub_of_le hmQ
  have hcast : ∀ {a b : Nat} (h : a = b) (i : Fin (2 ^ a)),
      wordOfFin b (finCongr (congrArg (2 ^ ·) h) i) = wordOfFin a i := by
    intro a b h i; subst h; rfl
  let e : Fin (2 ^ m) × Fin (2 ^ (Q - m)) ≃ Fin (2 ^ Q) :=
    (joinFinEquiv m (Q - m)).trans (finCongr (congrArg (2 ^ ·) hQ))
  have hword : ∀ p : Fin (2 ^ m) × Fin (2 ^ (Q - m)),
      wordOfFin Q (e p) = wordOfFin m p.1 ++ wordOfFin (Q - m) p.2 := by
    intro ⟨u, v⟩
    simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
    rw [hcast hQ, wordOfFin_joinFin]
  refine Finset.card_bij (fun (w : Fin (2 ^ Q)) _ => (e.symm w).1) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hew : wordOfFin Q w = wordOfFin m (e.symm w).1 ++ wordOfFin (Q - m) (e.symm w).2 := by
      have h1 := hword (e.symm w)
      simpa using h1
    rw [hew, List.take_left' (wordOfFin_length m _)] at hw
    exact hw.1
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    have hzero : ∀ w : Fin (2 ^ Q), allFalse ((wordOfFin Q w).drop m) = true →
        (e.symm w).2 = ⟨0, Nat.two_pow_pos (Q - m)⟩ := by
      intro w hdrop
      have hew : wordOfFin Q w = wordOfFin m (e.symm w).1 ++ wordOfFin (Q - m) (e.symm w).2 := by
        simpa using hword (e.symm w)
      rw [hew, List.drop_left' (wordOfFin_length m _)] at hdrop
      have hrep := (allFalse_eq_true_iff _).mp hdrop
      rw [wordOfFin_length] at hrep
      apply wordOfFin_injective (Q - m)
      rw [hrep, wordOfFin_zero]
    have h2 : (e.symm w₁).2 = (e.symm w₂).2 := by
      rw [hzero w₁ hw₁.2, hzero w₂ hw₂.2]
    exact e.symm.injective (Prod.ext heq h2)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨e (u, ⟨0, Nat.two_pow_pos (Q - m)⟩), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hword,
      List.take_left' (wordOfFin_length m _), List.drop_left' (wordOfFin_length m _), hu,
      true_and, wordOfFin_zero]
    rw [allFalse_eq_true_iff, List.length_replicate]

/-- The zero function `fun _ => 0` lies in `#P`. -/
theorem sharpP_zero : InSharpP (fun _ => 0) := by
  refine ⟨.const 0, fun _ => false, core_const [false], fun x => ?_⟩
  simp [sharpCount]

/-- The constant-one function `fun _ => 1` lies in `#P`. -/
theorem sharpP_one : InSharpP (fun _ => 1) := by
  refine ⟨.const 0, fun _ => true, core_const [true], fun x => ?_⟩
  simp only [sharpCount, PolyExpr.eval, Finset.filter_true]
  rfl

/-- Indicator `fun x => if L x then 1 else 0` of any `InP` language lies in `#P`. -/
theorem sharpP_of_inP {L : Lang} (hL : InP L) :
    InSharpP (fun x => if L x = true then 1 else 0) := by
  refine ⟨.const 0, fun z => L (fstWord z), core_comp hL core_fst, fun x => ?_⟩
  unfold sharpCount
  simp only [PolyExpr.eval, fstWord_pairWord]
  cases hLx : L x
  · simp
  · simp only [Finset.filter_true, ↓reduceIte]
    rfl

/-- `#P` is closed under pullback along any `CorePolyTimeFn`. -/
theorem sharpP_pullback {f : Word → Nat} {g : Word → Word}
    (hf : InSharpP f) (hg : CorePolyTimeFn g) :
    InSharpP (fun x => f (g x)) := by
  rcases hf with ⟨q, V, hV, hspec⟩
  rcases corePolyTimeFn_length_polyExpr hg with ⟨pg, hpg⟩
  let Q : PolyExpr := q.comp pg
  let V' : Lang := fun z =>
    let x := fstWord z
    let w := sndWord z
    let y := g x
    let mU := unaryWord (q.eval y.length)
    V (pairWord y (takeUnaryW mU w)) && allFalse (dropUnaryW mU w)
  have hV' : InP V' := by
    have hx := core_fst
    have hw := core_snd
    have hy := core_comp hg hx
    have hmU := core_comp (core_polyExpr_unary q) hy
    exact core_andBool (core_comp hV (core_pair hy (core_takeUnaryW hmU hw)))
      (core_allFalse (core_dropUnaryW hmU hw))
  refine ⟨Q, V', hV', fun x => ?_⟩
  dsimp only
  rw [hspec (g x)]
  unfold sharpCount
  have hmQ : q.eval (g x).length ≤ Q.eval x.length := by
    simpa only [Q, PolyExpr.eval_comp] using q.eval_mono (hpg x)
  have hcongr : (Finset.univ.filter (fun w : Fin (2 ^ Q.eval x.length) =>
      V' (pairWord x (wordOfFin (Q.eval x.length) w)) = true)).card =
    (Finset.univ.filter (fun w : Fin (2 ^ Q.eval x.length) =>
      V (pairWord (g x) ((wordOfFin (Q.eval x.length) w).take (q.eval (g x).length))) = true ∧
      allFalse ((wordOfFin (Q.eval x.length) w).drop (q.eval (g x).length)) = true)).card := by
    congr 1
    ext w
    simp [V', fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length]
  rw [hcongr]
  exact (card_filter_pad_allFalse hmQ (fun u => V (pairWord (g x) u))).symm

/-- `#P` is closed under addition `f₁ + f₂`. -/
theorem sharpP_add {f₁ f₂ : Word → Nat} (h₁ : InSharpP f₁) (h₂ : InSharpP f₂) :
    InSharpP (fun x => f₁ x + f₂ x) := by
  rcases h₁ with ⟨q₁, V₁, hV₁, hs₁⟩
  rcases h₂ with ⟨q₂, V₂, hV₂, hs₂⟩
  let qSum : PolyExpr := .add q₁ q₂
  let Q : PolyExpr := .add (.const 1) qSum
  let V : Lang := fun z =>
    let x := fstWord z
    let w := sndWord z
    let b := w.headD false
    let rest := w.tail
    let m₁U := unaryWord (q₁.eval x.length)
    let m₂U := unaryWord (q₂.eval x.length)
    if b then V₂ (pairWord x (takeUnaryW m₂U rest)) && allFalse (dropUnaryW m₂U rest)
    else V₁ (pairWord x (takeUnaryW m₁U rest)) && allFalse (dropUnaryW m₁U rest)
  have hV : InP V := by
    have hx := core_fst
    have hw := core_snd
    have hb := core_headDefFalse hw
    have hrest := core_tailW_of hw
    have hm₁ := core_comp (core_polyExpr_unary q₁) hx
    have hm₂ := core_comp (core_polyExpr_unary q₂) hx
    have hbr2 : CorePolyTimeFn (fun z =>
        [V₂ (pairWord (fstWord z) (takeUnaryW (unaryWord (q₂.eval (fstWord z).length)) (sndWord z).tail)) &&
         allFalse (dropUnaryW (unaryWord (q₂.eval (fstWord z).length)) (sndWord z).tail)]) :=
      core_andBool (core_comp hV₂ (core_pair hx (core_takeUnaryW hm₂ hrest)))
        (core_allFalse (core_dropUnaryW hm₂ hrest))
    have hbr1 : CorePolyTimeFn (fun z =>
        [V₁ (pairWord (fstWord z) (takeUnaryW (unaryWord (q₁.eval (fstWord z).length)) (sndWord z).tail)) &&
         allFalse (dropUnaryW (unaryWord (q₁.eval (fstWord z).length)) (sndWord z).tail)]) :=
      core_andBool (core_comp hV₁ (core_pair hx (core_takeUnaryW hm₁ hrest)))
        (core_allFalse (core_dropUnaryW hm₁ hrest))
    exact (core_iteBool hb hbr2 hbr1).of_eq fun z => by
      simp only [V]
      cases (sndWord z).headD false <;> rfl
  refine ⟨Q, V, hV, fun x => ?_⟩
  dsimp only
  rw [hs₁ x, hs₂ x]
  unfold sharpCount
  let e : Fin (2 ^ 1) × Fin (2 ^ qSum.eval x.length) ≃ Fin (2 ^ Q.eval x.length) :=
    joinFinEquiv 1 (qSum.eval x.length)
  have hbij : (Finset.univ.filter (fun w : Fin (2 ^ Q.eval x.length) =>
      V (pairWord x (wordOfFin (Q.eval x.length) w)) = true)).card =
    (Finset.univ.filter (fun p : Fin (2 ^ 1) × Fin (2 ^ qSum.eval x.length) =>
      V (pairWord x (wordOfFin (Q.eval x.length) (e p))) = true)).card := by
    refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw; simp at hw ⊢; exact hw
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro p hp; refine ⟨e p, ?_, by simp⟩; simp at hp ⊢; exact hp
  have hsplit : ∀ p : Fin (2 ^ 1) × Fin (2 ^ qSum.eval x.length),
      wordOfFin (Q.eval x.length) (e p) =
        decide (p.1.val = 1) :: wordOfFin (qSum.eval x.length) p.2 := by
    intro ⟨b, u⟩
    change wordOfFin (1 + qSum.eval x.length) (joinFin 1 (qSum.eval x.length) (b, u)) = _
    rw [wordOfFin_joinFin]
    have hb : b.val < 2 := by simpa using b.isLt
    have hmod : b.val % 2 = b.val := Nat.mod_eq_of_lt hb
    simp [wordOfFin, hmod]
  have hsum2 : ∀ F : Fin (2 ^ 1) → Nat,
      ∑ b : Fin (2 ^ 1), F b = F ⟨0, by decide⟩ + F ⟨1, by decide⟩ := by
    intro F
    change ∑ b : Fin 2, F b = _
    rw [Fin.sum_univ_two]
    rfl
  have h0 : (∑ u : Fin (2 ^ qSum.eval x.length),
      if V (pairWord x (wordOfFin (Q.eval x.length) (e (⟨0, by decide⟩, u)))) = true then 1 else 0) =
      (Finset.univ.filter (fun u : Fin (2 ^ q₁.eval x.length) =>
        V₁ (pairWord x (wordOfFin (q₁.eval x.length) u)) = true)).card := by
    rw [← Finset.card_filter]
    have h1 : (Finset.univ.filter (fun u : Fin (2 ^ qSum.eval x.length) =>
        V (pairWord x (wordOfFin (Q.eval x.length) (e (⟨0, by decide⟩, u)))) = true)).card =
      (Finset.univ.filter (fun u : Fin (2 ^ qSum.eval x.length) =>
        V₁ (pairWord x ((wordOfFin (qSum.eval x.length) u).take (q₁.eval x.length))) = true ∧
        allFalse ((wordOfFin (qSum.eval x.length) u).drop (q₁.eval x.length)) = true)).card := by
      congr 1; ext u
      simp [hsplit, V, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
        unaryWord_length]
    rw [h1]
    exact card_filter_pad_allFalse (by simp [qSum, PolyExpr.eval]) (fun u => V₁ (pairWord x u))
  have h1 : (∑ u : Fin (2 ^ qSum.eval x.length),
      if V (pairWord x (wordOfFin (Q.eval x.length) (e (⟨1, by decide⟩, u)))) = true then 1 else 0) =
      (Finset.univ.filter (fun u : Fin (2 ^ q₂.eval x.length) =>
        V₂ (pairWord x (wordOfFin (q₂.eval x.length) u)) = true)).card := by
    rw [← Finset.card_filter]
    have h2 : (Finset.univ.filter (fun u : Fin (2 ^ qSum.eval x.length) =>
        V (pairWord x (wordOfFin (Q.eval x.length) (e (⟨1, by decide⟩, u)))) = true)).card =
      (Finset.univ.filter (fun u : Fin (2 ^ qSum.eval x.length) =>
        V₂ (pairWord x ((wordOfFin (qSum.eval x.length) u).take (q₂.eval x.length))) = true ∧
        allFalse ((wordOfFin (qSum.eval x.length) u).drop (q₂.eval x.length)) = true)).card := by
      congr 1; ext u
      simp [hsplit, V, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
        unaryWord_length]
    rw [h2]
    exact card_filter_pad_allFalse (by simp [qSum, PolyExpr.eval]) (fun u => V₂ (pairWord x u))
  symm
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type, hsum2, h0, h1]

/-- Every constant natural number function `fun _ => c` lies in `#P`. -/
theorem sharpP_const (c : Nat) : InSharpP (fun _ => c) := by
  induction c with
  | zero => exact sharpP_zero
  | succ c ih => exact sharpP_add ih sharpP_one

/-- `#P` is closed under multiplication `f₁ * f₂`. -/
theorem sharpP_mul {f₁ f₂ : Word → Nat} (h₁ : InSharpP f₁) (h₂ : InSharpP f₂) :
    InSharpP (fun x => f₁ x * f₂ x) := by
  rcases h₁ with ⟨q₁, V₁, hV₁, hs₁⟩
  rcases h₂ with ⟨q₂, V₂, hV₂, hs₂⟩
  let Q : PolyExpr := .add q₁ q₂
  let V : Lang := fun z =>
    let x := fstWord z
    let w := sndWord z
    let m₁U := unaryWord (q₁.eval x.length)
    V₁ (pairWord x (takeUnaryW m₁U w)) && V₂ (pairWord x (dropUnaryW m₁U w))
  have hV : InP V := by
    have hx := core_fst
    have hw := core_snd
    have hm₁ := core_comp (core_polyExpr_unary q₁) hx
    exact core_andBool (core_comp hV₁ (core_pair hx (core_takeUnaryW hm₁ hw)))
      (core_comp hV₂ (core_pair hx (core_dropUnaryW hm₁ hw)))
  refine ⟨Q, V, hV, fun x => ?_⟩
  dsimp only
  rw [hs₁ x, hs₂ x]
  unfold sharpCount
  let e := joinFinEquiv (q₁.eval x.length) (q₂.eval x.length)
  have hcard : (Finset.univ.filter (fun w : Fin (2 ^ Q.eval x.length) =>
      V (pairWord x (wordOfFin (Q.eval x.length) w)) = true)).card =
    (Finset.univ.filter (fun p : Fin (2 ^ q₁.eval x.length) × Fin (2 ^ q₂.eval x.length) =>
      V₁ (pairWord x (wordOfFin (q₁.eval x.length) p.1)) = true ∧
      V₂ (pairWord x (wordOfFin (q₂.eval x.length) p.2)) = true)).card := by
    refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hew : wordOfFin (Q.eval x.length) w =
          wordOfFin (q₁.eval x.length) (e.symm w).1 ++ wordOfFin (q₂.eval x.length) (e.symm w).2 := by
        have h := wordOfFin_joinFin (q₁.eval x.length) (q₂.eval x.length) (e.symm w).1 (e.symm w).2
        have hinv : joinFin (q₁.eval x.length) (q₂.eval x.length) (e.symm w) = w := e.apply_symm_apply w
        simpa [Q, PolyExpr.eval, hinv] using h
      simpa [V, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length,
        hew, List.take_left' (wordOfFin_length _ _), List.drop_left' (wordOfFin_length _ _)] using hw
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
      have hew : wordOfFin (Q.eval x.length) (e p) =
          wordOfFin (q₁.eval x.length) p.1 ++ wordOfFin (q₂.eval x.length) p.2 :=
        wordOfFin_joinFin (q₁.eval x.length) (q₂.eval x.length) p.1 p.2
      simp only [V, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
        unaryWord_length, hew, List.take_left' (wordOfFin_length _ _),
        List.drop_left' (wordOfFin_length _ _), Bool.and_eq_true]
      exact hp
  symm
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
  have hmul : ∀ (a : Fin (2 ^ q₁.eval x.length)),
      (∑ b : Fin (2 ^ q₂.eval x.length),
        if V₁ (pairWord x (wordOfFin (q₁.eval x.length) a)) = true ∧
           V₂ (pairWord x (wordOfFin (q₂.eval x.length) b)) = true then 1 else 0) =
      (if V₁ (pairWord x (wordOfFin (q₁.eval x.length) a)) = true then 1 else 0) *
        (Finset.univ.filter (fun b : Fin (2 ^ q₂.eval x.length) =>
          V₂ (pairWord x (wordOfFin (q₂.eval x.length) b)) = true)).card := by
    intro a
    by_cases ha : V₁ (pairWord x (wordOfFin (q₁.eval x.length) a)) = true
    · simp only [ha, true_and, ↓reduceIte, one_mul]
      rw [Finset.card_filter]
    · simp [ha]
  simp_rw [hmul]
  rw [← Finset.sum_mul, ← Finset.card_filter]

/-- `#P` is closed under constant powers `f x ^ k`. -/
theorem sharpP_pow {f : Word → Nat} (hf : InSharpP f) (k : Nat) :
    InSharpP (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using sharpP_one
  | succ k ih =>
      simpa [Nat.pow_succ] using sharpP_mul ih hf

/-- Masking a `#P` function by an `InP` predicate stays in `#P`. -/
theorem sharpP_mul_inP {f : Word → Nat} {L : Lang} (hf : InSharpP f) (hL : InP L) :
    InSharpP (fun x => if L x = true then f x else 0) := by
  have hm := sharpP_mul hf (sharpP_of_inP hL)
  rcases hm with ⟨q, V, hV, hs⟩
  refine ⟨q, V, hV, fun x => ?_⟩
  have hx := hs x
  cases hLx : L x <;> simpa [hLx] using hx

/-- `#P` is closed under exponential sums `∑ y : Fin (2 ^ m(|x|)), f (pairWord x y)`. -/
theorem sharpP_exp_sum {f : Word → Nat} (hf : InSharpP f) (m : PolyExpr) :
    InSharpP (fun x => ∑ y : Fin (2 ^ m.eval x.length),
      f (pairWord x (wordOfFin (m.eval x.length) y))) := by
  rcases hf with ⟨q, V, hV, hs⟩
  let qY : PolyExpr := q.comp (PolyExpr.pairLen m)
  let Q : PolyExpr := .add m qY
  let V' : Lang := fun z =>
    let x := fstWord z
    let w := sndWord z
    let mU := unaryWord (m.eval x.length)
    V (pairWord (pairWord x (takeUnaryW mU w)) (dropUnaryW mU w))
  have hV' : InP V' := by
    have hx := core_fst
    have hw := core_snd
    have hmU := core_comp (core_polyExpr_unary m) hx
    exact core_comp hV (core_pair (core_pair hx (core_takeUnaryW hmU hw)) (core_dropUnaryW hmU hw))
  refine ⟨Q, V', hV', fun x => ?_⟩
  unfold sharpCount
  let e := joinFinEquiv (m.eval x.length) (qY.eval x.length)
  have hcard : (Finset.univ.filter (fun w : Fin (2 ^ Q.eval x.length) =>
      V' (pairWord x (wordOfFin (Q.eval x.length) w)) = true)).card =
    (Finset.univ.filter (fun p : Fin (2 ^ m.eval x.length) × Fin (2 ^ qY.eval x.length) =>
      V (pairWord (pairWord x (wordOfFin (m.eval x.length) p.1))
        (wordOfFin (qY.eval x.length) p.2)) = true)).card := by
    refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hew : wordOfFin (Q.eval x.length) w =
          wordOfFin (m.eval x.length) (e.symm w).1 ++ wordOfFin (qY.eval x.length) (e.symm w).2 := by
        have h := wordOfFin_joinFin (m.eval x.length) (qY.eval x.length) (e.symm w).1 (e.symm w).2
        have hinv : joinFin (m.eval x.length) (qY.eval x.length) (e.symm w) = w := e.apply_symm_apply w
        simpa [Q, PolyExpr.eval, hinv] using h
      simpa [V', fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length,
        hew, List.take_left' (wordOfFin_length _ _), List.drop_left' (wordOfFin_length _ _)] using hw
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
      have hew : wordOfFin (Q.eval x.length) (e p) =
          wordOfFin (m.eval x.length) p.1 ++ wordOfFin (qY.eval x.length) p.2 :=
        wordOfFin_joinFin (m.eval x.length) (qY.eval x.length) p.1 p.2
      simp only [V', fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
        unaryWord_length, hew, List.take_left' (wordOfFin_length _ _),
        List.drop_left' (wordOfFin_length _ _)]
      exact hp
  symm
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hs (pairWord x (wordOfFin (m.eval x.length) y))]
  unfold sharpCount
  have hlen : q.eval (pairWord x (wordOfFin (m.eval x.length) y)).length = qY.eval x.length := by
    simp only [qY, PolyExpr.eval_comp, PolyExpr.eval_pairLen, pairWord_length, wordOfFin_length]
  rw [hlen, Finset.card_filter]

/-- `#P` is closed under polynomial-length sums `∑ i : Fin (t(|x|)), f (pairWord x (unaryWord i))`. -/
theorem sharpP_poly_sum {f : Word → Nat} (hf : InSharpP f) (t : PolyExpr) :
    InSharpP (fun x => ∑ i : Fin (t.eval x.length), f (pairWord x (unaryWord i.val))) := by
  let g : Word → Nat := fun z =>
    if isUnaryPrefix (sndWord z) = true then
      f (pairWord (fstWord z) (leadingTrues (sndWord z)))
    else 0
  have hg : InSharpP g :=
    sharpP_mul_inP
      (sharpP_pullback hf (core_pair core_fst (core_leadingTrues core_snd)))
      (core_isUnaryPrefix core_snd)
  rcases sharpP_exp_sum hg t with ⟨Q, V, hV, hs⟩
  refine ⟨Q, V, hV, fun x => ?_⟩
  rw [← hs x]
  let encodeIdx : Fin (t.eval x.length) → Fin (2 ^ t.eval x.length) := fun i =>
    finOfWord (t.eval x.length)
      (unaryWord i.val ++ List.replicate (t.eval x.length - i.val) false)
      (by simp only [List.length_append, unaryWord_length, List.length_replicate]; omega)
  have hval : ∀ i : Fin (t.eval x.length),
      g (pairWord x (wordOfFin (t.eval x.length) (encodeIdx i))) =
        f (pairWord x (unaryWord i.val)) := by
    intro i
    have hw : wordOfFin (t.eval x.length) (encodeIdx i) =
        unaryWord i.val ++ List.replicate (t.eval x.length - i.val) false :=
      wordOfFin_finOfWord _ _ _
    have hpref : isUnaryPrefix (wordOfFin (t.eval x.length) (encodeIdx i)) = true := by
      rw [isUnaryPrefix_iff (t.eval x.length) _ (wordOfFin_length _ _)]
      exact ⟨i, hw⟩
    have hlt : leadingTrues (wordOfFin (t.eval x.length) (encodeIdx i)) = unaryWord i.val := by
      rw [hw]; exact leadingTrues_unaryPrefix i.isLt
    simp [g, fstWord_pairWord, sndWord_pairWord, hpref, hlt]
  have hfilt : (∑ y : Fin (2 ^ t.eval x.length),
      g (pairWord x (wordOfFin (t.eval x.length) y))) =
    ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ t.eval x.length) =>
      isUnaryPrefix (wordOfFin (t.eval x.length) y) = true),
      g (pairWord x (wordOfFin (t.eval x.length) y)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hp : isUnaryPrefix (wordOfFin (t.eval x.length) y) = true
    · simp [hp]
    · simp [g, sndWord_pairWord, hp]
  dsimp only
  rw [hfilt]
  refine Finset.sum_bij (fun (i : Fin (t.eval x.length)) _ => encodeIdx i) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isUnaryPrefix_iff (t.eval x.length) _ (wordOfFin_length _ _)]
    exact ⟨i, wordOfFin_finOfWord _ _ _⟩
  · intro i₁ _ i₂ _ heq
    have hw := congrArg (wordOfFin (t.eval x.length)) heq
    rw [wordOfFin_finOfWord, wordOfFin_finOfWord] at hw
    have hlt := congrArg leadingTrues hw
    rw [leadingTrues_unaryPrefix i₁.isLt, leadingTrues_unaryPrefix i₂.isLt] at hlt
    exact Fin.ext (unaryWord_inj hlt)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases (isUnaryPrefix_iff (t.eval x.length) _ (wordOfFin_length _ _)).mp hy with ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    apply wordOfFin_injective (t.eval x.length)
    rw [wordOfFin_finOfWord, hi]
  · intro i _
    exact (hval i).symm

/-- `#P` is closed under polynomial-length products
`∏ i : Fin (t(|x|)), f (pairWord x (unaryWord i))`. -/
theorem sharpP_poly_prod {f : Word → Nat} (hf : InSharpP f) (t : PolyExpr) :
    InSharpP (fun x => ∏ i : Fin (t.eval x.length), f (pairWord x (unaryWord i.val))) := by
  rcases hf with ⟨q, V, hV, hs⟩
  let qMax : PolyExpr := q.comp (PolyExpr.pairLen t)
  let Q : PolyExpr := .mul t qMax
  let check : Word → Word → Bool := fun p idxU =>
    let x := fstWord p
    let W := sndWord p
    let qMaxU := unaryWord (qMax.eval x.length)
    let wi := sliceChunk idxU qMaxU W
    let xi := pairWord x idxU
    let miU := unaryWord (q.eval xi.length)
    V (pairWord xi (takeUnaryW miU wi)) && allFalse (dropUnaryW miU wi)
  have hcheck : CorePolyTimeFn (fun p => [check (fstWord p) (sndWord p)]) := by
    have hp := core_fst
    have hidx := core_snd
    have hx := core_fst_of hp
    have hW := core_snd_of hp
    have hqMax := core_comp (core_polyExpr_unary qMax) hx
    have hwi := core_sliceChunk hidx hqMax hW
    have hxi := core_pair hx hidx
    have hmi := core_comp (core_polyExpr_unary q) hxi
    exact core_andBool (core_comp hV (core_pair hxi (core_takeUnaryW hmi hwi)))
      (core_allFalse (core_dropUnaryW hmi hwi))
  let tFst : PolyExpr := t
  have hV' : InP (fun z =>
      decide (∀ j : Fin (t.eval (fstWord z).length), check z (unaryWord j.val) = true)) := by
    -- Loop up to `t.eval (fstWord z).length` using `core_forall_fin_poly` via `t.eval z.length`
    -- guarded by `j < t.eval (fstWord z).length`!
    let checkGuard : Word → Word → Bool := fun z idxU =>
      if unaryLeW (unaryWord (t.eval (fstWord z).length)) idxU then true else check z idxU
    have hcheckGuard : CorePolyTimeFn (fun p => [checkGuard (fstWord p) (sndWord p)]) :=
      (core_iteBool
        (core_unaryLeW (core_comp (core_polyExpr_unary t) (core_fst_of core_fst)) core_snd)
        (core_const [true]) hcheck).of_eq fun p => by
          simp only [checkGuard]
          cases unaryLeW (unaryWord (t.eval (fstWord (fstWord p)).length)) (sndWord p) <;> rfl
    exact (core_forall_fin_poly t hcheckGuard).of_eq fun z => by
      congr 1
      have hle : t.eval (fstWord z).length ≤ t.eval z.length :=
        t.eval_mono (fstWord_length_le z)
      dsimp only
      congr 1
      apply propext
      constructor
      · intro hall j
        have hlt : j.val < t.eval z.length := lt_of_lt_of_le j.isLt hle
        have hj := hall ⟨j.val, hlt⟩
        have hnot : ¬(t.eval (fstWord z).length ≤ j.val) := Nat.not_le.mpr j.isLt
        simpa [checkGuard, unaryLeW_eq, unaryWord_length, hnot] using hj
      · intro hall j
        by_cases hlt : j.val < t.eval (fstWord z).length
        · have hnot : ¬(t.eval (fstWord z).length ≤ j.val) := Nat.not_le.mpr hlt
          simpa [checkGuard, unaryLeW_eq, unaryWord_length, hnot] using hall ⟨j.val, hlt⟩
        · have hge : t.eval (fstWord z).length ≤ j.val := Nat.le_of_not_lt hlt
          simp [checkGuard, unaryLeW_eq, unaryWord_length, hge]
  refine ⟨Q, _, hV', fun x => ?_⟩
  dsimp only
  unfold sharpCount
  let e := tupleFinEquiv (t.eval x.length) (qMax.eval x.length)
  have hW_slice : ∀ (W : Fin (2 ^ Q.eval x.length)) (j : Fin (t.eval x.length)),
      sliceChunk (unaryWord j.val) (unaryWord (qMax.eval x.length))
        (wordOfFin (Q.eval x.length) W) = wordOfFin (qMax.eval x.length) (e.symm W j) := by
    intro W j
    change sliceChunk (unaryWord j.val) (unaryWord (qMax.eval x.length))
      (wordOfFin (t.eval x.length * qMax.eval x.length) W) = _
    have hinv : e (e.symm W) = W := e.apply_symm_apply W
    conv_lhs => rw [← hinv]
    exact sliceChunk_tupleFinEquiv (t.eval x.length) (qMax.eval x.length) (e.symm W) j
  have hV_iff : ∀ (W : Fin (2 ^ Q.eval x.length)),
      (decide (∀ j : Fin (t.eval (fstWord (pairWord x (wordOfFin (Q.eval x.length) W))).length),
        check (pairWord x (wordOfFin (Q.eval x.length) W)) (unaryWord j.val) = true) = true) ↔
      (∀ j : Fin (t.eval x.length),
        let xi := pairWord x (unaryWord j.val)
        V (pairWord xi ((wordOfFin (qMax.eval x.length) (e.symm W j)).take (q.eval xi.length))) = true ∧
        allFalse ((wordOfFin (qMax.eval x.length) (e.symm W j)).drop (q.eval xi.length)) = true) := by
    intro W
    rw [fstWord_pairWord, decide_eq_true_eq]
    refine forall_congr' fun j => ?_
    simp only [check, fstWord_pairWord, sndWord_pairWord, hW_slice W j, takeUnaryW_eq,
      dropUnaryW_eq, unaryWord_length, Bool.and_eq_true]
  have hbij : (Finset.univ.filter (fun W : Fin (2 ^ Q.eval x.length) =>
      decide (∀ j : Fin (t.eval (fstWord (pairWord x (wordOfFin (Q.eval x.length) W))).length),
        check (pairWord x (wordOfFin (Q.eval x.length) W)) (unaryWord j.val) = true) = true)).card =
    (Finset.univ.filter (fun tup : Fin (t.eval x.length) → Fin (2 ^ qMax.eval x.length) =>
      ∀ j : Fin (t.eval x.length),
        let xi := pairWord x (unaryWord j.val)
        V (pairWord xi ((wordOfFin (qMax.eval x.length) (tup j)).take (q.eval xi.length))) = true ∧
        allFalse ((wordOfFin (qMax.eval x.length) (tup j)).drop (q.eval xi.length)) = true)).card := by
    refine Finset.card_bij (fun W _ => e.symm W) ?_ ?_ ?_
    · intro W hW
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
      exact (hV_iff W).mp hW
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro tup htup
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htup
      refine ⟨e tup, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply tup⟩
      rw [hV_iff (e tup), e.symm_apply_apply]
      exact htup
  symm
  rw [hbij, Finset.card_filter]
  let P : Fin (t.eval x.length) → Fin (2 ^ qMax.eval x.length) → Prop := fun j w =>
    let xi := pairWord x (unaryWord j.val)
    V (pairWord xi ((wordOfFin (qMax.eval x.length) w).take (q.eval xi.length))) = true ∧
    allFalse ((wordOfFin (qMax.eval x.length) w).drop (q.eval xi.length)) = true
  have hprod : (∏ j : Fin (t.eval x.length),
      ∑ w : Fin (2 ^ qMax.eval x.length), if P j w then 1 else 0) =
    ∑ tup : Fin (t.eval x.length) → Fin (2 ^ qMax.eval x.length),
      ∏ j : Fin (t.eval x.length), if P j (tup j) then 1 else 0 :=
    Fintype.prod_sum _
  have hrhs : (∑ tup : Fin (t.eval x.length) → Fin (2 ^ qMax.eval x.length),
      if ∀ j : Fin (t.eval x.length), P j (tup j) then 1 else 0) =
    ∑ tup : Fin (t.eval x.length) → Fin (2 ^ qMax.eval x.length),
      ∏ j : Fin (t.eval x.length), if P j (tup j) then 1 else 0 := by
    refine Finset.sum_congr rfl fun tup _ => ?_
    by_cases hall : ∀ j : Fin (t.eval x.length), P j (tup j)
    · rw [ite_eq_left_iff.mpr (fun h => (h hall).elim)]
      symm
      exact Finset.prod_eq_one fun j _ => ite_eq_left_iff.mpr (fun h => (h (hall j)).elim)
    · rw [ite_eq_right_iff.mpr (fun h => (hall h).elim)]
      have hex : ∃ j₀ : Fin (t.eval x.length), ¬P j₀ (tup j₀) := Classical.not_forall.mp hall
      rcases hex with ⟨j₀, hj₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr (fun h => (hj₀ h).elim))
  change (∑ tup : Fin (t.eval x.length) → Fin (2 ^ qMax.eval x.length),
    if ∀ j : Fin (t.eval x.length), P j (tup j) then 1 else 0) = _
  rw [hrhs, ← hprod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hs (pairWord x (unaryWord j.val))]
  unfold sharpCount
  rw [← Finset.card_filter]
  have hmQ : q.eval (pairWord x (unaryWord j.val)).length ≤ qMax.eval x.length := by
    simp only [qMax, PolyExpr.eval_comp, PolyExpr.eval_pairLen]
    refine q.eval_mono ?_
    rw [pairWord_length, unaryWord_length]
    have := j.isLt
    omega
  exact card_filter_pad_allFalse hmQ (fun u => V (pairWord (pairWord x (unaryWord j.val)) u))

/-- Every `#P` function embeds into `GapP`. -/
theorem gapP_of_sharpP {f : Word → Nat} (hf : InSharpP f) :
    InGapP (fun x => (f x : Int)) :=
  ⟨f, fun _ => 0, hf, sharpP_zero, fun x => by simp⟩

/-- Every constant integer function lies in `GapP`. -/
theorem gapP_const (c : Int) : InGapP (fun _ => c) := by
  cases c with
  | ofNat n =>
      exact ⟨fun _ => n, fun _ => 0, sharpP_const n, sharpP_zero, fun _ => by simp⟩
  | negSucc n =>
      exact ⟨fun _ => 0, fun _ => n + 1, sharpP_zero, sharpP_const (n + 1),
        fun _ => by dsimp only; omega⟩

/-- `GapP` is closed under pullback along any `CorePolyTimeFn`. -/
theorem gapP_pullback {f : Word → Int} {g : Word → Word}
    (hf : InGapP f) (hg : CorePolyTimeFn g) :
    InGapP (fun x => f (g x)) := by
  rcases hf with ⟨a, b, ha, hb, hs⟩
  exact ⟨fun x => a (g x), fun x => b (g x), sharpP_pullback ha hg, sharpP_pullback hb hg,
    fun x => hs (g x)⟩

/-- `GapP` is closed under addition. -/
theorem gapP_add {f g : Word → Int} (hf : InGapP f) (hg : InGapP g) :
    InGapP (fun x => f x + g x) := by
  rcases hf with ⟨a₁, b₁, ha₁, hb₁, hs₁⟩
  rcases hg with ⟨a₂, b₂, ha₂, hb₂, hs₂⟩
  exact ⟨fun x => a₁ x + a₂ x, fun x => b₁ x + b₂ x, sharpP_add ha₁ ha₂, sharpP_add hb₁ hb₂,
    fun x => by dsimp only; rw [hs₁ x, hs₂ x]; push_cast; ring⟩

/-- `GapP` is closed under negation. -/
theorem gapP_neg {f : Word → Int} (hf : InGapP f) :
    InGapP (fun x => -f x) := by
  rcases hf with ⟨a, b, ha, hb, hs⟩
  exact ⟨b, a, hb, ha, fun x => by dsimp only; rw [hs x]; ring⟩

/-- `GapP` is closed under subtraction. -/
theorem gapP_sub {f g : Word → Int} (hf : InGapP f) (hg : InGapP g) :
    InGapP (fun x => f x - g x) := by
  have h := gapP_add hf (gapP_neg hg)
  rcases h with ⟨a, b, ha, hb, hs⟩
  exact ⟨a, b, ha, hb, fun x => by simpa [sub_eq_add_neg] using hs x⟩

/-- `GapP` is closed under multiplication. -/
theorem gapP_mul {f g : Word → Int} (hf : InGapP f) (hg : InGapP g) :
    InGapP (fun x => f x * g x) := by
  rcases hf with ⟨a₁, b₁, ha₁, hb₁, hs₁⟩
  rcases hg with ⟨a₂, b₂, ha₂, hb₂, hs₂⟩
  exact ⟨fun x => a₁ x * a₂ x + b₁ x * b₂ x, fun x => a₁ x * b₂ x + b₁ x * a₂ x,
    sharpP_add (sharpP_mul ha₁ ha₂) (sharpP_mul hb₁ hb₂),
    sharpP_add (sharpP_mul ha₁ hb₂) (sharpP_mul hb₁ ha₂),
    fun x => by dsimp only; rw [hs₁ x, hs₂ x]; push_cast; ring⟩

/-- `GapP` is closed under squaring `f x ^ 2`. -/
theorem gapP_sq {f : Word → Int} (hf : InGapP f) :
    InGapP (fun x => f x ^ 2) := by
  rcases gapP_mul hf hf with ⟨a, b, ha, hb, hs⟩
  exact ⟨a, b, ha, hb, fun x => by dsimp only; rw [sq]; exact hs x⟩

/-- `GapP` is closed under constant powers `f x ^ k`. -/
theorem gapP_pow {f : Word → Int} (hf : InGapP f) (k : Nat) :
    InGapP (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using gapP_const 1
  | succ k ih =>
      rcases gapP_mul ih hf with ⟨a, b, ha, hb, hs⟩
      exact ⟨a, b, ha, hb, fun x => by dsimp only; rw [pow_succ]; exact hs x⟩

/-- Masking a `GapP` function by an `InP` predicate stays in `GapP`. -/
theorem gapP_mul_inP {f : Word → Int} {L : Lang} (hf : InGapP f) (hL : InP L) :
    InGapP (fun x => if L x = true then f x else 0) := by
  rcases hf with ⟨a, b, ha, hb, hs⟩
  exact ⟨fun x => if L x = true then a x else 0, fun x => if L x = true then b x else 0,
    sharpP_mul_inP ha hL, sharpP_mul_inP hb hL,
    fun x => by cases hLx : L x <;> simp [hLx, hs x]⟩

/-- `GapP` is closed under polynomial-length sums
`∑ i : Fin (t(|x|)), f (pairWord x (unaryWord i))`. -/
theorem gapP_poly_sum {f : Word → Int} (hf : InGapP f) (t : PolyExpr) :
    InGapP (fun x => ∑ i : Fin (t.eval x.length), f (pairWord x (unaryWord i.val))) := by
  rcases hf with ⟨a, b, ha, hb, hs⟩
  refine ⟨fun x => ∑ i : Fin (t.eval x.length), a (pairWord x (unaryWord i.val)),
    fun x => ∑ i : Fin (t.eval x.length), b (pairWord x (unaryWord i.val)),
    sharpP_poly_sum ha t, sharpP_poly_sum hb t, fun x => ?_⟩
  simp only [hs, Finset.sum_sub_distrib, Nat.cast_sum]

/-- `GapP` is closed under exponential sums
`∑ y : Fin (2 ^ m(|x|)), f (pairWord x (wordOfFin m y))`. -/
theorem gapP_exp_sum {f : Word → Int} (hf : InGapP f) (m : PolyExpr) :
    InGapP (fun x => ∑ y : Fin (2 ^ m.eval x.length),
      f (pairWord x (wordOfFin (m.eval x.length) y))) := by
  rcases hf with ⟨a, b, ha, hb, hs⟩
  refine ⟨fun x => ∑ y : Fin (2 ^ m.eval x.length),
      a (pairWord x (wordOfFin (m.eval x.length) y)),
    fun x => ∑ y : Fin (2 ^ m.eval x.length),
      b (pairWord x (wordOfFin (m.eval x.length) y)),
    sharpP_exp_sum ha m, sharpP_exp_sum hb m, fun x => ?_⟩
  simp only [hs, Finset.sum_sub_distrib, Nat.cast_sum]

private theorem prod_sub_eq_sum_parity : ∀ (t : Nat) (a b : Fin t → Int),
    ∏ j : Fin t, (a j - b j) =
      ∑ s : Fin (2 ^ t),
        (if xorFold (wordOfFin t s) = false then (1 : Int) else -1) *
        ∏ j : Fin t, (if (wordOfFin t s).getD j.val false = false then a j else b j)
  | 0, a, b => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      change (1 : Int) = ∑ s : Fin 1, (if xorFold (wordOfFin 0 s) = false then (1 : Int) else -1) * 1
      rw [Fin.sum_univ_one]
      simp [wordOfFin, xorFold]
  | t + 1, a, b => by
      rw [Fin.prod_univ_succ, prod_sub_eq_sum_parity t (fun j => a j.succ) (fun j => b j.succ)]
      let e : Fin (2 ^ 1) × Fin (2 ^ t) ≃ Fin (2 ^ (t + 1)) :=
        (joinFinEquiv 1 t).trans (finCongr (congrArg (2 ^ ·) (Nat.add_comm 1 t)))
      have hcast : ∀ {m n : Nat} (h : m = n) (i : Fin (2 ^ m)),
          wordOfFin n (finCongr (congrArg (2 ^ ·) h) i) = wordOfFin m i := by
        intro m n h i; subst h; rfl
      have hword : ∀ p : Fin (2 ^ 1) × Fin (2 ^ t),
          wordOfFin (t + 1) (e p) = decide (p.1.val = 1) :: wordOfFin t p.2 := by
        intro ⟨c, s⟩
        simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
        rw [hcast (Nat.add_comm 1 t), wordOfFin_joinFin]
        have hc : c.val < 2 := by simpa using c.isLt
        have hmod : c.val % 2 = c.val := Nat.mod_eq_of_lt hc
        simp [wordOfFin, hmod]
      symm
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hsum2 : ∀ F : Fin (2 ^ 1) → Int, ∑ c : Fin (2 ^ 1), F c = F 0 + F 1 := by
        intro F
        change ∑ c : Fin 2, F c = F 0 + F 1
        rw [Fin.sum_univ_two]
      rw [hsum2]
      have h0 : ∀ s : Fin (2 ^ t),
          (if xorFold (wordOfFin (t + 1) (e (0, s))) = false then (1 : Int) else -1) *
            ∏ j : Fin (t + 1),
              (if (wordOfFin (t + 1) (e (0, s))).getD j.val false = false then a j else b j) =
          a 0 * ((if xorFold (wordOfFin t s) = false then (1 : Int) else -1) *
            ∏ j : Fin t, (if (wordOfFin t s).getD j.val false = false then a j.succ else b j.succ)) := by
        intro s
        rw [hword (0, s), Fin.prod_univ_succ]
        have hxf : xorFold (false :: wordOfFin t s) = xorFold (wordOfFin t s) := by
          simp [xorFold]
        have h0v : (0 : Fin (2 ^ 1)).val = 0 := rfl
        have hget0 : (false :: wordOfFin t s).getD 0 false = false := rfl
        have hgetS : ∀ j : Fin t,
            (false :: wordOfFin t s).getD j.succ.val false = (wordOfFin t s).getD j.val false :=
          fun _ => rfl
        simp only [h0v, zero_ne_one, decide_false, hxf, Fin.val_zero, hget0, hgetS, ↓reduceIte]
        ring
      have h1 : ∀ s : Fin (2 ^ t),
          (if xorFold (wordOfFin (t + 1) (e (1, s))) = false then (1 : Int) else -1) *
            ∏ j : Fin (t + 1),
              (if (wordOfFin (t + 1) (e (1, s))).getD j.val false = false then a j else b j) =
          (-b 0) * ((if xorFold (wordOfFin t s) = false then (1 : Int) else -1) *
            ∏ j : Fin t, (if (wordOfFin t s).getD j.val false = false then a j.succ else b j.succ)) := by
        intro s
        rw [hword (1, s), Fin.prod_univ_succ]
        have hxf : xorFold (true :: wordOfFin t s) = !xorFold (wordOfFin t s) := by
          have hfl : ∀ (w : Word) (init : Bool), w.foldl xor (!init) = !(w.foldl xor init) := by
            intro w
            induction w with
            | nil => intro init; rfl
            | cons c cs ih =>
                intro init
                simp only [List.foldl_cons]
                have hxc : xor (!init) c = !(xor init c) := by cases init <;> cases c <;> rfl
                rw [hxc, ih]
          simpa [xorFold] using hfl (wordOfFin t s) false
        have h1v : (1 : Fin (2 ^ 1)).val = 1 := rfl
        have hget0 : (true :: wordOfFin t s).getD 0 false = true := rfl
        have hgetS : ∀ j : Fin t,
            (true :: wordOfFin t s).getD j.succ.val false = (wordOfFin t s).getD j.val false :=
          fun _ => rfl
        simp only [h1v, decide_true, hxf, Fin.val_zero, hget0, hgetS, Bool.true_eq_false, ↓reduceIte]
        cases xorFold (wordOfFin t s) <;> simp
      simp only [h0, h1, ← Finset.mul_sum]
      ring

/-- `GapP` is closed under polynomial-length products
`∏ i : Fin (t(|x|)), f (pairWord x (unaryWord i))`. -/
theorem gapP_poly_prod {f : Word → Int} (hf : InGapP f) (t : PolyExpr) :
    InGapP (fun x => ∏ i : Fin (t.eval x.length), f (pairWord x (unaryWord i.val))) := by
  rcases hf with ⟨a, b, ha, hb, hs⟩
  let sel : Word → Nat := fun z =>
    let xs := fstWord z
    let idx := sndWord z
    let x := fstWord xs
    let s := sndWord xs
    if (dropUnaryW idx s).headD false = false then a (pairWord x idx) else b (pairWord x idx)
  have hsel : InSharpP sel := by
    let pBit : Lang := fun z => !((dropUnaryW (sndWord z) (sndWord (fstWord z))).headD false)
    have hpBit : InP pBit :=
      core_notBool (core_headDefFalse (core_dropUnaryW core_snd (core_snd_of core_fst)))
    have ha' : InSharpP (fun z => a (pairWord (fstWord (fstWord z)) (sndWord z))) :=
      sharpP_pullback ha (core_pair (core_fst_of core_fst) core_snd)
    have hb' : InSharpP (fun z => b (pairWord (fstWord (fstWord z)) (sndWord z))) :=
      sharpP_pullback hb (core_pair (core_fst_of core_fst) core_snd)
    rcases sharpP_add (sharpP_mul_inP ha' hpBit) (sharpP_mul_inP hb' (inP_compl hpBit)) with
      ⟨Q, V, hV, hspec⟩
    refine ⟨Q, V, hV, fun z => ?_⟩
    rw [← hspec z]
    dsimp only [sel, pBit]
    have haux : ∀ (c : Bool) (u v : Nat),
        (if c = false then u else v) =
          (if (!c) = true then u else 0) + (if (! !c) = true then v else 0) := by
      intro c u v; cases c <;> simp
    exact haux _ _ _
  let selProd : Word → Nat := fun xs =>
    ∏ i : Fin (t.eval (fstWord xs).length), sel (pairWord xs (unaryWord i.val))
  have hselProd : InSharpP selProd := by
    let selPad : Word → Nat := fun z =>
      if unaryLeW (unaryWord (t.eval (fstWord (fstWord z)).length)) (sndWord z) then 1 else sel z
    have hselPad : InSharpP selPad := by
      let pGe : Lang := fun z =>
        unaryLeW (unaryWord (t.eval (fstWord (fstWord z)).length)) (sndWord z)
      have hpGe : InP pGe :=
        core_unaryLeW (core_comp (core_polyExpr_unary t) (core_fst_of core_fst)) core_snd
      rcases sharpP_add (sharpP_mul_inP sharpP_one hpGe) (sharpP_mul_inP hsel (inP_compl hpGe)) with
        ⟨Q, V, hV, hspec⟩
      refine ⟨Q, V, hV, fun z => ?_⟩
      rw [← hspec z]
      dsimp only [selPad, pGe]
      have haux : ∀ (c : Bool) (u v : Nat),
          (if c = true then u else v) =
            (if c = true then u else 0) + (if (!c) = true then v else 0) := by
        intro c u v; cases c <;> simp
      exact haux _ _ _
    rcases sharpP_poly_prod hselPad t with ⟨Q, V, hV, hspec⟩
    refine ⟨Q, V, hV, fun xs => ?_⟩
    rw [← hspec xs]
    have hle : t.eval (fstWord xs).length ≤ t.eval xs.length := t.eval_mono (fstWord_length_le xs)
    have splitProd : (∏ i : Fin (t.eval xs.length), selPad (pairWord xs (unaryWord i.val))) =
        ∏ i : Fin (t.eval (fstWord xs).length), sel (pairWord xs (unaryWord i.val)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin (t.eval xs.length) => i.val < t.eval (fstWord xs).length)]
      have hge1 : (∏ i ∈ Finset.univ.filter
          (fun i : Fin (t.eval xs.length) => ¬(i.val < t.eval (fstWord xs).length)),
          selPad (pairWord xs (unaryWord i.val))) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt] at hi
        simp [selPad, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hi]
      rw [hge1, mul_one]
      refine Finset.prod_bij (fun (i : Fin (t.eval xs.length)) hi =>
          ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro i hi
        have hlt : i.val < t.eval (fstWord xs).length := (Finset.mem_filter.mp hi).2
        have hnot : ¬(t.eval (fstWord xs).length ≤ i.val) := Nat.not_le.mpr hlt
        simp [selPad, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hnot]
    exact splitProd.symm
  have hEven : InSharpP (fun x => ∑ s : Fin (2 ^ t.eval x.length),
      if (!xorFold (sndWord (pairWord x (wordOfFin (t.eval x.length) s)))) = true then
        selProd (pairWord x (wordOfFin (t.eval x.length) s))
      else 0) :=
    sharpP_exp_sum (sharpP_mul_inP hselProd (core_notBool (core_xorFold core_snd))) t
  have hOdd : InSharpP (fun x => ∑ s : Fin (2 ^ t.eval x.length),
      if xorFold (sndWord (pairWord x (wordOfFin (t.eval x.length) s))) = true then
        selProd (pairWord x (wordOfFin (t.eval x.length) s))
      else 0) :=
    sharpP_exp_sum (sharpP_mul_inP hselProd (core_xorFold core_snd)) t
  refine ⟨_, _, hEven, hOdd, fun x => ?_⟩
  dsimp only
  have hsel_eq : ∀ (s : Fin (2 ^ t.eval x.length)),
      (selProd (pairWord x (wordOfFin (t.eval x.length) s)) : Int) =
        ∏ i : Fin (t.eval x.length),
          if (wordOfFin (t.eval x.length) s).getD i.val false = false then
            (a (pairWord x (unaryWord i.val)) : Int)
          else (b (pairWord x (unaryWord i.val)) : Int) := by
    intro s
    have hsp : selProd (pairWord x (wordOfFin (t.eval x.length) s)) =
        ∏ i : Fin (t.eval x.length),
          sel (pairWord (pairWord x (wordOfFin (t.eval x.length) s)) (unaryWord i.val)) := by
      dsimp only [selProd]; rw [fstWord_pairWord]
    rw [hsp, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sel, fstWord_pairWord, sndWord_pairWord, dropUnaryW_headD_eq_getD]
    cases (wordOfFin (t.eval x.length) s).getD i.val false <;> rfl
  have hprod := prod_sub_eq_sum_parity (t.eval x.length)
    (fun i => (a (pairWord x (unaryWord i.val)) : Int))
    (fun i => (b (pairWord x (unaryWord i.val)) : Int))
  have hlhs : (∏ i : Fin (t.eval x.length), f (pairWord x (unaryWord i.val))) =
      ∏ i : Fin (t.eval x.length),
        ((a (pairWord x (unaryWord i.val)) : Int) - (b (pairWord x (unaryWord i.val)) : Int)) :=
    Finset.prod_congr rfl fun i _ => hs _
  rw [hlhs, hprod]
  simp only [sndWord_pairWord, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hsel_eq s]
  cases xorFold (wordOfFin (t.eval x.length) s) <;> simp

/-- Every `GapP` function agrees modulo `p` (`p ≥ 1`) with a `#P` function via `a + (p - 1) * b`. -/
theorem exists_sharpP_modEq_gapP {p : Nat} (hp : 1 ≤ p) {g : Word → Int} (hg : InGapP g) :
    ∃ f : Word → Nat, InSharpP f ∧ ∀ x : Word, (f x : Int) ≡ g x [ZMOD (p : Int)] := by
  rcases hg with ⟨a, b, ha, hb, hs⟩
  refine ⟨fun x => a x + (p - 1) * b x, sharpP_add ha (sharpP_mul (sharpP_const (p - 1)) hb),
    fun x => ?_⟩
  rw [hs x, Int.modEq_iff_dvd]
  refine ⟨-(b x : Int), ?_⟩
  have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := Int.ofNat_sub hp
  push_cast
  rw [hp1]
  ring

/-- For any modulus `p ≥ 2`, `InModP p L` is equivalent to `∃ g ∈ GapP, L x = true ↔ g x % p ≠ 0`. -/
theorem inModP_iff_gapP {p : Nat} (hp : 2 ≤ p) (L : Lang) :
    InModP p L ↔ ∃ g : Word → Int, InGapP g ∧ ∀ x : Word, L x = true ↔ g x % (p : Int) ≠ 0 := by
  constructor
  · rintro ⟨f, hf, hs⟩
    refine ⟨fun x => (f x : Int), gapP_of_sharpP hf, fun x => ?_⟩
    rw [hs x]
    have hmod : ((f x : Int) % (p : Int)) = ((f x % p : Nat) : Int) := by
      exact (Int.natCast_mod (f x) p).symm
    rw [hmod]
    exact Nat.cast_ne_zero.symm
  · rintro ⟨g, hg, hs⟩
    rcases exists_sharpP_modEq_gapP (Nat.le_of_succ_le hp) hg with ⟨f, hf, hmod⟩
    refine ⟨f, hf, fun x => ?_⟩
    rw [hs x]
    have hmeq : (f x : Int) % (p : Int) = g x % (p : Int) := hmod x
    rw [← hmeq, ← Int.natCast_mod]
    exact Nat.cast_ne_zero

/-! ## Section 5: Structural Closures of `P`, `PH`, `Mod_p P`, `C=P`, and `PP` -/

/-- Closure of a complexity class under polynomial-time many-one pullbacks. -/
def ClosedUnderPolyPullback (C : CompClass) : Prop :=
  ∀ {L : Lang} {g : Word → Word}, C L → CorePolyTimeFn g → C (fun x => L (g x))

/-- `(2u + 1)`-fold odd-majority vote of `A` on contiguous length-`r(|x|)` coin chunks of `sndWord z`. -/
def oddMajLang (A : Lang) (r u : PolyExpr) : Lang :=
  fun z =>
    let x := fstWord z
    let C := sndWord z
    decide (u.eval x.length <
      (Finset.univ.filter (fun j : Fin (2 * u.eval x.length + 1) =>
        A (pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) C)) = true)).card)

/-- Closure of a complexity class under polynomial-length odd-majority voting. -/
def ClosedUnderPolyOddMaj (C : CompClass) : Prop :=
  ∀ {A : Lang} (r u : PolyExpr), C A → C (oddMajLang A r u)

/-- Exact equivalence between `oddMajBits` on a mapped `finRange` list and threshold counting. -/
theorem oddMajBits_map_finRange (u : Nat) (f : Fin (2 * u + 1) → Bool) :
    oddMajBits (((List.finRange (2 * u + 1)).map f).reverse) =
      decide (u < (Finset.univ.filter (fun j : Fin (2 * u + 1) => f j = true)).card) := by
  have hcount : ∀ (t : Nat) (g : Fin t → Bool),
      trueCount (((List.finRange t).map g).reverse) =
        (Finset.univ.filter (fun j : Fin t => g j = true)).card := by
    intro t g
    unfold trueCount
    rw [List.count_reverse, Finset.card_filter]
    induction t with
    | zero => simp
    | succ t ih =>
        rw [List.finRange_succ, List.map_cons, List.count_cons, List.map_map, Fin.sum_univ_succ]
        have hih := ih (fun j => g j.succ)
        simp only [Function.comp_def] at hih ⊢
        rw [hih]
        cases g 0 <;> simp [Nat.add_comm]
  have hsum := trueCount_add_falseCount (((List.finRange (2 * u + 1)).map f).reverse)
  have hlen : (((List.finRange (2 * u + 1)).map f).reverse).length = 2 * u + 1 := by simp
  rw [hlen, hcount] at hsum
  unfold oddMajBits
  rw [hcount]
  by_cases h : u < (Finset.univ.filter (fun j : Fin (2 * u + 1) => f j = true)).card
  · have hlt : falseCount (((List.finRange (2 * u + 1)).map f).reverse) <
        (Finset.univ.filter (fun j : Fin (2 * u + 1) => f j = true)).card := by omega
    simp [h, hlt]
  · have hle : ¬(falseCount (((List.finRange (2 * u + 1)).map f).reverse) <
        (Finset.univ.filter (fun j : Fin (2 * u + 1) => f j = true)).card) := by omega
    simp [h, hle]

/-- `InP` is closed under polynomial-time pullbacks. -/
theorem inP_closedUnderPolyPullback : ClosedUnderPolyPullback InP :=
  fun hL hg => core_comp hL hg

/-- `InP` is closed under polynomial-length odd-majority voting. -/
theorem inP_closedUnderPolyOddMaj : ClosedUnderPolyOddMaj InP := by
  intro A r u hA
  let t : PolyExpr := .add (.mul (.const 2) u) (.const 1)
  let bitFn : Word → Word → Bool := fun z idx =>
    A (pairWord (fstWord z) (sliceChunk idx (unaryWord (r.eval (fstWord z).length)) (sndWord z)))
  have hbit : CorePolyTimeFn (fun p => [bitFn (fstWord p) (sndWord p)]) := by
    have hz := core_fst
    have hidx := core_snd
    have hx := core_fst_of hz
    have hC := core_snd_of hz
    have hr := core_comp (core_polyExpr_unary r) hx
    exact core_comp hA (core_pair hx (core_sliceChunk hidx hr hC))
  have hmap : CorePolyTimeFn (fun z =>
      ((List.finRange (2 * u.eval (fstWord z).length + 1)).map
        (fun j => bitFn z (unaryWord j.val))).reverse) := by
    -- Compute up to `t.eval z.length` and drop the prefix above `t.eval (fstWord z).length`.
    have hfull := core_map_fin_poly_rev t hbit
    have hlenAll := core_polyExpr_unary t
    have hlenFst := core_comp (core_polyExpr_unary t) core_fst
    have hdiff := core_dropUnaryW hlenFst hlenAll
    exact (core_dropUnaryW hdiff hfull).of_eq fun z => by
      have hle : t.eval (fstWord z).length ≤ t.eval z.length := t.eval_mono (fstWord_length_le z)
      rw [dropUnaryW_eq, dropUnaryW_eq, unaryWord_length, List.length_drop, unaryWord_length]
      have hb : t.eval z.length = t.eval (fstWord z).length + (t.eval z.length - t.eval (fstWord z).length) :=
        (Nat.add_sub_of_le hle).symm
      have hres : (((List.finRange (t.eval z.length)).map
          (fun j => bitFn z (unaryWord j.val))).reverse).drop
          (t.eval z.length - t.eval (fstWord z).length) =
        ((List.finRange (t.eval (fstWord z).length)).map
          (fun j => bitFn z (unaryWord j.val))).reverse := by
        conv_lhs => rw [hb]
        rw [map_finRange_add _ _ (fun i => bitFn z (unaryWord i)), List.reverse_append,
          List.drop_left' (by simp)]
      have ht : t.eval (fstWord z).length = 2 * u.eval (fstWord z).length + 1 := by
        simp [t, PolyExpr.eval]
      rw [hres, map_finRange_reverse_cast ht (fun i => bitFn z (unaryWord i))]
  exact (core_oddMajBits hmap).of_eq fun z => by
    congr 1
    exact oddMajBits_map_finRange (u.eval (fstWord z).length)
      (fun j => A (pairWord (fstWord z)
        (sliceChunk (unaryWord j.val) (unaryWord (r.eval (fstWord z).length)) (sndWord z))))

/-- `ExistsOp` preserves `ClosedUnderPolyPullback`. -/
theorem existsOp_closedUnderPolyPullback {C : CompClass} (hC : ClosedUnderPolyPullback C) :
    ClosedUnderPolyPullback (ExistsOp C) := by
  intro L g hL hg
  rcases hL with ⟨m, L', hL', hspec⟩
  rcases corePolyTimeFn_length_polyExpr hg with ⟨pg, hpg⟩
  let Q : PolyExpr := m.comp pg
  let tr : Word → Word := fun z =>
    let y := g (fstWord z)
    pairWord y (takeUnaryW (unaryWord (m.eval y.length)) (sndWord z))
  have htr : CorePolyTimeFn tr :=
    core_pair (core_comp hg core_fst)
      (core_takeUnaryW (core_comp (core_polyExpr_unary m) (core_comp hg core_fst)) core_snd)
  refine ⟨Q, fun z => L' (tr z), hC hL' htr, fun x => ?_⟩
  rw [hspec (g x)]
  have hmQ : m.eval (g x).length ≤ Q.eval x.length := by
    simpa [Q, PolyExpr.eval_comp] using m.eval_mono (hpg x)
  constructor
  · rintro ⟨y, hy⟩
    let w := wordOfFin (m.eval (g x).length) y ++
      List.replicate (Q.eval x.length - m.eval (g x).length) false
    have hwlen : w.length = Q.eval x.length := by simp [w]; omega
    refine ⟨finOfWord (Q.eval x.length) w hwlen, ?_⟩
    simp only [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length,
      wordOfFin_finOfWord, w, List.take_left' (wordOfFin_length _ _)]
    exact hy
  · rintro ⟨w, hw⟩
    have htlen : ((wordOfFin (Q.eval x.length) w).take (m.eval (g x).length)).length =
        m.eval (g x).length := by simp [Nat.min_eq_left hmQ]
    refine ⟨finOfWord (m.eval (g x).length) _ htlen, ?_⟩
    rw [wordOfFin_finOfWord]
    simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length] using hw

/-- `ForallOp` preserves `ClosedUnderPolyPullback`. -/
theorem forallOp_closedUnderPolyPullback {C : CompClass} (hC : ClosedUnderPolyPullback C) :
    ClosedUnderPolyPullback (ForallOp C) := by
  intro L g hL hg
  rcases hL with ⟨m, L', hL', hspec⟩
  rcases corePolyTimeFn_length_polyExpr hg with ⟨pg, hpg⟩
  let Q : PolyExpr := m.comp pg
  let tr : Word → Word := fun z =>
    let y := g (fstWord z)
    pairWord y (takeUnaryW (unaryWord (m.eval y.length)) (sndWord z))
  have htr : CorePolyTimeFn tr :=
    core_pair (core_comp hg core_fst)
      (core_takeUnaryW (core_comp (core_polyExpr_unary m) (core_comp hg core_fst)) core_snd)
  refine ⟨Q, fun z => L' (tr z), hC hL' htr, fun x => ?_⟩
  rw [hspec (g x)]
  have hmQ : m.eval (g x).length ≤ Q.eval x.length := by
    simpa [Q, PolyExpr.eval_comp] using m.eval_mono (hpg x)
  constructor
  · intro hall w
    have htlen : ((wordOfFin (Q.eval x.length) w).take (m.eval (g x).length)).length =
        m.eval (g x).length := by simp [Nat.min_eq_left hmQ]
    have h := hall (finOfWord (m.eval (g x).length) _ htlen)
    rw [wordOfFin_finOfWord] at h
    simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length] using h
  · intro hall y
    let w := wordOfFin (m.eval (g x).length) y ++
      List.replicate (Q.eval x.length - m.eval (g x).length) false
    have hwlen : w.length = Q.eval x.length := by simp [w]; omega
    have h := hall (finOfWord (Q.eval x.length) w hwlen)
    simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length,
      wordOfFin_finOfWord, w, List.take_left' (wordOfFin_length _ _)] using h

/-- Every level `Σ_k^P` and `Π_k^P` is closed under polynomial-time pullbacks. -/
theorem inSigmaP_piP_closedUnderPolyPullback :
    ∀ k : Nat, ClosedUnderPolyPullback (InSigmaP k) ∧ ClosedUnderPolyPullback (InPiP k)
  | 0 => ⟨inP_closedUnderPolyPullback, inP_closedUnderPolyPullback⟩
  | k + 1 =>
      let ⟨ihS, ihP⟩ := inSigmaP_piP_closedUnderPolyPullback k
      ⟨existsOp_closedUnderPolyPullback ihP, forallOp_closedUnderPolyPullback ihS⟩

/-- Every `Π_k^P` language lies in `Σ_{k+1}^P`. -/
theorem inPiP_subset_inSigmaP_succ {k : Nat} {L : Lang} (hL : InPiP k L) :
    InSigmaP (k + 1) L := by
  refine ⟨.const 0, fun z => L (fstWord z),
    (inSigmaP_piP_closedUnderPolyPullback k).2 hL core_fst, fun x => ?_⟩
  simp only [PolyExpr.eval, fstWord_pairWord]
  exact ⟨fun h => ⟨⟨0, by decide⟩, h⟩, fun ⟨_, h⟩ => h⟩

/-- Every `Π_k^P` language lies in `PH`. -/
theorem inPiP_subset_inPH {k : Nat} {L : Lang} (hL : InPiP k L) : InPH L :=
  ⟨k + 1, inPiP_subset_inSigmaP_succ hL⟩

/-- Fermat's Little Theorem `{0, 1}` indicator for every prime `p`. -/
theorem fermat_indicator_nat {p : Nat} (hp : Nat.Prime p) (n : Nat) :
    n ^ (p - 1) % p = if n % p = 0 then 0 else 1 := by
  by_cases h0 : n % p = 0
  · simp only [h0, ↓reduceIte]
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h0
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hpow : p ∣ n ^ (p - 1) := dvd_pow hdvd (Nat.ne_of_gt hp1)
    exact Nat.mod_eq_zero_of_dvd hpow
  · simp only [h0, ↓reduceIte]
    have hndvd : ¬(p ∣ n) := fun h => h0 (Nat.mod_eq_zero_of_dvd h)
    have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hmod : n ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    change n ^ (p - 1) % p = 1 % p at hmod
    rw [hmod, Nat.mod_eq_of_lt hp.one_lt]

/-- For every prime `p`, every `L ∈ Mod_p P` admits a `#P` function that is `≡ [L x] (mod p)`. -/
theorem modP_fermat_indicator {p : Nat} (hp : Nat.Prime p) {L : Lang} (hL : InModP p L) :
    ∃ f : Word → Nat, InSharpP f ∧ ∀ x : Word, f x % p = if L x = true then 1 else 0 := by
  rcases hL with ⟨g, hg, hs⟩
  refine ⟨fun x => g x ^ (p - 1), sharpP_pow hg (p - 1), fun x => ?_⟩
  rw [fermat_indicator_nat hp (g x)]
  cases hLx : L x with
  | true =>
      have hne : g x % p ≠ 0 := (hs x).mp hLx
      simp [hne]
  | false =>
      have heq : g x % p = 0 := by
        by_contra hne
        have ht := (hs x).mpr hne
        rw [hLx] at ht; cases ht
      simp [heq]

/-- `Mod_p P` is closed under polynomial-time pullbacks for every `p`. -/
theorem modP_pullback (p : Nat) : ClosedUnderPolyPullback (InModP p) := by
  intro L g ⟨f, hf, hs⟩ hg
  exact ⟨fun x => f (g x), sharpP_pullback hf hg, fun x => hs (g x)⟩

/-- `InP ⊆ Mod_p P` for every modulus `p ≥ 2`. -/
theorem inP_subset_modP {p : Nat} (hp : 2 ≤ p) {L : Lang} (hL : InP L) : InModP p L := by
  refine ⟨fun x => if L x = true then 1 else 0, sharpP_of_inP hL, fun x => ?_⟩
  cases hLx : L x <;> simp [hLx, Nat.mod_eq_of_lt (by omega : 1 < p)]

/-- For every prime `p`, `Mod_p P` is closed under Boolean complement. -/
theorem modP_compl {p : Nat} (hp : Nat.Prime p) {L : Lang} (hL : InModP p L) :
    InModP p (fun x => !L x) := by
  rcases modP_fermat_indicator hp hL with ⟨f, hf, hs⟩
  rw [inModP_iff_gapP hp.two_le]
  refine ⟨fun x => 1 - (f x : Int), gapP_sub (gapP_const 1) (gapP_of_sharpP hf), fun x => ?_⟩
  have hmod : (1 - (f x : Int)) % (p : Int) = (1 - (f x % p : Nat)) % (p : Int) := by
    have h1 : (1 - (f x : Int)) ≡ (1 - ((f x % p : Nat) : Int)) [ZMOD (p : Int)] := by
      have hfm : (f x : Int) ≡ ((f x % p : Nat) : Int) [ZMOD (p : Int)] := by
        rw [Int.ModEq, Int.natCast_mod, Int.emod_emod]
      exact Int.ModEq.sub_left 1 hfm
    exact h1
  rw [hmod, hs x]
  cases hLx : L x with
  | true => simp
  | false =>
      have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hp.two_le; omega)
      simp [h1]

/-- For every prime `p`, `Mod_p P` is closed under Boolean conjunction. -/
theorem modP_and {p : Nat} (hp : Nat.Prime p) {L₁ L₂ : Lang}
    (h₁ : InModP p L₁) (h₂ : InModP p L₂) :
    InModP p (fun x => L₁ x && L₂ x) := by
  rcases modP_fermat_indicator hp h₁ with ⟨f₁, hf₁, hs₁⟩
  rcases modP_fermat_indicator hp h₂ with ⟨f₂, hf₂, hs₂⟩
  refine ⟨fun x => f₁ x * f₂ x, sharpP_mul hf₁ hf₂, fun x => ?_⟩
  rw [Nat.mul_mod, hs₁ x, hs₂ x]
  cases h1x : L₁ x <;> cases h2x : L₂ x <;> simp [h1x, h2x, Nat.mod_eq_of_lt hp.one_lt]

/-- For every prime `p`, `Mod_p P` is closed under Boolean disjunction. -/
theorem modP_or {p : Nat} (hp : Nat.Prime p) {L₁ L₂ : Lang}
    (h₁ : InModP p L₁) (h₂ : InModP p L₂) :
    InModP p (fun x => L₁ x || L₂ x) := by
  have h := modP_compl hp (modP_and hp (modP_compl hp h₁) (modP_compl hp h₂))
  rcases h with ⟨f, hf, hs⟩
  refine ⟨f, hf, fun x => ?_⟩
  have hx := hs x
  rw [← hx]
  cases L₁ x <;> cases L₂ x <;> simp

/-- Polynomial-time truth-table closure `P^{Mod_p P} = Mod_p P` for every prime `p`:
any `InP` evaluator `D` applied to `t(|x|)` non-adaptive `Mod_p P` queries lies in `Mod_p P`. -/
theorem modP_poly_truth_table {p : Nat} (hp : Nat.Prime p) {A D : Lang}
    (hA : InModP p A) (hD : InP D) (t : PolyExpr) {qGen : Word → Word → Word}
    (hqGen : CorePolyTimeFn (fun z => qGen (fstWord z) (sndWord z))) :
    InModP p (fun x =>
      D (pairWord x ((List.finRange (t.eval x.length)).map
        (fun j => A (qGen x (unaryWord j.val)))))) := by
  rcases modP_fermat_indicator hp hA with ⟨f, hf, hfs⟩
  let I : Word → Int := fun z => (f z : Int)
  have hI : InGapP I := gapP_of_sharpP hf
  let factor : Word → Int := fun z =>
    let xa := fstWord z
    let idx := sndWord z
    let x := fstWord xa
    let a := sndWord xa
    if (dropUnaryW idx a).headD false = true then I (qGen x idx) else 1 - I (qGen x idx)
  have hfactor : InGapP factor := by
    let pBit : Lang := fun z => (dropUnaryW (sndWord z) (sndWord (fstWord z))).headD false
    have hpBit : InP pBit :=
      core_headDefFalse (core_dropUnaryW core_snd (core_snd_of core_fst))
    have hq : CorePolyTimeFn (fun z => qGen (fstWord (fstWord z)) (sndWord z)) :=
      (core_comp hqGen (core_pair (core_fst_of core_fst) core_snd)).of_eq fun z => by
        simp [fstWord_pairWord, sndWord_pairWord]
    have hIq : InGapP (fun z => I (qGen (fstWord (fstWord z)) (sndWord z))) := gapP_pullback hI hq
    have h1Iq : InGapP (fun z => 1 - I (qGen (fstWord (fstWord z)) (sndWord z))) :=
      gapP_sub (gapP_const 1) hIq
    rcases gapP_add (gapP_mul_inP hIq hpBit) (gapP_mul_inP h1Iq (inP_compl hpBit)) with
      ⟨a, b, ha, hb, hs⟩
    refine ⟨a, b, ha, hb, fun z => ?_⟩
    rw [← hs z]
    dsimp only [factor, pBit]
    have haux : ∀ (c : Bool) (u v : Int),
        (if c = true then u else v) =
          (if c = true then u else 0) + (if (!c) = true then v else 0) := by
      intro c u v; cases c <;> simp
    exact haux _ _ _
  let matchProd : Word → Int := fun xa =>
    ∏ j : Fin (t.eval (fstWord xa).length), factor (pairWord xa (unaryWord j.val))
  have hmatchProd : InGapP matchProd := by
    let factorPad : Word → Int := fun z =>
      if unaryLeW (unaryWord (t.eval (fstWord (fstWord z)).length)) (sndWord z) then 1 else factor z
    have hfactorPad : InGapP factorPad := by
      let pGe : Lang := fun z =>
        unaryLeW (unaryWord (t.eval (fstWord (fstWord z)).length)) (sndWord z)
      have hpGe : InP pGe :=
        core_unaryLeW (core_comp (core_polyExpr_unary t) (core_fst_of core_fst)) core_snd
      rcases gapP_add (gapP_mul_inP (gapP_const 1) hpGe) (gapP_mul_inP hfactor (inP_compl hpGe)) with
        ⟨a, b, ha, hb, hs⟩
      refine ⟨a, b, ha, hb, fun z => ?_⟩
      rw [← hs z]
      dsimp only [factorPad, pGe]
      have haux : ∀ (c : Bool) (u v : Int),
          (if c = true then u else v) =
            (if c = true then u else 0) + (if (!c) = true then v else 0) := by
        intro c u v; cases c <;> simp
      exact haux _ _ _
    rcases gapP_poly_prod hfactorPad t with ⟨a, b, ha, hb, hs⟩
    refine ⟨a, b, ha, hb, fun xa => ?_⟩
    rw [← hs xa]
    dsimp only [matchProd]
    have hle : t.eval (fstWord xa).length ≤ t.eval xa.length := t.eval_mono (fstWord_length_le xa)
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (t.eval xa.length) => i.val < t.eval (fstWord xa).length)]
    have hge1 : (∏ i ∈ Finset.univ.filter
        (fun i : Fin (t.eval xa.length) => ¬(i.val < t.eval (fstWord xa).length)),
        factorPad (pairWord xa (unaryWord i.val))) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt] at hi
      simp [factorPad, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hi]
    rw [hge1, mul_one]
    refine Finset.prod_bij (fun (i : Fin (t.eval xa.length)) hi =>
        ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro i hi
      have hlt : i.val < t.eval (fstWord xa).length := (Finset.mem_filter.mp hi).2
      have hnot : ¬(t.eval (fstWord xa).length ≤ i.val) := Nat.not_le.mpr hlt
      simp [factorPad, fstWord_pairWord, sndWord_pairWord, unaryLeW_eq, unaryWord_length, hnot]
  let G : Word → Int := fun x =>
    ∑ a : Fin (2 ^ t.eval x.length),
      if D (pairWord x (wordOfFin (t.eval x.length) a)) = true then
        matchProd (pairWord x (wordOfFin (t.eval x.length) a))
      else 0
  have hG : InGapP G := gapP_exp_sum (gapP_mul_inP hmatchProd hD) t
  rw [inModP_iff_gapP hp.two_le]
  refine ⟨G, hG, fun x => ?_⟩
  let aTrueWord : Word := (List.finRange (t.eval x.length)).map (fun j => A (qGen x (unaryWord j.val)))
  have haLen : aTrueWord.length = t.eval x.length := by simp [aTrueWord]
  let aStar : Fin (2 ^ t.eval x.length) := finOfWord (t.eval x.length) aTrueWord haLen
  have hgetTrue : ∀ j : Fin (t.eval x.length),
      (wordOfFin (t.eval x.length) aStar).getD j.val false = A (qGen x (unaryWord j.val)) := by
    intro j
    rw [wordOfFin_finOfWord]
    have hlt : j.val < aTrueWord.length := by rw [haLen]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    simp [aTrueWord]
  have hfact_mod : ∀ (a : Fin (2 ^ t.eval x.length)) (j : Fin (t.eval x.length)),
      factor (pairWord (pairWord x (wordOfFin (t.eval x.length) a)) (unaryWord j.val)) ≡
        (if (wordOfFin (t.eval x.length) a).getD j.val false = A (qGen x (unaryWord j.val))
         then (1 : Int) else 0) [ZMOD (p : Int)] := by
    intro a j
    simp only [factor, fstWord_pairWord, sndWord_pairWord, dropUnaryW_headD_eq_getD, I]
    have hfmod : (f (qGen x (unaryWord j.val)) : Int) ≡
        (if A (qGen x (unaryWord j.val)) = true then (1 : Int) else 0) [ZMOD (p : Int)] := by
      have h1mod : (1 : Int) % (p : Int) = 1 :=
        Int.emod_eq_of_lt (by omega) (by have := hp.two_le; omega)
      rw [Int.ModEq, ← Int.natCast_mod, hfs]
      cases A (qGen x (unaryWord j.val)) <;> simp [h1mod]
    cases hb : (wordOfFin (t.eval x.length) a).getD j.val false <;>
      cases hAj : A (qGen x (unaryWord j.val))
    · simpa [hb, hAj] using Int.ModEq.sub_left 1 hfmod
    · simpa [hb, hAj] using Int.ModEq.sub_left 1 hfmod
    · simpa [hb, hAj] using hfmod
    · simpa [hb, hAj] using hfmod
  have hmod_prod : ∀ {α : Type} (s : Finset α) (u v : α → Int),
      (∀ i ∈ s, u i ≡ v i [ZMOD (p : Int)]) → ∏ i ∈ s, u i ≡ ∏ i ∈ s, v i [ZMOD (p : Int)] := by
    intro α s u v h
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact (h a (Finset.mem_cons_self a s)).mul
          (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
  have hmod_sum : ∀ {α : Type} (s : Finset α) (u v : α → Int),
      (∀ i ∈ s, u i ≡ v i [ZMOD (p : Int)]) → ∑ i ∈ s, u i ≡ ∑ i ∈ s, v i [ZMOD (p : Int)] := by
    intro α s u v h
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (h a (Finset.mem_cons_self a s)).add
          (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
  have hprod_star : matchProd (pairWord x (wordOfFin (t.eval x.length) aStar)) ≡ 1 [ZMOD (p : Int)] := by
    have hsp : matchProd (pairWord x (wordOfFin (t.eval x.length) aStar)) =
        ∏ j : Fin (t.eval x.length),
          factor (pairWord (pairWord x (wordOfFin (t.eval x.length) aStar)) (unaryWord j.val)) := by
      dsimp only [matchProd]; rw [fstWord_pairWord]
    rw [hsp]
    have h1 : (1 : Int) = ∏ _j : Fin (t.eval x.length), (1 : Int) := by simp
    rw [h1]
    refine hmod_prod Finset.univ _ _ fun j _ => ?_
    have hf := hfact_mod aStar j
    rw [hgetTrue j] at hf
    simpa using hf
  have hprod_ne : ∀ a : Fin (2 ^ t.eval x.length), a ≠ aStar →
      matchProd (pairWord x (wordOfFin (t.eval x.length) a)) ≡ 0 [ZMOD (p : Int)] := by
    intro a hne
    have hneW : wordOfFin (t.eval x.length) a ≠ wordOfFin (t.eval x.length) aStar :=
      fun h => hne (wordOfFin_injective _ h)
    have hex : ∃ j : Fin (t.eval x.length),
        (wordOfFin (t.eval x.length) a).getD j.val false ≠ A (qGen x (unaryWord j.val)) := by
      by_contra hall
      apply hneW
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      have hi : i < t.eval x.length := by simpa using hi₁
      have heq : (wordOfFin (t.eval x.length) a).getD i false = A (qGen x (unaryWord i)) := by
        by_contra hne_i
        exact hall ⟨⟨i, hi⟩, hne_i⟩
      rw [← List.getD_eq_getElem _ false hi₁, ← List.getD_eq_getElem _ false hi₂]
      rw [heq, hgetTrue ⟨i, hi⟩]
    rcases hex with ⟨j₀, hj₀⟩
    have hsp : matchProd (pairWord x (wordOfFin (t.eval x.length) a)) =
        ∏ j : Fin (t.eval x.length),
          factor (pairWord (pairWord x (wordOfFin (t.eval x.length) a)) (unaryWord j.val)) := by
      dsimp only [matchProd]; rw [fstWord_pairWord]
    rw [hsp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hz : factor (pairWord (pairWord x (wordOfFin (t.eval x.length) a)) (unaryWord j₀.val)) ≡
        0 [ZMOD (p : Int)] := by
      have hfm := hfact_mod a j₀
      rw [ite_eq_right_iff.mpr (fun h => (hj₀ h).elim)] at hfm
      exact hfm
    simpa using hz.mul_right _
  have hGmod : G x ≡ (if D (pairWord x aTrueWord) = true then (1 : Int) else 0) [ZMOD (p : Int)] := by
    dsimp only [G]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aStar)]
    have hrest : (∑ a ∈ Finset.univ.erase aStar,
        if D (pairWord x (wordOfFin (t.eval x.length) a)) = true then
          matchProd (pairWord x (wordOfFin (t.eval x.length) a))
        else 0) ≡ 0 [ZMOD (p : Int)] := by
      have hz0 : (∑ _a ∈ Finset.univ.erase aStar, (0 : Int)) = 0 := by simp
      conv_rhs => rw [← hz0]
      refine hmod_sum (Finset.univ.erase aStar) _ _ fun a ha => ?_
      have hne : a ≠ aStar := (Finset.mem_erase.mp ha).1
      split_ifs
      · exact hprod_ne a hne
      · rfl
    have hhead : (if D (pairWord x (wordOfFin (t.eval x.length) aStar)) = true then
        matchProd (pairWord x (wordOfFin (t.eval x.length) aStar)) else 0) ≡
        (if D (pairWord x aTrueWord) = true then (1 : Int) else 0) [ZMOD (p : Int)] := by
      have hw : wordOfFin (t.eval x.length) aStar = aTrueWord := wordOfFin_finOfWord _ _ _
      by_cases hDa : D (pairWord x aTrueWord) = true
      · simp only [hw, hDa, ↓reduceIte]
        rw [← hw]
        exact hprod_star
      · simp [hw, hDa]
    simpa using hhead.add hrest
  have hmod_eq : G x % (p : Int) = (if D (pairWord x aTrueWord) = true then (1 : Int) else 0) % (p : Int) :=
    hGmod
  rw [hmod_eq]
  cases hDx : D (pairWord x aTrueWord) with
  | true =>
      have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hp.two_le; omega)
      simp [h1]
  | false => simp

/-- For every prime `p`, `Mod_p P` is closed under polynomial-length odd-majority voting. -/
theorem modP_closedUnderPolyOddMaj {p : Nat} (hp : Nat.Prime p) :
    ClosedUnderPolyOddMaj (InModP p) := by
  intro A r u hA
  let t : PolyExpr := .add (.mul (.const 2) u) (.const 1)
  let qGen : Word → Word → Word := fun z idx =>
    pairWord (fstWord z) (sliceChunk idx (unaryWord (r.eval (fstWord z).length)) (sndWord z))
  have hqGen : CorePolyTimeFn (fun p => qGen (fstWord p) (sndWord p)) :=
    core_pair (core_fst_of core_fst)
      (core_sliceChunk core_snd (core_comp (core_polyExpr_unary r) (core_fst_of core_fst))
        (core_snd_of core_fst))
  let D : Lang := fun p =>
    oddMajBits (takeUnaryW (unaryWord (t.eval (fstWord (fstWord p)).length)) (sndWord p))
  have hD : InP D := by
    have htLen := core_comp (core_polyExpr_unary t) (core_fst_of core_fst)
    exact (core_oddMajBits (core_takeUnaryW htLen core_snd)).of_eq fun _ => rfl
  rcases modP_poly_truth_table hp hA hD t hqGen with ⟨f, hf, hs⟩
  refine ⟨f, hf, fun z => ?_⟩
  rw [← hs z]
  dsimp only [D, oddMajLang]
  rw [fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length]
  have hle : t.eval (fstWord z).length ≤ t.eval z.length := t.eval_mono (fstWord_length_le z)
  have htake : ((List.finRange (t.eval z.length)).map
      (fun j => A (qGen z (unaryWord j.val)))).take (t.eval (fstWord z).length) =
      (List.finRange (t.eval (fstWord z).length)).map (fun j => A (qGen z (unaryWord j.val))) := by
    have hb : t.eval z.length = t.eval (fstWord z).length + (t.eval z.length - t.eval (fstWord z).length) :=
      (Nat.add_sub_of_le hle).symm
    conv_lhs => rw [hb]
    rw [map_finRange_add _ _ (fun i => A (qGen z (unaryWord i))), List.take_left' (by simp)]
  rw [htake]
  have hrev : oddMajBits ((List.finRange (t.eval (fstWord z).length)).map
      (fun j => A (qGen z (unaryWord j.val)))) =
      oddMajBits (((List.finRange (t.eval (fstWord z).length)).map
        (fun j => A (qGen z (unaryWord j.val)))).reverse) := by
    unfold oddMajBits trueCount falseCount
    rw [List.count_reverse, List.count_reverse]
  rw [hrev]
  have ht : t.eval (fstWord z).length = 2 * u.eval (fstWord z).length + 1 := by
    simp [t, PolyExpr.eval]
  rw [map_finRange_reverse_cast ht (fun i => A (qGen z (unaryWord i)))]
  have hres := oddMajBits_map_finRange (u.eval (fstWord z).length)
    (fun j => A (qGen z (unaryWord j.val)))
  rw [hres]

/-- `InCeqP` is closed under polynomial-time pullbacks. -/
theorem ceqP_pullback : ClosedUnderPolyPullback InCeqP := by
  intro L g ⟨f, hf, hs⟩ hg
  exact ⟨fun x => f (g x), gapP_pullback hf hg, fun x => hs (g x)⟩

/-- `InCoCeqP` is closed under polynomial-time pullbacks. -/
theorem coCeqP_pullback : ClosedUnderPolyPullback InCoCeqP := by
  intro L g ⟨f, hf, hs⟩ hg
  exact ⟨fun x => f (g x), gapP_pullback hf hg, fun x => hs (g x)⟩

/-- `InPP` is closed under polynomial-time pullbacks. -/
theorem pp_pullback : ClosedUnderPolyPullback InPP := by
  intro L g ⟨f, hf, hs⟩ hg
  exact ⟨fun x => f (g x), gapP_pullback hf hg, fun x => hs (g x)⟩

/-- Exact complement duality `InCoCeqP L ↔ ComplOp InCeqP L`. -/
theorem coCeqP_iff_compl_ceqP (L : Lang) : InCoCeqP L ↔ ComplOp InCeqP L := by
  constructor <;> rintro ⟨g, hg, hs⟩ <;> refine ⟨g, hg, fun x => ?_⟩
  · have hx := hs x
    cases hLx : L x <;> simp [hLx] at hx ⊢ <;> exact hx
  · have hx := hs x
    cases hLx : L x <;> simp [hLx] at hx ⊢ <;> exact hx

/-- `InCeqP` is closed under binary conjunction via `f^2 + g^2 = 0`. -/
theorem ceqP_and {L₁ L₂ : Lang} (h₁ : InCeqP L₁) (h₂ : InCeqP L₂) :
    InCeqP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨f₁, hf₁, hs₁⟩
  rcases h₂ with ⟨f₂, hf₂, hs₂⟩
  refine ⟨fun x => f₁ x ^ 2 + f₂ x ^ 2, gapP_add (gapP_sq hf₁) (gapP_sq hf₂), fun x => ?_⟩
  rw [Bool.and_eq_true, hs₁ x, hs₂ x]
  constructor
  · rintro ⟨h1, h2⟩; simp [h1, h2]
  · intro hsum
    have h1 : 0 ≤ f₁ x ^ 2 := sq_nonneg _
    have h2 : 0 ≤ f₂ x ^ 2 := sq_nonneg _
    have hz1 : f₁ x ^ 2 = 0 := by linarith
    have hz2 : f₂ x ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp hz1, sq_eq_zero_iff.mp hz2⟩

/-- `InCeqP` is closed under binary disjunction via `f * g = 0`. -/
theorem ceqP_or {L₁ L₂ : Lang} (h₁ : InCeqP L₁) (h₂ : InCeqP L₂) :
    InCeqP (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨f₁, hf₁, hs₁⟩
  rcases h₂ with ⟨f₂, hf₂, hs₂⟩
  refine ⟨fun x => f₁ x * f₂ x, gapP_mul hf₁ hf₂, fun x => ?_⟩
  rw [Bool.or_eq_true, hs₁ x, hs₂ x, mul_eq_zero]

/-- Sum-of-squares vanishing lemma over `Int`: `∑ i ∈ s, (g i)^2 = 0 ↔ ∀ i ∈ s, g i = 0`. -/
theorem finset_sum_sq_eq_zero_iff {α : Type} (s : Finset α) (g : α → Int) :
    ∑ i ∈ s, g i ^ 2 = 0 ↔ ∀ i ∈ s, g i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))]
  refine forall₂_congr fun i _ => sq_eq_zero_iff

/-- `InCeqP` is closed under polynomial-length conjunctions via `∑_{i < t} g(x, i)^2 = 0`. -/
theorem ceqP_poly_and {L : Lang} (hL : InCeqP L) (t : PolyExpr) :
    InCeqP (fun x => decide (∀ i : Fin (t.eval x.length), L (pairWord x (unaryWord i.val)) = true)) := by
  rcases hL with ⟨g, hg, hs⟩
  refine ⟨fun x => ∑ i : Fin (t.eval x.length), g (pairWord x (unaryWord i.val)) ^ 2,
    gapP_poly_sum (gapP_sq hg) t, fun x => ?_⟩
  rw [decide_eq_true_eq, finset_sum_sq_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, hs]

/-- `InCeqP` is closed under polynomial-length disjunctions via `∏_{i < t} g(x, i) = 0`. -/
theorem ceqP_poly_or {L : Lang} (hL : InCeqP L) (t : PolyExpr) :
    InCeqP (fun x => decide (∃ i : Fin (t.eval x.length), L (pairWord x (unaryWord i.val)) = true)) := by
  rcases hL with ⟨g, hg, hs⟩
  refine ⟨fun x => ∏ i : Fin (t.eval x.length), g (pairWord x (unaryWord i.val)),
    gapP_poly_prod hg t, fun x => ?_⟩
  rw [decide_eq_true_eq, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, hs]

/-- Deterministic exponential `∀`-absorption in `C=P`: `ForallOp InCeqP ⊆ InCeqP` via `∑_y g^2 = 0`. -/
theorem ceqP_closed_under_exp_forall {L : Lang} (hL : ForallOp InCeqP L) : InCeqP L := by
  rcases hL with ⟨m, L', ⟨g, hg, hgs⟩, hspec⟩
  refine ⟨fun x => ∑ y : Fin (2 ^ m.eval x.length),
      g (pairWord x (wordOfFin (m.eval x.length) y)) ^ 2,
    gapP_exp_sum (gapP_sq hg) m, fun x => ?_⟩
  rw [hspec x, finset_sum_sq_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, hgs]

/-- `PP` is closed under complement (`PP = co-PP`) via `1 - 2 * g > 0`. -/
theorem pp_compl {L : Lang} (hL : InPP L) : InPP (fun x => !L x) := by
  rcases hL with ⟨g, hg, hs⟩
  refine ⟨fun x => 1 - 2 * g x, gapP_sub (gapP_const 1) (gapP_mul (gapP_const 2) hg), fun x => ?_⟩
  dsimp only
  have hx := hs x
  cases hLx : L x with
  | true =>
      have hpos : 0 < g x := hx.mp hLx
      simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      omega
  | false =>
      have hle : g x ≤ 0 := by
        by_contra hlt
        have ht := hx.mpr (by omega)
        rw [hLx] at ht; cases ht
      simp only [Bool.not_false, true_iff]
      omega

/-- Exact containment `C=P ⊆ PP` via `1 - 2 * g^2 > 0`. -/
theorem ceqP_subset_pp {L : Lang} (hL : InCeqP L) : InPP L := by
  rcases hL with ⟨g, hg, hs⟩
  refine ⟨fun x => 1 - 2 * g x ^ 2,
    gapP_sub (gapP_const 1) (gapP_mul (gapP_const 2) (gapP_sq hg)), fun x => ?_⟩
  dsimp only
  rw [hs x]
  constructor
  · intro h0; rw [h0]; omega
  · intro hpos
    have hsq : g x ^ 2 = 0 := by
      have hnn := sq_nonneg (g x)
      omega
    exact sq_eq_zero_iff.mp hsq

/-- Exact containment `co-C=P ⊆ PP` via `2 * g^2 - 1 > 0`. -/
theorem coCeqP_subset_pp {L : Lang} (hL : InCoCeqP L) : InPP L := by
  have hcomp : InCeqP (fun x => !L x) := (coCeqP_iff_compl_ceqP L).mp hL
  have hpp := pp_compl (ceqP_subset_pp hcomp)
  rcases hpp with ⟨g, hg, hs⟩
  exact ⟨g, hg, fun x => by simpa using hs x⟩

/-- `InP ⊆ InCeqP`. -/
theorem inP_subset_ceqP {L : Lang} (hL : InP L) : InCeqP L := by
  refine ⟨fun x => if L x = true then 0 else 1,
    gapP_sub (gapP_const 1) (gapP_of_sharpP (sharpP_of_inP hL)) |> fun ⟨a, b, ha, hb, hs⟩ =>
      ⟨a, b, ha, hb, fun x => by cases hLx : L x <;> simpa [hLx] using hs x⟩,
    fun x => by cases hLx : L x <;> simp [hLx]⟩

/-- `InP ⊆ InCoCeqP`. -/
theorem inP_subset_coCeqP {L : Lang} (hL : InP L) : InCoCeqP L :=
  (coCeqP_iff_compl_ceqP L).mpr (inP_subset_ceqP (inP_compl hL))

/-- `InP ⊆ InPP`. -/
theorem inP_subset_pp {L : Lang} (hL : InP L) : InPP L :=
  ceqP_subset_pp (inP_subset_ceqP hL)

/-! ## Section 6: Pure-`Nat` Majority Amplification and Unified `BP` Commutation -/

/-- Exact pure-`Nat` exponential-moment Chernoff bound for odd majority over `2 * u + 1`
independent trials: if `4 * B ≤ N`, then `2 * 4 ^ u * |fail| ≤ 3 ^ u * N ^ (2 * u + 1)`. -/
theorem pure_nat_oddMaj_chernoff {N : Nat} (u : Nat) (bad : Fin N → Bool)
    (hB : 4 * (Finset.univ.filter (fun i : Fin N => bad i = true)).card ≤ N) :
    2 * 4 ^ u * (Finset.univ.filter (fun ω : Fin (2 * u + 1) → Fin N =>
      u + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * u + 1) => bad (ω j) = true)).card)).card ≤
    3 ^ u * N ^ (2 * u + 1) := by
  let w : Fin N → Nat := fun i => if bad i = true then 3 else 1
  have hsum_w : ∑ i : Fin N, w i =
      N + 2 * (Finset.univ.filter (fun i : Fin N => bad i = true)).card := by
    have hsplit : ∀ i : Fin N, w i = 1 + if bad i = true then 2 else 0 := by
      intro i; dsimp only [w]; cases bad i <;> rfl
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, Finset.card_filter, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by cases bad i <;> simp
  have h2w : 2 * ∑ i : Fin N, w i ≤ 3 * N := by omega
  have hprod_eq : ∀ ω : Fin (2 * u + 1) → Fin N,
      ∏ j : Fin (2 * u + 1), w (ω j) =
        3 ^ (Finset.univ.filter (fun j : Fin (2 * u + 1) => bad (ω j) = true)).card := by
    intro ω
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin (2 * u + 1) => bad (ω j) = true)]
    have h1 : (∏ j ∈ Finset.univ.filter (fun j => bad (ω j) = true), w (ω j)) =
        3 ^ (Finset.univ.filter (fun j => bad (ω j) = true)).card := by
      calc
        _ = ∏ _j ∈ Finset.univ.filter (fun j => bad (ω j) = true), 3 :=
          Finset.prod_congr rfl fun j hj => by simp [w, (Finset.mem_filter.mp hj).2]
        _ = _ := by rw [Finset.prod_const]
    have h2 : (∏ j ∈ Finset.univ.filter (fun j => ¬bad (ω j) = true), w (ω j)) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [w, (Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one]
  let S := Finset.univ.filter (fun ω : Fin (2 * u + 1) → Fin N =>
    u + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * u + 1) => bad (ω j) = true)).card)
  have hlow : S.card * 3 ^ (u + 1) ≤ (∑ i : Fin N, w i) ^ (2 * u + 1) := by
    have h1 : S.card * 3 ^ (u + 1) ≤ ∑ ω ∈ S, ∏ j : Fin (2 * u + 1), w (ω j) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ω hω => ?_
      rw [hprod_eq ω]
      exact Nat.pow_le_pow_right (by decide) (Finset.mem_filter.mp hω).2
    have h2 : ∑ ω ∈ S, ∏ j : Fin (2 * u + 1), w (ω j) ≤
        ∑ ω : Fin (2 * u + 1) → Fin N, ∏ j : Fin (2 * u + 1), w (ω j) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h3 : (∑ ω : Fin (2 * u + 1) → Fin N, ∏ j : Fin (2 * u + 1), w (ω j)) =
        (∑ i : Fin N, w i) ^ (2 * u + 1) := by
      rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    omega
  have hmul : 2 ^ (2 * u + 1) * (S.card * 3 ^ (u + 1)) ≤ (3 * N) ^ (2 * u + 1) := by
    calc
      2 ^ (2 * u + 1) * (S.card * 3 ^ (u + 1))
          ≤ 2 ^ (2 * u + 1) * (∑ i : Fin N, w i) ^ (2 * u + 1) := Nat.mul_le_mul_left _ hlow
      _ = (2 * ∑ i : Fin N, w i) ^ (2 * u + 1) := (Nat.mul_pow _ _ _).symm
      _ ≤ (3 * N) ^ (2 * u + 1) := Nat.pow_le_pow_left h2w _
  have hpow2 : 2 ^ (2 * u + 1) = 2 * 4 ^ u := by
    rw [Nat.pow_succ, Nat.pow_mul]; norm_num; ring
  have hpow3 : (3 * N) ^ (2 * u + 1) = 3 ^ (u + 1) * (3 ^ u * N ^ (2 * u + 1)) := by
    rw [Nat.mul_pow, show 2 * u + 1 = (u + 1) + u by omega, Nat.pow_add]; ring
  rw [hpow2, hpow3] at hmul
  have hrearr : 3 ^ (u + 1) * (2 * 4 ^ u * S.card) ≤ 3 ^ (u + 1) * (3 ^ u * N ^ (2 * u + 1)) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hrearr (by positivity)

/-- `6 * q + 1` odd-majority repetitions amplify error `≤ 1/4` to `≤ 2^{-q}` in pure `Nat`. -/
theorem pure_nat_oddMaj_exp_decay {N : Nat} (q : Nat) (bad : Fin N → Bool)
    (hB : 4 * (Finset.univ.filter (fun i : Fin N => bad i = true)).card ≤ N) :
    2 ^ q * (Finset.univ.filter (fun ω : Fin (2 * (3 * q) + 1) → Fin N =>
      3 * q + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * (3 * q) + 1) =>
        bad (ω j) = true)).card)).card ≤ N ^ (2 * (3 * q) + 1) := by
  have hch := pure_nat_oddMaj_chernoff (3 * q) bad hB
  have h27 : 2 ^ q * 3 ^ (3 * q) ≤ 4 ^ (3 * q) := by
    have hbase : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide
    have hpow := Nat.pow_le_pow_left hbase q
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    exact hpow
  let C := (Finset.univ.filter (fun ω : Fin (2 * (3 * q) + 1) → Fin N =>
      3 * q + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * (3 * q) + 1) =>
        bad (ω j) = true)).card)).card
  have hstep : 4 ^ (3 * q) * (2 ^ q * C) ≤ 4 ^ (3 * q) * N ^ (2 * (3 * q) + 1) := by
    calc
      4 ^ (3 * q) * (2 ^ q * C) ≤ 2 ^ q * (2 * 4 ^ (3 * q) * C) := by
        have hmul : 2 ^ q * (2 * 4 ^ (3 * q) * C) = 2 * (4 ^ (3 * q) * (2 ^ q * C)) := by ring
        rw [hmul]; omega
      _ ≤ 2 ^ q * (3 ^ (3 * q) * N ^ (2 * (3 * q) + 1)) := Nat.mul_le_mul_left _ hch
      _ = (2 ^ q * 3 ^ (3 * q)) * N ^ (2 * (3 * q) + 1) := by ring
      _ ≤ 4 ^ (3 * q) * N ^ (2 * (3 * q) + 1) := Nat.mul_le_mul_right _ h27
  exact Nat.le_of_mul_le_mul_left hstep (by positivity)

/-- **Majority-Voting `BP` Amplification (`bp_amplification`):** For any class `C` closed under
polynomial-length odd majority, `InBP C L ↔ OverwhelmingOp C L`. -/
theorem bp_amplification {C : CompClass} (hMaj : ClosedUnderPolyOddMaj C) (L : Lang) :
    InBP C L ↔ OverwhelmingOp C L := by
  constructor
  · intro hBP q
    rw [inBP_iff_errCount] at hBP
    rcases hBP with ⟨r, A, hA, herr⟩
    let u : PolyExpr := .mul (.const 3) q
    let t : PolyExpr := .add (.mul (.const 2) u) (.const 1)
    let R : PolyExpr := .mul t r
    refine ⟨R, oddMajLang A r u, hMaj r u hA, fun x => ?_⟩
    let bad : Fin (2 ^ r.eval x.length) → Bool := fun ρ =>
      decide (A (pairWord x (wordOfFin (r.eval x.length) ρ)) ≠ L x)
    have hB : 4 * (Finset.univ.filter (fun ρ : Fin (2 ^ r.eval x.length) => bad ρ = true)).card ≤
        2 ^ r.eval x.length := by
      have hfilt : (Finset.univ.filter (fun ρ => bad ρ = true)).card = errCount A r L x := by
        unfold errCount; congr 1; ext ρ; simp [bad]
      rw [hfilt]; exact herr x
    have hdec := pure_nat_oddMaj_exp_decay (q.eval x.length) bad hB
    let e := tupleFinEquiv (2 * (3 * q.eval x.length) + 1) (r.eval x.length)
    have hReq : R.eval x.length = (2 * (3 * q.eval x.length) + 1) * r.eval x.length := by
      simp [R, t, u, PolyExpr.eval]
    have herr_eq : errCount (oddMajLang A r u) R L x =
        (Finset.univ.filter (fun ω : Fin (2 * (3 * q.eval x.length) + 1) → Fin (2 ^ r.eval x.length) =>
          3 * q.eval x.length + 1 ≤ (Finset.univ.filter (fun j => bad (ω j) = true)).card)).card := by
      unfold errCount
      let eCast : (Fin (2 * (3 * q.eval x.length) + 1) → Fin (2 ^ r.eval x.length)) ≃
          Fin (2 ^ R.eval x.length) := e.trans (finCongr (congrArg (2 ^ ·) hReq.symm))
      have hslice : ∀ ω j, sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length))
          (wordOfFin (R.eval x.length) (eCast ω)) = wordOfFin (r.eval x.length) (ω j) := by
        intro ω j
        simp only [eCast, Equiv.trans_apply]
        rw [wordOfFin_finCongr hReq.symm]
        exact sliceChunk_tupleFinEquiv _ _ ω j
      have hiff : ∀ ω, oddMajLang A r u (pairWord x (wordOfFin (R.eval x.length) (eCast ω))) ≠ L x ↔
          3 * q.eval x.length + 1 ≤ (Finset.univ.filter (fun j => bad (ω j) = true)).card := by
        intro ω
        have hodd : oddMajLang A r u (pairWord x (wordOfFin (R.eval x.length) (eCast ω))) =
            decide (3 * q.eval x.length <
              (Finset.univ.filter (fun j : Fin (2 * (3 * q.eval x.length) + 1) =>
                A (pairWord x (wordOfFin (r.eval x.length) (ω j))) = true)).card) := by
          have hpair : ∀ (u' : PolyExpr) (C : Word),
              oddMajLang A r u' (pairWord x C) =
                decide (u'.eval x.length <
                  (Finset.univ.filter (fun j : Fin (2 * u'.eval x.length + 1) =>
                    A (pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length)) C)) =
                      true)).card) := by
            intro u' C
            unfold oddMajLang
            dsimp only
            rw [fstWord_pairWord, sndWord_pairWord]
          rw [hpair u (wordOfFin (R.eval x.length) (eCast ω))]
          have hfeq : (Finset.univ.filter (fun j : Fin (2 * (3 * q.eval x.length) + 1) =>
              A (pairWord x (sliceChunk (unaryWord j.val) (unaryWord (r.eval x.length))
                (wordOfFin (R.eval x.length) (eCast ω)))) = true)) =
            Finset.univ.filter (fun j : Fin (2 * (3 * q.eval x.length) + 1) =>
              A (pairWord x (wordOfFin (r.eval x.length) (ω j))) = true) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hslice ω j]
          exact congrArg (fun s : Finset _ => decide (3 * q.eval x.length < s.card)) hfeq
        rw [hodd]
        have hpart :
            (Finset.univ.filter (fun j : Fin (2 * (3 * q.eval x.length) + 1) =>
              A (pairWord x (wordOfFin (r.eval x.length) (ω j))) = true)).card +
            (Finset.univ.filter (fun j : Fin (2 * (3 * q.eval x.length) + 1) =>
              A (pairWord x (wordOfFin (r.eval x.length) (ω j))) = false)).card =
            2 * (3 * q.eval x.length) + 1 := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 : ∀ j : Fin (2 * (3 * q.eval x.length) + 1),
              (if A (pairWord x (wordOfFin (r.eval x.length) (ω j))) = true then 1 else 0) +
              (if A (pairWord x (wordOfFin (r.eval x.length) (ω j))) = false then 1 else 0) = 1 := by
            intro j; cases A (pairWord x (wordOfFin (r.eval x.length) (ω j))) <;> rfl
          simp_rw [h1]; simp
        cases hLx : L x with
        | true =>
            have hbadF : (Finset.univ.filter (fun j => bad (ω j) = true)).card =
                (Finset.univ.filter (fun j =>
                  A (pairWord x (wordOfFin (r.eval x.length) (ω j))) = false)).card := by
              congr 1; ext j; simp [bad, hLx]
            rw [hbadF]; simp only [ne_eq, decide_eq_true_eq]; omega
        | false =>
            have hbadT : (Finset.univ.filter (fun j => bad (ω j) = true)).card =
                (Finset.univ.filter (fun j =>
                  A (pairWord x (wordOfFin (r.eval x.length) (ω j))) = true)).card := by
              congr 1; ext j; simp [bad, hLx]
            rw [hbadT]; simp only [ne_eq, decide_eq_false_iff_not, not_not]; omega
      refine Finset.card_bij (fun ρ _ => eCast.symm ρ) ?_ ?_ ?_
      · intro ρ hρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        exact (hiff (eCast.symm ρ)).mp (by simpa [eCast.apply_symm_apply] using hρ)
      · intro _ _ _ _ h; exact eCast.symm.injective h
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact ⟨eCast ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff ω).mpr hω⟩,
          eCast.symm_apply_apply ω⟩
    rw [herr_eq]
    calc
      2 ^ q.eval x.length * _ ≤ (2 ^ r.eval x.length) ^ (2 * (3 * q.eval x.length) + 1) := hdec
      _ = 2 ^ R.eval x.length := by rw [← Nat.pow_mul, Nat.mul_comm, ← hReq]
  · intro hOv
    rw [inBP_iff_errCount]
    rcases hOv (.const 2) with ⟨r, A, hA, hs⟩
    exact ⟨r, A, hA, fun x => by simpa [PolyExpr.eval] using hs x⟩

private theorem errCount_not (A : Lang) (r : PolyExpr) (L : Lang) (x : Word) :
    errCount (fun z => !A z) r (fun u => !L u) x = errCount A r L x := by
  unfold errCount; congr 1; ext ρ; simp only [ne_eq]
  cases A (pairWord x (wordOfFin (r.eval x.length) ρ)) <;> cases L x <;> simp

/-- Exact complement duality `InBP (ComplOp C) L ↔ ComplOp (InBP C) L`. -/
theorem bp_compl (C : CompClass) (L : Lang) : InBP (ComplOp C) L ↔ ComplOp (InBP C) L := by
  rw [inBP_iff_errCount, ComplOp, inBP_iff_errCount]
  constructor <;> rintro ⟨r, A, hA, hs⟩ <;> refine ⟨r, fun z => !A z, ?_, fun x => ?_⟩
  · exact hA
  · rw [errCount_not]; exact hs x
  · simpa [ComplOp] using hA
  · have heq : errCount (fun z => !A z) r L x = errCount A r (fun u => !L u) x := by
      have h := errCount_not (fun z => !A z) r L x
      simpa only [Bool.not_not] using h.symm
    rw [heq]; exact hs x

/-- Exact complement duality `OverwhelmingOp (ComplOp C) L ↔ ComplOp (OverwhelmingOp C) L`. -/
theorem overwhelming_compl (C : CompClass) (L : Lang) :
    OverwhelmingOp (ComplOp C) L ↔ ComplOp (OverwhelmingOp C) L := by
  constructor <;> intro h q <;> rcases h q with ⟨r, A, hA, hs⟩ <;>
    refine ⟨r, fun z => !A z, ?_, fun x => ?_⟩
  · exact hA
  · rw [errCount_not]; exact hs x
  · simpa [ComplOp] using hA
  · have heq : errCount (fun z => !A z) r L x = errCount A r (fun u => !L u) x := by
      have h' := errCount_not (fun z => !A z) r L x
      simpa only [Bool.not_not] using h'.symm
    rw [heq]; exact hs x

/-- Monotonicity of `InBP` in the base complexity class. -/
theorem bp_mono {C₁ C₂ : CompClass} (hsub : ∀ L, C₁ L → C₂ L) {L : Lang} (hL : InBP C₁ L) :
    InBP C₂ L := by
  rcases hL with ⟨r, A, hA, hs⟩; exact ⟨r, A, hsub A hA, hs⟩

/-- Monotonicity of `OverwhelmingOp` in the base complexity class. -/
theorem overwhelming_mono {C₁ C₂ : CompClass} (hsub : ∀ L, C₁ L → C₂ L) {L : Lang}
    (hL : OverwhelmingOp C₁ L) : OverwhelmingOp C₂ L := fun q => by
  rcases hL q with ⟨r, A, hA, hs⟩; exact ⟨r, A, hsub A hA, hs⟩

/-- Every language in `C` trivially lies in `OverwhelmingOp C` and `InBP C` (zero error). -/
theorem class_subset_overwhelming {C : CompClass} (hP : ClosedUnderPolyPullback C)
    {L : Lang} (hL : C L) : OverwhelmingOp C L := fun _ => by
  refine ⟨.const 0, fun z => L (fstWord z), hP hL core_fst, fun x => ?_⟩
  have hz : errCount (fun z => L (fstWord z)) (.const 0) L x = 0 := by
    unfold errCount; simp [fstWord_pairWord]
  rw [hz]; simp

/-- Every `OverwhelmingOp C` language lies in `InBP C`. -/
theorem overwhelming_subset_bp {C : CompClass} {L : Lang} (hL : OverwhelmingOp C L) : InBP C L := by
  rw [inBP_iff_errCount]
  rcases hL (.const 2) with ⟨r, A, hA, hs⟩
  exact ⟨r, A, hA, fun x => by simpa [PolyExpr.eval] using hs x⟩

/-- One-sided `InR C` implies two-sided `InBP C`. -/
theorem inR_subset_bp {C : CompClass} {L : Lang} (hL : InR C L) : InBP C L := by
  rcases hL with ⟨r, A, hA, hs⟩
  refine ⟨r, A, hA, fun x => ?_⟩
  cases hLx : L x with
  | true =>
      have hag : agreeCount A r L x = acceptCount A r x := by
        unfold agreeCount acceptCount; simp [hLx]
      rw [hag]; exact (hs x).1 hLx
  | false =>
      have hag : agreeCount A r L x = 2 ^ r.eval x.length := by
        unfold agreeCount
        have hall : ∀ ρ : Fin (2 ^ r.eval x.length),
            A (pairWord x (wordOfFin (r.eval x.length) ρ)) = false := (hs x).2 hLx
        simp [hLx, hall]
      rw [hag]; omega

/-- One-sided `InCoR C` implies two-sided `InBP C`. -/
theorem inCoR_subset_bp {C : CompClass} {L : Lang} (hL : InCoR C L) : InBP C L := by
  rcases hL with ⟨r, A, hA, hs⟩
  refine ⟨r, A, hA, fun x => ?_⟩
  cases hLx : L x with
  | true =>
      have hag : agreeCount A r L x = 2 ^ r.eval x.length := by
        unfold agreeCount
        have hall : ∀ ρ : Fin (2 ^ r.eval x.length),
            A (pairWord x (wordOfFin (r.eval x.length) ρ)) = true := (hs x).1 hLx
        simp [hLx, hall]
      rw [hag]; omega
  | false =>
      have herr : errCount A r L x = acceptCount A r x := by
        unfold errCount acceptCount; congr 1; ext ρ; simp [hLx]
      have hpart := agreeCount_add_errCount A r L x
      have hle := (hs x).2 hLx
      omega

/-- `InBP` preserves `ClosedUnderPolyPullback` by taking the prefix of `r(|g x|)` random bits. -/
theorem bp_pullback {C : CompClass} (hP : ClosedUnderPolyPullback C) :
    ClosedUnderPolyPullback (InBP C) := by
  intro L g hL hg
  rw [inBP_iff_errCount] at hL ⊢
  rcases hL with ⟨r, A, hA, hAerr⟩
  rcases corePolyTimeFn_length_polyExpr hg with ⟨pg, hpg⟩
  let Q : PolyExpr := r.comp pg
  let tr : Word → Word := fun z =>
    let y := g (fstWord z)
    pairWord y (takeUnaryW (unaryWord (r.eval y.length)) (sndWord z))
  have htr : CorePolyTimeFn tr :=
    core_pair (core_comp hg core_fst)
      (core_takeUnaryW (core_comp (core_polyExpr_unary r) (core_comp hg core_fst)) core_snd)
  refine ⟨Q, fun z => A (tr z), hP hA htr, fun x => ?_⟩
  have hmQ : r.eval (g x).length ≤ Q.eval x.length := by
    simpa [Q, PolyExpr.eval_comp] using r.eval_mono (hpg x)
  have hQ : r.eval (g x).length + (Q.eval x.length - r.eval (g x).length) = Q.eval x.length :=
    Nat.add_sub_of_le hmQ
  let e : Fin (2 ^ r.eval (g x).length) × Fin (2 ^ (Q.eval x.length - r.eval (g x).length)) ≃
      Fin (2 ^ Q.eval x.length) :=
    (joinFinEquiv (r.eval (g x).length) (Q.eval x.length - r.eval (g x).length)).trans
      (finCongr (congrArg (2 ^ ·) hQ))
  have hword : ∀ p, wordOfFin (Q.eval x.length) (e p) =
      wordOfFin (r.eval (g x).length) p.1 ++ wordOfFin (Q.eval x.length - r.eval (g x).length) p.2 := by
    intro ⟨u, v⟩
    simp only [e, Equiv.trans_apply, joinFinEquiv, Equiv.coe_fn_mk]
    rw [wordOfFin_finCongr hQ, wordOfFin_joinFin]
  have herr_eq : errCount (fun z => A (tr z)) Q (fun u => L (g u)) x =
      errCount A r L (g x) * 2 ^ (Q.eval x.length - r.eval (g x).length) := by
    unfold errCount
    have hbij : (Finset.univ.filter (fun w : Fin (2 ^ Q.eval x.length) =>
        A (tr (pairWord x (wordOfFin (Q.eval x.length) w))) ≠ L (g x))).card =
      (Finset.univ.filter (fun p : Fin (2 ^ r.eval (g x).length) ×
          Fin (2 ^ (Q.eval x.length - r.eval (g x).length)) =>
        A (pairWord (g x) (wordOfFin (r.eval (g x).length) p.1)) ≠ L (g x))).card := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hew : wordOfFin (Q.eval x.length) w =
            wordOfFin (r.eval (g x).length) (e.symm w).1 ++
              wordOfFin (Q.eval x.length - r.eval (g x).length) (e.symm w).2 := by
          simpa using hword (e.symm w)
        simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length, hew,
          List.take_left' (wordOfFin_length _ _)] using hw
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
        simpa [tr, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length, hword p,
          List.take_left' (wordOfFin_length _ _)] using hp
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => by
      by_cases hu : A (pairWord (g x) (wordOfFin (r.eval (g x).length) u)) ≠ L (g x) <;> simp [hu]
  rw [herr_eq]
  have hpow : 2 ^ Q.eval x.length =
      2 ^ r.eval (g x).length * 2 ^ (Q.eval x.length - r.eval (g x).length) := by
    rw [← Nat.pow_add, hQ]
  rw [hpow]
  have h1 := Nat.mul_le_mul_right (2 ^ (Q.eval x.length - r.eval (g x).length)) (hAerr (g x))
  linarith

end PNP.TO92CountingOperatorsAndAmplificationCore
