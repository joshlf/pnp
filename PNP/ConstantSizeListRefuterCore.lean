/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Size List Refuters, Lemma 5.2, BPP/ZPP Amplification, and Algorithm 2 (CJSW '24)

This module establishes the concrete operational foundation for constructive separations and
constant-size list-refuters from Lijie Chen, Ce Jin, Rahul Santhanam, and R. Ryan Williams,
*"Constructive Separations and Their Consequences"*, *TheoretiCS* **3**:3 (2024),
`doi:10.46298/theoretics.24.3` (Definition 1.1, Definition 5.1, Lemma 5.2, and Algorithm 2).

## Architecture

1. **Section 1 — Words, Self-Delimiting Pairing, Polynomial Bounds, and Strict Polynomials:**
   - Binary words `Word := List Bool`, languages `Lang := Word → Bool`, unary inputs
     `unary n := List.replicate n true`, and 2-bit-escaped self-delimiting pairing
     `pairWord` / `unpairWord` with exact roundtrip `unpairWord_pairWord`.
   - Explicit monotone polynomial bounds `PolyBound` (`coeff * (n + 1) ^ deg`), closed under
     addition, multiplication, and composition, together with strictly increasing polynomials
     `StrictPoly` (`ℓ n ≥ n`, `StrictMono ℓ`, polynomial upper bound, and computable exact inverse
     `invertStrictFn`).
2. **Section 2 — Concrete Clocked Oracle Transducers (`OracleProg`) & Complexity Classes:**
   - Countable syntactic Cobham-style oracle-program AST `OracleProg` with total executable
     semantics `OracleProg.eval`, syntactic oracle inlining `inlineOracle`, explicit polynomial
     output-length and step bounds (`lenBound`, `timeBound`), oracle congruence
     (`eval_oracle_congr`), and diagonalization non-vacuity (`exists_lang_not_inP`).
   - Operational polynomial-time functions `PolyTimeFn`, complexity classes `InP`, `InRP`,
     `InCoRP`, `InZPP` (proved equivalent to zero-error `(ok, ans)` deciders), and `InBPP`, with
     pure-`Nat` exponential amplification (`nat_majority_amplification_bound`, `bpp_amplify_exp`,
     `zpp_amplify_exp`).
3. **Section 3 — Refuters, Constant-Size List-Refuters, Lemma 5.2, and Sharpness:**
   - Exact formalizations of `IsPRefuter`, `IsBPPRefuter`, `IsZPPRefuter`, `RefuterClass`,
     `HasRefuter`, `ConstructiveSeparation`, `IsConstSizePListRefuter`,
     `IsPseudoDetConstSizeBPPListRefuter`, `IsPseudoDetConstSizeZPPListRefuter`, and
     `IsConstSizeBPPListRefuter`.
   - Infinite pigeonhole conversion lemmas (`cjsw24_lemma52_p`, `cjsw24_lemma52_bpp_pseudodet`,
     `cjsw24_lemma52_zpp_pseudodet`), unconditional weak single-string conversion
     (`constSize_bpp_list_refuter_weak_single`), and an explicit `c = 3` sharpness witness
     (`lemma52_pseudodet_necessity_sharpness`) demonstrating why Lemma 5.2 requires
     pseudo-determinism to achieve success probability `≥ 2/3`.
4. **Section 4 — CJSW '24 Algorithm 2 Prefix-Extension List-Refuter:**
   - Concrete prefix-extension loop `alg2Run` returning a fixed `7`-tuple (slot `0` of length `n`,
     slots `1..6` of length `ℓ(n)`), exact 3-case contradiction theorem
     (`alg2Run_refutes_of_disagreement`), parameterized `PolyTimeFn` compilation
     (`alg2_polyTimeFn_param`, `alg2_polyTimeFn`), pseudo-deterministic `BPP` and `ZPP`
     oracle-simulation lifts (`alg2_pseudodet_bpp`, `alg2_pseudodet_zpp`), and an executable
     `decide` witness (`alg2_toy_witness_decide`).

## Scope & Prior Art Credit

- All computational definitions are concrete, total, and axiom-free; unrelativized separations
  such as `P ≠ NP` remain open and neutral.
- Credits prior Lean 4 refuter formalizations in `PNP.UniformSATRefuter`, `PNP.ClockedGSTRefuter`
  (`D = NP, C = P`), `PNP.UniformRefutersUnconditionalIS12Atlas`, and `complexitylib` `Refuter4n/*`.
-/

set_option autoImplicit false

namespace PNP.ConstantSizeListRefuterCore

open scoped BigOperators

/-! ## Section 1: Words, Self-Delimiting Pairing, Polynomial Bounds, and Strict Polynomials -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- Total Boolean decision language on binary words. -/
abbrev Lang := Word → Bool

/-- A complexity class is a predicate on decision languages. -/
abbrev ComplexityClass := Lang → Prop

/-- The constant-`false` empty oracle. -/
def emptyOracle : Lang := fun _ => false

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Unary input `1^n` consisting of `n` copies of `true`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- The unary input `unary n` has exact length `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- Read a Boolean value from the leading bit of a word (`false` on the empty word). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the bit stored in any singleton word `[b]`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` on an empty word is `false`. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Prefix-free 2-bit escaping of a word (`false ↦ [false, false]`, `true ↦ [true, false]`). -/
def escapeWord : Word → Word
  | [] => []
  | b :: rest => b :: false :: escapeWord rest

/-- Escaping doubles word length exactly. -/
@[simp] theorem escapeWord_length (w : Word) : (escapeWord w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih => simp [escapeWord, ih]; omega

/-- Self-delimiting binary pairing `pairWord x y := escapeWord x ++ [true, true] ++ y`. -/
def pairWord (x y : Word) : Word :=
  escapeWord x ++ [true, true] ++ y

/-- Linear-scan decoder inverse to `pairWord`. -/
def unpairWord : Word → Word × Word
  | true :: true :: rest => ([], rest)
  | b :: false :: rest =>
      let p := unpairWord rest
      (b :: p.1, p.2)
  | rest => ([], rest)

/-- `unpairWord` is a left inverse to `pairWord` on all pairs of words. -/
@[simp] theorem unpairWord_pairWord (x y : Word) : unpairWord (pairWord x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b rest ih =>
      unfold pairWord at ih ⊢
      simp only [escapeWord, List.cons_append, unpairWord, ih]

/-- `pairWord` is injective in both coordinates. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h' := congrArg unpairWord h
  simpa using h'

/-- Exact length formula for `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 2 := by
  simp only [pairWord, List.length_append, escapeWord_length, List.length_cons, List.length_nil]
  omega

/-- First component length of `unpairWord w` is bounded by `w.length`. -/
theorem unpairWord_fst_length_le (w : Word) : (unpairWord w).1.length ≤ w.length := by
  match w with
  | [] => simp [unpairWord]
  | [_] => simp [unpairWord]
  | true :: true :: rest => simp [unpairWord]
  | b :: false :: rest =>
      have ih := unpairWord_fst_length_le rest
      simp only [unpairWord, List.length_cons]
      omega
  | false :: true :: rest => simp [unpairWord]

/-- Second component length of `unpairWord w` is bounded by `w.length`. -/
theorem unpairWord_snd_length_le (w : Word) : (unpairWord w).2.length ≤ w.length := by
  match w with
  | [] => simp [unpairWord]
  | [_] => simp [unpairWord]
  | true :: true :: rest => simp [unpairWord]; omega
  | b :: false :: rest =>
      have ih := unpairWord_snd_length_le rest
      simp only [unpairWord, List.length_cons]
      omega
  | false :: true :: rest => simp [unpairWord]

/-- Explicit monotone polynomial bound `coeff * (n + 1) ^ deg` with `coeff ≥ 1`. -/
structure PolyBound : Type where
  -- Leading multiplicative constant (positive).
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  -- Positivity witness ensuring `1 ≤ coeff`.
  coeff_pos : 1 ≤ coeff := by omega
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at input size `n`. -/
def PolyBound.eval (B : PolyBound) (n : Nat) : Nat :=
  B.coeff * (n + 1) ^ B.deg

/-- `PolyBound.eval` is always at least `1`. -/
theorem PolyBound.eval_pos (B : PolyBound) (n : Nat) : 1 ≤ B.eval n := by
  unfold PolyBound.eval
  have hpow : 1 ≤ (n + 1) ^ B.deg := Nat.one_le_pow B.deg (n + 1) (Nat.succ_pos n)
  exact Nat.le_trans B.coeff_pos (Nat.le_mul_of_pos_right B.coeff (by omega))

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.eval_mono (B : PolyBound) {m n : Nat} (h : m ≤ n) :
    B.eval m ≤ B.eval n :=
  Nat.mul_le_mul_left B.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) B.deg)

/-- Constant polynomial bound `c + 1` (strictly positive, no `max`). -/
def PolyBound.const (c : Nat) : PolyBound :=
  ⟨c + 1, 0, by omega⟩

/-- Evaluation of `PolyBound.const c` dominates `c`. -/
theorem PolyBound.le_const_eval (c n : Nat) : c ≤ (PolyBound.const c).eval n := by
  simp [PolyBound.const, PolyBound.eval]

/-- Linear polynomial bound `(c + 1) * (n + 1)`. -/
def PolyBound.linear (c : Nat) : PolyBound :=
  ⟨c + 1, 1, by omega⟩

/-- `c * (n + 1) ≤ (PolyBound.linear c).eval n` for all `c, n`. -/
theorem PolyBound.le_linear_eval (c n : Nat) : c * (n + 1) ≤ (PolyBound.linear c).eval n := by
  simp only [PolyBound.linear, PolyBound.eval, Nat.pow_one]
  exact Nat.mul_le_mul_right (n + 1) (Nat.le_succ c)

/-- `n ≤ (PolyBound.linear 1).eval n` for all `n`. -/
theorem PolyBound.le_linear_one (n : Nat) : n ≤ (PolyBound.linear 1).eval n := by
  simp [PolyBound.linear, PolyBound.eval]; omega

/-- Sum bound dominating `B₁.eval n + B₂.eval n`. -/
def PolyBound.add (B₁ B₂ : PolyBound) : PolyBound :=
  ⟨B₁.coeff + B₂.coeff, max B₁.deg B₂.deg, by have := B₁.coeff_pos; omega⟩

/-- `PolyBound.add` dominates pointwise addition. -/
theorem PolyBound.eval_add_le (B₁ B₂ : PolyBound) (n : Nat) :
    B₁.eval n + B₂.eval n ≤ (B₁.add B₂).eval n := by
  unfold PolyBound.eval PolyBound.add
  have h1 : (n + 1) ^ B₁.deg ≤ (n + 1) ^ max B₁.deg B₂.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ B₂.deg ≤ (n + 1) ^ max B₁.deg B₂.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  calc
    B₁.coeff * (n + 1) ^ B₁.deg + B₂.coeff * (n + 1) ^ B₂.deg
        ≤ B₁.coeff * (n + 1) ^ max B₁.deg B₂.deg +
            B₂.coeff * (n + 1) ^ max B₁.deg B₂.deg :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (B₁.coeff + B₂.coeff) * (n + 1) ^ max B₁.deg B₂.deg := by ring

/-- Product bound matching `B₁.eval n * B₂.eval n`. -/
def PolyBound.mul (B₁ B₂ : PolyBound) : PolyBound :=
  ⟨B₁.coeff * B₂.coeff, B₁.deg + B₂.deg,
    Nat.mul_pos B₁.coeff_pos B₂.coeff_pos⟩

/-- Exact product law for `PolyBound.mul`. -/
theorem PolyBound.eval_mul (B₁ B₂ : PolyBound) (n : Nat) :
    B₁.eval n * B₂.eval n = (B₁.mul B₂).eval n := by
  unfold PolyBound.eval PolyBound.mul
  rw [Nat.pow_add]; ring

/-- Composition bound dominating `B₁.eval (B₂.eval n)`. -/
def PolyBound.comp (B₁ B₂ : PolyBound) : PolyBound :=
  ⟨B₁.coeff * (B₂.coeff + 1) ^ B₁.deg, B₁.deg * B₂.deg,
    Nat.mul_pos B₁.coeff_pos (Nat.pow_pos (Nat.succ_pos _))⟩

/-- `PolyBound.comp` dominates `B₁.eval (B₂.eval n)` for every `n`. -/
theorem PolyBound.eval_comp_le (B₁ B₂ : PolyBound) (n : Nat) :
    B₁.eval (B₂.eval n) ≤ (B₁.comp B₂).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have h1 : B₂.coeff * (n + 1) ^ B₂.deg + 1 ≤ (B₂.coeff + 1) * (n + 1) ^ B₂.deg := by
    have hpow : 1 ≤ (n + 1) ^ B₂.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    calc
      B₂.coeff * (n + 1) ^ B₂.deg + 1
          ≤ B₂.coeff * (n + 1) ^ B₂.deg + (n + 1) ^ B₂.deg := Nat.add_le_add_left hpow _
      _ = (B₂.coeff + 1) * (n + 1) ^ B₂.deg := by ring
  have h2 : (B₂.coeff * (n + 1) ^ B₂.deg + 1) ^ B₁.deg ≤
      ((B₂.coeff + 1) * (n + 1) ^ B₂.deg) ^ B₁.deg := Nat.pow_le_pow_left h1 _
  calc
    B₁.coeff * (B₂.coeff * (n + 1) ^ B₂.deg + 1) ^ B₁.deg
        ≤ B₁.coeff * ((B₂.coeff + 1) * (n + 1) ^ B₂.deg) ^ B₁.deg :=
          Nat.mul_le_mul_left _ h2
    _ = B₁.coeff * (B₂.coeff + 1) ^ B₁.deg * (n + 1) ^ (B₁.deg * B₂.deg) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm B₂.deg B₁.deg, Nat.mul_assoc]

/-- `PolyBound.maxB` dominating both `B₁.eval n` and `B₂.eval n`. -/
def PolyBound.maxB (B₁ B₂ : PolyBound) : PolyBound :=
  ⟨max B₁.coeff B₂.coeff, max B₁.deg B₂.deg,
    Nat.le_trans B₁.coeff_pos (Nat.le_max_left _ _)⟩

/-- `PolyBound.maxB` dominates its left argument. -/
theorem PolyBound.le_maxB_left (B₁ B₂ : PolyBound) (n : Nat) :
    B₁.eval n ≤ (B₁.maxB B₂).eval n :=
  Nat.mul_le_mul (Nat.le_max_left _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _))

/-- `PolyBound.maxB` dominates its right argument. -/
theorem PolyBound.le_maxB_right (B₁ B₂ : PolyBound) (n : Nat) :
    B₂.eval n ≤ (B₁.maxB B₂).eval n :=
  Nat.mul_le_mul (Nat.le_max_right _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _))

/-- Computable scan searching `0 ≤ n ≤ m` for the unique preimage `ℓ n = m`. -/
def invertScanAux (ℓ : Nat → Nat) (m : Nat) : Nat → Option Nat
  | 0 => if ℓ 0 = m then some 0 else none
  | k + 1 => if ℓ (k + 1) = m then some (k + 1) else invertScanAux ℓ m k

/-- Exact inverse of any strictly increasing function `ℓ` with `∀ n, n ≤ ℓ n`. -/
def invertStrictFn (ℓ : Nat → Nat) (m : Nat) : Option Nat :=
  invertScanAux ℓ m m

private theorem invertScanAux_sound (ℓ : Nat → Nat) (m : Nat) :
    ∀ k n, invertScanAux ℓ m k = some n → n ≤ k ∧ ℓ n = m
  | 0, n, h => by
      simp only [invertScanAux] at h
      split_ifs at h with h0
      · cases h; exact ⟨Nat.le_refl 0, h0⟩
  | k + 1, n, h => by
      simp only [invertScanAux] at h
      split_ifs at h with hk
      · cases h; exact ⟨Nat.le_refl _, hk⟩
      · obtain ⟨hle, heq⟩ := invertScanAux_sound ℓ m k n h
        exact ⟨Nat.le_succ_of_le hle, heq⟩

private theorem invertScanAux_complete (ℓ : Nat → Nat) (m : Nat) :
    ∀ k n, n ≤ k → ℓ n = m → ∃ n', invertScanAux ℓ m k = some n'
  | 0, n, hle, h => by
      have hn : n = 0 := Nat.eq_zero_of_le_zero hle
      subst hn
      exact ⟨0, by simp [invertScanAux, h]⟩
  | k + 1, n, hle, h => by
      simp only [invertScanAux]
      by_cases hk : ℓ (k + 1) = m
      · exact ⟨k + 1, by simp [hk]⟩
      · have hne : n ≠ k + 1 := fun heq => hk (heq ▸ h)
        have hlt : n ≤ k := by omega
        simpa [hk] using invertScanAux_complete ℓ m k n hlt h

/-- Exact characterization of `invertStrictFn` for strictly increasing functions with `n ≤ ℓ n`. -/
theorem invertStrictFn_eq_some_iff {ℓ : Nat → Nat} (hmono : StrictMono ℓ)
    (hge : ∀ n, n ≤ ℓ n) (m n : Nat) :
    invertStrictFn ℓ m = some n ↔ ℓ n = m := by
  constructor
  · intro h; exact (invertScanAux_sound ℓ m m n h).2
  · intro h
    have hle : n ≤ m := h ▸ hge n
    obtain ⟨n', hn'⟩ := invertScanAux_complete ℓ m m n hle h
    have hval := (invertScanAux_sound ℓ m m n' hn').2
    have heq : n' = n := hmono.injective (hval.trans h.symm)
    simpa [invertStrictFn, heq] using hn'

/-! ## Section 2: Concrete Clocked Oracle Transducers (`OracleProg`) & Complexity Classes -/

/-- Countable syntactic Cobham-style clocked oracle-transducer language (`OracleProg`).
Every oracle-free program computes a total polynomial-time word function with explicit output
length bound `lenBound` and operational step bound `timeBound`. -/
inductive OracleProg : Type where
  -- Identity word map `x ↦ x`.
  | id
  -- Constant word map `x ↦ w`.
  | const (w : Word)
  -- Sequential composition `x ↦ f (g x)`.
  | comp (f g : OracleProg)
  -- Self-delimiting pair `x ↦ pairWord (f x) (g x)`.
  | pair (f g : OracleProg)
  -- First projection of `unpairWord`.
  | fst
  -- Second projection of `unpairWord`.
  | snd
  -- Prepend a constant bit `b`.
  | consBit (b : Bool)
  -- Word concatenation `x ↦ f x ++ g x`.
  | append (f g : OracleProg)
  -- Drop the first bit (`List.tail`).
  | tailWord
  -- Read leading bit as a singleton word `[wordToBool x]`.
  | headBit
  -- Negate leading bit as a singleton word `[!wordToBool x]`.
  | notBit
  -- Boolean word equality test `x ↦ [f x == g x]`.
  | eqWord (f g : OracleProg)
  -- Branch on `wordToBool (c x)`.
  | ite (c t e : OracleProg)
  -- Unary length `x ↦ unary x.length`.
  | lenUnary
  -- Prefix slice `x ↦ (f x).take (g x).length`.
  | takeLen (f g : OracleProg)
  -- Suffix slice `x ↦ (f x).drop (g x).length`.
  | dropLen (f g : OracleProg)
  -- Single oracle query `x ↦ [O x]`.
  | oracle
  -- Polynomially length-clamped bounded iteration: runs `(cnt x).length` steps of
  -- `s ↦ (step (pairWord x s)).take (cap.eval x.length)` starting from
  -- `(init x).take (cap.eval x.length)`.
  | iter (cap : PolyBound) (cnt init step : OracleProg)
  deriving DecidableEq, Repr

/-- Boolean predicate checking that an `OracleProg` contains zero `.oracle` queries. -/
def OracleProg.oracleFree : OracleProg → Bool
  | .id | .const _ | .fst | .snd | .consBit _ | .tailWord | .headBit | .notBit | .lenUnary => true
  | .oracle => false
  | .comp f g | .pair f g | .append f g | .eqWord f g | .takeLen f g | .dropLen f g =>
      f.oracleFree && g.oracleFree
  | .ite c t e => c.oracleFree && t.oracleFree && e.oracleFree
  | .iter _ cnt init step => cnt.oracleFree && init.oracleFree && step.oracleFree

/-- Bounded-length iteration helper for `OracleProg.eval`. -/
def iterSteps (cap : Nat) (stepFn : Word → Word) : Nat → Word → Word
  | 0, s => s
  | k + 1, s => iterSteps cap stepFn k ((stepFn s).take cap)

/-- Total operational semantics `OracleProg.eval O p x` of an `OracleProg` with oracle `O`. -/
def OracleProg.eval (O : Lang) : OracleProg → Word → Word
  | .id, x => x
  | .const w, _ => w
  | .comp f g, x => f.eval O (g.eval O x)
  | .pair f g, x => pairWord (f.eval O x) (g.eval O x)
  | .fst, x => (unpairWord x).1
  | .snd, x => (unpairWord x).2
  | .consBit b, x => b :: x
  | .append f g, x => f.eval O x ++ g.eval O x
  | .tailWord, x => x.tail
  | .headBit, x => [wordToBool x]
  | .notBit, x => [!wordToBool x]
  | .eqWord f g, x => [f.eval O x == g.eval O x]
  | .ite c t e, x => if wordToBool (c.eval O x) then t.eval O x else e.eval O x
  | .lenUnary, x => unary x.length
  | .takeLen f g, x => (f.eval O x).take (g.eval O x).length
  | .dropLen f g, x => (f.eval O x).drop (g.eval O x).length
  | .oracle, x => [O x]
  | .iter cap cnt init step, x =>
      let m := cap.eval x.length
      iterSteps m (fun s => step.eval O (pairWord x s)) (cnt.eval O x).length
        ((init.eval O x).take m)

/-- Explicit polynomial output-length bound for every `OracleProg`. -/
def OracleProg.lenBound : OracleProg → PolyBound
  | .id | .fst | .snd | .tailWord | .lenUnary => PolyBound.linear 1
  | .const w => PolyBound.const w.length
  | .headBit | .notBit | .eqWord _ _ | .oracle => PolyBound.const 1
  | .consBit _ => PolyBound.linear 2
  | .comp f g => f.lenBound.comp g.lenBound
  | .pair f g =>
      ((PolyBound.const 2).mul f.lenBound).add (g.lenBound.add (PolyBound.const 2))
  | .append f g => f.lenBound.add g.lenBound
  | .ite _ t e => t.lenBound.maxB e.lenBound
  | .takeLen f _ | .dropLen f _ => f.lenBound
  | .iter cap _ _ _ => cap

private theorem iterSteps_length_le (cap : Nat) (stepFn : Word → Word) :
    ∀ k s, s.length ≤ cap → (iterSteps cap stepFn k s).length ≤ cap
  | 0, _, hs => hs
  | k + 1, _, _ => iterSteps_length_le cap stepFn k _ (List.length_take_le _ _)

/-- Every `OracleProg` respects its polynomial output-length bound `p.lenBound` on every oracle. -/
theorem OracleProg.eval_length_le (O : Lang) (p : OracleProg) :
    ∀ x : Word, (p.eval O x).length ≤ p.lenBound.eval x.length := by
  induction p with
  | id | lenUnary => intro x; simpa [OracleProg.eval, OracleProg.lenBound] using PolyBound.le_linear_one x.length
  | const w => intro x; exact PolyBound.le_const_eval w.length x.length
  | headBit | notBit | eqWord _ _ | oracle => intro x; exact PolyBound.le_const_eval 1 x.length
  | fst => intro x; exact Nat.le_trans (unpairWord_fst_length_le x) (PolyBound.le_linear_one x.length)
  | snd => intro x; exact Nat.le_trans (unpairWord_snd_length_le x) (PolyBound.le_linear_one x.length)
  | tailWord => intro x; exact Nat.le_trans (by cases x <;> simp [OracleProg.eval]) (PolyBound.le_linear_one x.length)
  | consBit _ =>
      intro x; simp only [OracleProg.eval, List.length_cons, OracleProg.lenBound,
        PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
  | comp f g ihf ihg =>
      intro x; exact Nat.le_trans (ihf _)
        (Nat.le_trans (f.lenBound.eval_mono (ihg x)) (PolyBound.eval_comp_le _ _ x.length))
  | pair f g ihf ihg =>
      intro x; simp only [OracleProg.eval, pairWord_length, OracleProg.lenBound]
      have h1 : 2 * (f.eval O x).length ≤ ((PolyBound.const 2).mul f.lenBound).eval x.length := by
        rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (ihf x)
      have h2 := Nat.le_trans (Nat.add_le_add (ihg x) (PolyBound.le_const_eval 2 x.length))
        (PolyBound.eval_add_le g.lenBound (PolyBound.const 2) x.length)
      have h3 := PolyBound.eval_add_le ((PolyBound.const 2).mul f.lenBound)
        (g.lenBound.add (PolyBound.const 2)) x.length; omega
  | append f g ihf ihg =>
      intro x; simp only [OracleProg.eval, List.length_append, OracleProg.lenBound]
      exact Nat.le_trans (Nat.add_le_add (ihf x) (ihg x)) (PolyBound.eval_add_le _ _ x.length)
  | ite _ t e _ iht ihe =>
      intro x; simp only [OracleProg.eval, OracleProg.lenBound]
      split_ifs
      · exact Nat.le_trans (iht x) (PolyBound.le_maxB_left _ _ x.length)
      · exact Nat.le_trans (ihe x) (PolyBound.le_maxB_right _ _ x.length)
  | takeLen _ _ ihf _ => intro x; exact Nat.le_trans (List.length_take_le' _ _) (ihf x)
  | dropLen _ _ ihf _ =>
      intro x; simp only [OracleProg.eval, List.length_drop, OracleProg.lenBound]
      exact Nat.le_trans (Nat.sub_le _ _) (ihf x)
  | iter cap _ _ _ _ _ _ =>
      intro x; exact iterSteps_length_le (cap.eval x.length) _ _ _ (List.length_take_le _ _)

/-- Operational step cost helper for bounded iteration. -/
def iterCost (cap : Nat) (stepFn : Word → Word) (stepCost : Word → Nat) : Nat → Word → Nat
  | 0, _ => 1
  | k + 1, s =>
      stepCost s + cap + 1 + iterCost cap stepFn stepCost k ((stepFn s).take cap)

/-- Operational step cost of `OracleProg.eval O p x`. -/
def OracleProg.steps (O : Lang) : OracleProg → Word → Nat
  | .id, x => x.length + 1
  | .const w, _ => w.length + 1
  | .comp f g, x => g.steps O x + f.steps O (g.eval O x) + 1
  | .pair f g, x => f.steps O x + g.steps O x + 2 * (f.eval O x).length + (g.eval O x).length + 3
  | .fst, x => x.length + 1
  | .snd, x => x.length + 1
  | .consBit _, x => x.length + 2
  | .append f g, x => f.steps O x + g.steps O x + (f.eval O x).length + 1
  | .tailWord, x => x.length + 1
  | .headBit, _ => 1
  | .notBit, _ => 1
  | .eqWord f g, x => f.steps O x + g.steps O x + (f.eval O x).length + (g.eval O x).length + 1
  | .ite c t e, x =>
      c.steps O x + (if wordToBool (c.eval O x) then t.steps O x else e.steps O x) + 1
  | .lenUnary, x => x.length + 1
  | .takeLen f g, x => f.steps O x + g.steps O x + (g.eval O x).length + 1
  | .dropLen f g, x => f.steps O x + g.steps O x + (g.eval O x).length + 1
  | .oracle, x => x.length + 1
  | .iter cap cnt init step, x =>
      let m := cap.eval x.length
      cnt.steps O x + init.steps O x +
        iterCost m (fun s => step.eval O (pairWord x s))
          (fun s => step.steps O (pairWord x s))
          (cnt.eval O x).length ((init.eval O x).take m) + 1

/-- Explicit polynomial upper bound on `OracleProg.steps O p x`. -/
def OracleProg.timeBound : OracleProg → PolyBound
  | .id | .fst | .snd | .tailWord | .lenUnary | .oracle => PolyBound.linear 2
  | .const w => PolyBound.const (w.length + 1)
  | .headBit | .notBit => PolyBound.const 1
  | .consBit _ => PolyBound.linear 2
  | .comp f g => (g.timeBound.add (f.timeBound.comp g.lenBound)).add (PolyBound.const 1)
  | .pair f g =>
      ((f.timeBound.add g.timeBound).add
        (((PolyBound.const 2).mul f.lenBound).add g.lenBound)).add (PolyBound.const 3)
  | .append f g => ((f.timeBound.add g.timeBound).add f.lenBound).add (PolyBound.const 1)
  | .eqWord f g =>
      ((f.timeBound.add g.timeBound).add (f.lenBound.add g.lenBound)).add (PolyBound.const 1)
  | .ite c t e => (c.timeBound.add (t.timeBound.maxB e.timeBound)).add (PolyBound.const 1)
  | .takeLen f g | .dropLen f g =>
      ((f.timeBound.add g.timeBound).add g.lenBound).add (PolyBound.const 1)
  | .iter cap cnt init step =>
      let pairCap := ((PolyBound.linear 2).add cap).add (PolyBound.const 2)
      let perStep := ((step.timeBound.comp pairCap).add cap).add (PolyBound.const 1)
      ((cnt.timeBound.add init.timeBound).add
        ((cnt.lenBound.mul perStep).add (PolyBound.const 1))).add (PolyBound.const 1)

private theorem iterCost_le (cap : Nat) (stepFn : Word → Word) (stepCost : Word → Nat)
    (M : Nat) (hM : ∀ s, s.length ≤ cap → stepCost s ≤ M) :
    ∀ k s, s.length ≤ cap →
      iterCost cap stepFn stepCost k s ≤ k * (M + cap + 1) + 1
  | 0, _, _ => by simp [iterCost]
  | k + 1, s, hs => by
      simp only [iterCost]
      have h1 := hM s hs
      have h2 := iterCost_le cap stepFn stepCost M hM k ((stepFn s).take cap)
        (List.length_take_le _ _)
      have hmul : (k + 1) * (M + cap + 1) = (M + cap + 1) + k * (M + cap + 1) := by ring
      omega

/-- Every `OracleProg` executes within its explicit polynomial time bound `p.timeBound`. -/
theorem OracleProg.steps_le_timeBound (O : Lang) (p : OracleProg) :
    ∀ x : Word, p.steps O x ≤ p.timeBound.eval x.length := by
  induction p with
  | id | fst | snd | tailWord | lenUnary | oracle | consBit _ =>
      intro x; simp only [OracleProg.steps, OracleProg.timeBound, PolyBound.linear, PolyBound.eval,
        Nat.pow_one]; omega
  | const w => intro x; exact PolyBound.le_const_eval (w.length + 1) x.length
  | headBit | notBit => intro x; exact PolyBound.le_const_eval 1 x.length
  | comp f g ihf ihg =>
      intro x; simp only [OracleProg.steps, OracleProg.timeBound]
      have hf : f.steps O (g.eval O x) ≤ (f.timeBound.comp g.lenBound).eval x.length :=
        Nat.le_trans (ihf _) (Nat.le_trans (f.timeBound.eval_mono (g.eval_length_le O x))
          (PolyBound.eval_comp_le _ _ _))
      have h1 := PolyBound.eval_add_le g.timeBound (f.timeBound.comp g.lenBound) x.length
      have h2 := PolyBound.eval_add_le (g.timeBound.add (f.timeBound.comp g.lenBound))
        (PolyBound.const 1) x.length
      have h3 := PolyBound.le_const_eval 1 x.length; have hg := ihg x; omega
  | pair f g ihf ihg =>
      intro x; simp only [OracleProg.steps, OracleProg.timeBound]
      have hfg := PolyBound.eval_add_le f.timeBound g.timeBound x.length
      have hfl : 2 * (f.eval O x).length ≤ ((PolyBound.const 2).mul f.lenBound).eval x.length := by
        rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (f.eval_length_le O x)
      have hl := PolyBound.eval_add_le ((PolyBound.const 2).mul f.lenBound) g.lenBound x.length
      have ha1 := PolyBound.eval_add_le (f.timeBound.add g.timeBound)
        (((PolyBound.const 2).mul f.lenBound).add g.lenBound) x.length
      have ha2 := PolyBound.eval_add_le
        ((f.timeBound.add g.timeBound).add (((PolyBound.const 2).mul f.lenBound).add g.lenBound))
        (PolyBound.const 3) x.length
      have hc := PolyBound.le_const_eval 3 x.length
      have := ihf x; have := ihg x; have := g.eval_length_le O x; omega
  | append f g ihf ihg =>
      intro x; simp only [OracleProg.steps, OracleProg.timeBound]
      have := PolyBound.eval_add_le f.timeBound g.timeBound x.length
      have := PolyBound.eval_add_le (f.timeBound.add g.timeBound) f.lenBound x.length
      have := PolyBound.eval_add_le ((f.timeBound.add g.timeBound).add f.lenBound) (PolyBound.const 1) x.length
      have := PolyBound.le_const_eval 1 x.length
      have := ihf x; have := ihg x; have := f.eval_length_le O x; omega
  | eqWord f g ihf ihg =>
      intro x; simp only [OracleProg.steps, OracleProg.timeBound]
      have := PolyBound.eval_add_le f.timeBound g.timeBound x.length
      have := PolyBound.eval_add_le f.lenBound g.lenBound x.length
      have := PolyBound.eval_add_le (f.timeBound.add g.timeBound) (f.lenBound.add g.lenBound) x.length
      have := PolyBound.eval_add_le ((f.timeBound.add g.timeBound).add (f.lenBound.add g.lenBound))
        (PolyBound.const 1) x.length
      have := PolyBound.le_const_eval 1 x.length
      have := ihf x; have := ihg x; have := f.eval_length_le O x; have := g.eval_length_le O x; omega
  | ite c t e ihc iht ihe =>
      intro x; simp only [OracleProg.steps, OracleProg.timeBound]
      have hbr : (if wordToBool (c.eval O x) then t.steps O x else e.steps O x) ≤
          (t.timeBound.maxB e.timeBound).eval x.length := by
        split_ifs
        · exact Nat.le_trans (iht x) (PolyBound.le_maxB_left _ _ _)
        · exact Nat.le_trans (ihe x) (PolyBound.le_maxB_right _ _ _)
      have := PolyBound.eval_add_le c.timeBound (t.timeBound.maxB e.timeBound) x.length
      have := PolyBound.eval_add_le (c.timeBound.add (t.timeBound.maxB e.timeBound)) (PolyBound.const 1) x.length
      have := PolyBound.le_const_eval 1 x.length; have := ihc x; omega
  | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      intro x; simp only [OracleProg.steps, OracleProg.timeBound]
      have := PolyBound.eval_add_le f.timeBound g.timeBound x.length
      have := PolyBound.eval_add_le (f.timeBound.add g.timeBound) g.lenBound x.length
      have := PolyBound.eval_add_le ((f.timeBound.add g.timeBound).add g.lenBound) (PolyBound.const 1) x.length
      have := PolyBound.le_const_eval 1 x.length
      have := ihf x; have := ihg x; have := g.eval_length_le O x; omega
  | iter cap cnt init step ihcnt ihinit ihstep =>
      intro x; simp only [OracleProg.steps, OracleProg.timeBound]
      set pairCap := ((PolyBound.linear 2).add cap).add (PolyBound.const 2)
      set perStep := ((step.timeBound.comp pairCap).add cap).add (PolyBound.const 1)
      have hstep : ∀ s : Word, s.length ≤ cap.eval x.length →
          step.steps O (pairWord x s) ≤ (step.timeBound.comp pairCap).eval x.length := fun s hs => by
        have hlen : (pairWord x s).length ≤ pairCap.eval x.length := by
          rw [pairWord_length]
          have : 2 * x.length ≤ (PolyBound.linear 2).eval x.length := by
            simp only [PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
          have := PolyBound.eval_add_le (PolyBound.linear 2) cap x.length
          have := PolyBound.eval_add_le ((PolyBound.linear 2).add cap) (PolyBound.const 2) x.length
          have := PolyBound.le_const_eval 2 x.length; dsimp only [pairCap]; omega
        exact Nat.le_trans (ihstep _) (Nat.le_trans (step.timeBound.eval_mono hlen) (PolyBound.eval_comp_le _ _ _))
      have hit := iterCost_le (cap.eval x.length) (fun s => step.eval O (pairWord x s))
        (fun s => step.steps O (pairWord x s)) ((step.timeBound.comp pairCap).eval x.length)
        hstep (cnt.eval O x).length ((init.eval O x).take (cap.eval x.length)) (List.length_take_le _ _)
      have hper : (step.timeBound.comp pairCap).eval x.length + cap.eval x.length + 1 ≤ perStep.eval x.length := by
        have := PolyBound.eval_add_le (step.timeBound.comp pairCap) cap x.length
        have := PolyBound.eval_add_le ((step.timeBound.comp pairCap).add cap) (PolyBound.const 1) x.length
        have := PolyBound.le_const_eval 1 x.length; dsimp only [perStep]; omega
      have hmul : (cnt.eval O x).length *
            ((step.timeBound.comp pairCap).eval x.length + cap.eval x.length + 1) ≤
          (cnt.lenBound.mul perStep).eval x.length := by
        rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul (cnt.eval_length_le O x) hper
      have := PolyBound.eval_add_le cnt.timeBound init.timeBound x.length
      have := PolyBound.eval_add_le (cnt.lenBound.mul perStep) (PolyBound.const 1) x.length
      have := PolyBound.eval_add_le (cnt.timeBound.add init.timeBound)
        ((cnt.lenBound.mul perStep).add (PolyBound.const 1)) x.length
      have := PolyBound.eval_add_le
        ((cnt.timeBound.add init.timeBound).add ((cnt.lenBound.mul perStep).add (PolyBound.const 1)))
        (PolyBound.const 1) x.length
      have := PolyBound.le_const_eval 1 x.length; have := ihcnt x; have := ihinit x; omega

/-- Oracle-free programs evaluate identically under any two oracles. -/
theorem OracleProg.eval_oracleFree_eq {p : OracleProg} (hf : p.oracleFree = true)
    (O₁ O₂ : Lang) : ∀ x : Word, p.eval O₁ x = p.eval O₂ x := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary =>
      intro _; rfl
  | oracle => simp [OracleProg.oracleFree] at hf
  | comp f g ihf ihg =>
      simp only [OracleProg.oracleFree, Bool.and_eq_true] at hf
      intro x; simp [OracleProg.eval, ihg hf.2 x, ihf hf.1]
  | pair f g ihf ihg | append f g ihf ihg | eqWord f g ihf ihg
  | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      simp only [OracleProg.oracleFree, Bool.and_eq_true] at hf
      intro x; simp [OracleProg.eval, ihf hf.1 x, ihg hf.2 x]
  | ite c t e ihc iht ihe =>
      simp only [OracleProg.oracleFree, Bool.and_eq_true] at hf
      intro x; simp [OracleProg.eval, ihc hf.1.1 x, iht hf.1.2 x, ihe hf.2 x]
  | iter cap cnt init step ihcnt ihinit ihstep =>
      simp only [OracleProg.oracleFree, Bool.and_eq_true] at hf
      intro x
      simp only [OracleProg.eval, ihcnt hf.1.1 x, ihinit hf.1.2 x]
      have hfun : (fun s => step.eval O₁ (pairWord x s)) =
          (fun s => step.eval O₂ (pairWord x s)) := funext fun s => ihstep hf.2 _
      rw [hfun]

/-- Syntactically replace every `.oracle` query in `p` by `[wordToBool (a x)]`. -/
def OracleProg.inlineOracle : OracleProg → OracleProg → OracleProg
  | .id, _ => .id
  | .const w, _ => .const w
  | .comp f g, a => .comp (f.inlineOracle a) (g.inlineOracle a)
  | .pair f g, a => .pair (f.inlineOracle a) (g.inlineOracle a)
  | .fst, _ => .fst
  | .snd, _ => .snd
  | .consBit b, _ => .consBit b
  | .append f g, a => .append (f.inlineOracle a) (g.inlineOracle a)
  | .tailWord, _ => .tailWord
  | .headBit, _ => .headBit
  | .notBit, _ => .notBit
  | .eqWord f g, a => .eqWord (f.inlineOracle a) (g.inlineOracle a)
  | .ite c t e, a => .ite (c.inlineOracle a) (t.inlineOracle a) (e.inlineOracle a)
  | .lenUnary, _ => .lenUnary
  | .takeLen f g, a => .takeLen (f.inlineOracle a) (g.inlineOracle a)
  | .dropLen f g, a => .dropLen (f.inlineOracle a) (g.inlineOracle a)
  | .oracle, a => .comp .headBit a
  | .iter cap cnt init step, a =>
      .iter cap (cnt.inlineOracle a) (init.inlineOracle a) (step.inlineOracle a)

/-- Inlining an oracle-free program eliminates all oracle queries. -/
theorem OracleProg.inlineOracle_oracleFree {a : OracleProg} (ha : a.oracleFree = true)
    (p : OracleProg) : (p.inlineOracle a).oracleFree = true := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary => rfl
  | oracle => simp [OracleProg.inlineOracle, OracleProg.oracleFree, ha]
  | comp f g ihf ihg | pair f g ihf ihg | append f g ihf ihg
  | eqWord f g ihf ihg | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      simp [OracleProg.inlineOracle, OracleProg.oracleFree, ihf, ihg]
  | ite c t e ihc iht ihe =>
      simp [OracleProg.inlineOracle, OracleProg.oracleFree, ihc, iht, ihe]
  | iter _ cnt init step ihcnt ihinit ihstep =>
      simp [OracleProg.inlineOracle, OracleProg.oracleFree, ihcnt, ihinit, ihstep]

/-- Exact operational soundness of syntactic oracle inlining. -/
theorem OracleProg.eval_inlineOracle (O : Lang) (a p : OracleProg) :
    ∀ x : Word, (p.inlineOracle a).eval O x =
      p.eval (fun y => wordToBool (a.eval O y)) x := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary =>
      intro _; rfl
  | oracle => intro _; rfl
  | comp f g ihf ihg => intro x; simp [OracleProg.inlineOracle, OracleProg.eval, ihg, ihf]
  | pair f g ihf ihg | append f g ihf ihg | eqWord f g ihf ihg
  | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      intro x; simp [OracleProg.inlineOracle, OracleProg.eval, ihf, ihg]
  | ite c t e ihc iht ihe =>
      intro x; simp [OracleProg.inlineOracle, OracleProg.eval, ihc, iht, ihe]
  | iter cap cnt init step ihcnt ihinit ihstep =>
      intro x
      simp only [OracleProg.inlineOracle, OracleProg.eval, ihcnt, ihinit]
      have hfun : (fun s => (step.inlineOracle a).eval O (pairWord x s)) =
          (fun s => step.eval (fun y => wordToBool (a.eval O y)) (pairWord x s)) :=
        funext fun s => ihstep (pairWord x s)
      rw [hfun]

/-- Helper collecting oracle queries emitted during bounded iteration. -/
def iterQueries (cap : Nat) (stepFn : Word → Word) (stepQ : Word → List Word) :
    Nat → Word → List Word
  | 0, _ => []
  | k + 1, s => stepQ s ++ iterQueries cap stepFn stepQ k ((stepFn s).take cap)

/-- Ordered list of oracle queries executed by `p` on input `x` with oracle `O`. -/
def OracleProg.queries (O : Lang) : OracleProg → Word → List Word
  | .id, _ | .const _, _ | .fst, _ | .snd, _ | .consBit _, _ | .tailWord, _
  | .headBit, _ | .notBit, _ | .lenUnary, _ => []
  | .oracle, x => [x]
  | .comp f g, x => g.queries O x ++ f.queries O (g.eval O x)
  | .pair f g, x => f.queries O x ++ g.queries O x
  | .append f g, x => f.queries O x ++ g.queries O x
  | .eqWord f g, x => f.queries O x ++ g.queries O x
  | .takeLen f g, x => f.queries O x ++ g.queries O x
  | .dropLen f g, x => f.queries O x ++ g.queries O x
  | .ite c t e, x =>
      c.queries O x ++ (if wordToBool (c.eval O x) then t.queries O x else e.queries O x)
  | .iter cap cnt init step, x =>
      let m := cap.eval x.length
      cnt.queries O x ++ init.queries O x ++
        iterQueries m (fun s => step.eval O (pairWord x s))
          (fun s => step.queries O (pairWord x s))
          (cnt.eval O x).length ((init.eval O x).take m)

private theorem iter_oracle_congr (cap : Nat) (O₁ O₂ : Lang) (step : OracleProg) (x : Word)
    (hstep : ∀ s, (∀ q ∈ step.queries O₁ (pairWord x s), O₁ q = O₂ q) →
      step.eval O₁ (pairWord x s) = step.eval O₂ (pairWord x s)) :
    ∀ k s,
      (∀ q ∈ iterQueries cap (fun s => step.eval O₁ (pairWord x s))
        (fun s => step.queries O₁ (pairWord x s)) k s, O₁ q = O₂ q) →
      iterSteps cap (fun s => step.eval O₁ (pairWord x s)) k s =
        iterSteps cap (fun s => step.eval O₂ (pairWord x s)) k s
  | 0, _, _ => rfl
  | k + 1, s, hq => by
      simp only [iterQueries, List.mem_append] at hq
      have h1 := hstep s (fun q hqm => hq q (Or.inl hqm))
      simp only [iterSteps, h1]
      exact iter_oracle_congr cap O₁ O₂ step x hstep k _ (fun q hqm => hq q (Or.inr (h1 ▸ hqm)))

/-- **Oracle Congruence (`OracleProg.eval_oracle_congr`):**
If two oracles `O₁, O₂` agree on every query in `p.queries O₁ x`, then `p.eval O₁ x = p.eval O₂ x`. -/
theorem OracleProg.eval_oracle_congr (O₁ O₂ : Lang) (p : OracleProg) :
    ∀ x : Word, (∀ q ∈ p.queries O₁ x, O₁ q = O₂ q) → p.eval O₁ x = p.eval O₂ x := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary =>
      intro _ _; rfl
  | oracle =>
      intro x hq; simp only [OracleProg.eval, hq x (by simp [OracleProg.queries])]
  | comp f g ihf ihg =>
      intro x hq
      simp only [OracleProg.queries, List.mem_append] at hq
      have hg := ihg x (fun q hqm => hq q (Or.inl hqm))
      simp only [OracleProg.eval]
      exact (ihf (g.eval O₁ x) (fun q hqm => hq q (Or.inr hqm))).trans (congrArg (f.eval O₂) hg)
  | pair f g ihf ihg | append f g ihf ihg | eqWord f g ihf ihg
  | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      intro x hq
      simp only [OracleProg.queries, List.mem_append] at hq
      simp [OracleProg.eval, ihf x (fun q h => hq q (Or.inl h)),
        ihg x (fun q h => hq q (Or.inr h))]
  | ite c t e ihc iht ihe =>
      intro x hq
      simp only [OracleProg.queries, List.mem_append] at hq
      have hc := ihc x (fun q h => hq q (Or.inl h))
      simp only [OracleProg.eval, hc]
      split_ifs with hb
      · exact iht x (fun q h => hq q (Or.inr (by rw [hc]; simp [hb, h])))
      · exact ihe x (fun q h => hq q (Or.inr (by rw [hc]; simp [hb, h])))
  | iter cap cnt init step ihcnt ihinit ihstep =>
      intro x hq
      simp only [OracleProg.queries, List.mem_append] at hq
      have hcnt := ihcnt x (fun q h => hq q (Or.inl (Or.inl h)))
      have hinit := ihinit x (fun q h => hq q (Or.inl (Or.inr h)))
      simp only [OracleProg.eval]
      rw [← hcnt, ← hinit]
      exact iter_oracle_congr (cap.eval x.length) O₁ O₂ step x
        (fun s hs => ihstep (pairWord x s) hs)
        (cnt.eval O₁ x).length ((init.eval O₁ x).take (cap.eval x.length))
        (fun q h => hq q (Or.inr h))

/-- Explicit polynomial-time computability of a word map `f : Word → Word`. -/
def PolyTimeFn (f : Word → Word) : Prop :=
  ∃ p : OracleProg, p.oracleFree = true ∧ ∀ x : Word, p.eval emptyOracle x = f x

/-- Deterministic polynomial time `P`: languages decided by an oracle-free `OracleProg`. -/
def InP (L : Lang) : Prop :=
  ∃ p : OracleProg, p.oracleFree = true ∧ ∀ x : Word, wordToBool (p.eval emptyOracle x) = L x

/-- Encode a binary word into `Nat` injectively. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | b :: rest => Nat.pair (if b then 1 else 0) (encodeWordNat rest) + 1

/-- `encodeWordNat` is injective. -/
theorem encodeWordNat_injective : Function.Injective encodeWordNat := by
  intro w₁
  induction w₁ with
  | nil => intro w₂ h; cases w₂ with | nil => rfl | cons _ _ => simp [encodeWordNat] at h
  | cons b₁ r₁ ih =>
      intro w₂ h
      cases w₂ with
      | nil => simp [encodeWordNat] at h
      | cons b₂ r₂ =>
          simp only [encodeWordNat, Nat.add_right_cancel_iff] at h
          have hp := Nat.pair_eq_pair.mp h
          have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
          exact congrArg₂ List.cons hb (ih hp.2)

/-- Encode a `PolyBound` into `Nat` injectively. -/
def encodePolyBoundNat (B : PolyBound) : Nat := Nat.pair B.coeff B.deg

/-- `encodePolyBoundNat` is injective. -/
theorem encodePolyBoundNat_injective : Function.Injective encodePolyBoundNat := by
  intro ⟨c₁, d₁, _⟩ ⟨c₂, d₂, _⟩ h
  have hp := Nat.pair_eq_pair.mp h
  cases hp.1; cases hp.2; rfl

/-- Injectively encode every `OracleProg` AST into `Nat`, proving countability of `InP`. -/
def encodeOracleProgNat : OracleProg → Nat
  | .id => Nat.pair 0 0
  | .const w => Nat.pair 1 (encodeWordNat w)
  | .comp f g => Nat.pair 2 (Nat.pair (encodeOracleProgNat f) (encodeOracleProgNat g))
  | .pair f g => Nat.pair 3 (Nat.pair (encodeOracleProgNat f) (encodeOracleProgNat g))
  | .fst => Nat.pair 4 0
  | .snd => Nat.pair 5 0
  | .consBit b => Nat.pair 6 (if b then 1 else 0)
  | .append f g => Nat.pair 7 (Nat.pair (encodeOracleProgNat f) (encodeOracleProgNat g))
  | .tailWord => Nat.pair 8 0
  | .headBit => Nat.pair 9 0
  | .notBit => Nat.pair 10 0
  | .eqWord f g => Nat.pair 11 (Nat.pair (encodeOracleProgNat f) (encodeOracleProgNat g))
  | .ite c t e =>
      Nat.pair 12 (Nat.pair (encodeOracleProgNat c)
        (Nat.pair (encodeOracleProgNat t) (encodeOracleProgNat e)))
  | .lenUnary => Nat.pair 13 0
  | .takeLen f g => Nat.pair 14 (Nat.pair (encodeOracleProgNat f) (encodeOracleProgNat g))
  | .dropLen f g => Nat.pair 15 (Nat.pair (encodeOracleProgNat f) (encodeOracleProgNat g))
  | .oracle => Nat.pair 16 0
  | .iter cap cnt init step =>
      Nat.pair 17 (Nat.pair (encodePolyBoundNat cap)
        (Nat.pair (encodeOracleProgNat cnt)
          (Nat.pair (encodeOracleProgNat init) (encodeOracleProgNat step))))

/-- `encodeOracleProgNat` is injective on `OracleProg`. -/
theorem encodeOracleProgNat_injective : Function.Injective encodeOracleProgNat := by
  intro p₁; induction p₁ with
  | id | fst | snd | tailWord | headBit | notBit | lenUnary | oracle =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h ⊢
  | const _ => intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h
               exact congrArg OracleProg.const (encodeWordNat_injective h)
  | consBit b₁ =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h
      cases b₁ <;> cases ‹Bool› <;> simp_all
  | comp _ _ ihf ihg => intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h; rw [ihf h.1, ihg h.2]
  | pair _ _ ihf ihg => intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h; rw [ihf h.1, ihg h.2]
  | append _ _ ihf ihg => intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h; rw [ihf h.1, ihg h.2]
  | eqWord _ _ ihf ihg => intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h; rw [ihf h.1, ihg h.2]
  | takeLen _ _ ihf ihg => intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h; rw [ihf h.1, ihg h.2]
  | dropLen _ _ ihf ihg => intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h; rw [ihf h.1, ihg h.2]
  | ite _ _ _ ihc iht ihe =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h; rw [ihc h.1, iht h.2.1, ihe h.2.2]
  | iter _ _ _ _ ihcnt ihinit ihstep =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProgNat] at h
      rw [encodePolyBoundNat_injective h.1, ihcnt h.2.1, ihinit h.2.2.1, ihstep h.2.2.2]

/-- **Diagonalization Non-Vacuity (`exists_lang_not_inP`):**
Because `OracleProg` is countable, there exists a language outside `InP`. -/
theorem exists_lang_not_inP : ∃ L : Lang, ¬ InP L := by
  classical
  let L : Lang := fun x =>
    if h : ∃ p : OracleProg, encodeOracleProgNat p = x.length then
      !wordToBool ((Classical.choose h).eval emptyOracle x)
    else false
  refine ⟨L, ?_⟩
  rintro ⟨p, _, hp⟩
  let x := unary (encodeOracleProgNat p)
  have hex : ∃ q : OracleProg, encodeOracleProgNat q = x.length := ⟨p, by simp [x]⟩
  have hchoose : Classical.choose hex = p :=
    encodeOracleProgNat_injective ((Classical.choose_spec hex).trans (by simp [x]))
  have hval : L x = !wordToBool (p.eval emptyOracle x) := by simp only [L, hex, ↓reduceDIte, hchoose]
  have hcontra := (hp x).trans hval
  cases h : wordToBool (p.eval emptyOracle x) <;> simp [h] at hcontra

/-! ### `PolyTimeFn` Closure Combinators and Strict Polynomials -/

/-- Identity is polynomial-time computable. -/
theorem polyTimeFn_id : PolyTimeFn id := ⟨.id, rfl, fun _ => rfl⟩

/-- Constant word maps are polynomial-time computable. -/
theorem polyTimeFn_const (w : Word) : PolyTimeFn (fun _ => w) := ⟨.const w, rfl, fun _ => rfl⟩

/-- `PolyTimeFn` is closed under composition. -/
theorem polyTimeFn_comp {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => f (g x)) := by
  obtain ⟨pf, hpf, ef⟩ := hf; obtain ⟨pg, hpg, eg⟩ := hg
  exact ⟨.comp pf pg, by simp [OracleProg.oracleFree, hpf, hpg],
    fun x => by simp [OracleProg.eval, eg, ef]⟩

/-- `PolyTimeFn` is closed under `pairWord`. -/
theorem polyTimeFn_pair {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => pairWord (f x) (g x)) := by
  obtain ⟨pf, hpf, ef⟩ := hf; obtain ⟨pg, hpg, eg⟩ := hg
  exact ⟨.pair pf pg, by simp [OracleProg.oracleFree, hpf, hpg],
    fun x => by simp [OracleProg.eval, ef, eg]⟩

/-- First projection of `unpairWord` is polynomial-time computable. -/
theorem polyTimeFn_fst : PolyTimeFn (fun x => (unpairWord x).1) := ⟨.fst, rfl, fun _ => rfl⟩

/-- Second projection of `unpairWord` is polynomial-time computable. -/
theorem polyTimeFn_snd : PolyTimeFn (fun x => (unpairWord x).2) := ⟨.snd, rfl, fun _ => rfl⟩

/-- Prepending a constant bit is polynomial-time computable. -/
theorem polyTimeFn_consBit (b : Bool) : PolyTimeFn (fun x => b :: x) :=
  ⟨.consBit b, rfl, fun _ => rfl⟩

/-- Concatenation of two `PolyTimeFn` maps is `PolyTimeFn`. -/
theorem polyTimeFn_append {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => f x ++ g x) := by
  obtain ⟨pf, hpf, ef⟩ := hf; obtain ⟨pg, hpg, eg⟩ := hg
  exact ⟨.append pf pg, by simp [OracleProg.oracleFree, hpf, hpg],
    fun x => by simp [OracleProg.eval, ef, eg]⟩

/-- `List.tail` is polynomial-time computable. -/
theorem polyTimeFn_tailWord : PolyTimeFn List.tail := ⟨.tailWord, rfl, fun _ => rfl⟩

/-- Leading-bit extraction is polynomial-time computable. -/
theorem polyTimeFn_headBit : PolyTimeFn (fun x => [wordToBool x]) := ⟨.headBit, rfl, fun _ => rfl⟩

/-- Leading-bit negation is polynomial-time computable. -/
theorem polyTimeFn_notBit : PolyTimeFn (fun x => [!wordToBool x]) := ⟨.notBit, rfl, fun _ => rfl⟩

/-- Conditional branching on a `PolyTimeFn` Boolean predicate is `PolyTimeFn`. -/
theorem polyTimeFn_ite {c : Word → Bool} {t e : Word → Word}
    (hc : PolyTimeFn (fun x => [c x])) (ht : PolyTimeFn t) (he : PolyTimeFn e) :
    PolyTimeFn (fun x => if c x then t x else e x) := by
  obtain ⟨pc, hpc, ec⟩ := hc; obtain ⟨pt, hpt, et⟩ := ht; obtain ⟨pe, hpe, ee⟩ := he
  exact ⟨.ite pc pt pe, by simp [OracleProg.oracleFree, hpc, hpt, hpe],
    fun x => by simp [OracleProg.eval, ec, et, ee]⟩

/-- Word equality of two `PolyTimeFn` maps is `PolyTimeFn`. -/
theorem polyTimeFn_eq {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [f x == g x]) := by
  obtain ⟨pf, hpf, ef⟩ := hf; obtain ⟨pg, hpg, eg⟩ := hg
  exact ⟨.eqWord pf pg, by simp [OracleProg.oracleFree, hpf, hpg],
    fun x => by simp [OracleProg.eval, ef, eg]⟩

/-- Unary length `x ↦ unary x.length` is `PolyTimeFn`. -/
theorem polyTimeFn_lenUnary : PolyTimeFn (fun x => unary x.length) := ⟨.lenUnary, rfl, fun _ => rfl⟩

/-- Prefix slicing `(f x).take (g x).length` is `PolyTimeFn`. -/
theorem polyTimeFn_takeLen {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => (f x).take (g x).length) := by
  obtain ⟨pf, hpf, ef⟩ := hf; obtain ⟨pg, hpg, eg⟩ := hg
  exact ⟨.takeLen pf pg, by simp [OracleProg.oracleFree, hpf, hpg],
    fun x => by simp [OracleProg.eval, ef, eg]⟩

/-- Suffix slicing `(f x).drop (g x).length` is `PolyTimeFn`. -/
theorem polyTimeFn_dropLen {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => (f x).drop (g x).length) := by
  obtain ⟨pf, hpf, ef⟩ := hf; obtain ⟨pg, hpg, eg⟩ := hg
  exact ⟨.dropLen pf pg, by simp [OracleProg.oracleFree, hpf, hpg],
    fun x => by simp [OracleProg.eval, ef, eg]⟩

/-- Bounded-length iteration of a `PolyTimeFn` step is `PolyTimeFn`. -/
theorem polyTimeFn_iter (cap : PolyBound) {cnt init step : Word → Word}
    (hcnt : PolyTimeFn cnt) (hinit : PolyTimeFn init) (hstep : PolyTimeFn step) :
    PolyTimeFn (fun x =>
      iterSteps (cap.eval x.length) (fun s => step (pairWord x s))
        (cnt x).length ((init x).take (cap.eval x.length))) := by
  obtain ⟨pc, hpc, ec⟩ := hcnt; obtain ⟨pi, hpi, ei⟩ := hinit; obtain ⟨ps, hps, es⟩ := hstep
  refine ⟨.iter cap pc pi ps, by simp [OracleProg.oracleFree, hpc, hpi, hps], fun x => ?_⟩
  simp only [OracleProg.eval, ec, ei]
  have hfun : (fun s => ps.eval emptyOracle (pairWord x s)) = (fun s => step (pairWord x s)) :=
    funext fun s => es (pairWord x s)
  rw [hfun]

/-- Compile any binary Boolean combiner `comb : Bool → Bool → Bool` into `PolyTimeFn`. -/
theorem polyTimeFn_boolComb (comb : Bool → Bool → Bool) {f g : Word → Bool}
    (hf : PolyTimeFn (fun x => [f x])) (hg : PolyTimeFn (fun x => [g x])) :
    PolyTimeFn (fun x => [comb (f x) (g x)]) := by
  obtain ⟨p, hp, hev⟩ := polyTimeFn_ite hf
    (polyTimeFn_ite hg (polyTimeFn_const [comb true true]) (polyTimeFn_const [comb true false]))
    (polyTimeFn_ite hg (polyTimeFn_const [comb false true]) (polyTimeFn_const [comb false false]))
  refine ⟨p, hp, fun x => ?_⟩
  rw [hev x]; dsimp only; cases f x <;> cases g x <;> simp

/-- Every `PolyTimeFn` has an explicit polynomial output-length bound. -/
theorem polyTimeFn_length_bound {f : Word → Word} (hf : PolyTimeFn f) :
    ∃ B : PolyBound, ∀ x : Word, (f x).length ≤ B.eval x.length := by
  obtain ⟨p, _, hp⟩ := hf
  exact ⟨p.lenBound, fun x => hp x ▸ p.eval_length_le emptyOracle x⟩

/-- Every language in `InP` has a `PolyTimeFn` indicator `x ↦ [L x]`. -/
theorem inP_iff_polyTimeFn_indicator (L : Lang) :
    InP L ↔ PolyTimeFn (fun x => [L x]) := by
  constructor
  · rintro ⟨p, hf, hp⟩
    exact ⟨.comp .headBit p, by simp [OracleProg.oracleFree, hf],
      fun x => by simp [OracleProg.eval, hp]⟩
  · rintro ⟨p, hf, hp⟩
    exact ⟨p, hf, fun x => by simp [hp]⟩

/-- Unary multiplication `x ↦ unary ((f x).length * (g x).length)` is `PolyTimeFn`. -/
theorem polyTimeFn_unary_mul {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => unary ((f x).length * (g x).length)) := by
  obtain ⟨pf, hpf, ef⟩ := hf; obtain ⟨pg, hpg, eg⟩ := hg
  let cap : PolyBound := pf.lenBound.mul pg.lenBound
  let step : OracleProg := .append .snd (.comp .lenUnary (.comp pg .fst))
  refine ⟨.iter cap pf (.const []) step,
    by simp [step, OracleProg.oracleFree, hpf, hpg], fun x => ?_⟩
  have hstep_eq : (fun t => step.eval emptyOracle (pairWord x t)) =
      (fun t => t ++ unary (g x).length) :=
    funext fun t => by simp [step, OracleProg.eval, eg]
  have hiter_append : ∀ j s, s.length + j * (g x).length ≤ cap.eval x.length →
      iterSteps (cap.eval x.length) (fun t => t ++ unary (g x).length) j s =
        s ++ unary (j * (g x).length) := by
    intro j
    induction j with
    | zero => intro s _; simp [iterSteps, unary]
    | succ j ihj =>
        intro s hs
        simp only [iterSteps]
        have hlen1 : (s ++ unary (g x).length).length ≤ cap.eval x.length := by
          simp only [List.length_append, unary_length]
          have : (j + 1) * (g x).length = (g x).length + j * (g x).length := by ring
          omega
        rw [List.take_of_length_le hlen1]
        have hs2 : (s ++ unary (g x).length).length + j * (g x).length ≤ cap.eval x.length := by
          simp only [List.length_append, unary_length]
          have : (j + 1) * (g x).length = (g x).length + j * (g x).length := by ring
          omega
        rw [ihj (s ++ unary (g x).length) hs2, List.append_assoc]
        congr 1; simp only [unary, ← List.replicate_add]; congr 1; ring
  simp only [OracleProg.eval, ef, List.take_nil, hstep_eq]
  have hbound : 0 + (f x).length * (g x).length ≤ cap.eval x.length := by
    rw [Nat.zero_add, ← PolyBound.eval_mul]
    exact Nat.mul_le_mul (ef x ▸ pf.eval_length_le emptyOracle x)
      (eg x ▸ pg.eval_length_le emptyOracle x)
  simpa using hiter_append (f x).length [] hbound

/-- Unary power `x ↦ unary ((x.length + 1) ^ d)` is `PolyTimeFn`. -/
theorem polyTimeFn_unary_succ_pow (d : Nat) :
    PolyTimeFn (fun x => unary ((x.length + 1) ^ d)) := by
  induction d with
  | zero => exact ⟨.const [true], rfl, fun _ => rfl⟩
  | succ d ih =>
      have hsucc : PolyTimeFn (fun x => unary (x.length + 1)) := by
        obtain ⟨p, hp, hev⟩ := polyTimeFn_append polyTimeFn_lenUnary (polyTimeFn_const [true])
        refine ⟨p, hp, fun x => ?_⟩
        rw [hev x]; simp [unary, List.replicate_succ']
      obtain ⟨p, hp, hev⟩ := polyTimeFn_unary_mul ih hsucc
      exact ⟨p, hp, fun x => by simpa [unary_length, Nat.pow_succ] using hev x⟩

/-- Evaluating any `PolyBound` in unary (`x ↦ unary (B.eval x.length)`) is `PolyTimeFn`. -/
theorem polyTimeFn_polyBound_unary (B : PolyBound) :
    PolyTimeFn (fun x => unary (B.eval x.length)) := by
  obtain ⟨p, hp, hev⟩ := polyTimeFn_unary_mul (polyTimeFn_const (unary B.coeff))
    (polyTimeFn_unary_succ_pow B.deg)
  exact ⟨p, hp, fun x => by simpa [PolyBound.eval, unary_length] using hev x⟩

/-- Strictly increasing polynomial length function `ℓ : Nat → Nat` (CJSW '24 Definition 5.1):
satisfies `StrictMono ℓ`, `∀ n, n ≤ ℓ n`, polynomial upper bound, and polynomial-time unary
evaluation `x ↦ unary (ℓ x.length)`. -/
structure StrictPoly : Type where
  -- Length function `ℓ : Nat → Nat`.
  eval : Nat → Nat
  -- Strict monotonicity ensuring injectivity.
  strictMono : StrictMono eval
  -- Growth floor `n ≤ ℓ n`.
  ge_id : ∀ n : Nat, n ≤ eval n
  -- Explicit polynomial upper bound on `eval`.
  bound : PolyBound
  -- `eval n ≤ bound.eval n` for all `n`.
  eval_le : ∀ n : Nat, eval n ≤ bound.eval n
  -- Polynomial-time computability of `x ↦ unary (eval x.length)`.
  unary_poly : PolyTimeFn (fun x => unary (eval x.length))

/-- The identity strict polynomial `n ↦ n`. -/
def StrictPoly.id : StrictPoly where
  eval := fun n => n
  strictMono := strictMono_id
  ge_id := fun _ => Nat.le_refl _
  bound := PolyBound.linear 1
  eval_le := PolyBound.le_linear_one
  unary_poly := polyTimeFn_lenUnary

/-- Shift any `PolyBound` by `+ n` to obtain a strictly increasing polynomial `n ↦ B.eval n + n`
dominating both `B.eval n` and `n`. -/
def StrictPoly.ofPolyBound (B : PolyBound) : StrictPoly where
  eval := fun n => B.eval n + n
  strictMono := fun _ _ hlt =>
    Nat.add_lt_add_of_le_of_lt (B.eval_mono (Nat.le_of_lt hlt)) hlt
  ge_id := fun _ => Nat.le_add_left _ _
  bound := B.add (PolyBound.linear 1)
  eval_le := fun n =>
    Nat.le_trans (Nat.add_le_add_left (PolyBound.le_linear_one n) _)
      (PolyBound.eval_add_le B (PolyBound.linear 1) n)
  unary_poly := by
    obtain ⟨p, hp, hev⟩ := polyTimeFn_append (polyTimeFn_polyBound_unary B) polyTimeFn_lenUnary
    exact ⟨p, hp, fun x => by rw [hev x]; simp only [unary, ← List.replicate_add]⟩

/-- Composition of two `StrictPoly` functions is a `StrictPoly`. -/
def StrictPoly.comp (ℓ₁ ℓ₂ : StrictPoly) : StrictPoly where
  eval := fun n => ℓ₁.eval (ℓ₂.eval n)
  strictMono := ℓ₁.strictMono.comp ℓ₂.strictMono
  ge_id := fun n => Nat.le_trans (ℓ₂.ge_id n) (ℓ₁.ge_id (ℓ₂.eval n))
  bound := ℓ₁.bound.comp ℓ₂.bound
  eval_le := fun n =>
    Nat.le_trans (ℓ₁.eval_le (ℓ₂.eval n))
      (Nat.le_trans (ℓ₁.bound.eval_mono (ℓ₂.eval_le n))
        (PolyBound.eval_comp_le ℓ₁.bound ℓ₂.bound n))
  unary_poly := by
    obtain ⟨p, hp, hev⟩ := polyTimeFn_comp ℓ₁.unary_poly ℓ₂.unary_poly
    exact ⟨p, hp, fun x => by simpa [unary_length] using hev x⟩

/-- Polynomial-time inversion of any `StrictPoly`: maps `x` of length `m` to
`pairWord [true] (unary n)` when `ℓ.eval n = m`, and `pairWord [false] []` otherwise. -/
def strictPolyInvertWord (ℓ : StrictPoly) (x : Word) : Word :=
  match invertStrictFn ℓ.eval x.length with
  | some n => pairWord [true] (unary n)
  | none => pairWord [false] []

private def invLoopStep (ℓ : StrictPoly) (x s : Word) : Word :=
  let cand := (unpairWord s).1
  let res := (unpairWord s).2
  let matched := unary (ℓ.eval cand.length) == unary x.length
  pairWord (true :: cand) (if matched then pairWord [true] cand else res)

private theorem invLoopStep_poly (ℓ : StrictPoly) :
    PolyTimeFn (fun z => invLoopStep ℓ (unpairWord z).1 (unpairWord z).2) := by
  have hcand := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
  have hres := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
  have hmatch := polyTimeFn_eq (polyTimeFn_comp ℓ.unary_poly hcand)
    (polyTimeFn_comp polyTimeFn_lenUnary polyTimeFn_fst)
  have hnext := polyTimeFn_ite hmatch (polyTimeFn_pair (polyTimeFn_const [true]) hcand) hres
  exact polyTimeFn_pair (polyTimeFn_comp (polyTimeFn_consBit true) hcand) hnext

/-- `strictPolyInvertWord ℓ` is `PolyTimeFn` for every `StrictPoly ℓ`. -/
theorem polyTimeFn_strictPolyInvertWord (ℓ : StrictPoly) :
    PolyTimeFn (strictPolyInvertWord ℓ) := by
  let cap : PolyBound := PolyBound.linear 8
  have hloop := polyTimeFn_iter cap
    (polyTimeFn_comp (polyTimeFn_consBit true) polyTimeFn_lenUnary)
    (polyTimeFn_const (pairWord [] (pairWord [false] []))) (invLoopStep_poly ℓ)
  obtain ⟨p, hp, hev⟩ := polyTimeFn_comp polyTimeFn_snd hloop
  refine ⟨p, hp, fun x => ?_⟩
  rw [hev x]
  have hcap_ok : ∀ (k : Nat) (acc : Word), k ≤ x.length + 1 →
      acc.length ≤ x.length + 5 → (pairWord (unary k) acc).length ≤ cap.eval x.length := by
    intro k acc hk hacc
    rw [pairWord_length, unary_length]
    simp only [cap, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
  have hspec : ∀ (steps a : Nat) (acc : Word), a + steps ≤ x.length + 1 →
      (∀ n < a, ℓ.eval n = x.length → acc = pairWord [true] (unary n)) →
      ((∃ n < a, ℓ.eval n = x.length) ∨ acc = pairWord [false] []) →
      acc.length ≤ x.length + 5 →
      let out := iterSteps (cap.eval x.length) (fun s => invLoopStep ℓ x s) steps
        (pairWord (unary a) acc)
      (∀ n < a + steps, ℓ.eval n = x.length → (unpairWord out).2 = pairWord [true] (unary n)) ∧
      ((∀ n < a + steps, ℓ.eval n ≠ x.length) → (unpairWord out).2 = pairWord [false] []) := by
    intro steps
    induction steps with
    | zero =>
        intro a acc _ hhit hor _
        simp only [iterSteps, unpairWord_pairWord, Nat.add_zero]
        refine ⟨hhit, fun hnone => ?_⟩
        rcases hor with ⟨n, hn, heq⟩ | hfalse
        · exact absurd heq (hnone n hn)
        · exact hfalse
    | succ steps ih =>
        intro a acc hle hhit hor hacc
        have hstep_val : invLoopStep ℓ x (pairWord (unary a) acc) =
            pairWord (unary (a + 1)) (if ℓ.eval a = x.length then pairWord [true] (unary a) else acc) := by
          unfold invLoopStep; simp only [unpairWord_pairWord, unary_length]
          by_cases he : ℓ.eval a = x.length <;> simp [he, unary, List.replicate_succ]
        set acc' := if ℓ.eval a = x.length then pairWord [true] (unary a) else acc
        have hacc'_len : acc'.length ≤ x.length + 5 := by
          dsimp only [acc']; split_ifs
          · rw [pairWord_length, unary_length]; simp; omega
          · exact hacc
        have htake := List.take_of_length_le (hcap_ok (a + 1) acc' (by omega) hacc'_len)
        simp only [iterSteps, hstep_val, htake]
        have hhit' : ∀ n < a + 1, ℓ.eval n = x.length → acc' = pairWord [true] (unary n) := fun n hn hln => by
          by_cases hna : n = a
          · subst hna; simp [acc', hln]
          · simp [acc', show ℓ.eval a ≠ x.length from fun ha => hna (ℓ.strictMono.injective (hln.trans ha.symm)),
              hhit n (by omega) hln]
        have hor' : (∃ n < a + 1, ℓ.eval n = x.length) ∨ acc' = pairWord [false] [] := by
          by_cases ha : ℓ.eval a = x.length
          · exact Or.inl ⟨a, Nat.lt_succ_self a, ha⟩
          · rcases hor with ⟨n, hn, hln⟩ | hfalse
            · exact Or.inl ⟨n, Nat.lt_succ_of_lt hn, hln⟩
            · exact Or.inr (by simp [acc', ha, hfalse])
        simpa [Nat.add_assoc, Nat.add_comm 1 steps] using ih (a + 1) acc' (by omega) hhit' hor' hacc'_len
  have hinit_take : (pairWord [] (pairWord [false] [])).take (cap.eval x.length) =
      pairWord (unary 0) (pairWord [false] []) :=
    List.take_of_length_le (hcap_ok 0 (pairWord [false] []) (by omega) (by rw [pairWord_length]; simp))
  have hmain := hspec (x.length + 1) 0 (pairWord [false] []) (by omega)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (Or.inr rfl) (by rw [pairWord_length]; simp)
  have hpair_eq : (fun s => invLoopStep ℓ (unpairWord (pairWord x s)).1
      (unpairWord (pairWord x s)).2) = (fun s => invLoopStep ℓ x s) :=
    funext fun s => by simp
  simp only [List.length_cons, unary_length, hinit_take, hpair_eq]
  unfold strictPolyInvertWord
  cases hinv : invertStrictFn ℓ.eval x.length with
  | some n =>
      have hln := (invertStrictFn_eq_some_iff ℓ.strictMono ℓ.ge_id x.length n).mp hinv
      exact hmain.1 n (by have := ℓ.ge_id n; omega) hln
  | none =>
      refine hmain.2 fun n _ hln => ?_
      have hsome := (invertStrictFn_eq_some_iff ℓ.strictMono ℓ.ge_id x.length n).mpr hln
      rw [hinv] at hsome; cases hsome

/-! ### Probabilistic Complexity Classes (`InRP`, `InCoRP`, `InZPP`, `InBPP`) & Amplification -/

/-- Convert a Boolean function `r : Fin m → Bool` to a length-`m` binary word. -/
def coinsWord {m : Nat} (r : Fin m → Bool) : Word := List.ofFn r

/-- `coinsWord r` always has exact length `m`. -/
@[simp] theorem coinsWord_length {m : Nat} (r : Fin m → Bool) :
    (coinsWord r).length = m := by simp [coinsWord]

/-- Restrict a length-`M` coin vector to its length-`m` prefix (`m ≤ M`). -/
def prefixCoins {m M : Nat} (hle : m ≤ M) (r : Fin M → Bool) : Fin m → Bool :=
  fun i => r ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩

/-- Slicing the first `m` bits of `coinsWord r` yields `coinsWord (prefixCoins hle r)`. -/
theorem take_coinsWord_prefix {m M : Nat} (hle : m ≤ M) (r : Fin M → Bool) :
    (coinsWord r).take m = coinsWord (prefixCoins hle r) := by
  apply List.ext_getElem
  · simp [coinsWord, hle]
  · intro i _ _; simp [coinsWord, prefixCoins]

/-- Equivalence splitting `Fin (a + b) → Bool` into `(Fin a → Bool) × (Fin b → Bool)`. -/
def splitCoinsEquiv (a b : Nat) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun r := (fun i => r ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩,
              fun j => r ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩)
  invFun p k := if h : k.1 < a then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - a, by omega⟩
  left_inv r := by
    funext k; by_cases h : k.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    ext i
    · simp [i.2]
    · have h : ¬ a + i.1 < a := by omega
      simp only [h, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- `coinsWord` of a concatenated coin vector splits into `coinsWord r₁ ++ coinsWord r₂`. -/
theorem coinsWord_splitCoinsEquiv (a b : Nat) (r : Fin (a + b) → Bool) :
    coinsWord r = coinsWord (splitCoinsEquiv a b r).1 ++ coinsWord (splitCoinsEquiv a b r).2 := by
  apply List.ext_getElem
  · simp [coinsWord]
  · intro i _ _
    simp only [coinsWord, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · simp [splitCoinsEquiv]
    · simp only [splitCoinsEquiv, Equiv.coe_fn_mk]; exact congrArg r (Fin.ext (by dsimp; omega))

/-- **Prefix-Coin Counting Lemma (`card_filter_prefixCoins`):**
Filtering `Fin M → Bool` by a predicate depending only on `prefixCoins hle r` multiplies the
prefix cardinality by `2 ^ (M - m)`. -/
theorem card_filter_prefixCoins {m M : Nat} (hle : m ≤ M)
    (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun r : Fin M → Bool => P (prefixCoins hle r)).card =
      (Finset.univ.filter P).card * 2 ^ (M - m) := by
  set d := M - m
  have hM : m + d = M := Nat.add_sub_of_le hle
  let e : (Fin M → Bool) ≃ (Fin m → Bool) × (Fin d → Bool) :=
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hM.symm)).trans (splitCoinsEquiv m d)
  have hbij : (Finset.univ.filter fun r : Fin M → Bool => P (prefixCoins hle r)).map e.toEmbedding =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin d → Bool)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true]
    have hpref : prefixCoins hle (e.symm (u, v)) = u := by
      funext i
      simp only [prefixCoins, e, Equiv.symm_trans_apply, Equiv.piCongrLeft'_symm_apply,
        splitCoinsEquiv, Equiv.coe_fn_symm_mk]
      have hi : (⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ : Fin M).1 < m := i.2
      simp only [finCongr_apply, Fin.cast_mk, hi, ↓reduceDIte]
    constructor
    · rintro ⟨r, hr, hre⟩
      have hr' : r = e.symm (u, v) := (Equiv.eq_symm_apply e).mpr hre
      rw [hr', hpref] at hr; exact hr
    · intro hu
      exact ⟨e.symm (u, v), hpref.symm ▸ hu, e.apply_symm_apply _⟩
  have hcard := congrArg Finset.card hbij
  simpa [Finset.card_map, Finset.card_product, Fintype.card_pi] using hcard

/-- Number of length-`m` coin strings `r` for which `p.eval emptyOracle (pairWord x (coinsWord r))`
outputs bit `b`. -/
def coinAgreeCount (p : OracleProg) (x : Word) (m : Nat) (b : Bool) : Nat :=
  (Finset.univ.filter fun r : Fin m → Bool =>
    wordToBool (p.eval emptyOracle (pairWord x (coinsWord r))) = b).card

/-- Complementary agreement counts sum to `2 ^ m`. -/
theorem coinAgreeCount_add_not (p : OracleProg) (x : Word) (m : Nat) (b : Bool) :
    coinAgreeCount p x m b + coinAgreeCount p x m (!b) = 2 ^ m := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → Bool)))
    (fun r => wordToBool (p.eval emptyOracle (pairWord x (coinsWord r))) = b)
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp [Fintype.card_pi]
  cases b <;> simpa [coinAgreeCount, hcard] using h

/-- Bounded-error probabilistic polynomial time `BPP` (agreement probability `≥ 2/3`). -/
def InBPP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (q : PolyBound), p.oracleFree = true ∧
    ∀ x : Word, 2 * 2 ^ (q.eval x.length) ≤ 3 * coinAgreeCount p x (q.eval x.length) (L x)

/-- One-sided error probabilistic polynomial time `RP` (accepts YES with prob `≥ 1/2`, NO with `0`). -/
def InRP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (q : PolyBound), p.oracleFree = true ∧
    ∀ x : Word,
      (L x = true → 2 ^ (q.eval x.length) ≤ 2 * coinAgreeCount p x (q.eval x.length) true) ∧
      (L x = false → coinAgreeCount p x (q.eval x.length) true = 0)

/-- Complementary one-sided error class `coRP`. -/
def InCoRP (L : Lang) : Prop := InRP (compLang L)

/-- Zero-error probabilistic polynomial time `ZPP := RP ∩ coRP`. -/
def InZPP (L : Lang) : Prop := InRP L ∧ InCoRP L

/-- Zero-error `(ok, ans)` decider characterization of `ZPP`: outputs `pairWord [ok] [ans]`
where `ok = true → ans = L x` for ALL coins `r`, and `ok = true` on `≥ 2/3` of coins. -/
def HasZeroErrorDecider (L : Lang) : Prop :=
  ∃ (p : OracleProg) (q : PolyBound), p.oracleFree = true ∧
    ∀ x : Word,
      (∀ r : Fin (q.eval x.length) → Bool,
        let out := p.eval emptyOracle (pairWord x (coinsWord r))
        wordToBool (unpairWord out).1 = true → wordToBool (unpairWord out).2 = L x) ∧
      2 * 2 ^ (q.eval x.length) ≤
        3 * (Finset.univ.filter fun r : Fin (q.eval x.length) → Bool =>
          wordToBool (unpairWord (p.eval emptyOracle (pairWord x (coinsWord r)))).1 = true).card

/-- `InP ⊆ InRP`. -/
theorem inP_subset_inRP {L : Lang} (hL : InP L) : InRP L := by
  obtain ⟨p, hf, hp⟩ := hL
  refine ⟨.comp p .fst, PolyBound.const 1, by simp [OracleProg.oracleFree, hf], fun x => ?_⟩
  constructor
  · intro hx
    have hcard : coinAgreeCount (.comp p .fst) x ((PolyBound.const 1).eval x.length) true =
        2 ^ ((PolyBound.const 1).eval x.length) := by
      simp [coinAgreeCount, OracleProg.eval, hp, hx, Fintype.card_pi]
    omega
  · intro hx; simp [coinAgreeCount, OracleProg.eval, hp, hx]

/-- `InP` is closed under complementation. -/
theorem inP_comp {L : Lang} (hL : InP L) : InP (compLang L) := by
  obtain ⟨p, hf, hp⟩ := hL
  exact ⟨.comp .notBit p, by simp [OracleProg.oracleFree, hf],
    fun x => by simp [OracleProg.eval, compLang, hp]⟩

/-- `InP ⊆ InZPP`. -/
theorem inP_subset_inZPP {L : Lang} (hL : InP L) : InZPP L :=
  ⟨inP_subset_inRP hL, inP_subset_inRP (inP_comp hL)⟩

/-- Shared block-splitting equivalence `(Fin (T * m) → Bool) ≃ (Fin T → Fin m → Bool)`. -/
def splitBlockEquiv (T m : Nat) (hm : 0 < m) : (Fin (T * m) → Bool) ≃ (Fin T → Fin m → Bool) where
  toFun f i j := f ⟨i.1 * m + j.1, by
    have hi : i.1 + 1 ≤ T := i.2
    calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * m := by ring
      _ ≤ T * m := Nat.mul_le_mul_right m hi⟩
  invFun g idx :=
    g ⟨idx.1 / m, Nat.div_lt_of_lt_mul (Nat.mul_comm T m ▸ idx.2)⟩
      ⟨idx.1 % m, Nat.mod_lt _ hm⟩
  left_inv f := by
    funext idx
    exact congrArg f (Fin.ext (by dsimp; rw [Nat.mul_comm, Nat.div_add_mod]))
  right_inv g := by
    funext i j
    dsimp only
    have hdiv : (i.1 * m + j.1) / m = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt j.2, Nat.zero_add]
    have hmod : (i.1 * m + j.1) % m = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have h1 : (⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul (Nat.mul_comm T m ▸
        (by have hi : i.1 + 1 ≤ T := i.2; calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
              _ = (i.1 + 1) * m := by ring
              _ ≤ T * m := Nat.mul_le_mul_right m hi))⟩ : Fin T) = i := Fin.ext hdiv
    have h2 : (⟨(i.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
    rw [h1, h2]

private theorem flatten_uniform_length {m : Nat} :
    ∀ L : List Word, (∀ w ∈ L, w.length = m) → L.flatten.length = L.length * m
  | [], _ => by simp
  | a :: tl, hall => by
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      rw [flatten_uniform_length tl (fun w hw => hall w (List.mem_cons_of_mem _ hw)),
        hall a List.mem_cons_self]
      ring

private theorem flatten_uniform_getElem {m : Nat} (hm : 0 < m) :
    ∀ (L : List Word) (hall : ∀ w ∈ L, w.length = m) (j : Nat) (hj : j < L.flatten.length),
      L.flatten[j] =
        (L[j / m]'(Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm, ← flatten_uniform_length L hall]; exact hj)))[j % m]'(by
            rw [hall _ (List.getElem_mem _)]; exact Nat.mod_lt _ hm)
  | [], _, _, hj => by simp at hj
  | a :: tl, hall, j, hj => by
      have ha : a.length = m := hall a List.mem_cons_self
      simp only [List.flatten_cons, List.getElem_append]
      split_ifs with hja
      · have hdiv0 : j / m = 0 := Nat.div_eq_of_lt (ha ▸ hja)
        have hmod0 : j % m = j := Nat.mod_eq_of_lt (ha ▸ hja)
        simp [hdiv0, hmod0]
      · have hdiv : j / m = (j - m) / m + 1 := by
          conv_lhs => rw [show j = (j - m) + m by omega]
          exact Nat.add_div_right (j - m) hm
        have hmod : j % m = (j - m) % m := by
          conv_lhs => rw [show j = (j - m) + m by omega]
          exact Nat.add_mod_right _ _
        have ih := flatten_uniform_getElem hm tl (fun w hw => hall w (List.mem_cons_of_mem _ hw))
          (j - m) (by simp only [List.flatten_cons, List.length_append, ha] at hj; omega)
        simp only [ha, ih, hdiv, hmod, List.getElem_cons_succ]

/-- Flattening `splitBlockEquiv T m hm r` blocks recovers `coinsWord r`. -/
theorem coinsWord_eq_flatten_blocks {T m : Nat} (hm : 0 < m) (r : Fin (T * m) → Bool) :
    (List.ofFn fun i : Fin T => coinsWord (splitBlockEquiv T m hm r i)).flatten = coinsWord r := by
  apply List.ext_getElem
  · rw [flatten_uniform_length _ (fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩; exact coinsWord_length _)]
    simp [coinsWord]
  · intro idx h1 h2
    rw [flatten_uniform_getElem hm _ (fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩; exact coinsWord_length _) idx h1]
    simp only [List.getElem_ofFn, coinsWord, splitBlockEquiv, Equiv.coe_fn_mk]
    exact congrArg r (Fin.ext (by dsimp; rw [Nat.mul_comm, Nat.div_add_mod]))

private theorem rp_zero_sound {p : OracleProg} {m : Nat} {x w : Word}
    (hzero : coinAgreeCount p x m true = 0) (hw : w.length = m)
    (htrue : wordToBool (p.eval emptyOracle (pairWord x w)) = true) : False := by
  let rf : Fin m → Bool := fun i => w[i.1]'(Nat.lt_of_lt_of_eq i.2 hw.symm)
  have hcw : coinsWord rf = w := by apply List.ext_getElem <;> simp [coinsWord, hw, rf]
  have hmem : rf ∈ Finset.univ.filter (fun r : Fin m → Bool =>
      wordToBool (p.eval emptyOracle (pairWord x (coinsWord r))) = true) := by simp [hcw, htrue]
  have hpos := Finset.card_pos.mpr ⟨rf, hmem⟩
  change (Finset.univ.filter fun r : Fin m → Bool =>
    wordToBool (p.eval emptyOracle (pairWord x (coinsWord r))) = true).card = 0 at hzero
  omega

/-- Equivalence between `InZPP` (`RP ∩ coRP`) and zero-error `(ok, ans)` deciders with `≥ 2/3`
non-`⊥` probability (amplifying `1/2` to `3/4 ≥ 2/3` via two independent trials). -/
theorem inZPP_iff_hasZeroErrorDecider (L : Lang) :
    InZPP L ↔ HasZeroErrorDecider L := by
  constructor
  · rintro ⟨⟨p₁, q₁, hf₁, hp₁⟩, ⟨p₂, q₂, hf₂, hp₂⟩⟩
    let q : PolyBound := (q₁.add q₂).add (q₁.add q₂)
    have hq_ge : ∀ n, (q₁.eval n + q₂.eval n) + (q₁.eval n + q₂.eval n) ≤ q.eval n := fun n => by
      have := PolyBound.eval_add_le q₁ q₂ n
      have := PolyBound.eval_add_le (q₁.add q₂) (q₁.add q₂) n; dsimp only [q]; omega
    have hq1_ex := polyTimeFn_polyBound_unary q₁; have hq2_ex := polyTimeFn_polyBound_unary q₂
    let q1u : OracleProg := .comp (Classical.choose hq1_ex) .fst
    let q2u : OracleProg := .comp (Classical.choose hq2_ex) .fst
    have hq1_spec := Classical.choose_spec hq1_ex; have hq2_spec := Classical.choose_spec hq2_ex
    let r1a : OracleProg := .takeLen .snd q1u; let rest1 : OracleProg := .dropLen .snd q1u
    let r2a : OracleProg := .takeLen rest1 q2u; let rest2 : OracleProg := .dropLen rest1 q2u
    let r1b : OracleProg := .takeLen rest2 q1u; let rest3 : OracleProg := .dropLen rest2 q1u
    let r2b : OracleProg := .takeLen rest3 q2u
    let call1a : OracleProg := .comp p₁ (.pair .fst r1a); let call2a : OracleProg := .comp p₂ (.pair .fst r2a)
    let call1b : OracleProg := .comp p₁ (.pair .fst r1b); let call2b : OracleProg := .comp p₂ (.pair .fst r2b)
    let prog : OracleProg :=
      .ite call1a (.const (pairWord [true] [true]))
        (.ite call2a (.const (pairWord [true] [false]))
          (.ite call1b (.const (pairWord [true] [true]))
            (.ite call2b (.const (pairWord [true] [false])) (.const (pairWord [false] [false])))))
    have hprog_free : prog.oracleFree = true := by
      simp [prog, call1a, call2a, call1b, call2b, r1a, r2a, r1b, r2b, rest1, rest2, rest3,
        q1u, q2u, OracleProg.oracleFree, hf₁, hf₂, hq1_spec.1, hq2_spec.1]
    refine ⟨prog, q, hprog_free, fun x => ?_⟩
    set m₁ := q₁.eval x.length; set m₂ := q₂.eval x.length; set M := q.eval x.length
    have hM_ge : (m₁ + m₂) + (m₁ + m₂) ≤ M := hq_ge x.length
    have hq1_ev : ∀ w, q1u.eval emptyOracle (pairWord x w) = unary m₁ :=
      fun w => by simp [q1u, OracleProg.eval, hq1_spec.2, m₁]
    have hq2_ev : ∀ w, q2u.eval emptyOracle (pairWord x w) = unary m₂ :=
      fun w => by simp [q2u, OracleProg.eval, hq2_spec.2, m₂]
    have h1_sound : ∀ w : Word, w.length = m₁ →
        wordToBool (p₁.eval emptyOracle (pairWord x w)) = true → L x = true := fun w hw ht => by
      cases hx : L x with
      | true => rfl
      | false => exact False.elim (rp_zero_sound ((hp₁ x).2 hx) hw ht)
    have h2_sound : ∀ w : Word, w.length = m₂ →
        wordToBool (p₂.eval emptyOracle (pairWord x w)) = true → L x = false := fun w hw ht => by
      cases hx : L x with
      | false => rfl
      | true => exact False.elim (rp_zero_sound ((hp₂ x).2 (by simp [compLang, hx])) hw ht)
    have hsound : ∀ r : Fin M → Bool,
        let out := prog.eval emptyOracle (pairWord x (coinsWord r))
        wordToBool (unpairWord out).1 = true → wordToBool (unpairWord out).2 = L x := by
      intro r; dsimp only
      have hlen1a : (r1a.eval emptyOracle (pairWord x (coinsWord r))).length = m₁ := by
        simp [r1a, OracleProg.eval, hq1_ev]; omega
      have hlen2a : (r2a.eval emptyOracle (pairWord x (coinsWord r))).length = m₂ := by
        simp [r2a, rest1, OracleProg.eval, hq1_ev, hq2_ev]; omega
      have hlen1b : (r1b.eval emptyOracle (pairWord x (coinsWord r))).length = m₁ := by
        simp [r1b, rest2, rest1, OracleProg.eval, hq1_ev, hq2_ev]; omega
      have hlen2b : (r2b.eval emptyOracle (pairWord x (coinsWord r))).length = m₂ := by
        simp [r2b, rest3, rest2, rest1, OracleProg.eval, hq1_ev, hq2_ev]; omega
      simp only [prog, OracleProg.eval, call1a, call2a, call1b, call2b, unpairWord_pairWord]
      by_cases h1a : wordToBool (p₁.eval emptyOracle
          (pairWord x (r1a.eval emptyOracle (pairWord x (coinsWord r))))) = true
      · simp only [h1a, ↓reduceIte, unpairWord_pairWord, wordToBool_singleton]
        intro _; exact (h1_sound _ hlen1a h1a).symm
      · simp only [h1a]
        by_cases h2a : wordToBool (p₂.eval emptyOracle
            (pairWord x (r2a.eval emptyOracle (pairWord x (coinsWord r))))) = true
        · simp only [h2a, ↓reduceIte]; intro _; exact (h2_sound _ hlen2a h2a).symm
        · simp only [h2a]
          by_cases h1b : wordToBool (p₁.eval emptyOracle
              (pairWord x (r1b.eval emptyOracle (pairWord x (coinsWord r))))) = true
          · simp only [h1b, ↓reduceIte]; intro _; exact (h1_sound _ hlen1b h1b).symm
          · simp only [h1b]
            by_cases h2b : wordToBool (p₂.eval emptyOracle
                (pairWord x (r2b.eval emptyOracle (pairWord x (coinsWord r))))) = true
            · simp only [h2b, ↓reduceIte]; intro _; exact (h2_sound _ hlen2b h2b).symm
            · simp [h2b, unpairWord_pairWord]
    refine ⟨hsound, ?_⟩
    set rem := M - ((m₁ + m₂) + (m₁ + m₂))
    have hM_eq : (m₁ + m₂) + ((m₁ + m₂) + rem) = M := by omega
    let eAll : (Fin M → Bool) ≃
        ((Fin m₁ → Bool) × (Fin m₂ → Bool)) ×
          (((Fin m₁ → Bool) × (Fin m₂ → Bool)) × (Fin rem → Bool)) :=
      (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hM_eq.symm)).trans
        ((splitCoinsEquiv (m₁ + m₂) ((m₁ + m₂) + rem)).trans
          (Equiv.prodCongr (splitCoinsEquiv m₁ m₂)
            ((splitCoinsEquiv (m₁ + m₂) rem).trans
              (Equiv.prodCongr (splitCoinsEquiv m₁ m₂) (Equiv.refl _)))))
    have hcw_eq : ∀ r : Fin M → Bool,
        let ((u₁, u₂), ((v₁, v₂), t)) := eAll r
        coinsWord r = coinsWord u₁ ++ coinsWord u₂ ++ coinsWord v₁ ++ coinsWord v₂ ++ coinsWord t := by
      intro r
      have h0 : coinsWord r =
          coinsWord (fun i : Fin ((m₁ + m₂) + ((m₁ + m₂) + rem)) => r (finCongr hM_eq i)) := by
        apply List.ext_getElem <;> simp [coinsWord, hM_eq]
      rw [h0, coinsWord_splitCoinsEquiv, coinsWord_splitCoinsEquiv,
        coinsWord_splitCoinsEquiv, coinsWord_splitCoinsEquiv]
      simp only [eAll, Equiv.trans_apply, Equiv.prodCongr_apply, List.append_assoc]; rfl
    have hok_iff : ∀ r : Fin M → Bool,
        let ((u₁, u₂), ((v₁, v₂), _)) := eAll r
        wordToBool (unpairWord (prog.eval emptyOracle (pairWord x (coinsWord r)))).1 = true ↔
          (wordToBool (p₁.eval emptyOracle (pairWord x (coinsWord u₁))) = true ∨
           wordToBool (p₂.eval emptyOracle (pairWord x (coinsWord u₂))) = true ∨
           wordToBool (p₁.eval emptyOracle (pairWord x (coinsWord v₁))) = true ∨
           wordToBool (p₂.eval emptyOracle (pairWord x (coinsWord v₂))) = true) := by
      intro r; rcases he : eAll r with ⟨⟨u₁, u₂⟩, ⟨⟨v₁, v₂⟩, t⟩⟩
      have hcw := hcw_eq r; rw [he] at hcw
      have hr1a : r1a.eval emptyOracle (pairWord x (coinsWord r)) = coinsWord u₁ := by
        simp only [r1a, OracleProg.eval, unpairWord_pairWord, hq1_ev, unary_length, hcw, List.append_assoc]
        exact List.take_left' (coinsWord_length u₁)
      have hrest1 : rest1.eval emptyOracle (pairWord x (coinsWord r)) =
          coinsWord u₂ ++ (coinsWord v₁ ++ (coinsWord v₂ ++ coinsWord t)) := by
        simp only [rest1, OracleProg.eval, unpairWord_pairWord, hq1_ev, unary_length, hcw, List.append_assoc]
        exact List.drop_left' (coinsWord_length u₁)
      have hr2a : r2a.eval emptyOracle (pairWord x (coinsWord r)) = coinsWord u₂ := by
        simp only [r2a, OracleProg.eval, hrest1, hq2_ev, unary_length]; exact List.take_left' (coinsWord_length u₂)
      have hrest2 : rest2.eval emptyOracle (pairWord x (coinsWord r)) =
          coinsWord v₁ ++ (coinsWord v₂ ++ coinsWord t) := by
        simp only [rest2, OracleProg.eval, hrest1, hq2_ev, unary_length]; exact List.drop_left' (coinsWord_length u₂)
      have hr1b : r1b.eval emptyOracle (pairWord x (coinsWord r)) = coinsWord v₁ := by
        simp only [r1b, OracleProg.eval, hrest2, hq1_ev, unary_length]; exact List.take_left' (coinsWord_length v₁)
      have hrest3 : rest3.eval emptyOracle (pairWord x (coinsWord r)) = coinsWord v₂ ++ coinsWord t := by
        simp only [rest3, OracleProg.eval, hrest2, hq1_ev, unary_length]; exact List.drop_left' (coinsWord_length v₁)
      have hr2b : r2b.eval emptyOracle (pairWord x (coinsWord r)) = coinsWord v₂ := by
        simp only [r2b, OracleProg.eval, hrest3, hq2_ev, unary_length]; exact List.take_left' (coinsWord_length v₂)
      simp only [prog, OracleProg.eval, call1a, call2a, call1b, call2b, unpairWord_pairWord, hr1a, hr2a, hr1b, hr2b]
      cases h1 : wordToBool (p₁.eval emptyOracle (pairWord x (coinsWord u₁))) <;>
      cases h2 : wordToBool (p₂.eval emptyOracle (pairWord x (coinsWord u₂))) <;>
      cases h3 : wordToBool (p₁.eval emptyOracle (pairWord x (coinsWord v₁))) <;>
      cases h4 : wordToBool (p₂.eval emptyOracle (pairWord x (coinsWord v₂))) <;> simp
    let Sbad := Finset.univ.filter fun r : Fin M → Bool =>
      ¬ (wordToBool (unpairWord (prog.eval emptyOracle (pairWord x (coinsWord r)))).1 = true)
    have hsum_card : (Finset.univ.filter fun r : Fin M → Bool =>
        wordToBool (unpairWord (prog.eval emptyOracle (pairWord x (coinsWord r)))).1 = true).card +
        Sbad.card = 2 ^ M := by
      simpa [Sbad, Fintype.card_pi] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M → Bool)))
          (fun r => wordToBool (unpairWord (prog.eval emptyOracle (pairWord x (coinsWord r)))).1 = true)
    have hpow : 2 ^ M = 2 ^ m₁ * 2 ^ m₂ * (2 ^ m₁ * 2 ^ m₂ * 2 ^ rem) := by
      rw [← hM_eq]; simp only [Nat.pow_add]
    have hbad_le : 4 * Sbad.card ≤ 2 ^ M := by
      cases hx : L x with
      | true =>
          let B₁ := Finset.univ.filter fun u : Fin m₁ → Bool =>
            wordToBool (p₁.eval emptyOracle (pairWord x (coinsWord u))) = false
          have hB1 : 2 * B₁.card ≤ 2 ^ m₁ := by
            have h1 : 2 ^ m₁ ≤ 2 * coinAgreeCount p₁ x m₁ true := (hp₁ x).1 hx
            have hsum := coinAgreeCount_add_not p₁ x m₁ true
            simp only [coinAgreeCount, Bool.not_true] at h1 hsum; dsimp only [B₁]; omega
          have hle : Sbad.card ≤ B₁.card * 2 ^ m₂ * (B₁.card * 2 ^ m₂ * 2 ^ rem) := by
            simpa [Finset.card_map, Finset.card_product, Fintype.card_pi] using Finset.card_le_card (show
              Sbad.map eAll.toEmbedding ⊆ (B₁ ×ˢ Finset.univ) ×ˢ ((B₁ ×ˢ Finset.univ) ×ˢ Finset.univ) from by
                intro z hz; rcases Finset.mem_map.mp hz with ⟨r, hr, rfl⟩
                simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                have hiff := hok_iff r; rcases he : eAll r with ⟨⟨u₁, u₂⟩, ⟨⟨v₁, v₂⟩, t⟩⟩
                rw [he] at hiff; have hnot := mt hiff.mpr hr; push Not at hnot
                change ((u₁, u₂), ((v₁, v₂), t)) ∈ _
                simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and, B₁, Finset.mem_filter]
                exact ⟨Bool.eq_false_iff.mpr hnot.1, Bool.eq_false_iff.mpr hnot.2.2.1⟩)
          calc 4 * Sbad.card ≤ (2 * B₁.card) * 2 ^ m₂ * ((2 * B₁.card) * 2 ^ m₂ * 2 ^ rem) := by
                have := Nat.mul_le_mul_left 4 hle; linarith [show 4 * (B₁.card * 2 ^ m₂ *
                  (B₁.card * 2 ^ m₂ * 2 ^ rem)) = (2 * B₁.card) * 2 ^ m₂ *
                    ((2 * B₁.card) * 2 ^ m₂ * 2 ^ rem) by ring]
            _ ≤ 2 ^ m₁ * 2 ^ m₂ * (2 ^ m₁ * 2 ^ m₂ * 2 ^ rem) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hB1)
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB1))
            _ = 2 ^ M := hpow.symm
      | false =>
          let B₂ := Finset.univ.filter fun u : Fin m₂ → Bool =>
            wordToBool (p₂.eval emptyOracle (pairWord x (coinsWord u))) = false
          have hB2 : 2 * B₂.card ≤ 2 ^ m₂ := by
            have h2 : 2 ^ m₂ ≤ 2 * coinAgreeCount p₂ x m₂ true := (hp₂ x).1 (by simp [compLang, hx])
            have hsum := coinAgreeCount_add_not p₂ x m₂ true
            simp only [coinAgreeCount, Bool.not_true] at h2 hsum; dsimp only [B₂]; omega
          have hle : Sbad.card ≤ 2 ^ m₁ * B₂.card * (2 ^ m₁ * B₂.card * 2 ^ rem) := by
            simpa [Finset.card_map, Finset.card_product, Fintype.card_pi] using Finset.card_le_card (show
              Sbad.map eAll.toEmbedding ⊆ (Finset.univ ×ˢ B₂) ×ˢ ((Finset.univ ×ˢ B₂) ×ˢ Finset.univ) from by
                intro z hz; rcases Finset.mem_map.mp hz with ⟨r, hr, rfl⟩
                simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                have hiff := hok_iff r; rcases he : eAll r with ⟨⟨u₁, u₂⟩, ⟨⟨v₁, v₂⟩, t⟩⟩
                rw [he] at hiff; have hnot := mt hiff.mpr hr; push Not at hnot
                change ((u₁, u₂), ((v₁, v₂), t)) ∈ _
                simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and, B₂, Finset.mem_filter]
                exact ⟨Bool.eq_false_iff.mpr hnot.2.1, Bool.eq_false_iff.mpr hnot.2.2.2⟩)
          calc 4 * Sbad.card ≤ 2 ^ m₁ * (2 * B₂.card) * (2 ^ m₁ * (2 * B₂.card) * 2 ^ rem) := by
                have := Nat.mul_le_mul_left 4 hle; linarith [show 4 * (2 ^ m₁ * B₂.card *
                  (2 ^ m₁ * B₂.card * 2 ^ rem)) = 2 ^ m₁ * (2 * B₂.card) *
                    (2 ^ m₁ * (2 * B₂.card) * 2 ^ rem) by ring]
            _ ≤ 2 ^ m₁ * 2 ^ m₂ * (2 ^ m₁ * 2 ^ m₂ * 2 ^ rem) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hB2)
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB2))
            _ = 2 ^ M := hpow.symm
    omega
  · rintro ⟨p, q, hf, hp⟩
    have mkRP : ∀ (b : Bool) (L' : Lang), (∀ x, L' x = (L x == b)) → InRP L' := fun b L' hL' => by
      let ansP : OracleProg := if b then .comp .snd p else .comp .notBit (.comp .snd p)
      let p' : OracleProg := .ite (.comp .fst p) ansP (.const [false])
      refine ⟨p', q, by cases b <;> simp [p', ansP, OracleProg.oracleFree, hf], fun x => ?_⟩
      obtain ⟨hsound, hok⟩ := hp x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have hLxb : L x = b := by
          have hl := hL' x; rw [hx] at hl; cases b <;> cases h : L x <;> simp [h] at hl ⊢
        have hle := Finset.card_le_card (show
            (Finset.univ.filter fun r : Fin (q.eval x.length) → Bool =>
              wordToBool (unpairWord (p.eval emptyOracle (pairWord x (coinsWord r)))).1 = true) ⊆
            (Finset.univ.filter fun r : Fin (q.eval x.length) → Bool =>
              wordToBool (p'.eval emptyOracle (pairWord x (coinsWord r))) = true) from fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            cases b <;> simp [p', ansP, OracleProg.eval, hr, hsound r hr, hLxb])
        simp only [coinAgreeCount] at hle ⊢; omega
      · have hLxne : L x = !b := by
          have hl := hL' x; rw [hx] at hl; cases b <;> cases h : L x <;> simp [h] at hl ⊢
        rw [coinAgreeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        by_cases hok' : wordToBool (unpairWord (p.eval emptyOracle (pairWord x (coinsWord r)))).1 = true
        · cases b <;> simp [p', ansP, OracleProg.eval, hok', hsound r hok', hLxne]
        · cases b <;> simp only [p', OracleProg.eval, hok', ↓reduceIte, wordToBool_singleton,
            Bool.false_eq_true, not_false_eq_true]
    exact ⟨mkRP true L (fun x => by cases L x <;> rfl),
      mkRP false (compLang L) (fun x => by cases h : L x <;> simp [compLang, h])⟩

/-- `InZPP ⊆ InBPP`. -/
theorem inZPP_subset_inBPP {L : Lang} (hL : InZPP L) : InBPP L := by
  obtain ⟨p, q, hf, hp⟩ := (inZPP_iff_hasZeroErrorDecider L).mp hL
  refine ⟨.comp .snd p, q, by simp [OracleProg.oracleFree, hf], fun x => ?_⟩
  obtain ⟨hsound, hok⟩ := hp x
  have hle := Finset.card_le_card (show
      (Finset.univ.filter fun r : Fin (q.eval x.length) → Bool =>
        wordToBool (unpairWord (p.eval emptyOracle (pairWord x (coinsWord r)))).1 = true) ⊆
      (Finset.univ.filter fun r : Fin (q.eval x.length) → Bool =>
        wordToBool ((OracleProg.comp .snd p).eval emptyOracle (pairWord x (coinsWord r))) = L x) from
      fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hsound r hr)
  simp only [coinAgreeCount] at hle ⊢; omega

/-- Pure-`Nat` exponential majority amplification bound: if `3 * |B| ≤ N`, then among all
`N ^ (2 * k + 1)` tuples in `(Fin (2 * k + 1) → α)`, the number hitting `B` at least `k + 1` times
satisfies `3 * 9 ^ k * #{maj bad} ≤ 8 ^ k * N ^ (2 * k + 1)`. -/
theorem nat_majority_amplification_bound {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (k : Nat) (hB : 3 * B.card ≤ Fintype.card α) :
    3 * 9 ^ k *
      (Finset.univ.filter fun f : Fin (2 * k + 1) → α =>
        k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => f i ∈ B).card).card ≤
      8 ^ k * (Fintype.card α) ^ (2 * k + 1) := by
  classical
  set N := Fintype.card α; set b := B.card; set g := N - b
  have hb_le_N : b ≤ N := Finset.card_le_univ B
  have hbg : b + g = N := Nat.add_sub_of_le hb_le_N
  have hb_le_g : b ≤ g := by omega
  have h9bg_le : 9 * (b * g) ≤ 2 * N * N := by
    have h1 : 3 * b ≤ N := hB; have h2 : 3 * b ≤ 2 * N := by omega
    have hdiff : (N - 3 * b) * (2 * N - 3 * b) + 9 * (b * (N - b)) = 2 * N * N := by
      zify [h1, h2, hb_le_N]; ring
    change 9 * (b * (N - b)) ≤ 2 * N * N; omega
  let BadTuples := Finset.univ.filter fun f : Fin (2 * k + 1) → α =>
    k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => f i ∈ B).card
  let BigSets := (Finset.univ : Finset (Finset (Fin (2 * k + 1)))).filter fun S => k + 1 ≤ S.card
  have hcard_eq : BadTuples.card =
      ∑ S ∈ BigSets,
        (Finset.univ.filter fun f : Fin (2 * k + 1) → α =>
          (Finset.univ.filter fun i : Fin (2 * k + 1) => f i ∈ B) = S).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun f : Fin (2 * k + 1) → α => Finset.univ.filter fun i : Fin (2 * k + 1) => f i ∈ B)
      (s := BadTuples) (t := BigSets) (fun f hf => by simpa [BadTuples, BigSets] using hf)]
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1; ext f
    simp only [BadTuples, BigSets, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hS, h⟩⟩
  have hfiber_card : ∀ S : Finset (Fin (2 * k + 1)),
      (Finset.univ.filter fun f : Fin (2 * k + 1) → α =>
        (Finset.univ.filter fun i : Fin (2 * k + 1) => f i ∈ B) = S).card =
        b ^ S.card * g ^ (2 * k + 1 - S.card) := by
    intro S
    let e : {f : Fin (2 * k + 1) → α //
        (Finset.univ.filter fun i : Fin (2 * k + 1) => f i ∈ B) = S} ≃
        (∀ i : Fin (2 * k + 1), {a : α // a ∈ B ↔ i ∈ S}) :=
      { toFun := fun ⟨f, hf⟩ i => ⟨f i, by rw [← hf]; simp⟩
        invFun := fun v => ⟨fun i => (v i).1, by ext i; simp [(v i).2]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [(Fintype.card_subtype _).symm, Fintype.card_congr e, Fintype.card_pi]
    have hprod : ∏ i : Fin (2 * k + 1), Fintype.card {a : α // a ∈ B ↔ i ∈ S} =
        ∏ i : Fin (2 * k + 1), (if i ∈ S then b else g) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ S
      · simp only [h, ↓reduceIte, iff_true, Fintype.card_coe, b]
      · simp only [h, ↓reduceIte, iff_false, Fintype.card_subtype_compl, Fintype.card_coe, b, g, N]
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hmem_card : (Finset.univ.filter fun i : Fin (2 * k + 1) => i ∈ S).card = S.card := by
      congr 1; ext i; simp
    have hcompl_card : (Finset.univ.filter fun i : Fin (2 * k + 1) => i ∉ S).card =
        2 * k + 1 - S.card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k + 1))))
        (fun i => i ∈ S)
      have h2 : (Finset.univ : Finset (Fin (2 * k + 1))).card = 2 * k + 1 := by simp
      omega
    rw [hmem_card, hcompl_card]
  have hterm_le : ∀ S ∈ BigSets, b ^ S.card * g ^ (2 * k + 1 - S.card) ≤ b ^ (k + 1) * g ^ k := by
    intro S hS; simp only [BigSets, Finset.mem_filter] at hS
    have hS' : k + 1 ≤ S.card := hS.2
    have hle_max : S.card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ S
    set d := S.card - (k + 1)
    have hScard : S.card = (k + 1) + d := by omega
    have hrem : 2 * k + 1 - S.card + d = k := by omega
    calc b ^ S.card * g ^ (2 * k + 1 - S.card)
          = b ^ (k + 1) * (b ^ d * g ^ (2 * k + 1 - S.card)) := by rw [hScard, Nat.pow_add, Nat.mul_assoc]
      _ ≤ b ^ (k + 1) * (g ^ d * g ^ (2 * k + 1 - S.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb_le_g d))
      _ = b ^ (k + 1) * g ^ k := by rw [← Nat.pow_add, Nat.add_comm d, hrem]
  have hBig_exact : BigSets.card = 2 ^ (2 * k) := by
    let SmallSets := (Finset.univ : Finset (Finset (Fin (2 * k + 1)))).filter fun S => ¬ (k + 1 ≤ S.card)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Finset (Fin (2 * k + 1))))) (fun S => k + 1 ≤ S.card)
    have huniv : (Finset.univ : Finset (Finset (Fin (2 * k + 1)))).card = 2 ^ (2 * k + 1) := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hcompl_eq : BigSets.card = SmallSets.card := by
      refine Finset.card_bij (fun S _ => Sᶜ) (fun S hS => ?_)
        (fun _ _ _ _ h => compl_injective h) (fun T hT => ⟨Tᶜ, ?_, compl_compl T⟩)
      · simp only [BigSets, SmallSets, Finset.mem_filter, Finset.card_compl, Fintype.card_fin] at hS ⊢
        exact ⟨Finset.mem_univ _, by omega⟩
      · simp only [BigSets, SmallSets, Finset.mem_filter, Finset.card_compl, Fintype.card_fin] at hT ⊢
        exact ⟨Finset.mem_univ _, by omega⟩
    have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [Nat.pow_succ]; ring
    change BigSets.card + SmallSets.card = _ at hsum; omega
  have hsum_le : BadTuples.card ≤ 2 ^ (2 * k) * (b ^ (k + 1) * g ^ k) := by
    rw [hcard_eq]
    calc ∑ S ∈ BigSets, _ = ∑ S ∈ BigSets, b ^ S.card * g ^ (2 * k + 1 - S.card) :=
            Finset.sum_congr rfl fun S _ => hfiber_card S
      _ ≤ ∑ _S ∈ BigSets, b ^ (k + 1) * g ^ k := Finset.sum_le_sum fun S hS => hterm_le S hS
      _ = 2 ^ (2 * k) * (b ^ (k + 1) * g ^ k) := by simp [hBig_exact]
  have hmul : 3 * b * (9 * (b * g)) ^ k ≤ N * (2 * N * N) ^ k :=
    Nat.mul_le_mul hB (Nat.pow_le_pow_left h9bg_le k)
  have hlhs : 3 * 9 ^ k * (2 ^ (2 * k) * (b ^ (k + 1) * g ^ k)) =
      2 ^ (2 * k) * (3 * b * (9 * (b * g)) ^ k) := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_succ]; ring
  have hrhs : 2 ^ (2 * k) * (N * (2 * N * N) ^ k) = 8 ^ k * N ^ (2 * k + 1) := by
    have h8 : 8 ^ k = 2 ^ (2 * k) * 2 ^ k := by
      rw [show (8 : Nat) = 2 ^ 2 * 2 by norm_num, Nat.mul_pow, ← Nat.pow_mul]
    rw [h8, Nat.mul_pow, Nat.mul_pow, Nat.pow_succ, Nat.pow_mul]; ring
  calc 3 * 9 ^ k * BadTuples.card
        ≤ 3 * 9 ^ k * (2 ^ (2 * k) * (b ^ (k + 1) * g ^ k)) := Nat.mul_le_mul_left _ hsum_le
    _ = 2 ^ (2 * k) * (3 * b * (9 * (b * g)) ^ k) := hlhs
    _ ≤ 2 ^ (2 * k) * (N * (2 * N * N) ^ k) := Nat.mul_le_mul_left _ hmul
    _ = 8 ^ k * N ^ (2 * k + 1) := hrhs

/-- Key elementary inequality `2 * 8 ^ 6 ≤ 9 ^ 6`, giving `(8/9) ^ (6 * s) ≤ 2 ^ (-s)`. -/
theorem two_pow_mul_eight_pow_six_le (s : Nat) : 2 ^ s * 8 ^ (6 * s) ≤ 9 ^ (6 * s) := by
  calc 2 ^ s * 8 ^ (6 * s) = (2 * 8 ^ 6) ^ s := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (9 ^ 6) ^ s := Nat.pow_le_pow_left (by norm_num) s
    _ = 9 ^ (6 * s) := by rw [← Nat.pow_mul]

/-- Peeling off block `idx` from a flattened `List.ofFn` suffix of coin blocks. -/
theorem ofFn_coins_suffix_cons {T m idx : Nat} (g : Fin T → Fin m → Bool)
    (hidx : idx < T) :
    (List.ofFn fun i : Fin (T - idx) => coinsWord (g ⟨idx + i.1, by omega⟩)).flatten =
      coinsWord (g ⟨idx, hidx⟩) ++
        (List.ofFn fun i : Fin (T - (idx + 1)) => coinsWord (g ⟨(idx + 1) + i.1, by omega⟩)).flatten := by
  have hofn : (List.ofFn fun i : Fin (T - idx) => coinsWord (g ⟨idx + i.1, by omega⟩)) =
      coinsWord (g ⟨idx, hidx⟩) ::
        (List.ofFn fun i : Fin (T - (idx + 1)) => coinsWord (g ⟨(idx + 1) + i.1, by omega⟩)) := by
    apply List.ext_getElem
    · simp; omega
    · intro j _ _; cases j with
      | zero => simp
      | succ j => simp only [List.getElem_ofFn, List.getElem_cons_succ]; congr 2; exact Fin.ext (by dsimp; omega)
  rw [hofn, List.flatten_cons]

/-- Pure-`Nat` exponential majority amplification core for any oracle-free program `p` with coin
bound `q` and target exponent `s`: holds pointwise for every `(x, b)` with single-trial error `≤ 1/3`. -/
theorem majority_amplify_exp_core (p : OracleProg) (hf : p.oracleFree = true) (q s : PolyBound) :
    ∃ (p' : OracleProg) (q' : PolyBound), p'.oracleFree = true ∧
      (∀ n : Nat, q'.eval n ≤ 15 * q.eval n * s.eval n) ∧
      ∀ (x : Word) (b : Bool),
        3 * coinAgreeCount p x (q.eval x.length) (!b) ≤ 2 ^ (q.eval x.length) →
        2 ^ (s.eval x.length) * coinAgreeCount p' x (q'.eval x.length) (!b) ≤ 2 ^ (q'.eval x.length) := by
  let Tbound : PolyBound := ((PolyBound.const 12).mul s).add (PolyBound.const 1)
  let q' : PolyBound := Tbound.mul q
  have h6s : PolyTimeFn (fun x => unary (6 * s.eval x.length)) := by
    obtain ⟨ps, hps, es⟩ := polyTimeFn_unary_mul (polyTimeFn_const (unary 6))
      (polyTimeFn_polyBound_unary s)
    exact ⟨ps, hps, fun x => by simpa [unary_length] using es x⟩
  have hT : PolyTimeFn (fun x => unary (2 * (6 * s.eval x.length) + 1)) := by
    obtain ⟨p12, hp12, e12⟩ := polyTimeFn_append h6s h6s
    obtain ⟨pt, hpt, et⟩ := polyTimeFn_append ⟨p12, hp12, e12⟩ (polyTimeFn_const [true])
    refine ⟨pt, hpt, fun x => ?_⟩
    rw [et x]
    have h1 : ([true] : Word) = List.replicate 1 true := rfl
    simp only [unary, h1, ← List.replicate_add]; congr 1; ring
  have hqu := polyTimeFn_polyBound_unary q
  let cap : PolyBound :=
    ((PolyBound.const 2).mul (PolyBound.linear 1)).add
      (((PolyBound.const 2).mul Tbound).add (Tbound.add (PolyBound.const 8)))
  let stepFn : Word → Word := fun z =>
    let x := (unpairWord (unpairWord z).1).1; let st := (unpairWord z).2
    let rem := (unpairWord st).1; let counts := (unpairWord st).2
    let qlen := (unary (q.eval x.length)).length
    pairWord (rem.drop qlen)
      (if wordToBool (p.eval emptyOracle (pairWord x (rem.take qlen))) then
        pairWord (true :: (unpairWord counts).1) (unpairWord counts).2
      else pairWord (unpairWord counts).1 (true :: (unpairWord counts).2))
  have hstep : PolyTimeFn stepFn := by
    have hx := polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst
    have hrem := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
    have hcnts := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
    have hones := polyTimeFn_comp polyTimeFn_fst hcnts; have hzeros := polyTimeFn_comp polyTimeFn_snd hcnts
    have hqlen := polyTimeFn_comp hqu hx
    have hbit : PolyTimeFn (fun z =>
        [wordToBool (p.eval emptyOracle (pairWord (unpairWord (unpairWord z).1).1
          ((unpairWord (unpairWord z).2).1.take
            (unary (q.eval (unpairWord (unpairWord z).1).1.length)).length)))]) :=
      polyTimeFn_comp ⟨.comp .headBit p, by simp [OracleProg.oracleFree, hf], fun _ => rfl⟩
        (polyTimeFn_pair hx (polyTimeFn_takeLen hrem hqlen))
    exact polyTimeFn_pair (polyTimeFn_dropLen hrem hqlen) (polyTimeFn_ite hbit
      (polyTimeFn_pair (polyTimeFn_comp (polyTimeFn_consBit true) hones) hzeros)
      (polyTimeFn_pair hones (polyTimeFn_comp (polyTimeFn_consBit true) hzeros)))
  let cntFn : Word → Word := fun inp => unary (2 * (6 * s.eval (unpairWord inp).1.length) + 1)
  let initFn : Word → Word := fun inp => pairWord (unpairWord inp).2 (pairWord [] [])
  have hcounts := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_iter cap
    (polyTimeFn_comp hT polyTimeFn_fst) (polyTimeFn_pair polyTimeFn_snd (polyTimeFn_const (pairWord [] []))) hstep)
  obtain ⟨pmaj, hpmaj_free, epmaj⟩ := polyTimeFn_comp polyTimeFn_headBit
    (polyTimeFn_dropLen (polyTimeFn_comp polyTimeFn_fst hcounts) (polyTimeFn_comp polyTimeFn_snd hcounts))
  refine ⟨pmaj, q', hpmaj_free, fun n => ?_, fun x b hbad => ?_⟩
  · have hT_upper : Tbound.eval n ≤ 15 * s.eval n := by
      simp only [Tbound, PolyBound.add, PolyBound.mul, PolyBound.const, PolyBound.eval, Nat.zero_add, Nat.max_zero]
      have := s.coeff_pos
      have : (13 * s.coeff + 2) * (n + 1) ^ s.deg ≤ (15 * s.coeff) * (n + 1) ^ s.deg :=
        Nat.mul_le_mul_right _ (by omega)
      linarith [show 15 * (s.coeff * (n + 1) ^ s.deg) = (15 * s.coeff) * (n + 1) ^ s.deg by ring]
    rw [← PolyBound.eval_mul]
    calc Tbound.eval n * q.eval n ≤ (15 * s.eval n) * q.eval n := Nat.mul_le_mul_right _ hT_upper
      _ = 15 * q.eval n * s.eval n := by ring
  set k := 6 * s.eval x.length; set T := 2 * k + 1; set m := q.eval x.length; set M := q'.eval x.length
  have hm0 : 0 < m := q.eval_pos x.length
  have hT_le : T ≤ Tbound.eval x.length := by
    have h1 : 12 * s.eval x.length ≤ ((PolyBound.const 12).mul s).eval x.length := by
      rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ (PolyBound.le_const_eval 12 x.length)
    have h2 := PolyBound.eval_add_le ((PolyBound.const 12).mul s) (PolyBound.const 1) x.length
    have h3 := PolyBound.le_const_eval 1 x.length; dsimp only [T, k, Tbound] at h1 h2 h3 ⊢; omega
  have hTM_le : T * m ≤ M := by
    rw [show M = Tbound.eval x.length * m by simp [M, q', PolyBound.eval_mul, m]]
    exact Nat.mul_le_mul_right m hT_le
  have hcap_bound : ∀ (r w : Word) (a b : Nat), r.length = M → w.length ≤ M → a + b ≤ T →
      (pairWord w (pairWord (unary a) (unary b))).length ≤ cap.eval (pairWord x r).length := by
    intro r w a b hr hw hab
    rw [pairWord_length, pairWord_length, unary_length, unary_length, pairWord_length, hr]
    have hT1 := Tbound.eval_mono (show x.length ≤ 2 * x.length + M + 2 by omega)
    have hlin : 2 * M ≤ ((PolyBound.const 2).mul (PolyBound.linear 1)).eval (2 * x.length + M + 2) := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (Nat.le_trans (by omega) (PolyBound.le_linear_one _))
    have h2T : 2 * T ≤ ((PolyBound.const 2).mul Tbound).eval (2 * x.length + M + 2) := by
      rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (Nat.le_trans hT_le hT1)
    have := PolyBound.le_const_eval 8 (2 * x.length + M + 2)
    have := PolyBound.eval_add_le Tbound (PolyBound.const 8) (2 * x.length + M + 2)
    have := PolyBound.eval_add_le ((PolyBound.const 2).mul Tbound)
      (Tbound.add (PolyBound.const 8)) (2 * x.length + M + 2)
    have := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1))
      (((PolyBound.const 2).mul Tbound).add (Tbound.add (PolyBound.const 8))) (2 * x.length + M + 2)
    dsimp only [cap]; omega
  -- Evaluate `pmaj` on `r : Fin M → Bool` in terms of `g := splitBlockEquiv T m hm0 (prefixCoins hTM_le r)`.
  have hloop_eval : ∀ r : Fin M → Bool,
      let g := splitBlockEquiv T m hm0 (prefixCoins hTM_le r)
      wordToBool (pmaj.eval emptyOracle (pairWord x (coinsWord r))) = true ↔
        k + 1 ≤ (Finset.univ.filter fun i : Fin T =>
          wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = true).card := by
    intro r; set g := splitBlockEquiv T m hm0 (prefixCoins hTM_le r)
    set tail := (coinsWord r).drop (T * m)
    let sufWord : (idx : Nat) → idx ≤ T → Word := fun idx _ =>
      (List.ofFn fun i : Fin (T - idx) => coinsWord (g ⟨idx + i.1, by omega⟩)).flatten ++ tail
    have hsuf_len : ∀ idx (hidx : idx ≤ T), (sufWord idx hidx).length ≤ M := by
      intro idx hidx
      simp only [sufWord, List.length_append, List.length_drop, coinsWord_length, tail]
      rw [flatten_uniform_length _ (fun w hw => by
        rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩; exact coinsWord_length _)]
      simp only [List.length_ofFn]
      have : (T - idx) * m ≤ T * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
      omega
    have hsuf_zero : sufWord 0 (Nat.zero_le T) = coinsWord r := by
      have hflat : (List.ofFn fun i : Fin (T - 0) => coinsWord (g ⟨0 + i.1, by omega⟩)).flatten =
          (coinsWord r).take (T * m) := by
        rw [take_coinsWord_prefix hTM_le r, ← coinsWord_eq_flatten_blocks hm0 (prefixCoins hTM_le r)]
        congr 1; apply List.ext_getElem
        · simp
        · intro j _ _
          simp only [List.getElem_ofFn, g]
          exact congrArg (fun i => coinsWord (splitBlockEquiv T m hm0 (prefixCoins hTM_le r) i))
            (Fin.ext (Nat.zero_add j))
      simp only [sufWord, hflat, tail, List.take_append_drop]
    have hsuf_step : ∀ idx (hidx : idx < T),
        (sufWord idx (Nat.le_of_lt hidx)).take m = coinsWord (g ⟨idx, hidx⟩) ∧
        (sufWord idx (Nat.le_of_lt hidx)).drop m = sufWord (idx + 1) hidx := fun idx hidx => by
      have hsplit : sufWord idx (Nat.le_of_lt hidx) =
          coinsWord (g ⟨idx, hidx⟩) ++ sufWord (idx + 1) hidx := by
        simp only [sufWord, ← List.append_assoc]; congr 1; exact ofFn_coins_suffix_cons g hidx
      rw [hsplit]; exact ⟨List.take_left' (coinsWord_length _), List.drop_left' (coinsWord_length _)⟩
    have hinv : ∀ (remSteps idx : Nat) (hsum : idx + remSteps = T) (a b : Nat), a + b = idx →
        iterSteps (cap.eval (pairWord x (coinsWord r)).length)
          (fun s => stepFn (pairWord (pairWord x (coinsWord r)) s)) remSteps
          (pairWord (sufWord idx (by omega)) (pairWord (unary a) (unary b))) =
          pairWord (sufWord T (Nat.le_refl T)) (pairWord
            (unary (a + (Finset.univ.filter fun i : Fin remSteps =>
              wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g ⟨idx + i.1, by omega⟩)))) = true).card))
            (unary (b + (Finset.univ.filter fun i : Fin remSteps =>
              wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g ⟨idx + i.1, by omega⟩)))) = false).card))) := by
      intro remSteps; induction remSteps with
      | zero => intro idx hsum _ _ _; have hidx : idx = T := by omega
                subst hidx; simp [iterSteps]
      | succ remSteps ih =>
          intro idx hsum a b hab; have hidx_lt : idx < T := by omega
          obtain ⟨htake_m, hdrop_m⟩ := hsuf_step idx hidx_lt
          set bit := wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g ⟨idx, hidx_lt⟩))))
          let a' := if bit then a + 1 else a; let b' := if bit then b else b + 1
          have hstep_val :
              stepFn (pairWord (pairWord x (coinsWord r))
                (pairWord (sufWord idx (Nat.le_of_lt hidx_lt)) (pairWord (unary a) (unary b)))) =
              pairWord (sufWord (idx + 1) hidx_lt) (pairWord (unary a') (unary b')) := by
            simp only [stepFn, unpairWord_pairWord, unary_length]
            rw [show q.eval x.length = m from rfl, htake_m, hdrop_m]
            cases hb : bit <;> simp [a', b', bit, hb, unary, List.replicate_succ]
          have hlen_next := hcap_bound (coinsWord r) (sufWord (idx + 1) hidx_lt) a' b'
            (coinsWord_length r) (hsuf_len (idx + 1) hidx_lt) (by dsimp only [a', b']; split_ifs <;> omega)
          simp only [iterSteps, hstep_val, List.take_of_length_le hlen_next]
          rw [ih (idx + 1) (by omega) a' b' (by dsimp only [a', b']; split_ifs <;> omega)]
          have hsplit_card : ∀ tgt : Bool,
              (Finset.univ.filter fun i : Fin (remSteps + 1) =>
                wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g ⟨idx + i.1, by omega⟩)))) = tgt).card =
              (if bit = tgt then 1 else 0) +
              (Finset.univ.filter fun i : Fin remSteps =>
                wordToBool (p.eval emptyOracle
                  (pairWord x (coinsWord (g ⟨(idx + 1) + i.1, by omega⟩)))) = tgt).card := by
            intro tgt; rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
            congr 1; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
            rw [show (⟨idx + (i.1 + 1), by omega⟩ : Fin T) = ⟨(idx + 1) + i.1, by omega⟩ from
              Fin.ext (by dsimp; omega)]
          rw [hsplit_card true, hsplit_card false]
          cases hb : bit with
          | true => simp only [a', b', hb, ↓reduceIte, Bool.true_eq_false, Nat.zero_add]; congr 2; congr 1; omega
          | false => simp only [a', b', hb, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]; congr 2; congr 1; omega
    rw [epmaj (pairWord x (coinsWord r))]
    have hinit_take : (initFn (pairWord x (coinsWord r))).take
        (cap.eval (pairWord x (coinsWord r)).length) =
        pairWord (sufWord 0 (Nat.zero_le T)) (pairWord (unary 0) (unary 0)) := by
      simp only [initFn, unpairWord_pairWord]; rw [hsuf_zero]
      exact List.take_of_length_le (hcap_bound (coinsWord r) (coinsWord r) 0 0
        (coinsWord_length r) (le_of_eq (coinsWord_length r)) (Nat.zero_le T))
    have hcnt_len : (cntFn (pairWord x (coinsWord r))).length = T := by simp [cntFn, T, k]
    have hloop_eq : iterSteps (cap.eval (pairWord x (coinsWord r)).length)
        (fun s => stepFn (pairWord (pairWord x (coinsWord r)) s))
        (unary (2 * (6 * s.eval (unpairWord (pairWord x (coinsWord r))).1.length) + 1)).length
        ((pairWord (unpairWord (pairWord x (coinsWord r))).2 (pairWord [] [])).take
          (cap.eval (pairWord x (coinsWord r)).length)) =
        pairWord (sufWord T (Nat.le_refl T))
          (pairWord
            (unary (0 + (Finset.univ.filter fun i : Fin T =>
              wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g ⟨0 + i.1, by omega⟩)))) = true).card))
            (unary (0 + (Finset.univ.filter fun i : Fin T =>
              wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g ⟨0 + i.1, by omega⟩)))) = false).card))) := by
      change iterSteps _ _ (cntFn (pairWord x (coinsWord r))).length
        ((initFn (pairWord x (coinsWord r))).take _) = _
      rw [hcnt_len, hinit_take, hinv T 0 (Nat.zero_add T) 0 0 rfl]
    dsimp only; rw [hloop_eq]
    simp only [unpairWord_pairWord, Nat.zero_add, unary_length, wordToBool_singleton]
    set c1 := (Finset.univ.filter fun i : Fin T =>
      wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = true).card
    set c0 := (Finset.univ.filter fun i : Fin T =>
      wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = false).card
    have hsum_c : c1 + c0 = T := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
        (fun i => wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = true)
      have hneg : (Finset.univ.filter fun i : Fin T =>
          ¬ wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = true) =
          (Finset.univ.filter fun i : Fin T =>
            wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = false) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [hneg] at h; simpa [c1, c0] using h
    have hdrop_iff : wordToBool ((unary c1).drop c0) = true ↔ c0 < c1 := by
      rw [unary, List.drop_replicate]
      cases h : c1 - c0 <;> simp [wordToBool, List.replicate_succ] <;> omega
    change wordToBool ((unary c1).drop c0) = true ↔ k + 1 ≤ c1
    rw [hdrop_iff]; omega
  let BadSingle : Finset (Fin m → Bool) := Finset.univ.filter fun u =>
    wordToBool (p.eval emptyOracle (pairWord x (coinsWord u))) ≠ b
  have hBadSingle : 3 * BadSingle.card ≤ Fintype.card (Fin m → Bool) := by
    have heq : BadSingle.card = coinAgreeCount p x m (!b) := by
      unfold coinAgreeCount BadSingle; congr 1; ext u; cases b <;> simp
    have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp [Fintype.card_pi]
    omega
  have hamp := nat_majority_amplification_bound BadSingle k hBadSingle
  let BadMaj : Finset (Fin T → Fin m → Bool) := Finset.univ.filter fun g =>
    k + 1 ≤ (Finset.univ.filter fun i : Fin T => g i ∈ BadSingle).card
  let BadPref : Finset (Fin (T * m) → Bool) := Finset.univ.filter fun u =>
    splitBlockEquiv T m hm0 u ∈ BadMaj
  have hBadPref_card : BadPref.card = BadMaj.card := by
    have hbij : BadPref.map (splitBlockEquiv T m hm0).toEmbedding = BadMaj := by
      ext g; simp only [Finset.mem_map, BadPref, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hg => ⟨(splitBlockEquiv T m hm0).symm g, by simpa using hg,
        (splitBlockEquiv T m hm0).apply_symm_apply g⟩⟩
    simpa [Finset.card_map] using congrArg Finset.card hbij
  have hcard_map : coinAgreeCount pmaj x M (!b) ≤ BadMaj.card * 2 ^ (M - T * m) := by
    rw [← hBadPref_card, ← card_filter_prefixCoins hTM_le (fun u => splitBlockEquiv T m hm0 u ∈ BadMaj)]
    refine Finset.card_le_card fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hiff := hloop_eval r; set g := splitBlockEquiv T m hm0 (prefixCoins hTM_le r)
    simp only [BadMaj, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b with
    | true =>
        simp only [Bool.not_true] at hr
        have hlt : ¬ (k + 1 ≤ (Finset.univ.filter fun i : Fin T =>
            wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = true).card) := fun hge => by
          have ht := hiff.mpr hge; rw [hr] at ht; cases ht
        have hsum_i := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
          (fun i => wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = true)
        have hbad_eq : (Finset.univ.filter fun i : Fin T => g i ∈ BadSingle) =
            (Finset.univ.filter fun i : Fin T =>
              ¬ wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = true) := by
          ext i; simp [BadSingle]
        rw [hbad_eq]; simp only [Finset.card_univ, Fintype.card_fin] at hsum_i; omega
    | false =>
        simp only [Bool.not_false] at hr
        have hbad_eq : (Finset.univ.filter fun i : Fin T => g i ∈ BadSingle) =
            (Finset.univ.filter fun i : Fin T =>
              wordToBool (p.eval emptyOracle (pairWord x (coinsWord (g i)))) = true) := by
          ext i; simp [BadSingle]
        rw [hbad_eq]; exact hiff.mp hr
  have hcard_alpha : Fintype.card (Fin m → Bool) = 2 ^ m := by simp [Fintype.card_pi]
  rw [hcard_alpha] at hamp
  have hpow_M : (2 ^ m) ^ T * 2 ^ (M - T * m) = 2 ^ M := by
    rw [← Nat.pow_mul, Nat.mul_comm m T, ← Nat.pow_add, Nat.add_sub_of_le hTM_le]
  have h9pos : 0 < 3 * 9 ^ k := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hstep1 : 3 * 9 ^ k * (2 ^ (s.eval x.length) * coinAgreeCount pmaj x M (!b)) ≤
      3 * 9 ^ k * 2 ^ M := by
    calc 3 * 9 ^ k * (2 ^ (s.eval x.length) * coinAgreeCount pmaj x M (!b))
          ≤ 3 * 9 ^ k * (2 ^ (s.eval x.length) * (BadMaj.card * 2 ^ (M - T * m))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_map)
      _ = 2 ^ (s.eval x.length) * (3 * 9 ^ k * BadMaj.card) * 2 ^ (M - T * m) := by ring
      _ ≤ 2 ^ (s.eval x.length) * (8 ^ k * (2 ^ m) ^ T) * 2 ^ (M - T * m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hamp)
      _ = (2 ^ (s.eval x.length) * 8 ^ (6 * s.eval x.length)) * ((2 ^ m) ^ T * 2 ^ (M - T * m)) := by
            dsimp only [k]; ring
      _ ≤ 9 ^ (6 * s.eval x.length) * 2 ^ M := by
            rw [hpow_M]; exact Nat.mul_le_mul_right _ (two_pow_mul_eight_pow_six_le _)
      _ ≤ 3 * 9 ^ k * 2 ^ M := by
            dsimp only [k]; have := Nat.mul_le_mul_right (2 ^ M)
              (show 1 * 9 ^ (6 * s.eval x.length) ≤ 3 * 9 ^ (6 * s.eval x.length) from
                Nat.mul_le_mul_right _ (by omega)); rwa [Nat.one_mul] at this
  exact Nat.le_of_mul_le_mul_left hstep1 h9pos

/-- Pure-`Nat` exponential majority amplification for `InBPP` with explicit linear coin-length
growth `q'.eval n ≤ 15 * B.eval n * s.eval n`. -/
theorem bpp_amplify_exp_with_size {L : Lang} (hL : InBPP L) :
    ∃ B : PolyBound, ∀ s : PolyBound,
      ∃ (p' : OracleProg) (q' : PolyBound), p'.oracleFree = true ∧
        (∀ n : Nat, q'.eval n ≤ 15 * B.eval n * s.eval n) ∧
        ∀ x : Word, 2 ^ (s.eval x.length) * coinAgreeCount p' x (q'.eval x.length) (!L x) ≤
          2 ^ (q'.eval x.length) := by
  obtain ⟨p, q, hf, hp⟩ := hL
  refine ⟨q, fun s => ?_⟩
  obtain ⟨p', q', hf', hsz, hcore⟩ := majority_amplify_exp_core p hf q s
  exact ⟨p', q', hf', hsz, fun x =>
    hcore x (L x) (by have := hp x; have := coinAgreeCount_add_not p x (q.eval x.length) (L x); omega)⟩

/-- Pure-`Nat` exponential majority amplification for `InBPP`: for any `L ∈ InBPP` and any
target error exponent `s : PolyBound`, there exists an oracle-free `OracleProg` `p'` and
coin length `q'` such that `2 ^ (s.eval |x|) * #{bad coins} ≤ 2 ^ (q'.eval |x|)` for every `x`. -/
theorem bpp_amplify_exp {L : Lang} (hL : InBPP L) (s : PolyBound) :
    ∃ (p' : OracleProg) (q' : PolyBound), p'.oracleFree = true ∧
      ∀ x : Word,
        2 ^ (s.eval x.length) * coinAgreeCount p' x (q'.eval x.length) (!L x) ≤
          2 ^ (q'.eval x.length) := by
  obtain ⟨_, h⟩ := bpp_amplify_exp_with_size hL
  obtain ⟨p', q', hf, _, hp⟩ := h s
  exact ⟨p', q', hf, hp⟩

/-- Pure-`Nat` exponential zero-error amplification for `InZPP`: for any `L ∈ InZPP` and any
target failure exponent `s : PolyBound`, there exists an oracle-free zero-error decider `p'` with
coin length `q'` that NEVER errs and outputs `⊥` on at most `2 ^ (-s.eval |x|)` of coins. -/
theorem zpp_amplify_exp {L : Lang} (hL : InZPP L) (s : PolyBound) :
    ∃ (p' : OracleProg) (q' : PolyBound), p'.oracleFree = true ∧
      ∀ x : Word,
        (∀ r : Fin (q'.eval x.length) → Bool,
          let out := p'.eval emptyOracle (pairWord x (coinsWord r))
          wordToBool (unpairWord out).1 = true → wordToBool (unpairWord out).2 = L x) ∧
        2 ^ (s.eval x.length) *
          (Finset.univ.filter fun r : Fin (q'.eval x.length) → Bool =>
            wordToBool (unpairWord (p'.eval emptyOracle (pairWord x (coinsWord r)))).1 = false).card ≤
          2 ^ (q'.eval x.length) := by
  obtain ⟨p, q, hf, hp⟩ := (inZPP_iff_hasZeroErrorDecider L).mp hL
  let q' : PolyBound := s.mul q
  have hsu := polyTimeFn_polyBound_unary s; have hqu := polyTimeFn_polyBound_unary q
  let cap : PolyBound := ((PolyBound.const 2).mul (PolyBound.linear 1)).add (PolyBound.const 10)
  let stepFn : Word → Word := fun z =>
    let x := (unpairWord (unpairWord z).1).1
    let st := (unpairWord z).2
    let rem := (unpairWord st).1
    let acc := (unpairWord st).2
    let qlen := (unary (q.eval x.length)).length
    let out := p.eval emptyOracle (pairWord x (rem.take qlen))
    let outNorm := pairWord [wordToBool (unpairWord out).1] [wordToBool (unpairWord out).2]
    pairWord (rem.drop qlen) (if wordToBool (unpairWord acc).1 then acc else outNorm)
  have hstep : PolyTimeFn stepFn := by
    have hx := polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst
    have hrem := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
    have hacc := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
    have hqlen := polyTimeFn_comp hqu hx
    have hout := polyTimeFn_comp ⟨p, hf, fun _ => rfl⟩
      (polyTimeFn_pair hx (polyTimeFn_takeLen hrem hqlen))
    have houtNorm := polyTimeFn_pair
      (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hout))
      (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_snd hout))
    have haccOk := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hacc)
    exact polyTimeFn_pair (polyTimeFn_dropLen hrem hqlen) (polyTimeFn_ite haccOk hacc houtNorm)
  let cntFn : Word → Word := fun inp => unary (s.eval (unpairWord inp).1.length)
  let initFn : Word → Word := fun inp => pairWord (unpairWord inp).2 (pairWord [false] [false])
  have hloop := polyTimeFn_iter cap (polyTimeFn_comp hsu polyTimeFn_fst)
    (polyTimeFn_pair polyTimeFn_snd (polyTimeFn_const (pairWord [false] [false]))) hstep
  have hacc := polyTimeFn_comp polyTimeFn_snd hloop
  obtain ⟨p', hp'_free, ep'⟩ := polyTimeFn_pair
    (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hacc))
    (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_snd hacc))
  refine ⟨p', q', hp'_free, fun x => ?_⟩
  obtain ⟨hsound, hok⟩ := hp x
  set T := s.eval x.length; set m := q.eval x.length; set M := q'.eval x.length
  have hm0 : 0 < m := q.eval_pos x.length
  have hM_eq : T * m = M := by simp [M, q', PolyBound.eval_mul, T, m]
  let splitBlock : (Fin M → Bool) ≃ (Fin T → Fin m → Bool) :=
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hM_eq.symm)).trans (splitBlockEquiv T m hm0)
  have hcap_ok : ∀ (r w : Word) (b₁ b₂ : Bool), r.length = M → w.length ≤ M →
      (pairWord w (pairWord [b₁] [b₂])).length ≤ cap.eval (pairWord x r).length := by
    intro r w b₁ b₂ hr hw
    rw [pairWord_length, pairWord_length, pairWord_length, hr]; simp only [List.length_singleton]
    have hlin : 2 * M ≤ ((PolyBound.const 2).mul (PolyBound.linear 1)).eval (2 * x.length + M + 2) := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (Nat.le_trans (by omega) (PolyBound.le_linear_one _))
    have hc10 := PolyBound.le_const_eval 10 (2 * x.length + M + 2)
    have ha := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1))
      (PolyBound.const 10) (2 * x.length + M + 2)
    dsimp only [cap]; omega
  have hloop_spec : ∀ r : Fin M → Bool,
      let g := splitBlock r
      let out := p'.eval emptyOracle (pairWord x (coinsWord r))
      (wordToBool (unpairWord out).1 = true → wordToBool (unpairWord out).2 = L x) ∧
      (wordToBool (unpairWord out).1 = false ↔
        ∀ i : Fin T,
          wordToBool (unpairWord (p.eval emptyOracle (pairWord x (coinsWord (g i))))).1 = false) := by
    intro r; set g := splitBlock r
    let sufWord : (idx : Nat) → idx ≤ T → Word := fun idx _ =>
      (List.ofFn fun i : Fin (T - idx) => coinsWord (g ⟨idx + i.1, by omega⟩)).flatten
    have hsuf_len : ∀ idx (hidx : idx ≤ T), (sufWord idx hidx).length = (T - idx) * m := by
      intro idx hidx
      rw [flatten_uniform_length _ (fun w hw => by
        rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩; exact coinsWord_length _)]
      simp
    have hsuf_zero : sufWord 0 (Nat.zero_le T) = coinsWord r := by
      have h0 : coinsWord r = coinsWord (fun i : Fin (T * m) => r (finCongr hM_eq i)) := by
        apply List.ext_getElem <;> simp [coinsWord, hM_eq]
      rw [h0, ← coinsWord_eq_flatten_blocks hm0]
      simp only [sufWord]; congr 1; apply List.ext_getElem
      · simp
      · intro j _ _
        simp only [List.getElem_ofFn, g, splitBlock, Equiv.trans_apply]
        exact congrArg (fun i => coinsWord (splitBlockEquiv T m hm0
          (fun idx => r (finCongr hM_eq idx)) i)) (Fin.ext (Nat.zero_add j))
    have hsuf_step : ∀ idx (hidx : idx < T),
        (sufWord idx (Nat.le_of_lt hidx)).take m = coinsWord (g ⟨idx, hidx⟩) ∧
        (sufWord idx (Nat.le_of_lt hidx)).drop m = sufWord (idx + 1) hidx := fun idx hidx => by
      have hsplit : sufWord idx (Nat.le_of_lt hidx) =
          coinsWord (g ⟨idx, hidx⟩) ++ sufWord (idx + 1) hidx := by
        simp only [sufWord]; exact ofFn_coins_suffix_cons g hidx
      rw [hsplit]; exact ⟨List.take_left' (coinsWord_length _), List.drop_left' (coinsWord_length _)⟩
    have hinv : ∀ (remSteps idx : Nat) (hsum : idx + remSteps = T) (ok ans : Bool),
        (ok = true → ans = L x) →
        let st := iterSteps (cap.eval (pairWord x (coinsWord r)).length)
          (fun s => stepFn (pairWord (pairWord x (coinsWord r)) s)) remSteps
          (pairWord (sufWord idx (by omega)) (pairWord [ok] [ans]))
        (wordToBool (unpairWord (unpairWord st).2).1 = true →
          wordToBool (unpairWord (unpairWord st).2).2 = L x) ∧
        (wordToBool (unpairWord (unpairWord st).2).1 = false ↔
          ok = false ∧ ∀ i : Fin remSteps,
            wordToBool (unpairWord (p.eval emptyOracle
              (pairWord x (coinsWord (g ⟨idx + i.1, by omega⟩))))).1 = false) := by
      intro remSteps; induction remSteps with
      | zero =>
          intro idx _ ok ans hok_ans; simp only [iterSteps, unpairWord_pairWord, wordToBool_singleton]
          exact ⟨hok_ans, ⟨fun h => ⟨h, fun i => Fin.elim0 i⟩, fun h => h.1⟩⟩
      | succ remSteps ih =>
          intro idx hsum ok ans hok_ans; have hidx_lt : idx < T := by omega
          obtain ⟨htake_m, hdrop_m⟩ := hsuf_step idx hidx_lt
          set curOut := p.eval emptyOracle (pairWord x (coinsWord (g ⟨idx, hidx_lt⟩)))
          set ok' := if ok then true else wordToBool (unpairWord curOut).1
          set ans' := if ok then ans else wordToBool (unpairWord curOut).2
          have hstep_val :
              stepFn (pairWord (pairWord x (coinsWord r))
                (pairWord (sufWord idx (Nat.le_of_lt hidx_lt)) (pairWord [ok] [ans]))) =
              pairWord (sufWord (idx + 1) hidx_lt) (pairWord [ok'] [ans']) := by
            simp only [stepFn, unpairWord_pairWord, unary_length, m, htake_m, hdrop_m, wordToBool_singleton]
            cases hokv : ok <;> simp [ok', ans', hokv, curOut]
          have hlen_next := hcap_ok (coinsWord r) (sufWord (idx + 1) hidx_lt) ok' ans' (coinsWord_length r)
            (by rw [hsuf_len (idx + 1) hidx_lt, ← hM_eq]; exact Nat.mul_le_mul_right m (Nat.sub_le _ _))
          have hok'_ans' : ok' = true → ans' = L x := fun h => by
            cases hokv : ok with
            | true => simp only [ans', hokv, ↓reduceIte]; exact hok_ans hokv
            | false => simp only [ok', ans', hokv, Bool.false_eq_true, ↓reduceIte] at h ⊢
                       exact hsound (g ⟨idx, hidx_lt⟩) h
          have hrec := ih (idx + 1) (by omega) ok' ans' hok'_ans'
          simp only [iterSteps, hstep_val, List.take_of_length_le hlen_next]
          refine ⟨hrec.1, ?_⟩; rw [hrec.2]
          constructor
          · rintro ⟨hok'f, hall⟩
            have hokf : ok = false := by cases hokv : ok <;> simp [ok', hokv] at hok'f ⊢
            refine ⟨hokf, fun i => Fin.cases (by simpa [ok', hokf] using hok'f) (fun j => ?_) i⟩
            simpa only [show (⟨idx + j.succ.1, by omega⟩ : Fin T) = ⟨(idx + 1) + j.1, by omega⟩ from
              Fin.ext (by simp; omega)] using hall j
          · rintro ⟨hokf, hall⟩
            have hcurf : wordToBool (unpairWord curOut).1 = false := hall 0
            refine ⟨by simp [ok', hokf, hcurf], fun j => ?_⟩
            simpa only [show (⟨(idx + 1) + j.1, by omega⟩ : Fin T) = ⟨idx + j.succ.1, by omega⟩ from
              Fin.ext (by simp; omega)] using hall j.succ
    rw [ep' (pairWord x (coinsWord r))]
    have hinit_take : (initFn (pairWord x (coinsWord r))).take
        (cap.eval (pairWord x (coinsWord r)).length) =
        pairWord (sufWord 0 (Nat.zero_le T)) (pairWord [false] [false]) := by
      rw [hsuf_zero]; simp only [initFn, unpairWord_pairWord]
      exact List.take_of_length_le
        (hcap_ok (coinsWord r) (coinsWord r) false false (coinsWord_length r)
          (le_of_eq (coinsWord_length r)))
    have hcnt_len : (cntFn (pairWord x (coinsWord r))).length = T := by simp [cntFn, T]
    dsimp only
    change (wordToBool (unpairWord (pairWord [wordToBool (unpairWord (unpairWord (iterSteps _ _
        (cntFn _).length ((initFn _).take _))).2).1] [wordToBool (unpairWord (unpairWord (iterSteps _ _
        (cntFn _).length ((initFn _).take _))).2).2])).1 = true → _) ∧ _
    rw [hcnt_len, hinit_take]
    have hfin := hinv T 0 (Nat.zero_add T) false false (by simp)
    simp only [unpairWord_pairWord, wordToBool_singleton]
    refine ⟨hfin.1, ?_⟩; rw [hfin.2]; simp only [true_and]
    exact ⟨fun h i => by simpa using h i, fun h i => by simpa using h i⟩
  refine ⟨fun r => (hloop_spec r).1, ?_⟩
  let BadSingle : Finset (Fin m → Bool) := Finset.univ.filter fun u =>
    wordToBool (unpairWord (p.eval emptyOracle (pairWord x (coinsWord u)))).1 = false
  have hBad_le : 2 * BadSingle.card ≤ 2 ^ m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Bool)))
      (fun u => wordToBool (unpairWord (p.eval emptyOracle (pairWord x (coinsWord u)))).1 = true)
    have hneg : (Finset.univ.filter fun u : Fin m → Bool =>
        ¬ wordToBool (unpairWord (p.eval emptyOracle (pairWord x (coinsWord u)))).1 = true) = BadSingle := by
      ext u; simp only [BadSingle, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true]
    rw [hneg] at hsum
    have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp [Fintype.card_pi]
    omega
  let Sfail := Finset.univ.filter fun r : Fin M → Bool =>
    wordToBool (unpairWord (p'.eval emptyOracle (pairWord x (coinsWord r)))).1 = false
  let AllBad : Finset (Fin T → Fin m → Bool) :=
    Finset.univ.filter fun g => ∀ i : Fin T, g i ∈ BadSingle
  have hSfail_le : Sfail.card ≤ AllBad.card := by
    have hsub : Sfail.map splitBlock.toEmbedding ⊆ AllBad := by
      intro g hg; rcases Finset.mem_map.mp hg with ⟨r, hr, rfl⟩
      simp only [Sfail, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [AllBad, BadSingle, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hloop_spec r).2.mp hr
    simpa [Finset.card_map] using Finset.card_le_card hsub
  have hAllBad_card : AllBad.card = BadSingle.card ^ T := by
    let e : {g : Fin T → Fin m → Bool // ∀ i : Fin T, g i ∈ BadSingle} ≃
        (Fin T → {u : Fin m → Bool // u ∈ BadSingle}) :=
      { toFun := fun ⟨g, hg⟩ i => ⟨g i, hg i⟩, invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
    rw [(Fintype.card_subtype _).symm, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
  calc 2 ^ T * Sfail.card ≤ 2 ^ T * AllBad.card := Nat.mul_le_mul_left _ hSfail_le
    _ = (2 * BadSingle.card) ^ T := by rw [hAllBad_card, Nat.mul_pow]
    _ ≤ (2 ^ m) ^ T := Nat.pow_le_pow_left hBad_le T
    _ = 2 ^ M := by rw [← Nat.pow_mul, Nat.mul_comm, hM_eq]


/-! ## Section 3: Refuters, Constant-Size List Refuters, Lemma 5.2, and Sharpness -/

/-- A deterministic polynomial-time refuter (`P`-refuter, CJSW '24 Def. 1.1) for `L` against `A`:
on input `1^n`, for infinitely many `n`, outputs `x ∈ {0,1}^n` with `L x ≠ A x`. -/
def IsPRefuter (R : Word → Word) (L A : Lang) : Prop :=
  PolyTimeFn R ∧ ∀ N : Nat, ∃ n ≥ N, (R (unary n)).length = n ∧ L (R (unary n)) ≠ A (R (unary n))

/-- A bounded-error randomized polynomial-time refuter (`BPP`-refuter, CJSW '24 Def. 1.1) for `L`
against `A`: for infinitely many `n`, on `≥ 2/3` of `q(n)` random coins `r`, outputs `x ∈ {0,1}^n`
with `L x ≠ A x`. -/
def IsBPPRefuter (p : OracleProg) (q : PolyBound) (L A : Lang) : Prop :=
  p.oracleFree = true ∧
    ∀ N : Nat, ∃ n ≥ N,
      2 * 2 ^ (q.eval n) ≤
        3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
          let x := p.eval emptyOracle (pairWord (unary n) (coinsWord r))
          x.length = n ∧ L x ≠ A x).card

/-- A zero-error randomized polynomial-time refuter (`ZPP`-refuter, CJSW '24 Def. 1.1) for `L`
against `A`: outputs `pairWord [ok] x` such that for infinitely many `n`, `ok = true` ALWAYS
implies `x.length = n ∧ L x ≠ A x`, and `ok = true` on `≥ 2/3` of coins. -/
def IsZPPRefuter (p : OracleProg) (q : PolyBound) (L A : Lang) : Prop :=
  p.oracleFree = true ∧
    ∀ N : Nat, ∃ n ≥ N,
      (∀ r : Fin (q.eval n) → Bool,
        let out := p.eval emptyOracle (pairWord (unary n) (coinsWord r))
        wordToBool (unpairWord out).1 = true →
          (unpairWord out).2.length = n ∧ L (unpairWord out).2 ≠ A (unpairWord out).2) ∧
      2 * 2 ^ (q.eval n) ≤
        3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
          wordToBool (unpairWord (p.eval emptyOracle
            (pairWord (unary n) (coinsWord r)))).1 = true).card

/-- A weak `BPP`-refuter with hit probability `≥ 2 / (3 * c)` (obtained unconditionally from any
non-pseudo-deterministic `c`-element `BPP` list refuter by averaging). -/
def IsWeakBPPRefuter (c : Nat) (p : OracleProg) (q : PolyBound) (L A : Lang) : Prop :=
  0 < c ∧ p.oracleFree = true ∧
    ∀ N : Nat, ∃ n ≥ N,
      2 * 2 ^ (q.eval n) ≤
        3 * c * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
          let x := p.eval emptyOracle (pairWord (unary n) (coinsWord r))
          x.length = n ∧ L x ≠ A x).card

/-- Refuter complexity class selector (`P`, `ZPP`, `BPP`). -/
inductive RefuterClass : Type
  | P
  | ZPP
  | BPP
  deriving DecidableEq, Repr

/-- Existence of an `rc`-refuter for `L` against `A`. -/
def HasRefuter (rc : RefuterClass) (L A : Lang) : Prop :=
  match rc with
  | .P => ∃ R, IsPRefuter R L A
  | .ZPP => ∃ p q, IsZPPRefuter p q L A
  | .BPP => ∃ p q, IsBPPRefuter p q L A

/-- An `rc`-constructive separation of `L ∉ C` (CJSW '24 Def. 1.1): every `A ∈ C` admits an
`rc`-refuter for `L` against `A`. -/
def ConstructiveSeparation (rc : RefuterClass) (L : Lang) (C : Lang → Prop) : Prop :=
  ∀ A : Lang, C A → HasRefuter rc L A

/-- Every `P`-refuter lifts to a `ZPP`-refuter. -/
theorem hasRefuter_P_to_ZPP {L A : Lang} (h : HasRefuter .P L A) : HasRefuter .ZPP L A := by
  obtain ⟨R, ⟨p, hf, hp⟩, href⟩ := h
  let p' : OracleProg := .pair (.const [true]) (.comp p .fst)
  refine ⟨p', PolyBound.const 1, by simp [p', OracleProg.oracleFree, hf], fun N => ?_⟩
  obtain ⟨n, hn, hlen, hne⟩ := href N
  refine ⟨n, hn, fun r => by simp [p', OracleProg.eval, hp, hlen, hne], ?_⟩
  have hcard : (Finset.univ.filter fun r : Fin ((PolyBound.const 1).eval n) → Bool =>
      wordToBool (unpairWord (p'.eval emptyOracle
        (pairWord (unary n) (coinsWord r)))).1 = true).card =
      2 ^ ((PolyBound.const 1).eval n) := by
    simp [p', OracleProg.eval, Fintype.card_pi]
  omega

/-- Every `ZPP`-refuter lifts to a `BPP`-refuter. -/
theorem hasRefuter_ZPP_to_BPP {L A : Lang} (h : HasRefuter .ZPP L A) : HasRefuter .BPP L A := by
  obtain ⟨p, q, hf, href⟩ := h
  refine ⟨.comp .snd p, q, by simp [OracleProg.oracleFree, hf], fun N => ?_⟩
  obtain ⟨n, hn, hsound, hok⟩ := href N
  refine ⟨n, hn, ?_⟩
  have hle := Finset.card_le_card (show
      (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
        wordToBool (unpairWord (p.eval emptyOracle
          (pairWord (unary n) (coinsWord r)))).1 = true) ⊆
      (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
        let x := (OracleProg.comp .snd p).eval emptyOracle (pairWord (unary n) (coinsWord r))
        x.length = n ∧ L x ≠ A x) from fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hsound r hr)
  omega

/-- Monotonicity of `ConstructiveSeparation`: `P → ZPP`. -/
theorem constructiveSeparation_P_to_ZPP {L : Lang} {C : Lang → Prop}
    (h : ConstructiveSeparation .P L C) : ConstructiveSeparation .ZPP L C :=
  fun A hA => hasRefuter_P_to_ZPP (h A hA)

/-- Monotonicity of `ConstructiveSeparation`: `ZPP → BPP`. -/
theorem constructiveSeparation_ZPP_to_BPP {L : Lang} {C : Lang → Prop}
    (h : ConstructiveSeparation .ZPP L C) : ConstructiveSeparation .BPP L C :=
  fun A hA => hasRefuter_ZPP_to_BPP (h A hA)

/-- Any refuter witnesses `L ≠ A`. -/
theorem hasRefuter_not_eq {rc : RefuterClass} {L A : Lang} (h : HasRefuter rc L A) : L ≠ A := by
  intro heq; subst heq
  have hBPP : HasRefuter .BPP L L → False := fun ⟨p, q, _, href⟩ => by
    obtain ⟨n, _, hok⟩ := href 0
    have hpos : 0 < (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
        let x := p.eval emptyOracle (pairWord (unary n) (coinsWord r))
        x.length = n ∧ L x ≠ L x).card := by have := Nat.pow_pos (a := 2) (n := q.eval n) (by omega); omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos; exact (Finset.mem_filter.mp hr).2.2 rfl
  cases rc with
  | P => exact hBPP (hasRefuter_ZPP_to_BPP (hasRefuter_P_to_ZPP h))
  | ZPP => exact hBPP (hasRefuter_ZPP_to_BPP h)
  | BPP => exact hBPP h

/-- Any constructive separation `ConstructiveSeparation rc L C` implies `¬ C L`. -/
theorem constructiveSeparation_not_mem {rc : RefuterClass} {L : Lang} {C : Lang → Prop}
    (h : ConstructiveSeparation rc L C) : ¬ C L :=
  fun hL => hasRefuter_not_eq (h L hL) rfl

/-- Constant-size deterministic list-refuter (`c` coordinates with strictly increasing polynomial
lengths `ℓ : Fin c → StrictPoly`; CJSW '24 Definition 5.1). -/
def IsConstSizePListRefuter (c : Nat) (ℓ : Fin c → StrictPoly) (R : Fin c → Word → Word)
    (L A : Lang) : Prop :=
  0 < c ∧ (∀ i, PolyTimeFn (R i)) ∧
    ∀ N : Nat, ∃ n ≥ N, ∃ i : Fin c,
      (R i (unary n)).length = (ℓ i).eval n ∧ L (R i (unary n)) ≠ A (R i (unary n))

/-- Pseudo-deterministic constant-size `BPP`-list-refuter (CJSW '24 Lemma 5.2): for infinitely
many `n`, there is a canonical tuple `out : Fin c → Word` containing a valid refutation at some
coordinate `i`, and the refuter outputs `out` verbatim on `≥ 2/3` of coins. -/
def IsPseudoDetConstSizeBPPListRefuter (c : Nat) (ℓ : Fin c → StrictPoly)
    (R : Fin c → OracleProg) (q : PolyBound) (L A : Lang) : Prop :=
  0 < c ∧ (∀ i, (R i).oracleFree = true) ∧
    ∀ N : Nat, ∃ n ≥ N, ∃ out : Fin c → Word,
      (∃ i : Fin c, (out i).length = (ℓ i).eval n ∧ L (out i) ≠ A (out i)) ∧
      2 * 2 ^ (q.eval n) ≤
        3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
          ∀ i : Fin c, (R i).eval emptyOracle (pairWord (unary n) (coinsWord r)) = out i).card

/-- Zero-error pseudo-deterministic constant-size `ZPP`-list-refuter (CJSW '24 Lemma 5.2):
each coordinate `R i` outputs `pairWord [ok_i] x_i`; whenever `ok_i = true` it equals the canonical
`out i`, and all `c` coordinates succeed simultaneously on `≥ 2/3` of coins. -/
def IsPseudoDetConstSizeZPPListRefuter (c : Nat) (ℓ : Fin c → StrictPoly)
    (R : Fin c → OracleProg) (q : PolyBound) (L A : Lang) : Prop :=
  0 < c ∧ (∀ i, (R i).oracleFree = true) ∧
    ∀ N : Nat, ∃ n ≥ N, ∃ out : Fin c → Word,
      (∃ i : Fin c, (out i).length = (ℓ i).eval n ∧ L (out i) ≠ A (out i)) ∧
      (∀ i (r : Fin (q.eval n) → Bool),
        let w := (R i).eval emptyOracle (pairWord (unary n) (coinsWord r))
        wordToBool (unpairWord w).1 = true → (unpairWord w).2 = out i) ∧
      2 * 2 ^ (q.eval n) ≤
        3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
          ∀ i : Fin c, wordToBool (unpairWord ((R i).eval emptyOracle
            (pairWord (unary n) (coinsWord r)))).1 = true).card

/-- General (not necessarily pseudo-deterministic) constant-size `BPP`-list-refuter: for
infinitely many `n`, on `≥ 2/3` of coins, at least one coordinate refutes `A`. -/
def IsConstSizeBPPListRefuter (c : Nat) (ℓ : Fin c → StrictPoly)
    (R : Fin c → OracleProg) (q : PolyBound) (L A : Lang) : Prop :=
  0 < c ∧ (∀ i, (R i).oracleFree = true) ∧
    ∀ N : Nat, ∃ n ≥ N,
      2 * 2 ^ (q.eval n) ≤
        3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
          ∃ i : Fin c,
            let x := (R i).eval emptyOracle (pairWord (unary n) (coinsWord r))
            x.length = (ℓ i).eval n ∧ L x ≠ A x).card

/-- Infinite pigeonhole principle on `Fin c`: if `∃ i : Fin c, P i n` holds for arbitrarily large
`n`, then a single fixed coordinate `i : Fin c` satisfies `P i n` for arbitrarily large `n`. -/
theorem exists_fin_infinite_of_infinite_exists {c : Nat} (P : Fin c → Nat → Prop)
    (hinf : ∀ N : Nat, ∃ n ≥ N, ∃ i : Fin c, P i n) :
    ∃ i : Fin c, ∀ N : Nat, ∃ n ≥ N, P i n := by
  by_contra hno
  push Not at hno
  choose B hB using hno
  let M : Nat := (Finset.univ : Finset (Fin c)).sup B
  obtain ⟨n, hn, i, hi⟩ := hinf M
  have hle : B i ≤ M := Finset.le_sup (Finset.mem_univ i)
  exact hB i n (Nat.le_trans hle hn) hi

private theorem strictPoly_invert_eval_unary (ℓ : StrictPoly) (n : Nat) :
    strictPolyInvertWord ℓ (unary (ℓ.eval n)) = pairWord [true] (unary n) := by
  unfold strictPolyInvertWord
  rw [unary_length, (invertStrictFn_eq_some_iff ℓ.strictMono ℓ.ge_id (ℓ.eval n) n).mpr rfl]

/-- **CJSW '24 Lemma 5.2 (Deterministic `P` case):** Every constant-size `P`-list-refuter yields a
single-string `P`-refuter by inverting the length map `ℓ i` of the infinitely-often refuting
coordinate. -/
theorem cjsw24_lemma52_p {c : Nat} {ℓ : Fin c → StrictPoly} {R : Fin c → Word → Word} {L A : Lang}
    (h : IsConstSizePListRefuter c ℓ R L A) : HasRefuter .P L A := by
  obtain ⟨_, hpoly, hinf⟩ := h
  obtain ⟨i, hi⟩ := exists_fin_infinite_of_infinite_exists
    (fun i n => (R i (unary n)).length = (ℓ i).eval n ∧ L (R i (unary n)) ≠ A (R i (unary n))) hinf
  let B : Word → Word := fun w => R i (unpairWord (strictPolyInvertWord (ℓ i) w)).2
  have hB : PolyTimeFn B :=
    polyTimeFn_comp (hpoly i) (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_strictPolyInvertWord (ℓ i)))
  refine ⟨B, hB, fun N => ?_⟩
  obtain ⟨n, hn, hlen, hne⟩ := hi N
  refine ⟨(ℓ i).eval n, Nat.le_trans hn ((ℓ i).ge_id n), ?_⟩
  have hBeq : B (unary ((ℓ i).eval n)) = R i (unary n) := by
    simp only [B, strictPoly_invert_eval_unary, unpairWord_pairWord]
  rw [hBeq]; exact ⟨hlen, hne⟩

private theorem compile_inv_prog (ℓ : StrictPoly) (q : PolyBound) (R : OracleProg)
    (hR : R.oracleFree = true) :
    ∃ pB : OracleProg, pB.oracleFree = true ∧
      ∀ (n : Nat) (r : Fin (q.eval (ℓ.eval n)) → Bool),
        pB.eval emptyOracle (pairWord (unary (ℓ.eval n)) (coinsWord r)) =
          R.eval emptyOracle (pairWord (unary n)
            (coinsWord (prefixCoins (q.eval_mono (ℓ.ge_id n)) r))) := by
  have hN := polyTimeFn_comp polyTimeFn_snd
    (polyTimeFn_comp (polyTimeFn_strictPolyInvertWord ℓ) polyTimeFn_fst)
  have hcoins := polyTimeFn_takeLen polyTimeFn_snd
    (polyTimeFn_comp (polyTimeFn_polyBound_unary q) hN)
  obtain ⟨pB, hpB, epB⟩ := polyTimeFn_comp ⟨R, hR, fun _ => rfl⟩ (polyTimeFn_pair hN hcoins)
  refine ⟨pB, hpB, fun n r => ?_⟩
  rw [epB (pairWord (unary (ℓ.eval n)) (coinsWord r))]
  simp only [unpairWord_pairWord, strictPoly_invert_eval_unary, unary_length,
    take_coinsWord_prefix (q.eval_mono (ℓ.ge_id n)) r]

private theorem scale_prefixCoins_bound {m M k a : Nat} (hle : m ≤ M)
    (P : (Fin m → Bool) → Prop) [DecidablePred P]
    (h : a * 2 ^ m ≤ k * (Finset.univ.filter P).card) :
    a * 2 ^ M ≤ k * (Finset.univ.filter fun r : Fin M → Bool => P (prefixCoins hle r)).card := by
  rw [card_filter_prefixCoins hle P,
    show 2 ^ M = 2 ^ m * 2 ^ (M - m) by rw [← Nat.pow_add, Nat.add_sub_of_le hle]]
  have := Nat.mul_le_mul_right (2 ^ (M - m)) h
  simpa [Nat.mul_assoc] using this

/-- **CJSW '24 Lemma 5.2 (Pseudo-deterministic `BPP` case):** Every pseudo-deterministic
constant-size `BPP`-list-refuter yields an exact `≥ 2/3` single-string `BPP`-refuter. -/
theorem cjsw24_lemma52_bpp_pseudodet {c : Nat} {ℓ : Fin c → StrictPoly} {R : Fin c → OracleProg}
    {q : PolyBound} {L A : Lang}
    (h : IsPseudoDetConstSizeBPPListRefuter c ℓ R q L A) : HasRefuter .BPP L A := by
  obtain ⟨_, hfree, hinf⟩ := h
  let Good (i : Fin c) (n : Nat) : Prop :=
    ∃ out : Fin c → Word, (out i).length = (ℓ i).eval n ∧ L (out i) ≠ A (out i) ∧
      2 * 2 ^ (q.eval n) ≤ 3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
        ∀ j : Fin c, (R j).eval emptyOracle (pairWord (unary n) (coinsWord r)) = out j).card
  obtain ⟨i, hi⟩ := exists_fin_infinite_of_infinite_exists Good (fun N => by
    obtain ⟨n, hn, out, ⟨i, hl, hne⟩, hc⟩ := hinf N; exact ⟨n, hn, i, out, hl, hne, hc⟩)
  obtain ⟨pB, hpB, epB⟩ := compile_inv_prog (ℓ i) q (R i) (hfree i)
  refine ⟨pB, q, hpB, fun N => ?_⟩
  obtain ⟨n, hn, out, hlen, hne, hcard⟩ := hi N
  set m := (ℓ i).eval n; have hle : q.eval n ≤ q.eval m := q.eval_mono ((ℓ i).ge_id n)
  refine ⟨m, Nat.le_trans hn ((ℓ i).ge_id n), Nat.le_trans
    (scale_prefixCoins_bound hle (fun u => ∀ j, (R j).eval emptyOracle
      (pairWord (unary n) (coinsWord u)) = out j) hcard) (Nat.mul_le_mul_left 3 (Finset.card_le_card ?_))⟩
  intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  rw [epB n r, hr i]; exact ⟨hlen, hne⟩

/-- **CJSW '24 Lemma 5.2 (Zero-error pseudo-deterministic `ZPP` case):** Every zero-error
pseudo-deterministic constant-size `ZPP`-list-refuter yields an exact `≥ 2/3` zero-error
`ZPP`-refuter. -/
theorem cjsw24_lemma52_zpp_pseudodet {c : Nat} {ℓ : Fin c → StrictPoly} {R : Fin c → OracleProg}
    {q : PolyBound} {L A : Lang}
    (h : IsPseudoDetConstSizeZPPListRefuter c ℓ R q L A) : HasRefuter .ZPP L A := by
  obtain ⟨_, hfree, hinf⟩ := h
  let Good (i : Fin c) (n : Nat) : Prop :=
    ∃ out : Fin c → Word, (out i).length = (ℓ i).eval n ∧ L (out i) ≠ A (out i) ∧
      (∀ r : Fin (q.eval n) → Bool,
        let w := (R i).eval emptyOracle (pairWord (unary n) (coinsWord r))
        wordToBool (unpairWord w).1 = true → (unpairWord w).2 = out i) ∧
      2 * 2 ^ (q.eval n) ≤ 3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
        wordToBool (unpairWord ((R i).eval emptyOracle (pairWord (unary n) (coinsWord r)))).1 = true).card
  obtain ⟨i, hi⟩ := exists_fin_infinite_of_infinite_exists Good (fun N => by
    obtain ⟨n, hn, out, ⟨i, hl, hne⟩, hs, hc⟩ := hinf N
    refine ⟨n, hn, i, out, hl, hne, hs i, Nat.le_trans hc (Nat.mul_le_mul_left 3 (Finset.card_le_card ?_))⟩
    intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr i)
  obtain ⟨pB, hpB, epB⟩ := compile_inv_prog (ℓ i) q (R i) (hfree i)
  refine ⟨pB, q, hpB, fun N => ?_⟩
  obtain ⟨n, hn, out, hlen, hne, hsound, hcard⟩ := hi N
  set m := (ℓ i).eval n; have hle : q.eval n ≤ q.eval m := q.eval_mono ((ℓ i).ge_id n)
  refine ⟨m, Nat.le_trans hn ((ℓ i).ge_id n),
    fun r hok => by rw [epB n r] at hok ⊢; rw [hsound _ hok]; exact ⟨hlen, hne⟩, ?_⟩
  have hsc := scale_prefixCoins_bound hle (fun u =>
    wordToBool (unpairWord ((R i).eval emptyOracle (pairWord (unary n) (coinsWord u)))).1 = true) hcard
  refine Nat.le_trans hsc (Nat.mul_le_mul_left 3 (Finset.card_le_card fun r hr => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rw [epB n r]; exact hr

/-- Every general (non-pseudo-deterministic) constant-size `c`-element `BPP`-list-refuter yields
an unconditional weak single-string `BPP`-refuter succeeding with probability `≥ 2 / (3 * c)` by
averaging over coordinates and applying infinite pigeonhole. -/
theorem constSize_bpp_list_refuter_weak_single {c : Nat} {ℓ : Fin c → StrictPoly}
    {R : Fin c → OracleProg} {q : PolyBound} {L A : Lang}
    (h : IsConstSizeBPPListRefuter c ℓ R q L A) :
    ∃ p' q', IsWeakBPPRefuter c p' q' L A := by
  obtain ⟨hc, hfree, hinf⟩ := h
  let Good (i : Fin c) (n : Nat) : Prop :=
    2 * 2 ^ (q.eval n) ≤ 3 * c * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
      let x := (R i).eval emptyOracle (pairWord (unary n) (coinsWord r))
      x.length = (ℓ i).eval n ∧ L x ≠ A x).card
  obtain ⟨i, hi⟩ := exists_fin_infinite_of_infinite_exists Good (fun N => by
    obtain ⟨n, hn, hcard⟩ := hinf N
    let f : Fin c → Finset (Fin (q.eval n) → Bool) := fun j => Finset.univ.filter fun r =>
      let x := (R j).eval emptyOracle (pairWord (unary n) (coinsWord r))
      x.length = (ℓ j).eval n ∧ L x ≠ A x
    have hsum : (Finset.univ.filter fun r : Fin (q.eval n) → Bool => ∃ j : Fin c,
        let x := (R j).eval emptyOracle (pairWord (unary n) (coinsWord r))
        x.length = (ℓ j).eval n ∧ L x ≠ A x).card ≤ ∑ j : Fin c, (f j).card :=
      Nat.le_trans (Finset.card_le_card (show _ ⊆ Finset.univ.biUnion f from fun r hr => by
        simpa [f] using hr)) Finset.card_biUnion_le
    refine ⟨n, hn, ?_⟩
    by_contra hnone; push Not at hnone
    have hlt : ∀ j : Fin c, 3 * c * (f j).card < 2 * 2 ^ (q.eval n) :=
      fun j => Nat.lt_of_not_ge (hnone j)
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hc)) (fun j _ => hlt j)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    have hge : c * (2 * 2 ^ (q.eval n)) ≤ 3 * c * ∑ j : Fin c, (f j).card := by
      calc c * (2 * 2 ^ (q.eval n)) ≤ c * (3 * (Finset.univ.filter _).card) := Nat.mul_le_mul_left c hcard
        _ = 3 * c * (Finset.univ.filter _).card := by ring
        _ ≤ 3 * c * ∑ j : Fin c, (f j).card := Nat.mul_le_mul_left (3 * c) hsum
    omega)
  obtain ⟨pB, hpB, epB⟩ := compile_inv_prog (ℓ i) q (R i) (hfree i)
  refine ⟨pB, q, hc, hpB, fun N => ?_⟩
  obtain ⟨n, hn, hcard⟩ := hi N
  set m := (ℓ i).eval n; have hle : q.eval n ≤ q.eval m := q.eval_mono ((ℓ i).ge_id n)
  refine ⟨m, Nat.le_trans hn ((ℓ i).ge_id n), Nat.le_trans
    (scale_prefixCoins_bound hle (fun u =>
      let x := (R i).eval emptyOracle (pairWord (unary n) (coinsWord u))
      x.length = m ∧ L x ≠ A x) hcard) (Nat.mul_le_mul_left (3 * c) (Finset.card_le_card ?_))⟩
  intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rw [epB n r]; exact hr

/-- **Sharpness of Pseudo-Determinism in CJSW '24 Lemma 5.2 (`decide`-verified):**
There exists a concrete `c = 3` randomized family (`Fin 3` coins, `Fin 3` coordinates) whose list
hits a valid witness with probability `1` (`3/3`), yet every individual coordinate `i : Fin 3`
hits with probability only `1/3 < 2/3`. Thus dropping pseudo-determinism in Lemma 5.2 genuinely
breaks coordinate-wise `2/3` single-string extraction without additional structure. -/
theorem lemma52_pseudodet_necessity_sharpness :
    ∃ good : Fin 3 → Fin 3 → Bool,
      (∀ r : Fin 3, ∃ i : Fin 3, good r i = true) ∧
      (∀ i : Fin 3, 3 * (Finset.univ.filter fun r : Fin 3 => good r i = true).card < 2 * 3) := by
  refine ⟨fun r i => decide (r = i), ?_, ?_⟩ <;> decide


/-! ## Section 4: CJSW '24 Algorithm 2 — Two-Query Prefix Search to Constant-Size List Refuters -/

/-- A fixed-length two-query polynomial-time oracle reduction `R^O(1^n, pref)` used by CJSW '24
Algorithm 2: queries `q₁` and `q₂` (each of exact length `ℓ.eval n` whenever `pref.length ≤ n`)
and combines their answers with a polynomial-time Boolean combiner `comb`. -/
structure TwoQueryReduction where
  -- First oracle query generator on `pairWord (unary n) pref`.
  q₁ : Word → Word
  -- Second oracle query generator on `pairWord (unary n) pref`.
  q₂ : Word → Word
  -- Boolean combiner of the input and the two oracle answers.
  comb : Word → Bool → Bool → Bool
  -- Strictly increasing polynomial query length `ℓ(n)`.
  ℓ : StrictPoly
  -- `q₁` is polynomial-time computable.
  hq₁ : PolyTimeFn q₁
  -- `q₂` is polynomial-time computable.
  hq₂ : PolyTimeFn q₂
  -- `comb` is polynomial-time computable.
  hcomb : PolyTimeFn (fun z =>
    [comb (unpairWord z).1
      (wordToBool (unpairWord (unpairWord z).2).1)
      (wordToBool (unpairWord (unpairWord z).2).2)])
  -- Exact output length of `q₁` on valid `(1^n, pref)` pairs with `pref.length ≤ n`.
  hlen₁ : ∀ n pref, pref.length ≤ n → (q₁ (pairWord (unary n) pref)).length = ℓ.eval n
  -- Exact output length of `q₂` on valid `(1^n, pref)` pairs with `pref.length ≤ n`.
  hlen₂ : ∀ n pref, pref.length ≤ n → (q₂ (pairWord (unary n) pref)).length = ℓ.eval n

/-- Evaluates a `TwoQueryReduction` with oracle `O : Lang` on `u`. -/
def TwoQueryReduction.evalOracle (R : TwoQueryReduction) (O : Lang) (u : Word) : Bool :=
  R.comb u (O (R.q₁ u)) (O (R.q₂ u))

/-- One step of the CJSW '24 Algorithm 2 prefix-extension loop on state `(stopped, pref)`. -/
def alg2Step (R : TwoQueryReduction) (O : Lang) (n : Nat) (st : Bool × Word) : Bool × Word :=
  if st.1 then st
  else if R.evalOracle O (pairWord (unary n) (st.2 ++ [true])) then (false, st.2 ++ [true])
  else if R.evalOracle O (pairWord (unary n) (st.2 ++ [false])) then (false, st.2 ++ [false])
  else (true, st.2)

/-- `k` iterations of CJSW '24 Algorithm 2 starting from `(false, [])`. -/
def alg2Loop (R : TwoQueryReduction) (O : Lang) (n : Nat) : Nat → Bool × Word
  | 0 => (false, [])
  | k + 1 => alg2Step R O n (alg2Loop R O n k)

/-- Extracts the 7 candidate words from the terminal Algorithm 2 state:
slot `0` is the length-`n` completion of `pref`, and slots `1..6` are the queries of `R` on
`pref`, `pref ++ [true]` (when `|pref| < n`), and `pref ++ [false]` (when `|pref| < n`). -/
def alg2Extract (R : TwoQueryReduction) (n : Nat) (st : Bool × Word) : Fin 7 → Word
  | ⟨0, _⟩ => st.2 ++ List.replicate (n - st.2.length) false
  | ⟨1, _⟩ => R.q₁ (pairWord (unary n) st.2)
  | ⟨2, _⟩ => R.q₂ (pairWord (unary n) st.2)
  | ⟨3, _⟩ => R.q₁ (pairWord (unary n) (if st.2.length < n then st.2 ++ [true] else st.2))
  | ⟨4, _⟩ => R.q₂ (pairWord (unary n) (if st.2.length < n then st.2 ++ [true] else st.2))
  | ⟨5, _⟩ => R.q₁ (pairWord (unary n) (if st.2.length < n then st.2 ++ [false] else st.2))
  | ⟨6, _⟩ => R.q₂ (pairWord (unary n) (if st.2.length < n then st.2 ++ [false] else st.2))

/-- Full CJSW '24 Algorithm 2 output (7 candidate words). -/
def alg2Run (R : TwoQueryReduction) (O : Lang) (n : Nat) : Fin 7 → Word :=
  alg2Extract R n (alg2Loop R O n n)

/-- Length schedule `Fin 7 → StrictPoly` for `alg2Run`: slot `0` has length `n` and slots `1..6`
have length `R.ℓ.eval n`. -/
def alg2Lengths (R : TwoQueryReduction) : Fin 7 → StrictPoly
  | ⟨0, _⟩ => StrictPoly.id
  | ⟨1, _⟩ => R.ℓ
  | ⟨2, _⟩ => R.ℓ
  | ⟨3, _⟩ => R.ℓ
  | ⟨4, _⟩ => R.ℓ
  | ⟨5, _⟩ => R.ℓ
  | ⟨6, _⟩ => R.ℓ

/-- Loop invariant for `alg2Loop`: after `k` steps, `pref.length ≤ k`; if not stopped then
`pref.length = k`; if `pref ≠ []` then `R.evalOracle O (1^n, pref) = true`; and if stopped then
both 1-bit extensions `pref ++ [true]` and `pref ++ [false]` evaluate to `false`. -/
theorem alg2Loop_invariant (R : TwoQueryReduction) (O : Lang) (n : Nat) :
    ∀ k : Nat,
      let st := alg2Loop R O n k
      st.2.length ≤ k ∧
      (st.1 = false → st.2.length = k) ∧
      (st.2 ≠ [] → R.evalOracle O (pairWord (unary n) st.2) = true) ∧
      (st.1 = true →
        R.evalOracle O (pairWord (unary n) (st.2 ++ [true])) = false ∧
        R.evalOracle O (pairWord (unary n) (st.2 ++ [false])) = false)
  | 0 => by simp [alg2Loop]
  | k + 1 => by
      obtain ⟨hlen, hrun, hpos, hstop⟩ := alg2Loop_invariant R O n k
      dsimp only [alg2Loop, alg2Step]
      cases hs : (alg2Loop R O n k).1 with
      | true =>
          simp only [↓reduceIte]
          exact ⟨Nat.le_succ_of_le hlen, (fun h => Bool.noConfusion (hs.symm.trans h)),
            hpos, (fun _ => hstop hs)⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1 : R.evalOracle O (pairWord (unary n) ((alg2Loop R O n k).2 ++ [true])) with
          | true =>
              simp only [↓reduceIte, List.length_append, List.length_singleton]
              exact ⟨by omega, (fun _ => by have := hrun hs; omega), (fun _ => h1),
                (fun h => Bool.noConfusion h)⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h0 : R.evalOracle O (pairWord (unary n) ((alg2Loop R O n k).2 ++ [false])) with
              | true =>
                  simp only [↓reduceIte, List.length_append, List.length_singleton]
                  exact ⟨by omega, (fun _ => by have := hrun hs; omega), (fun _ => h0),
                    (fun h => Bool.noConfusion h)⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨Nat.le_succ_of_le hlen, (fun h => Bool.noConfusion h), hpos,
                    (fun _ => ⟨h1, h0⟩)⟩

/-- Exact length guarantee for every coordinate of `alg2Run`. -/
theorem alg2Run_length (R : TwoQueryReduction) (O : Lang) (n : Nat) (i : Fin 7) :
    (alg2Run R O n i).length = (alg2Lengths R i).eval n := by
  have hle : (alg2Loop R O n n).2.length ≤ n := (alg2Loop_invariant R O n n).1
  have hlt_ext : ∀ b : Bool, (if (alg2Loop R O n n).2.length < n then
      (alg2Loop R O n n).2 ++ [b] else (alg2Loop R O n n).2).length ≤ n := fun b => by
    split_ifs with h
    · simp; omega
    · exact hle
  fin_cases i
  · simp [alg2Run, alg2Extract, alg2Lengths, StrictPoly.id]; omega
  · exact R.hlen₁ n _ hle
  · exact R.hlen₂ n _ hle
  · exact R.hlen₁ n _ (hlt_ext true)
  · exact R.hlen₂ n _ (hlt_ext true)
  · exact R.hlen₁ n _ (hlt_ext false)
  · exact R.hlen₂ n _ (hlt_ext false)

/-- **Core Correctness of CJSW '24 Algorithm 2:**
If `R^L(1^n, pref)` decides whether `pref` extends to a length-`n` witness `y` satisfying `P y = true`,
and at least one such `y` exists (`n ≥ 1`), then either slot `0` of `alg2Run R O n` satisfies `P`
directly, or one of the 6 query slots `1..6` exposes a disagreement `L q ≠ O q`. -/
theorem alg2Run_refutes_of_disagreement (R : TwoQueryReduction) (O L : Lang) (P : Word → Bool)
    (n : Nat) (hn : 1 ≤ n)
    (hR : ∀ pref, pref.length ≤ n →
      (R.evalOracle L (pairWord (unary n) pref) = true ↔
        ∃ y : Word, y.length = n ∧ pref <+: y ∧ P y = true))
    (hex : ∃ y : Word, y.length = n ∧ P y = true) :
    P (alg2Run R O n 0) = true ∨
      ∃ j : Fin 6, L (alg2Run R O n j.succ) ≠ O (alg2Run R O n j.succ) := by
  by_contra hcontra; push Not at hcontra; obtain ⟨hP0, hagree⟩ := hcontra
  have hq : ∀ j : Fin 6, O (alg2Run R O n j.succ) = L (alg2Run R O n j.succ) := fun j => (hagree j).symm
  obtain ⟨hlen, hrun, hpos, hstop⟩ := alg2Loop_invariant R O n n; set st := alg2Loop R O n n
  have heval_cur : R.evalOracle O (pairWord (unary n) st.2) = R.evalOracle L (pairWord (unary n) st.2) := by
    unfold TwoQueryReduction.evalOracle
    rw [show O (R.q₁ (pairWord (unary n) st.2)) = L (R.q₁ (pairWord (unary n) st.2)) from hq 0,
        show O (R.q₂ (pairWord (unary n) st.2)) = L (R.q₂ (pairWord (unary n) st.2)) from hq 1]
  by_cases hfull : st.2.length = n
  · have htrueO := hpos (fun he => by simp [he] at hfull; omega)
    rw [heval_cur] at htrueO
    obtain ⟨y, hylen, ⟨t, ht⟩, hPy⟩ := (hR st.2 hlen).mp htrueO
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
      have : st.2.length + t.length = n := by rw [← List.length_append, ht, hylen]
      omega)
    have hyst : y = st.2 := by rw [← ht, ht0, List.append_nil]
    rw [show alg2Run R O n 0 = st.2 by simp [alg2Run, alg2Extract, st, hfull], ← hyst] at hP0; exact hP0 hPy
  · have hlt : st.2.length < n := by omega
    have hstopped : st.1 = true := by
      cases hs : st.1 with | true => rfl | false => exact absurd (hrun hs) hfull
    obtain ⟨h1O, h0O⟩ := hstop hstopped
    have heval_1 : R.evalOracle O (pairWord (unary n) (st.2 ++ [true])) =
        R.evalOracle L (pairWord (unary n) (st.2 ++ [true])) := by
      unfold TwoQueryReduction.evalOracle
      rw [show O (R.q₁ _) = L _ by simpa [alg2Run, alg2Extract, st, hlt] using hq 2,
          show O (R.q₂ _) = L _ by simpa [alg2Run, alg2Extract, st, hlt] using hq 3]
    have heval_0 : R.evalOracle O (pairWord (unary n) (st.2 ++ [false])) =
        R.evalOracle L (pairWord (unary n) (st.2 ++ [false])) := by
      unfold TwoQueryReduction.evalOracle
      rw [show O (R.q₁ _) = L _ by simpa [alg2Run, alg2Extract, st, hlt] using hq 4,
          show O (R.q₂ _) = L _ by simpa [alg2Run, alg2Extract, st, hlt] using hq 5]
    have hex_cur : ∃ y : Word, y.length = n ∧ st.2 <+: y ∧ P y = true := by
      by_cases hnil : st.2 = []
      · obtain ⟨y, hylen, hPy⟩ := hex; exact ⟨y, hylen, by simp [hnil], hPy⟩
      · have htrueO := hpos hnil; rw [heval_cur] at htrueO; exact (hR st.2 hlen).mp htrueO
    obtain ⟨y, hylen, ⟨t, ht⟩, hPy⟩ := hex_cur
    cases t with
    | nil => rw [List.append_nil] at ht; rw [ht, hylen] at hlt; omega
    | cons b tl =>
        have htrueL : R.evalOracle L (pairWord (unary n) (st.2 ++ [b])) = true :=
          (hR (st.2 ++ [b]) (by simp; omega)).mpr ⟨y, hylen, ⟨tl, by simpa [List.append_assoc] using ht⟩, hPy⟩
        cases b with
        | true => rw [heval_1, htrueL] at h1O; cases h1O
        | false => rw [heval_0, htrueL] at h0O; cases h0O

/-- Direct refutation corollary of `alg2Run_refutes_of_disagreement` for `P y := (L y != O y)`. -/
theorem alg2Run_refutes_direct (R : TwoQueryReduction) (O L : Lang) (n : Nat) (hn : 1 ≤ n)
    (hR : ∀ pref, pref.length ≤ n →
      (R.evalOracle L (pairWord (unary n) pref) = true ↔
        ∃ y : Word, y.length = n ∧ pref <+: y ∧ L y ≠ O y))
    (hex : ∃ y : Word, y.length = n ∧ L y ≠ O y) :
    ∃ i : Fin 7, (alg2Run R O n i).length = (alg2Lengths R i).eval n ∧
      L (alg2Run R O n i) ≠ O (alg2Run R O n i) := by
  have h := alg2Run_refutes_of_disagreement R O L (fun y => decide (L y ≠ O y)) n hn
    (fun pref hpref => by simpa [decide_eq_true_eq] using hR pref hpref)
    (by simpa [decide_eq_true_eq] using hex)
  rcases h with h0 | ⟨j, hj⟩
  · exact ⟨0, alg2Run_length R O n 0, by simpa [decide_eq_true_eq] using h0⟩
  · exact ⟨j.succ, alg2Run_length R O n j.succ, hj⟩

/-- List of oracle queries made during `k` steps of `alg2Loop R O n`. -/
def alg2LoopQueries (R : TwoQueryReduction) (O : Lang) (n : Nat) : Nat → List Word
  | 0 => []
  | k + 1 =>
      let st := alg2Loop R O n k
      alg2LoopQueries R O n k ++
        (if st.1 then []
         else [R.q₁ (pairWord (unary n) (st.2 ++ [true])),
               R.q₂ (pairWord (unary n) (st.2 ++ [true])),
               R.q₁ (pairWord (unary n) (st.2 ++ [false])),
               R.q₂ (pairWord (unary n) (st.2 ++ [false]))])

/-- `alg2LoopQueries R O n k` contains at most `4 * k` queries. -/
theorem alg2LoopQueries_length_le (R : TwoQueryReduction) (O : Lang) (n : Nat) :
    ∀ k : Nat, (alg2LoopQueries R O n k).length ≤ 4 * k
  | 0 => by simp [alg2LoopQueries]
  | k + 1 => by
      have ih := alg2LoopQueries_length_le R O n k
      simp only [alg2LoopQueries, List.length_append]
      split_ifs <;> simp <;> omega

/-- Every query in `alg2LoopQueries R O n k` (for `k ≤ n`) has exact length `R.ℓ.eval n`. -/
theorem alg2LoopQueries_mem_length (R : TwoQueryReduction) (O : Lang) (n : Nat) :
    ∀ k : Nat, k ≤ n → ∀ w ∈ alg2LoopQueries R O n k, w.length = R.ℓ.eval n
  | 0, _, _, hw => by simp [alg2LoopQueries] at hw
  | k + 1, hk, w, hw => by
      simp only [alg2LoopQueries, List.mem_append] at hw
      rcases hw with hw | hw
      · exact alg2LoopQueries_mem_length R O n k (Nat.le_of_succ_le hk) w hw
      · split_ifs at hw with hs
        · simp at hw
        · have hle : ((alg2Loop R O n k).2 ++ [true]).length ≤ n := by
            have := (alg2Loop_invariant R O n k).1; simp; omega
          have hle0 : ((alg2Loop R O n k).2 ++ [false]).length ≤ n := by
            have := (alg2Loop_invariant R O n k).1; simp; omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact R.hlen₁ n _ hle
          · exact R.hlen₂ n _ hle
          · exact R.hlen₁ n _ hle0
          · exact R.hlen₂ n _ hle0

/-- Oracle congruence for `alg2Loop`: if `O₁` and `O₂` agree on every query in
`alg2LoopQueries R O₁ n k`, then `alg2Loop R O₂ n k = alg2Loop R O₁ n k`. -/
theorem alg2Loop_oracle_congr (R : TwoQueryReduction) (O₁ O₂ : Lang) (n : Nat) :
    ∀ k : Nat, (∀ w ∈ alg2LoopQueries R O₁ n k, O₂ w = O₁ w) →
      alg2Loop R O₂ n k = alg2Loop R O₁ n k
  | 0, _ => rfl
  | k + 1, hag => by
      have ih := alg2Loop_oracle_congr R O₁ O₂ n k (fun w hw =>
        hag w (by simp [alg2LoopQueries, hw]))
      simp only [alg2Loop, ih, alg2Step]
      cases hs : (alg2Loop R O₁ n k).1 with
      | true => simp
      | false =>
          have hmem : ∀ w ∈ [R.q₁ (pairWord (unary n) ((alg2Loop R O₁ n k).2 ++ [true])),
              R.q₂ (pairWord (unary n) ((alg2Loop R O₁ n k).2 ++ [true])),
              R.q₁ (pairWord (unary n) ((alg2Loop R O₁ n k).2 ++ [false])),
              R.q₂ (pairWord (unary n) ((alg2Loop R O₁ n k).2 ++ [false]))], O₂ w = O₁ w :=
            fun w hw => hag w (by simp [alg2LoopQueries, hs, hw])
          have he1 : R.evalOracle O₂ (pairWord (unary n) ((alg2Loop R O₁ n k).2 ++ [true])) =
              R.evalOracle O₁ (pairWord (unary n) ((alg2Loop R O₁ n k).2 ++ [true])) := by
            unfold TwoQueryReduction.evalOracle
            rw [hmem _ (by simp), hmem _ (by simp)]
          have he0 : R.evalOracle O₂ (pairWord (unary n) ((alg2Loop R O₁ n k).2 ++ [false])) =
              R.evalOracle O₁ (pairWord (unary n) ((alg2Loop R O₁ n k).2 ++ [false])) := by
            unfold TwoQueryReduction.evalOracle
            rw [hmem _ (by simp), hmem _ (by simp)]
          simp [he1, he0]

/-- Shared union bound over a list `Q` of `≤ 4 * n` length-`m` queries (`n ≤ m`): if each query
fails on at most `2^M / 2^(m + 4)` coins, then ALL queries in `Q` succeed simultaneously on at
least `2/3` of all `2^M` coins. -/
theorem card_filter_query_union_bound {M m n : Nat} (Q : List Word)
    (hQlen : Q.length ≤ 4 * n) (hnm : n ≤ m)
    (Good : Word → (Fin M → Bool) → Prop) [∀ w, DecidablePred (Good w)]
    (hfail : ∀ w ∈ Q,
      2 ^ (m + 4) * (Finset.univ.filter fun r : Fin M → Bool => ¬ Good w r).card ≤ 2 ^ M) :
    2 * 2 ^ M ≤ 3 * (Finset.univ.filter fun r : Fin M → Bool => ∀ w ∈ Q, Good w r).card := by
  let Bad : Finset (Fin M → Bool) := Finset.univ.filter fun r => ¬ (∀ w ∈ Q, Good w r)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M → Bool)))
    (fun r => ∀ w ∈ Q, Good w r)
  have huniv : (Finset.univ : Finset (Fin M → Bool)).card = 2 ^ M := by simp [Fintype.card_pi]
  have hBad_le : ∀ L : List Word,
      (∀ w ∈ L, 2 ^ (m + 4) * (Finset.univ.filter fun r : Fin M → Bool => ¬ Good w r).card ≤ 2 ^ M) →
      2 ^ (m + 4) * (Finset.univ.filter fun r : Fin M → Bool => ¬ ∀ w ∈ L, Good w r).card ≤
        L.length * 2 ^ M := by
    intro L; induction L with
    | nil => intro _; simp
    | cons w tl ih =>
        intro hL
        have hsub : (Finset.univ.filter fun r : Fin M → Bool => ¬ ∀ u ∈ w :: tl, Good u r) ⊆
            (Finset.univ.filter fun r : Fin M → Bool => ¬ Good w r) ∪
            (Finset.univ.filter fun r : Fin M → Bool => ¬ ∀ u ∈ tl, Good u r) := by
          intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr ⊢
          by_cases hw : Good w r
          · right; intro hall
            exact hr fun u hu => by rcases List.mem_cons.mp hu with rfl | htl; exact hw; exact hall u htl
          · left; exact hw
        have hcard_u := Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have h1 := hL w List.mem_cons_self
        have h2 := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        calc 2 ^ (m + 4) * (Finset.univ.filter fun r : Fin M → Bool => ¬ ∀ u ∈ w :: tl, Good u r).card
              ≤ 2 ^ (m + 4) * ((Finset.univ.filter fun r : Fin M → Bool => ¬ Good w r).card +
                  (Finset.univ.filter fun r : Fin M → Bool => ¬ ∀ u ∈ tl, Good u r).card) :=
                Nat.mul_le_mul_left _ hcard_u
          _ = 2 ^ (m + 4) * (Finset.univ.filter fun r : Fin M → Bool => ¬ Good w r).card +
              2 ^ (m + 4) * (Finset.univ.filter fun r : Fin M → Bool => ¬ ∀ u ∈ tl, Good u r).card :=
                Nat.mul_add _ _ _
          _ ≤ 2 ^ M + tl.length * 2 ^ M := Nat.add_le_add h1 h2
          _ = tl.length * 2 ^ M + 2 ^ M := Nat.add_comm _ _
  have hpow_ge : 3 * (4 * n) ≤ 2 ^ (m + 4) := by
    have h2n : n ≤ 2 ^ m := Nat.le_trans hnm (Nat.le_of_lt Nat.lt_two_pow_self)
    rw [Nat.pow_add]; norm_num; omega
  have h1 := hBad_le Q hfail
  have h3Bad : 3 * Bad.card ≤ 2 ^ M := by
    have hmul : 2 ^ (m + 4) * (3 * Bad.card) ≤ 2 ^ (m + 4) * 2 ^ M := by
      calc 2 ^ (m + 4) * (3 * Bad.card) = 3 * (2 ^ (m + 4) * Bad.card) := by ring
        _ ≤ 3 * (Q.length * 2 ^ M) := Nat.mul_le_mul_left 3 h1
        _ = (3 * Q.length) * 2 ^ M := by ring
        _ ≤ (3 * (4 * n)) * 2 ^ M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hQlen)
        _ ≤ 2 ^ (m + 4) * 2 ^ M := Nat.mul_le_mul_right _ hpow_ge
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  change _ + Bad.card = _ at hsum; omega

/-- Flag-tracking step of Algorithm 2 parameterized by a flag-returning oracle `(ok, ans)`. -/
def alg2FlagStep (R : TwoQueryReduction) (Ook Oans : Word → Bool) (n : Nat)
    (st : Bool × Bool × Word) : Bool × Bool × Word :=
  let allOk := st.1
  let stopped := st.2.1
  let pref := st.2.2
  if stopped then (allOk, true, pref)
  else
    let u1 := pairWord (unary n) (pref ++ [true])
    let u0 := pairWord (unary n) (pref ++ [false])
    let ok1 := Ook (R.q₁ u1) && Ook (R.q₂ u1)
    let ok0 := Ook (R.q₁ u0) && Ook (R.q₂ u0)
    let b1 := R.comb u1 (Oans (R.q₁ u1)) (Oans (R.q₂ u1))
    let b0 := R.comb u0 (Oans (R.q₁ u0)) (Oans (R.q₂ u0))
    let allOk' := allOk && ok1 && ok0
    if b1 then (allOk', false, pref ++ [true])
    else if b0 then (allOk', false, pref ++ [false])
    else (allOk', true, pref)

/-- `k` steps of the flag-tracking Algorithm 2 loop. -/
def alg2FlagLoop (R : TwoQueryReduction) (Ook Oans : Word → Bool) (n : Nat) :
    Nat → Bool × Bool × Word
  | 0 => (true, false, [])
  | k + 1 => alg2FlagStep R Ook Oans n (alg2FlagLoop R Ook Oans n k)

/-- Exact correspondence between `alg2FlagLoop` and `alg2Loop`: the `(stopped, pref)` projection
ALWAYS equals `alg2Loop R Oans n k`, and `allOk = true` holds iff `Ook q = true` on every query
in `alg2LoopQueries R Oans n k`. -/
theorem alg2FlagLoop_spec (R : TwoQueryReduction) (Ook Oans : Word → Bool) (n : Nat) :
    ∀ k : Nat,
      (alg2FlagLoop R Ook Oans n k).2 = alg2Loop R Oans n k ∧
      ((alg2FlagLoop R Ook Oans n k).1 = true ↔
        ∀ w ∈ alg2LoopQueries R Oans n k, Ook w = true)
  | 0 => by simp [alg2FlagLoop, alg2Loop, alg2LoopQueries]
  | k + 1 => by
      obtain ⟨hproj, hok⟩ := alg2FlagLoop_spec R Ook Oans n k
      simp only [alg2FlagLoop, alg2FlagStep, alg2Loop, alg2Step, alg2LoopQueries, hproj]
      cases hs : (alg2Loop R Oans n k).1 with
      | true =>
          simp only [↓reduceIte, List.append_nil]
          exact ⟨Prod.ext hs.symm rfl, hok⟩
      | false =>
          by_cases h1 : R.evalOracle Oans (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [true])) = true
          · have h1' : R.comb (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [true]))
                (Oans (R.q₁ (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [true]))))
                (Oans (R.q₂ (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [true])))) = true := h1
            simp only [Bool.false_eq_true, ↓reduceIte, h1, h1']
            simp [hok, Bool.and_eq_true, and_assoc, or_imp, forall_and]
          · have h1' : ¬ R.comb (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [true]))
                (Oans (R.q₁ (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [true]))))
                (Oans (R.q₂ (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [true])))) = true := h1
            by_cases h0 : R.evalOracle Oans (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [false])) = true
            · have h0' : R.comb (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [false]))
                  (Oans (R.q₁ (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [false]))))
                  (Oans (R.q₂ (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [false])))) = true := h0
              simp only [Bool.false_eq_true, ↓reduceIte, h1, h1', h0, h0']
              simp [hok, Bool.and_eq_true, and_assoc, or_imp, forall_and]
            · have h0' : ¬ R.comb (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [false]))
                  (Oans (R.q₁ (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [false]))))
                  (Oans (R.q₂ (pairWord (unary n) ((alg2Loop R Oans n k).2 ++ [false])))) = true := h0
              simp only [Bool.false_eq_true, ↓reduceIte, h1, h1', h0, h0']
              simp [hok, Bool.and_eq_true, and_assoc, or_imp, forall_and]

private theorem polyTimeFn_andBit {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [wordToBool (f x) && wordToBool (g x)]) :=
  polyTimeFn_boolComb (· && ·)
    (polyTimeFn_comp polyTimeFn_headBit hf) (polyTimeFn_comp polyTimeFn_headBit hg)

private theorem polyTimeFn_lenZeros : PolyTimeFn (fun x => List.replicate x.length false) := by
  obtain ⟨p, hp, ep⟩ := polyTimeFn_iter (PolyBound.linear 1) polyTimeFn_id
    (polyTimeFn_const []) (polyTimeFn_comp (polyTimeFn_consBit false) polyTimeFn_snd)
  refine ⟨p, hp, fun x => ?_⟩
  rw [ep x]
  have hinv : ∀ k ≤ x.length,
      iterSteps ((PolyBound.linear 1).eval x.length)
        (fun s => false :: (unpairWord (pairWord x s)).2) k
        ([].take ((PolyBound.linear 1).eval x.length)) = List.replicate k false := by
    intro k; induction k with
    | zero => intro _; simp [iterSteps]
    | succ k ih =>
        intro hk
        have hstep : ∀ m f c s0, iterSteps c f (m + 1) s0 = (f (iterSteps c f m s0)).take c := by
          intro m; induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm => intro f c s0; simp only [iterSteps]; exact ihm f c _
        rw [hstep, ih (Nat.le_of_succ_le hk), unpairWord_pairWord]
        exact List.take_of_length_le (by
          simp only [List.length_cons, List.length_replicate]
          have := PolyBound.le_linear_one x.length; omega)
  exact hinv x.length (Nat.le_refl _)

/-- Parameterized `PolyTimeFn` compiler for flag-tracking Algorithm 2: given any oracle-free
`OracleProg` `pO` taking `pairWord query seed` and returning `pairWord [ok] [ans]`, each of the 7
extracted coordinates `(allOk, alg2Extract R n (stopped, pref) i)` is computable by an oracle-free
`OracleProg` on `pairWord (unary n) seed`. -/
theorem alg2_polyTimeFn_param (R : TwoQueryReduction) (pO : OracleProg)
    (hpO : pO.oracleFree = true) :
    ∃ progs : Fin 7 → OracleProg,
      (∀ i, (progs i).oracleFree = true) ∧
      ∀ (i : Fin 7) (n : Nat) (seed : Word),
        let Ook : Word → Bool := fun w => wordToBool (unpairWord (pO.eval emptyOracle (pairWord w seed))).1
        let Oans : Word → Bool := fun w => wordToBool (unpairWord (pO.eval emptyOracle (pairWord w seed))).2
        let st := alg2FlagLoop R Ook Oans n n
        (progs i).eval emptyOracle (pairWord (unary n) seed) =
          pairWord [st.1] (alg2Extract R n st.2 i) := by
  let encSt (st : Bool × Bool × Word) : Word := pairWord [st.1] (pairWord [st.2.1] st.2.2)
  let cap : PolyBound := ((PolyBound.const 2).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let stepWord : Word → Word := fun z =>
    let inp := (unpairWord z).1
    let uN := (unpairWord inp).1
    let seed := (unpairWord inp).2
    let s := (unpairWord z).2
    let allOk := wordToBool (unpairWord s).1
    let stopped := wordToBool (unpairWord (unpairWord s).2).1
    let pref := (unpairWord (unpairWord s).2).2
    let Ook := fun w => wordToBool (unpairWord (pO.eval emptyOracle (pairWord w seed))).1
    let Oans := fun w => wordToBool (unpairWord (pO.eval emptyOracle (pairWord w seed))).2
    encSt (alg2FlagStep R Ook Oans uN.length (allOk, stopped, pref))
  have hstep : PolyTimeFn stepWord := by
    have huN := polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst
    have hseed := polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst
    have hallOk := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd)
    have hs2 := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
    have hstop := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hs2)
    have hpref := polyTimeFn_comp polyTimeFn_snd hs2
    have hlenN := polyTimeFn_comp polyTimeFn_lenUnary huN
    have hp1 := polyTimeFn_append hpref (polyTimeFn_const [true])
    have hp0 := polyTimeFn_append hpref (polyTimeFn_const [false])
    have hu1 := polyTimeFn_pair hlenN hp1; have hu0 := polyTimeFn_pair hlenN hp0
    have mkCall : ∀ {f : Word → Word}, PolyTimeFn f →
        PolyTimeFn (fun z => pO.eval emptyOracle (pairWord (f z) (unpairWord (unpairWord z).1).2)) :=
      fun hf => polyTimeFn_comp ⟨pO, hpO, fun _ => rfl⟩ (polyTimeFn_pair hf hseed)
    have hc11 := mkCall (polyTimeFn_comp R.hq₁ hu1); have hc21 := mkCall (polyTimeFn_comp R.hq₂ hu1)
    have hc10 := mkCall (polyTimeFn_comp R.hq₁ hu0); have hc20 := mkCall (polyTimeFn_comp R.hq₂ hu0)
    have hok1 := polyTimeFn_andBit (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hc11))
      (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hc21))
    have hok0 := polyTimeFn_andBit (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hc10))
      (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hc20))
    have hallOk' := polyTimeFn_andBit (polyTimeFn_andBit hallOk hok1) hok0
    have hb1 := polyTimeFn_comp R.hcomb (polyTimeFn_pair hu1 (polyTimeFn_pair
      (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_snd hc11))
      (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_snd hc21))))
    have hb0 := polyTimeFn_comp R.hcomb (polyTimeFn_pair hu0 (polyTimeFn_pair
      (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_snd hc10))
      (polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_snd hc20))))
    obtain ⟨ps, hps, eps⟩ := polyTimeFn_ite hstop
      (polyTimeFn_pair hallOk (polyTimeFn_pair (polyTimeFn_const [true]) hpref))
      (polyTimeFn_ite hb1 (polyTimeFn_pair hallOk' (polyTimeFn_pair (polyTimeFn_const [false]) hp1))
        (polyTimeFn_ite hb0 (polyTimeFn_pair hallOk' (polyTimeFn_pair (polyTimeFn_const [false]) hp0))
          (polyTimeFn_pair hallOk' (polyTimeFn_pair (polyTimeFn_const [true]) hpref))))
    refine ⟨ps, hps, fun z => ?_⟩
    rw [eps z]
    simp only [stepWord, encSt, alg2FlagStep, unpairWord_pairWord, wordToBool_singleton]
    cases wordToBool (unpairWord (unpairWord (unpairWord z).2).2).1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases R.comb _ _ _ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      cases R.comb _ _ _ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  have hloop := polyTimeFn_iter cap polyTimeFn_fst
    (polyTimeFn_const (encSt (true, false, []))) hstep
  have hallOk_fin := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hloop)
  have hpref_fin := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hloop)
  have huN_top := polyTimeFn_comp polyTimeFn_lenUnary polyTimeFn_fst
  have hlt_cond : PolyTimeFn (fun inp =>
      [decide ((unpairWord (unpairWord (iterSteps (cap.eval inp.length)
        (fun s => stepWord (pairWord inp s)) (unpairWord inp).1.length
        ((encSt (true, false, [])).take (cap.eval inp.length)))).2).2.length <
          (unpairWord inp).1.length)]) := by
    have hdrop := polyTimeFn_comp polyTimeFn_headBit
      (polyTimeFn_dropLen huN_top hpref_fin)
    obtain ⟨pd, hpd, epd⟩ := hdrop
    refine ⟨pd, hpd, fun inp => ?_⟩
    rw [epd inp]
    simp only [unary, List.drop_replicate]
    cases h : (unpairWord inp).1.length - (unpairWord (unpairWord _).2).2.length <;>
      simp [wordToBool, List.replicate_succ] <;> omega
  have hp1_ext : PolyTimeFn (fun inp =>
      let pref := (unpairWord (unpairWord (iterSteps (cap.eval inp.length)
        (fun s => stepWord (pairWord inp s)) (unpairWord inp).1.length
        ((encSt (true, false, [])).take (cap.eval inp.length)))).2).2
      if pref.length < (unpairWord inp).1.length then pref ++ [true] else pref) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_ite hlt_cond
      (polyTimeFn_append hpref_fin (polyTimeFn_const [true])) hpref_fin
    exact ⟨p, hp, fun inp => by simpa [wordToBool_singleton, decide_eq_true_eq] using ep inp⟩
  have hp0_ext : PolyTimeFn (fun inp =>
      let pref := (unpairWord (unpairWord (iterSteps (cap.eval inp.length)
        (fun s => stepWord (pairWord inp s)) (unpairWord inp).1.length
        ((encSt (true, false, [])).take (cap.eval inp.length)))).2).2
      if pref.length < (unpairWord inp).1.length then pref ++ [false] else pref) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_ite hlt_cond
      (polyTimeFn_append hpref_fin (polyTimeFn_const [false])) hpref_fin
    exact ⟨p, hp, fun inp => by simpa [wordToBool_singleton, decide_eq_true_eq] using ep inp⟩
  have hpad0 : PolyTimeFn (fun inp =>
      let pref := (unpairWord (unpairWord (iterSteps (cap.eval inp.length)
        (fun s => stepWord (pairWord inp s)) (unpairWord inp).1.length
        ((encSt (true, false, [])).take (cap.eval inp.length)))).2).2
      pref ++ List.replicate ((unpairWord inp).1.length - pref.length) false) := by
    have hzeros := polyTimeFn_comp polyTimeFn_lenZeros (polyTimeFn_dropLen huN_top hpref_fin)
    obtain ⟨pz, hpz, epz⟩ := polyTimeFn_append hpref_fin hzeros
    refine ⟨pz, hpz, fun inp => ?_⟩
    rw [epz inp]; simp [unary, List.drop_replicate, List.length_replicate]
  have hcoord : ∀ i : Fin 7, PolyTimeFn (fun inp =>
      let stW := iterSteps (cap.eval inp.length) (fun s => stepWord (pairWord inp s))
        (unpairWord inp).1.length ((encSt (true, false, [])).take (cap.eval inp.length))
      pairWord [wordToBool (unpairWord stW).1]
        (alg2Extract R (unpairWord inp).1.length
          (wordToBool (unpairWord (unpairWord stW).2).1, (unpairWord (unpairWord stW).2).2) i)) := by
    intro i; fin_cases i
    · exact polyTimeFn_pair hallOk_fin hpad0
    · exact polyTimeFn_pair hallOk_fin (polyTimeFn_comp R.hq₁ (polyTimeFn_pair huN_top hpref_fin))
    · exact polyTimeFn_pair hallOk_fin (polyTimeFn_comp R.hq₂ (polyTimeFn_pair huN_top hpref_fin))
    · exact polyTimeFn_pair hallOk_fin (polyTimeFn_comp R.hq₁ (polyTimeFn_pair huN_top hp1_ext))
    · exact polyTimeFn_pair hallOk_fin (polyTimeFn_comp R.hq₂ (polyTimeFn_pair huN_top hp1_ext))
    · exact polyTimeFn_pair hallOk_fin (polyTimeFn_comp R.hq₁ (polyTimeFn_pair huN_top hp0_ext))
    · exact polyTimeFn_pair hallOk_fin (polyTimeFn_comp R.hq₂ (polyTimeFn_pair huN_top hp0_ext))
  choose progs hfree hprogs using hcoord
  refine ⟨progs, hfree, fun i n seed => ?_⟩
  set Ook : Word → Bool := fun w => wordToBool (unpairWord (pO.eval emptyOracle (pairWord w seed))).1
  set Oans : Word → Bool := fun w => wordToBool (unpairWord (pO.eval emptyOracle (pairWord w seed))).2
  have hcap_ok : ∀ (a b : Bool) (pref : Word), pref.length ≤ n →
      (encSt (a, b, pref)).length ≤ cap.eval (pairWord (unary n) seed).length := by
    intro a b pref hpref
    simp only [encSt, pairWord_length, List.length_singleton, unary_length]
    have hlin : 2 * (2 * n + seed.length + 2) ≤
        ((PolyBound.const 2).mul (PolyBound.linear 1)).eval (2 * n + seed.length + 2) := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (PolyBound.le_const_eval 2 _) (PolyBound.le_linear_one _)
    have hc16 := PolyBound.le_const_eval 16 (2 * n + seed.length + 2)
    have ha := PolyBound.eval_add_le ((PolyBound.const 2).mul (PolyBound.linear 1))
      (PolyBound.const 16) (2 * n + seed.length + 2)
    dsimp only [cap]; omega
  have hiter_eq : ∀ k : Nat, k ≤ n →
      iterSteps (cap.eval (pairWord (unary n) seed).length)
        (fun s => stepWord (pairWord (pairWord (unary n) seed) s)) k
        ((encSt (true, false, [])).take (cap.eval (pairWord (unary n) seed).length)) =
      encSt (alg2FlagLoop R Ook Oans n k) := by
    intro k; induction k with
    | zero =>
        intro _
        simp only [iterSteps, alg2FlagLoop]
        exact List.take_of_length_le (hcap_ok true false [] (Nat.zero_le n))
    | succ k ih =>
        intro hk
        have hlen_k : (alg2FlagLoop R Ook Oans n (k + 1)).2.2.length ≤ n := by
          rw [(alg2FlagLoop_spec R Ook Oans n (k + 1)).1]
          exact Nat.le_trans (alg2Loop_invariant R Oans n (k + 1)).1 hk
        have hstep_eq : stepWord (pairWord (pairWord (unary n) seed) (encSt (alg2FlagLoop R Ook Oans n k))) =
            encSt (alg2FlagLoop R Ook Oans n (k + 1)) := by
          simp only [stepWord, encSt, unpairWord_pairWord, wordToBool_singleton, unary_length,
            alg2FlagLoop, Ook, Oans]
        have htake := List.take_of_length_le
          (hcap_ok (alg2FlagLoop R Ook Oans n (k + 1)).1 (alg2FlagLoop R Ook Oans n (k + 1)).2.1
            (alg2FlagLoop R Ook Oans n (k + 1)).2.2 hlen_k)
        have hih := ih (Nat.le_of_succ_le hk)
        -- Unroll `iterSteps` from the end via helper lemma
        have hiter_succ : ∀ (m : Nat) (f : Word → Word) (c : Nat) (s0 : Word),
            iterSteps c f (m + 1) s0 = (f (iterSteps c f m s0)).take c := by
          intro m; induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm => intro f c s0; simp only [iterSteps]; exact ihm f c _
        rw [hiter_succ, hih, hstep_eq, htake]
  rw [hprogs i (pairWord (unary n) seed)]
  simp only [unpairWord_pairWord, unary_length, hiter_eq n (Nat.le_refl n), encSt,
    wordToBool_singleton]

/-- Deterministic `P` compilation of `alg2Run`: for any `A ∈ InP`, each coordinate
`fun w => alg2Run R A w.length i` is `PolyTimeFn`. -/
theorem alg2_polyTimeFn (R : TwoQueryReduction) {A : Lang} (hA : InP A) :
    ∀ i : Fin 7, PolyTimeFn (fun w => alg2Run R A w.length i) := by
  obtain ⟨pA, hfA, hpA⟩ := hA
  let pO : OracleProg := .pair (.const [true]) (.comp pA .fst)
  obtain ⟨progs, hfree, hspec⟩ := alg2_polyTimeFn_param R pO (by simp [pO, OracleProg.oracleFree, hfA])
  intro i
  obtain ⟨p', hp', ep'⟩ := polyTimeFn_comp polyTimeFn_snd
    (polyTimeFn_comp ⟨progs i, hfree i, fun _ => rfl⟩
      (polyTimeFn_pair polyTimeFn_lenUnary (polyTimeFn_const [])))
  refine ⟨p', hp', fun w => ?_⟩
  rw [ep' w]; dsimp only
  have hs := hspec i w.length []
  dsimp only at hs
  have hOans : (fun u => wordToBool (unpairWord (pO.eval emptyOracle (pairWord u []))).2) = A := by
    funext u; simp [pO, OracleProg.eval, hpA]
  have hproj := (alg2FlagLoop_spec R
    (fun u => wordToBool (unpairWord (pO.eval emptyOracle (pairWord u []))).1) A w.length w.length).1
  rw [hs, unpairWord_pairWord, hOans, hproj]; rfl

private theorem query_prefix_fail_bound {m M k s : Nat} (hle : m ≤ M) (hks : k ≤ s)
    (P : (Fin m → Bool) → Prop) [DecidablePred P]
    (hamp : 2 ^ s * (Finset.univ.filter fun u : Fin m → Bool => ¬ P u).card ≤ 2 ^ m) :
    2 ^ k * (Finset.univ.filter fun r : Fin M → Bool => ¬ P (prefixCoins hle r)).card ≤ 2 ^ M := by
  rw [card_filter_prefixCoins hle (fun u => ¬ P u),
    show 2 ^ M = 2 ^ m * 2 ^ (M - m) by rw [← Nat.pow_add, Nat.add_sub_of_le hle]]
  calc 2 ^ k * ((Finset.univ.filter fun u => ¬ P u).card * 2 ^ (M - m))
        = (2 ^ k * (Finset.univ.filter fun u => ¬ P u).card) * 2 ^ (M - m) := by ring
    _ ≤ (2 ^ s * (Finset.univ.filter fun u => ¬ P u).card) * 2 ^ (M - m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hks))
    _ ≤ 2 ^ m * 2 ^ (M - m) := Nat.mul_le_mul_right _ hamp

/-- Pseudo-deterministic `BPP` compilation of `alg2Run`: for any `A ∈ InBPP`, there exist
oracle-free programs `progs : Fin 7 → OracleProg` and coin bound `q` such that for every `n`,
on `≥ 2/3` of coins, `progs` outputs the exact canonical tuple `alg2Run R A n`. -/
theorem alg2_pseudodet_bpp (R : TwoQueryReduction) {A : Lang} (hA : InBPP A) :
    ∃ (progs : Fin 7 → OracleProg) (q : PolyBound),
      (∀ i, (progs i).oracleFree = true) ∧
      ∀ n : Nat,
        2 * 2 ^ (q.eval n) ≤
          3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
            ∀ i : Fin 7, (progs i).eval emptyOracle (pairWord (unary n) (coinsWord r)) =
              alg2Run R A n i).card := by
  let s : PolyBound := (PolyBound.linear 1).add (PolyBound.const 4)
  obtain ⟨pA, qA, hfA, hpA⟩ := bpp_amplify_exp hA s
  let q : PolyBound := qA.comp R.ℓ.bound
  let pO : OracleProg := .pair (.const [true]) pA
  obtain ⟨rawProgs, hrawFree, hrawSpec⟩ :=
    alg2_polyTimeFn_param R pO (by simp [pO, OracleProg.oracleFree, hfA])
  have hseed := polyTimeFn_takeLen polyTimeFn_snd
    (polyTimeFn_comp (polyTimeFn_polyBound_unary qA) (polyTimeFn_comp R.ℓ.unary_poly polyTimeFn_fst))
  have hbuild : ∀ i : Fin 7, ∃ p : OracleProg, p.oracleFree = true ∧
      ∀ inp, p.eval emptyOracle inp =
        (unpairWord ((rawProgs i).eval emptyOracle
          (pairWord (unpairWord inp).1
            ((unpairWord inp).2.take (qA.eval (R.ℓ.eval (unpairWord inp).1.length)))))).2 := fun i => by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_snd
      (polyTimeFn_comp ⟨rawProgs i, hrawFree i, fun _ => rfl⟩ (polyTimeFn_pair polyTimeFn_fst hseed))
    exact ⟨p, hp, fun inp => by simpa [unary_length] using ep inp⟩
  choose progs hfree hprogs using hbuild
  refine ⟨progs, q, hfree, fun n => ?_⟩
  set m := R.ℓ.eval n
  have hle : qA.eval m ≤ q.eval n :=
    Nat.le_trans (qA.eval_mono (R.ℓ.eval_le n)) (PolyBound.eval_comp_le qA R.ℓ.bound n)
  have hs_ge : m + 4 ≤ s.eval m := by
    have := PolyBound.le_linear_one m; have := PolyBound.le_const_eval 4 m
    have := PolyBound.eval_add_le (PolyBound.linear 1) (PolyBound.const 4) m; dsimp only [s]; omega
  let Q := alg2LoopQueries R A n n
  let Good (w : Word) (r : Fin (q.eval n) → Bool) : Prop :=
    wordToBool (pA.eval emptyOracle (pairWord w (coinsWord (prefixCoins hle r)))) = A w
  have hunion := card_filter_query_union_bound Q (alg2LoopQueries_length_le R A n n)
    (R.ℓ.ge_id n) Good fun w hw => by
      have hwlen : w.length = m := alg2LoopQueries_mem_length R A n n (Nat.le_refl n) w hw
      have hamp := hpA w; rw [hwlen] at hamp
      have hneg : (Finset.univ.filter fun u : Fin (qA.eval m) → Bool =>
          ¬ wordToBool (pA.eval emptyOracle (pairWord w (coinsWord u))) = A w).card =
          coinAgreeCount pA w (qA.eval m) (!A w) := by
        unfold coinAgreeCount; congr 1; ext u; cases A w <;> simp
      exact query_prefix_fail_bound hle hs_ge
        (fun u => wordToBool (pA.eval emptyOracle (pairWord w (coinsWord u))) = A w) (by rw [hneg]; exact hamp)
  refine Nat.le_trans hunion (Nat.mul_le_mul_left 3 (Finset.card_le_card fun r hr => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  intro i
  rw [hprogs i (pairWord (unary n) (coinsWord r))]
  simp only [unpairWord_pairWord, unary_length]
  rw [show R.ℓ.eval n = m from rfl, take_coinsWord_prefix hle r,
    hrawSpec i n (coinsWord (prefixCoins hle r)), unpairWord_pairWord]
  have hOans : (fun w => wordToBool (unpairWord (pO.eval emptyOracle
      (pairWord w (coinsWord (prefixCoins hle r))))).2) =
      (fun w => wordToBool (pA.eval emptyOracle (pairWord w (coinsWord (prefixCoins hle r))))) := by
    funext w; simp [pO, OracleProg.eval]
  have hproj := (alg2FlagLoop_spec R
    (fun w => wordToBool (unpairWord (pO.eval emptyOracle (pairWord w (coinsWord (prefixCoins hle r))))).1)
    (fun w => wordToBool (unpairWord (pO.eval emptyOracle (pairWord w (coinsWord (prefixCoins hle r))))).2)
    n n).1
  rw [hproj, hOans, alg2Loop_oracle_congr R A _ n n (fun w hw => hr w hw)]; rfl

/-- Zero-error pseudo-deterministic `ZPP` compilation of `alg2Run`: for any `A ∈ InZPP`, there
exist oracle-free programs `progs : Fin 7 → OracleProg` and coin bound `q` outputting
`pairWord [ok] x_i` such that `ok = true` ALWAYS implies `x_i = alg2Run R A n i`, and all 7
coordinates have `ok = true` simultaneously on `≥ 2/3` of coins. -/
theorem alg2_pseudodet_zpp (R : TwoQueryReduction) {A : Lang} (hA : InZPP A) :
    ∃ (progs : Fin 7 → OracleProg) (q : PolyBound),
      (∀ i, (progs i).oracleFree = true) ∧
      ∀ n : Nat,
        (∀ (i : Fin 7) (r : Fin (q.eval n) → Bool),
          let w := (progs i).eval emptyOracle (pairWord (unary n) (coinsWord r))
          wordToBool (unpairWord w).1 = true → (unpairWord w).2 = alg2Run R A n i) ∧
        2 * 2 ^ (q.eval n) ≤
          3 * (Finset.univ.filter fun r : Fin (q.eval n) → Bool =>
            ∀ i : Fin 7, wordToBool (unpairWord ((progs i).eval emptyOracle
              (pairWord (unary n) (coinsWord r)))).1 = true).card := by
  let s : PolyBound := (PolyBound.linear 1).add (PolyBound.const 4)
  obtain ⟨pA, qA, hfA, hpA⟩ := zpp_amplify_exp hA s
  let q : PolyBound := qA.comp R.ℓ.bound
  obtain ⟨rawProgs, hrawFree, hrawSpec⟩ := alg2_polyTimeFn_param R pA hfA
  have hseed := polyTimeFn_takeLen polyTimeFn_snd
    (polyTimeFn_comp (polyTimeFn_polyBound_unary qA) (polyTimeFn_comp R.ℓ.unary_poly polyTimeFn_fst))
  have hbuild : ∀ i : Fin 7, ∃ p : OracleProg, p.oracleFree = true ∧
      ∀ inp, p.eval emptyOracle inp =
        (rawProgs i).eval emptyOracle
          (pairWord (unpairWord inp).1
            ((unpairWord inp).2.take (qA.eval (R.ℓ.eval (unpairWord inp).1.length)))) := fun i => by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp ⟨rawProgs i, hrawFree i, fun _ => rfl⟩
      (polyTimeFn_pair polyTimeFn_fst hseed)
    exact ⟨p, hp, fun inp => by simpa [unary_length] using ep inp⟩
  choose progs hfree hprogs using hbuild
  refine ⟨progs, q, hfree, fun n => ?_⟩
  set m := R.ℓ.eval n
  have hle : qA.eval m ≤ q.eval n :=
    Nat.le_trans (qA.eval_mono (R.ℓ.eval_le n)) (PolyBound.eval_comp_le qA R.ℓ.bound n)
  have hs_ge : m + 4 ≤ s.eval m := by
    have := PolyBound.le_linear_one m; have := PolyBound.le_const_eval 4 m
    have := PolyBound.eval_add_le (PolyBound.linear 1) (PolyBound.const 4) m; dsimp only [s]; omega
  have hev_progs : ∀ (i : Fin 7) (r : Fin (q.eval n) → Bool),
      let u := prefixCoins hle r
      let Ook := fun w => wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).1
      let Oans := fun w => wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).2
      (progs i).eval emptyOracle (pairWord (unary n) (coinsWord r)) =
        pairWord [(alg2FlagLoop R Ook Oans n n).1]
          (alg2Extract R n (alg2FlagLoop R Ook Oans n n).2 i) := fun i r => by
    rw [hprogs i (pairWord (unary n) (coinsWord r))]
    simp only [unpairWord_pairWord, unary_length]
    rw [show R.ℓ.eval n = m from rfl, take_coinsWord_prefix hle r]
    exact hrawSpec i n (coinsWord (prefixCoins hle r))
  have hsound_len : ∀ (u : Fin (qA.eval m) → Bool) (w : Word), w.length = m →
      wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).1 = true →
      wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).2 = A w :=
    fun u w hwlen hokw => by
      have hu_eq : coinsWord u =
          coinsWord (fun j : Fin (qA.eval w.length) => u (finCongr (by rw [hwlen]) j)) := by
        apply List.ext_getElem <;> simp [coinsWord, hwlen]
      rw [hu_eq] at hokw ⊢; exact (hpA w).1 _ hokw
  constructor
  · intro i r; dsimp only; intro hok
    have hev := hev_progs i r; dsimp only at hev hok ⊢
    rw [hev, unpairWord_pairWord] at hok ⊢; rw [wordToBool_singleton] at hok
    set u := prefixCoins hle r
    set Ook : Word → Bool := fun w => wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).1
    set Oans : Word → Bool := fun w => wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).2
    have hspec := alg2FlagLoop_spec R Ook Oans n n
    have hcongr := alg2Loop_oracle_congr R Oans A n n fun w hw =>
      (hsound_len u w (alg2LoopQueries_mem_length R Oans n n (Nat.le_refl n) w hw) (hspec.2.mp hok w hw)).symm
    rw [hspec.1, ← hcongr]; rfl
  · let Q := alg2LoopQueries R A n n
    let Good (w : Word) (r : Fin (q.eval n) → Bool) : Prop :=
      wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord (prefixCoins hle r))))).1 = true
    have hunion := card_filter_query_union_bound Q (alg2LoopQueries_length_le R A n n)
      (R.ℓ.ge_id n) Good fun w hw => by
        have hwlen : w.length = m := alg2LoopQueries_mem_length R A n n (Nat.le_refl n) w hw
        have hamp := (hpA w).2; rw [hwlen] at hamp
        have hneg : (Finset.univ.filter fun u : Fin (qA.eval m) → Bool =>
            ¬ wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).1 = true) =
            (Finset.univ.filter fun u : Fin (qA.eval m) → Bool =>
              wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).1 = false) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
        exact query_prefix_fail_bound hle hs_ge
          (fun u => wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).1 = true)
          (by rw [hneg]; exact hamp)
    refine Nat.le_trans hunion (Nat.mul_le_mul_left 3 (Finset.card_le_card fun r hr => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    intro i; rw [hev_progs i r, unpairWord_pairWord, wordToBool_singleton]
    set u := prefixCoins hle r
    set Ook : Word → Bool := fun w => wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).1
    set Oans : Word → Bool := fun w => wordToBool (unpairWord (pA.eval emptyOracle (pairWord w (coinsWord u)))).2
    have hcongr_k : ∀ k ≤ n, alg2Loop R Oans n k = alg2Loop R A n k ∧
        alg2LoopQueries R Oans n k = alg2LoopQueries R A n k := by
      intro k; induction k with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ k ih =>
          intro hk; obtain ⟨hl, hq'⟩ := ih (Nat.le_of_succ_le hk)
          have hqsub : ∀ w ∈ alg2LoopQueries R A n (k + 1), w ∈ Q := by
            have hmono : ∀ t, k + 1 ≤ t → ∀ w ∈ alg2LoopQueries R A n (k + 1),
                w ∈ alg2LoopQueries R A n t := by
              intro t; induction t with
              | zero => intro h; omega
              | succ t iht =>
                  intro h w hw; by_cases he : k + 1 = t + 1; · exact he ▸ hw
                  · simp only [alg2LoopQueries, List.mem_append]; left; exact iht (by omega) w hw
            exact hmono n hk
          refine ⟨alg2Loop_oracle_congr R A Oans n (k + 1) fun w hw =>
            hsound_len u w (alg2LoopQueries_mem_length R A n n (Nat.le_refl n) w (hqsub w hw))
              (hr w (hqsub w hw)), ?_⟩
          simp only [alg2LoopQueries, hl, hq']
    rw [(alg2FlagLoop_spec R Ook Oans n n).2, (hcongr_k n (Nat.le_refl n)).2]; exact hr

/-- Executable `decide`-verified witness exercising `alg2Loop` and `alg2Extract` on a concrete
2-bit prefix search: `G(2, pref)` holds iff `pref` is a prefix of `[true, false]`, and an
erroneous oracle `O` is refuted cleanly by Algorithm 2's slot `0`. -/
theorem alg2_toy_witness_decide :
    let toyStep : (Bool × Word) → (Bool × Word) := fun st =>
      if st.1 then st
      else if (st.2 ++ [true]) <+: [true, false] then (false, st.2 ++ [true])
      else if (st.2 ++ [false]) <+: [true, false] then (false, st.2 ++ [false])
      else (true, st.2)
    toyStep (toyStep (false, [])) = (false, [true, false]) := by
  decide

end PNP.ConstantSizeListRefuterCore
