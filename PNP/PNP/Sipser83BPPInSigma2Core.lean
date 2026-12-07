/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sipser83LinearHashCodingCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sipser (1983): `BPP ⊆ Σ_2^P ∩ Π_2^P` via the Linear Hash Coding Lemma

This module grounds the complexity-theoretic half of Michael Sipser,
*"A complexity theoretic approach to randomness"*, *Proceedings of the Fifteenth Annual ACM
Symposium on Theory of Computing (STOC '83)*, pp. 330–335 (April 1983),
`doi:10.1145/800061.808762`, on a concrete clocked machine model.

## Main Components

1. **Words, pairing, and polynomial bounds (Section 1).** Binary words `Word`, the
   self-delimiting pairing `pairWord` with projections `fstWord` / `sndWord`, and explicit
   monotone polynomial bounds `PolyBound`.
2. **Clocked word programs (Section 2).** A Cobham-style function algebra `WordProg` over binary
   words (composition, pairing, conditionals, linear-time word primitives, bounded concatenation
   `concatMap`, and length-clamped bounded iteration `iter`), with a functional semantics
   `WordProg.eval` and an explicit step count `WordProg.cost`. The meta-theorem
   `WordProg.exists_clock` proves that every program runs within an explicit polynomial clock.
3. **Derived programs (Section 3).** Unary arithmetic (`ones`, `mulLen`, `polyLen`), Boolean
   connectives, fixed-width chunk extraction (`chunk`), and bounded search / counting
   (`countIdx`), each with an exact evaluation lemma.
4. **Complexity classes (Section 4).** Clocked `InP`, `InSigmaP2` (`∃ u ∀ v`), `InPiP2`
   (`∀ u ∃ v`), and finite-coin `InBPP` with exact polynomial coin length and error at most `1/3`.
5. **Majority amplification (Section 5).** A pure-`ℕ` weighted counting bound
   (`majority_error_bound`) and the concrete amplified machine `ampProg`, whose error is at most
   `2 ^ (-s)` on `12 * s` independent trials (`sipser83_bpp_amplify`).
6. **Approximate set-size protocol (Sections 6–7).** The finite-index quantifier collapse
   `fin_exists_forall_iff_forall_exists` turns Sipser's isolation condition
   `∃ H ∀ w ∃ i ∀ w'` into a genuine `∃∀` condition; the concrete verifier `sizeVerifier`
   evaluates its matrix in polynomial time (`sipser83_approx_size_protocol`).
7. **Flagship inclusion (Section 8).** `sipser83_bpp_subset_piP2`,
   `sipser83_bpp_subset_sigmaP2`, and `sipser83_bpp_subset_sigmaP2_inter_piP2`.

## Scope Notes

- **Machine model.** The machine model is the function algebra `WordProg` with the explicit cost
  semantics `WordProg.cost`; `InP`, `InSigmaP2`, `InPiP2`, and `InBPP` quantify over these
  programs together with an explicit `PolyBound` clock. The algebra follows Cobham's
  characterization of polynomial-time functions (bounded recursion with a length clamp).
- **What is and is not proved about the model.** Every program is polynomially clocked
  (`WordProg.exists_clock`), so the classes are syntactic polynomial-time classes. The step
  count charges word lengths and loop rounds but not the assembly of each round's input, so it
  is polynomially related to, rather than equal to, multitape Turing machine time. Neither
  direction of the classical equivalence with Turing machines is mechanized; in particular it is
  not proved here that every polynomial-time Turing machine is simulated by some `WordProg`.
  The theorems below are therefore statements about the classes of this programming system.
- **Quantifier form.** The isolation condition obtained directly from the Coding Lemma,
  `∃ H ∀ w ∃ i ∀ w'`, has four quantifier blocks (recorded as `IsolationSigma4`); the sharper
  `Σ_2^P ∩ Π_2^P` bound is credited in Sipser's paper to Gács, and Lautemann (1983) gave the
  now-standard shift-covering proof. Here the `Σ_2^P` bound is derived from the Coding Lemma
  itself, by distributing the inner universal quantifier over the polynomially many hash
  indices (`fin_exists_forall_iff_forall_exists`). No class `Σ_4^P` is defined in this module:
  the four-block form is recorded only as a predicate equivalent to the two-block form.
-/

set_option autoImplicit false

namespace PNP.Sipser83

/-! ## Section 1: Words, Pairing, and Polynomial Bounds -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Complementing twice returns the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-- Decodes the truth value of a word by reading its leading bit (`false` on the empty word). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean value of any singleton word. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` returns `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- The unary word `1^n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- The unary word `1^n` has length `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- A unary word is accepted exactly when it is nonempty. -/
@[simp] theorem wordToBool_unary (n : Nat) : wordToBool (unary n) = decide (0 < n) := by
  cases n with
  | zero => rfl
  | succ n => simp [unary, List.replicate_succ, wordToBool]

/-- Self-delimiting pairing: `pairWord a b = 1^{|a|} 0 a b`. -/
def pairWord (a b : Word) : Word := unary a.length ++ false :: (a ++ b)

/-- The number of leading `true` bits of a word. -/
def leadOnes (z : Word) : Nat := (z.takeWhile (fun b => b)).length

/-- First projection of `pairWord` (total on all words). -/
def fstWord (z : Word) : Word := (z.drop (leadOnes z + 1)).take (leadOnes z)

/-- Second projection of `pairWord` (total on all words). -/
def sndWord (z : Word) : Word := z.drop (2 * leadOnes z + 1)

/-- The length of a pair is `2 * |a| + 1 + |b|`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp only [pairWord, List.length_append, unary_length, List.length_cons]
  omega

/-- The unary length header of a pair is read back exactly. -/
theorem leadOnes_header (n : Nat) (r : Word) : leadOnes (unary n ++ false :: r) = n := by
  induction n with
  | zero => simp [leadOnes, unary]
  | succ n ih =>
    simp only [leadOnes, unary, List.replicate_succ, List.cons_append, List.takeWhile_cons,
      ite_true, List.length_cons] at ih ⊢
    omega

/-- Dropping the unary header and its delimiter exposes the payload. -/
theorem drop_header (n : Nat) (r : Word) : (unary n ++ false :: r).drop (n + 1) = r := by
  induction n with
  | zero => simp [unary]
  | succ n ih => simpa [unary, List.replicate_succ] using ih

/-- `fstWord (pairWord a b) = a`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  unfold fstWord pairWord
  rw [leadOnes_header, drop_header]
  simp

/-- `sndWord (pairWord a b) = b`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  unfold sndWord pairWord
  rw [leadOnes_header]
  have h : 2 * a.length + 1 = (a.length + 1) + a.length := by omega
  rw [h, ← List.drop_drop, drop_header]
  simp

/-- The first projection never exceeds the length of its argument. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  simp only [fstWord, List.length_take, List.length_drop]
  omega

/-- The second projection never exceeds the length of its argument. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  simp only [sndWord, List.length_drop]
  omega

/-- Explicit monotone polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Upper-bounding composition of two `PolyBound`s. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Monotonicity of `PolyBound.eval` in the input length. -/
theorem PolyBound.mono (p : PolyBound) {a b : Nat} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Evaluation of a constant bound. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]

/-- Evaluation of the linear bound. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.eval, PolyBound.lin]

/-- The sum bound dominates the sum of evaluations. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  calc p.coeff * (n + 1) ^ p.deg + q.coeff * (n + 1) ^ q.deg
      ≤ p.coeff * (n + 1) ^ max p.deg q.deg + q.coeff * (n + 1) ^ max p.deg q.deg :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (p.coeff + q.coeff) * (n + 1) ^ max p.deg q.deg := by ring

/-- The product bound evaluates to the product of evaluations. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.eval PolyBound.mul
  simp only [pow_add]
  ring

/-- The composition bound dominates the composition of evaluations. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have hpos : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    calc q.coeff * (n + 1) ^ q.deg + 1 ≤ q.coeff * (n + 1) ^ q.deg + (n + 1) ^ q.deg :=
          Nat.add_le_add_left hpos _
      _ = (q.coeff + 1) * (n + 1) ^ q.deg := by ring
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by
        rw [mul_pow, ← pow_mul]
        ring

/-- Sum rule for clock arithmetic. -/
theorem PolyBound.add_le {p q : PolyBound} {a b n : Nat} (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) :
    a + b ≤ (p.add q).eval n :=
  (Nat.add_le_add ha hb).trans (p.eval_add_le q n)

/-- Product rule for clock arithmetic. -/
theorem PolyBound.mul_le {p q : PolyBound} {a b n : Nat} (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) :
    a * b ≤ (p.mul q).eval n := by
  rw [PolyBound.eval_mul]
  exact Nat.mul_le_mul ha hb

/-- Composition rule for clock arithmetic. -/
theorem PolyBound.comp_le {p q : PolyBound} {a n : Nat} (ha : a ≤ q.eval n) :
    p.eval a ≤ (p.comp q).eval n :=
  (p.mono ha).trans (p.eval_comp_le q n)

/-- Any constant is bounded by its constant clock. -/
theorem PolyBound.const_le (c n : Nat) : c ≤ (PolyBound.const c).eval n :=
  le_of_eq (PolyBound.eval_const c n).symm

/-! ## Section 2: Clocked Word Programs -/

/-- Bitwise exclusive-or of two words, truncated to the shorter length. -/
def wordXor (a b : Word) : Word := List.zipWith xor a b

/-- The `GF(2)` inner product of two words (missing positions count as `false`). -/
def wordDot (a b : Word) : Bool := (List.zipWith (fun s t => s && t) a b).foldr xor false

/-- A Cobham-style function algebra of word transducers. Every constructor denotes a total
function `Word → Word` (`WordProg.eval`) together with an explicit step count (`WordProg.cost`). -/
inductive WordProg : Type
  -- Returns the input unchanged.
  | id : WordProg
  -- Returns the fixed word `w`.
  | const (w : Word) : WordProg
  -- Sequential composition: runs `q`, then runs `p` on the output of `q`.
  | comp (p q : WordProg) : WordProg
  -- Self-delimiting pair of the two outputs.
  | pair (p q : WordProg) : WordProg
  -- First projection of a pair.
  | fst : WordProg
  -- Second projection of a pair.
  | snd : WordProg
  -- Conditional on the leading bit of the output of `c`.
  | ite (c t e : WordProg) : WordProg
  -- Concatenation of the two outputs.
  | app (p q : WordProg) : WordProg
  -- The first `|p x|` bits of `q x`.
  | takeLen (p q : WordProg) : WordProg
  -- `q x` with its first `|p x|` bits removed.
  | dropLen (p q : WordProg) : WordProg
  -- One-bit equality test of the two outputs.
  | eqW (p q : WordProg) : WordProg
  -- Bitwise exclusive-or of the two outputs.
  | xorW (p q : WordProg) : WordProg
  -- One-bit `GF(2)` inner product of the two outputs.
  | dot (p q : WordProg) : WordProg
  -- Bounded concatenation: joins `f (x, 1^j)` for `j < |b x|`.
  | concatMap (b f : WordProg) : WordProg
  -- Bounded iteration: `|b x|` rounds of `s` on `(x, (1^j, state))` from the initial state
  -- `i x`, with every state truncated to length `|c x|`.
  | iter (b c i s : WordProg) : WordProg
  deriving DecidableEq

/-- The state after `j` rounds of a length-clamped loop with step function `f` and clamp `C`. -/
def loopVal (f : Nat → Word → Word) (C : Nat) : Nat → Word → Word
  | 0, st => st
  | j + 1, st => (f j (loopVal f C j st)).take C

/-- The accumulated step count of `j` rounds of a length-clamped loop whose round `i` costs
`g i state + 1`. -/
def loopCost (f : Nat → Word → Word) (g : Nat → Word → Nat) (C : Nat) : Nat → Word → Nat
  | 0, _ => 0
  | j + 1, st => loopCost f g C j st + (g j (loopVal f C j st) + 1)

/-- Functional semantics of word programs. -/
def WordProg.eval : WordProg → Word → Word
  | .id, x => x
  | .const w, _ => w
  | .comp p q, x => p.eval (q.eval x)
  | .pair p q, x => pairWord (p.eval x) (q.eval x)
  | .fst, x => fstWord x
  | .snd, x => sndWord x
  | .ite c t e, x => if wordToBool (c.eval x) then t.eval x else e.eval x
  | .app p q, x => p.eval x ++ q.eval x
  | .takeLen p q, x => (q.eval x).take (p.eval x).length
  | .dropLen p q, x => (q.eval x).drop (p.eval x).length
  | .eqW p q, x => [decide (p.eval x = q.eval x)]
  | .xorW p q, x => wordXor (p.eval x) (q.eval x)
  | .dot p q, x => [wordDot (p.eval x) (q.eval x)]
  | .concatMap b f, x =>
      (List.range (b.eval x).length).flatMap (fun j => f.eval (pairWord x (unary j)))
  | .iter b c i s, x =>
      loopVal (fun j st => s.eval (pairWord x (pairWord (unary j) st))) (c.eval x).length
        (b.eval x).length ((i.eval x).take (c.eval x).length)

/-- Step-count semantics of word programs. Projections and constants are charged the length of the
word they read or write, composite programs are charged the sum of their parts, and loops are
charged the sum of their rounds plus one step per round; the assembly of a round's input
(`(x, 1^j)` or `(x, (1^j, state))`) is not charged separately. The output of a program is never
longer than its step count (`WordProg.eval_length_le_cost`). -/
def WordProg.cost : WordProg → Word → Nat
  | .id, x => x.length + 1
  | .const w, _ => w.length + 1
  | .comp p q, x => q.cost x + p.cost (q.eval x) + 1
  | .pair p q, x => 2 * p.cost x + q.cost x + 2
  | .fst, x => x.length + 1
  | .snd, x => x.length + 1
  | .ite c t e, x => c.cost x + (if wordToBool (c.eval x) then t.cost x else e.cost x) + 1
  | .app p q, x => p.cost x + q.cost x + 1
  | .takeLen p q, x => p.cost x + q.cost x + 1
  | .dropLen p q, x => p.cost x + q.cost x + 1
  | .eqW p q, x => p.cost x + q.cost x + 1
  | .xorW p q, x => p.cost x + q.cost x + 1
  | .dot p q, x => p.cost x + q.cost x + 1
  | .concatMap b f, x =>
      b.cost x +
        ((List.range (b.eval x).length).map (fun j => f.cost (pairWord x (unary j)) + 1)).sum + 1
  | .iter b c i s, x =>
      b.cost x + c.cost x + i.cost x +
        loopCost (fun j st => s.eval (pairWord x (pairWord (unary j) st)))
          (fun j st => s.cost (pairWord x (pairWord (unary j) st))) (c.eval x).length
          (b.eval x).length ((i.eval x).take (c.eval x).length) + 1

/-- A clamped loop started from a state within the clamp stays within the clamp. -/
theorem loopVal_length_le (f : Nat → Word → Word) (C : Nat) :
    ∀ (j : Nat) (st : Word), st.length ≤ C → (loopVal f C j st).length ≤ C
  | 0, _, h => h
  | _ + 1, _, _ => by
    simp only [loopVal, List.length_take]
    exact Nat.min_le_left _ _

/-- If every round costs at most `B` on states within the clamp, `N` rounds cost at most
`N * (B + 1)`. -/
theorem loopCost_le (f : Nat → Word → Word) (g : Nat → Word → Nat) (C B : Nat) :
    ∀ (N : Nat) (st : Word), st.length ≤ C →
      (∀ j st', j < N → st'.length ≤ C → g j st' ≤ B) → loopCost f g C N st ≤ N * (B + 1)
  | 0, _, _, _ => by simp [loopCost]
  | N + 1, st, hst, hg => by
    have ih := loopCost_le f g C B N st hst
      (fun j st' hj hst' => hg j st' (Nat.lt_succ_of_lt hj) hst')
    have hstep := hg N (loopVal f C N st) (Nat.lt_succ_self N) (loopVal_length_le f C N st hst)
    simp only [loopCost]
    calc loopCost f g C N st + (g N (loopVal f C N st) + 1) ≤ N * (B + 1) + (B + 1) :=
          Nat.add_le_add ih (Nat.succ_le_succ hstep)
      _ = (N + 1) * (B + 1) := by ring

/-- The length of a bounded concatenation is at most the sum of per-block bounds. -/
theorem length_flatMap_le_sum (g : Nat → Word) (h : Nat → Nat) (hg : ∀ j, (g j).length ≤ h j) :
    ∀ l : List Nat, (l.flatMap g).length ≤ (l.map (fun j => h j + 1)).sum
  | [] => by simp
  | a :: l => by
    have ih := length_flatMap_le_sum g h hg l
    have ha := hg a
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

/-- A sum of `N` terms each at most `B` is at most `N * B`. -/
theorem sum_map_range_le (g : Nat → Nat) (B : Nat) :
    ∀ N : Nat, (∀ j < N, g j ≤ B) → ((List.range N).map g).sum ≤ N * B
  | 0, _ => by simp
  | N + 1, hg => by
    have ih := sum_map_range_le g B N (fun j hj => hg j (Nat.lt_succ_of_lt hj))
    have hN := hg N (Nat.lt_succ_self N)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    calc ((List.range N).map g).sum + g N ≤ N * B + B := Nat.add_le_add ih hN
      _ = (N + 1) * B := by ring

/-- **Output bounded by time.** Every program's output is at most as long as its step count. -/
theorem WordProg.eval_length_le_cost (p : WordProg) : ∀ x : Word, (p.eval x).length ≤ p.cost x := by
  induction p with
  | id => intro x; simp [WordProg.eval, WordProg.cost]
  | const w => intro x; simp [WordProg.eval, WordProg.cost]
  | comp p q ihp _ =>
    intro x
    have h := ihp (q.eval x)
    simp only [WordProg.eval, WordProg.cost]
    omega
  | pair p q ihp ihq =>
    intro x
    have h1 := ihp x
    have h2 := ihq x
    simp only [WordProg.eval, WordProg.cost, pairWord_length]
    omega
  | fst =>
    intro x
    have h := fstWord_length_le x
    simp only [WordProg.eval, WordProg.cost]
    omega
  | snd =>
    intro x
    have h := sndWord_length_le x
    simp only [WordProg.eval, WordProg.cost]
    omega
  | ite c t e _ iht ihe =>
    intro x
    have h1 := iht x
    have h2 := ihe x
    simp only [WordProg.eval, WordProg.cost]
    split <;> omega
  | app p q ihp ihq =>
    intro x
    have h1 := ihp x
    have h2 := ihq x
    simp only [WordProg.eval, WordProg.cost, List.length_append]
    omega
  | takeLen p q _ ihq =>
    intro x
    have h2 := ihq x
    simp only [WordProg.eval, WordProg.cost, List.length_take]
    omega
  | dropLen p q _ ihq =>
    intro x
    have h2 := ihq x
    simp only [WordProg.eval, WordProg.cost, List.length_drop]
    omega
  | eqW p q _ _ => intro x; simp [WordProg.eval, WordProg.cost]
  | xorW p q ihp _ =>
    intro x
    have h1 := ihp x
    simp only [WordProg.eval, WordProg.cost, wordXor, List.length_zipWith]
    omega
  | dot p q _ _ => intro x; simp [WordProg.eval, WordProg.cost]
  | concatMap b f _ ihf =>
    intro x
    have h := length_flatMap_le_sum (fun j => f.eval (pairWord x (unary j)))
      (fun j => f.cost (pairWord x (unary j))) (fun j => ihf _) (List.range (b.eval x).length)
    simp only [WordProg.eval, WordProg.cost]
    omega
  | iter b c i s _ ihc _ _ =>
    intro x
    have h1 := ihc x
    have h2 := loopVal_length_le (fun j st => s.eval (pairWord x (pairWord (unary j) st)))
      (c.eval x).length (b.eval x).length ((i.eval x).take (c.eval x).length)
      (by simp only [List.length_take]; exact Nat.min_le_left _ _)
    simp only [WordProg.eval, WordProg.cost]
    omega

/-- A program `p` is clocked by the polynomial bound `T` when it halts within `T (|x|)` steps on
every input `x`. -/
def Clocked (p : WordProg) (T : PolyBound) : Prop :=
  ∀ x : Word, p.cost x ≤ T.eval x.length

/-- **Universal polynomial clock.** Every word program halts within an explicit polynomial number
of steps: the function algebra is a syntactic polynomial-time class. The proof is a structural
induction; bounded concatenation and bounded iteration are polynomial because their round count
and their intermediate data are bounded by the (polynomial) step counts of their subprograms. -/
theorem WordProg.exists_clock (p : WordProg) : ∃ T : PolyBound, Clocked p T := by
  induction p with
  | id => exact ⟨PolyBound.lin, fun x => by simp [WordProg.cost]⟩
  | const w => exact ⟨PolyBound.const (w.length + 1), fun x => by simp [WordProg.cost]⟩
  | comp p q ihp ihq =>
    obtain ⟨Tp, hp⟩ := ihp
    obtain ⟨Tq, hq⟩ := ihq
    refine ⟨(Tq.add (Tp.comp Tq)).add (PolyBound.const 1), fun x => ?_⟩
    simp only [WordProg.cost]
    exact PolyBound.add_le (PolyBound.add_le (hq x)
      ((hp _).trans (PolyBound.comp_le ((q.eval_length_le_cost x).trans (hq x)))))
      (PolyBound.const_le 1 _)
  | pair p q ihp ihq =>
    obtain ⟨Tp, hp⟩ := ihp
    obtain ⟨Tq, hq⟩ := ihq
    refine ⟨(((PolyBound.const 2).mul Tp).add Tq).add (PolyBound.const 2), fun x => ?_⟩
    simp only [WordProg.cost]
    exact PolyBound.add_le (PolyBound.add_le
      (PolyBound.mul_le (PolyBound.const_le 2 _) (hp x)) (hq x)) (PolyBound.const_le 2 _)
  | fst => exact ⟨PolyBound.lin, fun x => by simp [WordProg.cost]⟩
  | snd => exact ⟨PolyBound.lin, fun x => by simp [WordProg.cost]⟩
  | ite c t e ihc iht ihe =>
    obtain ⟨Tc, hc⟩ := ihc
    obtain ⟨Tt, ht⟩ := iht
    obtain ⟨Te, he⟩ := ihe
    refine ⟨(Tc.add (Tt.add Te)).add (PolyBound.const 1), fun x => ?_⟩
    simp only [WordProg.cost]
    have hbr : (if wordToBool (c.eval x) then t.cost x else e.cost x) ≤ t.cost x + e.cost x := by
      split <;> omega
    exact PolyBound.add_le (PolyBound.add_le (hc x)
      (hbr.trans (PolyBound.add_le (ht x) (he x)))) (PolyBound.const_le 1 _)
  | app p q ihp ihq =>
    obtain ⟨Tp, hp⟩ := ihp
    obtain ⟨Tq, hq⟩ := ihq
    exact ⟨(Tp.add Tq).add (PolyBound.const 1), fun x =>
      PolyBound.add_le (PolyBound.add_le (hp x) (hq x)) (PolyBound.const_le 1 _)⟩
  | takeLen p q ihp ihq =>
    obtain ⟨Tp, hp⟩ := ihp
    obtain ⟨Tq, hq⟩ := ihq
    exact ⟨(Tp.add Tq).add (PolyBound.const 1), fun x =>
      PolyBound.add_le (PolyBound.add_le (hp x) (hq x)) (PolyBound.const_le 1 _)⟩
  | dropLen p q ihp ihq =>
    obtain ⟨Tp, hp⟩ := ihp
    obtain ⟨Tq, hq⟩ := ihq
    exact ⟨(Tp.add Tq).add (PolyBound.const 1), fun x =>
      PolyBound.add_le (PolyBound.add_le (hp x) (hq x)) (PolyBound.const_le 1 _)⟩
  | eqW p q ihp ihq =>
    obtain ⟨Tp, hp⟩ := ihp
    obtain ⟨Tq, hq⟩ := ihq
    exact ⟨(Tp.add Tq).add (PolyBound.const 1), fun x =>
      PolyBound.add_le (PolyBound.add_le (hp x) (hq x)) (PolyBound.const_le 1 _)⟩
  | xorW p q ihp ihq =>
    obtain ⟨Tp, hp⟩ := ihp
    obtain ⟨Tq, hq⟩ := ihq
    exact ⟨(Tp.add Tq).add (PolyBound.const 1), fun x =>
      PolyBound.add_le (PolyBound.add_le (hp x) (hq x)) (PolyBound.const_le 1 _)⟩
  | dot p q ihp ihq =>
    obtain ⟨Tp, hp⟩ := ihp
    obtain ⟨Tq, hq⟩ := ihq
    exact ⟨(Tp.add Tq).add (PolyBound.const 1), fun x =>
      PolyBound.add_le (PolyBound.add_le (hp x) (hq x)) (PolyBound.const_le 1 _)⟩
  | concatMap b f ihb ihf =>
    obtain ⟨Tb, hb⟩ := ihb
    obtain ⟨Tf, hf⟩ := ihf
    -- `L` bounds the length of every loop-body input `(x, 1^j)` with `j < |b x|`.
    let L : PolyBound := ((PolyBound.const 2).mul PolyBound.lin).add Tb
    refine ⟨(Tb.add (Tb.mul ((Tf.comp L).add (PolyBound.const 1)))).add (PolyBound.const 1),
      fun x => ?_⟩
    have hN : (b.eval x).length ≤ Tb.eval x.length := (b.eval_length_le_cost x).trans (hb x)
    have hbody : ∀ j < (b.eval x).length,
        f.cost (pairWord x (unary j)) + 1 ≤ ((Tf.comp L).add (PolyBound.const 1)).eval x.length := by
      intro j hj
      have hlen : (pairWord x (unary j)).length ≤ L.eval x.length := by
        have h2 : 2 * (x.length + 1) ≤ ((PolyBound.const 2).mul PolyBound.lin).eval x.length :=
          PolyBound.mul_le (PolyBound.const_le 2 _) (le_of_eq (PolyBound.eval_lin _).symm)
        have h3 : 2 * (x.length + 1) + Tb.eval x.length ≤ L.eval x.length :=
          PolyBound.add_le h2 (le_refl _)
        simp only [pairWord_length, unary_length]
        omega
      exact PolyBound.add_le ((hf _).trans (PolyBound.comp_le hlen)) (PolyBound.const_le 1 _)
    have hsum := sum_map_range_le (fun j => f.cost (pairWord x (unary j)) + 1)
      (((Tf.comp L).add (PolyBound.const 1)).eval x.length) (b.eval x).length hbody
    simp only [WordProg.cost]
    exact PolyBound.add_le (PolyBound.add_le (hb x)
      (hsum.trans (PolyBound.mul_le hN (le_refl _)))) (PolyBound.const_le 1 _)
  | iter b c i s ihb ihc ihi ihs =>
    obtain ⟨Tb, hb⟩ := ihb
    obtain ⟨Tc, hc⟩ := ihc
    obtain ⟨Ti, hi⟩ := ihi
    obtain ⟨Ts, hs⟩ := ihs
    -- `L` bounds the length of every loop-body input `(x, (1^j, state))` with clamped state.
    let L : PolyBound :=
      (((PolyBound.const 2).mul PolyBound.lin).add ((PolyBound.const 2).mul Tb)).add Tc
    refine ⟨((((Tb.add Tc).add Ti).add (Tb.mul ((Ts.comp L).add (PolyBound.const 1)))).add
      (PolyBound.const 1)), fun x => ?_⟩
    have hN : (b.eval x).length ≤ Tb.eval x.length := (b.eval_length_le_cost x).trans (hb x)
    have hC : (c.eval x).length ≤ Tc.eval x.length := (c.eval_length_le_cost x).trans (hc x)
    have hbody : ∀ j st', j < (b.eval x).length → st'.length ≤ (c.eval x).length →
        s.cost (pairWord x (pairWord (unary j) st')) ≤ (Ts.comp L).eval x.length := by
      intro j st' hj hst'
      have hlen : (pairWord x (pairWord (unary j) st')).length ≤ L.eval x.length := by
        have h2 : 2 * (x.length + 1) ≤ ((PolyBound.const 2).mul PolyBound.lin).eval x.length :=
          PolyBound.mul_le (PolyBound.const_le 2 _) (le_of_eq (PolyBound.eval_lin _).symm)
        have h3 : 2 * Tb.eval x.length ≤ ((PolyBound.const 2).mul Tb).eval x.length :=
          PolyBound.mul_le (PolyBound.const_le 2 _) (le_refl _)
        have h4 : 2 * (x.length + 1) + 2 * Tb.eval x.length + Tc.eval x.length ≤
            L.eval x.length := PolyBound.add_le (PolyBound.add_le h2 h3) (le_refl _)
        simp only [pairWord_length, unary_length]
        omega
      exact (hs _).trans (PolyBound.comp_le hlen)
    have hloop := loopCost_le (fun j st => s.eval (pairWord x (pairWord (unary j) st)))
      (fun j st => s.cost (pairWord x (pairWord (unary j) st))) (c.eval x).length
      ((Ts.comp L).eval x.length) (b.eval x).length ((i.eval x).take (c.eval x).length)
      (by simp only [List.length_take]; exact Nat.min_le_left _ _) hbody
    have hloop' : (b.eval x).length * ((Ts.comp L).eval x.length + 1) ≤
        (Tb.mul ((Ts.comp L).add (PolyBound.const 1))).eval x.length :=
      PolyBound.mul_le hN (PolyBound.add_le (le_refl _) (PolyBound.const_le 1 _))
    simp only [WordProg.cost]
    exact PolyBound.add_le (PolyBound.add_le (PolyBound.add_le (PolyBound.add_le (hb x) (hc x))
      (hi x)) (hloop.trans hloop')) (PolyBound.const_le 1 _)

/-- Acceptance: a program accepts `x` when the leading bit of its output is `true`. -/
def WordProg.accepts (p : WordProg) (x : Word) : Bool := wordToBool (p.eval x)

/-! ## Section 3: Derived Programs and Exact Evaluation Lemmas -/

/-- Evaluation of the identity program. -/
@[simp] theorem WordProg.eval_id (x : Word) : WordProg.id.eval x = x := rfl

/-- Evaluation of a constant program. -/
@[simp] theorem WordProg.eval_const (w x : Word) : (WordProg.const w).eval x = w := rfl

/-- Evaluation of a composition. -/
@[simp] theorem WordProg.eval_comp (p q : WordProg) (x : Word) :
    (WordProg.comp p q).eval x = p.eval (q.eval x) := rfl

/-- Evaluation of a pair. -/
@[simp] theorem WordProg.eval_pair (p q : WordProg) (x : Word) :
    (WordProg.pair p q).eval x = pairWord (p.eval x) (q.eval x) := rfl

/-- Evaluation of the first projection. -/
@[simp] theorem WordProg.eval_fst (x : Word) : WordProg.fst.eval x = fstWord x := rfl

/-- Evaluation of the second projection. -/
@[simp] theorem WordProg.eval_snd (x : Word) : WordProg.snd.eval x = sndWord x := rfl

/-- Evaluation of a conditional. -/
@[simp] theorem WordProg.eval_ite (c t e : WordProg) (x : Word) :
    (WordProg.ite c t e).eval x = if c.accepts x then t.eval x else e.eval x := rfl

/-- Evaluation of a concatenation. -/
@[simp] theorem WordProg.eval_app (p q : WordProg) (x : Word) :
    (WordProg.app p q).eval x = p.eval x ++ q.eval x := rfl

/-- Evaluation of a length-directed prefix. -/
@[simp] theorem WordProg.eval_takeLen (p q : WordProg) (x : Word) :
    (WordProg.takeLen p q).eval x = (q.eval x).take (p.eval x).length := rfl

/-- Evaluation of a length-directed suffix. -/
@[simp] theorem WordProg.eval_dropLen (p q : WordProg) (x : Word) :
    (WordProg.dropLen p q).eval x = (q.eval x).drop (p.eval x).length := rfl

/-- Evaluation of the equality test. -/
@[simp] theorem WordProg.eval_eqW (p q : WordProg) (x : Word) :
    (WordProg.eqW p q).eval x = [decide (p.eval x = q.eval x)] := rfl

/-- Evaluation of bitwise exclusive-or. -/
@[simp] theorem WordProg.eval_xorW (p q : WordProg) (x : Word) :
    (WordProg.xorW p q).eval x = wordXor (p.eval x) (q.eval x) := rfl

/-- Evaluation of the inner product. -/
@[simp] theorem WordProg.eval_dot (p q : WordProg) (x : Word) :
    (WordProg.dot p q).eval x = [wordDot (p.eval x) (q.eval x)] := rfl

/-- Evaluation of bounded concatenation. -/
theorem WordProg.eval_concatMap (b f : WordProg) (x : Word) :
    (WordProg.concatMap b f).eval x =
      (List.range (b.eval x).length).flatMap (fun j => f.eval (pairWord x (unary j))) := rfl

/-- Acceptance of a composition. -/
@[simp] theorem WordProg.accepts_comp (p q : WordProg) (x : Word) :
    (WordProg.comp p q).accepts x = p.accepts (q.eval x) := rfl

/-- Acceptance of a constant program. -/
@[simp] theorem WordProg.accepts_const (w x : Word) :
    (WordProg.const w).accepts x = wordToBool w := rfl

/-- Acceptance of the equality test. -/
@[simp] theorem WordProg.accepts_eqW (p q : WordProg) (x : Word) :
    (WordProg.eqW p q).accepts x = decide (p.eval x = q.eval x) := by
  simp [WordProg.accepts]

/-- Acceptance of the inner product. -/
@[simp] theorem WordProg.accepts_dot (p q : WordProg) (x : Word) :
    (WordProg.dot p q).accepts x = wordDot (p.eval x) (q.eval x) := by
  simp [WordProg.accepts]

/-- Acceptance of a conditional. -/
theorem WordProg.accepts_ite (c t e : WordProg) (x : Word) :
    (WordProg.ite c t e).accepts x = if c.accepts x then t.accepts x else e.accepts x := by
  by_cases h : wordToBool (c.eval x) = true <;> simp [WordProg.accepts, h]

/-- Boolean negation of an acceptance bit. -/
def WordProg.notB (p : WordProg) : WordProg := .ite p (.const [false]) (.const [true])

/-- `notB` negates acceptance. -/
@[simp] theorem WordProg.accepts_notB (p : WordProg) (x : Word) :
    (WordProg.notB p).accepts x = !p.accepts x := by
  rw [WordProg.notB, WordProg.accepts_ite]
  cases p.accepts x <;> rfl

/-- Boolean disjunction of two acceptance bits (short-circuiting). -/
def WordProg.orB (p q : WordProg) : WordProg := .ite p (.const [true]) q

/-- `orB` is the disjunction of acceptances. -/
@[simp] theorem WordProg.accepts_orB (p q : WordProg) (x : Word) :
    (WordProg.orB p q).accepts x = (p.accepts x || q.accepts x) := by
  rw [WordProg.orB, WordProg.accepts_ite]
  cases p.accepts x <;> rfl

/-- Boolean conjunction of two acceptance bits (short-circuiting). -/
def WordProg.andB (p q : WordProg) : WordProg := .ite p q (.const [false])

/-- `andB` is the conjunction of acceptances. -/
@[simp] theorem WordProg.accepts_andB (p q : WordProg) (x : Word) :
    (WordProg.andB p q).accepts x = (p.accepts x && q.accepts x) := by
  rw [WordProg.andB, WordProg.accepts_ite]
  cases p.accepts x <;> rfl

/-- Concatenating `N` copies of a block of `M` equal bits gives `N * M` equal bits. -/
theorem flatMap_range_replicate (b : Bool) (M : Nat) :
    ∀ N : Nat, (List.range N).flatMap (fun _ => List.replicate M b) = List.replicate (N * M) b
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_replicate b M N, Nat.succ_mul,
      List.replicate_add]
    simp

/-- The unary word `1^{|p x|}`. -/
def WordProg.ones (p : WordProg) : WordProg := .concatMap p (.const [true])

/-- `ones p` evaluates to the unary word of the same length as `p x`. -/
@[simp] theorem WordProg.eval_ones (p : WordProg) (x : Word) :
    (WordProg.ones p).eval x = unary (p.eval x).length := by
  have h := flatMap_range_replicate true 1 (p.eval x).length
  simpa [WordProg.ones, WordProg.eval_concatMap, unary] using h

/-- The all-`false` word `0^{|p x|}`. -/
def WordProg.zeros (p : WordProg) : WordProg := .concatMap p (.const [false])

/-- `zeros p` evaluates to the all-`false` word of the same length as `p x`. -/
@[simp] theorem WordProg.eval_zeros (p : WordProg) (x : Word) :
    (WordProg.zeros p).eval x = List.replicate (p.eval x).length false := by
  have h := flatMap_range_replicate false 1 (p.eval x).length
  simpa [WordProg.zeros, WordProg.eval_concatMap] using h

/-- Unary multiplication: the unary word of length `|p x| * |q x|`. -/
def WordProg.mulLen (p q : WordProg) : WordProg := .concatMap p (.comp (.ones q) .fst)

/-- `mulLen p q` evaluates to the unary word of length `|p x| * |q x|`. -/
@[simp] theorem WordProg.eval_mulLen (p q : WordProg) (x : Word) :
    (WordProg.mulLen p q).eval x = unary ((p.eval x).length * (q.eval x).length) := by
  have h := flatMap_range_replicate true (q.eval x).length (p.eval x).length
  simpa [WordProg.mulLen, WordProg.eval_concatMap, unary] using h

/-- Unary strict comparison of output lengths: accepts exactly when `|p x| < |q x|`. -/
def WordProg.lenLt (p q : WordProg) : WordProg := .dropLen p (.ones q)

/-- `lenLt p q` accepts exactly when `|p x| < |q x|`. -/
@[simp] theorem WordProg.accepts_lenLt (p q : WordProg) (x : Word) :
    (WordProg.lenLt p q).accepts x = decide ((p.eval x).length < (q.eval x).length) := by
  simp only [WordProg.accepts, WordProg.lenLt, WordProg.eval_dropLen, WordProg.eval_ones, unary,
    List.drop_replicate]
  have h := wordToBool_unary ((q.eval x).length - (p.eval x).length)
  simp only [unary] at h
  rw [h]
  simp

/-- Pads with `false` or truncates a word to exactly `n` bits. -/
def fitWord (n : Nat) (w : Word) : Word := (w ++ List.replicate n false).take n

/-- `fitWord n w` has length exactly `n`. -/
@[simp] theorem fitWord_length (n : Nat) (w : Word) : (fitWord n w).length = n := by
  simp [fitWord]

/-- Normalizes the output of `w` to exactly `|len x|` bits. -/
def WordProg.fit (len w : WordProg) : WordProg := .takeLen len (.app w (.zeros len))

/-- `fit len w` evaluates to the normalization of `w x` to `|len x|` bits. -/
@[simp] theorem WordProg.eval_fit (len w : WordProg) (x : Word) :
    (WordProg.fit len w).eval x = fitWord (len.eval x).length (w.eval x) := by
  simp [WordProg.fit, fitWord]

/-- Extracts the fixed-width chunk of `w x` of width `|len x|` starting at offset `|off x|`. -/
def WordProg.chunk (off len w : WordProg) : WordProg := .fit len (.dropLen off w)

/-- `chunk off len w` evaluates to the normalized chunk at the given offset and width. -/
@[simp] theorem WordProg.eval_chunk (off len w : WordProg) (x : Word) :
    (WordProg.chunk off len w).eval x =
      fitWord (len.eval x).length ((w.eval x).drop (off.eval x).length) := by
  simp [WordProg.chunk]

/-- Concatenating one `true` per satisfied index yields the unary count of satisfied indices. -/
theorem flatMap_ite_eq_unary_countP (P : Nat → Bool) :
    ∀ l : List Nat, l.flatMap (fun j => if P j = true then [true] else []) = unary (l.countP P)
  | [] => by simp [unary]
  | a :: l => by
    have ih := flatMap_ite_eq_unary_countP P l
    cases h : P a <;> simp [h, ih, unary, List.replicate_succ]

/-- Bounded counting / bounded search: outputs the unary number of indices `j < |b x|` at which
`f` accepts `(x, 1^j)`. -/
def WordProg.countIdx (b f : WordProg) : WordProg :=
  .concatMap b (.ite f (.const [true]) (.const []))

/-- `countIdx b f` evaluates to the unary count of accepting indices. -/
@[simp] theorem WordProg.eval_countIdx (b f : WordProg) (x : Word) :
    (WordProg.countIdx b f).eval x =
      unary ((List.range (b.eval x).length).countP (fun j => f.accepts (pairWord x (unary j)))) := by
  have h := flatMap_ite_eq_unary_countP (fun j => f.accepts (pairWord x (unary j)))
    (List.range (b.eval x).length)
  simpa [WordProg.countIdx, WordProg.eval_concatMap] using h

/-- `countIdx b f` accepts exactly when `f` accepts `(x, 1^j)` for some index `j < |b x|`. -/
@[simp] theorem WordProg.accepts_countIdx (b f : WordProg) (x : Word) :
    (WordProg.countIdx b f).accepts x =
      (List.range (b.eval x).length).any (fun j => f.accepts (pairWord x (unary j))) := by
  rw [WordProg.accepts, WordProg.eval_countIdx, wordToBool_unary]
  apply Bool.eq_iff_iff.mpr
  simp [List.countP_pos_iff]

/-- The unary word of length `(|x| + 1) ^ d`. -/
def WordProg.powLen : Nat → WordProg
  | 0 => .const [true]
  | d + 1 => .mulLen (WordProg.powLen d) (.app (.const [true]) .id)

/-- `powLen d` evaluates to the unary word of length `(|x| + 1) ^ d`. -/
@[simp] theorem WordProg.eval_powLen (d : Nat) (x : Word) :
    (WordProg.powLen d).eval x = unary ((x.length + 1) ^ d) := by
  induction d with
  | zero => simp [WordProg.powLen, unary]
  | succ d ih =>
    simp only [WordProg.powLen, WordProg.eval_mulLen, ih, unary_length, WordProg.eval_app,
      WordProg.eval_const, WordProg.eval_id, List.length_append, List.length_cons,
      List.length_nil]
    congr 1
    ring

/-- The unary word of length `c (|x|)` for a polynomial bound `c`. -/
def WordProg.polyLen (c : PolyBound) : WordProg :=
  .mulLen (.const (unary c.coeff)) (WordProg.powLen c.deg)

/-- `polyLen c` evaluates to the unary word of length `c.eval |x|`. -/
@[simp] theorem WordProg.eval_polyLen (c : PolyBound) (x : Word) :
    (WordProg.polyLen c).eval x = unary (c.eval x.length) := by
  simp [WordProg.polyLen, PolyBound.eval]

/-! ## Section 4: Clocked Complexity Classes -/

/-- **`P`.** A language is in `P` when some polynomially clocked word program decides it. -/
def InP (L : Lang) : Prop :=
  ∃ (p : WordProg) (T : PolyBound), Clocked p T ∧ ∀ x : Word, p.accepts x = L x

/-- **`Σ_2^P`.** A language is in `Σ_2^P` when membership is characterized by an `∃ u ∀ v`
condition over polynomially bounded words with a polynomially clocked matrix. -/
def InSigmaP2 (L : Lang) : Prop :=
  ∃ (V : WordProg) (T qu qv : PolyBound), Clocked V T ∧ ∀ x : Word,
    L x = true ↔ ∃ u : Word, u.length ≤ qu.eval x.length ∧
      ∀ v : Word, v.length ≤ qv.eval x.length → V.accepts (pairWord x (pairWord u v)) = true

/-- **`Π_2^P`.** A language is in `Π_2^P` when membership is characterized by a `∀ u ∃ v`
condition over polynomially bounded words with a polynomially clocked matrix. -/
def InPiP2 (L : Lang) : Prop :=
  ∃ (V : WordProg) (T qu qv : PolyBound), Clocked V T ∧ ∀ x : Word,
    L x = true ↔ ∀ u : Word, u.length ≤ qu.eval x.length →
      ∃ v : Word, v.length ≤ qv.eval x.length ∧ V.accepts (pairWord x (pairWord u v)) = true

/-- The number of coin strings `r ∈ {0,1}^m` on which the probabilistic program `p` gives the
wrong answer about `x ∈ L`. -/
def errCount (p : WordProg) (L : Lang) (m : Nat) (x : Word) : Nat :=
  (Finset.univ.filter (fun r : BinVec m => p.accepts (pairWord x (List.ofFn r)) ≠ L x)).card

/-- **`BPP`.** A language is in `BPP` when some polynomially clocked word program, given the
input and exactly `c (|x|)` uniformly random coins, errs on at most one third of all coin
strings. -/
def InBPP (L : Lang) : Prop :=
  ∃ (p : WordProg) (T c : PolyBound), Clocked p T ∧ ∀ x : Word,
    3 * errCount p L (c.eval x.length) x ≤ 2 ^ (c.eval x.length)

/-- `P` is closed under complement. -/
theorem inP_compl {L : Lang} (h : InP L) : InP (compLang L) := by
  obtain ⟨p, _, _, hp⟩ := h
  obtain ⟨T, hT⟩ := (WordProg.notB p).exists_clock
  exact ⟨.notB p, T, hT, fun x => by simp [compLang, hp x]⟩

/-- `BPP` is closed under complement: negate the answer of the same machine. -/
theorem inBPP_compl {L : Lang} (h : InBPP L) : InBPP (compLang L) := by
  obtain ⟨p, _, c, _, hp⟩ := h
  obtain ⟨T, hT⟩ := (WordProg.notB p).exists_clock
  refine ⟨.notB p, T, c, hT, fun x => ?_⟩
  have heq : errCount (.notB p) (compLang L) (c.eval x.length) x =
      errCount p L (c.eval x.length) x := by
    unfold errCount
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, WordProg.accepts_notB, compLang]
    cases p.accepts (pairWord x (List.ofFn r)) <;> cases L x <;> simp
  rw [heq]
  exact hp x

/-- `P ⊆ BPP`: a deterministic machine is a probabilistic machine that ignores its coins. -/
theorem inP_subset_inBPP {L : Lang} (h : InP L) : InBPP L := by
  obtain ⟨p, _, _, hp⟩ := h
  obtain ⟨T, hT⟩ := (WordProg.comp p .fst).exists_clock
  refine ⟨.comp p .fst, T, PolyBound.const 0, hT, fun x => ?_⟩
  have hz : errCount (.comp p .fst) L ((PolyBound.const 0).eval x.length) x = 0 := by
    unfold errCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    simp [hp x]
  rw [hz]
  simp

/-- `P ⊆ Σ_2^P`: the matrix ignores both quantified words. -/
theorem inP_subset_inSigmaP2 {L : Lang} (h : InP L) : InSigmaP2 L := by
  obtain ⟨p, _, _, hp⟩ := h
  obtain ⟨T, hT⟩ := (WordProg.comp p .fst).exists_clock
  refine ⟨.comp p .fst, T, PolyBound.const 0, PolyBound.const 0, hT, fun x => ?_⟩
  simp only [WordProg.accepts_comp, WordProg.eval_fst, fstWord_pairWord, hp x]
  exact ⟨fun hx => ⟨[], by simp, fun _ _ => hx⟩, fun ⟨_, _, hall⟩ => hall [] (by simp)⟩

/-- Complement duality: if the complement of `L` is in `Σ_2^P`, then `L` is in `Π_2^P`. -/
theorem inPiP2_of_compl_inSigmaP2 {L : Lang} (h : InSigmaP2 (compLang L)) : InPiP2 L := by
  obtain ⟨V, _, qu, qv, _, hV⟩ := h
  obtain ⟨T, hT⟩ := (WordProg.notB V).exists_clock
  refine ⟨.notB V, T, qu, qv, hT, fun x => ?_⟩
  have hx := hV x
  have hL : L x = true ↔ ¬ (compLang L x = true) := by
    cases hLx : L x <;> simp [compLang, hLx]
  rw [hL, hx]
  push Not
  constructor
  · intro hall u hu
    obtain ⟨v, hv, hacc⟩ := hall u hu
    exact ⟨v, hv, by simpa using hacc⟩
  · intro hall u hu
    obtain ⟨v, hv, hacc⟩ := hall u hu
    exact ⟨v, hv, by simpa using hacc⟩

/-- Complement duality: if the complement of `L` is in `Π_2^P`, then `L` is in `Σ_2^P`. -/
theorem inSigmaP2_of_compl_inPiP2 {L : Lang} (h : InPiP2 (compLang L)) : InSigmaP2 L := by
  obtain ⟨V, _, qu, qv, _, hV⟩ := h
  obtain ⟨T, hT⟩ := (WordProg.notB V).exists_clock
  refine ⟨.notB V, T, qu, qv, hT, fun x => ?_⟩
  have hx := hV x
  have hL : L x = true ↔ ¬ (compLang L x = true) := by
    cases hLx : L x <;> simp [compLang, hLx]
  rw [hL, hx]
  push Not
  constructor
  · rintro ⟨u, hu, hall⟩
    exact ⟨u, hu, fun v hv => by simpa using hall v hv⟩
  · rintro ⟨u, hu, hall⟩
    exact ⟨u, hu, fun v hv => by simpa using hall v hv⟩

/-- Complement duality as an equivalence: `L ∈ Π_2^P` exactly when its complement is in
`Σ_2^P`. -/
theorem inPiP2_iff_compl_inSigmaP2 (L : Lang) : InPiP2 L ↔ InSigmaP2 (compLang L) :=
  ⟨fun h => inSigmaP2_of_compl_inPiP2 (by rwa [compLang_compLang]), inPiP2_of_compl_inSigmaP2⟩

/-- `P` is closed under union. -/
theorem inP_union {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x || L₂ x) := by
  obtain ⟨p₁, _, _, hp₁⟩ := h₁
  obtain ⟨p₂, _, _, hp₂⟩ := h₂
  obtain ⟨T, hT⟩ := (WordProg.orB p₁ p₂).exists_clock
  exact ⟨.orB p₁ p₂, T, hT, fun x => by simp [hp₁ x, hp₂ x]⟩

/-- `P` is closed under intersection. -/
theorem inP_inter {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) := by
  obtain ⟨p₁, _, _, hp₁⟩ := h₁
  obtain ⟨p₂, _, _, hp₂⟩ := h₂
  obtain ⟨T, hT⟩ := (WordProg.andB p₁ p₂).exists_clock
  exact ⟨.andB p₁ p₂, T, hT, fun x => by simp [hp₁ x, hp₂ x]⟩

/-! ## Section 5: Majority Amplification -/

/-- The number of trials of the tuple `f` that land in the bad set `B`. -/
def badTrials {α : Type} [DecidableEq α] (B : Finset α) {T : Nat} (f : Fin T → α) : Nat :=
  (Finset.univ.filter (fun j => f j ∈ B)).card

/-- **Weighted counting identity.** Weighting every bad trial by `2`, the total weight of all
`T`-tuples is `(|α| + |B|) ^ T`. -/
theorem sum_prod_weight {α : Type} [Fintype α] [DecidableEq α] (B : Finset α) (T : Nat) :
    ∑ f : Fin T → α, ∏ j, (if f j ∈ B then 2 else 1) = (Fintype.card α + B.card) ^ T := by
  have hpow := Fintype.sum_pow (fun a : α => if a ∈ B then 2 else 1) T
  rw [← hpow]
  congr 1
  have hw : ∀ a : α, (if a ∈ B then 2 else 1) = 1 + (if a ∈ B then 1 else 0) := by
    intro a
    split <;> rfl
  simp only [hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.sum_boole,
    Nat.nsmul_eq_mul, Nat.mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

/-- The weight of a tuple is `2` to the number of its bad trials. -/
theorem prod_weight_eq {α : Type} [DecidableEq α] (B : Finset α) {T : Nat} (f : Fin T → α) :
    ∏ j, (if f j ∈ B then 2 else 1) = 2 ^ badTrials B f := by
  rw [Finset.prod_ite]
  simp [badTrials]

/-- **Weighted majority bound.** At most a `(|α| + |B|) ^ T / 2 ^ h` fraction-free count of
`T`-tuples have at least `h` bad trials. -/
theorem weighted_majority_bound {α : Type} [Fintype α] [DecidableEq α] (B : Finset α)
    (T h : Nat) :
    2 ^ h * (Finset.univ.filter (fun f : Fin T → α => h ≤ badTrials B f)).card ≤
      (Fintype.card α + B.card) ^ T := by
  rw [← sum_prod_weight B T]
  calc 2 ^ h * (Finset.univ.filter (fun f : Fin T → α => h ≤ badTrials B f)).card
      = ∑ _f ∈ Finset.univ.filter (fun f : Fin T → α => h ≤ badTrials B f), 2 ^ h := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin T → α => h ≤ badTrials B f),
          ∏ j, (if f j ∈ B then 2 else 1) :=
        Finset.sum_le_sum (fun f hf => by
          rw [prod_weight_eq]
          exact Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp hf).2)
    _ ≤ ∑ f : Fin T → α, ∏ j, (if f j ∈ B then 2 else 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **Pure-`ℕ` majority amplification.** If at most one third of the sample space is bad, then
among all `12 * s`-tuples of independent samples, at most a `2 ^ (-s)` fraction have at least
half (`6 * s`) of their trials bad. -/
theorem majority_error_bound {α : Type} [Fintype α] [DecidableEq α] (B : Finset α)
    (h3 : 3 * B.card ≤ Fintype.card α) (s : Nat) :
    2 ^ s * (Finset.univ.filter (fun f : Fin (12 * s) → α => 6 * s ≤ badTrials B f)).card ≤
      Fintype.card α ^ (12 * s) := by
  have hw := weighted_majority_bound B (12 * s) (6 * s)
  generalize (Finset.univ.filter (fun f : Fin (12 * s) → α => 6 * s ≤ badTrials B f)).card = X
    at hw ⊢
  generalize Fintype.card α = N at h3 hw ⊢
  have h4 : (3 * (N + B.card)) ^ (12 * s) ≤ (4 * N) ^ (12 * s) :=
    Nat.pow_le_pow_left (by omega) _
  have h5 : 3 ^ (12 * s) * (2 ^ (6 * s) * X) ≤ 4 ^ (12 * s) * N ^ (12 * s) := by
    calc 3 ^ (12 * s) * (2 ^ (6 * s) * X) ≤ 3 ^ (12 * s) * (N + B.card) ^ (12 * s) :=
          Nat.mul_le_mul_left _ hw
      _ = (3 * (N + B.card)) ^ (12 * s) := (mul_pow _ _ _).symm
      _ ≤ (4 * N) ^ (12 * s) := h4
      _ = 4 ^ (12 * s) * N ^ (12 * s) := mul_pow _ _ _
  have hc : 2 ^ s * 4 ^ (12 * s) ≤ 3 ^ (12 * s) * 2 ^ (6 * s) := by
    have hbase : (2 * 4 ^ 12) ^ s ≤ (3 ^ 12 * 2 ^ 6) ^ s := Nat.pow_le_pow_left (by norm_num) s
    calc 2 ^ s * 4 ^ (12 * s) = (2 * 4 ^ 12) ^ s := by rw [mul_pow, ← pow_mul]
      _ ≤ (3 ^ 12 * 2 ^ 6) ^ s := hbase
      _ = 3 ^ (12 * s) * 2 ^ (6 * s) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have h6 : 4 ^ (12 * s) * (2 ^ s * X) ≤ 4 ^ (12 * s) * N ^ (12 * s) := by
    calc 4 ^ (12 * s) * (2 ^ s * X) = (2 ^ s * 4 ^ (12 * s)) * X := by ring
      _ ≤ (3 ^ (12 * s) * 2 ^ (6 * s)) * X := Nat.mul_le_mul_right _ hc
      _ = 3 ^ (12 * s) * (2 ^ (6 * s) * X) := by ring
      _ ≤ 4 ^ (12 * s) * N ^ (12 * s) := h5
  exact Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos (by norm_num))

/-- The amplification parameter `s (n) = c (n) + 12`: the amplified error is at most `2 ^ (-s)`. -/
def ampS (c : PolyBound) (n : Nat) : Nat := c.eval n + 12

/-- The coin length of the amplified machine: `12 * s` independent blocks of `c (n)` coins. -/
def ampCoins (c : PolyBound) (n : Nat) : Nat := 12 * ampS c n * c.eval n

/-- Reference semantics of the amplified machine: run `p` on each of the `12 * s` consecutive
`m`-bit blocks of the coin word `r` and accept exactly when a strict majority of runs accept. -/
def ampAccepts (p : WordProg) (m s : Nat) (x r : Word) : Bool :=
  decide (12 * s < 2 * (List.range (12 * s)).countP
    (fun j => p.accepts (pairWord x ((r.drop (j * m)).take m))))

/-- Program computing the unary base coin length `1^{c (|x|)}` from the input `x`. -/
def mProg (c : PolyBound) : WordProg := .polyLen c

/-- Program computing a word of length `s (|x|)` from the input `x`. -/
def sProg (c : PolyBound) : WordProg := .app (mProg c) (.const (unary 12))

/-- Program computing the unary trial count `1^{12 * s (|x|)}` from the input `x`. -/
def tProg (c : PolyBound) : WordProg := .mulLen (.const (unary 12)) (sProg c)

/-- Program computing the unary amplified coin length from the input `x`. -/
def bigMProg (c : PolyBound) : WordProg := .mulLen (tProg c) (mProg c)

/-- Evaluation of `mProg`. -/
@[simp] theorem eval_mProg (c : PolyBound) (x : Word) :
    (mProg c).eval x = unary (c.eval x.length) := by
  simp [mProg]

/-- The output length of `sProg` is the amplification parameter. -/
@[simp] theorem length_eval_sProg (c : PolyBound) (x : Word) :
    ((sProg c).eval x).length = ampS c x.length := by
  simp [sProg, ampS]

/-- Evaluation of `tProg`. -/
@[simp] theorem eval_tProg (c : PolyBound) (x : Word) :
    (tProg c).eval x = unary (12 * ampS c x.length) := by
  simp [tProg]

/-- Evaluation of `bigMProg`. -/
@[simp] theorem eval_bigMProg (c : PolyBound) (x : Word) :
    (bigMProg c).eval x = unary (ampCoins c x.length) := by
  simp [bigMProg, ampCoins]

/-- One trial of the amplified machine: on input `((x, r), 1^j)`, runs `p` on `x` with the `j`-th
block of `c (|x|)` coins of `r`. -/
def trialProg (p : WordProg) (c : PolyBound) : WordProg :=
  .comp p (.pair (.comp .fst .fst)
    (.takeLen (.comp (mProg c) (.comp .fst .fst))
      (.dropLen (.mulLen .snd (.comp (mProg c) (.comp .fst .fst))) (.comp .snd .fst))))

/-- Exact acceptance behavior of one trial. -/
theorem accepts_trialProg (p : WordProg) (c : PolyBound) (x r : Word) (j : Nat) :
    (trialProg p c).accepts (pairWord (pairWord x r) (unary j)) =
      p.accepts (pairWord x ((r.drop (j * c.eval x.length)).take (c.eval x.length))) := by
  simp [trialProg]

/-- **The amplified machine.** On input `(x, r)`, runs `12 * s` independent trials of `p` on
consecutive coin blocks of `r` and accepts exactly when a strict majority of trials accept. -/
def ampProg (p : WordProg) (c : PolyBound) : WordProg :=
  .lenLt (.comp (tProg c) .fst)
    (.app (.countIdx (.comp (tProg c) .fst) (trialProg p c))
      (.countIdx (.comp (tProg c) .fst) (trialProg p c)))

/-- The amplified machine computes exactly the reference majority semantics. -/
theorem accepts_ampProg (p : WordProg) (c : PolyBound) (x r : Word) :
    (ampProg p c).accepts (pairWord x r) =
      ampAccepts p (c.eval x.length) (ampS c x.length) x r := by
  simp [ampProg, ampAccepts, accepts_trialProg, two_mul]

/-- Splits a vector of `T * m` coins into `T` consecutive blocks of `m` coins. -/
def chunkFn {T m : Nat} (w : BinVec (T * m)) : Fin T → BinVec m :=
  fun j i => w (finProdFinEquiv (j, i))

/-- A coin vector is determined by its blocks. -/
theorem chunkFn_injective {T m : Nat} :
    Function.Injective (chunkFn : BinVec (T * m) → Fin T → BinVec m) := by
  intro w w' h
  funext q
  have hq : w (finProdFinEquiv (finProdFinEquiv.symm q)) =
      w' (finProdFinEquiv (finProdFinEquiv.symm q)) :=
    congrFun (congrFun h (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2
  rwa [Equiv.apply_symm_apply] at hq

/-- The `j`-th block of the word encoding of a coin vector is the word encoding of its `j`-th
block. -/
theorem ofFn_drop_take_chunk {T m : Nat} (w : BinVec (T * m)) (j : Fin T) :
    ((List.ofFn w).drop (j.val * m)).take m = List.ofFn (chunkFn w j) := by
  have hj : (j.val + 1) * m ≤ T * m := Nat.mul_le_mul_right m j.isLt
  rw [Nat.succ_mul] at hj
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, chunkFn]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv]
    ring

/-- Counting a decidable predicate over `Fin n` agrees with counting over `List.range n`. -/
theorem card_filter_fin_eq_countP (n : Nat) (Q : Nat → Bool) :
    (Finset.univ.filter (fun j : Fin n => Q j.val = true)).card = (List.range n).countP Q := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if Q i = true then 1 else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.countP_append, List.countP_singleton]

/-- **Error transfer.** If the amplified machine errs on the coin vector `w`, then at least half
of the `12 * s` blocks of `w` are coin strings on which the base machine errs. -/
theorem amp_wrong_imp_badTrials (p : WordProg) (L : Lang) (m s : Nat) (x : Word)
    (w : BinVec (12 * s * m)) (hw : ampAccepts p m s x (List.ofFn w) ≠ L x) :
    6 * s ≤ badTrials
      (Finset.univ.filter (fun r : BinVec m => p.accepts (pairWord x (List.ofFn r)) ≠ L x))
      (chunkFn w) := by
  -- `Q j` is the outcome of the `j`-th trial, read off the word encoding of `w`.
  let Q : Nat → Bool := fun j => p.accepts (pairWord x (((List.ofFn w).drop (j * m)).take m))
  have hbad : badTrials
      (Finset.univ.filter (fun r : BinVec m => p.accepts (pairWord x (List.ofFn r)) ≠ L x))
      (chunkFn w) = (List.range (12 * s)).countP (fun j => Q j != L x) := by
    rw [← card_filter_fin_eq_countP]
    unfold badTrials
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, ofFn_drop_take_chunk w j]
    simp
  rw [hbad]
  have hsplit := List.length_eq_countP_add_countP Q (l := List.range (12 * s))
  rw [List.length_range] at hsplit
  unfold ampAccepts at hw
  cases hL : L x with
  | true =>
    rw [hL] at hw
    have hle : ¬ (12 * s < 2 * (List.range (12 * s)).countP Q) := by simpa using hw
    have heq : (List.range (12 * s)).countP (fun j => Q j != true) =
        (List.range (12 * s)).countP (fun a => decide ¬Q a = true) := by
      congr 1
      funext j
      cases Q j <;> rfl
    rw [heq]
    omega
  | false =>
    rw [hL] at hw
    have hlt : 12 * s < 2 * (List.range (12 * s)).countP Q := by simpa using hw
    have heq : (List.range (12 * s)).countP (fun j => Q j != false) =
        (List.range (12 * s)).countP Q := by
      congr 1
      funext j
      cases Q j <;> rfl
    rw [heq]
    omega

/-- **Majority amplification of `BPP` machines (`sipser83_bpp_amplify`).** If `p` errs on at most
one third of its `c (|x|)`-bit coin strings, then the amplified machine `ampProg p c`, which uses
`12 * s * c (|x|)` coins with `s = c (|x|) + 12`, errs on at most a `2 ^ (-s)` fraction of its
coin strings. -/
theorem sipser83_bpp_amplify (p : WordProg) (L : Lang) (c : PolyBound)
    (hp : ∀ x : Word, 3 * errCount p L (c.eval x.length) x ≤ 2 ^ (c.eval x.length)) (x : Word) :
    2 ^ ampS c x.length * errCount (ampProg p c) L (ampCoins c x.length) x ≤
      2 ^ ampCoins c x.length := by
  have h3 : 3 * (Finset.univ.filter (fun r : BinVec (c.eval x.length) =>
      p.accepts (pairWord x (List.ofFn r)) ≠ L x)).card ≤
      Fintype.card (BinVec (c.eval x.length)) := by
    rw [card_binVec]
    exact hp x
  have hmaj := majority_error_bound _ h3 (ampS c x.length)
  have hinj : errCount (ampProg p c) L (ampCoins c x.length) x ≤
      (Finset.univ.filter (fun f : Fin (12 * ampS c x.length) → BinVec (c.eval x.length) =>
        6 * ampS c x.length ≤ badTrials (Finset.univ.filter
          (fun r : BinVec (c.eval x.length) => p.accepts (pairWord x (List.ofFn r)) ≠ L x))
          f)).card := by
    unfold errCount ampCoins
    refine Finset.card_le_card_of_injOn chunkFn ?_ chunkFn_injective.injOn
    intro w hw
    have hw' : (ampProg p c).accepts (pairWord x (List.ofFn w)) ≠ L x := by
      simpa using hw
    rw [accepts_ampProg] at hw'
    have hb := amp_wrong_imp_badTrials p L (c.eval x.length) (ampS c x.length) x w hw'
    simpa using hb
  calc 2 ^ ampS c x.length * errCount (ampProg p c) L (ampCoins c x.length) x
      ≤ 2 ^ ampS c x.length * _ := Nat.mul_le_mul_left _ hinj
    _ ≤ Fintype.card (BinVec (c.eval x.length)) ^ (12 * ampS c x.length) := hmaj
    _ = 2 ^ ampCoins c x.length := by
        rw [card_binVec, ← pow_mul, ampCoins]
        congr 1
        ring

/-! ## Section 6: Quantifier Collapse and the Isolation Gap -/

/-- **Finite-index quantifier collapse.** An `∃ i ∀ b` condition over a finite index type `Fin k`
is equivalent to a `∀ f ∃ i` condition in which `f` supplies one candidate counterexample per
index. Because `f` is a `k`-tuple, it has polynomial length whenever `k` and `b` do, so the
inner universal quantifier can be merged with an outer one. -/
theorem fin_exists_forall_iff_forall_exists {k : Nat} {β : Type} (Q : Fin k → β → Prop) :
    (∃ i : Fin k, ∀ b : β, Q i b) ↔ ∀ f : Fin k → β, ∃ i : Fin k, Q i (f i) := by
  constructor
  · rintro ⟨i, hi⟩ f
    exact ⟨i, hi (f i)⟩
  · intro h
    by_contra hno
    push Not at hno
    choose f hf using hno
    obtain ⟨i, hi⟩ := h f
    exact hf i hi

/-- The polynomial-time checkable matrix of the isolation protocol: given hash maps `Hs`, a
candidate `w`, and one candidate collision partner `f i` per hash index, either `w` is not in the
set, or some hash map separates `w` from its designated partner (whenever that partner is a
distinct element of the set). Separation is expressed row-wise through `dotBit`. -/
def SkolemCheck {k M : Nat} (Acc : Finset (BinVec M)) (Hs : Fin k → BinMat k M) (w : BinVec M)
    (f : Fin k → BinVec M) : Prop :=
  w ∈ Acc → ∃ i : Fin k, (f i ∈ Acc → f i ≠ w →
    ∃ r : Fin k, dotBit (Hs i r) (vecXor w (f i)) = true)

/-- **Collapse of Sipser's isolation condition.** A family isolates `Acc` exactly when the
polynomial-time matrix `SkolemCheck` holds for every candidate and every tuple of partners. -/
theorem familyIsolates_iff_forall_skolemCheck {k M : Nat} (Acc : Finset (BinVec M))
    (Hs : Fin k → BinMat k M) :
    FamilyIsolates Hs Acc ↔ ∀ (w : BinVec M) (f : Fin k → BinVec M), SkolemCheck Acc Hs w f := by
  constructor
  · intro h w f hw
    obtain ⟨i, hi⟩ := h w hw
    exact ⟨i, fun hfi hne => (applyBinMat_ne_iff (Hs i) w (f i)).mp (hi (f i) hfi hne)⟩
  · intro h w hw
    have hcol := (fin_exists_forall_iff_forall_exists
      (fun (i : Fin k) (w' : BinVec M) =>
        w' ∈ Acc → w' ≠ w → applyBinMat (Hs i) w ≠ applyBinMat (Hs i) w')).mpr
      (fun f => by
        obtain ⟨i, hi⟩ := h w f hw
        exact ⟨i, fun hfi hne => (applyBinMat_ne_iff (Hs i) w (f i)).mpr (hi hfi hne)⟩)
    obtain ⟨i, hi⟩ := hcol
    exact ⟨i, fun y hy hne => hi y hy hne⟩

/-- Sipser's original four-quantifier isolation condition `∃ H ∀ w ∃ i ∀ w'`. -/
def IsolationSigma4 {M : Nat} (Acc : Finset (BinVec M)) (k : Nat) : Prop :=
  ∃ Hs : Fin k → BinMat k M, ∀ w ∈ Acc, ∃ i : Fin k, ∀ w' ∈ Acc, w' ≠ w →
    applyBinMat (Hs i) w ≠ applyBinMat (Hs i) w'

/-- The collapsed two-quantifier isolation condition `∃ H ∀ (w, f)`. -/
def IsolationSigma2 {M : Nat} (Acc : Finset (BinVec M)) (k : Nat) : Prop :=
  ∃ Hs : Fin k → BinMat k M, ∀ (w : BinVec M) (f : Fin k → BinVec M), SkolemCheck Acc Hs w f

/-- The four-quantifier and two-quantifier isolation conditions are equivalent. -/
theorem isolationSigma4_iff_sigma2 {M : Nat} (Acc : Finset (BinVec M)) (k : Nat) :
    IsolationSigma4 Acc k ↔ IsolationSigma2 Acc k := by
  unfold IsolationSigma4 IsolationSigma2
  constructor
  · rintro ⟨Hs, h⟩
    exact ⟨Hs, (familyIsolates_iff_forall_skolemCheck Acc Hs).mp h⟩
  · rintro ⟨Hs, h⟩
    exact ⟨Hs, (familyIsolates_iff_forall_skolemCheck Acc Hs).mpr h⟩

/-- Small sets satisfy the two-quantifier isolation condition (Coding Lemma). -/
theorem isolationSigma2_of_small {M : Nat} (Acc : Finset (BinVec M)) (k : Nat)
    (h : 2 * Acc.card ≤ 2 ^ k) : IsolationSigma2 Acc k := by
  obtain ⟨Hs, hHs⟩ := sipser83_coding_lemma Acc h
  exact ⟨Hs, (familyIsolates_iff_forall_skolemCheck Acc Hs).mp hHs⟩

/-- Large sets violate the two-quantifier isolation condition (converse pigeonhole bound). -/
theorem not_isolationSigma2_of_large {M : Nat} (Acc : Finset (BinVec M)) (k : Nat)
    (h : k * 2 ^ k < Acc.card) : ¬ IsolationSigma2 Acc k := by
  rintro ⟨Hs, hHs⟩
  exact sipser83_large_set_collision Acc h Hs
    ((familyIsolates_iff_forall_skolemCheck Acc Hs).mpr hHs)

/-- If at most a `2 ^ (-s)` fraction of `2 ^ M` points lie in a set of size `a`, then
`a ≤ 2 ^ (k - 1)` for `k = M + 1 - s`. -/
theorem two_mul_le_of_err_small {s M a : Nat} (h : 2 ^ s * a ≤ 2 ^ M) :
    2 * a ≤ 2 ^ (M + 1 - s) := by
  by_cases hs : s ≤ M + 1
  · have hsplit : 2 ^ (M + 1) = 2 ^ s * 2 ^ (M + 1 - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hs]
    have hmul : 2 ^ s * (2 * a) ≤ 2 ^ s * 2 ^ (M + 1 - s) := by
      calc 2 ^ s * (2 * a) = 2 * (2 ^ s * a) := by ring
        _ ≤ 2 * 2 ^ M := Nat.mul_le_mul_left _ h
        _ = 2 ^ (M + 1) := (pow_succ' 2 M).symm
        _ = 2 ^ s * 2 ^ (M + 1 - s) := hsplit
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos s)
  · have hlt : 2 ^ M < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have ha : a = 0 := by
      by_contra hne
      have hge : 2 ^ s ≤ 2 ^ s * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
      omega
    simp [ha]

/-- If all but a `2 ^ (-s)` fraction of `2 ^ M` points lie in a set of size `a`, and
`2 * M + 4 ≤ 2 ^ s`, then `a > k * 2 ^ k` for `k = M + 1 - s`. -/
theorem lt_of_err_small_compl {s M a rej : Nat} (hsum : a + rej = 2 ^ M)
    (h : 2 ^ s * rej ≤ 2 ^ M) (hs : 2 * M + 4 ≤ 2 ^ s) :
    (M + 1 - s) * 2 ^ (M + 1 - s) < a := by
  by_cases hsM : s ≤ M + 1
  · have hsplit : 2 ^ (M + 1) = 2 ^ s * 2 ^ (M + 1 - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hsM]
    have h1 : 2 ^ s * ((M + 1 - s) * 2 ^ (M + 1 - s)) = (2 * (M + 1 - s)) * 2 ^ M := by
      calc 2 ^ s * ((M + 1 - s) * 2 ^ (M + 1 - s))
          = (M + 1 - s) * (2 ^ s * 2 ^ (M + 1 - s)) := by ring
        _ = (M + 1 - s) * 2 ^ (M + 1) := by rw [hsplit]
        _ = (2 * (M + 1 - s)) * 2 ^ M := by rw [pow_succ]; ring
    have h2 : 2 ^ s * a + 2 ^ s * rej = 2 ^ s * 2 ^ M := by rw [← Nat.mul_add, hsum]
    have hk : 2 * (M + 1 - s) + 2 ≤ 2 ^ s := by omega
    have h3 : (2 * (M + 1 - s) + 2) * 2 ^ M ≤ 2 ^ s * 2 ^ M := Nat.mul_le_mul_right _ hk
    have h4 : (2 * (M + 1 - s) + 2) * 2 ^ M = (2 * (M + 1 - s)) * 2 ^ M + 2 * 2 ^ M := by ring
    have hpos : 0 < 2 ^ M := Nat.two_pow_pos M
    have hfin : 2 ^ s * ((M + 1 - s) * 2 ^ (M + 1 - s)) < 2 ^ s * a := by
      rw [h1]
      omega
    exact Nat.lt_of_mul_lt_mul_left hfin
  · have hk : M + 1 - s = 0 := by omega
    rw [hk]
    simp only [Nat.zero_mul]
    by_contra ha
    have ha0 : a = 0 := by omega
    subst ha0
    rw [Nat.zero_add] at hsum
    rw [hsum] at h
    have hle : 2 ^ s * 2 ^ M ≤ 1 * 2 ^ M := by simpa using h
    have h1 := Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos M)
    omega

/-- For `s ≥ 12`, `24 * s ^ 2 + 4 ≤ 2 ^ s`. -/
theorem quad_le_two_pow (s : Nat) (hs : 12 ≤ s) : 24 * (s * s) + 4 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have hsq : 12 * s ≤ s * s := Nat.mul_le_mul_right s hs
    rw [pow_succ]
    have hexp : 24 * ((s + 1) * (s + 1)) + 4 = 24 * (s * s) + 48 * s + 28 := by ring
    omega

/-- The amplification parameters satisfy the gap condition `2 * M + 4 ≤ 2 ^ s`. -/
theorem amp_gap_arith (c : PolyBound) (n : Nat) : 2 * ampCoins c n + 4 ≤ 2 ^ ampS c n := by
  have h := quad_le_two_pow (ampS c n) (by unfold ampS; omega)
  have hm : c.eval n ≤ ampS c n := by unfold ampS; omega
  have hmul : ampS c n * c.eval n ≤ ampS c n * ampS c n := Nat.mul_le_mul_left _ hm
  have hco : 2 * ampCoins c n = 24 * (ampS c n * c.eval n) := by unfold ampCoins; ring
  omega

/-! ## Section 7: The Concrete `Σ_2^P` Verifier -/

/-- Normalizing a word to `n` bits reads its first `n` positions, with missing positions read as
`false`. -/
theorem fitWord_eq_ofFn (n : Nat) (w : Word) :
    fitWord n w = List.ofFn (fun j : Fin n => w.getD j.val false) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [fitWord, List.getElem_take, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    rw [List.getElem_append]
    split
    · rename_i h
      simp [List.getElem?_eq_getElem h]
    · rename_i h
      simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Normalizing a suffix reads `n` positions starting at the offset. -/
theorem fitWord_drop_eq_ofFn (n off : Nat) (w : Word) :
    fitWord n (w.drop off) = List.ofFn (fun j : Fin n => w.getD (off + j.val) false) := by
  rw [fitWord_eq_ofFn]
  congr 1
  funext j
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Bitwise exclusive-or of word encodings is the word encoding of vector addition. -/
theorem wordXor_ofFn {n : Nat} (f g : BinVec n) :
    wordXor (List.ofFn f) (List.ofFn g) = List.ofFn (vecXor f g) := by
  apply List.ext_getElem
  · simp [wordXor]
  · intro i h1 h2
    simp [wordXor, vecXor]

/-- The `GF(2)` sum over `Fin (n + 1)` splits off the term at index `0`. -/
theorem xorSum_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    xorSum f = xor (f 0) (xorSum (fun j : Fin n => f j.succ)) := by
  unfold xorSum
  rw [Fin.univ_succ, Finset.fold_cons, Finset.fold_map]
  rfl

/-- The word-level inner product against a word encoding is the vector-level `GF(2)` sum, with
missing positions of the left word read as `false`. -/
theorem wordDot_ofFn : ∀ {n : Nat} (a : Word) (d : BinVec n),
    wordDot a (List.ofFn d) = xorSum (fun j : Fin n => a.getD j.val false && d j)
  | 0, a, d => by simp [wordDot, xorSum]
  | n + 1, [], d => by simp [wordDot]
  | n + 1, b :: a, d => by
    have ih := wordDot_ofFn a (fun i : Fin n => d i.succ)
    rw [List.ofFn_succ, xorSum_succ]
    simp only [wordDot, List.zipWith_cons_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    simp

/-- Row `r` of the `i`-th `k × M` matrix inside the flat word `u`. -/
def rowWord (u : Word) (k M i r : Nat) : Word := (u.drop (i * (k * M) + r * M)).take M

/-- The inner product of an extracted row with a word-encoded vector is the vector-level inner
product with the decoded row. -/
theorem wordDot_rowWord (u : Word) (k M i r : Nat) (d : BinVec M) :
    wordDot (rowWord u k M i r) (List.ofFn d) =
      dotBit (fun j : Fin M => u.getD (i * (k * M) + r * M + j.val) false) d := by
  rw [wordDot_ofFn]
  unfold dotBit rowWord
  congr 1
  funext j
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, j.isLt]

/-- On input `(x, (u, v))`: the candidate `w`, i.e. the first `M` bits of `v`. -/
def candProg (Mp : WordProg) : WordProg := .fit (.comp Mp .fst) (.comp .snd .snd)

/-- Evaluation of `candProg`. -/
@[simp] theorem eval_candProg (Mp : WordProg) (x u v : Word) :
    (candProg Mp).eval (pairWord x (pairWord u v)) = fitWord (Mp.eval x).length v := by
  simp [candProg]

/-- On input `((x, (u, v)), 1^i)`: the designated partner `f i`, i.e. bits
`[(i + 1) * M, (i + 2) * M)` of `v`. -/
def partnerProg (Mp : WordProg) : WordProg :=
  .chunk (.mulLen (.app .snd (.const [true])) (.comp Mp (.comp .fst .fst)))
    (.comp Mp (.comp .fst .fst)) (.comp (.comp .snd .snd) .fst)

/-- Evaluation of `partnerProg`. -/
@[simp] theorem eval_partnerProg (Mp : WordProg) (x u v : Word) (i : Nat) :
    (partnerProg Mp).eval (pairWord (pairWord x (pairWord u v)) (unary i)) =
      fitWord (Mp.eval x).length (v.drop ((i + 1) * (Mp.eval x).length)) := by
  simp [partnerProg]

/-- On input `(((x, (u, v)), 1^i), 1^r)`: row `r` of the `i`-th hash matrix encoded in `u`. -/
def rowProg (Mp kp : WordProg) : WordProg :=
  .takeLen (.comp Mp (.comp .fst (.comp .fst .fst)))
    (.dropLen
      (.app
        (.mulLen (.comp .snd .fst)
          (.mulLen (.comp kp (.comp .fst (.comp .fst .fst)))
            (.comp Mp (.comp .fst (.comp .fst .fst)))))
        (.mulLen .snd (.comp Mp (.comp .fst (.comp .fst .fst)))))
      (.comp (.comp .fst .snd) (.comp .fst .fst)))

/-- Evaluation of `rowProg`. -/
@[simp] theorem eval_rowProg (Mp kp : WordProg) (x u v : Word) (i r : Nat) :
    (rowProg Mp kp).eval (pairWord (pairWord (pairWord x (pairWord u v)) (unary i)) (unary r)) =
      rowWord u (kp.eval x).length (Mp.eval x).length i r := by
  simp [rowProg, rowWord]

/-- On input `(((x, (u, v)), 1^i), 1^r)`: tests whether row `r` of the `i`-th hash matrix has
inner product `true` with the difference `w ⊕ f i`. -/
def rowTestProg (Mp kp : WordProg) : WordProg :=
  .dot (rowProg Mp kp) (.comp (.xorW (.comp (candProg Mp) .fst) (partnerProg Mp)) .fst)

/-- Acceptance of `rowTestProg`. -/
@[simp] theorem accepts_rowTestProg (Mp kp : WordProg) (x u v : Word) (i r : Nat) :
    (rowTestProg Mp kp).accepts
        (pairWord (pairWord (pairWord x (pairWord u v)) (unary i)) (unary r)) =
      wordDot (rowWord u (kp.eval x).length (Mp.eval x).length i r)
        (wordXor (fitWord (Mp.eval x).length v)
          (fitWord (Mp.eval x).length (v.drop ((i + 1) * (Mp.eval x).length)))) := by
  simp [rowTestProg]

/-- On input `((x, (u, v)), 1^i)`: accepts when the partner `f i` is rejected by `A`, or equals
`w`, or is separated from `w` by some row of the `i`-th hash matrix. -/
def indexTestProg (A Mp kp : WordProg) : WordProg :=
  .orB (.notB (.comp A (.pair (.comp .fst .fst) (partnerProg Mp))))
    (.orB (.eqW (partnerProg Mp) (.comp (candProg Mp) .fst))
      (.countIdx (.comp kp (.comp .fst .fst)) (rowTestProg Mp kp)))

/-- Acceptance of `indexTestProg`. -/
@[simp] theorem accepts_indexTestProg (A Mp kp : WordProg) (x u v : Word) (i : Nat) :
    (indexTestProg A Mp kp).accepts (pairWord (pairWord x (pairWord u v)) (unary i)) =
      (!A.accepts (pairWord x (fitWord (Mp.eval x).length
          (v.drop ((i + 1) * (Mp.eval x).length)))) ||
        (decide (fitWord (Mp.eval x).length (v.drop ((i + 1) * (Mp.eval x).length)) =
            fitWord (Mp.eval x).length v) ||
          (List.range (kp.eval x).length).any (fun r =>
            wordDot (rowWord u (kp.eval x).length (Mp.eval x).length i r)
              (wordXor (fitWord (Mp.eval x).length v)
                (fitWord (Mp.eval x).length (v.drop ((i + 1) * (Mp.eval x).length))))))) := by
  simp [indexTestProg]

/-- **The approximate set-size verifier.** On input `(x, (u, v))`, where `u` encodes `k` hash
matrices of shape `k × M` and `v` encodes a candidate `w` together with `k` partners, accepts
when `A` rejects `(x, w)` or some hash index passes `indexTestProg`. Here `M = |Mp x|` and
`k = |kp x|`. -/
def sizeVerifier (A Mp kp : WordProg) : WordProg :=
  .orB (.notB (.comp A (.pair .fst (candProg Mp))))
    (.countIdx (.comp kp .fst) (indexTestProg A Mp kp))

/-- Reference semantics of the verifier at the word level, for an abstract acceptance predicate
`acc` on `M`-bit words. -/
def verifSpec (acc : Word → Bool) (M k : Nat) (u v : Word) : Bool :=
  !acc (fitWord M v) ||
    (List.range k).any (fun i =>
      !acc (fitWord M (v.drop ((i + 1) * M))) ||
        (decide (fitWord M (v.drop ((i + 1) * M)) = fitWord M v) ||
          (List.range k).any (fun r =>
            wordDot (rowWord u k M i r)
              (wordXor (fitWord M v) (fitWord M (v.drop ((i + 1) * M)))))))

/-- The verifier program computes exactly its reference semantics. -/
theorem accepts_sizeVerifier (A Mp kp : WordProg) (x u v : Word) :
    (sizeVerifier A Mp kp).accepts (pairWord x (pairWord u v)) =
      verifSpec (fun w => A.accepts (pairWord x w)) (Mp.eval x).length (kp.eval x).length u v := by
  simp [sizeVerifier, verifSpec]

/-- Decodes the candidate `w` from the word `v`. -/
def decW (M : Nat) (v : Word) : BinVec M := fun j => v.getD j.val false

/-- Decodes the `k` designated partners from the word `v`. -/
def decF (k M : Nat) (v : Word) : Fin k → BinVec M :=
  fun i j => v.getD ((i.val + 1) * M + j.val) false

/-- Decodes `k` hash matrices of shape `k × M` from the word `u`. -/
def decHs (k M : Nat) (u : Word) : Fin k → BinMat k M :=
  fun i r j => u.getD (i.val * (k * M) + r.val * M + j.val) false

/-- **Verifier soundness and completeness at the matrix level.** The reference semantics holds
exactly when the decoded hash maps, candidate, and partners satisfy `SkolemCheck` for the set of
`M`-bit vectors accepted by `acc`. -/
theorem verifSpec_iff (acc : Word → Bool) (M k : Nat) (u v : Word) :
    verifSpec acc M k u v = true ↔
      SkolemCheck (Finset.univ.filter (fun w : BinVec M => acc (List.ofFn w) = true))
        (decHs k M u) (decW M v) (decF k M v) := by
  have hW : fitWord M v = List.ofFn (decW M v) := fitWord_eq_ofFn M v
  have hF : ∀ i : Fin k, fitWord M (v.drop ((i.val + 1) * M)) = List.ofFn (decF k M v i) :=
    fun i => fitWord_drop_eq_ofFn M ((i.val + 1) * M) v
  unfold verifSpec SkolemCheck
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hW]
  constructor
  · rintro (hacc | ⟨i, hi, hQ⟩) hw
    · rw [hacc] at hw
      exact absurd hw (by simp)
    · refine ⟨⟨i, hi⟩, fun hfi hne => ?_⟩
      have hFi := hF ⟨i, hi⟩
      simp only at hFi
      rw [hFi] at hQ
      rcases hQ with hrej | heq | ⟨r, hr, hdot⟩
      · rw [hrej] at hfi
        exact absurd hfi (by simp)
      · exact absurd (List.ofFn_injective heq) hne
      · refine ⟨⟨r, hr⟩, ?_⟩
        rw [wordXor_ofFn, wordDot_rowWord] at hdot
        exact hdot
  · intro h
    by_cases hw : acc (List.ofFn (decW M v)) = true
    · obtain ⟨i, hi⟩ := h hw
      refine Or.inr ⟨i.val, i.isLt, ?_⟩
      rw [hF i]
      by_cases hfi : acc (List.ofFn (decF k M v i)) = true
      · by_cases hne : decF k M v i = decW M v
        · exact Or.inr (Or.inl (by rw [hne]))
        · obtain ⟨r, hr⟩ := hi hfi hne
          refine Or.inr (Or.inr ⟨r.val, r.isLt, ?_⟩)
          rw [wordXor_ofFn, wordDot_rowWord]
          exact hr
      · exact Or.inl (by simpa using hfi)
    · exact Or.inl (by simpa using hw)

/-! ## Section 8: Word Encodings and `BPP ⊆ Σ_2^P ∩ Π_2^P` -/

/-- Reading a word encoding at an in-range position returns the encoded bit. -/
theorem getD_ofFn {n : Nat} (g : Fin n → Bool) (q : Fin n) :
    (List.ofFn g).getD q.val false = g q := by
  simp [List.getD_eq_getElem?_getD, q.isLt]

/-- Flat word encoding of `k` hash matrices of shape `k × M`: bit `j` of row `r` of matrix `i`
sits at position `i * (k * M) + r * M + j`. -/
def encHs {k M : Nat} (Hs : Fin k → BinMat k M) : Word :=
  List.ofFn (fun q : Fin (k * (k * M)) =>
    Hs (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm (finProdFinEquiv.symm q).2).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm q).2).2)

/-- The matrix encoding has length `k * (k * M)`. -/
@[simp] theorem encHs_length {k M : Nat} (Hs : Fin k → BinMat k M) :
    (encHs Hs).length = k * (k * M) := by
  simp [encHs]

/-- Decoding inverts the matrix encoding. -/
theorem decHs_encHs {k M : Nat} (Hs : Fin k → BinMat k M) : decHs k M (encHs Hs) = Hs := by
  funext i r j
  have hidx : i.val * (k * M) + r.val * M + j.val =
      (finProdFinEquiv (i, finProdFinEquiv (r, j))).val := by
    simp [finProdFinEquiv]
    ring
  unfold decHs encHs
  rw [hidx, getD_ofFn]
  simp

/-- Flat word encoding of a candidate `w` followed by `k` partners: `w` occupies the first `M`
bits and partner `i` occupies bits `[(i + 1) * M, (i + 2) * M)`. -/
def encWF {k M : Nat} (w : BinVec M) (f : Fin k → BinVec M) : Word :=
  List.ofFn (fun q : Fin ((k + 1) * M) =>
    Fin.cases (motive := fun _ => Bool) (w (finProdFinEquiv.symm q).2)
      (fun i => f i (finProdFinEquiv.symm q).2) (finProdFinEquiv.symm q).1)

/-- The candidate/partner encoding has length `(k + 1) * M`. -/
@[simp] theorem encWF_length {k M : Nat} (w : BinVec M) (f : Fin k → BinVec M) :
    (encWF w f).length = (k + 1) * M := by
  simp [encWF]

/-- Decoding recovers the candidate. -/
theorem decW_encWF {k M : Nat} (w : BinVec M) (f : Fin k → BinVec M) :
    decW M (encWF w f) = w := by
  funext j
  have hidx : j.val = (finProdFinEquiv ((0 : Fin (k + 1)), j)).val := by
    simp [finProdFinEquiv]
  unfold decW encWF
  rw [hidx, getD_ofFn]
  simp

/-- Decoding recovers the partners. -/
theorem decF_encWF {k M : Nat} (w : BinVec M) (f : Fin k → BinVec M) :
    decF k M (encWF w f) = f := by
  funext i j
  have hidx : (i.val + 1) * M + j.val = (finProdFinEquiv (i.succ, j)).val := by
    simp [finProdFinEquiv]
    ring
  unfold decF encWF
  rw [hidx, getD_ofFn]
  simp

/-- The set of `M`-bit coin vectors `w` such that the program `A` accepts `(x, w)`. -/
def accSet (A : WordProg) (M : Nat) (x : Word) : Finset (BinVec M) :=
  Finset.univ.filter (fun w => A.accepts (pairWord x (List.ofFn w)) = true)

/-- The verifier accepts `(x, (u, v))` exactly when the decoded data satisfies `SkolemCheck` for
the accepted set of `A` at `x`. -/
theorem sizeVerifier_accepts_iff (A Mp kp : WordProg) (x u v : Word) :
    (sizeVerifier A Mp kp).accepts (pairWord x (pairWord u v)) = true ↔
      SkolemCheck (accSet A (Mp.eval x).length x)
        (decHs (kp.eval x).length (Mp.eval x).length u) (decW (Mp.eval x).length v)
        (decF (kp.eval x).length (Mp.eval x).length v) := by
  rw [accepts_sizeVerifier, verifSpec_iff]
  rfl

/-- With word bounds large enough for the encodings, the verifier's `∃ u ∀ v` acceptance
condition is exactly the two-quantifier isolation condition on the accepted set. -/
theorem sizeVerifier_exists_forall_iff (A Mp kp : WordProg) (x : Word) (bu bv : Nat)
    (hu : (kp.eval x).length * ((kp.eval x).length * (Mp.eval x).length) ≤ bu)
    (hv : ((kp.eval x).length + 1) * (Mp.eval x).length ≤ bv) :
    (∃ u : Word, u.length ≤ bu ∧ ∀ v : Word, v.length ≤ bv →
        (sizeVerifier A Mp kp).accepts (pairWord x (pairWord u v)) = true) ↔
      IsolationSigma2 (accSet A (Mp.eval x).length x) (kp.eval x).length := by
  constructor
  · rintro ⟨u, _, hall⟩
    refine ⟨decHs _ _ u, fun w f => ?_⟩
    have h := (sizeVerifier_accepts_iff A Mp kp x u (encWF w f)).mp
      (hall (encWF w f) (by rw [encWF_length]; exact hv))
    rwa [decW_encWF, decF_encWF] at h
  · rintro ⟨Hs, hHs⟩
    refine ⟨encHs Hs, by rw [encHs_length]; exact hu, fun v _ => ?_⟩
    rw [sizeVerifier_accepts_iff, decHs_encHs]
    exact hHs _ _

/-- **Approximate set-size `Σ_2^P` promise protocol.** For any acceptance program `A` and any
programs `Mp`, `kp` computing the unary parameters `M = |Mp x|` and `k = |kp x|`, the concrete
polynomially clocked verifier `sizeVerifier A Mp kp` has an `∃ u ∀ v` acceptance condition that
(1) is equivalent to the isolation condition on `{w ∈ {0,1}^M | A (x, w)}`, (2) holds whenever
that set has at most `2 ^ (k - 1)` elements, and (3) fails whenever it has more than `k * 2 ^ k`
elements. -/
theorem sipser83_approx_size_protocol (A Mp kp : WordProg) :
    ∃ (T qu qv : PolyBound), Clocked (sizeVerifier A Mp kp) T ∧ ∀ x : Word,
      ((∃ u : Word, u.length ≤ qu.eval x.length ∧ ∀ v : Word, v.length ≤ qv.eval x.length →
          (sizeVerifier A Mp kp).accepts (pairWord x (pairWord u v)) = true) ↔
        IsolationSigma2 (accSet A (Mp.eval x).length x) (kp.eval x).length) ∧
      (2 * (accSet A (Mp.eval x).length x).card ≤ 2 ^ (kp.eval x).length →
        ∃ u : Word, u.length ≤ qu.eval x.length ∧ ∀ v : Word, v.length ≤ qv.eval x.length →
          (sizeVerifier A Mp kp).accepts (pairWord x (pairWord u v)) = true) ∧
      ((kp.eval x).length * 2 ^ (kp.eval x).length < (accSet A (Mp.eval x).length x).card →
        ¬ ∃ u : Word, u.length ≤ qu.eval x.length ∧ ∀ v : Word, v.length ≤ qv.eval x.length →
          (sizeVerifier A Mp kp).accepts (pairWord x (pairWord u v)) = true) := by
  obtain ⟨T, hT⟩ := (sizeVerifier A Mp kp).exists_clock
  obtain ⟨qu, hqu⟩ := (WordProg.mulLen kp (.mulLen kp Mp)).exists_clock
  obtain ⟨qv, hqv⟩ := (WordProg.mulLen (.app kp (.const [true])) Mp).exists_clock
  refine ⟨T, qu, qv, hT, fun x => ?_⟩
  have hu : (kp.eval x).length * ((kp.eval x).length * (Mp.eval x).length) ≤
      qu.eval x.length := by
    have h := (WordProg.eval_length_le_cost _ x).trans (hqu x)
    simpa using h
  have hv : ((kp.eval x).length + 1) * (Mp.eval x).length ≤ qv.eval x.length := by
    have h := (WordProg.eval_length_le_cost _ x).trans (hqv x)
    simpa using h
  have hiff := sizeVerifier_exists_forall_iff A Mp kp x _ _ hu hv
  exact ⟨hiff, fun h => hiff.mpr (isolationSigma2_of_small _ _ h),
    fun h hex => not_isolationSigma2_of_large _ _ h (hiff.mp hex)⟩

/-- The hash output length used for a `BPP` machine with coin bound `c`: `k = M + 1 - s`. -/
def hashK (c : PolyBound) (n : Nat) : Nat := ampCoins c n + 1 - ampS c n

/-- Program computing a word of length `hashK c |x|` from the input `x`. -/
def kProg (c : PolyBound) : WordProg := .dropLen (sProg c) (.app (bigMProg c) (.const [true]))

/-- The output length of `kProg` is the hash output length. -/
@[simp] theorem length_eval_kProg (c : PolyBound) (x : Word) :
    ((kProg c).eval x).length = hashK c x.length := by
  simp [kProg, hashK]

/-- On a no-instance, the error count of a machine is the size of its accepted set. -/
theorem errCount_of_false (p : WordProg) (L : Lang) (M : Nat) (x : Word) (h : L x = false) :
    errCount p L M x = (accSet p M x).card := by
  unfold errCount accSet
  rw [h]
  congr 1
  ext w
  simp

/-- On a yes-instance, accepted and erroneous coin vectors partition `{0,1}^M`. -/
theorem accSet_card_add_errCount_of_true (p : WordProg) (L : Lang) (M : Nat) (x : Word)
    (h : L x = true) : (accSet p M x).card + errCount p L M x = 2 ^ M := by
  unfold errCount accSet
  rw [h]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BinVec M)))
    (fun w => p.accepts (pairWord x (List.ofFn w)) = true)
  rw [Finset.card_univ, card_binVec] at hpart
  exact hpart

/-- **Sipser's isolation characterization of `BPP` (two-quantifier form).** For a `BPP` machine
`p` with coin bound `c`, an input `x` is a no-instance exactly when the accepted set of the
amplified machine is isolated by some `k` linear hash maps, in the collapsed `∃ H ∀ (w, f)`
form. -/
theorem sipser83_bpp_isolation_iff_of_eq (p : WordProg) (L : Lang) (c : PolyBound)
    (hp : ∀ x : Word, 3 * errCount p L (c.eval x.length) x ≤ 2 ^ (c.eval x.length)) (x : Word)
    (M k : Nat) (hM : M = ampCoins c x.length) (hk : k = hashK c x.length) :
    L x = false ↔ IsolationSigma2 (accSet (ampProg p c) M x) k := by
  subst hM hk
  have hamp := sipser83_bpp_amplify p L c hp x
  constructor
  · intro hL
    rw [errCount_of_false _ _ _ _ hL] at hamp
    exact isolationSigma2_of_small _ _ (two_mul_le_of_err_small hamp)
  · intro hiso
    by_contra hL
    have hL' : L x = true := by simpa using hL
    have hsum := accSet_card_add_errCount_of_true (ampProg p c) L (ampCoins c x.length) x hL'
    exact not_isolationSigma2_of_large _ _
      (lt_of_err_small_compl hsum hamp (amp_gap_arith c x.length)) hiso

/-- Sipser's two-quantifier isolation characterization at the canonical parameters
`M = ampCoins c |x|` and `k = hashK c |x|`. -/
theorem sipser83_bpp_isolation_iff (p : WordProg) (L : Lang) (c : PolyBound)
    (hp : ∀ x : Word, 3 * errCount p L (c.eval x.length) x ≤ 2 ^ (c.eval x.length)) (x : Word) :
    L x = false ↔
      IsolationSigma2 (accSet (ampProg p c) (ampCoins c x.length) x) (hashK c x.length) :=
  sipser83_bpp_isolation_iff_of_eq p L c hp x _ _ rfl rfl

/-- **Sipser's isolation characterization of `BPP` (original four-quantifier form).** The
condition `∃ H ∀ w ∃ i ∀ w'` obtained directly from the Coding Lemma, which by itself places
`BPP` in the fourth level of the polynomial hierarchy. -/
theorem sipser83_bpp_isolation_sigma4_iff (p : WordProg) (L : Lang) (c : PolyBound)
    (hp : ∀ x : Word, 3 * errCount p L (c.eval x.length) x ≤ 2 ^ (c.eval x.length)) (x : Word) :
    L x = false ↔
      IsolationSigma4 (accSet (ampProg p c) (ampCoins c x.length) x) (hashK c x.length) :=
  (sipser83_bpp_isolation_iff p L c hp x).trans (isolationSigma4_iff_sigma2 _ _).symm

/-- The complement of every `BPP` language is in `Σ_2^P`, via the concrete verifier
`sizeVerifier` applied to the amplified machine. -/
theorem sipser83_bpp_compl_in_sigmaP2 {L : Lang} (h : InBPP L) : InSigmaP2 (compLang L) := by
  obtain ⟨p, _, c, _, hp⟩ := h
  obtain ⟨T, qu, qv, hT, hV⟩ :=
    sipser83_approx_size_protocol (ampProg p c) (bigMProg c) (kProg c)
  refine ⟨sizeVerifier (ampProg p c) (bigMProg c) (kProg c), T, qu, qv, hT, fun x => ?_⟩
  have hx := (hV x).1
  have hiso := sipser83_bpp_isolation_iff_of_eq p L c hp x ((bigMProg c).eval x).length
    ((kProg c).eval x).length (by simp) (by simp)
  rw [hx, ← hiso]
  simp [compLang]

/-- **Flagship: `BPP ⊆ Π_2^P`.** -/
theorem sipser83_bpp_subset_piP2 {L : Lang} (h : InBPP L) : InPiP2 L :=
  inPiP2_of_compl_inSigmaP2 (sipser83_bpp_compl_in_sigmaP2 h)

/-- **Flagship: `BPP ⊆ Σ_2^P`**, by applying the complement theorem to the complement language
(`BPP` is closed under complement). -/
theorem sipser83_bpp_subset_sigmaP2 {L : Lang} (h : InBPP L) : InSigmaP2 L := by
  have hc := sipser83_bpp_compl_in_sigmaP2 (inBPP_compl h)
  rwa [compLang_compLang] at hc

/-- **Flagship: `BPP ⊆ Σ_2^P ∩ Π_2^P`** on concrete clocked word programs, derived from Sipser's
Coding Lemma, the converse pigeonhole bound, majority amplification, and the finite-index
quantifier collapse. -/
theorem sipser83_bpp_subset_sigmaP2_inter_piP2 {L : Lang} (h : InBPP L) :
    InSigmaP2 L ∧ InPiP2 L :=
  ⟨sipser83_bpp_subset_sigmaP2 h, sipser83_bpp_subset_piP2 h⟩

/-- `P ⊆ Σ_2^P ∩ Π_2^P` as a corollary of `P ⊆ BPP`. -/
theorem inP_subset_sigmaP2_inter_piP2 {L : Lang} (h : InP L) : InSigmaP2 L ∧ InPiP2 L :=
  sipser83_bpp_subset_sigmaP2_inter_piP2 (inP_subset_inBPP h)

end PNP.Sipser83
