/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BinaryMachine
import PNP.OracleCircuit
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buhrman–van Melkebeek–Regan–Sivakumar–Strauss (2000) Core: Non-Monotonic Betting Games and Measure

This module builds the pure-`ℚ` betting-game, conservation, Ville-inequality, Lutz-embedding,
and `p₂`/exponential-time diagonalization foundations for Harry Buhrman, Dieter van Melkebeek,
Kenneth W. Regan, D. Sivakumar, and Martin Strauss, *"A Generalization of Resource-Bounded Measure,
with Application to the BPP vs. EXP Problem"*, *SIAM Journal on Computing* **30**(2):576–601, 2000
(`doi:10.1137/s0097539798343891`; extended abstract in *15th STACS '98*, LNCS 1373, pp. 161–171,
1998, `doi:10.1007/bfb0028558`).

## Contents

1. **Binary Words, Length-Lexicographic Order, and Resource Bounds (`Section 1`):**
   - `Word`, `Lang`, `Oracle`, length-lex bijection `wordToNat`/`natToWord`, `wordsOfLen`,
     `PolyBound`, and `ExpBound`.
2. **Non-Monotonic Adaptive Betting Games (`Section 2`):**
   - `History`, `QueryOrder`, `BetState`, `BettingGame`, `runState`, `capital`, `queries`,
     `runOnBits`, `capitalOnBits`, `Valid` (non-negative initial capital, distinct-query invariant,
     and fair solvency `|β| ≤ c`), and `Succeeds`.
3. **Exact Conservation and Ville Prefix Inequality (`Section 3`):**
   - Exact decision-tree conservation `bvmrss00_betting_conservation` over `{0,1}^k`,
   - Exact full-oracle conservation `bvmrss00_betting_oracle_conservation` over any closed finite
     universe `U : Finset Word` (actively using the distinct-query invariant),
   - Stopping-time construction `stopAt` and exact maximal Ville prefix bound
     `bvmrss00_ville_prefix_bound`.
4. **Classical Lutz Martingales, Embedding, and Finite-Union Laws (`Section 4`):**
   - `LutzMartingale`, `charPrefix`, `toBettingGame`, `sameOrderSum`, `interleaveDisjoint`, and
     multi-game finite-union conservation & Ville bounds (`bvmrss00_finite_union_betting`).
5. **Clocked `EXP`/`p₂` Computation and Measure Non-Triviality (`Section 5`):**
   - Countable fuel-clocked program AST `BvProg` with universal simulation `sim`, explicit codec
     `encodeProg`/`decodeProg`, `InEXP`, universal `EXP`-complete language `kExpLang`,
     `LutzP2Martingale`, `P2BettingGame`, `HasLutzMeasureZero`, `HasBetMeasureZero`,
     `bvmrss00_monotone_embeds_nonmonotone`, and Measure Axiom Non-Triviality
     `bvmrss00_exp_not_bet_measure_zero` via explicit adaptive-adversary diagonalization.
-/

set_option autoImplicit false

namespace PNP.BvMRSS00

open scoped BigOperators

/-! ## Section 1: Binary Words, Length-Lexicographic Order, and Resource Bounds -/

/-- A binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- A decision language represented by its Boolean characteristic function `{0,1}* → Bool`. -/
abbrev Lang := Word → Bool

/-- An oracle over binary query strings `{0,1}* → Bool`. -/
abbrev Oracle := Word → Bool

/-- Standard length-lexicographic bijective base-2 encoding of `{0,1}*` onto `ℕ`:
`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, `[false, false] ↦ 3`, `[false, true] ↦ 4`, …. -/
def wordToNat (w : Word) : ℕ :=
  w.foldl (fun acc b => 2 * acc + if b then 2 else 1) 0

/-- Appending one bit updates `wordToNat` by `2 * wordToNat w + (1 or 2)`. -/
theorem wordToNat_append_singleton (w : Word) (b : Bool) :
    wordToNat (w ++ [b]) = 2 * wordToNat w + if b then 2 else 1 := by
  simp [wordToNat, List.foldl_append]

/-- `wordToNat [] = 0`. -/
@[simp] theorem wordToNat_nil : wordToNat [] = 0 := rfl

/-- Inverse of `wordToNat`, decoding each `n : ℕ` into its unique length-lexicographic word. -/
def natToWord (n : ℕ) : Word :=
  if _h : n = 0 then []
  else natToWord ((n - 1) / 2) ++ [decide ((n - 1) % 2 = 1)]
termination_by n

/-- `natToWord 0 = []`. -/
@[simp] theorem natToWord_zero : natToWord 0 = [] := by
  unfold natToWord; rfl

/-- Unfolding equation for `natToWord` on successor natural numbers. -/
theorem natToWord_succ (n : ℕ) :
    natToWord (n + 1) = natToWord (n / 2) ++ [decide (n % 2 = 1)] := by
  conv_lhs => unfold natToWord
  simp

/-- Decoding after encoding recovers the original binary word. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => exact natToWord_zero
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton]
    cases b with
    | false =>
      have hdiv : (2 * wordToNat w) / 2 = wordToNat w := by omega
      have hmod : (2 * wordToNat w) % 2 = 0 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, natToWord_succ, hdiv, hmod, ih]
      rfl
    | true =>
      have h1 : 2 * wordToNat w + 2 = (2 * wordToNat w + 1) + 1 := by omega
      have hdiv : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
      have hmod : (2 * wordToNat w + 1) % 2 = 1 := by omega
      simp only [↓reduceIte, h1, natToWord_succ, hdiv, hmod, ih]
      rfl

/-- Encoding after decoding recovers the original natural number. -/
@[simp] theorem wordToNat_natToWord (n : ℕ) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToWord_zero]
    | succ m =>
      rw [natToWord_succ, wordToNat_append_singleton, ih (m / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] <;> omega

/-- Injectivity of `natToWord`. -/
theorem natToWord_injective : Function.Injective natToWord := by
  intro a b h
  have := congrArg wordToNat h
  simpa using this

/-- Injectivity of `wordToNat`. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro u v h
  have := congrArg natToWord h
  simpa using this

/-- Strict upper bound `wordToNat w + 1 < 2 ^ (w.length + 1)`. -/
theorem wordToNat_succ_lt_two_pow_succ (w : Word) : wordToNat w + 1 < 2 ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton, List.length_append, List.length_singleton]
    have hpow : 2 ^ (w.length + 1 + 1) = 2 * 2 ^ (w.length + 1) := by
      rw [Nat.pow_succ]; ring
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Upper bound `wordToNat w < 2 ^ (w.length + 1)` relating length-lex index and length. -/
theorem wordToNat_lt_two_pow_succ (w : Word) : wordToNat w < 2 ^ (w.length + 1) := by
  have := wordToNat_succ_lt_two_pow_succ w; omega

/-- Lower bound `2 ^ w.length - 1 ≤ wordToNat w` relating length and length-lex index. -/
theorem two_pow_sub_one_le_wordToNat (w : Word) : 2 ^ w.length - 1 ≤ wordToNat w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Every index `n` decodes to a word of length at most `n`. -/
theorem natToWord_length_le (n : ℕ) : (natToWord n).length ≤ n := by
  have h1 := two_pow_sub_one_le_wordToNat (natToWord n)
  rw [wordToNat_natToWord] at h1
  have h2 : (natToWord n).length < 2 ^ (natToWord n).length := Nat.lt_two_pow_self
  omega

/-- Exact lexicographic enumeration of all `2 ^ k` binary words of length `k`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLen k).map (false :: ·) ++ (wordsOfLen k).map (true :: ·)

/-- `wordsOfLen k` has exact length `2 ^ k`. -/
@[simp] theorem wordsOfLen_length (k : ℕ) : (wordsOfLen k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wordsOfLen, ih, Nat.pow_succ]; ring

/-- Membership in `wordsOfLen k` characterizes exact length `k`. -/
theorem mem_wordsOfLen_iff (k : ℕ) (w : Word) : w ∈ wordsOfLen k ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons _ _ => simp [wordsOfLen]
  | succ k ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b ws =>
      cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen k` has no duplicate words. -/
theorem wordsOfLen_nodup (k : ℕ) : (wordsOfLen k).Nodup := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro u hu v hv heq
    rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
    simp at heq

/-- Explicit polynomial resource bound `eval n = c * (n + 1) ^ k`. -/
structure PolyBound where
  -- Leading multiplicative constant `c`.
  c : ℕ
  -- Polynomial degree exponent `k`.
  k : ℕ
  deriving DecidableEq, Repr

/-- Evaluate `p : PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : ℕ) : ℕ := p.c * (n + 1) ^ p.k

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b :=
  Nat.mul_le_mul_left p.c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.k)

/-- Pointwise upper bound on the sum of two polynomial bounds. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.c + q.c, max p.k q.k⟩

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add (p q : PolyBound) (n : ℕ) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  have h1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hp : (n + 1) ^ p.k ≤ (n + 1) ^ max p.k q.k :=
    Nat.pow_le_pow_right h1 (le_max_left _ _)
  have hq : (n + 1) ^ q.k ≤ (n + 1) ^ max p.k q.k :=
    Nat.pow_le_pow_right h1 (le_max_right _ _)
  calc
    p.eval n + q.eval n = p.c * (n + 1) ^ p.k + q.c * (n + 1) ^ q.k := rfl
    _ ≤ p.c * (n + 1) ^ max p.k q.k + q.c * (n + 1) ^ max p.k q.k :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)
    _ = (p.add q).eval n := by simp [PolyBound.add, PolyBound.eval, Nat.add_mul]

/-- Exact product of two polynomial bounds. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.c * q.c, p.k + q.k⟩

/-- `p.eval n * q.eval n = (p.mul q).eval n`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : ℕ) :
    p.eval n * q.eval n = (p.mul q).eval n := by
  simp only [PolyBound.mul, PolyBound.eval, Nat.pow_add]
  ring

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : ℕ) : PolyBound := ⟨c, 0⟩

/-- `(PolyBound.const c).eval n = c`. -/
@[simp] theorem PolyBound.eval_const (c n : ℕ) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Polynomial composition upper bound `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.c * (q.c + 1) ^ p.k, p.k * q.k⟩

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.le_comp (p q : PolyBound) (n : ℕ) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  have h1 : 1 ≤ (n + 1) ^ q.k := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hinner : q.eval n + 1 ≤ (q.c + 1) * (n + 1) ^ q.k := by
    simp only [PolyBound.eval, Nat.add_mul, one_mul]
    omega
  calc
    p.eval (q.eval n) = p.c * (q.eval n + 1) ^ p.k := rfl
    _ ≤ p.c * ((q.c + 1) * (n + 1) ^ q.k) ^ p.k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinner _)
    _ = (p.comp q).eval n := by
      simp only [PolyBound.comp, PolyBound.eval, Nat.mul_pow, ← Nat.pow_mul]
      rw [Nat.mul_comm q.k p.k, Nat.mul_assoc]

/-- Exponential resource bound `eval n = 2 ^ (p.eval n)` for `EXP` and `p₂`. -/
structure ExpBound where
  -- Polynomial exponent bound.
  exp : PolyBound
  deriving DecidableEq, Repr

/-- Evaluate `e : ExpBound` at `n` as `2 ^ (e.exp.eval n)`. -/
def ExpBound.eval (e : ExpBound) (n : ℕ) : ℕ := 2 ^ (e.exp.eval n)

/-- Every natural number `m` satisfies `m ≤ 2 ^ m`. -/
theorem nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m :=
  Nat.le_of_lt Nat.lt_two_pow_self

/-! ## Section 2: Pure-`ℚ` Non-Monotonic Adaptive Betting Games -/

/-- Chronological query-answer history, stored newest-first (`(q_t, A q_t) :: h`). -/
abbrev History := List (Word × Bool)

/-- Adaptive query selection strategy mapping a query-answer history to the next string `q_t`. -/
abbrev QueryOrder := History → Word

/-- State of an adaptive betting game: query history and current rational capital. -/
structure BetState where
  -- Queried strings and observed answers, newest-first.
  history : History
  -- Current rational capital `c_t ∈ ℚ`.
  cap : ℚ
  deriving DecidableEq, Repr

/-- A pure-`ℚ` non-monotonic adaptive betting game (BvMRSS 2000, Section 2):
from `initCap`, at each step it adaptively picks `nextQuery h` and places signed fair wager `bet h`. -/
structure BettingGame where
  -- Initial rational capital `c_0`.
  initCap : ℚ
  -- Adaptive next-query selector `q_t = nextQuery h`.
  nextQuery : QueryOrder
  -- Signed rational bet `β_t = bet h` (`+β_t` on `true`, `-β_t` on `false`).
  bet : History → ℚ

/-- Helper constructing a signed bet of stake `stake` predicting Boolean outcome `pred`. -/
def betOn (pred : Bool) (stake : ℚ) : ℚ :=
  if pred then stake else -stake

/-- `|betOn pred stake| = |stake|`. -/
@[simp] theorem abs_betOn (pred : Bool) (stake : ℚ) : |betOn pred stake| = |stake| := by
  cases pred <;> simp [betOn]

/-- Single step of a betting game upon observing oracle bit `ans`. -/
def BettingGame.step (G : BettingGame) (st : BetState) (ans : Bool) : BetState :=
  let q := G.nextQuery st.history
  let β := G.bet st.history
  ⟨(q, ans) :: st.history, st.cap + if ans then β else -β⟩

/-- Fairness identity: the sum of the two branch capitals after one step equals `2 * st.cap`. -/
theorem BettingGame.step_cap_sum (G : BettingGame) (st : BetState) :
    (G.step st false).cap + (G.step st true).cap = 2 * st.cap := by
  simp only [BettingGame.step, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Run `G` interactively against oracle `A` for `t` steps. -/
def BettingGame.runState (G : BettingGame) (A : Lang) : ℕ → BetState
  | 0 => ⟨[], G.initCap⟩
  | t + 1 =>
    let st := G.runState A t
    G.step st (A (G.nextQuery st.history))

/-- Capital of `G` against oracle `A` after `t` steps. -/
def BettingGame.capital (G : BettingGame) (A : Lang) (t : ℕ) : ℚ :=
  (G.runState A t).cap

/-- List of strings queried by `G` against `A` in the first `t` steps (newest-first). -/
def BettingGame.queries (G : BettingGame) (A : Lang) (t : ℕ) : List Word :=
  (G.runState A t).history.map Prod.fst

/-- Run `G` along an explicit list of oracle answer bits `σ = [b₀, ..., b_{k-1}]` (oldest-first). -/
def BettingGame.runOnBits (G : BettingGame) (σ : List Bool) : BetState :=
  σ.foldl G.step ⟨[], G.initCap⟩

/-- Capital of `G` along an explicit answer bit sequence `σ`. -/
def BettingGame.capitalOnBits (G : BettingGame) (σ : List Bool) : ℚ :=
  (G.runOnBits σ).cap

/-- `runOnBits` on the empty list returns the initial state. -/
@[simp] theorem BettingGame.runOnBits_nil (G : BettingGame) :
    G.runOnBits [] = ⟨[], G.initCap⟩ := rfl

/-- Appending one answer bit to `runOnBits` applies one `BettingGame.step`. -/
theorem BettingGame.runOnBits_append_singleton (G : BettingGame) (σ : List Bool) (b : Bool) :
    G.runOnBits (σ ++ [b]) = G.step (G.runOnBits σ) b := by
  simp [BettingGame.runOnBits, List.foldl_append]

/-- History length after `runOnBits σ` equals `σ.length`. -/
@[simp] theorem BettingGame.runOnBits_history_length (G : BettingGame) (σ : List Bool) :
    (G.runOnBits σ).history.length = σ.length := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ b ih =>
    rw [G.runOnBits_append_singleton, BettingGame.step]
    simp [ih]

/-- Sequence of oracle answers seen by `G` against `A` during its first `t` steps (oldest-first). -/
def BettingGame.oracleAnswers (G : BettingGame) (A : Lang) : ℕ → List Bool
  | 0 => []
  | t + 1 => G.oracleAnswers A t ++ [A (G.nextQuery (G.runState A t).history)]

/-- Length of `oracleAnswers G A t` is `t`. -/
@[simp] theorem BettingGame.oracleAnswers_length (G : BettingGame) (A : Lang) (t : ℕ) :
    (G.oracleAnswers A t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [BettingGame.oracleAnswers, ih]

/-- `runState G A t` coincides identically with `runOnBits G (oracleAnswers G A t)`. -/
theorem BettingGame.runState_eq_runOnBits (G : BettingGame) (A : Lang) (t : ℕ) :
    G.runState A t = G.runOnBits (G.oracleAnswers A t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [BettingGame.runState, BettingGame.oracleAnswers, G.runOnBits_append_singleton, ← ih]

/-- Every entry `(q, b)` in `(G.runState A t).history` agrees with the oracle `b = A q`. -/
theorem BettingGame.runState_history_sound (G : BettingGame) (A : Lang) (t : ℕ) :
    ∀ p ∈ (G.runState A t).history, p.2 = A p.1 := by
  induction t with
  | zero => intro p hp; simp [BettingGame.runState] at hp
  | succ t ih =>
    intro p hp
    simp only [BettingGame.runState, BettingGame.step, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · rfl
    · exact ih p hmem

/-- History length after `t` steps of `runState` is `t`. -/
@[simp] theorem BettingGame.runState_history_length (G : BettingGame) (A : Lang) (t : ℕ) :
    (G.runState A t).history.length = t := by
  rw [G.runState_eq_runOnBits, G.runOnBits_history_length, G.oracleAnswers_length]

/-- Validity of a non-monotonic betting game: non-negative initial capital, strict no-repeat
query invariant on every reachable history, and fair solvency `|β| ≤ cap` on every reachable
history. -/
structure BettingGame.Valid (G : BettingGame) : Prop where
  -- Initial capital is non-negative.
  initCap_nonneg : 0 ≤ G.initCap
  -- No reachable path ever re-queries a string already in its history.
  noRepeat : ∀ σ : List Bool,
    G.nextQuery (G.runOnBits σ).history ∉ (G.runOnBits σ).history.map Prod.fst
  -- Every reachable bet is solvent (`|β| ≤ cap`).
  solvent : ∀ σ : List Bool,
    |G.bet (G.runOnBits σ).history| ≤ (G.runOnBits σ).cap

/-- A valid betting game maintains non-negative capital along every bit sequence `σ`. -/
theorem BettingGame.Valid.capitalOnBits_nonneg {G : BettingGame} (hG : G.Valid) (σ : List Bool) :
    0 ≤ G.capitalOnBits σ := by
  induction σ using List.reverseRecOn with
  | nil => exact hG.initCap_nonneg
  | append_singleton σ b _ =>
    rw [BettingGame.capitalOnBits, G.runOnBits_append_singleton, BettingGame.step]
    have hsol := hG.solvent σ
    rw [abs_le] at hsol
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- A valid betting game maintains non-negative capital against every oracle `A` and step `t`. -/
theorem BettingGame.Valid.capital_nonneg {G : BettingGame} (hG : G.Valid) (A : Lang) (t : ℕ) :
    0 ≤ G.capital A t := by
  rw [BettingGame.capital, G.runState_eq_runOnBits]
  exact hG.capitalOnBits_nonneg _

/-- Along any reachable bit sequence `σ`, a valid betting game never repeats a query. -/
theorem BettingGame.Valid.runOnBits_queries_nodup {G : BettingGame} (hG : G.Valid) (σ : List Bool) :
    ((G.runOnBits σ).history.map Prod.fst).Nodup := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ b ih =>
    rw [G.runOnBits_append_singleton, BettingGame.step]
    exact List.nodup_cons.mpr ⟨hG.noRepeat σ, ih⟩

/-- Against any oracle `A`, a valid betting game queries pairwise distinct strings. -/
theorem BettingGame.Valid.queries_nodup {G : BettingGame} (hG : G.Valid) (A : Lang) (t : ℕ) :
    (G.queries A t).Nodup := by
  rw [BettingGame.queries, G.runState_eq_runOnBits]
  exact hG.runOnBits_queries_nodup _

/-- Unbounded success of `G` on language `A`: `limsup_t cap_G(A, t) = ∞`. -/
def BettingGame.Succeeds (G : BettingGame) (A : Lang) : Prop :=
  ∀ M : ℚ, ∃ t : ℕ, M ≤ G.capital A t

/-! ## Section 3: Exact Conservation Laws and Doob–Ville Maximal Prefix Bound -/

/-- Exact sum of capitals over all `2 ^ k` length-`k` answer paths equals `2 ^ k * G.initCap`. -/
theorem BettingGame.sum_capitalOnBits (G : BettingGame) (k : ℕ) :
    (∑ σ : Fin k → Bool, G.capitalOnBits (List.ofFn σ)) = (2 : ℚ) ^ k * G.initCap := by
  induction k with
  | zero =>
    simp [BettingGame.capitalOnBits]
  | succ k ih =>
    let splitEquiv : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun σ => (fun i => σ i.castSucc, σ (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun σ => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.snoc_castSucc]
        right_inv := fun ⟨τ, b⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp }
    have hofFn : ∀ p : (Fin k → Bool) × Bool,
        List.ofFn (splitEquiv.symm p) = List.ofFn p.1 ++ [p.2] := by
      intro ⟨τ, b⟩
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases hlt : i < k
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp; exact hlt), List.getElem_ofFn]
          change Fin.snoc (α := fun _ => Bool) τ b (⟨i, hlt⟩ : Fin k).castSucc = τ ⟨i, hlt⟩
          exact Fin.snoc_castSucc (α := fun _ => Bool) b τ ⟨i, hlt⟩
        · have hik : i = k := by simp at hi1; omega
          subst hik
          rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
          change Fin.snoc (α := fun _ => Bool) τ b (Fin.last i) = b
          exact Fin.snoc_last (α := fun _ => Bool) b τ
    rw [Fintype.sum_equiv splitEquiv _ (fun p => G.capitalOnBits (List.ofFn p.1 ++ [p.2]))
      (fun σ => by rw [← hofFn, splitEquiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    have hpair : ∀ τ : Fin k → Bool,
        (∑ b : Bool, G.capitalOnBits (List.ofFn τ ++ [b])) = 2 * G.capitalOnBits (List.ofFn τ) := by
      intro τ
      rw [Fintype.sum_bool, add_comm]
      simpa only [BettingGame.capitalOnBits, G.runOnBits_append_singleton] using
        G.step_cap_sum (G.runOnBits (List.ofFn τ))
    simp_rw [hpair, ← Finset.mul_sum, ih]
    rw [pow_succ']
    ring

/-- **Exact Adaptive Decision-Tree Capital Conservation (`bvmrss00_betting_conservation`):**
For every betting game `G` and horizon `k`, the uniform average capital across all `2 ^ k`
binary answer paths equals `G.initCap`. -/
theorem bvmrss00_betting_conservation (G : BettingGame) (k : ℕ) :
    (∑ σ : Fin k → Bool, G.capitalOnBits (List.ofFn σ)) / ((2 : ℚ) ^ k) = G.initCap := by
  rw [G.sum_capitalOnBits]
  have hne : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [hne]

/-- Extend a finite oracle table `f : {w // w ∈ U} → Bool` to all of `{0,1}*` by `false` outside `U`. -/
def extendFinsetOracle (U : Finset Word) (f : {w // w ∈ U} → Bool) : Lang :=
  fun w => if hw : w ∈ U then f ⟨w, hw⟩ else false

/-- Helper: run `G` for `k` additional steps starting from an arbitrary state `st` against oracle `A`. -/
def BettingGame.runFrom (G : BettingGame) (A : Lang) : ℕ → BetState → BetState
  | 0, st => st
  | k + 1, st => G.runFrom A k (G.step st (A (G.nextQuery st.history)))

/-- `runFrom` starting from `⟨[], G.initCap⟩` agrees with `runState`. -/
theorem BettingGame.runFrom_zero_state (G : BettingGame) (A : Lang) (k : ℕ) :
    G.runFrom A k ⟨[], G.initCap⟩ = G.runState A k := by
  have haux : ∀ (m : ℕ) (t : ℕ), G.runFrom A m (G.runState A t) = G.runState A (t + m) := by
    intro m
    induction m with
    | zero => intro t; rfl
    | succ m ih =>
      intro t
      rw [BettingGame.runFrom, show G.step (G.runState A t) (A (G.nextQuery (G.runState A t).history)) =
        G.runState A (t + 1) from rfl, ih (t + 1), Nat.add_assoc, Nat.add_comm 1 m]
  simpa [BettingGame.runState] using haux k 0

/-- Helper: partial oracle consistency predicate: `f` agrees with every `(q, b)` recorded in `h`. -/
def OracleAgreesWith (U : Finset Word) (h : History) (f : {w // w ∈ U} → Bool) : Prop :=
  ∀ p ∈ h, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2

private theorem card_agrees_count (U : Finset Word) (h : History)
    (hnodup : (h.map Prod.fst).Nodup) (hsub : ∀ p ∈ h, p.1 ∈ U) :
    (Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
      ∀ p ∈ h, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2)).card * 2 ^ h.length = 2 ^ U.card := by
  classical
  induction h with
  | nil =>
    simp
  | cons qb h ih =>
    rcases qb with ⟨q, b⟩
    have hqU : q ∈ U := hsub (q, b) (List.mem_cons_self ..)
    have hqNotMem : q ∉ h.map Prod.fst := (List.nodup_cons.mp hnodup).1
    have hnodup' : (h.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hsub' : ∀ p ∈ h, p.1 ∈ U := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
    let S := Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
      ∀ p ∈ h, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2)
    let Strue := S.filter (fun f => f ⟨q, hqU⟩ = b)
    let Sfalse := S.filter (fun f => f ⟨q, hqU⟩ = !b)
    have hfiltEq : Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
        ∀ p ∈ (q, b) :: h, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2) = Strue := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, forall_eq_or_imp,
        Strue, S]
      constructor
      · rintro ⟨⟨_, hfq⟩, hrest⟩; exact ⟨hrest, hfq⟩
      · rintro ⟨hrest, hfq⟩; exact ⟨⟨hqU, hfq⟩, hrest⟩
    let flip : ({w // w ∈ U} → Bool) → ({w // w ∈ U} → Bool) :=
      fun f x => if x = ⟨q, hqU⟩ then !f x else f x
    have hflip_inv : ∀ f, flip (flip f) = f := by
      intro f; funext x; by_cases hx : x = ⟨q, hqU⟩ <;> simp [flip, hx]
    have hflip_maps : ∀ f ∈ Strue, flip f ∈ Sfalse := by
      intro f hf
      simp only [Strue, Sfalse, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      refine ⟨fun p hp => ?_, by simp [flip, hf.2]⟩
      obtain ⟨hw, hfp⟩ := hf.1 p hp
      refine ⟨hw, ?_⟩
      have hne : (⟨p.1, hw⟩ : {w // w ∈ U}) ≠ ⟨q, hqU⟩ := by
        intro heq
        have hpq : p.1 = q := congrArg Subtype.val heq
        exact hqNotMem (hpq ▸ List.mem_map_of_mem hp)
      simp [flip, hne, hfp]
    have hflip_maps_back : ∀ f ∈ Sfalse, flip f ∈ Strue := by
      intro f hf
      simp only [Strue, Sfalse, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      refine ⟨fun p hp => ?_, by simp [flip, hf.2]⟩
      obtain ⟨hw, hfp⟩ := hf.1 p hp
      refine ⟨hw, ?_⟩
      have hne : (⟨p.1, hw⟩ : {w // w ∈ U}) ≠ ⟨q, hqU⟩ := by
        intro heq
        have hpq : p.1 = q := congrArg Subtype.val heq
        exact hqNotMem (hpq ▸ List.mem_map_of_mem hp)
      simp [flip, hne, hfp]
    have hcard_eq : Strue.card = Sfalse.card := by
      refine Finset.card_bij (fun f _ => flip f) hflip_maps ?_ ?_
      · intro f₁ _ f₂ _ h; have := congrArg flip h; simpa [hflip_inv] using this
      · intro g hg; exact ⟨flip g, hflip_maps_back g hg, hflip_inv g⟩
    have hunion : Strue ∪ Sfalse = S := by
      ext f
      simp only [Finset.mem_union, Strue, Sfalse, Finset.mem_filter]
      constructor
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      · intro hS
        cases hb : b <;> cases hfq : f ⟨q, hqU⟩ <;> simp [hS]
    have hdisj : Disjoint Strue Sfalse := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Strue, Sfalse, Finset.mem_filter] at hf1 hf2
      cases hb : b <;> simp [hb] at hf1 hf2 <;> simp [hf1.2] at hf2
    have hScard : S.card = 2 * Strue.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]; omega
    rw [hfiltEq, List.length_cons, Nat.pow_succ]
    have hih := ih hnodup' hsub'
    change S.card * 2 ^ h.length = 2 ^ U.card at hih
    rw [hScard] at hih
    linarith

private theorem sum_runFrom_agrees (G : BettingGame) (U : Finset Word) (k : ℕ) :
    ∀ (σ : List Bool),
      (∀ τ : List Bool, τ.length ≤ k →
        G.nextQuery (G.runOnBits (σ ++ τ)).history ∈ U) →
      (∀ p ∈ (G.runOnBits σ).history, p.1 ∈ U) →
      G.Valid →
      (∑ f ∈ Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
          ∀ p ∈ (G.runOnBits σ).history, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2),
        (G.runFrom (extendFinsetOracle U f) k (G.runOnBits σ)).cap) =
      ((Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
          ∀ p ∈ (G.runOnBits σ).history, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2)).card : ℚ) *
        (G.runOnBits σ).cap := by
  classical
  induction k with
  | zero =>
    intro σ _ _ _
    simp [BettingGame.runFrom]
  | succ k ih =>
    intro σ hclosed hsub hG
    set st := G.runOnBits σ
    set q := G.nextQuery st.history
    have hqU : q ∈ U := by
      have h0 := hclosed [] (Nat.zero_le _)
      simpa [st, q] using h0
    let S := Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
      ∀ p ∈ st.history, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2)
    let Sf := S.filter (fun f => f ⟨q, hqU⟩ = false)
    let St := S.filter (fun f => f ⟨q, hqU⟩ = true)
    have hSf_eq : Sf = Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
        ∀ p ∈ (G.runOnBits (σ ++ [false])).history, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2) := by
      ext f
      simp only [Sf, S, G.runOnBits_append_singleton, BettingGame.step, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hqU, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    have hSt_eq : St = Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
        ∀ p ∈ (G.runOnBits (σ ++ [true])).history, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2) := by
      ext f
      simp only [St, S, G.runOnBits_append_singleton, BettingGame.step, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hqU, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    have hunion : Sf ∪ St = S := by
      ext f
      simp only [Finset.mem_union, Sf, St, Finset.mem_filter]
      constructor
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      · intro hS; cases f ⟨q, hqU⟩ <;> simp [hS]
    have hdisj : Disjoint Sf St := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Sf, St, Finset.mem_filter] at hf1 hf2
      simp [hf1.2] at hf2
    have hstepF : ∀ f ∈ Sf,
        G.runFrom (extendFinsetOracle U f) (k + 1) st =
          G.runFrom (extendFinsetOracle U f) k (G.runOnBits (σ ++ [false])) := by
      intro f hf
      have hfq : f ⟨q, hqU⟩ = false := (Finset.mem_filter.mp hf).2
      rw [BettingGame.runFrom, G.runOnBits_append_singleton]
      simp [extendFinsetOracle, hqU, hfq, st, q]
    have hstepT : ∀ f ∈ St,
        G.runFrom (extendFinsetOracle U f) (k + 1) st =
          G.runFrom (extendFinsetOracle U f) k (G.runOnBits (σ ++ [true])) := by
      intro f hf
      have hfq : f ⟨q, hqU⟩ = true := (Finset.mem_filter.mp hf).2
      rw [BettingGame.runFrom, G.runOnBits_append_singleton]
      simp [extendFinsetOracle, hqU, hfq, st, q]
    have hihF := ih (σ ++ [false])
      (fun τ hτ => by
        rw [List.append_assoc]
        exact hclosed (false :: τ) (by simp; omega))
      (fun p hp => by
        rw [G.runOnBits_append_singleton, BettingGame.step, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact hqU
        · exact hsub p hmem)
      hG
    have hihT := ih (σ ++ [true])
      (fun τ hτ => by
        rw [List.append_assoc]
        exact hclosed (true :: τ) (by simp; omega))
      (fun p hp => by
        rw [G.runOnBits_append_singleton, BettingGame.step, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact hqU
        · exact hsub p hmem)
      hG
    change (∑ f ∈ S, (G.runFrom (extendFinsetOracle U f) (k + 1) st).cap) = (S.card : ℚ) * st.cap
    rw [← hunion, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl (fun f hf => congrArg BetState.cap (hstepF f hf))]
    rw [Finset.sum_congr rfl (fun f hf => congrArg BetState.cap (hstepT f hf))]
    rw [hSf_eq, hihF, ← hSf_eq, hSt_eq, hihT, ← hSt_eq]
    have hcardF := card_agrees_count U (G.runOnBits (σ ++ [false])).history
      (hG.runOnBits_queries_nodup _)
      (fun p hp => by
        rw [G.runOnBits_append_singleton, BettingGame.step, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact hqU
        · exact hsub p hmem)
    have hcardT := card_agrees_count U (G.runOnBits (σ ++ [true])).history
      (hG.runOnBits_queries_nodup _)
      (fun p hp => by
        rw [G.runOnBits_append_singleton, BettingGame.step, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact hqU
        · exact hsub p hmem)
    rw [← hSf_eq, G.runOnBits_history_length] at hcardF
    rw [← hSt_eq, G.runOnBits_history_length] at hcardT
    have hpowPos : 0 < 2 ^ (σ ++ [false]).length := Nat.two_pow_pos _
    have hcardEqNat : Sf.card = St.card := by
      have hlen : (σ ++ [false]).length = (σ ++ [true]).length := by simp
      rw [← hlen] at hcardT
      exact Nat.eq_of_mul_eq_mul_right hpowPos (hcardF.trans hcardT.symm)
    have hScard : (Sf ∪ St).card = Sf.card + St.card := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hScard
    have hSfQ : (Sf.card : ℚ) = (St.card : ℚ) := by exact_mod_cast hcardEqNat
    have hSQ : (S.card : ℚ) = 2 * (Sf.card : ℚ) := by
      have : S.card = 2 * Sf.card := by omega
      exact_mod_cast this
    have hsumCap := G.step_cap_sum st
    rw [G.runOnBits_append_singleton, G.runOnBits_append_singleton]
    rw [hunion, hSQ, ← hSfQ]
    nlinarith

/-- **Exact Full-Oracle Capital Conservation (`bvmrss00_betting_oracle_conservation`):**
For any valid non-monotonic betting game `G` and any finite query universe `U : Finset Word`
closed under `G`'s `k`-step query tree, the uniform average capital across all `2 ^ |U|` oracles
on `U` equals `G.initCap`. Crucially uses `G.Valid.noRepeat` (distinct queries). -/
theorem bvmrss00_betting_oracle_conservation {G : BettingGame} (hG : G.Valid)
    (U : Finset Word) (k : ℕ)
    (hclosed : ∀ τ : List Bool, τ.length ≤ k → G.nextQuery (G.runOnBits τ).history ∈ U) :
    (∑ f : {w // w ∈ U} → Bool, G.capital (extendFinsetOracle U f) k) / ((2 : ℚ) ^ U.card) =
      G.initCap := by
  classical
  have hsum := sum_runFrom_agrees G U k [] (by simpa using hclosed) (by simp) hG
  have hfilt : Finset.univ.filter (fun f : {w // w ∈ U} → Bool =>
      ∀ p ∈ (G.runOnBits []).history, ∃ hw : p.1 ∈ U, f ⟨p.1, hw⟩ = p.2) = Finset.univ := by
    ext f; simp
  rw [hfilt] at hsum
  have hcard : (Finset.univ : Finset ({w // w ∈ U} → Bool)).card = 2 ^ U.card := by
    simp
  have hcap : ∀ f : {w // w ∈ U} → Bool,
      (G.runFrom (extendFinsetOracle U f) k (G.runOnBits [])).cap =
        G.capital (extendFinsetOracle U f) k := fun f => by
    rw [BettingGame.capital, ← G.runFrom_zero_state]; rfl
  simp_rw [hcap] at hsum
  rw [hsum, hcard, BettingGame.runOnBits_nil]
  have hne : ((2 : ℚ) ^ U.card) ≠ 0 := pow_ne_zero U.card (by norm_num)
  push_cast
  field_simp [hne]

/-- Maximum capital reached by `G` along all prefixes of bit sequence `σ`. -/
def BettingGame.maxCapitalOnBits (G : BettingGame) (σ : List Bool) : ℚ :=
  σ.foldl (fun acc b =>
    let st' := G.step acc.1 b
    (st', max acc.2 st'.cap)) (⟨[], G.initCap⟩, G.initCap) |>.2

private theorem BettingGame.maxCapitalOnBits_fst (G : BettingGame) (σ : List Bool) :
    (σ.foldl (fun acc b =>
      let st' := G.step acc.1 b
      (st', max acc.2 st'.cap)) (⟨[], G.initCap⟩, G.initCap)).1 = G.runOnBits σ := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ b ih =>
    simp [List.foldl_append, G.runOnBits_append_singleton, ih]

/-- Appending one answer bit updates `maxCapitalOnBits` by taking `max` with the new capital. -/
theorem BettingGame.maxCapitalOnBits_append_singleton (G : BettingGame) (σ : List Bool) (b : Bool) :
    G.maxCapitalOnBits (σ ++ [b]) = max (G.maxCapitalOnBits σ) (G.capitalOnBits (σ ++ [b])) := by
  unfold BettingGame.maxCapitalOnBits BettingGame.capitalOnBits
  rw [List.foldl_append, G.runOnBits_append_singleton]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [G.maxCapitalOnBits_fst σ]

/-- `G.maxCapitalOnBits [] = G.initCap`. -/
@[simp] theorem BettingGame.maxCapitalOnBits_nil (G : BettingGame) :
    G.maxCapitalOnBits [] = G.initCap := rfl

/-- `G.capitalOnBits σ ≤ G.maxCapitalOnBits σ` for every bit sequence `σ`. -/
theorem BettingGame.capitalOnBits_le_max (G : BettingGame) (σ : List Bool) :
    G.capitalOnBits σ ≤ G.maxCapitalOnBits σ := by
  cases σ using List.reverseRecOn with
  | nil => exact le_refl _
  | append_singleton σ b =>
    rw [G.maxCapitalOnBits_append_singleton]
    exact le_max_right _ _

/-- `maxCapitalOnBits` is monotone under appending bits. -/
theorem BettingGame.maxCapitalOnBits_mono (G : BettingGame) (σ τ : List Bool) :
    G.maxCapitalOnBits σ ≤ G.maxCapitalOnBits (σ ++ τ) := by
  induction τ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ b ih =>
    rw [← List.append_assoc, G.maxCapitalOnBits_append_singleton]
    exact le_trans ih (le_max_left _ _)

/-- Extract the chronological (oldest-first) list of observed answer bits from a newest-first history. -/
def historyBits (h : History) : List Bool :=
  (h.map Prod.snd).reverse

/-- For any `σ`, `historyBits (G.runOnBits σ).history = σ`. -/
@[simp] theorem BettingGame.historyBits_runOnBits (G : BettingGame) (σ : List Bool) :
    historyBits (G.runOnBits σ).history = σ := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ b ih =>
    rw [G.runOnBits_append_singleton, BettingGame.step]
    simp [historyBits] at ih ⊢
    exact ih

/-- Stopping-time betting game `stopAt M G`: follows the exact same query order as `G`,
and bets `G.bet h` while `G`'s running maximum capital is `< M`, then bets `0` once `M` is hit. -/
def BettingGame.stopAt (G : BettingGame) (M : ℚ) : BettingGame where
  initCap := G.initCap
  nextQuery := G.nextQuery
  bet := fun h =>
    if M ≤ G.maxCapitalOnBits (historyBits h) then 0 else G.bet h

/-- `stopAt M G` produces the exact same query history as `G` along every bit sequence `σ`. -/
theorem BettingGame.stopAt_history (G : BettingGame) (M : ℚ) (σ : List Bool) :
    ((G.stopAt M).runOnBits σ).history = (G.runOnBits σ).history := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ b ih =>
    rw [(G.stopAt M).runOnBits_append_singleton, G.runOnBits_append_singleton]
    simp only [BettingGame.step]
    rw [ih]
    rfl

/-- Before reaching threshold `M`, `stopAt M G` tracks `G`'s capital identically; once `M` is
reached, `stopAt M G` stays at `≥ M`. -/
theorem BettingGame.stopAt_cap_spec (G : BettingGame) (M : ℚ) (σ : List Bool) :
    (G.maxCapitalOnBits σ < M → (G.stopAt M).capitalOnBits σ = G.capitalOnBits σ) ∧
    (M ≤ G.maxCapitalOnBits σ → M ≤ (G.stopAt M).capitalOnBits σ) := by
  induction σ using List.reverseRecOn with
  | nil =>
    simp [BettingGame.capitalOnBits, BettingGame.stopAt]
  | append_singleton σ b ih =>
    rw [G.maxCapitalOnBits_append_singleton]
    have hhist : ((G.stopAt M).runOnBits σ).history = (G.runOnBits σ).history :=
      G.stopAt_history M σ
    have hstep : (G.stopAt M).capitalOnBits (σ ++ [b]) =
        (G.stopAt M).capitalOnBits σ +
          if b then (if M ≤ G.maxCapitalOnBits σ then 0 else G.bet (G.runOnBits σ).history)
          else -(if M ≤ G.maxCapitalOnBits σ then 0 else G.bet (G.runOnBits σ).history) := by
      rw [BettingGame.capitalOnBits, (G.stopAt M).runOnBits_append_singleton]
      simp only [BettingGame.step]
      change (G.stopAt M).capitalOnBits σ + _ = _
      rw [hhist]
      simp only [BettingGame.stopAt, G.historyBits_runOnBits]
    by_cases hhit : M ≤ G.maxCapitalOnBits σ
    · have hconst : (G.stopAt M).capitalOnBits (σ ++ [b]) = (G.stopAt M).capitalOnBits σ := by
        rw [hstep]; simp only [hhit, ↓reduceIte]; cases b <;> simp
      refine ⟨fun hlt => absurd (le_trans hhit (le_max_left _ _)) (not_le_of_gt hlt),
        fun _ => by rw [hconst]; exact ih.2 hhit⟩
    · have hlt_prev : G.maxCapitalOnBits σ < M := lt_of_not_ge hhit
      have heq_prev : (G.stopAt M).capitalOnBits σ = G.capitalOnBits σ := ih.1 hlt_prev
      have heq_now : (G.stopAt M).capitalOnBits (σ ++ [b]) = G.capitalOnBits (σ ++ [b]) := by
        rw [hstep, heq_prev]
        simp only [hhit, ↓reduceIte]
        simp [BettingGame.capitalOnBits, G.runOnBits_append_singleton, BettingGame.step]
      refine ⟨fun _ => heq_now, fun hge => ?_⟩
      rw [heq_now]
      rcases le_max_iff.mp hge with h1 | h2
      · exact absurd h1 hhit
      · exact h2

/-- `stopAt M G` is a valid betting game whenever `G` is valid. -/
theorem BettingGame.Valid.stopAt_valid {G : BettingGame} (hG : G.Valid) (M : ℚ) :
    (G.stopAt M).Valid := by
  refine ⟨hG.initCap_nonneg, ?_, ?_⟩
  · intro σ
    rw [G.stopAt_history M σ]
    exact hG.noRepeat σ
  · intro σ
    have hhist := G.stopAt_history M σ
    change |(G.stopAt M).bet ((G.stopAt M).runOnBits σ).history| ≤ (G.stopAt M).capitalOnBits σ
    rw [hhist]
    change |if M ≤ G.maxCapitalOnBits (historyBits (G.runOnBits σ).history) then 0
        else G.bet (G.runOnBits σ).history| ≤ (G.stopAt M).capitalOnBits σ
    rw [G.historyBits_runOnBits]
    by_cases hhit : M ≤ G.maxCapitalOnBits σ
    · simp only [hhit, ↓reduceIte, abs_zero]
      by_cases hM : 0 ≤ M
      · exact le_trans hM ((G.stopAt_cap_spec M σ).2 hhit)
      · have hzero : 0 ≤ (G.stopAt M).capitalOnBits σ := by
          clear hM hhist hhit
          induction σ using List.reverseRecOn with
          | nil => exact hG.initCap_nonneg
          | append_singleton τ b ihτ =>
            by_cases hτ : M ≤ G.maxCapitalOnBits τ
            · have hstep : (G.stopAt M).capitalOnBits (τ ++ [b]) = (G.stopAt M).capitalOnBits τ := by
                rw [BettingGame.capitalOnBits, (G.stopAt M).runOnBits_append_singleton]
                simp only [BettingGame.step]
                change (G.stopAt M).capitalOnBits τ + _ = _
                rw [G.stopAt_history M τ]
                change (G.stopAt M).capitalOnBits τ +
                  (if b then (if M ≤ G.maxCapitalOnBits (historyBits (G.runOnBits τ).history) then 0 else _)
                   else -(if M ≤ G.maxCapitalOnBits (historyBits (G.runOnBits τ).history) then 0 else _)) = _
                rw [G.historyBits_runOnBits]
                simp only [hτ, ↓reduceIte]
                cases b <;> simp
              rw [hstep]; exact ihτ
            · have hlt : G.maxCapitalOnBits τ < M := lt_of_not_ge hτ
              have hprev : (G.stopAt M).capitalOnBits τ = G.capitalOnBits τ :=
                (G.stopAt_cap_spec M τ).1 hlt
              have heq : (G.stopAt M).capitalOnBits (τ ++ [b]) = G.capitalOnBits (τ ++ [b]) := by
                rw [BettingGame.capitalOnBits, (G.stopAt M).runOnBits_append_singleton,
                  BettingGame.capitalOnBits, G.runOnBits_append_singleton]
                simp only [BettingGame.step]
                change (G.stopAt M).capitalOnBits τ + _ = G.capitalOnBits τ + _
                rw [G.stopAt_history M τ, hprev]
                simp only [BettingGame.stopAt, G.historyBits_runOnBits, hτ, ↓reduceIte]
              rw [heq]; exact hG.capitalOnBits_nonneg _
        exact hzero
    · simp only [hhit, ↓reduceIte]
      have heq := (G.stopAt_cap_spec M σ).1 (lt_of_not_ge hhit)
      rw [heq]
      exact hG.solvent σ

/-- **Exact Doob–Ville Maximal Prefix Probability Bound (`bvmrss00_ville_prefix_bound`):**
For any valid non-monotonic betting game `G`, horizon `k`, and threshold `M > 0`, the fraction of
`k`-bit answer paths whose running maximum capital ever reaches `M` is at most `G.initCap / M`. -/
theorem bvmrss00_ville_prefix_bound {G : BettingGame} (hG : G.Valid) (k : ℕ) {M : ℚ} (hM : 0 < M) :
    ((Finset.univ.filter (fun σ : Fin k → Bool =>
      M ≤ G.maxCapitalOnBits (List.ofFn σ))).card : ℚ) / ((2 : ℚ) ^ k) ≤ G.initCap / M := by
  let S := Finset.univ.filter (fun σ : Fin k → Bool => M ≤ G.maxCapitalOnBits (List.ofFn σ))
  have hstop_valid := hG.stopAt_valid M
  have hsum_le : (S.card : ℚ) * M ≤ ∑ σ : Fin k → Bool, (G.stopAt M).capitalOnBits (List.ofFn σ) := by
    calc
      (S.card : ℚ) * M = ∑ _σ ∈ S, M := by simp
      _ ≤ ∑ σ ∈ S, (G.stopAt M).capitalOnBits (List.ofFn σ) :=
        Finset.sum_le_sum (fun σ hσ => (G.stopAt_cap_spec M (List.ofFn σ)).2 (Finset.mem_filter.mp hσ).2)
      _ ≤ ∑ σ : Fin k → Bool, (G.stopAt M).capitalOnBits (List.ofFn σ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun σ => hstop_valid.capitalOnBits_nonneg _)
  have hcons := (G.stopAt M).sum_capitalOnBits k
  have h2k : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  rw [hcons] at hsum_le
  change (S.card : ℚ) * M ≤ (2 : ℚ) ^ k * G.initCap at hsum_le
  rw [div_le_div_iff₀ h2k hM]
  nlinarith

/-! ## Section 4: Classical Lutz Martingales, Embedding, and Finite-Union Laws -/

/-- Classical pure-`ℚ` Lutz martingale betting on strings strictly in length-lexicographic order. -/
structure LutzMartingale where
  -- Martingale value `d(w) ∈ ℚ` after seeing characteristic prefix `w : List Bool`.
  val : List Bool → ℚ
  -- Non-negativity `0 ≤ d(w)`.
  nonneg : ∀ w, 0 ≤ val w
  -- Martingale fairness `d(w0) + d(w1) = 2 * d(w)`.
  fair : ∀ w, val (w ++ [false]) + val (w ++ [true]) = 2 * val w

/-- Characteristic prefix of language `A` on the first `t` length-lexicographic strings. -/
def charPrefix (A : Lang) (t : ℕ) : List Bool :=
  (List.range t).map (fun i => A (natToWord i))

/-- `charPrefix A 0 = []`. -/
@[simp] theorem charPrefix_zero (A : Lang) : charPrefix A 0 = [] := rfl

/-- `charPrefix A (t + 1) = charPrefix A t ++ [A (natToWord t)]`. -/
theorem charPrefix_succ (A : Lang) (t : ℕ) :
    charPrefix A (t + 1) = charPrefix A t ++ [A (natToWord t)] := by
  simp [charPrefix, List.range_succ]

/-- Success of a Lutz martingale `d` on language `A`: `limsup_t d(A ↾ t) = ∞`. -/
def LutzMartingale.Succeeds (d : LutzMartingale) (A : Lang) : Prop :=
  ∀ M : ℚ, ∃ t : ℕ, M ≤ d.val (charPrefix A t)

/-- Pointwise sum of two Lutz martingales (classical finite-union closure). -/
def LutzMartingale.add (d₁ d₂ : LutzMartingale) : LutzMartingale where
  val w := d₁.val w + d₂.val w
  nonneg w := add_nonneg (d₁.nonneg w) (d₂.nonneg w)
  fair w := by linarith [d₁.fair w, d₂.fair w]

/-- `LutzMartingale.add` succeeds on the union `S^∞[d₁] ∪ S^∞[d₂]`. -/
theorem LutzMartingale.add_succeeds (d₁ d₂ : LutzMartingale) (A : Lang)
    (h : d₁.Succeeds A ∨ d₂.Succeeds A) : (d₁.add d₂).Succeeds A := by
  intro M
  rcases h with h1 | h2
  · obtain ⟨t, ht⟩ := h1 M
    exact ⟨t, by simp only [LutzMartingale.add]; linarith [d₂.nonneg (charPrefix A t)]⟩
  · obtain ⟨t, ht⟩ := h2 M
    exact ⟨t, by simp only [LutzMartingale.add]; linarith [d₁.nonneg (charPrefix A t)]⟩

/-- Embed any classical Lutz martingale `d` as a monotonic (length-lex) `BettingGame`. -/
def LutzMartingale.toBettingGame (d : LutzMartingale) : BettingGame where
  initCap := d.val []
  nextQuery h := natToWord h.length
  bet h := (d.val (historyBits h ++ [true]) - d.val (historyBits h ++ [false])) / 2

/-- Along every bit sequence `σ`, `d.toBettingGame` tracks `d.val σ` identically and queries
`natToWord 0, ..., natToWord (σ.length - 1)`. -/
theorem LutzMartingale.toBettingGame_runOnBits (d : LutzMartingale) (σ : List Bool) :
    d.toBettingGame.capitalOnBits σ = d.val σ ∧
    ∀ q ∈ (d.toBettingGame.runOnBits σ).history.map Prod.fst, wordToNat q < σ.length := by
  induction σ using List.reverseRecOn with
  | nil => simp [BettingGame.capitalOnBits, LutzMartingale.toBettingGame]
  | append_singleton σ b ih =>
    have hfair := d.fair σ
    have hcap : d.toBettingGame.capitalOnBits (σ ++ [b]) = d.val (σ ++ [b]) := by
      simp only [BettingGame.capitalOnBits, d.toBettingGame.runOnBits_append_singleton,
        BettingGame.step]
      change d.toBettingGame.capitalOnBits σ +
        (if b then d.toBettingGame.bet (d.toBettingGame.runOnBits σ).history
         else -d.toBettingGame.bet (d.toBettingGame.runOnBits σ).history) = d.val (σ ++ [b])
      rw [ih.1]
      change d.val σ + (if b then (d.val (historyBits (d.toBettingGame.runOnBits σ).history ++ [true]) -
          d.val (historyBits (d.toBettingGame.runOnBits σ).history ++ [false])) / 2
        else -((d.val (historyBits (d.toBettingGame.runOnBits σ).history ++ [true]) -
          d.val (historyBits (d.toBettingGame.runOnBits σ).history ++ [false])) / 2)) = d.val (σ ++ [b])
      rw [d.toBettingGame.historyBits_runOnBits]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    refine ⟨hcap, ?_⟩
    intro q hq
    rw [d.toBettingGame.runOnBits_append_singleton, BettingGame.step, List.map_cons,
      List.mem_cons] at hq
    rcases hq with rfl | hmem
    · simp [LutzMartingale.toBettingGame]
    · have := ih.2 q hmem
      simp; omega

/-- Every classical Lutz martingale embeds as a valid `BettingGame`. -/
theorem LutzMartingale.toBettingGame_valid (d : LutzMartingale) : d.toBettingGame.Valid := by
  refine ⟨d.nonneg [], ?_, ?_⟩
  · intro σ hmem
    have hlt := (d.toBettingGame_runOnBits σ).2 _ hmem
    simp [LutzMartingale.toBettingGame] at hlt
  · intro σ
    have hcap := (d.toBettingGame_runOnBits σ).1
    have hfair := d.fair σ
    have h0 := d.nonneg (σ ++ [false])
    have h1 := d.nonneg (σ ++ [true])
    change |(d.val (historyBits (d.toBettingGame.runOnBits σ).history ++ [true]) -
        d.val (historyBits (d.toBettingGame.runOnBits σ).history ++ [false])) / 2| ≤
      d.toBettingGame.capitalOnBits σ
    rw [d.toBettingGame.historyBits_runOnBits, hcap, abs_le]
    constructor <;> linarith

/-- `d.toBettingGame` sees `oracleAnswers = charPrefix A t` and attains capital `d.val (charPrefix A t)`. -/
theorem LutzMartingale.toBettingGame_capital_eq (d : LutzMartingale) (A : Lang) (t : ℕ) :
    d.toBettingGame.oracleAnswers A t = charPrefix A t ∧
    d.toBettingGame.capital A t = d.val (charPrefix A t) := by
  have hans : d.toBettingGame.oracleAnswers A t = charPrefix A t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [BettingGame.oracleAnswers, charPrefix_succ, ih]
      simp [LutzMartingale.toBettingGame]
  refine ⟨hans, ?_⟩
  rw [BettingGame.capital, d.toBettingGame.runState_eq_runOnBits, hans]
  exact (d.toBettingGame_runOnBits (charPrefix A t)).1

/-- Exact equivalence of success between a Lutz martingale `d` and `d.toBettingGame`. -/
theorem bvmrss00_monotone_embeds_nonmonotone_raw (d : LutzMartingale) :
    d.toBettingGame.Valid ∧
    (∀ A t, d.toBettingGame.capital A t = d.val (charPrefix A t)) ∧
    (∀ A, d.Succeeds A ↔ d.toBettingGame.Succeeds A) := by
  refine ⟨d.toBettingGame_valid, fun A t => (d.toBettingGame_capital_eq A t).2, fun A => ?_⟩
  simp only [LutzMartingale.Succeeds, BettingGame.Succeeds, (d.toBettingGame_capital_eq A _).2]

/-- Direct sum of two betting games sharing the same query order (`G₁.nextQuery = G₂.nextQuery`). -/
def sameOrderSum (G₁ G₂ : BettingGame) : BettingGame where
  initCap := G₁.initCap + G₂.initCap
  nextQuery := G₁.nextQuery
  bet h := G₁.bet h + G₂.bet h

/-- Exact capital additivity of `sameOrderSum` when `G₁.nextQuery = G₂.nextQuery`. -/
theorem sameOrderSum_spec {G₁ G₂ : BettingGame} (hord : G₁.nextQuery = G₂.nextQuery)
    (h1 : G₁.Valid) (h2 : G₂.Valid) :
    (sameOrderSum G₁ G₂).Valid ∧
    (∀ A t, (sameOrderSum G₁ G₂).capital A t = G₁.capital A t + G₂.capital A t) ∧
    (∀ A, G₁.Succeeds A ∨ G₂.Succeeds A → (sameOrderSum G₁ G₂).Succeeds A) := by
  have hrun : ∀ σ : List Bool,
      ((sameOrderSum G₁ G₂).runOnBits σ).history = (G₁.runOnBits σ).history ∧
      (G₂.runOnBits σ).history = (G₁.runOnBits σ).history ∧
      (sameOrderSum G₁ G₂).capitalOnBits σ = G₁.capitalOnBits σ + G₂.capitalOnBits σ := by
    intro σ
    induction σ using List.reverseRecOn with
    | nil => simp [sameOrderSum, BettingGame.capitalOnBits]
    | append_singleton σ b ih =>
      obtain ⟨hH1, hH2, hC⟩ := ih
      simp only [BettingGame.capitalOnBits]
      rw [(sameOrderSum G₁ G₂).runOnBits_append_singleton,
        G₁.runOnBits_append_singleton, G₂.runOnBits_append_singleton]
      simp only [BettingGame.step]
      refine ⟨?_, ?_, ?_⟩
      · change ((sameOrderSum G₁ G₂).nextQuery ((sameOrderSum G₁ G₂).runOnBits σ).history, b) ::
            ((sameOrderSum G₁ G₂).runOnBits σ).history = _
        rw [hH1]; rfl
      · rw [hH2, ← hord]
      · change (sameOrderSum G₁ G₂).capitalOnBits σ +
            (if b then G₁.bet ((sameOrderSum G₁ G₂).runOnBits σ).history +
                G₂.bet ((sameOrderSum G₁ G₂).runOnBits σ).history
             else -(G₁.bet ((sameOrderSum G₁ G₂).runOnBits σ).history +
                G₂.bet ((sameOrderSum G₁ G₂).runOnBits σ).history)) =
          (G₁.capitalOnBits σ + _) + (G₂.capitalOnBits σ + _)
        rw [hH1, hH2, hC]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hval : (sameOrderSum G₁ G₂).Valid := by
    refine ⟨add_nonneg h1.initCap_nonneg h2.initCap_nonneg, ?_, ?_⟩
    · intro σ; rw [(hrun σ).1]; exact h1.noRepeat σ
    · intro σ
      change |G₁.bet ((sameOrderSum G₁ G₂).runOnBits σ).history +
          G₂.bet ((sameOrderSum G₁ G₂).runOnBits σ).history| ≤ (sameOrderSum G₁ G₂).capitalOnBits σ
      rw [(hrun σ).1, (hrun σ).2.2]
      have hb1 := h1.solvent σ
      have hb2 := h2.solvent σ
      rw [(hrun σ).2.1] at hb2
      exact le_trans (abs_add_le _ _) (add_le_add hb1 hb2)
  have hans : ∀ A t, (sameOrderSum G₁ G₂).oracleAnswers A t = G₁.oracleAnswers A t ∧
      G₂.oracleAnswers A t = G₁.oracleAnswers A t := by
    intro A t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      simp only [BettingGame.oracleAnswers, ih.1, ih.2]
      have hs1 : ((sameOrderSum G₁ G₂).runState A t).history = (G₁.runState A t).history := by
        rw [(sameOrderSum G₁ G₂).runState_eq_runOnBits, G₁.runState_eq_runOnBits, ih.1]
        exact (hrun _).1
      have hs2 : (G₂.runState A t).history = (G₁.runState A t).history := by
        rw [G₂.runState_eq_runOnBits, G₁.runState_eq_runOnBits, ih.2]
        exact (hrun _).2.1
      rw [hs1, hs2]
      exact ⟨rfl, by rw [hord]⟩
  have hcap : ∀ A t, (sameOrderSum G₁ G₂).capital A t = G₁.capital A t + G₂.capital A t := by
    intro A t
    rw [BettingGame.capital, (sameOrderSum G₁ G₂).runState_eq_runOnBits, (hans A t).1]
    rw [BettingGame.capital, G₁.runState_eq_runOnBits, BettingGame.capital, G₂.runState_eq_runOnBits,
      (hans A t).2]
    exact (hrun _).2.2
  refine ⟨hval, hcap, fun A hS M => ?_⟩
  rcases hS with hS1 | hS2
  · obtain ⟨t, ht⟩ := hS1 M
    exact ⟨t, by rw [hcap]; linarith [h2.capital_nonneg A t]⟩
  · obtain ⟨t, ht⟩ := hS2 M
    exact ⟨t, by rw [hcap]; linarith [h1.capital_nonneg A t]⟩

/-- Extract the even-indexed (oldest-first) subsequence of a newest-first history. -/
def evenSubHistory (h : History) : History :=
  let rec go : ℕ → History → History
    | _, [] => []
    | idx, x :: xs => if idx % 2 = 0 then x :: go (idx + 1) xs else go (idx + 1) xs
  (go 0 h.reverse).reverse

/-- Extract the odd-indexed (oldest-first) subsequence of a newest-first history. -/
def oddSubHistory (h : History) : History :=
  let rec go : ℕ → History → History
    | _, [] => []
    | idx, x :: xs => if idx % 2 = 1 then x :: go (idx + 1) xs else go (idx + 1) xs
  (go 0 h.reverse).reverse

private theorem go_even_append (l : History) (x : Word × Bool) (idx : ℕ) :
    evenSubHistory.go idx (l ++ [x]) =
      evenSubHistory.go idx l ++ (if (idx + l.length) % 2 = 0 then [x] else []) := by
  induction l generalizing idx with
  | nil => simp [evenSubHistory.go]
  | cons y ys ih =>
    simp only [List.cons_append, evenSubHistory.go, ih (idx + 1), List.length_cons]
    have hadd : idx + 1 + ys.length = idx + (ys.length + 1) := by omega
    rw [hadd]
    split_ifs <;> simp

private theorem go_odd_append (l : History) (x : Word × Bool) (idx : ℕ) :
    oddSubHistory.go idx (l ++ [x]) =
      oddSubHistory.go idx l ++ (if (idx + l.length) % 2 = 1 then [x] else []) := by
  induction l generalizing idx with
  | nil => simp [oddSubHistory.go]
  | cons y ys ih =>
    simp only [List.cons_append, oddSubHistory.go, ih (idx + 1), List.length_cons]
    have hadd : idx + 1 + ys.length = idx + (ys.length + 1) := by omega
    rw [hadd]
    split_ifs <;> simp

/-- Consing onto a newest-first history updates `evenSubHistory` precisely when `h.length` is even. -/
theorem evenSubHistory_cons (x : Word × Bool) (h : History) :
    evenSubHistory (x :: h) = if h.length % 2 = 0 then x :: evenSubHistory h else evenSubHistory h := by
  simp only [evenSubHistory, List.reverse_cons, go_even_append, List.length_reverse, Nat.zero_add]
  split_ifs <;> simp

/-- Consing onto a newest-first history updates `oddSubHistory` precisely when `h.length` is odd. -/
theorem oddSubHistory_cons (x : Word × Bool) (h : History) :
    oddSubHistory (x :: h) = if h.length % 2 = 1 then x :: oddSubHistory h else oddSubHistory h := by
  simp only [oddSubHistory, List.reverse_cons, go_odd_append, List.length_reverse, Nat.zero_add]
  split_ifs <;> simp

/-- Single-game alternating interleaving of two betting games operating on disjoint query domains. -/
def interleaveDisjoint (G₁ G₂ : BettingGame) : BettingGame where
  initCap := G₁.initCap + G₂.initCap
  nextQuery h :=
    if h.length % 2 = 0 then G₁.nextQuery (evenSubHistory h) else G₂.nextQuery (oddSubHistory h)
  bet h :=
    if h.length % 2 = 0 then G₁.bet (evenSubHistory h) else G₂.bet (oddSubHistory h)

/-- Even-indexed elements of an oldest-first bit list. -/
def evenBits : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | b₀ :: _ :: rest => b₀ :: evenBits rest

/-- Odd-indexed elements of an oldest-first bit list. -/
def oddBits : List Bool → List Bool
  | [] => []
  | [_] => []
  | _ :: b₁ :: rest => b₁ :: oddBits rest

private theorem evenBits_append_singleton (σ : List Bool) (b : Bool) :
    evenBits (σ ++ [b]) = if σ.length % 2 = 0 then evenBits σ ++ [b] else evenBits σ := by
  cases σ with
  | nil => simp [evenBits]
  | cons a rest =>
    cases rest with
    | nil => simp [evenBits]
    | cons c tail =>
      have hrec := evenBits_append_singleton tail b
      simp only [List.cons_append, evenBits, List.length_cons, hrec]
      split_ifs with h1 h2 h3 <;> simp_all <;> omega
termination_by σ.length

private theorem oddBits_append_singleton (σ : List Bool) (b : Bool) :
    oddBits (σ ++ [b]) = if σ.length % 2 = 1 then oddBits σ ++ [b] else oddBits σ := by
  cases σ with
  | nil => simp [oddBits]
  | cons a rest =>
    cases rest with
    | nil => simp [oddBits]
    | cons c tail =>
      have hrec := oddBits_append_singleton tail b
      simp only [List.cons_append, oddBits, List.length_cons, hrec]
      split_ifs with h1 h2 h3 <;> simp_all <;> omega
termination_by σ.length

/-- Disjoint-domain interleaving produces a single valid `BettingGame` whose capital equals the
sum of the two component capitals and which succeeds on `S^∞[G₁] ∪ S^∞[G₂]`. -/
theorem interleaveDisjoint_spec {G₁ G₂ : BettingGame} (h1 : G₁.Valid) (h2 : G₂.Valid)
    (hdisj : ∀ σ₁ σ₂ : List Bool,
      G₁.nextQuery (G₁.runOnBits σ₁).history ≠ G₂.nextQuery (G₂.runOnBits σ₂).history) :
    (interleaveDisjoint G₁ G₂).Valid ∧
    (∀ A t, (interleaveDisjoint G₁ G₂).capital A (2 * t) = G₁.capital A t + G₂.capital A t) ∧
    (∀ A, G₁.Succeeds A ∨ G₂.Succeeds A → (interleaveDisjoint G₁ G₂).Succeeds A) := by
  let G := interleaveDisjoint G₁ G₂
  have hinv : ∀ σ : List Bool,
      evenSubHistory (G.runOnBits σ).history = (G₁.runOnBits (evenBits σ)).history ∧
      oddSubHistory (G.runOnBits σ).history = (G₂.runOnBits (oddBits σ)).history ∧
      G.capitalOnBits σ = G₁.capitalOnBits (evenBits σ) + G₂.capitalOnBits (oddBits σ) ∧
      (∀ q ∈ (G.runOnBits σ).history.map Prod.fst,
        q ∈ (G₁.runOnBits (evenBits σ)).history.map Prod.fst ∨
        q ∈ (G₂.runOnBits (oddBits σ)).history.map Prod.fst) := by
    intro σ
    induction σ using List.reverseRecOn with
    | nil =>
      refine ⟨rfl, rfl, rfl, by simp⟩
    | append_singleton σ b ih =>
      obtain ⟨hE, hO, hC, hMem⟩ := ih
      have hlen : (G.runOnBits σ).history.length = σ.length := G.runOnBits_history_length σ
      by_cases hev : σ.length % 2 = 0
      · have hne1 : σ.length % 2 ≠ 1 := by omega
        have hq : G.nextQuery (G.runOnBits σ).history =
            G₁.nextQuery (G₁.runOnBits (evenBits σ)).history := by
          change (if (G.runOnBits σ).history.length % 2 = 0 then G₁.nextQuery (evenSubHistory (G.runOnBits σ).history)
            else G₂.nextQuery (oddSubHistory (G.runOnBits σ).history)) = _
          rw [hlen, hE]; simp [hev]
        have hb : G.bet (G.runOnBits σ).history =
            G₁.bet (G₁.runOnBits (evenBits σ)).history := by
          change (if (G.runOnBits σ).history.length % 2 = 0 then G₁.bet (evenSubHistory (G.runOnBits σ).history)
            else G₂.bet (oddSubHistory (G.runOnBits σ).history)) = _
          rw [hlen, hE]; simp [hev]
        have hEvB : evenBits (σ ++ [b]) = evenBits σ ++ [b] := by
          rw [evenBits_append_singleton]; simp [hev]
        have hOdB : oddBits (σ ++ [b]) = oddBits σ := by
          rw [oddBits_append_singleton]; simp [hne1]
        rw [hEvB, hOdB]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [G.runOnBits_append_singleton, G₁.runOnBits_append_singleton]
          simp only [BettingGame.step, evenSubHistory_cons, hlen, hev, ↓reduceIte, hq, hE]
        · rw [G.runOnBits_append_singleton]
          simp only [BettingGame.step, oddSubHistory_cons, hlen, hne1, ↓reduceIte, hO]
        · simp only [BettingGame.capitalOnBits]
          rw [G.runOnBits_append_singleton, G₁.runOnBits_append_singleton]
          simp only [BettingGame.step, hb]
          change G.capitalOnBits σ + _ = G₁.capitalOnBits (evenBits σ) + _ + G₂.capitalOnBits (oddBits σ)
          rw [hC]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
        · intro q hq'
          rw [G.runOnBits_append_singleton] at hq'
          rw [G₁.runOnBits_append_singleton]
          simp only [BettingGame.step, hq, List.map_cons, List.mem_cons] at hq' ⊢
          rcases hq' with rfl | hq''
          · exact Or.inl (Or.inl rfl)
          · rcases hMem q hq'' with h1m | h2m
            · exact Or.inl (Or.inr h1m)
            · exact Or.inr h2m
      · have hodd : σ.length % 2 = 1 := by omega
        have hq : G.nextQuery (G.runOnBits σ).history =
            G₂.nextQuery (G₂.runOnBits (oddBits σ)).history := by
          change (if (G.runOnBits σ).history.length % 2 = 0 then G₁.nextQuery (evenSubHistory (G.runOnBits σ).history)
            else G₂.nextQuery (oddSubHistory (G.runOnBits σ).history)) = _
          rw [hlen, hO]; simp [hev]
        have hb : G.bet (G.runOnBits σ).history =
            G₂.bet (G₂.runOnBits (oddBits σ)).history := by
          change (if (G.runOnBits σ).history.length % 2 = 0 then G₁.bet (evenSubHistory (G.runOnBits σ).history)
            else G₂.bet (oddSubHistory (G.runOnBits σ).history)) = _
          rw [hlen, hO]; simp [hev]
        have hEvB : evenBits (σ ++ [b]) = evenBits σ := by
          rw [evenBits_append_singleton]; simp [hev]
        have hOdB : oddBits (σ ++ [b]) = oddBits σ ++ [b] := by
          rw [oddBits_append_singleton]; simp [hodd]
        rw [hEvB, hOdB]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [G.runOnBits_append_singleton]
          simp only [BettingGame.step, evenSubHistory_cons, hlen, hev, ↓reduceIte, hE]
        · rw [G.runOnBits_append_singleton, G₂.runOnBits_append_singleton]
          simp only [BettingGame.step, oddSubHistory_cons, hlen, hodd, ↓reduceIte, hq, hO]
        · simp only [BettingGame.capitalOnBits]
          rw [G.runOnBits_append_singleton, G₂.runOnBits_append_singleton]
          simp only [BettingGame.step, hb]
          change G.capitalOnBits σ + _ = G₁.capitalOnBits (evenBits σ) + (G₂.capitalOnBits (oddBits σ) + _)
          rw [hC]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
        · intro q hq'
          rw [G.runOnBits_append_singleton] at hq'
          rw [G₂.runOnBits_append_singleton]
          simp only [BettingGame.step, hq, List.map_cons, List.mem_cons] at hq' ⊢
          rcases hq' with rfl | hq''
          · exact Or.inr (Or.inl rfl)
          · rcases hMem q hq'' with h1m | h2m
            · exact Or.inl h1m
            · exact Or.inr (Or.inr h2m)
  have hqMem1 : ∀ (τ : List Bool) (q : Word),
      q ∈ (G₁.runOnBits τ).history.map Prod.fst →
      ∃ τ', q = G₁.nextQuery (G₁.runOnBits τ').history := by
    intro τ
    induction τ using List.reverseRecOn with
    | nil => intro q hq; simp at hq
    | append_singleton τ b ih =>
      intro q hq
      rw [G₁.runOnBits_append_singleton, BettingGame.step, List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨τ, rfl⟩
      · exact ih q hq'
  have hqMem2 : ∀ (τ : List Bool) (q : Word),
      q ∈ (G₂.runOnBits τ).history.map Prod.fst →
      ∃ τ', q = G₂.nextQuery (G₂.runOnBits τ').history := by
    intro τ
    induction τ using List.reverseRecOn with
    | nil => intro q hq; simp at hq
    | append_singleton τ b ih =>
      intro q hq
      rw [G₂.runOnBits_append_singleton, BettingGame.step, List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨τ, rfl⟩
      · exact ih q hq'
  have hval : G.Valid := by
    refine ⟨add_nonneg h1.initCap_nonneg h2.initCap_nonneg, ?_, ?_⟩
    · intro σ hmem
      obtain ⟨hE, hO, _, hMem⟩ := hinv σ
      rcases hMem _ hmem with hm1 | hm2
      · by_cases hev : (G.runOnBits σ).history.length % 2 = 0
        · have hq : G.nextQuery (G.runOnBits σ).history =
              G₁.nextQuery (G₁.runOnBits (evenBits σ)).history := by
            change (if (G.runOnBits σ).history.length % 2 = 0 then
              G₁.nextQuery (evenSubHistory (G.runOnBits σ).history)
              else G₂.nextQuery (oddSubHistory (G.runOnBits σ).history)) = _
            rw [hE]; simp only [hev, ↓reduceIte]
          rw [hq] at hm1
          exact h1.noRepeat (evenBits σ) hm1
        · have hq : G.nextQuery (G.runOnBits σ).history =
              G₂.nextQuery (G₂.runOnBits (oddBits σ)).history := by
            change (if (G.runOnBits σ).history.length % 2 = 0 then
              G₁.nextQuery (evenSubHistory (G.runOnBits σ).history)
              else G₂.nextQuery (oddSubHistory (G.runOnBits σ).history)) = _
            rw [hO]; simp only [hev, ↓reduceIte]
          rw [hq] at hm1
          obtain ⟨τ', hτ'⟩ := hqMem1 _ _ hm1
          exact hdisj τ' (oddBits σ) hτ'.symm
      · by_cases hev : (G.runOnBits σ).history.length % 2 = 0
        · have hq : G.nextQuery (G.runOnBits σ).history =
              G₁.nextQuery (G₁.runOnBits (evenBits σ)).history := by
            change (if (G.runOnBits σ).history.length % 2 = 0 then
              G₁.nextQuery (evenSubHistory (G.runOnBits σ).history)
              else G₂.nextQuery (oddSubHistory (G.runOnBits σ).history)) = _
            rw [hE]; simp only [hev, ↓reduceIte]
          rw [hq] at hm2
          obtain ⟨τ', hτ'⟩ := hqMem2 _ _ hm2
          exact hdisj (evenBits σ) τ' hτ'
        · have hq : G.nextQuery (G.runOnBits σ).history =
              G₂.nextQuery (G₂.runOnBits (oddBits σ)).history := by
            change (if (G.runOnBits σ).history.length % 2 = 0 then
              G₁.nextQuery (evenSubHistory (G.runOnBits σ).history)
              else G₂.nextQuery (oddSubHistory (G.runOnBits σ).history)) = _
            rw [hO]; simp only [hev, ↓reduceIte]
          rw [hq] at hm2
          exact h2.noRepeat (oddBits σ) hm2
    · intro σ
      obtain ⟨hE, hO, hC, _⟩ := hinv σ
      change |G.bet (G.runOnBits σ).history| ≤ G.capitalOnBits σ
      rw [hC]
      by_cases hev : (G.runOnBits σ).history.length % 2 = 0
      · have hb : G.bet (G.runOnBits σ).history = G₁.bet (G₁.runOnBits (evenBits σ)).history := by
          change (if (G.runOnBits σ).history.length % 2 = 0 then
            G₁.bet (evenSubHistory (G.runOnBits σ).history)
            else G₂.bet (oddSubHistory (G.runOnBits σ).history)) = _
          rw [hE]; simp only [hev, ↓reduceIte]
        rw [hb]
        have hs := h1.solvent (evenBits σ)
        have hn := h2.capitalOnBits_nonneg (oddBits σ)
        change |G₁.bet (G₁.runOnBits (evenBits σ)).history| ≤ G₁.capitalOnBits (evenBits σ) at hs
        linarith
      · have hb : G.bet (G.runOnBits σ).history = G₂.bet (G₂.runOnBits (oddBits σ)).history := by
          change (if (G.runOnBits σ).history.length % 2 = 0 then
            G₁.bet (evenSubHistory (G.runOnBits σ).history)
            else G₂.bet (oddSubHistory (G.runOnBits σ).history)) = _
          rw [hO]; simp only [hev, ↓reduceIte]
        rw [hb]
        have hs := h2.solvent (oddBits σ)
        have hn := h1.capitalOnBits_nonneg (evenBits σ)
        change |G₂.bet (G₂.runOnBits (oddBits σ)).history| ≤ G₂.capitalOnBits (oddBits σ) at hs
        linarith
  have hans : ∀ A t,
      evenBits (G.oracleAnswers A (2 * t)) = G₁.oracleAnswers A t ∧
      oddBits (G.oracleAnswers A (2 * t)) = G₂.oracleAnswers A t := by
    intro A t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      have h2t : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [h2t, BettingGame.oracleAnswers, BettingGame.oracleAnswers]
      set σ0 := G.oracleAnswers A (2 * t)
      have hlen0 : σ0.length = 2 * t := G.oracleAnswers_length A (2 * t)
      have hst0 : G.runState A (2 * t) = G.runOnBits σ0 := G.runState_eq_runOnBits A (2 * t)
      have hq0 : G.nextQuery (G.runState A (2 * t)).history =
          G₁.nextQuery (G₁.runState A t).history := by
        rw [hst0, G₁.runState_eq_runOnBits, ← ih.1]
        have hlenH : (G.runOnBits σ0).history.length % 2 = 0 := by
          rw [G.runOnBits_history_length, hlen0]; omega
        change (if (G.runOnBits σ0).history.length % 2 = 0 then
          G₁.nextQuery (evenSubHistory (G.runOnBits σ0).history)
          else G₂.nextQuery (oddSubHistory (G.runOnBits σ0).history)) = _
        rw [(hinv σ0).1]; simp only [hlenH, ↓reduceIte]
      set b0 := A (G.nextQuery (G.runState A (2 * t)).history)
      set σ1 := σ0 ++ [b0]
      have hlen1 : σ1.length = 2 * t + 1 := by simp [σ1, hlen0]
      have hst1 : G.runState A (2 * t + 1) = G.runOnBits σ1 := by
        rw [G.runState_eq_runOnBits]; rfl
      have hq1 : G.nextQuery (G.runState A (2 * t + 1)).history =
          G₂.nextQuery (G₂.runState A t).history := by
        rw [hst1, G₂.runState_eq_runOnBits, ← ih.2]
        have hlenH : (G.runOnBits σ1).history.length % 2 ≠ 0 := by
          rw [G.runOnBits_history_length, hlen1]; omega
        have hodd1 : oddBits σ1 = oddBits σ0 := by
          rw [oddBits_append_singleton]; simp [hlen0]
        change (if (G.runOnBits σ1).history.length % 2 = 0 then
          G₁.nextQuery (evenSubHistory (G.runOnBits σ1).history)
          else G₂.nextQuery (oddSubHistory (G.runOnBits σ1).history)) = _
        rw [(hinv σ1).2.1, hodd1]; simp only [hlenH, ↓reduceIte]
      have hev1 : evenBits σ1 = evenBits σ0 ++ [b0] := by
        rw [evenBits_append_singleton]; simp [hlen0]
      have hodd1 : oddBits σ1 = oddBits σ0 := by
        rw [oddBits_append_singleton]; simp [hlen0]
      have hmod1 : σ1.length % 2 = 1 := by omega
      change evenBits (σ1 ++ [A (G.nextQuery (G.runState A (2 * t + 1)).history)]) = _ ∧
        oddBits (σ1 ++ [A (G.nextQuery (G.runState A (2 * t + 1)).history)]) = _
      rw [evenBits_append_singleton, oddBits_append_singleton]
      simp only [hmod1, Nat.one_ne_zero, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hev1, ih.1]; simp [BettingGame.oracleAnswers, b0, hq0]
      · rw [hodd1, ih.2]; simp [BettingGame.oracleAnswers, hq1]
  have hcap : ∀ A t, G.capital A (2 * t) = G₁.capital A t + G₂.capital A t := by
    intro A t
    rw [BettingGame.capital, G.runState_eq_runOnBits,
      BettingGame.capital, G₁.runState_eq_runOnBits,
      BettingGame.capital, G₂.runState_eq_runOnBits]
    change G.capitalOnBits (G.oracleAnswers A (2 * t)) =
      G₁.capitalOnBits (G₁.oracleAnswers A t) + G₂.capitalOnBits (G₂.oracleAnswers A t)
    rw [(hinv _).2.2.1, (hans A t).1, (hans A t).2]
  refine ⟨hval, hcap, fun A hS M => ?_⟩
  rcases hS with hS1 | hS2
  · obtain ⟨t, ht⟩ := hS1 M
    exact ⟨2 * t, by rw [hcap]; linarith [h2.capital_nonneg A t]⟩
  · obtain ⟨t, ht⟩ := hS2 M
    exact ⟨2 * t, by rw [hcap]; linarith [h1.capital_nonneg A t]⟩

/-- **Multi-Game Finite-Union Conservation and Ville Bound (`bvmrss00_finite_union_betting`):**
For any finite list `Gs` of (possibly overlapping!) valid non-monotonic betting games,
exact total expected capital is conserved across `{0,1}^k`, and the fraction of `k`-bit paths
where *any* `G ∈ Gs` reaches capital `≥ M` is at most `(∑ G ∈ Gs, G.initCap) / M`. -/
theorem bvmrss00_finite_union_betting (Gs : List BettingGame) (hGs : ∀ G ∈ Gs, G.Valid)
    (k : ℕ) {M : ℚ} (hM : 0 < M) :
    (∑ σ : Fin k → Bool, (Gs.map (fun G => G.capitalOnBits (List.ofFn σ))).sum) / ((2 : ℚ) ^ k) =
      (Gs.map BettingGame.initCap).sum ∧
    ((Finset.univ.filter (fun σ : Fin k → Bool =>
      ∃ G ∈ Gs, M ≤ G.maxCapitalOnBits (List.ofFn σ))).card : ℚ) / ((2 : ℚ) ^ k) ≤
      (Gs.map BettingGame.initCap).sum / M := by
  classical
  have hcons : (∑ σ : Fin k → Bool, (Gs.map (fun G => G.capitalOnBits (List.ofFn σ))).sum) /
      ((2 : ℚ) ^ k) = (Gs.map BettingGame.initCap).sum := by
    induction Gs with
    | nil => simp
    | cons G rest ih =>
      have hrest := ih (fun G' hG' => hGs G' (List.mem_cons_of_mem G hG'))
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div]
      rw [bvmrss00_betting_conservation G k, hrest]
  have hville : ((Finset.univ.filter (fun σ : Fin k → Bool =>
      ∃ G ∈ Gs, M ≤ G.maxCapitalOnBits (List.ofFn σ))).card : ℚ) / ((2 : ℚ) ^ k) ≤
      (Gs.map BettingGame.initCap).sum / M := by
    clear hcons
    induction Gs with
    | nil => simp
    | cons G rest ih =>
      have hrest := ih (fun G' hG' => hGs G' (List.mem_cons_of_mem G hG'))
      have hG := hGs G (List.mem_cons_self ..)
      have hsub : Finset.univ.filter (fun σ : Fin k → Bool =>
          ∃ G' ∈ G :: rest, M ≤ G'.maxCapitalOnBits (List.ofFn σ)) ⊆
          Finset.univ.filter (fun σ : Fin k → Bool => M ≤ G.maxCapitalOnBits (List.ofFn σ)) ∪
          Finset.univ.filter (fun σ : Fin k → Bool =>
            ∃ G' ∈ rest, M ≤ G'.maxCapitalOnBits (List.ofFn σ)) := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
          Finset.mem_union] at hσ ⊢
        rcases hσ with ⟨G', rfl | hmem, hle⟩
        · exact Or.inl hle
        · exact Or.inr ⟨G', hmem, hle⟩
      have hcard : ((Finset.univ.filter (fun σ : Fin k → Bool =>
          ∃ G' ∈ G :: rest, M ≤ G'.maxCapitalOnBits (List.ofFn σ))).card : ℚ) ≤
          ((Finset.univ.filter (fun σ : Fin k → Bool =>
            M ≤ G.maxCapitalOnBits (List.ofFn σ))).card : ℚ) +
          ((Finset.univ.filter (fun σ : Fin k → Bool =>
            ∃ G' ∈ rest, M ≤ G'.maxCapitalOnBits (List.ofFn σ))).card : ℚ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2k : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      calc
        ((Finset.univ.filter (fun σ : Fin k → Bool =>
            ∃ G' ∈ G :: rest, M ≤ G'.maxCapitalOnBits (List.ofFn σ))).card : ℚ) / ((2 : ℚ) ^ k)
          ≤ (((Finset.univ.filter (fun σ : Fin k → Bool =>
              M ≤ G.maxCapitalOnBits (List.ofFn σ))).card : ℚ) +
            ((Finset.univ.filter (fun σ : Fin k → Bool =>
              ∃ G' ∈ rest, M ≤ G'.maxCapitalOnBits (List.ofFn σ))).card : ℚ)) / ((2 : ℚ) ^ k) :=
            div_le_div_of_nonneg_right hcard (le_of_lt h2k)
        _ = ((Finset.univ.filter (fun σ : Fin k → Bool =>
              M ≤ G.maxCapitalOnBits (List.ofFn σ))).card : ℚ) / ((2 : ℚ) ^ k) +
            ((Finset.univ.filter (fun σ : Fin k → Bool =>
              ∃ G' ∈ rest, M ≤ G'.maxCapitalOnBits (List.ofFn σ))).card : ℚ) / ((2 : ℚ) ^ k) :=
            add_div _ _ _
        _ ≤ G.initCap / M + (rest.map BettingGame.initCap).sum / M :=
            add_le_add (bvmrss00_ville_prefix_bound hG k hM) hrest
        _ = ((G :: rest).map BettingGame.initCap).sum / M := by
            simp [add_div]
  exact ⟨hcons, hville⟩

/-! ## Section 5: Countable Clocked `EXP`/`p₂` Computation and Measure Axiom Non-Triviality -/

/-- First-order runtime value domain for concrete clocked programs `BvProg`. -/
inductive BvVal where
  -- Empty unit value.
  | nil : BvVal
  -- Boolean value.
  | bool : Bool → BvVal
  -- Natural number value.
  | nat : ℕ → BvVal
  -- Binary word value.
  | word : Word → BvVal
  -- Exact rational value.
  | rat : ℚ → BvVal
  -- Ordered pair of values.
  | pair : BvVal → BvVal → BvVal
  -- Finite list of values.
  | list : List BvVal → BvVal

/-- Encode a `History` as a `BvVal.list` of `pair (word q) (bool b)` entries. -/
def encHistory (h : History) : BvVal :=
  .list (h.map fun p => .pair (.word p.1) (.bool p.2))

/-- Look up the first recorded answer for word `w` in a `BvVal`-encoded history, returning
`pair (bool found) (bool ans)`. -/
def lookupHistoryVal (w : Word) : List BvVal → BvVal
  | [] => .pair (.bool false) (.bool false)
  | .pair (.word q) (.bool b) :: rest =>
    if q = w then .pair (.bool true) (.bool b) else lookupHistoryVal w rest
  | _ :: rest => lookupHistoryVal w rest

/-- `lookupHistoryVal` matches `List.find?` on an encoded history. -/
theorem lookupHistoryVal_encHistory (w : Word) (h : History) :
    lookupHistoryVal w (h.map fun p => BvVal.pair (.word p.1) (.bool p.2)) =
      match h.find? (fun p => decide (p.1 = w)) with
      | some p => .pair (.bool true) (.bool p.2)
      | none => .pair (.bool false) (.bool false) := by
  induction h with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q, b⟩
    by_cases hqw : q = w
    · simp [lookupHistoryVal, hqw]
    · simp [lookupHistoryVal, hqw, ih]

/-- Finite enumeration of elementary primitive operations for `BvProg`. -/
inductive BvPrim where
  -- Left projection of a pair.
  | fst
  -- Right projection of a pair.
  | snd
  -- Boolean negation.
  | boolNot
  -- Boolean conjunction on a pair of Booleans.
  | boolAnd
  -- Boolean disjunction on a pair of Booleans.
  | boolOr
  -- Natural addition on a pair of naturals.
  | natAdd
  -- Truncated natural subtraction on a pair of naturals.
  | natSub
  -- Natural multiplication on a pair of naturals.
  | natMul
  -- Natural division on a pair of naturals.
  | natDiv
  -- Natural modulo on a pair of naturals.
  | natMod
  -- Power of two `2 ^ n`.
  | natPow2
  -- Base-2 logarithm `Nat.log2 n`.
  | natLog2
  -- Strict `<` on a pair of naturals.
  | natLt
  -- Equality `=` on a pair of naturals.
  | natEq
  -- Cantor pairing `Nat.pair a b`.
  | pairNat
  -- First unpairing projection `(Nat.unpair n).1`.
  | unpairNat1
  -- Second unpairing projection `(Nat.unpair n).2`.
  | unpairNat2
  -- Length of a binary word.
  | wordLen
  -- Length-lex index `wordToNat w`.
  | wordToNat
  -- Inverse length-lex decoding `natToWord n`.
  | natToWord
  -- Prepend a bit to a word.
  | wordCons
  -- Append two words.
  | wordAppend
  -- Count leading `true` bits of a word.
  | wordLeadingTrues
  -- Drop `n` leading bits of a word.
  | wordDrop
  -- Equality `=` on a pair of words.
  | wordEq
  -- Rational addition.
  | ratAdd
  -- Rational subtraction.
  | ratSub
  -- Rational multiplication.
  | ratMul
  -- Rational division.
  | ratDiv
  -- Rational negation.
  | ratNeg
  -- Strict `<` on a pair of rationals.
  | ratLt
  -- Non-strict `≤` on a pair of rationals.
  | ratLe
  -- Cast a natural number into `ℚ`.
  | ratOfNat
  -- Prepend an element onto a `BvVal.list`.
  | listCons
  -- Length of a `BvVal.list`.
  | listLen
  -- Look up a word inside an encoded `History`.
  | historyLookup
  -- Clocked evaluation of a `BinaryMachine.evalCode code inp T` (charged `T` fuel).
  | evalBM
  -- Pure Boolean evaluation of a parsed `OracleCircuit.Circuit` word on an input word
  -- (charged `|c| + |x|` fuel).
  | evalPureCirc
  -- Extract the `i`-th bit of a word (defaulting to `false`).
  | wordGetBit
  -- Construct an `m`-bit LSB binary word from `(m, k)`.
  | bitsOfNat
  -- Count circuit encodings of bit-length `≤ S` consistent with prefix `w` on slice `n`
  -- (charged `2 ^ (S + 1) * (w.length + S + 1)` fuel).
  | countCircuits
  deriving DecidableEq, Repr

/-- Convert `(m, k)` into an `m`-bit least-significant-bit-first binary word. -/
def bitsOfNat : ℕ → ℕ → Word
  | 0, _ => []
  | m + 1, k => decide (k % 2 = 1) :: bitsOfNat m (k / 2)

/-- Length of `bitsOfNat m k` is `m`. -/
@[simp] theorem bitsOfNat_length (m k : ℕ) : (bitsOfNat m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [bitsOfNat, ih]

/-- Pure Boolean evaluation of an encoded `OracleCircuit` word on input `x` (returning `false`
on malformed encodings). -/
def evalPureCircWord (cw x : Word) : Bool :=
  match PNP.OracleCircuit.parse cw with
  | some c => PNP.OracleCircuit.evaluate (fun _ => false) c x
  | none => false

/-- Exact number of binary words of length `≤ S` (`2 ^ (S + 1) - 1`). -/
def circCodeCount (S : ℕ) : ℕ := 2 ^ (S + 1) - 1

/-- Count of circuit encodings `j < circCodeCount S` agreeing with prefix `w` on all length-`n`
indices `2 ^ n - 1 ≤ i < min w.length (2 ^ (n + 1) - 1)`. -/
def survivingCircuitsCount (n S : ℕ) (w : List Bool) : ℕ :=
  ((Finset.range (circCodeCount S)).filter (fun j =>
    let cw := natToWord j
    (List.range (min w.length (2 ^ (n + 1) - 1) - (2 ^ n - 1))).all (fun d =>
      let i := (2 ^ n - 1) + d
      evalPureCircWord cw (natToWord i) == w.getD i false))).card

/-- Pure (fuel-independent) semantics of elementary primitives `BvPrim`. -/
@[simp] def evalPrimPure (op : BvPrim) (v : BvVal) : Option BvVal :=
  match op, v with
  | .fst, .pair a _ => some a
  | .snd, .pair _ b => some b
  | .boolNot, .bool b => some (.bool (!b))
  | .boolAnd, .pair (.bool a) (.bool b) => some (.bool (a && b))
  | .boolOr, .pair (.bool a) (.bool b) => some (.bool (a || b))
  | .natAdd, .pair (.nat a) (.nat b) => some (.nat (a + b))
  | .natSub, .pair (.nat a) (.nat b) => some (.nat (a - b))
  | .natMul, .pair (.nat a) (.nat b) => some (.nat (a * b))
  | .natDiv, .pair (.nat a) (.nat b) => some (.nat (a / b))
  | .natMod, .pair (.nat a) (.nat b) => some (.nat (a % b))
  | .natPow2, .nat n => some (.nat (2 ^ n))
  | .natLog2, .nat n => some (.nat (Nat.log2 n))
  | .natLt, .pair (.nat a) (.nat b) => some (.bool (decide (a < b)))
  | .natEq, .pair (.nat a) (.nat b) => some (.bool (decide (a = b)))
  | .pairNat, .pair (.nat a) (.nat b) => some (.nat (Nat.pair a b))
  | .unpairNat1, .nat n => some (.nat (Nat.unpair n).1)
  | .unpairNat2, .nat n => some (.nat (Nat.unpair n).2)
  | .wordLen, .word w => some (.nat w.length)
  | .wordToNat, .word w => some (.nat (wordToNat w))
  | .natToWord, .nat n => some (.word (natToWord n))
  | .wordCons, .pair (.bool b) (.word w) => some (.word (b :: w))
  | .wordAppend, .pair (.word u) (.word w) => some (.word (u ++ w))
  | .wordLeadingTrues, .word w => some (.nat (w.takeWhile (· == true)).length)
  | .wordDrop, .pair (.nat n) (.word w) => some (.word (w.drop n))
  | .wordEq, .pair (.word u) (.word w) => some (.bool (decide (u = w)))
  | .wordGetBit, .pair (.word w) (.nat i) => some (.bool (w.getD i false))
  | .ratAdd, .pair (.rat a) (.rat b) => some (.rat (a + b))
  | .ratSub, .pair (.rat a) (.rat b) => some (.rat (a - b))
  | .ratMul, .pair (.rat a) (.rat b) => some (.rat (a * b))
  | .ratDiv, .pair (.rat a) (.rat b) => some (.rat (a / b))
  | .ratNeg, .rat a => some (.rat (-a))
  | .ratLt, .pair (.rat a) (.rat b) => some (.bool (decide (a < b)))
  | .ratLe, .pair (.rat a) (.rat b) => some (.bool (decide (a ≤ b)))
  | .ratOfNat, .nat n => some (.rat (n : ℚ))
  | .listCons, .pair x (.list xs) => some (.list (x :: xs))
  | .listLen, .list xs => some (.nat xs.length)
  | .historyLookup, .pair (.word w) (.list xs) => some (lookupHistoryVal w xs)
  | _, _ => none

/-- Operational semantics of elementary primitives `BvPrim` under fuel budget `fuel`. -/
def evalPrim (op : BvPrim) (v : BvVal) (fuel : ℕ) : Option BvVal :=
  match op with
  | .evalBM =>
    match v with
    | .pair (.nat code) (.pair (.word inp) (.nat T)) =>
      if T ≤ fuel then some (.bool ((PNP.BinaryMachine.evalCode code inp T).getD false)) else none
    | _ => none
  | .evalPureCirc =>
    match v with
    | .pair (.word cw) (.word x) =>
      if cw.length + x.length ≤ fuel then some (.bool (evalPureCircWord cw x)) else none
    | _ => none
  | .bitsOfNat =>
    match v with
    | .pair (.nat m) (.nat k) =>
      if m ≤ fuel then some (.word (bitsOfNat m k)) else none
    | _ => none
  | .countCircuits =>
    match v with
    | .pair (.nat n) (.pair (.nat S) (.word w)) =>
      if 2 ^ (S + 1) * (w.length + S + 1) ≤ fuel then
        some (.nat (survivingCircuitsCount n S w))
      else none
    | _ => none
  | op => evalPrimPure op v

/-- Monotonicity of `evalPrim` with respect to fuel. -/
theorem evalPrim_mono {op : BvPrim} {v r : BvVal} {f₁ f₂ : ℕ}
    (hf : f₁ ≤ f₂) (he : evalPrim op v f₁ = some r) : evalPrim op v f₂ = some r := by
  cases op with
  | evalBM =>
    cases v with
    | pair a b =>
      cases a with
      | nat code =>
        cases b with
        | pair c d =>
          cases c with
          | word inp =>
            cases d with
            | nat T =>
              simp only [evalPrim] at he ⊢
              split_ifs at he ⊢ with h1 h2
              · exact he
              · omega
            | _ => exact he
          | _ => exact he
        | _ => exact he
      | _ => exact he
    | _ => exact he
  | evalPureCirc =>
    cases v with
    | pair a b =>
      cases a with
      | word cw =>
        cases b with
        | word x =>
          simp only [evalPrim] at he ⊢
          split_ifs at he ⊢ with h1 h2
          · exact he
          · omega
        | _ => exact he
      | _ => exact he
    | _ => exact he
  | bitsOfNat =>
    cases v with
    | pair a b =>
      cases a with
      | nat m =>
        cases b with
        | nat k =>
          simp only [evalPrim] at he ⊢
          split_ifs at he ⊢ with h1 h2
          · exact he
          · omega
        | _ => exact he
      | _ => exact he
    | _ => exact he
  | countCircuits =>
    cases v with
    | pair a b =>
      cases a with
      | nat n =>
        cases b with
        | pair c d =>
          cases c with
          | nat S =>
            cases d with
            | word w =>
              simp only [evalPrim] at he ⊢
              split_ifs at he ⊢ with h1 h2
              · exact he
              · omega
            | _ => exact he
          | _ => exact he
        | _ => exact he
      | _ => exact he
    | _ => exact he
  | _ => exact he

/-- Countable first-order combinator AST for concrete clocked `EXP`/`p₂` programs. -/
inductive BvProg where
  -- Identity combinator `v ↦ v`.
  | id : BvProg
  -- Constant value combinator.
  | constVal : BvVal → BvProg
  -- Apply an elementary primitive `BvPrim`.
  | prim : BvPrim → BvProg
  -- Sequential composition `comp P Q`: evaluates `P`, then passes the result to `Q`.
  | comp : BvProg → BvProg → BvProg
  -- Pairing `mkPair P Q`: returns `(P v, Q v)`.
  | mkPair : BvProg → BvProg → BvProg
  -- Conditional branch `ite C T F`.
  | ite : BvProg → BvProg → BvProg → BvProg
  -- Bounded iteration `iter countP stepP`: runs `stepP` `countP v` times on `v`.
  | iter : BvProg → BvProg → BvProg
  -- Universal clocked simulation `sim codeP argP fuelP`.
  | sim : BvProg → BvProg → BvProg → BvProg

/-- Explicit bijective code of `BvPrim` into `ℕ`. -/
def encodePrim : BvPrim → ℕ
  | .fst => 0 | .snd => 1 | .boolNot => 2 | .boolAnd => 3 | .boolOr => 4
  | .natAdd => 5 | .natSub => 6 | .natMul => 7 | .natDiv => 8 | .natMod => 9
  | .natPow2 => 10 | .natLog2 => 11 | .natLt => 12 | .natEq => 13
  | .pairNat => 14 | .unpairNat1 => 15 | .unpairNat2 => 16
  | .wordLen => 17 | .wordToNat => 18 | .natToWord => 19 | .wordCons => 20
  | .wordAppend => 21 | .wordEq => 22
  | .ratAdd => 23 | .ratSub => 24 | .ratMul => 25 | .ratDiv => 26 | .ratNeg => 27
  | .ratLt => 28 | .ratLe => 29 | .ratOfNat => 30
  | .listCons => 31 | .listLen => 32 | .historyLookup => 33
  | .evalBM => 34 | .evalPureCirc => 35
  | .wordLeadingTrues => 36 | .wordDrop => 37
  | .wordGetBit => 38 | .bitsOfNat => 39 | .countCircuits => 40

/-- Inverse decoder of `encodePrim`. -/
def decodePrim : ℕ → BvPrim
  | 0 => .fst | 1 => .snd | 2 => .boolNot | 3 => .boolAnd | 4 => .boolOr
  | 5 => .natAdd | 6 => .natSub | 7 => .natMul | 8 => .natDiv | 9 => .natMod
  | 10 => .natPow2 | 11 => .natLog2 | 12 => .natLt | 13 => .natEq
  | 14 => .pairNat | 15 => .unpairNat1 | 16 => .unpairNat2
  | 17 => .wordLen | 18 => .wordToNat | 19 => .natToWord | 20 => .wordCons
  | 21 => .wordAppend | 22 => .wordEq
  | 23 => .ratAdd | 24 => .ratSub | 25 => .ratMul | 26 => .ratDiv | 27 => .ratNeg
  | 28 => .ratLt | 29 => .ratLe | 30 => .ratOfNat
  | 31 => .listCons | 32 => .listLen | 33 => .historyLookup
  | 34 => .evalBM | 35 => .evalPureCirc
  | 36 => .wordLeadingTrues | 37 => .wordDrop
  | 38 => .wordGetBit | 39 => .bitsOfNat | _ => .countCircuits

/-- Round-trip law `decodePrim (encodePrim p) = p`. -/
@[simp] theorem decodePrim_encodePrim (p : BvPrim) : decodePrim (encodePrim p) = p := by
  cases p <;> rfl

/-- Explicit encoding of `ℤ` into `ℕ` (`n ≥ 0 ↦ 2n`, `-(n+1) ↦ 2n + 1`). -/
def encodeInt : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- Inverse decoding of `ℕ` into `ℤ`. -/
def decodeInt (k : ℕ) : ℤ :=
  if k % 2 = 0 then .ofNat (k / 2) else .negSucc (k / 2)

/-- Round-trip law `decodeInt (encodeInt z) = z`. -/
@[simp] theorem decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  cases z with
  | ofNat n =>
    simp only [encodeInt, decodeInt, Nat.mul_mod_right, ↓reduceIte]
    have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv]
  | negSucc n =>
    simp only [encodeInt, decodeInt]
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [hdiv]

/-- Explicit encoding of `ℚ` into `ℕ` via `(encodeInt q.num, q.den)`. -/
def encodeRat (q : ℚ) : ℕ := Nat.pair (encodeInt q.num) q.den

/-- Inverse decoding of `ℕ` into `ℚ`. -/
def decodeRat (k : ℕ) : ℚ :=
  let (a, b) := Nat.unpair k
  (decodeInt a : ℚ) / (b : ℚ)

/-- Round-trip law `decodeRat (encodeRat q) = q`. -/
@[simp] theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := by
  simp only [decodeRat, encodeRat, Nat.unpair_pair, decodeInt_encodeInt]
  exact Rat.num_div_den q

/-- Explicit encoding of `BvVal` into `ℕ` via tagged Cantor pairing. -/
def encodeVal : BvVal → ℕ
  | .nil => 0
  | .bool b => 7 * (if b then 1 else 0) + 1
  | .nat n => 7 * n + 2
  | .word w => 7 * wordToNat w + 3
  | .rat q => 7 * encodeRat q + 4
  | .pair a b => 7 * Nat.pair (encodeVal a) (encodeVal b) + 5
  | .list xs => 7 * encodeValList xs + 6
where
  -- Encode a list of `BvVal`s into `ℕ`.
  encodeValList : List BvVal → ℕ
    | [] => 0
    | x :: xs => Nat.pair (encodeVal x) (encodeValList xs) + 1

private theorem unpair_fst_lt_of_seven_add (m r : ℕ) (hr : 0 < r) :
    (Nat.unpair m).1 < 7 * m + r := by
  have hle := Nat.unpair_left_le m
  omega

private theorem unpair_snd_lt_of_seven_add (m r : ℕ) (hr : 0 < r) :
    (Nat.unpair m).2 < 7 * m + r := by
  have hle := Nat.unpair_right_le m
  omega

/-- Inverse decoding of `ℕ` into `BvVal`. -/
def decodeVal (k : ℕ) : BvVal :=
  if k = 0 then .nil
  else
    let q := k / 7
    match k % 7 with
    | 1 => .bool (decide (q ≠ 0))
    | 2 => .nat q
    | 3 => .word (natToWord q)
    | 4 => .rat (decodeRat q)
    | 5 => .pair (decodeVal (Nat.unpair q).1) (decodeVal (Nat.unpair q).2)
    | 6 => .list (decodeValList q)
    | _ => .nil
termination_by k
decreasing_by
  all_goals
    have hq : k / 7 < k := Nat.div_lt_self (by omega) (by omega)
    have h1 := Nat.unpair_left_le (k / 7)
    have h2 := Nat.unpair_right_le (k / 7)
    omega
where
  -- Decode a list of `BvVal`s from `ℕ`.
  decodeValList (m : ℕ) : List BvVal :=
    if m = 0 then []
    else decodeVal (Nat.unpair (m - 1)).1 :: decodeValList (Nat.unpair (m - 1)).2
  termination_by m
  decreasing_by
    all_goals
      have h1 := Nat.unpair_left_le (m - 1)
      have h2 := Nat.unpair_right_le (m - 1)
      omega

/-- Round-trip law `decodeVal (encodeVal v) = v`. -/
@[simp] theorem decodeVal_encodeVal (v : BvVal) : decodeVal (encodeVal v) = v := by
  match v with
  | .nil => unfold decodeVal; simp [encodeVal]
  | .bool b =>
    unfold decodeVal
    cases b <;> simp [encodeVal]
  | .nat n =>
    unfold decodeVal
    have hdiv : (7 * n + 2) / 7 = n := by omega
    have hmod : (7 * n + 2) % 7 = 2 := by omega
    simp [encodeVal, hdiv, hmod]
  | .word w =>
    unfold decodeVal
    have hdiv : (7 * wordToNat w + 3) / 7 = wordToNat w := by omega
    have hmod : (7 * wordToNat w + 3) % 7 = 3 := by omega
    simp [encodeVal, hdiv, hmod]
  | .rat q =>
    unfold decodeVal
    have hdiv : (7 * encodeRat q + 4) / 7 = encodeRat q := by omega
    have hmod : (7 * encodeRat q + 4) % 7 = 4 := by omega
    simp [encodeVal, hdiv, hmod]
  | .pair a b =>
    conv_lhs => unfold decodeVal
    have hne : 7 * Nat.pair (encodeVal a) (encodeVal b) + 5 ≠ 0 := by omega
    have hdiv : (7 * Nat.pair (encodeVal a) (encodeVal b) + 5) / 7 =
        Nat.pair (encodeVal a) (encodeVal b) := by omega
    have hmod : (7 * Nat.pair (encodeVal a) (encodeVal b) + 5) % 7 = 5 := by omega
    simp only [encodeVal, hne, ↓reduceIte, hdiv, hmod, Nat.unpair_pair]
    rw [decodeVal_encodeVal a, decodeVal_encodeVal b]
  | .list xs =>
    conv_lhs => unfold decodeVal
    have hne : 7 * encodeVal.encodeValList xs + 6 ≠ 0 := by omega
    have hdiv : (7 * encodeVal.encodeValList xs + 6) / 7 = encodeVal.encodeValList xs := by omega
    have hmod : (7 * encodeVal.encodeValList xs + 6) % 7 = 6 := by omega
    simp only [encodeVal, hne, ↓reduceIte, hdiv, hmod]
    congr 1
    exact decodeValList_encodeValList xs
where
  decodeValList_encodeValList : ∀ xs : List BvVal,
      decodeVal.decodeValList (encodeVal.encodeValList xs) = xs
    | [] => by unfold decodeVal.decodeValList; simp [encodeVal.encodeValList]
    | x :: xs => by
      conv_lhs => unfold decodeVal.decodeValList
      simp only [encodeVal.encodeValList, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.unpair_pair]
      rw [decodeVal_encodeVal x, decodeValList_encodeValList xs]

/-- Explicit encoding of `BvProg` into `ℕ` via tagged Cantor pairing. -/
def encodeProg : BvProg → ℕ
  | .id => 0
  | .constVal v => 8 * encodeVal v + 1
  | .prim op => 8 * encodePrim op + 2
  | .comp P Q => 8 * Nat.pair (encodeProg P) (encodeProg Q) + 3
  | .mkPair P Q => 8 * Nat.pair (encodeProg P) (encodeProg Q) + 4
  | .ite C T F => 8 * Nat.pair (encodeProg C) (Nat.pair (encodeProg T) (encodeProg F)) + 5
  | .iter C S => 8 * Nat.pair (encodeProg C) (encodeProg S) + 6
  | .sim A B C => 8 * Nat.pair (encodeProg A) (Nat.pair (encodeProg B) (encodeProg C)) + 7

/-- Inverse total decoding of `ℕ` into `BvProg`. -/
def decodeProg (k : ℕ) : BvProg :=
  if k = 0 then .id
  else
    let q := k / 8
    match k % 8 with
    | 1 => .constVal (decodeVal q)
    | 2 => .prim (decodePrim q)
    | 3 => .comp (decodeProg (Nat.unpair q).1) (decodeProg (Nat.unpair q).2)
    | 4 => .mkPair (decodeProg (Nat.unpair q).1) (decodeProg (Nat.unpair q).2)
    | 5 => .ite (decodeProg (Nat.unpair q).1)
        (decodeProg (Nat.unpair (Nat.unpair q).2).1) (decodeProg (Nat.unpair (Nat.unpair q).2).2)
    | 6 => .iter (decodeProg (Nat.unpair q).1) (decodeProg (Nat.unpair q).2)
    | 7 => .sim (decodeProg (Nat.unpair q).1)
        (decodeProg (Nat.unpair (Nat.unpair q).2).1) (decodeProg (Nat.unpair (Nat.unpair q).2).2)
    | _ => .id
termination_by k
decreasing_by
  all_goals
    have hq : k / 8 < k := Nat.div_lt_self (by omega) (by omega)
    have h1 := Nat.unpair_left_le (k / 8)
    have h2 := Nat.unpair_right_le (k / 8)
    have h3 := Nat.unpair_left_le (Nat.unpair (k / 8)).2
    have h4 := Nat.unpair_right_le (Nat.unpair (k / 8)).2
    omega

/-- Round-trip law `decodeProg (encodeProg P) = P`. -/
@[simp] theorem decodeProg_encodeProg (P : BvProg) : decodeProg (encodeProg P) = P := by
  induction P with
  | id => unfold decodeProg; simp [encodeProg]
  | constVal v =>
    unfold decodeProg
    have hdiv : (8 * encodeVal v + 1) / 8 = encodeVal v := by omega
    have hmod : (8 * encodeVal v + 1) % 8 = 1 := by omega
    simp [encodeProg, hdiv, hmod]
  | prim op =>
    unfold decodeProg
    have hdiv : (8 * encodePrim op + 2) / 8 = encodePrim op := by omega
    have hmod : (8 * encodePrim op + 2) % 8 = 2 := by omega
    simp [encodeProg, hdiv, hmod]
  | comp P Q ihP ihQ =>
    conv_lhs => unfold decodeProg
    have hne : 8 * Nat.pair (encodeProg P) (encodeProg Q) + 3 ≠ 0 := by omega
    have hdiv : (8 * Nat.pair (encodeProg P) (encodeProg Q) + 3) / 8 =
        Nat.pair (encodeProg P) (encodeProg Q) := by omega
    have hmod : (8 * Nat.pair (encodeProg P) (encodeProg Q) + 3) % 8 = 3 := by omega
    simp only [encodeProg, hne, ↓reduceIte, hdiv, hmod, Nat.unpair_pair, ihP, ihQ]
  | mkPair P Q ihP ihQ =>
    conv_lhs => unfold decodeProg
    have hne : 8 * Nat.pair (encodeProg P) (encodeProg Q) + 4 ≠ 0 := by omega
    have hdiv : (8 * Nat.pair (encodeProg P) (encodeProg Q) + 4) / 8 =
        Nat.pair (encodeProg P) (encodeProg Q) := by omega
    have hmod : (8 * Nat.pair (encodeProg P) (encodeProg Q) + 4) % 8 = 4 := by omega
    simp only [encodeProg, hne, ↓reduceIte, hdiv, hmod, Nat.unpair_pair, ihP, ihQ]
  | ite C T F ihC ihT ihF =>
    conv_lhs => unfold decodeProg
    have hne : 8 * Nat.pair (encodeProg C) (Nat.pair (encodeProg T) (encodeProg F)) + 5 ≠ 0 := by omega
    have hdiv : (8 * Nat.pair (encodeProg C) (Nat.pair (encodeProg T) (encodeProg F)) + 5) / 8 =
        Nat.pair (encodeProg C) (Nat.pair (encodeProg T) (encodeProg F)) := by omega
    have hmod : (8 * Nat.pair (encodeProg C) (Nat.pair (encodeProg T) (encodeProg F)) + 5) % 8 = 5 := by
      omega
    simp only [encodeProg, hne, ↓reduceIte, hdiv, hmod, Nat.unpair_pair, ihC, ihT, ihF]
  | iter C S ihC ihS =>
    conv_lhs => unfold decodeProg
    have hne : 8 * Nat.pair (encodeProg C) (encodeProg S) + 6 ≠ 0 := by omega
    have hdiv : (8 * Nat.pair (encodeProg C) (encodeProg S) + 6) / 8 =
        Nat.pair (encodeProg C) (encodeProg S) := by omega
    have hmod : (8 * Nat.pair (encodeProg C) (encodeProg S) + 6) % 8 = 6 := by omega
    simp only [encodeProg, hne, ↓reduceIte, hdiv, hmod, Nat.unpair_pair, ihC, ihS]
  | sim A B C ihA ihB ihC =>
    conv_lhs => unfold decodeProg
    have hne : 8 * Nat.pair (encodeProg A) (Nat.pair (encodeProg B) (encodeProg C)) + 7 ≠ 0 := by omega
    have hdiv : (8 * Nat.pair (encodeProg A) (Nat.pair (encodeProg B) (encodeProg C)) + 7) / 8 =
        Nat.pair (encodeProg A) (Nat.pair (encodeProg B) (encodeProg C)) := by omega
    have hmod : (8 * Nat.pair (encodeProg A) (Nat.pair (encodeProg B) (encodeProg C)) + 7) % 8 = 7 := by
      omega
    simp only [encodeProg, hne, ↓reduceIte, hdiv, hmod, Nat.unpair_pair, ihA, ihB, ihC]

/-- Fuel-clocked operational evaluator for `BvProg`, returning `none` upon fuel exhaustion or
type mismatch. -/
def evalProg : ℕ → BvProg → BvVal → Option BvVal
  | 0, _, _ => none
  | _ + 1, .id, v => some v
  | _ + 1, .constVal c, _ => some c
  | fuel + 1, .prim op, v => evalPrim op v fuel
  | fuel + 1, .comp P Q, v =>
    (evalProg fuel P v).bind (evalProg fuel Q)
  | fuel + 1, .mkPair P Q, v =>
    (evalProg fuel P v).bind fun a =>
      (evalProg fuel Q v).map fun b => .pair a b
  | fuel + 1, .ite C T F, v =>
    (evalProg fuel C v).bind fun b =>
      match b with
      | .bool true => evalProg fuel T v
      | .bool false => evalProg fuel F v
      | _ => none
  | fuel + 1, .iter countP stepP, v =>
    (evalProg fuel countP v).bind fun cn =>
      match cn with
      | .nat n => evalIter fuel n stepP v
      | _ => none
  | fuel + 1, .sim codeP argP fuelP, v =>
    (evalProg fuel codeP v).bind fun cv =>
      (evalProg fuel argP v).bind fun av =>
        (evalProg fuel fuelP v).bind fun fv =>
          match cv, fv with
          | .nat code, .nat innerFuel =>
            if innerFuel ≤ fuel then
              some (.bool (match evalProg innerFuel (decodeProg code) av with
                | some (.bool b) => b
                | _ => false))
            else none
          | _, _ => none
where
  -- Execute `stepP` `n` times under decreasing fuel.
  evalIter : ℕ → ℕ → BvProg → BvVal → Option BvVal
    | _, 0, _, v => some v
    | 0, _ + 1, _, _ => none
    | fuel + 1, n + 1, stepP, v =>
      (evalProg fuel stepP v).bind (evalIter fuel n stepP)

/-- Fuel monotonicity of `evalProg` and `evalProg.evalIter`. -/
theorem evalProg_mono : ∀ {f₁ f₂ : ℕ} {P : BvProg} {v r : BvVal},
    f₁ ≤ f₂ → evalProg f₁ P v = some r → evalProg f₂ P v = some r := by
  intro f₁
  induction f₁ using Nat.strong_induction_on with
  | h f₁ ih =>
    intro f₂ P v r hle he
    cases f₁ with
    | zero => simp [evalProg] at he
    | succ f₁ =>
      cases f₂ with
      | zero => omega
      | succ f₂ =>
        have hle' : f₁ ≤ f₂ := by omega
        cases P with
        | id => simpa [evalProg] using he
        | constVal c => simpa [evalProg] using he
        | prim op => simpa only [evalProg] using evalPrim_mono hle' (by simpa only [evalProg] using he)
        | comp P Q =>
          simp only [evalProg, Option.bind_eq_some_iff] at he ⊢
          rcases he with ⟨w, hP, hQ⟩
          exact ⟨w, ih f₁ (by omega) hle' hP, ih f₁ (by omega) hle' hQ⟩
        | mkPair P Q =>
          simp only [evalProg, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
          rcases he with ⟨a, hP, b, hQ, rfl⟩
          exact ⟨a, ih f₁ (by omega) hle' hP, b, ih f₁ (by omega) hle' hQ, rfl⟩
        | ite C T F =>
          simp only [evalProg, Option.bind_eq_some_iff] at he ⊢
          rcases he with ⟨b, hC, hbr⟩
          refine ⟨b, ih f₁ (by omega) hle' hC, ?_⟩
          cases b with
          | bool bb =>
            cases bb
            · exact ih f₁ (by omega) hle' hbr
            · exact ih f₁ (by omega) hle' hbr
          | _ => simp at hbr
        | iter countP stepP =>
          simp only [evalProg, Option.bind_eq_some_iff] at he ⊢
          rcases he with ⟨cn, hC, hit⟩
          refine ⟨cn, ih f₁ (by omega) hle' hC, ?_⟩
          cases cn with
          | nat n =>
            have hiter_mono : ∀ {a₁ a₂ n : ℕ} {w res : BvVal},
                a₁ ≤ f₁ → a₁ ≤ a₂ → evalProg.evalIter a₁ n stepP w = some res →
                evalProg.evalIter a₂ n stepP w = some res := by
              intro a₁
              induction a₁ with
              | zero =>
                intro a₂ n w res _ _ h
                cases n with
                | zero => simpa [evalProg.evalIter] using h
                | succ n => simp [evalProg.evalIter] at h
              | succ a₁ iha =>
                intro a₂ n w res ha1 ha2 h
                cases n with
                | zero => simpa [evalProg.evalIter] using h
                | succ n =>
                  cases a₂ with
                  | zero => omega
                  | succ a₂ =>
                    simp only [evalProg.evalIter, Option.bind_eq_some_iff] at h ⊢
                    rcases h with ⟨w', hstep, hrest⟩
                    exact ⟨w', ih a₁ (by omega) (by omega) hstep,
                      iha (by omega) (by omega) hrest⟩
            exact hiter_mono (le_refl f₁) hle' hit
          | _ => simp at hit
        | sim codeP argP fuelP =>
          simp only [evalProg, Option.bind_eq_some_iff] at he ⊢
          rcases he with ⟨cv, hC, av, hA, fv, hF, hsim⟩
          refine ⟨cv, ih f₁ (by omega) hle' hC, av, ih f₁ (by omega) hle' hA,
            fv, ih f₁ (by omega) hle' hF, ?_⟩
          cases cv with
          | nat code =>
            cases fv with
            | nat innerFuel =>
              by_cases h1 : innerFuel ≤ f₁
              · have h2 : innerFuel ≤ f₂ := le_trans h1 hle'
                simp only [h1, h2, ↓reduceIte] at hsim ⊢
                exact hsim
              · simp only [h1, ↓reduceIte] at hsim
                simp at hsim
            | _ => simp at hsim
          | _ => simp at hsim

/-- Helper specification for `evalProg.evalIter`: `n` steps each needing fuel `stepF` succeed
within total fuel `n + stepF`. -/
theorem evalIter_spec (stepP : BvProg) (stepF : ℕ) (f : ℕ → BvVal)
    (hstep : ∀ j, evalProg stepF stepP (f j) = some (f (j + 1))) :
    ∀ n k fuel, n + stepF ≤ fuel →
      evalProg.evalIter fuel n stepP (f k) = some (f (k + n)) := by
  intro n
  induction n with
  | zero => intro k fuel _; simp [evalProg.evalIter]
  | succ n ih =>
    intro k fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [evalProg.evalIter, Option.bind_eq_some_iff]
      refine ⟨f (k + 1), evalProg_mono (by omega) (hstep k), ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih (k + 1) fuel (by omega)

/-- Compositional helper: `comp P Q` succeeds in `max f₁ f₂ + 1`. -/
theorem evalProg_comp {P Q : BvProg} {v w r : BvVal} {f₁ f₂ fuel : ℕ}
    (h1 : evalProg f₁ P v = some w) (h2 : evalProg f₂ Q w = some r)
    (hf : max f₁ f₂ + 1 ≤ fuel) : evalProg fuel (.comp P Q) v = some r := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalProg, Option.bind_eq_some_iff]
    exact ⟨w, evalProg_mono (by omega) h1, evalProg_mono (by omega) h2⟩

/-- Compositional helper: `mkPair P Q` succeeds in `max f₁ f₂ + 1`. -/
theorem evalProg_mkPair {P Q : BvProg} {v a b : BvVal} {f₁ f₂ fuel : ℕ}
    (h1 : evalProg f₁ P v = some a) (h2 : evalProg f₂ Q v = some b)
    (hf : max f₁ f₂ + 1 ≤ fuel) : evalProg fuel (.mkPair P Q) v = some (.pair a b) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalProg, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact ⟨a, evalProg_mono (by omega) h1, b, evalProg_mono (by omega) h2, rfl⟩

/-- Concrete exponential-time complexity class `InEXP` (`DTIME(2^{poly(n)})`) over `BvProg`. -/
def InEXP (L : Lang) : Prop :=
  ∃ (P : BvProg) (p : PolyBound),
    ∀ x : Word, evalProg (2 ^ (p.eval x.length)) P (.word x) = some (.bool (L x))

/-- Concrete polynomial-time many-one reducibility `A ≤_m^p B` via a polynomial-length map. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ (f : Word → Word) (p : PolyBound),
    (∀ x, (f x).length ≤ p.eval x.length) ∧
    (∀ x, A x = B (f x))

/-- Encode a triple `(code : ℕ, x : Word, padLen : ℕ)` into a binary word with unary prefix
`1^{padLen} 0` followed by `natToWord (Nat.pair code (wordToNat x))`. -/
def encodeExpInstance (code : ℕ) (x : Word) (padLen : ℕ) : Word :=
  List.replicate padLen true ++ [false] ++ natToWord (Nat.pair code (wordToNat x))

/-- Decode an `encodeExpInstance` word into `(code, x, padLen)`. -/
def decodeExpInstance (w : Word) : ℕ × Word × ℕ :=
  let padLen := (w.takeWhile (· == true)).length
  let header := w.drop (padLen + 1)
  let (code, xNat) := Nat.unpair (wordToNat header)
  (code, natToWord xNat, padLen)

/-- Round-trip law for `decodeExpInstance (encodeExpInstance code x padLen)`. -/
theorem decodeExpInstance_encodeExpInstance (code : ℕ) (x : Word) (padLen : ℕ) :
    decodeExpInstance (encodeExpInstance code x padLen) = (code, x, padLen) := by
  set header := natToWord (Nat.pair code (wordToNat x))
  have htw : (encodeExpInstance code x padLen).takeWhile (· == true) =
      List.replicate padLen true := by
    simp only [encodeExpInstance, List.append_assoc]
    have hgo : ∀ k (rest : Word),
        (List.replicate k true ++ false :: rest).takeWhile (· == true) = List.replicate k true := by
      intro k rest
      induction k with
      | zero => simp
      | succ k _ => simp [List.replicate_succ]
    exact hgo padLen header
  have hdrop : (encodeExpInstance code x padLen).drop (padLen + 1) = header := by
    simp only [encodeExpInstance, List.drop_append]
    simp [header]
  simp only [decodeExpInstance, htw, List.length_replicate, hdrop, wordToNat_natToWord,
    Nat.unpair_pair, natToWord_wordToNat, header]

/-- Universal bounded-halting `EXP` language `K_EXP`. -/
def kExpLang (w : Word) : Bool :=
  let (code, x, padLen) := decodeExpInstance w
  match evalProg (2 ^ padLen) (decodeProg code) (.word x) with
  | some (.bool b) => b
  | _ => false

/-- Concrete `BvProg` computing `kExpLang` on any valid encoded `InEXP` instance. -/
def kExpProg : BvProg :=
  let padP := .prim .wordLeadingTrues
  let headerP := .comp (.mkPair (.comp (.mkPair padP (.constVal (.nat 1))) (.prim .natAdd)) .id)
    (.prim .wordDrop)
  let pairP := .comp headerP (.prim .wordToNat)
  let codeP := .comp pairP (.prim .unpairNat1)
  let argP := .comp (.comp pairP (.prim .unpairNat2)) (.prim .natToWord)
  let fuelP := .comp padP (.prim .natPow2)
  .sim codeP argP fuelP

/-- `kExpProg` evaluates to `some (.bool (kExpLang w))` on every binary word `w` within fuel
`2 ^ (w.length + 4)`. -/
theorem kExpProg_spec_total (w : Word) :
    evalProg (2 ^ (w.length + 4)) kExpProg (.word w) = some (.bool (kExpLang w)) := by
  have hpad : (w.takeWhile (· == true)).length ≤ w.length := by
    induction w with
    | nil => simp
    | cons b bs ih =>
      cases b
      · simp [List.takeWhile]
      · simp only [List.takeWhile, beq_self_eq_true, List.length_cons]
        exact Nat.succ_le_succ ih
  have hpow : 2 ^ (w.takeWhile (· == true)).length ≤ 2 ^ (w.length + 4) - 1 := by
    have h1 : 2 ^ (w.takeWhile (· == true)).length ≤ 2 ^ w.length :=
      Nat.pow_le_pow_right (by omega) hpad
    have h2 : 2 ^ (w.length + 4) = 16 * 2 ^ w.length := by
      rw [Nat.pow_add]; norm_num; ring
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    omega
  obtain ⟨f, hf⟩ : ∃ f, 2 ^ (w.length + 4) = f + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hf_ge : 8 ≤ f := by
    have h1 : 16 ≤ 2 ^ (w.length + 4) := by
      have : 2 ^ 4 ≤ 2 ^ (w.length + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega
  obtain ⟨f1, hf1⟩ : ∃ f1, f = f1 + 8 := ⟨f - 8, by omega⟩
  rw [hf, kExpProg, evalProg]
  have hle_pad : 2 ^ (w.takeWhile (· == true)).length ≤ f1 + 8 := by omega
  simp only [hf1, evalProg, evalPrim, evalPrimPure, Option.bind_some, Option.map_some,
    hle_pad, ↓reduceIte, kExpLang, decodeExpInstance]

/-- `kExpProg` evaluates to `some (.bool b)` in `2 ^ (w.length + 4)` fuel whenever the decoded
instance halts with Boolean value `b`. -/
theorem kExpProg_spec (w : Word) (b : Bool)
    (hres : let (code, x, padLen) := decodeExpInstance w
      evalProg (2 ^ padLen) (decodeProg code) (.word x) = some (.bool b)) :
    evalProg (2 ^ (w.length + 4)) kExpProg (.word w) = some (.bool b) := by
  rw [kExpProg_spec_total w]
  simp only [kExpLang, hres]

/-- The universal bounded-halting language `kExpLang` itself belongs to `InEXP`. -/
theorem kExpLang_inEXP : InEXP kExpLang := by
  refine ⟨kExpProg, ⟨5, 1⟩, fun w => ?_⟩
  have hle : w.length + 4 ≤ (⟨5, 1⟩ : PolyBound).eval w.length := by
    simp only [PolyBound.eval, pow_one]; omega
  exact evalProg_mono (Nat.pow_le_pow_right (by omega) hle) (kExpProg_spec_total w)

/-- Every language in `InEXP` is polynomial-time many-one reducible to `kExpLang`. -/
theorem kExpLang_polyManyOne_hard (A : Lang) (hA : InEXP A) : PolyManyOneRed A kExpLang := by
  rcases hA with ⟨P, p, hP⟩
  let code := encodeProg P
  let f : Word → Word := fun x => encodeExpInstance code x (p.eval x.length)
  have hlen_header : ∀ x : Word,
      (natToWord (Nat.pair code (wordToNat x))).length ≤
        Nat.log2 (Nat.pair code (wordToNat x)) + 1 := by
    intro x
    set m := Nat.pair code (wordToNat x)
    by_cases hm : m = 0
    · simp [hm]
    · have h2 := two_pow_sub_one_le_wordToNat (natToWord m)
      rw [wordToNat_natToWord] at h2
      have hlog : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
      by_contra hgt
      have hge : Nat.log2 m + 2 ≤ (natToWord m).length := by omega
      have hpow : 2 ^ (Nat.log2 m + 2) ≤ 2 ^ (natToWord m).length :=
        Nat.pow_le_pow_right (by omega) hge
      have h2m : 2 ^ (Nat.log2 m + 2) = 2 * 2 ^ (Nat.log2 m + 1) := by
        rw [Nat.pow_succ]; ring
      omega
  have hlog_pair : ∀ x : Word,
      Nat.log2 (Nat.pair code (wordToNat x)) ≤ 2 * (code + x.length + 2) := by
    intro x
    have hwx : wordToNat x < 2 ^ (x.length + 1) := wordToNat_lt_two_pow_succ x
    have hcode : code < 2 ^ code := Nat.lt_two_pow_self
    have hmax : max code (wordToNat x) < 2 ^ (code + x.length + 1) := by
      rw [max_lt_iff]
      exact ⟨lt_of_lt_of_le hcode (Nat.pow_le_pow_right (by omega) (by omega)),
        lt_of_lt_of_le hwx (Nat.pow_le_pow_right (by omega) (by omega))⟩
    have hpair : Nat.pair code (wordToNat x) < 2 ^ (2 * (code + x.length + 2)) := by
      have hle : Nat.pair code (wordToNat x) < (max code (wordToNat x) + 1) ^ 2 := by
        unfold Nat.pair
        split_ifs with hlt
        · have hm : max code (wordToNat x) = wordToNat x := max_eq_right (le_of_lt hlt)
          rw [hm]; nlinarith
        · have hm : max code (wordToNat x) = code := max_eq_left (not_lt.mp hlt)
          rw [hm]; nlinarith
      calc
        Nat.pair code (wordToNat x) < (max code (wordToNat x) + 1) ^ 2 := hle
        _ ≤ (2 ^ (code + x.length + 1)) ^ 2 := Nat.pow_le_pow_left hmax 2
        _ = 2 ^ (2 * (code + x.length + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (2 * (code + x.length + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    by_contra hgt
    have hge : 2 * (code + x.length + 2) ≤ Nat.log2 (Nat.pair code (wordToNat x)) := by omega
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
    have hself := Nat.log2_self_le (n := Nat.pair code (wordToNat x)) (by
      intro h0
      rw [h0] at hge
      simp at hge)
    omega
  refine ⟨f, PolyBound.add ⟨4 * code + 12, 1⟩ p, ?_, ?_⟩
  · intro x
    have h1 := hlen_header x
    have h2 := hlog_pair x
    have hflen : (f x).length = p.eval x.length + 1 + (natToWord (Nat.pair code (wordToNat x))).length := by
      simp [f, encodeExpInstance]; omega
    have hadd := PolyBound.le_add ⟨4 * code + 12, 1⟩ p x.length
    have hlin : (natToWord (Nat.pair code (wordToNat x))).length + 1 ≤
        (⟨4 * code + 12, 1⟩ : PolyBound).eval x.length := by
      simp only [PolyBound.eval, pow_one]
      nlinarith
    omega
  · intro x
    simp only [kExpLang, f, decodeExpInstance_encodeExpInstance, code, decodeProg_encodeProg, hP x]

/-- Concrete `p₂`-computable classical Lutz martingale. -/
structure LutzP2Martingale where
  -- Underlying pure-`ℚ` Lutz martingale.
  mart : LutzMartingale
  -- Concrete `BvProg` computing `mart.val w` from `BvVal.word w`.
  valProg : BvProg
  -- Polynomial exponent bound on `p₂`-time `2 ^ timeBound.eval (Nat.log2 (w.length + 1))`.
  timeBound : PolyBound
  -- Correctness of `valProg` on every bit prefix `w` encoded as a `BvVal.word`.
  valProg_spec : ∀ w : List Bool,
    evalProg (2 ^ (timeBound.eval (Nat.log2 (w.length + 1)))) valProg (.word w) =
      some (.rat (mart.val w))

/-- Classical Lutz `p₂`-measure zero: a single `p₂`-computable Lutz martingale succeeds on `X`. -/
def HasLutzMeasureZero (X : Set Lang) : Prop :=
  ∃ d : LutzP2Martingale, ∀ A ∈ X, d.mart.Succeeds A

/-- Classical Lutz `p₂`-measure zero is closed under finite unions (`d₁ + d₂`). -/
theorem hasLutzMeasureZero_union {X Y : Set Lang}
    (hX : HasLutzMeasureZero X) (hY : HasLutzMeasureZero Y) :
    HasLutzMeasureZero (X ∪ Y) := by
  rcases hX with ⟨d₁, hd₁⟩
  rcases hY with ⟨d₂, hd₂⟩
  let tb : PolyBound := PolyBound.add (PolyBound.add d₁.timeBound d₂.timeBound) (PolyBound.const 4)
  refine ⟨⟨d₁.mart.add d₂.mart, .comp (.mkPair d₁.valProg d₂.valProg) (.prim .ratAdd), tb, ?_⟩, ?_⟩
  · intro w
    set L := Nat.log2 (w.length + 1)
    have h1 : d₁.timeBound.eval L + 4 ≤ tb.eval L := by
      have ha := PolyBound.le_add (PolyBound.add d₁.timeBound d₂.timeBound) (PolyBound.const 4) L
      have hb := PolyBound.le_add d₁.timeBound d₂.timeBound L
      change (PolyBound.add d₁.timeBound d₂.timeBound).eval L + (PolyBound.const 4).eval L ≤ tb.eval L at ha
      simp only [PolyBound.eval_const] at ha
      omega
    have h2 : d₂.timeBound.eval L + 4 ≤ tb.eval L := by
      have ha := PolyBound.le_add (PolyBound.add d₁.timeBound d₂.timeBound) (PolyBound.const 4) L
      have hb := PolyBound.le_add d₁.timeBound d₂.timeBound L
      change (PolyBound.add d₁.timeBound d₂.timeBound).eval L + (PolyBound.const 4).eval L ≤ tb.eval L at ha
      simp only [PolyBound.eval_const] at ha
      omega
    have hpow1 : 2 ^ d₁.timeBound.eval L + 4 ≤ 2 ^ tb.eval L := by
      have hle : 2 ^ (d₁.timeBound.eval L + 4) ≤ 2 ^ tb.eval L :=
        Nat.pow_le_pow_right (by omega) h1
      have hmul : 2 ^ (d₁.timeBound.eval L + 4) = 16 * 2 ^ d₁.timeBound.eval L := by
        rw [Nat.pow_add]; norm_num; ring
      have hpos : 1 ≤ 2 ^ d₁.timeBound.eval L := Nat.one_le_two_pow
      omega
    have hpow2 : 2 ^ d₂.timeBound.eval L + 4 ≤ 2 ^ tb.eval L := by
      have hle : 2 ^ (d₂.timeBound.eval L + 4) ≤ 2 ^ tb.eval L :=
        Nat.pow_le_pow_right (by omega) h2
      have hmul : 2 ^ (d₂.timeBound.eval L + 4) = 16 * 2 ^ d₂.timeBound.eval L := by
        rw [Nat.pow_add]; norm_num; ring
      have hpos : 1 ≤ 2 ^ d₂.timeBound.eval L := Nat.one_le_two_pow
      omega
    have hpair := evalProg_mkPair (d₁.valProg_spec w) (d₂.valProg_spec w)
      (fuel := max (2 ^ d₁.timeBound.eval L) (2 ^ d₂.timeBound.eval L) + 1) (le_refl _)
    have haddP : evalProg 1 (.prim .ratAdd)
        (.pair (.rat (d₁.mart.val w)) (.rat (d₂.mart.val w))) =
        some (.rat (d₁.mart.val w + d₂.mart.val w)) := by simp [evalProg, evalPrim]
    have hmax1 : 1 ≤ max (2 ^ d₁.timeBound.eval L) (2 ^ d₂.timeBound.eval L) + 1 := Nat.le_add_left 1 _
    exact evalProg_comp hpair haddP (by
      rw [Nat.max_eq_left hmax1]
      have : max (2 ^ d₁.timeBound.eval L) (2 ^ d₂.timeBound.eval L) + 2 ≤ 2 ^ tb.eval L := by
        rcases le_total (2 ^ d₁.timeBound.eval L) (2 ^ d₂.timeBound.eval L) with hle | hle
        · rw [Nat.max_eq_right hle]; omega
        · rw [Nat.max_eq_left hle]; omega
      omega)
  · intro A hA
    exact d₁.mart.add_succeeds d₂.mart A (hA.imp (hd₁ A) (hd₂ A))

/-- Concrete `p₂`-computable non-monotonic betting game (BvMRSS 2000):
a valid `BettingGame` whose adaptive step `(nextQuery h, bet h)` is computed by a `BvProg` in
`p₂` time `2 ^ stepTime.eval (Nat.log2 (h.length + 1))` and whose cumulative step index before
querying `q_t` satisfies `t ≤ 2 ^ stepBound.eval |q_t|`. -/
structure P2BettingGame where
  -- Underlying pure-`ℚ` non-monotonic betting game.
  game : BettingGame
  -- Validity (non-negative initial capital, no repeat queries, solvency).
  valid : game.Valid
  -- Concrete `BvProg` computing `pair (word (nextQuery h)) (rat (bet h))` from `encHistory h`.
  stepProg : BvProg
  -- `p₂` step-computation polynomial exponent.
  stepTime : PolyBound
  -- `p₂` cumulative step-length bound: step `t` queries `q_t` only with `t ≤ 2 ^ stepBound.eval |q_t|`.
  stepBound : PolyBound
  -- Correctness of `stepProg` on every reachable history.
  stepProg_spec : ∀ σ : List Bool,
    let h := (game.runOnBits σ).history
    evalProg (2 ^ (stepTime.eval (Nat.log2 (σ.length + 1)))) stepProg (encHistory h) =
      some (.pair (.word (game.nextQuery h)) (.rat (game.bet h)))
  -- Cumulative step-length bound on every reachable step.
  step_le_exp_len : ∀ σ : List Bool,
    σ.length ≤ 2 ^ (stepBound.eval (game.nextQuery (game.runOnBits σ).history).length)

/-- BvMRSS non-monotonic `p₂`-betting-game measure zero: a single `P2BettingGame` succeeds on `X`. -/
def HasBetMeasureZero (X : Set Lang) : Prop :=
  ∃ G : P2BettingGame, ∀ A ∈ X, G.game.Succeeds A

/-- Downward monotonicity of `HasBetMeasureZero`. -/
theorem hasBetMeasureZero_mono {X Y : Set Lang} (hsub : X ⊆ Y) (hY : HasBetMeasureZero Y) :
    HasBetMeasureZero X := by
  rcases hY with ⟨G, hG⟩
  exact ⟨G, fun A hA => hG A (hsub hA)⟩

/-- Downward monotonicity of `HasLutzMeasureZero`. -/
theorem hasLutzMeasureZero_mono {X Y : Set Lang} (hsub : X ⊆ Y) (hY : HasLutzMeasureZero Y) :
    HasLutzMeasureZero X := by
  rcases hY with ⟨d, hd⟩
  exact ⟨d, fun A hA => hd A (hsub hA)⟩

/-- Concrete `BvProg` lifting any `LutzP2Martingale` into a `P2BettingGame` by recovering
`historyBits h` via lookups at `natToWord 0, ..., natToWord (h.length - 1)`. -/
def lutzStepProg (d : LutzP2Martingale) : BvProg :=
  let buildBits : BvProg :=
    .comp (.mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.word []))))
      (.comp
        (.iter (.comp (.prim .fst) (.prim .listLen))
          (.mkPair (.prim .fst)
            (.mkPair
              (.comp (.mkPair (.comp (.prim .snd) (.prim .fst)) (.constVal (.nat 1))) (.prim .natAdd))
              (.comp
                (.mkPair
                  (.comp (.prim .snd) (.prim .snd))
                  (.comp
                    (.mkPair
                      (.comp
                        (.mkPair
                          (.comp (.comp (.prim .snd) (.prim .fst)) (.prim .natToWord))
                          (.prim .fst))
                        (.comp (.prim .historyLookup) (.prim .snd)))
                      (.constVal (.word [])))
                    (.prim .wordCons)))
                (.prim .wordAppend)))))
        (.comp (.prim .snd) (.prim .snd)))
  let valTrue := .comp (.comp (.mkPair buildBits (.constVal (.word [true]))) (.prim .wordAppend)) d.valProg
  let valFalse := .comp (.comp (.mkPair buildBits (.constVal (.word [false]))) (.prim .wordAppend)) d.valProg
  let betP := .comp (.mkPair (.comp (.mkPair valTrue valFalse) (.prim .ratSub)) (.constVal (.rat 2)))
    (.prim .ratDiv)
  .mkPair (.comp (.prim .listLen) (.prim .natToWord)) betP

private theorem lookup_lutz_history (d : LutzMartingale) (σ : List Bool) (j : ℕ) (hj : j < σ.length) :
    ((d.toBettingGame.runOnBits σ).history.find? (fun p => decide (p.1 = natToWord j))) =
      some (natToWord j, σ[j]'hj) := by
  induction σ using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton σ b ih =>
    rw [d.toBettingGame.runOnBits_append_singleton, BettingGame.step, List.find?_cons]
    have hq : d.toBettingGame.nextQuery (d.toBettingGame.runOnBits σ).history = natToWord σ.length := by
      change natToWord (d.toBettingGame.runOnBits σ).history.length = _
      rw [d.toBettingGame.runOnBits_history_length]
    rw [hq]
    by_cases hlt : j < σ.length
    · have hne : natToWord σ.length ≠ natToWord j := fun h => by
        have := natToWord_injective h; omega
      simp only [decide_eq_false hne, List.getElem_append_left hlt]
      exact ih hlt
    · have hjeq : j = σ.length := by simp at hj; omega
      subst hjeq
      simp

/-- **Classical Lutz `p₂`-Measure Embeds Into Non-Monotonic `p₂`-Betting-Game Measure
(`bvmrss00_monotone_embeds_nonmonotone`):**
Every `LutzP2Martingale` compiles to a valid `P2BettingGame` with identical capital trajectory,
yielding `HasLutzMeasureZero X → HasBetMeasureZero X`. -/
theorem bvmrss00_monotone_embeds_nonmonotone (X : Set Lang) :
    HasLutzMeasureZero X → HasBetMeasureZero X := by
  rintro ⟨d, hd⟩
  let tb : PolyBound := ⟨(d.timeBound.c + 1) * 2 ^ d.timeBound.k + 30, max d.timeBound.k 1⟩
  have hspec : ∀ σ : List Bool,
      let h := (d.mart.toBettingGame.runOnBits σ).history
      evalProg (2 ^ (tb.eval (Nat.log2 (σ.length + 1)))) (lutzStepProg d) (encHistory h) =
        some (.pair (.word (d.mart.toBettingGame.nextQuery h)) (.rat (d.mart.toBettingGame.bet h))) := by
    intro σ
    set h := (d.mart.toBettingGame.runOnBits σ).history
    have hlen : h.length = σ.length := d.mart.toBettingGame.runOnBits_history_length σ
    set stepB : BvProg :=
      .mkPair (.prim .fst)
        (.mkPair
          (.comp (.mkPair (.comp (.prim .snd) (.prim .fst)) (.constVal (.nat 1))) (.prim .natAdd))
          (.comp
            (.mkPair
              (.comp (.prim .snd) (.prim .snd))
              (.comp
                (.mkPair
                  (.comp
                    (.mkPair
                      (.comp (.comp (.prim .snd) (.prim .fst)) (.prim .natToWord))
                      (.prim .fst))
                    (.comp (.prim .historyLookup) (.prim .snd)))
                  (.constVal (.word [])))
                (.prim .wordCons)))
            (.prim .wordAppend)))
    have hstepB : ∀ j, j < σ.length →
        evalProg 12 stepB (.pair (encHistory h) (.pair (.nat j) (.word (σ.take j)))) =
          some (.pair (encHistory h) (.pair (.nat (j + 1)) (.word (σ.take (j + 1))))) := by
      intro j hj
      have hlu := lookupHistoryVal_encHistory (natToWord j) h
      have hfind : h.find? (fun p => decide (p.1 = natToWord j)) = some (natToWord j, σ[j]'hj) :=
        lookup_lutz_history d.mart σ j hj
      have htake : σ.take (j + 1) = σ.take j ++ [σ[j]'hj] := List.take_succ_eq_append_getElem hj
      simp only [stepB, evalProg, evalPrim, evalPrimPure, encHistory, hlu, hfind, Option.bind_some,
        Option.map_some, htake]
    have hfwd : ∀ (m start fuel' : ℕ), start + m ≤ σ.length → m + 12 ≤ fuel' →
        evalProg.evalIter fuel' m stepB
          (.pair (encHistory h) (.pair (.nat start) (.word (σ.take start)))) =
          some (.pair (encHistory h) (.pair (.nat (start + m)) (.word (σ.take (start + m))))) := by
      intro m
      induction m with
      | zero => intro start fuel' _ _; simp [evalProg.evalIter]
      | succ m ihm =>
        intro start fuel' hsm hfm
        cases fuel' with
        | zero => omega
        | succ fuel' =>
          simp only [evalProg.evalIter, Option.bind_eq_some_iff]
          refine ⟨.pair (encHistory h) (.pair (.nat (start + 1)) (.word (σ.take (start + 1)))),
            evalProg_mono (by omega) (hstepB start (by omega)), ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using ihm (start + 1) fuel' (by omega) (by omega)
    set buildBits : BvProg :=
      .comp (.mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.word []))))
        (.comp (.iter (.comp (.prim .fst) (.prim .listLen)) stepB)
          (.comp (.prim .snd) (.prim .snd)))
    have hbuild : evalProg (σ.length + 18) buildBits (encHistory h) = some (.word σ) := by
      have hinit : evalProg 3 (.mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.word []))))
          (encHistory h) = some (.pair (encHistory h) (.pair (.nat 0) (.word []))) := by
        simp [evalProg]
      have hiter : evalProg (σ.length + 14) (.iter (.comp (.prim .fst) (.prim .listLen)) stepB)
          (.pair (encHistory h) (.pair (.nat 0) (.word []))) =
          some (.pair (encHistory h) (.pair (.nat σ.length) (.word σ))) := by
        have hlenMap : (h.map fun p => BvVal.pair (.word p.1) (.bool p.2)).length = σ.length := by
          simp [hlen]
        have hcnt : evalProg (σ.length + 13) (.comp (.prim .fst) (.prim .listLen))
            (.pair (encHistory h) (.pair (.nat 0) (.word []))) = some (.nat σ.length) := by
          have hc1 : evalProg 1 (.prim .fst) (.pair (encHistory h) (.pair (.nat 0) (.word []))) =
              some (encHistory h) := by simp [evalProg, evalPrim]
          have hc2 : evalProg 1 (.prim .listLen) (encHistory h) = some (.nat σ.length) := by
            simp [evalProg, evalPrim, encHistory, hlenMap]
          exact evalProg_comp hc1 hc2 (by rw [Nat.max_self]; omega)
        have hres := hfwd σ.length 0 (σ.length + 13) (by omega) (by omega)
        rw [show σ.length + 14 = (σ.length + 13) + 1 from rfl, evalProg, Option.bind_eq_some_iff]
        exact ⟨.nat σ.length, hcnt, by simpa [List.take_length] using hres⟩
      have hout : evalProg 3 (.comp (.prim .snd) (.prim .snd))
          (.pair (encHistory h) (.pair (.nat σ.length) (.word σ))) = some (.word σ) := by
        simp [evalProg, evalPrim]
      have hmid := evalProg_comp hiter hout (fuel := σ.length + 16) (by
        rw [Nat.max_eq_left (by omega)]; omega)
      exact evalProg_comp hinit hmid (by rw [Nat.max_eq_right (by omega)]; omega)
    set L := Nat.log2 (σ.length + 1)
    have hL_succ : ∀ b : Bool, Nat.log2 ((σ ++ [b]).length + 1) ≤ L + 1 := by
      intro b
      have hlen2 : (σ ++ [b]).length + 1 = σ.length + 2 := by simp
      rw [hlen2]
      have hlt : σ.length + 2 < 2 ^ (L + 2) := by
        have h1 : σ.length + 1 < 2 ^ (L + 1) := Nat.lt_log2_self
        have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; ring
        have hpos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
        omega
      by_contra hgt
      have hge : L + 2 ≤ Nat.log2 (σ.length + 2) := by omega
      have hpow : 2 ^ (L + 2) ≤ σ.length + 2 :=
        le_trans (Nat.pow_le_pow_right (by omega) hge) (Nat.log2_self_le (by omega))
      omega
    have htb_ge : d.timeBound.eval (L + 1) + 20 ≤ tb.eval L ∧ L + 20 ≤ tb.eval L := by
      have h1 : 1 ≤ L + 1 := Nat.succ_pos L
      have h2L : L + 2 ≤ 2 * (L + 1) := by omega
      have hpow1 : (L + 1) ^ d.timeBound.k ≤ (L + 1) ^ max d.timeBound.k 1 :=
        Nat.pow_le_pow_right h1 (le_max_left _ _)
      have hpowL : L + 1 ≤ (L + 1) ^ max d.timeBound.k 1 := by
        simpa only [pow_one] using Nat.pow_le_pow_right h1 (le_max_right d.timeBound.k 1)
      have hpow2 : (L + 2) ^ d.timeBound.k ≤ 2 ^ d.timeBound.k * (L + 1) ^ max d.timeBound.k 1 :=
        calc
          (L + 2) ^ d.timeBound.k ≤ (2 * (L + 1)) ^ d.timeBound.k := Nat.pow_le_pow_left h2L _
          _ = 2 ^ d.timeBound.k * (L + 1) ^ d.timeBound.k := Nat.mul_pow _ _ _
          _ ≤ 2 ^ d.timeBound.k * (L + 1) ^ max d.timeBound.k 1 := Nat.mul_le_mul_left _ hpow1
      have hmul : d.timeBound.c * (L + 2) ^ d.timeBound.k ≤
          (d.timeBound.c + 1) * 2 ^ d.timeBound.k * (L + 1) ^ max d.timeBound.k 1 := by
        calc
          d.timeBound.c * (L + 2) ^ d.timeBound.k
            ≤ d.timeBound.c * (2 ^ d.timeBound.k * (L + 1) ^ max d.timeBound.k 1) :=
              Nat.mul_le_mul_left _ hpow2
          _ = d.timeBound.c * 2 ^ d.timeBound.k * (L + 1) ^ max d.timeBound.k 1 := by ring
          _ ≤ (d.timeBound.c + 1) * 2 ^ d.timeBound.k * (L + 1) ^ max d.timeBound.k 1 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have htb_eq : tb.eval L =
          (d.timeBound.c + 1) * 2 ^ d.timeBound.k * (L + 1) ^ max d.timeBound.k 1 +
            30 * (L + 1) ^ max d.timeBound.k 1 := by
        simp only [tb, PolyBound.eval]; ring
      have hd_eq : d.timeBound.eval (L + 1) = d.timeBound.c * (L + 2) ^ d.timeBound.k := rfl
      constructor <;> omega
    have hfuel_big : σ.length + 30 ≤ 2 ^ tb.eval L ∧
        2 ^ d.timeBound.eval (L + 1) + 30 ≤ 2 ^ tb.eval L := by
      have h1 : σ.length + 1 < 2 ^ (L + 1) := Nat.lt_log2_self
      have h2 : 2 ^ (L + 20) ≤ 2 ^ tb.eval L := Nat.pow_le_pow_right (by omega) htb_ge.2
      have h3 : 2 ^ (L + 20) = 2 ^ 19 * 2 ^ (L + 1) := by rw [← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (d.timeBound.eval (L + 1) + 20) ≤ 2 ^ tb.eval L :=
        Nat.pow_le_pow_right (by omega) htb_ge.1
      have h5 : 2 ^ (d.timeBound.eval (L + 1) + 20) = 2 ^ 20 * 2 ^ d.timeBound.eval (L + 1) := by
        rw [Nat.pow_add, Nat.mul_comm]
      have hp1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      have hp2 : 1 ≤ 2 ^ d.timeBound.eval (L + 1) := Nat.one_le_two_pow
      constructor <;> omega
    set F0 := max (σ.length + 21) (2 ^ d.timeBound.eval (L + 1))
    have hF0_ge1 : σ.length + 21 ≤ F0 := le_max_left _ _
    have hF0_ge2 : 2 ^ d.timeBound.eval (L + 1) ≤ F0 := le_max_right _ _
    have hF0_le : F0 + 9 ≤ 2 ^ tb.eval L := by
      rcases le_total (σ.length + 21) (2 ^ d.timeBound.eval (L + 1)) with hle | hle
      · rw [show F0 = 2 ^ d.timeBound.eval (L + 1) from Nat.max_eq_right hle]; omega
      · rw [show F0 = σ.length + 21 from Nat.max_eq_left hle]; omega
    have hvalBranch : ∀ b : Bool,
        evalProg (F0 + 1)
          (.comp (.comp (.mkPair buildBits (.constVal (.word [b]))) (.prim .wordAppend)) d.valProg)
          (encHistory h) = some (.rat (d.mart.val (σ ++ [b]))) := by
      intro b
      have hcb : evalProg 1 (.constVal (.word [b])) (encHistory h) = some (.word [b]) := by
        simp [evalProg]
      have hp1 := evalProg_mkPair hbuild hcb (fuel := σ.length + 19) (by
        rw [Nat.max_eq_left (by omega)])
      have happ : evalProg 1 (.prim .wordAppend) (.pair (.word σ) (.word [b])) =
          some (.word (σ ++ [b])) := by simp [evalProg, evalPrim]
      have hp2 := evalProg_comp hp1 happ (fuel := σ.length + 20) (by
        rw [Nat.max_eq_left (by omega)])
      have hv := evalProg_mono (Nat.pow_le_pow_right (by omega)
        (d.timeBound.eval_mono (hL_succ b))) (d.valProg_spec (σ ++ [b]))
      exact evalProg_comp hp2 hv (by
        rcases le_total (σ.length + 20) (2 ^ d.timeBound.eval (L + 1)) with hle | hle
        · rw [Nat.max_eq_right hle]; omega
        · rw [Nat.max_eq_left hle]; omega)
    have hqP : evalProg 3 (.comp (.prim .listLen) (.prim .natToWord)) (encHistory h) =
        some (.word (natToWord h.length)) := by
      have h1 : evalProg 1 (.prim .listLen) (encHistory h) = some (.nat h.length) := by
        simp [evalProg, evalPrim, encHistory]
      have h2 : evalProg 1 (.prim .natToWord) (.nat h.length) = some (.word (natToWord h.length)) := by
        simp [evalProg, evalPrim]
      exact evalProg_comp h1 h2 (by decide)
    have hbetP : evalProg (F0 + 5)
        (.comp (.mkPair (.comp (.mkPair
            (.comp (.comp (.mkPair buildBits (.constVal (.word [true]))) (.prim .wordAppend)) d.valProg)
            (.comp (.comp (.mkPair buildBits (.constVal (.word [false]))) (.prim .wordAppend)) d.valProg))
          (.prim .ratSub)) (.constVal (.rat 2))) (.prim .ratDiv)) (encHistory h) =
        some (.rat ((d.mart.val (σ ++ [true]) - d.mart.val (σ ++ [false])) / 2)) := by
      have hp1 := evalProg_mkPair (hvalBranch true) (hvalBranch false) (fuel := F0 + 2) (by
        rw [Nat.max_self])
      have hsub : evalProg 1 (.prim .ratSub)
          (.pair (.rat (d.mart.val (σ ++ [true]))) (.rat (d.mart.val (σ ++ [false])))) =
          some (.rat (d.mart.val (σ ++ [true]) - d.mart.val (σ ++ [false]))) := by
        simp [evalProg, evalPrim]
      have hp2 := evalProg_comp hp1 hsub (fuel := F0 + 3) (by rw [Nat.max_eq_left (by omega)])
      have hc2 : evalProg 1 (.constVal (.rat 2)) (encHistory h) = some (.rat 2) := by
        simp [evalProg]
      have hp3 := evalProg_mkPair hp2 hc2 (fuel := F0 + 4) (by rw [Nat.max_eq_left (by omega)])
      have hdiv : evalProg 1 (.prim .ratDiv)
          (.pair (.rat (d.mart.val (σ ++ [true]) - d.mart.val (σ ++ [false]))) (.rat 2)) =
          some (.rat ((d.mart.val (σ ++ [true]) - d.mart.val (σ ++ [false])) / 2)) := by
        simp [evalProg, evalPrim]
      exact evalProg_comp hp3 hdiv (by rw [Nat.max_eq_left (by omega)])
    have hfinal := evalProg_mkPair hqP hbetP (fuel := 2 ^ tb.eval L) (by
      rw [Nat.max_eq_right (by omega)]; omega)
    have hbits : historyBits h = σ := d.mart.toBettingGame.historyBits_runOnBits σ
    change evalProg (2 ^ tb.eval L) (lutzStepProg d) (encHistory h) =
      some (.pair (.word (natToWord h.length))
        (.rat ((d.mart.val (historyBits h ++ [true]) - d.mart.val (historyBits h ++ [false])) / 2)))
    rw [hbits]
    exact hfinal
  refine ⟨⟨d.mart.toBettingGame, d.mart.toBettingGame_valid, lutzStepProg d, tb, ⟨1, 1⟩, hspec, ?_⟩, ?_⟩
  · intro σ
    have hlt := wordToNat_lt_two_pow_succ (natToWord σ.length)
    rw [wordToNat_natToWord] at hlt
    have hlen := d.mart.toBettingGame.runOnBits_history_length σ
    change σ.length ≤ 2 ^ (1 * ((natToWord (d.mart.toBettingGame.runOnBits σ).history.length).length + 1) ^ 1)
    rw [hlen]
    simp only [one_mul, pow_one]
    omega
  · intro A hA
    exact (bvmrss00_monotone_embeds_nonmonotone_raw d.mart).2.2 A |>.mp (hd A hA)

/-- Concrete `BvProg` computing `n ^ k` from `BvVal.nat n`. -/
def natPowConstProg : ℕ → BvProg
  | 0 => .constVal (.nat 1)
  | k + 1 => .comp (.mkPair .id (natPowConstProg k)) (.prim .natMul)

/-- `natPowConstProg k` computes `n ^ k` in `2 * k + 1` fuel. -/
theorem natPowConstProg_spec (k n : ℕ) :
    evalProg (2 * k + 1) (natPowConstProg k) (.nat n) = some (.nat (n ^ k)) := by
  induction k with
  | zero => simp [natPowConstProg, evalProg]
  | succ k ih =>
    have h1 : evalProg 1 .id (.nat n) = some (.nat n) := by simp [evalProg]
    have hp := evalProg_mkPair h1 ih (fuel := 2 * k + 2) (by
      rw [Nat.max_eq_right (by omega)])
    have hm : evalProg 1 (.prim .natMul) (.pair (.nat n) (.nat (n ^ k))) =
        some (.nat (n ^ (k + 1))) := by
      simp [evalProg, evalPrim, pow_succ, Nat.mul_comm]
    exact evalProg_comp hp hm (by rw [Nat.max_eq_left (by omega)]; omega)

/-- Concrete `BvProg` computing `p.eval n = p.c * (n + 1) ^ p.k` from `BvVal.nat n`. -/
def polyBoundProg (p : PolyBound) : BvProg :=
  .comp
    (.mkPair (.constVal (.nat p.c))
      (.comp (.comp (.mkPair .id (.constVal (.nat 1))) (.prim .natAdd)) (natPowConstProg p.k)))
    (.prim .natMul)

/-- `polyBoundProg p` computes `p.eval n` in `2 * p.k + 6` fuel. -/
theorem polyBoundProg_spec (p : PolyBound) (n : ℕ) :
    evalProg (2 * p.k + 6) (polyBoundProg p) (.nat n) = some (.nat (p.eval n)) := by
  have h1 : evalProg 1 .id (.nat n) = some (.nat n) := by simp [evalProg]
  have h2 : evalProg 1 (.constVal (.nat 1)) (.nat n) = some (.nat 1) := by simp [evalProg]
  have h3 := evalProg_mkPair h1 h2 (fuel := 2) (by decide)
  have h4 : evalProg 1 (.prim .natAdd) (.pair (.nat n) (.nat 1)) = some (.nat (n + 1)) := by
    simp [evalProg, evalPrim]
  have h5 := evalProg_comp h3 h4 (fuel := 3) (by decide)
  have h6 := evalProg_comp h5 (natPowConstProg_spec p.k (n + 1)) (fuel := 2 * p.k + 4) (by
    rcases le_total 3 (2 * p.k + 1) with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega)
  have hc : evalProg 1 (.constVal (.nat p.c)) (.nat n) = some (.nat p.c) := by simp [evalProg]
  have h7 := evalProg_mkPair hc h6 (fuel := 2 * p.k + 5) (by rw [Nat.max_eq_right (by omega)])
  have hm : evalProg 1 (.prim .natMul) (.pair (.nat p.c) (.nat ((n + 1) ^ p.k))) =
      some (.nat (p.eval n)) := by simp [evalProg, evalPrim, PolyBound.eval]
  exact evalProg_comp h7 hm (by rw [Nat.max_eq_left (by omega)])

/-- Adaptive adversary bit-stream against a betting game `G`: at each step `t`, answers
`true` iff `G.bet h < 0`, ensuring the adversary never increases `G`'s capital. -/
def advBits (G : BettingGame) : ℕ → List Bool
  | 0 => []
  | t + 1 =>
    let σ := advBits G t
    σ ++ [decide (G.bet (G.runOnBits σ).history < 0)]

/-- Unfolding lemma for `advBits` at successor steps. -/
theorem advBits_succ (G : BettingGame) (t : ℕ) :
    advBits G (t + 1) = advBits G t ++ [decide (G.bet (G.runOnBits (advBits G t)).history < 0)] := rfl

/-- Length of `advBits G t` is `t`. -/
@[simp] theorem advBits_length (G : BettingGame) (t : ℕ) : (advBits G t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [advBits_succ, ih]

/-- Adaptive adversary state at step `t`: `G.runOnBits (advBits G t)`. -/
def advTrace (G : BettingGame) (t : ℕ) : BetState :=
  G.runOnBits (advBits G t)

/-- Unfolding lemma for `advTrace` at successor steps. -/
theorem advTrace_succ (G : BettingGame) (t : ℕ) :
    advTrace G (t + 1) = G.step (advTrace G t) (decide (G.bet (advTrace G t).history < 0)) := by
  rw [advTrace, advBits_succ, G.runOnBits_append_singleton]; rfl

/-- Capital along the adaptive adversary trace is monotonically non-increasing (`≤ G.initCap`). -/
theorem advTrace_cap_le (G : BettingGame) (t : ℕ) : (advTrace G t).cap ≤ G.initCap := by
  induction t with
  | zero => exact le_refl _
  | succ t ih =>
    rw [advTrace_succ, BettingGame.step]
    by_cases hneg : G.bet (advTrace G t).history < 0
    · simp only [decide_eq_true hneg, ↓reduceIte]
      linarith
    · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
      have hge : 0 ≤ G.bet (advTrace G t).history := not_lt.mp hneg
      linarith

/-- Explicit adaptive-adversary diagonal language `diagLang G` defeating `G : P2BettingGame`. -/
def diagLang (G : P2BettingGame) (x : Word) : Bool :=
  let B := 2 ^ (G.stepBound.eval x.length) + 1
  match (advTrace G.game B).history.find? (fun p => decide (p.1 = x)) with
  | some p => p.2
  | none => false

private theorem find_advTrace_of_lt {G : BettingGame} (hG : G.Valid) {t B : ℕ} (htB : t < B) :
    (advTrace G B).history.find?
      (fun p => decide (p.1 = G.nextQuery (advTrace G t).history)) =
      some (G.nextQuery (advTrace G t).history,
        decide (G.bet (advTrace G t).history < 0)) := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [advTrace_succ, BettingGame.step, List.find?_cons]
    by_cases htEq : t = B
    · subst htEq; simp
    · have hlt : t < B := by omega
      have hqMem : G.nextQuery (advTrace G t).history ∈ (advTrace G B).history.map Prod.fst := by
        have hfindB := ih hlt
        have hmem := List.mem_of_find?_eq_some hfindB
        exact List.mem_map_of_mem hmem
      have hne : G.nextQuery (advTrace G B).history ≠
          G.nextQuery (advTrace G t).history := fun heq =>
        hG.noRepeat (advBits G B) (heq ▸ hqMem)
      simp only [decide_eq_false hne]
      exact ih hlt

/-- Against `diagLang G`, `G` follows the exact adversary trace `advTrace G.game t` at every step `t`. -/
theorem diagLang_runState_eq_advTrace (G : P2BettingGame) (t : ℕ) :
    G.game.runState (diagLang G) t = advTrace G.game t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [BettingGame.runState, ih]
    set q := G.game.nextQuery (advTrace G.game t).history
    have htLe : t ≤ 2 ^ (G.stepBound.eval q.length) := by
      simpa [advTrace, advBits_length, q] using G.step_le_exp_len (advBits G.game t)
    have hdiag : diagLang G q = decide (G.game.bet (advTrace G.game t).history < 0) := by
      dsimp only [diagLang]
      have hfind := find_advTrace_of_lt G.valid (by omega : t < 2 ^ (G.stepBound.eval q.length) + 1)
      change (match (advTrace G.game (2 ^ G.stepBound.eval q.length + 1)).history.find?
        (fun p => decide (p.1 = G.game.nextQuery (advTrace G.game t).history)) with
        | some p => p.2
        | none => false) = _
      rw [hfind]
    rw [hdiag, advTrace_succ]

/-- `G` never exceeds its initial capital on `diagLang G`, hence fails on `diagLang G`. -/
theorem diagLang_not_succeeds (G : P2BettingGame) :
    (∀ t : ℕ, G.game.capital (diagLang G) t ≤ G.game.initCap) ∧
    ¬ G.game.Succeeds (diagLang G) := by
  have hcap : ∀ t : ℕ, G.game.capital (diagLang G) t ≤ G.game.initCap := fun t => by
    rw [BettingGame.capital, diagLang_runState_eq_advTrace G t]
    exact advTrace_cap_le G.game t
  refine ⟨hcap, fun hS => ?_⟩
  obtain ⟨t, ht⟩ := hS (G.game.initCap + 1)
  linarith [hcap t]

/-- Concrete `BvProg` deciding `diagLang G` in `EXP` time (`2 ^ poly(|x|)`). -/
def diagProg (G : P2BettingGame) : BvProg :=
  -- Input: `.word x`
  -- Step 1: Build pair `(.word x, .list [])`
  -- Step 2: Iterate `2 ^ G.stepBound.eval |x| + 1` times on `(.word x, h)`:
  --         run `G.stepProg` on `h` to get `(q, β)`, compute `ans := (β < 0)`, prepend `(q, ans)` to `h`.
  -- Step 3: Look up `x` in final `h` and return `.snd` (`Bool`).
  let countP : BvProg :=
    .comp (.mkPair (.comp (.comp (.comp (.prim .fst) (.prim .wordLen)) (polyBoundProg G.stepBound))
      (.prim .natPow2)) (.constVal (.nat 1))) (.prim .natAdd)
  let stepP : BvProg :=
    .mkPair (.prim .fst)
      (.comp
        (.mkPair
          (.comp (.comp (.prim .snd) G.stepProg)
            (.mkPair (.prim .fst)
              (.comp (.mkPair (.prim .snd) (.constVal (.rat 0))) (.prim .ratLt))))
          (.prim .snd))
        (.prim .listCons))
  .comp (.mkPair .id (.constVal (.list [])))
    (.comp (.iter countP stepP)
      (.comp (.prim .historyLookup) (.prim .snd)))

/-- `diagLang G` belongs to `InEXP` for every `P2BettingGame G`. -/
theorem diagLang_inEXP (G : P2BettingGame) : InEXP (diagLang G) := by
  let compB : PolyBound := PolyBound.comp G.stepTime (PolyBound.add G.stepBound (PolyBound.const 2))
  let totalB : PolyBound := PolyBound.add (PolyBound.add G.stepBound compB)
    (PolyBound.const (2 * G.stepBound.k + 30))
  refine ⟨diagProg G, totalB, fun x => ?_⟩
  set B := 2 ^ (G.stepBound.eval x.length) + 1
  set Mstep := 2 ^ (G.stepTime.eval (G.stepBound.eval x.length + 2))
  set stepP : BvProg :=
    .mkPair (.prim .fst)
      (.comp
        (.mkPair
          (.comp (.comp (.prim .snd) G.stepProg)
            (.mkPair (.prim .fst)
              (.comp (.mkPair (.prim .snd) (.constVal (.rat 0))) (.prim .ratLt))))
          (.prim .snd))
        (.prim .listCons))
  have hstep : ∀ j, j < B →
      evalProg (Mstep + 8) stepP (.pair (.word x) (encHistory (advTrace G.game j).history)) =
        some (.pair (.word x) (encHistory (advTrace G.game (j + 1)).history)) := by
    intro j hj
    have hlog_le : Nat.log2 (j + 1) ≤ G.stepBound.eval x.length + 2 := by
      have hjlt : j + 1 < 2 ^ (G.stepBound.eval x.length + 2) := by
        have hpos : 1 ≤ 2 ^ G.stepBound.eval x.length := Nat.one_le_two_pow
        have hpow : 2 ^ (G.stepBound.eval x.length + 2) = 4 * 2 ^ G.stepBound.eval x.length := by
          rw [Nat.pow_add]; norm_num; ring
        omega
      by_contra hgt
      have hge : G.stepBound.eval x.length + 2 ≤ Nat.log2 (j + 1) := by omega
      have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
      have hself := Nat.log2_self_le (by omega : j + 1 ≠ 0)
      omega
    have hGstep : evalProg Mstep G.stepProg (encHistory (advTrace G.game j).history) =
        some (.pair (.word (G.game.nextQuery (advTrace G.game j).history))
          (.rat (G.game.bet (advTrace G.game j).history))) := by
      have hsp := G.stepProg_spec (advBits G.game j)
      rw [advBits_length] at hsp
      exact evalProg_mono (Nat.pow_le_pow_right (by omega) (G.stepTime.eval_mono hlog_le)) hsp
    set qj := G.game.nextQuery (advTrace G.game j).history
    set βj := G.game.bet (advTrace G.game j).history
    have hMpos : 1 ≤ Mstep := Nat.one_le_two_pow
    have h1 : evalProg 1 (.prim .fst) (.pair (.word x) (encHistory (advTrace G.game j).history)) =
        some (.word x) := by simp [evalProg, evalPrim]
    have h2 : evalProg 1 (.prim .snd) (.pair (.word x) (encHistory (advTrace G.game j).history)) =
        some (encHistory (advTrace G.game j).history) := by simp [evalProg, evalPrim]
    have h3 := evalProg_comp h2 hGstep (fuel := Mstep + 1) (by rw [Nat.max_eq_right hMpos])
    have h4a : evalProg 1 (.prim .fst) (.pair (.word qj) (.rat βj)) = some (.word qj) := by
      simp [evalProg, evalPrim]
    have h4b : evalProg 1 (.prim .snd) (.pair (.word qj) (.rat βj)) = some (.rat βj) := by
      simp [evalProg, evalPrim]
    have h4c : evalProg 1 (.constVal (.rat 0)) (.pair (.word qj) (.rat βj)) = some (.rat 0) := by
      simp [evalProg]
    have h4d := evalProg_mkPair h4b h4c (fuel := 2) (by decide)
    have h4e : evalProg 1 (.prim .ratLt) (.pair (.rat βj) (.rat 0)) =
        some (.bool (decide (βj < 0))) := by simp [evalProg, evalPrim]
    have h4f := evalProg_comp h4d h4e (fuel := 3) (by decide)
    have h4g := evalProg_mkPair h4a h4f (fuel := 4) (by decide)
    have h5 := evalProg_comp h3 h4g (fuel := Mstep + 5) (by
      rcases le_total (Mstep + 1) 4 with h | h
      · rw [Nat.max_eq_right h]; omega
      · rw [Nat.max_eq_left h]; omega)
    have h6 := evalProg_mkPair h5 h2 (fuel := Mstep + 6) (by
      rw [Nat.max_eq_left (by omega)])
    have h7 : evalProg 1 (.prim .listCons)
        (.pair (.pair (.word qj) (.bool (decide (βj < 0))))
          (encHistory (advTrace G.game j).history)) =
        some (encHistory (advTrace G.game (j + 1)).history) := by
      rw [advTrace_succ]
      simp [evalProg, evalPrim, encHistory, BettingGame.step, qj, βj]
    have h8 := evalProg_comp h6 h7 (fuel := Mstep + 7) (by rw [Nat.max_eq_left (by omega)])
    exact evalProg_mkPair h1 h8 (by rw [Nat.max_eq_right (by omega)])
  have hfwd : ∀ (m start fuel' : ℕ), start + m ≤ B → m + (Mstep + 8) ≤ fuel' →
      evalProg.evalIter fuel' m stepP (.pair (.word x) (encHistory (advTrace G.game start).history)) =
        some (.pair (.word x) (encHistory (advTrace G.game (start + m)).history)) := by
    intro m
    induction m with
    | zero => intro start fuel' _ _; simp [evalProg.evalIter]
    | succ m ihm =>
      intro start fuel' hsm hfm
      have hM0 : 0 ≤ Mstep := Nat.zero_le _
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        simp only [evalProg.evalIter, Option.bind_eq_some_iff]
        refine ⟨.pair (.word x) (encHistory (advTrace G.game (start + 1)).history),
          evalProg_mono (by omega) (hstep start (by omega)), ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using ihm (start + 1) fuel' (by omega) (by omega)
  have hcount : evalProg (2 * G.stepBound.k + 12)
      (.comp (.mkPair (.comp (.comp (.comp (.prim .fst) (.prim .wordLen)) (polyBoundProg G.stepBound))
        (.prim .natPow2)) (.constVal (.nat 1))) (.prim .natAdd))
      (.pair (.word x) (.list [])) = some (.nat B) := by
    have h1 : evalProg 1 (.prim .fst) (.pair (.word x) (.list [])) = some (.word x) := by
      simp [evalProg, evalPrim]
    have h2 : evalProg 1 (.prim .wordLen) (.word x) = some (.nat x.length) := by
      simp [evalProg, evalPrim]
    have h3 := evalProg_comp h1 h2 (fuel := 2) (by decide)
    have h4 := evalProg_comp h3 (polyBoundProg_spec G.stepBound x.length)
      (fuel := 2 * G.stepBound.k + 7) (by rw [Nat.max_eq_right (by omega)])
    have h5 : evalProg 1 (.prim .natPow2) (.nat (G.stepBound.eval x.length)) =
        some (.nat (2 ^ G.stepBound.eval x.length)) := by simp [evalProg, evalPrim]
    have h6 := evalProg_comp h4 h5 (fuel := 2 * G.stepBound.k + 8) (by rw [Nat.max_eq_left (by omega)])
    have h7 : evalProg 1 (.constVal (.nat 1)) (.pair (.word x) (.list [])) = some (.nat 1) := by
      simp [evalProg]
    have h8 := evalProg_mkPair h6 h7 (fuel := 2 * G.stepBound.k + 9) (by rw [Nat.max_eq_left (by omega)])
    have h9 : evalProg 1 (.prim .natAdd) (.pair (.nat (2 ^ G.stepBound.eval x.length)) (.nat 1)) =
        some (.nat B) := by simp [evalProg, evalPrim, B]
    exact evalProg_comp h8 h9 (by rw [Nat.max_eq_left (by omega)]; omega)
  have hexp_bound : G.stepBound.eval x.length + 10 ≤ totalB.eval x.length ∧
      G.stepTime.eval (G.stepBound.eval x.length + 2) + 10 ≤ totalB.eval x.length ∧
      2 * G.stepBound.k + 30 ≤ totalB.eval x.length := by
    have ha := PolyBound.le_add (PolyBound.add G.stepBound compB)
      (PolyBound.const (2 * G.stepBound.k + 30)) x.length
    have hb := PolyBound.le_add G.stepBound compB x.length
    have hc := PolyBound.le_comp G.stepTime (PolyBound.add G.stepBound (PolyBound.const 2)) x.length
    have hd := PolyBound.le_add G.stepBound (PolyBound.const 2) x.length
    have he := G.stepTime.eval_mono hd
    change (PolyBound.add G.stepBound compB).eval x.length + (PolyBound.const (2 * G.stepBound.k + 30)).eval x.length ≤
      totalB.eval x.length at ha
    change G.stepTime.eval ((PolyBound.add G.stepBound (PolyBound.const 2)).eval x.length) ≤ compB.eval x.length at hc
    simp only [PolyBound.eval_const] at ha hd he
    refine ⟨by omega, by omega, by omega⟩
  have hfuel_big : B + Mstep + (2 * G.stepBound.k + 20) + 20 ≤ 2 ^ totalB.eval x.length := by
    have h1 : 2 ^ (G.stepBound.eval x.length + 10) ≤ 2 ^ totalB.eval x.length :=
      Nat.pow_le_pow_right (by omega) hexp_bound.1
    have h2 : 2 ^ (G.stepTime.eval (G.stepBound.eval x.length + 2) + 10) ≤ 2 ^ totalB.eval x.length :=
      Nat.pow_le_pow_right (by omega) hexp_bound.2.1
    have h3 : 2 ^ (2 * G.stepBound.k + 30) ≤ 2 ^ totalB.eval x.length :=
      Nat.pow_le_pow_right (by omega) hexp_bound.2.2
    have h1m : 2 ^ (G.stepBound.eval x.length + 10) = 1024 * 2 ^ G.stepBound.eval x.length := by
      rw [Nat.pow_add]; norm_num; ring
    have h2m : 2 ^ (G.stepTime.eval (G.stepBound.eval x.length + 2) + 10) = 1024 * Mstep := by
      simp only [Mstep, Nat.pow_add]; norm_num; ring
    have h3m : 2 ^ (2 * G.stepBound.k + 30) = 1024 * 2 ^ (2 * G.stepBound.k + 20) := by
      rw [show 2 * G.stepBound.k + 30 = (2 * G.stepBound.k + 20) + 10 by omega, Nat.pow_add]
      norm_num; ring
    have h3b : 2 * G.stepBound.k + 20 ≤ 2 ^ (2 * G.stepBound.k + 20) := nat_le_two_pow _
    have hpos1 : 1 ≤ 2 ^ G.stepBound.eval x.length := Nat.one_le_two_pow
    have hpos2 : 1 ≤ Mstep := Nat.one_le_two_pow
    omega
  have hlookup : evalProg 3 (.comp (.prim .historyLookup) (.prim .snd))
      (.pair (.word x) (encHistory (advTrace G.game B).history)) = some (.bool (diagLang G x)) := by
    have hlu := lookupHistoryVal_encHistory x (advTrace G.game B).history
    simp only [evalProg, evalPrim, evalPrimPure, encHistory, hlu, Option.bind_some, diagLang]
    cases (advTrace G.game B).history.find? (fun p => decide (p.1 = x)) <;> rfl
  have h0hist : encHistory (advTrace G.game 0).history = .list [] := rfl
  have hB_ge0 : 0 ≤ B := Nat.zero_le _
  have hM_ge0 : 0 ≤ Mstep := Nat.zero_le _
  apply evalProg_comp (w := .pair (.word x) (.list []))
    (f₁ := 2) (f₂ := B + Mstep + (2 * G.stepBound.k + 20) + 18)
  · simp [evalProg]
  · apply evalProg_comp (w := .pair (.word x) (encHistory (advTrace G.game B).history))
      (f₁ := B + Mstep + (2 * G.stepBound.k + 20) + 15) (f₂ := 3)
    · have hF : B + Mstep + (2 * G.stepBound.k + 20) + 15 =
          (B + Mstep + (2 * G.stepBound.k + 20) + 14) + 1 := rfl
      rw [hF, evalProg, Option.bind_eq_some_iff]
      refine ⟨.nat B, evalProg_mono (by omega) hcount, ?_⟩
      rw [← h0hist]
      have hres := hfwd B 0 (B + Mstep + (2 * G.stepBound.k + 20) + 14) (by omega) (by omega)
      simpa only [Nat.zero_add] using hres
    · exact hlookup
    · have h3le : 3 ≤ B + Mstep + (2 * G.stepBound.k + 20) + 15 :=
        le_trans (by omega : 3 ≤ 15) (Nat.le_add_left 15 _)
      rw [Nat.max_eq_left h3le]; omega
  · have h2le : 2 ≤ B + Mstep + (2 * G.stepBound.k + 20) + 18 :=
      le_trans (by omega : 2 ≤ 18) (Nat.le_add_left 18 _)
    rw [Nat.max_eq_right h2le]; omega

/-- **Measure Axiom Non-Triviality (`bvmrss00_exp_not_bet_measure_zero`):**
`EXP` does NOT have `p₂`-betting-game measure zero: every `P2BettingGame` loses against the
explicitly constructed adaptive-adversary diagonal language `diagLang G ∈ InEXP`. -/
theorem bvmrss00_exp_not_bet_measure_zero : ¬ HasBetMeasureZero InEXP := by
  rintro ⟨G, hG⟩
  exact (diagLang_not_succeeds G).2 (hG (diagLang G) (diagLang_inEXP G))

/-- Classical Lutz `p₂`-measure non-triviality: `EXP` does NOT have Lutz `p₂`-measure zero. -/
theorem bvmrss00_exp_not_lutz_measure_zero : ¬ HasLutzMeasureZero InEXP :=
  fun h => bvmrss00_exp_not_bet_measure_zero (bvmrss00_monotone_embeds_nonmonotone InEXP h)

end PNP.BvMRSS00
