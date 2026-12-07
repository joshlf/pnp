/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ko (1988) Alternating Oracle Circuit Core & Concrete Relativized `PH`

This module lays the complexity-theoretic and circuit-compilation foundation for formalizing
Ker-I Ko, *"Relativized polynomial time hierarchies having exactly `k` levels"*
(STOC 1988, pp. 245–253, `doi:10.1145/62212.62235`):

1. **Prefix-free word codecs & polynomial clocks (Sections 1–2):**
   Binary words (`Word := List Bool`), exact prefix-free pairing `pairWord` / `unpairWord`,
   fixed-width `natToBits` / `bitsToNat` bijections, and polynomial clocks `PolyBound` closed
   under addition, multiplication, composition, and exponential domination (`exists_exp_gt_poly`).
2. **Concrete clocked oracle programs & relativized `PH` / `PSPACE` (Sections 3–5):**
   An explicit countable inductive language `WordProg` with fuel- and query-length-bounded
   evaluation `evalProgFuel`, exact monotonicity in fuel and query length, and a `clamped`
   combinator supporting compositional simulation without well-clockedness side conditions.
   Over `WordProg`, we define concrete relativized `P^A`, `Σ_k^{P,A}`, `Π_k^{P,A}`, `PH^A`,
   and `PSPACE^A` (via alternating bit-quantifiers / poly-space DFS `evalAltBits`), together
   with a universal `PSPACE^A` language `univPSPACE` whose queries strictly respect `|w| ≤ |q|`.
   We prove exact complement duality, hierarchy monotonicity, `PH^A ⊆ PSPACE^A`,
   **upward collapse** (`k ≥ 1 → Σ_k^{P,A} = Π_k^{P,A} → ∀ j ≥ k, Σ_j^{P,A} = Σ_k^{P,A} ∧ PH^A = Σ_k^{P,A}`),
   and the exact-depth predicate `HasExactPHDepth`.
3. **Furst–Saxe–Sipser / Yao / Håstad / Ko circuit-to-oracle correspondence (Section 6):**
   Every `evalProgFuel` call compiles into an adaptive `OracleDT` of depth `≤ fuel` and query
   length `≤ maxLen`; every depth-`t` decision tree compiles into both a `t`-DNF and a `t`-CNF;
   and every `Π_k^{P,A}` (`k ≥ 1`) computation compiles into an exact depth-`(k + 1)` alternating
   `AND/OR` circuit `AltCircuit Word (k - 1) false` of bottom width `≤ t` and leaf count `≤ 2^{(k-1)t}`.
4. **Ko's `f_k` alternating-tree test function & disjoint coding addresses (Section 7):**
   Defines injective, mutually disjoint diagonalization addresses `diagAddr` (width schedule
   `2^1 n, 2^2 n, ..., 2^k n`) and `PSPACE` coding addresses `codeAddr` (width schedule
   `3 u, 6 u, ..., 3 * 2^k u`, strictly longer than `u`), defines `koDiagLang k A`, and proves
   unconditionally that `koDiagLang k A ∈ Σ_k^{P,A}` and its complement lies in `Π_k^{P,A}`.
-/

set_option autoImplicit false

namespace PNP.Ko88

/-! ## Section 1: Binary Words, Prefix-Free Pairing, & Fixed-Width Bit Codecs -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle assigns a Boolean answer to every binary word. -/
abbrev Oracle := Word → Bool

/-- Prefix-free pairing of two binary words: unary length of `x`, a `false` delimiter,
followed by `x` and `y`. -/
def pairWord (x y : Word) : Word :=
  List.replicate x.length true ++ [false] ++ x ++ y

/-- Counts the number of leading `true` bits in a word. -/
def countLeadingTrue : Word → Nat
  | true :: rest => countLeadingTrue rest + 1
  | _ => 0

/-- Exact inverse of `pairWord`. -/
def unpairWord (w : Word) : Word × Word :=
  let n := countLeadingTrue w
  let rest := w.drop (n + 1)
  (rest.take n, rest.drop n)

/-- Leading-`true` count of `List.replicate n true ++ false :: rest` is exactly `n`. -/
theorem countLeadingTrue_replicate_false (n : Nat) (rest : Word) :
    countLeadingTrue (List.replicate n true ++ false :: rest) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, countLeadingTrue, ih]

/-- Length of `pairWord x y` is `2 * |x| + |y| + 1`. -/
theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp only [pairWord, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- `unpairWord` is an exact left inverse of `pairWord`. -/
theorem unpairWord_pairWord (x y : Word) : unpairWord (pairWord x y) = (x, y) := by
  have h1 : pairWord x y = List.replicate x.length true ++ false :: (x ++ y) := by
    simp [pairWord, List.append_assoc]
  unfold unpairWord
  dsimp only
  rw [h1, countLeadingTrue_replicate_false]
  have hdrop : (List.replicate x.length true ++ false :: (x ++ y)).drop (x.length + 1) = x ++ y := by
    have hlen : (List.replicate x.length true ++ [false]).length = x.length + 1 := by simp
    have h2 : List.replicate x.length true ++ false :: (x ++ y) =
        (List.replicate x.length true ++ [false]) ++ (x ++ y) := by
      simp [List.append_assoc]
    rw [h2, ← hlen, List.drop_left]
  rw [hdrop, List.take_left, List.drop_left]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h' := congrArg unpairWord h
  rw [unpairWord_pairWord, unpairWord_pairWord] at h'
  exact Prod.mk.inj h'

/-- First projection of `unpairWord` never exceeds the word's length. -/
theorem unpairWord_fst_length_le (w : Word) : (unpairWord w).1.length ≤ w.length := by
  unfold unpairWord
  simp only [List.length_take, List.length_drop]
  omega

/-- Second projection of `unpairWord` never exceeds the word's length. -/
theorem unpairWord_snd_length_le (w : Word) : (unpairWord w).2.length ≤ w.length := by
  unfold unpairWord
  simp only [List.length_drop]
  omega

/-- Encodes a natural number `n` into a fixed-width `w`-bit word, LSB first. -/
def natToBits : Nat → Nat → Word
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: natToBits w (n / 2)

/-- Decodes an LSB-first binary word into a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits w n` has exact length `w`. -/
@[simp] theorem natToBits_length : ∀ (w n : Nat), (natToBits w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [natToBits, natToBits_length w]

/-- `bitsToNat (natToBits w n)` equals `n % 2 ^ w`. -/
theorem bitsToNat_natToBits : ∀ (w n : Nat), bitsToNat (natToBits w n) = n % 2 ^ w
  | 0, n => by simp [natToBits, bitsToNat, Nat.mod_one]
  | w + 1, n => by
    simp only [natToBits, bitsToNat, bitsToNat_natToBits w]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- `bitsToNat` recovers `n` exactly whenever `n < 2 ^ w`. -/
theorem bitsToNat_natToBits_of_lt {w n : Nat} (h : n < 2 ^ w) :
    bitsToNat (natToBits w n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt h]

/-- `bitsToNat w` is strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt_pow : ∀ (w : Word), bitsToNat w < 2 ^ w.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_pow bs
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- `natToBits w.length (bitsToNat w)` reconstructs `w` verbatim. -/
theorem natToBits_bitsToNat : ∀ (w : Word), natToBits w.length (bitsToNat w) = w
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, bitsToNat, natToBits]
    cases b with
    | false =>
      have hmod : (0 + 2 * bitsToNat bs) % 2 = 0 := by omega
      have hdiv : (0 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, hmod, hdiv]
      exact congrArg (false :: ·) (natToBits_bitsToNat bs)
    | true =>
      have hmod : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
      have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp only [↓reduceIte, hmod, beq_self_eq_true, hdiv]
      exact congrArg (true :: ·) (natToBits_bitsToNat bs)

/-- Canonical minimal-width binary encoding of a natural number (always at least `1` bit). -/
def natToMinBits (n : Nat) : Word :=
  natToBits (Nat.log 2 n + 1) n

/-- `bitsToNat (natToMinBits n) = n` for every natural number `n`. -/
theorem bitsToNat_natToMinBits (n : Nat) : bitsToNat (natToMinBits n) = n := by
  unfold natToMinBits
  apply bitsToNat_natToBits_of_lt
  exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

/-- Complete list of all `2 ^ w` binary words of exact length `w`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | w + 1 => (wordsOfLen w).map (false :: ·) ++ (wordsOfLen w).map (true :: ·)

/-- `wordsOfLen w` has exact length `2 ^ w`. -/
theorem wordsOfLen_length : ∀ (w : Nat), (wordsOfLen w).length = 2 ^ w
  | 0 => rfl
  | w + 1 => by
    simp only [wordsOfLen, List.length_append, List.length_map, wordsOfLen_length w, pow_succ]
    omega

/-- Membership in `wordsOfLen w` holds iff `x.length = w`. -/
theorem mem_wordsOfLen_iff : ∀ (w : Nat) (x : Word), x ∈ wordsOfLen w ↔ x.length = w
  | 0, x => by simp [wordsOfLen]
  | w + 1, x => by
    simp only [wordsOfLen, List.mem_append, List.mem_map, mem_wordsOfLen_iff w]
    cases x with
    | nil => simp
    | cons b bs => cases b <;> simp

/-- Extracts every even-indexed bit from a binary word (`[a, _, b, _, ...] ↦ [a, b, ...]`). -/
def everyOther : Word → Word
  | a :: _ :: rest => a :: everyOther rest
  | l => l

/-- `everyOther` on an appended pair with an even-length prefix distributes over `++`. -/
theorem everyOther_append_even : ∀ (u v : Word),
    u.length % 2 = 0 → everyOther (u ++ v) = everyOther u ++ everyOther v
  | [], v, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, v, h => by
    simp only [List.cons_append, everyOther]
    have h' : rest.length % 2 = 0 := by simp at h; omega
    exact congrArg (a :: ·) (everyOther_append_even rest v h')

/-- `everyOther` halves the length of any even-length word. -/
theorem everyOther_length_two_mul : ∀ (w : Word) (n : Nat),
    w.length = 2 * n → (everyOther w).length = n
  | [], 0, _ => rfl
  | [], n + 1, h => by simp at h
  | [_], _, h => by simp at h; omega
  | _ :: _ :: rest, 0, h => by simp at h
  | _ :: _ :: rest, n + 1, h => by
    simp only [everyOther, List.length_cons]
    have h' : rest.length = 2 * n := by simp at h; omega
    exact congrArg Nat.succ (everyOther_length_two_mul rest n h')

/-- Interleaves a word `w` with `false` dummy bits. -/
def interleaveFalse : Word → Word
  | [] => []
  | b :: bs => b :: false :: interleaveFalse bs

/-- `everyOther (interleaveFalse w) = w`. -/
theorem everyOther_interleaveFalse : ∀ (w : Word), everyOther (interleaveFalse w) = w
  | [] => rfl
  | b :: bs => by simp [interleaveFalse, everyOther, everyOther_interleaveFalse bs]

/-- `interleaveFalse w` has length `2 * w.length`. -/
theorem interleaveFalse_length : ∀ (w : Word), (interleaveFalse w).length = 2 * w.length
  | [] => rfl
  | _ :: bs => by simp [interleaveFalse, interleaveFalse_length bs]; omega

/-! ## Section 2: Polynomial Bounds & Exponential Domination -/

/-- Explicit polynomial clock `n ↦ c * (n + 1)^d + c`. -/
structure PolyBound where
  -- Leading and additive constant `c`.
  c : Nat
  -- Polynomial degree `d`.
  d : Nat
  deriving DecidableEq, Repr

/-- Evaluates a polynomial bound at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.c * (n + 1) ^ p.d + p.c

/-- Every `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.mono (p : PolyBound) {m n : Nat} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  unfold PolyBound.eval
  have hp : (m + 1) ^ p.d ≤ (n + 1) ^ p.d := Nat.pow_le_pow_left (by omega) p.d
  nlinarith

/-- Constant polynomial bound dominating `k`. -/
def PolyBound.const (k : Nat) : PolyBound := ⟨k, 0⟩

/-- Linear polynomial bound `n ↦ (a + b) * (n + 1) + (a + b)` dominating `a * n + b`. -/
def PolyBound.linear (a b : Nat) : PolyBound := ⟨a + b, 1⟩

/-- `PolyBound.linear a b` dominates `a * n + b`. -/
theorem PolyBound.linear_ge (a b n : Nat) : a * n + b ≤ (PolyBound.linear a b).eval n := by
  simp only [PolyBound.linear, PolyBound.eval, pow_one]
  nlinarith

/-- Sum-dominating polynomial bound for `p` and `q`. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.c + q.c, max p.d q.d⟩

/-- `PolyBound.add p q` dominates `p.eval n + q.eval n`. -/
theorem PolyBound.add_ge_sum (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  have h1 : (n + 1) ^ p.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ q.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  nlinarith

/-- Product-dominating polynomial bound for `p` and `q`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨4 * (p.c + 1) * (q.c + 1), p.d + q.d⟩

/-- `PolyBound.mul p q` dominates `p.eval n * q.eval n`. -/
theorem PolyBound.mul_ge_prod (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.mul PolyBound.eval; dsimp only
  have h1 : 1 ≤ (n + 1) ^ p.d := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  have hmul := Nat.mul_le_mul (show p.c * (n + 1) ^ p.d + p.c ≤ 2 * (p.c + 1) * (n + 1) ^ p.d by nlinarith)
    (show q.c * (n + 1) ^ q.d + q.c ≤ 2 * (q.c + 1) * (n + 1) ^ q.d by nlinarith)
  have hring : 2 * (p.c + 1) * (n + 1) ^ p.d * (2 * (q.c + 1) * (n + 1) ^ q.d) =
      4 * (p.c + 1) * (q.c + 1) * ((n + 1) ^ p.d * (n + 1) ^ q.d) := by ring
  omega

/-- Composition-dominating polynomial bound for `p (q n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.c * (2 * q.c + 2) ^ p.d + p.c, q.d * p.d⟩

/-- `PolyBound.comp p q` dominates `p.eval (q.eval n)`. -/
theorem PolyBound.comp_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval; dsimp only
  have hq1 : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow _ _ (by omega)
  have hpow : (q.c * (n + 1) ^ q.d + q.c + 1) ^ p.d ≤ (2 * q.c + 2) ^ p.d * (n + 1) ^ (q.d * p.d) := by
    rw [pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) p.d
  have h1 : 1 ≤ (n + 1) ^ (q.d * p.d) := Nat.one_le_pow _ _ (by omega)
  have hpc : p.c ≤ p.c * (n + 1) ^ (q.d * p.d) := by nlinarith
  have hmul : p.c * (q.c * (n + 1) ^ q.d + q.c + 1) ^ p.d ≤
      p.c * (2 * q.c + 2) ^ p.d * (n + 1) ^ (q.d * p.d) := by simpa [mul_assoc] using Nat.mul_le_mul_left p.c hpow
  calc p.c * (q.c * (n + 1) ^ q.d + q.c + 1) ^ p.d + p.c
      ≤ p.c * (2 * q.c + 2) ^ p.d * (n + 1) ^ (q.d * p.d) + p.c := Nat.add_le_add_right hmul p.c
    _ ≤ (p.c * (2 * q.c + 2) ^ p.d + p.c) * (n + 1) ^ (q.d * p.d) +
          (p.c * (2 * q.c + 2) ^ p.d + p.c) := by rw [add_mul]; omega

/-- Helper: `m < 2 ^ m` for every natural number `m`. -/
theorem lt_two_pow_self (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    omega

/-- For any degree `d`, `(n + 1) ^ d ≤ 2 ^ n` for all sufficiently large `n`. -/
theorem exists_pow_le_two_pow (d : Nat) : ∃ N : Nat, ∀ n ≥ N, (n + 1) ^ d ≤ 2 ^ n := by
  induction d with
  | zero =>
    exact ⟨0, fun n _ => Nat.one_le_pow _ _ (by omega)⟩
  | succ k _ =>
    have hstep : ∀ a m : Nat, 2 * m ≤ a → (a + 1) ^ m * (a - m) ≤ a ^ (m + 1) := by
      intro a m
      induction m with
      | zero => intro _; simp
      | succ j ihj =>
        intro hjm
        have h1 := ihj (by omega)
        have h2 : (a + 1) * (a - (j + 1)) ≤ a * (a - j) := by
          have ha : j + 1 ≤ a := by omega
          zify [ha, (by omega : j ≤ a)]
          nlinarith
        calc (a + 1) ^ (j + 1) * (a - (j + 1))
            = (a + 1) ^ j * ((a + 1) * (a - (j + 1))) := by ring
          _ ≤ (a + 1) ^ j * (a * (a - j)) := Nat.mul_le_mul_left _ h2
          _ = a * ((a + 1) ^ j * (a - j)) := by ring
          _ ≤ a * a ^ (j + 1) := Nat.mul_le_mul_left _ h1
          _ = a ^ (j + 2) := by ring
    have hdouble : ∀ a : Nat, 2 * (k + 1) ≤ a → (a + 1) ^ (k + 1) ≤ 2 * a ^ (k + 1) := by
      intro a ha
      have h1 := hstep a (k + 1) ha
      have h2 : a ≤ 2 * (a - (k + 1)) := by omega
      have h3 : a * (a + 1) ^ (k + 1) ≤ 2 * ((a + 1) ^ (k + 1) * (a - (k + 1))) := by
        calc a * (a + 1) ^ (k + 1)
            ≤ (2 * (a - (k + 1))) * (a + 1) ^ (k + 1) := Nat.mul_le_mul_right _ h2
          _ = 2 * ((a + 1) ^ (k + 1) * (a - (k + 1))) := by ring
      have h4 : a * (a + 1) ^ (k + 1) ≤ a * (2 * a ^ (k + 1)) := by
        calc a * (a + 1) ^ (k + 1)
            ≤ 2 * a ^ (k + 2) := le_trans h3 (Nat.mul_le_mul_left 2 h1)
          _ = a * (2 * a ^ (k + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    let m := 2 * (k + 1) + 2
    let N₀ := 2 * (k + 1) * m
    have hbase : (N₀ + 1) ^ (k + 1) ≤ 2 ^ N₀ := by
      have hlt : N₀ + 1 ≤ 2 ^ (2 * m) := by
        have h2 : m < 2 ^ m := lt_two_pow_self m
        have h3 : 2 * (k + 1) ≤ 2 ^ m := le_trans (by dsimp only [m]; omega) (le_of_lt h2)
        have h4 : N₀ + 1 ≤ 2 ^ m * 2 ^ m := by
          dsimp only [N₀]
          have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
          nlinarith
        rwa [← pow_add, ← two_mul] at h4
      calc (N₀ + 1) ^ (k + 1)
          ≤ (2 ^ (2 * m)) ^ (k + 1) := Nat.pow_le_pow_left hlt (k + 1)
        _ = 2 ^ (2 * m * (k + 1)) := by rw [← pow_mul]
        _ = 2 ^ N₀ := by congr 1; dsimp only [N₀]; ring
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction t with
    | zero => simpa using hbase
    | succ t iht =>
      have hge : 2 * (k + 1) ≤ N₀ + t + 1 := by
        have hN₀_ge : 2 * (k + 1) ≤ N₀ := by
          dsimp only [N₀, m]
          nlinarith
        omega
      have hd := hdouble (N₀ + t + 1) hge
      calc (N₀ + (t + 1) + 1) ^ (k + 1)
          = (N₀ + t + 1 + 1) ^ (k + 1) := by ring_nf
        _ ≤ 2 * (N₀ + t + 1) ^ (k + 1) := hd
        _ ≤ 2 * 2 ^ (N₀ + t) := Nat.mul_le_mul_left 2 iht
        _ = 2 ^ (N₀ + (t + 1)) := by rw [← Nat.add_assoc, pow_succ']

/-- For any polynomial bound `p`, `2 ^ n` strictly dominates `p.eval n` for all large `n`. -/
theorem exists_exp_gt_poly (p : PolyBound) : ∃ N₀ : Nat, ∀ n ≥ N₀, p.eval n < 2 ^ n := by
  obtain ⟨N₁, hN₁⟩ := exists_pow_le_two_pow (p.d + 1)
  refine ⟨max N₁ (2 * p.c + 2), fun n hn => ?_⟩
  have h1 : n ≥ N₁ := le_trans (le_max_left _ _) hn
  have h2 : n ≥ 2 * p.c + 2 := le_trans (le_max_right _ _) hn
  have hpow := hN₁ n h1
  unfold PolyBound.eval
  have hge1 : 1 ≤ (n + 1) ^ p.d := Nat.one_le_pow _ _ (by omega)
  have hstep : p.c * (n + 1) ^ p.d + p.c < (n + 1) * (n + 1) ^ p.d := by nlinarith
  have heq : (n + 1) * (n + 1) ^ p.d = (n + 1) ^ (p.d + 1) := by rw [pow_succ']
  omega

/-! ## Section 3: Concrete Countable Clocked Oracle Programs (`WordProg`) -/

/-- Concrete syntactic language of deterministic polynomial-time word/oracle programs.
Evaluated on an argument tuple `env : List Word` with explicit step fuel and oracle query
length cap. The `clamped` and `polyUnary` combinators make polynomial-clocked sub-programs
compositional without altering behavior under larger outer budgets. -/
inductive WordProg where
  -- Constant binary word.
  | const (w : Word)
  -- `i`-th input word in `env` (default `[]` if out of bounds).
  | arg (i : Nat)
  -- Prefix-free pairing `pairWord p₁ p₂`.
  | pair (p₁ p₂ : WordProg)
  -- First projection `(unpairWord p).1`.
  | fst (p : WordProg)
  -- Second projection `(unpairWord p).2`.
  | snd (p : WordProg)
  -- Word concatenation `p₁ ++ p₂`.
  | append (p₁ p₂ : WordProg)
  -- Prefix `p.take |n|`.
  | takeLen (n p : WordProg)
  -- Suffix `p.drop |n|`.
  | dropLen (n p : WordProg)
  -- Unary length word `List.replicate (k * |p|) true`.
  | repUnary (k : Nat) (p : WordProg)
  -- Unary polynomial length word `List.replicate (b.eval |p|) true`.
  | polyUnary (b : PolyBound) (p : WordProg)
  -- Extracts every even-indexed bit via `everyOther`.
  | everyOther (p : WordProg)
  -- Word equality test: `[true]` if equal, else `[]`.
  | eqWord (p₁ p₂ : WordProg)
  -- Tests whether all bits of `p` are `true`: `[true]` if so, else `[]`.
  | isAllTrue (p : WordProg)
  -- Boolean negation (`[] ↦ [true]`, nonempty ↦ `[]`).
  | notB (p : WordProg)
  -- Conditional branch (`cond` nonempty → `t`, empty → `e`).
  | ite (cond t e : WordProg)
  -- Oracle query: returns `[true]` if `A addr = true` else `[]`, failing (`none`) if
  -- `|addr| > maxLen`.
  | query (addr : WordProg)
  -- Evaluates `body` in a fresh argument tuple computed by `args`.
  | mapArgs (args : List WordProg) (body : WordProg)
  -- Runs `body` under an exact local fuel and query-length cap `|cap|`, coercing
  -- inner exhaustion to `some []` so outer budget increases never alter semantics.
  | clamped (cap body : WordProg)
  -- Bounded adaptive loop: runs `|bound|` iterations updating accumulator `acc` from `init`
  -- via `step` on `acc :: env`.
  | iter (bound init step : WordProg)

/-- Helper for evaluating a list of programs under `evalProgFuel`. -/
def evalProgList (evalOne : WordProg → Option Word) : List WordProg → Option (List Word)
  | [] => some []
  | p :: ps =>
    match evalOne p, evalProgList evalOne ps with
    | some w, some ws => some (w :: ws)
    | _, _ => none

/-- `evalProgList` distributes over list concatenation `++`. -/
theorem evalProgList_append (f : WordProg → Option Word) :
    ∀ {l₁ l₂ : List WordProg} {r₁ r₂ : List Word},
      evalProgList f l₁ = some r₁ → evalProgList f l₂ = some r₂ →
      evalProgList f (l₁ ++ l₂) = some (r₁ ++ r₂)
  | [], _, _, _, h1, h2 => by
    simp only [evalProgList, Option.some.injEq] at h1
    subst h1; simpa using h2
  | a :: as, l₂, _, r₂, h1, h2 => by
    simp only [List.cons_append, evalProgList] at h1 ⊢
    cases ha : f a with
    | none => rw [ha] at h1; cases h1
    | some wa =>
      rw [ha] at h1
      cases has : evalProgList f as with
      | none => rw [has] at h1; cases h1
      | some was =>
        rw [has] at h1
        cases h1
        rw [evalProgList_append f has h2]
        rfl

/-- Fuel- and query-length-bounded operational semantics of `WordProg`.
Every recursive call strictly decreases `fuel`, guaranteeing structural termination,
monotonicity in `(fuel, maxLen)`, and a hard upper bound of `≤ fuel` oracle queries of
length `≤ maxLen`. -/
def evalProgFuel (A : Oracle) (maxLen : Nat) : Nat → WordProg → List Word → Option Word
  | 0, _, _ => none
  | fuel + 1, p, env =>
    match p with
    | .const w => some w
    | .arg i => some (env.getD i [])
    | .pair p₁ p₂ =>
      match evalProgFuel A maxLen fuel p₁ env, evalProgFuel A maxLen fuel p₂ env with
      | some w₁, some w₂ => some (pairWord w₁ w₂)
      | _, _ => none
    | .fst p₁ => (evalProgFuel A maxLen fuel p₁ env).map (fun w => (unpairWord w).1)
    | .snd p₁ => (evalProgFuel A maxLen fuel p₁ env).map (fun w => (unpairWord w).2)
    | .append p₁ p₂ =>
      match evalProgFuel A maxLen fuel p₁ env, evalProgFuel A maxLen fuel p₂ env with
      | some w₁, some w₂ => some (w₁ ++ w₂)
      | _, _ => none
    | .takeLen pn p₁ =>
      match evalProgFuel A maxLen fuel pn env, evalProgFuel A maxLen fuel p₁ env with
      | some wn, some w₁ => some (w₁.take wn.length)
      | _, _ => none
    | .dropLen pn p₁ =>
      match evalProgFuel A maxLen fuel pn env, evalProgFuel A maxLen fuel p₁ env with
      | some wn, some w₁ => some (w₁.drop wn.length)
      | _, _ => none
    | .repUnary k p₁ =>
      (evalProgFuel A maxLen fuel p₁ env).map (fun w => List.replicate (k * w.length) true)
    | .polyUnary b p₁ =>
      (evalProgFuel A maxLen fuel p₁ env).map (fun w => List.replicate (b.eval w.length) true)
    | .everyOther p₁ =>
      (evalProgFuel A maxLen fuel p₁ env).map everyOther
    | .eqWord p₁ p₂ =>
      match evalProgFuel A maxLen fuel p₁ env, evalProgFuel A maxLen fuel p₂ env with
      | some w₁, some w₂ => some (if w₁ == w₂ then [true] else [])
      | _, _ => none
    | .isAllTrue p₁ =>
      (evalProgFuel A maxLen fuel p₁ env).map (fun w => if w.all (· == true) then [true] else [])
    | .notB p₁ =>
      (evalProgFuel A maxLen fuel p₁ env).map (fun w => if w.isEmpty then [true] else [])
    | .ite pc pt pe =>
      match evalProgFuel A maxLen fuel pc env with
      | none => none
      | some [] => evalProgFuel A maxLen fuel pe env
      | some (_ :: _) => evalProgFuel A maxLen fuel pt env
    | .query pa =>
      match evalProgFuel A maxLen fuel pa env with
      | none => none
      | some addr =>
        if addr.length ≤ maxLen then some (if A addr then [true] else [])
        else none
    | .mapArgs args body =>
      match evalProgList (fun q => evalProgFuel A maxLen fuel q env) args with
      | none => none
      | some env' => evalProgFuel A maxLen fuel body env'
    | .clamped pcap body =>
      match evalProgFuel A maxLen fuel pcap env with
      | none => none
      | some wcap =>
        let cap := wcap.length
        if cap ≤ fuel ∧ cap ≤ maxLen then
          match evalProgFuel A cap cap body env with
          | some (_ :: _) => some [true]
          | _ => some []
        else none
    | .iter pbound pinit pstep =>
      match evalProgFuel A maxLen fuel pbound env, evalProgFuel A maxLen fuel pinit env with
      | some wb, some w0 =>
        let rec loop : Nat → Nat → Word → Option Word
          | 0, _, acc => some acc
          | _ + 1, 0, _ => none
          | rem + 1, f + 1, acc =>
            match evalProgFuel A maxLen f pstep (acc :: env) with
            | none => none
            | some acc' => loop rem f acc'
        loop wb.length fuel w0
      | _, _ => none

/-- Boolean acceptance view of `evalProgFuel`: nonempty output means `true`, empty or
exhausted (`none`) means `false`. -/
def evalProgBool (A : Oracle) (maxLen fuel : Nat) (p : WordProg) (env : List Word) : Bool :=
  match evalProgFuel A maxLen fuel p env with
  | some (_ :: _) => true
  | _ => false

/-- `evalProgList` agrees whenever element evaluators agree. -/
theorem evalProgList_congr {f g : WordProg → Option Word} (hfg : ∀ p, f p = g p) :
    ∀ (ps : List WordProg), evalProgList f ps = evalProgList g ps
  | [] => rfl
  | p :: ps => by simp [evalProgList, hfg p, evalProgList_congr hfg ps]

/-- `evalProgFuel` depends only on oracle answers on words of length `≤ maxLen`. -/
theorem evalProgFuel_oracle_congr {A B : Oracle} :
    ∀ {maxLen : Nat},
      (∀ w : Word, w.length ≤ maxLen → A w = B w) →
      ∀ (fuel : Nat) (p : WordProg) (env : List Word),
        evalProgFuel A maxLen fuel p env = evalProgFuel B maxLen fuel p env := by
  intro maxLen hAB fuel
  induction fuel using Nat.strong_induction_on generalizing maxLen with
  | _ fuel ih =>
    intro p env
    cases fuel with
    | zero => simp [evalProgFuel]
    | succ f =>
      have ihf := fun q e => ih f (Nat.lt_succ_self f) hAB q e
      cases p with
      | const _ | arg _ => simp [evalProgFuel]
      | fst p₁ | snd p₁ | repUnary _ p₁ | polyUnary _ p₁ | everyOther p₁ | isAllTrue p₁ | notB p₁ =>
        simp only [evalProgFuel, ihf p₁ env]
      | pair p₁ p₂ | append p₁ p₂ | takeLen p₁ p₂ | dropLen p₁ p₂ | eqWord p₁ p₂ =>
        simp only [evalProgFuel, ihf p₁ env, ihf p₂ env]
      | ite pc pt pe =>
        simp only [evalProgFuel, ihf pc env]
        cases evalProgFuel B maxLen f pc env with
        | none => rfl
        | some w => cases w <;> simp [ihf]
      | query pa =>
        simp only [evalProgFuel, ihf pa env]
        cases evalProgFuel B maxLen f pa env with
        | none => rfl
        | some addr =>
          dsimp only
          by_cases hlen : addr.length ≤ maxLen
          · simp [hlen, hAB addr hlen]
          · simp [hlen]
      | mapArgs args body =>
        simp only [evalProgFuel, evalProgList_congr (fun q => ihf q env) args]
        cases evalProgList (fun q => evalProgFuel B maxLen f q env) args with
        | none => rfl
        | some env' => exact ihf body env'
      | clamped pcap body =>
        simp only [evalProgFuel, ihf pcap env]
        cases evalProgFuel B maxLen f pcap env with
        | none => rfl
        | some wcap =>
          dsimp only
          by_cases hcap : wcap.length ≤ f ∧ wcap.length ≤ maxLen
          · have hAB' : ∀ w : Word, w.length ≤ wcap.length → A w = B w :=
              fun w hw => hAB w (le_trans hw hcap.2)
            simp only [hcap, and_self, ↓reduceIte,
              ih wcap.length (by omega) hAB' body env]
          · simp [hcap]
      | iter pbound pinit pstep =>
        simp only [evalProgFuel, ihf pbound env, ihf pinit env]
        cases evalProgFuel B maxLen f pbound env with
        | none => rfl
        | some wb =>
          cases evalProgFuel B maxLen f pinit env with
          | none => rfl
          | some w0 =>
            suffices ∀ rem g acc, g ≤ f →
                evalProgFuel.loop A maxLen env pstep rem g acc =
                  evalProgFuel.loop B maxLen env pstep rem g acc from
              this wb.length f w0 (le_refl _)
            intro rem
            induction rem with
            | zero => intro g acc _; simp [evalProgFuel.loop]
            | succ rem ihrem =>
              intro g acc hg
              cases g with
              | zero => simp [evalProgFuel.loop]
              | succ g' =>
                simp only [evalProgFuel.loop, ih g' (by omega) hAB pstep (acc :: env)]
                cases evalProgFuel B maxLen g' pstep (acc :: env) with
                | none => rfl
                | some acc' => exact ihrem g' acc' (by omega)

/-- `evalProgBool` depends only on oracle answers on words of length `≤ maxLen`. -/
theorem evalProgBool_oracle_congr {A B : Oracle} {maxLen : Nat}
    (hAB : ∀ w : Word, w.length ≤ maxLen → A w = B w)
    (fuel : Nat) (p : WordProg) (env : List Word) :
    evalProgBool A maxLen fuel p env = evalProgBool B maxLen fuel p env := by
  unfold evalProgBool
  rw [evalProgFuel_oracle_congr hAB]

/-! ### Explicit Countability of `WordProg` & `OracleMachine` -/

/-- Encodes a `Word` into `Nat` via Cantor pairing of length and bit-value. -/
def encodeWord (w : Word) : Nat :=
  Nat.pair w.length (bitsToNat w)

/-- Decodes a `Nat` back to a `Word`. -/
def decodeWord (n : Nat) : Word :=
  let (len, val) := Nat.unpair n
  natToBits len val

/-- `decodeWord` is a left inverse of `encodeWord`. -/
theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  simp [decodeWord, encodeWord, Nat.unpair_pair, natToBits_bitsToNat]

/-- Encodes a `PolyBound` into `Nat`. -/
def encodePolyBound (b : PolyBound) : Nat := Nat.pair b.c b.d

/-- Decodes a `Nat` into a `PolyBound`. -/
def decodePolyBound (n : Nat) : PolyBound := ⟨(Nat.unpair n).1, (Nat.unpair n).2⟩

/-- `decodePolyBound` is a left inverse of `encodePolyBound`. -/
theorem decodePolyBound_encodePolyBound (b : PolyBound) :
    decodePolyBound (encodePolyBound b) = b := by
  simp [decodePolyBound, encodePolyBound, Nat.unpair_pair]

/-- Encodes a `WordProg` into `Nat`. -/
def encodeWordProg : WordProg → Nat
  | .const w => Nat.pair 0 (encodeWord w)
  | .arg i => Nat.pair 1 i
  | .pair p₁ p₂ => Nat.pair 2 (Nat.pair (encodeWordProg p₁) (encodeWordProg p₂))
  | .fst p => Nat.pair 3 (encodeWordProg p)
  | .snd p => Nat.pair 4 (encodeWordProg p)
  | .append p₁ p₂ => Nat.pair 5 (Nat.pair (encodeWordProg p₁) (encodeWordProg p₂))
  | .takeLen p₁ p₂ => Nat.pair 6 (Nat.pair (encodeWordProg p₁) (encodeWordProg p₂))
  | .dropLen p₁ p₂ => Nat.pair 7 (Nat.pair (encodeWordProg p₁) (encodeWordProg p₂))
  | .repUnary k p => Nat.pair 8 (Nat.pair k (encodeWordProg p))
  | .polyUnary b p => Nat.pair 9 (Nat.pair (encodePolyBound b) (encodeWordProg p))
  | .everyOther p => Nat.pair 10 (encodeWordProg p)
  | .eqWord p₁ p₂ => Nat.pair 11 (Nat.pair (encodeWordProg p₁) (encodeWordProg p₂))
  | .isAllTrue p => Nat.pair 12 (encodeWordProg p)
  | .notB p => Nat.pair 13 (encodeWordProg p)
  | .ite p₁ p₂ p₃ =>
    Nat.pair 14 (Nat.pair (encodeWordProg p₁) (Nat.pair (encodeWordProg p₂) (encodeWordProg p₃)))
  | .query p => Nat.pair 15 (encodeWordProg p)
  | .mapArgs args body => Nat.pair 16 (Nat.pair (encodeWordProgList args) (encodeWordProg body))
  | .clamped p₁ p₂ => Nat.pair 17 (Nat.pair (encodeWordProg p₁) (encodeWordProg p₂))
  | .iter p₁ p₂ p₃ =>
    Nat.pair 18 (Nat.pair (encodeWordProg p₁) (Nat.pair (encodeWordProg p₂) (encodeWordProg p₃)))
where
  -- Encodes a list of `WordProg`s into `Nat`.
  encodeWordProgList : List WordProg → Nat
    | [] => 0
    | p :: ps => Nat.pair (encodeWordProg p) (encodeWordProgList ps) + 1

/-- `encodeWordProg` is injective. -/
theorem encodeWordProg_injective : Function.Injective encodeWordProg := by
  have hrec : ∀ n : Nat,
      (∀ p₁ p₂, encodeWordProg p₁ = n → encodeWordProg p₂ = n → p₁ = p₂) ∧
      (∀ l₁ l₂, encodeWordProg.encodeWordProgList l₁ = n →
        encodeWordProg.encodeWordProgList l₂ = n → l₁ = l₂) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hpair_lt : ∀ tag x, tag ≥ 1 → x < Nat.pair tag x := by
        intro tag x htag
        unfold Nat.pair
        split_ifs <;> nlinarith
      have hpair_le_l : ∀ a b, a ≤ Nat.pair a b := Nat.left_le_pair
      have hpair_le_r : ∀ a b, b ≤ Nat.pair a b := Nat.right_le_pair
      constructor
      · intro p₁ p₂ h₁ h₂
        have heq := h₁.trans h₂.symm
        have htag := congrArg (fun m => (Nat.unpair m).1) heq
        have hpay := congrArg (fun m => (Nat.unpair m).2) heq
        have ha_all : ∀ tag x, tag ≥ 1 → Nat.pair tag x = n → x < n :=
          fun tag x ht h => h ▸ hpair_lt tag x ht
        have hbin : ∀ {tag : Nat} {a₁ b₁ a₂ b₂ : WordProg}, tag ≥ 1 →
            Nat.pair tag (Nat.pair (encodeWordProg a₁) (encodeWordProg b₁)) = n →
            Nat.pair (encodeWordProg a₁) (encodeWordProg b₁) =
              Nat.pair (encodeWordProg a₂) (encodeWordProg b₂) → a₁ = a₂ ∧ b₁ = b₂ := by
          intro tag a₁ b₁ a₂ b₂ ht hn hp
          have h1 := congrArg (fun m => (Nat.unpair m).1) hp
          have h2 := congrArg (fun m => (Nat.unpair m).2) hp
          simp only [Nat.unpair_pair] at h1 h2
          have ha := ha_all tag _ ht hn
          exact ⟨(ih _ (lt_of_le_of_lt (hpair_le_l _ _) ha)).1 _ _ rfl h1.symm,
            (ih _ (lt_of_le_of_lt (hpair_le_r _ _) ha)).1 _ _ rfl h2.symm⟩
        have htri : ∀ {tag : Nat} {a₁ b₁ c₁ a₂ b₂ c₂ : WordProg}, tag ≥ 1 →
            Nat.pair tag (Nat.pair (encodeWordProg a₁)
              (Nat.pair (encodeWordProg b₁) (encodeWordProg c₁))) = n →
            Nat.pair (encodeWordProg a₁) (Nat.pair (encodeWordProg b₁) (encodeWordProg c₁)) =
              Nat.pair (encodeWordProg a₂) (Nat.pair (encodeWordProg b₂) (encodeWordProg c₂)) →
            a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
          intro tag a₁ b₁ c₁ a₂ b₂ c₂ ht hn hp
          have h1 := congrArg (fun m => (Nat.unpair m).1) hp
          have h23 := congrArg (fun m => (Nat.unpair m).2) hp
          simp only [Nat.unpair_pair] at h1 h23
          have h2 := congrArg (fun m => (Nat.unpair m).1) h23
          have h3 := congrArg (fun m => (Nat.unpair m).2) h23
          simp only [Nat.unpair_pair] at h2 h3
          have ha := ha_all tag _ ht hn
          have hr := lt_of_le_of_lt (hpair_le_r _ _) ha
          exact ⟨(ih _ (lt_of_le_of_lt (hpair_le_l _ _) ha)).1 _ _ rfl h1.symm,
            (ih _ (lt_of_le_of_lt (hpair_le_l _ _) hr)).1 _ _ rfl h2.symm,
            (ih _ (lt_of_le_of_lt (hpair_le_r _ _) hr)).1 _ _ rfl h3.symm⟩
        cases p₁ <;> cases p₂ <;>
          simp only [encodeWordProg, Nat.unpair_pair] at htag hpay h₁ <;>
          try omega
        · congr 1; simpa [decodeWord_encodeWord] using congrArg decodeWord hpay
        · exact congrArg WordProg.arg hpay
        · rcases hbin (by omega) h₁ hpay with ⟨rfl, rfl⟩; rfl
        · rw [(ih _ (ha_all 3 _ (by omega) h₁)).1 _ _ rfl hpay.symm]
        · rw [(ih _ (ha_all 4 _ (by omega) h₁)).1 _ _ rfl hpay.symm]
        · rcases hbin (by omega) h₁ hpay with ⟨rfl, rfl⟩; rfl
        · rcases hbin (by omega) h₁ hpay with ⟨rfl, rfl⟩; rfl
        · rcases hbin (by omega) h₁ hpay with ⟨rfl, rfl⟩; rfl
        · have h1 := congrArg (fun m => (Nat.unpair m).1) hpay
          have h2 := congrArg (fun m => (Nat.unpair m).2) hpay
          simp only [Nat.unpair_pair] at h1 h2
          rw [h1, (ih _ (lt_of_le_of_lt (hpair_le_r _ _) (ha_all 8 _ (by omega) h₁))).1 _ _ rfl h2.symm]
        · have h1 := congrArg (fun m => (Nat.unpair m).1) hpay
          have h2 := congrArg (fun m => (Nat.unpair m).2) hpay
          simp only [Nat.unpair_pair] at h1 h2
          have hb := congrArg decodePolyBound h1; simp only [decodePolyBound_encodePolyBound] at hb
          rw [hb, (ih _ (lt_of_le_of_lt (hpair_le_r _ _) (ha_all 9 _ (by omega) h₁))).1 _ _ rfl h2.symm]
        · rw [(ih _ (ha_all 10 _ (by omega) h₁)).1 _ _ rfl hpay.symm]
        · rcases hbin (by omega) h₁ hpay with ⟨rfl, rfl⟩; rfl
        · rw [(ih _ (ha_all 12 _ (by omega) h₁)).1 _ _ rfl hpay.symm]
        · rw [(ih _ (ha_all 13 _ (by omega) h₁)).1 _ _ rfl hpay.symm]
        · rcases htri (by omega) h₁ hpay with ⟨rfl, rfl, rfl⟩; rfl
        · rw [(ih _ (ha_all 15 _ (by omega) h₁)).1 _ _ rfl hpay.symm]
        · have h1 := congrArg (fun m => (Nat.unpair m).1) hpay
          have h2 := congrArg (fun m => (Nat.unpair m).2) hpay
          simp only [Nat.unpair_pair] at h1 h2
          have ha := ha_all 16 _ (by omega) h₁
          rw [(ih _ (lt_of_le_of_lt (hpair_le_l _ _) ha)).2 _ _ rfl h1.symm,
              (ih _ (lt_of_le_of_lt (hpair_le_r _ _) ha)).1 _ _ rfl h2.symm]
        · rcases hbin (by omega) h₁ hpay with ⟨rfl, rfl⟩; rfl
        · rcases htri (by omega) h₁ hpay with ⟨rfl, rfl, rfl⟩; rfl
      · intro l₁ l₂ h₁ h₂
        have heq := h₁.trans h₂.symm
        cases l₁ with
        | nil =>
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp [encodeWordProg.encodeWordProgList] at heq
        | cons a as =>
          cases l₂ with
          | nil => simp [encodeWordProg.encodeWordProgList] at heq
          | cons b bs =>
            simp only [encodeWordProg.encodeWordProgList] at heq h₁
            have hp : Nat.pair (encodeWordProg a) (encodeWordProg.encodeWordProgList as) =
                Nat.pair (encodeWordProg b) (encodeWordProg.encodeWordProgList bs) := by omega
            have h1 := congrArg (fun m => (Nat.unpair m).1) hp
            have h2 := congrArg (fun m => (Nat.unpair m).2) hp
            simp only [Nat.unpair_pair] at h1 h2
            have hl : encodeWordProg a < n := by
              have := hpair_le_l (encodeWordProg a) (encodeWordProg.encodeWordProgList as)
              omega
            have hr : encodeWordProg.encodeWordProgList as < n := by
              have := hpair_le_r (encodeWordProg a) (encodeWordProg.encodeWordProgList as)
              omega
            rw [(ih _ hl).1 _ _ rfl h1.symm, (ih _ hr).2 _ _ rfl h2.symm]
  exact fun a b h => (hrec (encodeWordProg a)).1 a b rfl h.symm

/-- Classical left inverse `decodeWordProg : Nat → WordProg` for `encodeWordProg`. -/
noncomputable def decodeWordProg (n : Nat) : WordProg :=
  letI := Classical.dec
  if h : ∃ p : WordProg, encodeWordProg p = n then Classical.choose h else .const []

/-- `decodeWordProg (encodeWordProg p) = p` for every `p : WordProg`. -/
theorem decodeWordProg_encodeWordProg (p : WordProg) :
    decodeWordProg (encodeWordProg p) = p := by
  unfold decodeWordProg
  have hex : ∃ q : WordProg, encodeWordProg q = encodeWordProg p := ⟨p, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact encodeWordProg_injective (Classical.choose_spec hex)

/-! ## Section 4: Concrete Relativized `P^A`, `Σ_k^{P,A}`, `Π_k^{P,A}`, `PH^A`, & `PSPACE^A` -/

/-- A polynomial-clocked oracle machine pairing a `WordProg` with an explicit `PolyBound`. -/
structure OracleMachine where
  -- Program evaluated on `[x, y₁, ..., y_k]`.
  prog : WordProg
  -- Polynomial bound governing witness widths, fuel, and query length.
  bound : PolyBound

/-- Encodes an `OracleMachine` into `Nat`. -/
def encodeOracleMachine (M : OracleMachine) : Nat :=
  Nat.pair (encodeWordProg M.prog) (encodePolyBound M.bound)

/-- Decodes a `Nat` into an `OracleMachine`. -/
noncomputable def decodeOracleMachine (e : Nat) : OracleMachine :=
  ⟨decodeWordProg (Nat.unpair e).1, decodePolyBound (Nat.unpair e).2⟩

/-- `decodeOracleMachine` is an exact left inverse of `encodeOracleMachine`. -/
theorem decodeOracleMachine_encodeOracleMachine (M : OracleMachine) :
    decodeOracleMachine (encodeOracleMachine M) = M := by
  cases M with
  | mk prog bound =>
    simp [decodeOracleMachine, encodeOracleMachine, Nat.unpair_pair,
      decodeWordProg_encodeWordProg, decodePolyBound_encodePolyBound]

/-- Alternating fixed-width quantifier evaluation over `k` blocks of length `w`:
`pol = true` starts with `∃` (`Σ_k`), `pol = false` starts with `∀` (`Π_k`). -/
def evalQuant (w : Nat) (pred : List Word → Bool) : Nat → Bool → List Word → Prop
  | 0, _, acc => pred acc = true
  | k + 1, true, acc =>
    ∃ y : Word, y.length = w ∧ evalQuant w pred k false (acc ++ [y])
  | k + 1, false, acc =>
    ∀ y : Word, y.length = w → evalQuant w pred k true (acc ++ [y])

/-- Computable Boolean version of `evalQuant` enumerating `wordsOfLen w`. -/
def evalQuantBool (w : Nat) (pred : List Word → Bool) : Nat → Bool → List Word → Bool
  | 0, _, acc => pred acc
  | k + 1, true, acc =>
    (wordsOfLen w).any (fun y => evalQuantBool w pred k false (acc ++ [y]))
  | k + 1, false, acc =>
    (wordsOfLen w).all (fun y => evalQuantBool w pred k true (acc ++ [y]))

/-- `evalQuantBool` agrees with `evalQuant` for all widths, depths, and polarities. -/
theorem evalQuantBool_iff (w : Nat) (pred : List Word → Bool) :
    ∀ (k : Nat) (pol : Bool) (acc : List Word),
      evalQuantBool w pred k pol acc = true ↔ evalQuant w pred k pol acc
  | 0, _, acc => Iff.rfl
  | k + 1, true, acc => by
    simp only [evalQuantBool, evalQuant, List.any_eq_true, mem_wordsOfLen_iff]
    exact exists_congr (fun y => and_congr_right (fun _ => evalQuantBool_iff w pred k false _))
  | k + 1, false, acc => by
    simp only [evalQuantBool, evalQuant, List.all_eq_true, mem_wordsOfLen_iff]
    exact forall_congr' (fun y => imp_congr_right (fun _ => evalQuantBool_iff w pred k true _))

/-- Exact De Morgan duality for `evalQuant`. -/
theorem evalQuant_not (w : Nat) (pred : List Word → Bool) :
    ∀ (k : Nat) (pol : Bool) (acc : List Word),
      evalQuant w (fun ys => !pred ys) k (!pol) acc ↔ ¬ evalQuant w pred k pol acc
  | 0, _, acc => by simp [evalQuant]
  | k + 1, true, acc => by
    simp only [Bool.not_true, evalQuant, not_exists, not_and]
    exact forall_congr' (fun y => imp_congr_right (fun _ => evalQuant_not w pred k false _))
  | k + 1, false, acc => by
    simp only [Bool.not_false, evalQuant, not_forall]
    exact exists_congr (fun y => by
      simp only [exists_prop]
      exact and_congr_right (fun _ => evalQuant_not w pred k true _))

/-- Equivalence of `evalQuant` when base predicates agree on all `k`-tuples of width `w`. -/
theorem evalQuant_congr (w : Nat) {p₁ p₂ : List Word → Bool} :
    ∀ (k : Nat) (pol : Bool) (acc : List Word),
      (∀ ys : List Word, ys.length = k → (∀ y ∈ ys, y.length = w) →
        p₁ (acc ++ ys) = p₂ (acc ++ ys)) →
      (evalQuant w p₁ k pol acc ↔ evalQuant w p₂ k pol acc)
  | 0, _, acc, h => by simpa [evalQuant] using congrArg (· = true) (h [] rfl (by simp))
  | k + 1, true, acc, h => by
    simp only [evalQuant]
    refine exists_congr fun y => and_congr_right fun hy =>
      evalQuant_congr w k false (acc ++ [y]) fun ys hlen hys => by
        simpa [List.append_assoc] using h (y :: ys) (by simp [hlen]) fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz <;> [exact hy; exact hys z hz]
  | k + 1, false, acc, h => by
    simp only [evalQuant]
    refine forall_congr' fun y => imp_congr_right fun hy =>
      evalQuant_congr w k true (acc ++ [y]) fun ys hlen hys => by
        simpa [List.append_assoc] using h (y :: ys) (by simp [hlen]) fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz <;> [exact hy; exact hys z hz]

/-- Prepending a fixed word `y` to `evalQuant`'s accumulator equals currying `pred (y :: ·)`. -/
theorem evalQuant_cons_acc (W : Nat) (pred : List Word → Bool) (y : Word) :
    ∀ (m : Nat) (pol : Bool) (acc : List Word),
      evalQuant W pred m pol (y :: acc) ↔ evalQuant W (fun ys => pred (y :: ys)) m pol acc
  | 0, _, _ => Iff.rfl
  | m + 1, true, acc => by
    simp only [evalQuant, List.cons_append]
    exact exists_congr (fun z => and_congr_right (fun _ => evalQuant_cons_acc W pred y m false _))
  | m + 1, false, acc => by
    simp only [evalQuant, List.cons_append]
    exact forall_congr' (fun z => imp_congr_right (fun _ => evalQuant_cons_acc W pred y m true _))

/-- Prefix-projection invariance for `evalQuant`: quantifying over width `w' ≥ w` while
projecting each witness to its `w`-bit prefix is equivalent to quantifying over width `w`. -/
theorem evalQuant_take_prefix {w w' : Nat} (hw : w ≤ w') (pred : List Word → Bool) :
    ∀ (k : Nat) (pol : Bool) (acc : List Word),
      evalQuant w' (fun ys => pred (ys.map (·.take w))) k pol acc ↔
      evalQuant w pred k pol (acc.map (·.take w))
  | 0, _, acc => Iff.rfl
  | k + 1, true, acc => by
    simp only [evalQuant]
    constructor
    · rintro ⟨y, hy, h⟩
      have hlen : (y.take w).length = w := by simp [List.length_take, hy, hw]
      have h' := (evalQuant_take_prefix hw pred k false (acc ++ [y])).mp h
      simp only [List.map_append, List.map_cons, List.map_nil] at h'
      exact ⟨y.take w, hlen, h'⟩
    · rintro ⟨z, hz, h⟩
      let y := z ++ List.replicate (w' - w) false
      have hy : y.length = w' := by simp [y, hz]; omega
      have htake : y.take w = z := by
        simp [y, List.take_append_of_le_length (by omega : w ≤ z.length), hz]
      refine ⟨y, hy, (evalQuant_take_prefix hw pred k false (acc ++ [y])).mpr ?_⟩
      simpa [List.map_append, List.map_cons, List.map_nil, htake] using h
  | k + 1, false, acc => by
    simp only [evalQuant]
    refine ⟨fun h z hz => ?_, fun h y hy => ?_⟩
    · let y := z ++ List.replicate (w' - w) false
      have hy : y.length = w' := by simp [y, hz]; omega
      have htake : y.take w = z := by
        simp [y, List.take_append_of_le_length (by omega : w ≤ z.length), hz]
      simpa [List.map_append, List.map_cons, List.map_nil, htake] using
        (evalQuant_take_prefix hw pred k true (acc ++ [y])).mp (h y hy)
    · refine (evalQuant_take_prefix hw pred k true (acc ++ [y])).mpr ?_
      simpa [List.map_append, List.map_cons, List.map_nil] using
        h (y.take w) (by simp [List.length_take, hy, hw])

/-- Pulling an invariant Boolean conjunct `b` out of `evalQuant` (uses nonemptiness of `{0,1}^w`). -/
theorem evalQuant_and_const (w : Nat) (b : Bool) (pred : List Word → Bool) :
    ∀ (k : Nat) (pol : Bool) (acc : List Word),
      evalQuant w (fun ys => b && pred ys) k pol acc ↔ b = true ∧ evalQuant w pred k pol acc
  | 0, _, acc => by simp [evalQuant]
  | k + 1, true, acc => by
    simp only [evalQuant]
    refine ⟨fun ⟨y, hy, h⟩ => let ⟨hb, hq⟩ := (evalQuant_and_const w b pred k false _).mp h; ⟨hb, y, hy, hq⟩,
      fun ⟨hb, y, hy, hq⟩ => ⟨y, hy, (evalQuant_and_const w b pred k false _).mpr ⟨hb, hq⟩⟩⟩
  | k + 1, false, acc => by
    simp only [evalQuant]
    refine ⟨fun h => ⟨((evalQuant_and_const w b pred k true _).mp
        (h (List.replicate w false) List.length_replicate)).1,
        fun y hy => ((evalQuant_and_const w b pred k true _).mp (h y hy)).2⟩,
      fun ⟨hb, hq⟩ y hy => (evalQuant_and_const w b pred k true _).mpr ⟨hb, hq y hy⟩⟩

/-- Adding a dummy trailing quantifier at depth `k + 1` leaves `evalQuant` unchanged. -/
theorem evalQuant_dummy_last (w : Nat) (pred : List Word → Bool) :
    ∀ (k : Nat) (pol : Bool) (acc : List Word),
      evalQuant w (fun ys => pred (ys.take (acc.length + k))) (k + 1) pol acc ↔
      evalQuant w pred k pol acc
  | 0, true, acc => by
    simp only [evalQuant, Nat.add_zero]
    exact ⟨fun ⟨_, _, h⟩ => by simpa [List.take_left] using h,
      fun h => ⟨List.replicate w false, List.length_replicate, by simpa [List.take_left] using h⟩⟩
  | 0, false, acc => by
    simp only [evalQuant, Nat.add_zero]
    exact ⟨fun h => by simpa [List.take_left] using h (List.replicate w false) List.length_replicate,
      fun h _ _ => by simpa [List.take_left] using h⟩
  | k + 1, true, acc => by
    simp only [evalQuant]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [show acc.length + (k + 1) = (acc ++ [y]).length + k by simp; omega]
    exact evalQuant_dummy_last w pred k false (acc ++ [y])
  | k + 1, false, acc => by
    simp only [evalQuant]
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    rw [show acc.length + (k + 1) = (acc ++ [y]).length + k by simp; omega]
    exact evalQuant_dummy_last w pred k true (acc ++ [y])

/-- Adding a dummy leading quantifier leaves `evalQuant` unchanged. -/
theorem evalQuant_dummy_first (w : Nat) (pred : List Word → Bool) (k : Nat) (pol : Bool) :
    evalQuant w (fun ys => pred (ys.drop 1)) (k + 1) (!pol) [] ↔ evalQuant w pred k pol [] := by
  have hshift : ∀ y : Word, evalQuant w (fun ys => pred (ys.drop 1)) k pol [y] ↔
      evalQuant w pred k pol [] := fun y => by
    simpa [List.drop_succ_cons, List.drop_zero] using
      evalQuant_cons_acc w (fun ys => pred (ys.drop 1)) y k pol []
  cases pol with
  | true =>
    simp only [Bool.not_true, evalQuant, List.nil_append]
    exact ⟨fun h => (hshift _).mp (h (List.replicate w false) List.length_replicate),
      fun h y _ => (hshift y).mpr h⟩
  | false =>
    simp only [Bool.not_false, evalQuant, List.nil_append]
    exact ⟨fun ⟨y, _, h⟩ => (hshift y).mp h,
      fun h => ⟨List.replicate w false, List.length_replicate, (hshift _).mpr h⟩⟩

/-- Acceptance predicate of `M : OracleMachine` at alternation depth `k` and leading polarity `pol`. -/
def OracleMachine.acceptsAlt (M : OracleMachine) (k : Nat) (pol : Bool)
    (A : Oracle) (x : Word) : Prop :=
  let t := M.bound.eval x.length
  evalQuant t (fun ys => evalProgBool A t t M.prog (x :: ys)) k pol []

/-- Concrete relativized `Σ_k^{P,A}` language membership. -/
def InSigmaP (k : Nat) (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ M : OracleMachine, ∀ x : Word, L x = true ↔ M.acceptsAlt k true A x

/-- Concrete relativized `Π_k^{P,A}` language membership. -/
def InPiP (k : Nat) (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ M : OracleMachine, ∀ x : Word, L x = true ↔ M.acceptsAlt k false A x

/-- Concrete relativized `P^A := Σ_0^{P,A}`. -/
def InP (A : Oracle) (L : Word → Bool) : Prop :=
  InSigmaP 0 A L

/-- Concrete relativized polynomial hierarchy `PH^A := ⋃_k Σ_k^{P,A}`. -/
def InPH (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ k : Nat, InSigmaP k A L

/-- Alternating bit-quantifier (polynomial-space DFS) oracle evaluator.
Alternates `∃` (`pol = true`) and `∀` (`pol = false`) bit by bit for `d` bits, running `prog`
at the leaves with query length `≤ maxLen` and step fuel `fuel`. -/
def evalAltBits (A : Oracle) (maxLen fuel : Nat) (prog : WordProg) (x : Word) :
    Nat → Bool → Word → Bool
  | 0, _, bits => evalProgBool A maxLen fuel prog [x, bits]
  | d + 1, true, bits =>
    evalAltBits A maxLen fuel prog x d false (bits ++ [false]) ||
    evalAltBits A maxLen fuel prog x d false (bits ++ [true])
  | d + 1, false, bits =>
    evalAltBits A maxLen fuel prog x d true (bits ++ [false]) &&
    evalAltBits A maxLen fuel prog x d true (bits ++ [true])

/-- `evalAltBits` depends only on oracle answers on words of length `≤ maxLen`. -/
theorem evalAltBits_oracle_congr {A B : Oracle} {maxLen : Nat}
    (hAB : ∀ w : Word, w.length ≤ maxLen → A w = B w)
    (fuel : Nat) (prog : WordProg) (x : Word) :
    ∀ (d : Nat) (pol : Bool) (bits : Word),
      evalAltBits A maxLen fuel prog x d pol bits =
        evalAltBits B maxLen fuel prog x d pol bits
  | 0, _, bits => evalProgBool_oracle_congr hAB fuel prog [x, bits]
  | d + 1, true, bits => by
    simp only [evalAltBits, evalAltBits_oracle_congr hAB fuel prog x d false]
  | d + 1, false, bits => by
    simp only [evalAltBits, evalAltBits_oracle_congr hAB fuel prog x d true]

/-- Concrete relativized `PSPACE^A` (via alternating polynomial-time / poly-space DFS `evalAltBits`). -/
def InPSPACE (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ M : OracleMachine, ∀ x : Word,
    let s := M.bound.eval x.length
    L x = evalAltBits A s s M.prog x s true []

/-- Universal `PSPACE^A` language `univPSPACE A q`: decodes `q = pairWord eWord (pairWord x pad)`
and evaluates `decodeWordProg (bitsToNat eWord)` for `|pad|` alternating bits with query length
strictly bounded by `|q|`. -/
noncomputable def univPSPACE (A : Oracle) (q : Word) : Bool :=
  let (eWord, rest) := unpairWord q
  let (x, pad) := unpairWord rest
  evalAltBits A q.length q.length (decodeWordProg (bitsToNat eWord)) x pad.length true []

/-- `univPSPACE A q` depends only on oracle values at words of length `≤ q.length`. -/
theorem univPSPACE_depends_only_le {A B : Oracle} {q : Word}
    (hAB : ∀ w : Word, w.length ≤ q.length → A w = B w) :
    univPSPACE A q = univPSPACE B q := by
  unfold univPSPACE
  exact evalAltBits_oracle_congr hAB q.length _ _ _ true []


/-! ## Section 5: Complement Duality, Hierarchy Inclusions, `PH ⊆ PSPACE`, & Upward Collapse -/

/-- Evaluates `evalProgList` over a `List.range m` mapped via `g` when each element succeeds. -/
theorem evalProgList_range_map (f : WordProg → Option Word) (g : Nat → WordProg) (h : Nat → Word) :
    ∀ (m : Nat), (∀ i, i < m → f (g i) = some (h i)) →
      evalProgList f ((List.range m).map g) = some ((List.range m).map h)
  | 0, _ => rfl
  | m + 1, hstep => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.map_append, List.map_cons, List.map_nil]
    have h1 := evalProgList_range_map f g h m (fun i hi => hstep i (by omega))
    have h2 : evalProgList f [g m] = some [h m] := by
      simp [evalProgList, hstep m (Nat.lt_succ_self m)]
    exact evalProgList_append f h1 h2

/-- Mapping `(fun i => ys.getD i [])` over `List.range m` equals `ys.take m` whenever `m ≤ ys.length`. -/
theorem range_map_getD_eq_take (ys : List Word) (f : Word → Word) :
    ∀ (m : Nat), m ≤ ys.length →
      (List.range m).map (fun i => f (ys.getD i [])) = (ys.take m).map f
  | 0, _ => rfl
  | m + 1, hm => by
    have hlt : m < ys.length := by omega
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      range_map_getD_eq_take ys f m (by omega),
      List.take_succ_eq_append_getElem hlt, List.map_append, List.map_cons, List.map_nil]
    simp [List.getD_eq_getElem?_getD, hlt]

/-- Helper: builds the argument list `[arg 0, take |cap| (arg 1), ..., take |cap| (arg k)]`. -/
def prefixArgs (cap : WordProg) (k : Nat) : List WordProg :=
  .arg 0 :: (List.range k).map (fun i => .takeLen cap (.arg (i + 1)))

/-- Evaluates `prefixArgs (.polyUnary b (.arg 0)) k` on `x :: ys` (`k ≤ ys.length`, `fuel ≥ 3`). -/
theorem evalProgList_prefixArgs (A : Oracle) (maxLen fuel : Nat) (b : PolyBound)
    (k : Nat) (x : Word) (ys : List Word) (hk : k ≤ ys.length) (hf : 3 ≤ fuel) :
    evalProgList (fun q => evalProgFuel A maxLen fuel q (x :: ys))
      (prefixArgs (.polyUnary b (.arg 0)) k) =
      some (x :: (ys.take k).map (·.take (b.eval x.length))) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  unfold prefixArgs
  simp only [evalProgList, evalProgFuel, List.getD_cons_zero]
  have hr := evalProgList_range_map (fun q => evalProgFuel A maxLen (f + 3) q (x :: ys))
    (fun i => WordProg.takeLen (.polyUnary b (.arg 0)) (.arg (i + 1)))
    (fun i => (ys.getD i []).take (b.eval x.length)) k (by
      intro i _
      simp only [evalProgFuel, List.getD_cons_zero, Option.map_some,
        List.length_replicate, List.getD_cons_succ])
  rw [hr, range_map_getD_eq_take ys (·.take (b.eval x.length)) k hk]

/-- Helper: evaluates `.clamped (.polyUnary b (.arg 0)) prog` on `x :: ys` when `fuel ≥ b.eval |x| + 3`
and `maxLen ≥ b.eval |x|`. -/
theorem evalProgFuel_clamped_poly (A : Oracle) (maxLen fuel : Nat) (b : PolyBound)
    (prog : WordProg) (x : Word) (ys : List Word)
    (hml : b.eval x.length ≤ maxLen) (hf : b.eval x.length + 3 ≤ fuel) :
    evalProgFuel A maxLen fuel (.clamped (.polyUnary b (.arg 0)) prog) (x :: ys) =
      some (if evalProgBool A (b.eval x.length) (b.eval x.length) prog (x :: ys)
            then [true] else []) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  simp only [evalProgFuel, List.getD_cons_zero, Option.map_some, List.length_replicate]
  have hcond : b.eval x.length ≤ f + 2 ∧ b.eval x.length ≤ maxLen := ⟨by omega, hml⟩
  simp only [hcond, and_self, ↓reduceIte]
  cases h : evalProgFuel A (b.eval x.length) (b.eval x.length) prog (x :: ys) with
  | none => simp [evalProgBool, h]
  | some w => cases w <;> simp [evalProgBool, h]

/-- One-step equation for `evalProgFuel` on `.notB`. -/
theorem evalProgFuel_notB (A : Oracle) (maxLen fuel : Nat) (p : WordProg) (env : List Word) :
    evalProgFuel A maxLen (fuel + 1) (.notB p) env =
      (evalProgFuel A maxLen fuel p env).map (fun w => if w.isEmpty then [true] else []) := by
  simp [evalProgFuel]

/-- One-step equation for `evalProgFuel` on `.ite`. -/
theorem evalProgFuel_ite (A : Oracle) (maxLen fuel : Nat) (pc pt pe : WordProg) (env : List Word) :
    evalProgFuel A maxLen (fuel + 1) (.ite pc pt pe) env =
      match evalProgFuel A maxLen fuel pc env with
      | none => none
      | some [] => evalProgFuel A maxLen fuel pe env
      | some (_ :: _) => evalProgFuel A maxLen fuel pt env := by
  simp [evalProgFuel]

/-- One-step equation for `evalProgFuel` on `.mapArgs`. -/
theorem evalProgFuel_mapArgs (A : Oracle) (maxLen fuel : Nat) (args : List WordProg)
    (body : WordProg) (env : List Word) :
    evalProgFuel A maxLen (fuel + 1) (.mapArgs args body) env =
      match evalProgList (fun q => evalProgFuel A maxLen fuel q env) args with
      | none => none
      | some env' => evalProgFuel A maxLen fuel body env' := by
  simp [evalProgFuel]

/-- Wraps `M : OracleMachine` so that it clamps to `M.bound.eval |x|`, truncates `k`
witnesses to `M.bound.eval |x|`, and optionally negates the Boolean output. -/
def wrapMachine (M : OracleMachine) (k : Nat) (neg : Bool) : OracleMachine :=
  let core := WordProg.mapArgs (prefixArgs (.polyUnary M.bound (.arg 0)) k)
    (.clamped (.polyUnary M.bound (.arg 0)) M.prog)
  ⟨if neg then .notB core else core, M.bound.add (PolyBound.const 10)⟩

/-- Exact evaluation of `wrapMachine M k neg` on `x :: ys` (`k ≤ ys.length`). -/
theorem wrapMachine_eval (M : OracleMachine) (k : Nat) (neg : Bool)
    (A : Oracle) (x : Word) (ys : List Word) (hk : k ≤ ys.length) :
    let t' := (wrapMachine M k neg).bound.eval x.length
    let t := M.bound.eval x.length
    evalProgBool A t' t' (wrapMachine M k neg).prog (x :: ys) =
      xor neg (evalProgBool A t t M.prog (x :: (ys.take k).map (·.take t))) := by
  intro t' t
  have ht : t + 10 ≤ t' := by
    have hsum := PolyBound.add_ge_sum M.bound (PolyBound.const 10) x.length
    have h10 : (PolyBound.const 10).eval x.length = 20 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [t', t, wrapMachine] at hsum ⊢; omega
  obtain ⟨f, hfeq⟩ : ∃ f, t' = f + 10 := ⟨t' - 10, by omega⟩
  have hargs8 := evalProgList_prefixArgs A t' (f + 8) M.bound k x ys hk (by omega)
  have hargs9 := evalProgList_prefixArgs A t' (f + 9) M.bound k x ys hk (by omega)
  have hcl8 := evalProgFuel_clamped_poly A t' (f + 8) M.bound M.prog x
    ((ys.take k).map (·.take t)) (by omega) (by omega)
  have hcl9 := evalProgFuel_clamped_poly A t' (f + 9) M.bound M.prog x
    ((ys.take k).map (·.take t)) (by omega) (by omega)
  cases neg with
  | false =>
    simp only [wrapMachine, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    conv_lhs => unfold evalProgBool
    rw [show evalProgFuel A t' t' _ (x :: ys) = evalProgFuel A t' (f + 10) _ (x :: ys) by
      exact congrArg (fun n => evalProgFuel A t' n _ (x :: ys)) hfeq]
    rw [evalProgFuel_mapArgs, hargs9]
    dsimp only
    rw [hcl9]
    cases evalProgBool A t t M.prog (x :: (ys.take k).map (·.take t)) <;> rfl
  | true =>
    simp only [wrapMachine, ↓reduceIte, Bool.true_xor]
    conv_lhs => unfold evalProgBool
    rw [show evalProgFuel A t' t' _ (x :: ys) = evalProgFuel A t' (f + 10) _ (x :: ys) by
      exact congrArg (fun n => evalProgFuel A t' n _ (x :: ys)) hfeq]
    rw [evalProgFuel_notB, evalProgFuel_mapArgs, hargs8]
    dsimp only
    rw [hcl8]
    cases evalProgBool A t t M.prog (x :: (ys.take k).map (·.take t)) <;> rfl

/-- Exact complement duality: `L ∈ Π_k^{P,A} ↔ ¬L ∈ Σ_k^{P,A}`. -/
theorem inPiP_iff_compl_inSigmaP (k : Nat) (A : Oracle) (L : Word → Bool) :
    InPiP k A L ↔ InSigmaP k A (fun x => !L x) := by
  have hwrap : ∀ (M : OracleMachine) (pol : Bool) (x : Word),
      (wrapMachine M k true).acceptsAlt k (!pol) A x ↔ ¬ M.acceptsAlt k pol A x := by
    intro M pol x
    unfold OracleMachine.acceptsAlt
    set t := M.bound.eval x.length
    set t' := (wrapMachine M k true).bound.eval x.length
    have hle : t ≤ t' := by
      have hsum := PolyBound.add_ge_sum M.bound (PolyBound.const 10) x.length
      dsimp only [t, t', wrapMachine] at hsum ⊢; omega
    have hcongr : evalQuant t' (fun ys => evalProgBool A t' t' (wrapMachine M k true).prog (x :: ys))
        k (!pol) [] ↔
        evalQuant t' (fun ys => !evalProgBool A t t M.prog (x :: ys.map (·.take t))) k (!pol) [] := by
      apply evalQuant_congr t' k (!pol) []
      intro ys hy _
      have hw := wrapMachine_eval M k true A x ys (by omega)
      have htk : ys.take k = ys := by rw [← hy, List.take_length]
      simp only [Bool.true_xor, htk] at hw; exact hw
    rw [hcongr]
    have hpref := evalQuant_take_prefix hle (fun ys => !evalProgBool A t t M.prog (x :: ys)) k (!pol) []
    have hnot := evalQuant_not t (fun ys => evalProgBool A t t M.prog (x :: ys)) k pol []
    simpa [List.map_nil] using hpref.trans hnot
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨wrapMachine M k true, fun x => ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hM x]
    exact (hwrap M false x).symm
  · rintro ⟨M, hM⟩
    refine ⟨wrapMachine M k true, fun x => ?_⟩
    have hx := hM x; rw [Bool.not_eq_true'] at hx
    have hiff : L x = true ↔ ¬ M.acceptsAlt k true A x := by rw [← hx]; cases L x <;> simp
    exact hiff.trans (hwrap M true x).symm

/-- Dual complement duality: `L ∈ Σ_k^{P,A} ↔ ¬L ∈ Π_k^{P,A}`. -/
theorem inSigmaP_iff_compl_inPiP (k : Nat) (A : Oracle) (L : Word → Bool) :
    InSigmaP k A L ↔ InPiP k A (fun x => !L x) := by
  have h := inPiP_iff_compl_inSigmaP k A (fun x => !L x)
  simpa using h.symm

/-- Level `0` is closed under complement: `Σ_0^{P,A} = Π_0^{P,A} = P^A`. -/
theorem inSigmaP_zero_iff_inPiP_zero (A : Oracle) (L : Word → Bool) :
    InSigmaP 0 A L ↔ InPiP 0 A L := by
  unfold InSigmaP InPiP OracleMachine.acceptsAlt evalQuant
  exact Iff.rfl

/-- `Σ_k^{P,A} ⊆ Σ_{k+1}^{P,A}` via appending one dummy trailing quantifier. -/
theorem inSigmaP_subset_succ (k : Nat) (A : Oracle) (L : Word → Bool)
    (hL : InSigmaP k A L) : InSigmaP (k + 1) A L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨wrapMachine M k false, fun x => ?_⟩
  rw [hM x]
  unfold OracleMachine.acceptsAlt
  set t := M.bound.eval x.length
  set t' := (wrapMachine M k false).bound.eval x.length
  have hle : t ≤ t' := by
    have hsum := PolyBound.add_ge_sum M.bound (PolyBound.const 10) x.length
    dsimp only [t, t', wrapMachine] at hsum ⊢; omega
  have hcongr :
      evalQuant t' (fun ys => evalProgBool A t' t' (wrapMachine M k false).prog (x :: ys))
        (k + 1) true [] ↔
      evalQuant t' (fun ys => evalProgBool A t t M.prog (x :: (ys.take k).map (·.take t)))
        (k + 1) true [] := by
    apply evalQuant_congr t' (k + 1) true []
    intro ys hy _
    have hw := wrapMachine_eval M k false A x ys (by omega)
    simpa using hw
  rw [hcongr]
  have hdum := evalQuant_dummy_last t'
    (fun ys => evalProgBool A t t M.prog (x :: ys.map (·.take t))) k true []
  simp only [List.length_nil, Nat.zero_add] at hdum
  rw [hdum]
  simpa [List.map_nil] using
    (evalQuant_take_prefix hle (fun ys => evalProgBool A t t M.prog (x :: ys)) k true []).symm

/-- `Π_k^{P,A} ⊆ Σ_{k+1}^{P,A}` via prepending one dummy leading existential quantifier. -/
theorem inPiP_subset_sigma_succ (k : Nat) (A : Oracle) (L : Word → Bool)
    (hL : InPiP k A L) : InSigmaP (k + 1) A L := by
  rcases hL with ⟨M, hM⟩
  let shiftArgs : List WordProg :=
    .arg 0 :: (List.range k).map (fun i => .takeLen (.polyUnary M.bound (.arg 0)) (.arg (i + 2)))
  let M' : OracleMachine :=
    ⟨.mapArgs shiftArgs (.clamped (.polyUnary M.bound (.arg 0)) M.prog),
     M.bound.add (PolyBound.const 10)⟩
  refine ⟨M', fun x => ?_⟩
  rw [hM x]
  unfold OracleMachine.acceptsAlt
  set t := M.bound.eval x.length
  set t' := M'.bound.eval x.length
  have ht : t + 10 ≤ t' := by
    have hsum := PolyBound.add_ge_sum M.bound (PolyBound.const 10) x.length
    have h10 : (PolyBound.const 10).eval x.length = 20 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [t, t', M'] at hsum ⊢; omega
  have hcongr : evalQuant t' (fun ys => evalProgBool A t' t' M'.prog (x :: ys)) (k + 1) true [] ↔
      evalQuant t' (fun ys => evalProgBool A t t M.prog (x :: (ys.drop 1).map (·.take t)))
        (k + 1) true [] := by
    apply evalQuant_congr t' (k + 1) true []
    intro ys hy _
    cases ys with
    | nil => simp at hy
    | cons y0 yrest =>
      have hyr : yrest.length = k := by simp at hy; exact hy
      obtain ⟨f, hfeq⟩ : ∃ f, t' = f + 10 := ⟨t' - 10, by omega⟩
      have harg_eval : evalProgList (fun q => evalProgFuel A t' (f + 9) q (x :: y0 :: yrest))
          shiftArgs = some (x :: yrest.map (·.take t)) := by
        dsimp only [shiftArgs]
        simp only [evalProgList, evalProgFuel, List.getD_cons_zero]
        have hr := evalProgList_range_map
          (fun q => evalProgFuel A t' (f + 9) q (x :: y0 :: yrest))
          (fun i => WordProg.takeLen (.polyUnary M.bound (.arg 0)) (.arg (i + 2)))
          (fun i => (yrest.getD i []).take t) k (by
            intro i _
            simp only [evalProgFuel, List.getD_cons_zero, Option.map_some,
              List.length_replicate, List.getD_cons_succ, t])
        rw [hr, range_map_getD_eq_take yrest (·.take t) k (by omega), ← hyr, List.take_length]
      have hcl := evalProgFuel_clamped_poly A t' (f + 9) M.bound M.prog x
        (yrest.map (·.take t)) (by omega) (by omega)
      simp only [List.nil_append]
      dsimp only [M']
      conv_lhs => unfold evalProgBool
      rw [show evalProgFuel A t' t' _ (x :: y0 :: yrest) =
            evalProgFuel A t' (f + 10) _ (x :: y0 :: yrest) by
          exact congrArg (fun n => evalProgFuel A t' n _ (x :: y0 :: yrest)) hfeq]
      rw [evalProgFuel_mapArgs, harg_eval]
      dsimp only
      rw [hcl]
      simp only [List.drop_succ_cons, List.drop_zero]
      cases evalProgBool A t t M.prog (x :: yrest.map (·.take t)) <;> rfl
  rw [hcongr]
  have hfirst := evalQuant_dummy_first t'
    (fun ys => evalProgBool A t t M.prog (x :: ys.map (·.take t))) k false
  simp only [Bool.not_false] at hfirst
  rw [hfirst]
  simpa [List.map_nil] using
    (evalQuant_take_prefix (by omega : t ≤ t')
      (fun ys => evalProgBool A t t M.prog (x :: ys)) k false []).symm

/-- `Σ_k^{P,A} ⊆ Π_{k+1}^{P,A}` by complement duality and `Π_k ⊆ Σ_{k+1}`. -/
theorem inSigmaP_subset_pi_succ (k : Nat) (A : Oracle) (L : Word → Bool)
    (hL : InSigmaP k A L) : InPiP (k + 1) A L := by
  rw [inPiP_iff_compl_inSigmaP]
  exact inPiP_subset_sigma_succ k A (fun x => !L x) ((inSigmaP_iff_compl_inPiP k A L).mp hL)

/-- `Σ_k^{P,A} ⊆ Σ_j^{P,A}` for all `k ≤ j`. -/
theorem inSigmaP_mono {k j : Nat} (hkj : k ≤ j) (A : Oracle) (L : Word → Bool)
    (hL : InSigmaP k A L) : InSigmaP j A L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  induction d with
  | zero => exact hL
  | succ d ih => exact inSigmaP_subset_succ (k + d) A L ih

/-- `Π_k^{P,A} ⊆ Π_j^{P,A}` for all `k ≤ j`. -/
theorem inPiP_mono {k j : Nat} (hkj : k ≤ j) (A : Oracle) (L : Word → Bool)
    (hL : InPiP k A L) : InPiP j A L := by
  rw [inPiP_iff_compl_inSigmaP] at hL ⊢
  exact inSigmaP_mono hkj A _ hL

/-- Congruence of `evalAltBits` when two bit-prefixes agree on all leaf evaluations of length `d`. -/
theorem evalAltBits_congr_bits (A : Oracle) (maxLen fuel : Nat) (prog : WordProg) (x : Word) :
    ∀ (d : Nat) (pol : Bool) (u v : Word),
      (∀ suf : Word, suf.length = d →
        evalProgBool A maxLen fuel prog [x, u ++ suf] =
        evalProgBool A maxLen fuel prog [x, v ++ suf]) →
      evalAltBits A maxLen fuel prog x d pol u =
      evalAltBits A maxLen fuel prog x d pol v
  | 0, _, u, v, h => by simpa [evalAltBits] using h [] rfl
  | d + 1, true, u, v, h => by
    simp only [evalAltBits]
    congr 1
    · exact evalAltBits_congr_bits A maxLen fuel prog x d false _ _ (fun suf hs => by
        simpa [List.append_assoc] using h (false :: suf) (by simp [hs]))
    · exact evalAltBits_congr_bits A maxLen fuel prog x d false _ _ (fun suf hs => by
        simpa [List.append_assoc] using h (true :: suf) (by simp [hs]))
  | d + 1, false, u, v, h => by
    simp only [evalAltBits]
    congr 1
    · exact evalAltBits_congr_bits A maxLen fuel prog x d true _ _ (fun suf hs => by
        simpa [List.append_assoc] using h (false :: suf) (by simp [hs]))
    · exact evalAltBits_congr_bits A maxLen fuel prog x d true _ _ (fun suf hs => by
        simpa [List.append_assoc] using h (true :: suf) (by simp [hs]))

/-- Simulates a single `w`-bit quantifier block (`∃` or `∀`) plus one polarity-flipping dummy bit
inside `evalAltBits` using `2 * w + 1` alternating bits. -/
theorem evalAltBits_quant_block (A : Oracle) (maxLen fuel : Nat) (prog : WordProg) (x : Word)
    (pol : Bool) (w rem : Nat) (pref : Word)
    (hign : ∀ (u v suf : Word),
      u.length = 2 * w + 1 → v.length = 2 * w + 1 → suf.length = rem →
      everyOther (u.take (2 * w)) = everyOther (v.take (2 * w)) →
      evalProgBool A maxLen fuel prog [x, pref ++ u ++ suf] =
      evalProgBool A maxLen fuel prog [x, pref ++ v ++ suf]) :
    evalAltBits A maxLen fuel prog x (2 * w + 1 + rem) pol pref = true ↔
      if pol then
        ∃ y : Word, y.length = w ∧
          evalAltBits A maxLen fuel prog x rem (!pol)
            (pref ++ interleaveFalse y ++ [false]) = true
      else
        ∀ y : Word, y.length = w →
          evalAltBits A maxLen fuel prog x rem (!pol)
            (pref ++ interleaveFalse y ++ [false]) = true := by
  suffices ∀ (d : Nat) (acc : Word),
      acc.length + 2 * d = 2 * w →
      (evalAltBits A maxLen fuel prog x (2 * d + 1 + rem) pol (pref ++ acc) = true ↔
        if pol then
          ∃ y : Word, y.length = d ∧
            evalAltBits A maxLen fuel prog x rem (!pol)
              (pref ++ acc ++ interleaveFalse y ++ [false]) = true
        else
          ∀ y : Word, y.length = d →
            evalAltBits A maxLen fuel prog x rem (!pol)
              (pref ++ acc ++ interleaveFalse y ++ [false]) = true) by
    simpa [List.append_nil] using this w [] (by simp)
  intro d
  induction d with
  | zero =>
    intro acc hlen
    have hacc : acc.length = 2 * w := by omega
    have hstep : 2 * 0 + 1 + rem = rem + 1 := by omega
    rw [hstep]
    have hfl : evalAltBits A maxLen fuel prog x rem (!pol) (pref ++ acc ++ [true]) =
        evalAltBits A maxLen fuel prog x rem (!pol) (pref ++ acc ++ [false]) := by
      apply evalAltBits_congr_bits
      intro suf hsuf
      have h1 := hign (acc ++ [true]) (acc ++ [false]) suf (by simp [hacc]) (by simp [hacc]) hsuf
        (by simp [hacc])
      simpa [List.append_assoc] using h1
    cases pol with
    | true =>
      simp only [Bool.not_true] at hfl
      simp only [evalAltBits, Bool.or_eq_true]
      rw [hfl, or_self]
      simp [interleaveFalse]
    | false =>
      simp only [Bool.not_false] at hfl
      simp only [evalAltBits, Bool.and_eq_true]
      rw [hfl, and_self]
      simp [interleaveFalse]
  | succ d ihd =>
    intro acc hlen
    have heven : acc.length % 2 = 0 := by omega
    have hstep : 2 * (d + 1) + 1 + rem = (2 * d + 1 + rem) + 1 + 1 := by omega
    rw [hstep]
    have hign_bit : ∀ (b : Bool),
        evalAltBits A maxLen fuel prog x (2 * d + 1 + rem) pol (pref ++ acc ++ [b] ++ [true]) =
        evalAltBits A maxLen fuel prog x (2 * d + 1 + rem) pol (pref ++ acc ++ [b] ++ [false]) := by
      intro b
      apply evalAltBits_congr_bits
      intro suf hsuf
      let suf₁ := suf.take (2 * d + 1)
      let suf₂ := suf.drop (2 * d + 1)
      have hsuf_eq : suf = suf₁ ++ suf₂ := (List.take_append_drop _ _).symm
      have hsuf₁_len : suf₁.length = 2 * d + 1 := by simp [suf₁, hsuf]
      have hsuf₂_len : suf₂.length = rem := by simp [suf₂, hsuf]
      have hlen_u : (acc ++ [b, true] ++ suf₁).length = 2 * w + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil, hsuf₁_len]; omega
      have hlen_v : (acc ++ [b, false] ++ suf₁).length = 2 * w + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil, hsuf₁_len]; omega
      have htake_eq : everyOther ((acc ++ [b, true] ++ suf₁).take (2 * w)) =
          everyOther ((acc ++ [b, false] ++ suf₁).take (2 * w)) := by
        have hlen_pref1 : (acc ++ [b, true]).length ≤ 2 * w := by simp; omega
        have hlen_pref2 : (acc ++ [b, false]).length ≤ 2 * w := by simp; omega
        have h1 : (acc ++ [b, true] ++ suf₁).take (2 * w) =
            acc ++ [b, true] ++ suf₁.take (2 * w - (acc.length + 2)) := by
          rw [List.take_append, List.take_of_length_le hlen_pref1]
          simp only [List.length_append, List.length_cons, List.length_nil]
        have h2 : (acc ++ [b, false] ++ suf₁).take (2 * w) =
            acc ++ [b, false] ++ suf₁.take (2 * w - (acc.length + 2)) := by
          rw [List.take_append, List.take_of_length_le hlen_pref2]
          simp only [List.length_append, List.length_cons, List.length_nil]
        rw [h1, h2, List.append_assoc, List.append_assoc,
          everyOther_append_even acc _ heven, everyOther_append_even acc _ heven]
        simp [everyOther]
      have hcall := hign (acc ++ [b, true] ++ suf₁) (acc ++ [b, false] ++ suf₁) suf₂
        hlen_u hlen_v hsuf₂_len htake_eq
      rw [hsuf_eq]
      simpa [List.append_assoc] using hcall
    have hrec := fun b : Bool => ihd (acc ++ [b, false]) (by simp; omega)
    cases pol with
    | true =>
      simp only [evalAltBits, Bool.or_eq_true, Bool.and_eq_true]
      rw [hign_bit false, and_self, hign_bit true, and_self]
      have hrf := hrec false; have hrt := hrec true
      simp only [↓reduceIte, Bool.not_true, List.append_assoc, List.cons_append,
        List.nil_append] at hrf hrt ⊢
      rw [hrf, hrt]
      constructor
      · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
        · exact ⟨false :: y, by simp [hy], by simpa [interleaveFalse, List.append_assoc] using h⟩
        · exact ⟨true :: y, by simp [hy], by simpa [interleaveFalse, List.append_assoc] using h⟩
      · rintro ⟨y, hy, h⟩
        cases y with
        | nil => simp at hy
        | cons b ys =>
          have hys : ys.length = d := by simp at hy; exact hy
          cases b with
          | false => exact Or.inl ⟨ys, hys, by simpa [interleaveFalse, List.append_assoc] using h⟩
          | true => exact Or.inr ⟨ys, hys, by simpa [interleaveFalse, List.append_assoc] using h⟩
    | false =>
      simp only [evalAltBits, Bool.or_eq_true, Bool.and_eq_true]
      rw [hign_bit false, or_self, hign_bit true, or_self]
      have hrf := hrec false; have hrt := hrec true
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.append_assoc,
        List.cons_append, List.nil_append] at hrf hrt ⊢
      rw [hrf, hrt]
      constructor
      · rintro ⟨hf, ht⟩ y hy
        cases y with
        | nil => simp at hy
        | cons b ys =>
          have hys : ys.length = d := by simp at hy; exact hy
          cases b with
          | false => simpa [interleaveFalse, List.append_assoc] using hf ys hys
          | true => simpa [interleaveFalse, List.append_assoc] using ht ys hys
      · intro hall
        exact ⟨fun ys hys => by
            simpa [interleaveFalse, List.append_assoc] using hall (false :: ys) (by simp [hys]),
          fun ys hys => by
            simpa [interleaveFalse, List.append_assoc] using hall (true :: ys) (by simp [hys])⟩

/-- Helper: extracts the `i`-th `(2 * w + 1)`-bit block from `arg 1` and decodes its `w` bits. -/
def extractBlockProg (b : PolyBound) (i : Nat) : WordProg :=
  let blkLen := WordProg.append (.repUnary 2 (.polyUnary b (.arg 0))) (.const [false])
  let offset := WordProg.repUnary i blkLen
  let slice := WordProg.takeLen (.repUnary 2 (.polyUnary b (.arg 0)))
    (.dropLen offset (.arg 1))
  .everyOther slice

/-- Evaluating `extractBlockProg b i` on `[x, bits]` extracts the `i`-th decoded block. -/
theorem eval_extractBlockProg (A : Oracle) (maxLen fuel : Nat) (b : PolyBound) (i : Nat)
    (x bits : Word) (hf : 8 ≤ fuel) :
    evalProgFuel A maxLen fuel (extractBlockProg b i) [x, bits] =
      some (everyOther ((bits.drop (i * (2 * b.eval x.length + 1))).take (2 * b.eval x.length))) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 8 := ⟨fuel - 8, by omega⟩
  simp only [extractBlockProg, evalProgFuel, List.getD_cons_zero, List.getD_cons_succ,
    Option.map_some, List.length_append, List.length_replicate, List.length_singleton]

/-- Every `Σ_k^{P,A}` language lies in `PSPACE^A`. -/
theorem inSigmaP_subset_pspace (k : Nat) (A : Oracle) (L : Word → Bool)
    (hL : InSigmaP k A L) : InPSPACE A L := by
  rcases hL with ⟨M, hM⟩
  let extractArgs : List WordProg :=
    .arg 0 :: (List.range k).map (extractBlockProg M.bound)
  let simProg : WordProg :=
    .mapArgs extractArgs (.clamped (.polyUnary M.bound (.arg 0)) M.prog)
  let simBound : PolyBound :=
    (PolyBound.const (2 * k + 2)).mul (M.bound.add (PolyBound.const 20))
  refine ⟨⟨simProg, simBound⟩, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hM x]
  unfold OracleMachine.acceptsAlt
  set t := M.bound.eval x.length
  set s := simBound.eval x.length
  have hs_ge : k * (2 * t + 1) + 12 ≤ s ∧ t + 12 ≤ s := by
    have hmul := PolyBound.mul_ge_prod (PolyBound.const (2 * k + 2))
      (M.bound.add (PolyBound.const 20)) x.length
    have hadd := PolyBound.add_ge_sum M.bound (PolyBound.const 20) x.length
    have hc1 : (PolyBound.const (2 * k + 2)).eval x.length = 4 * k + 4 := by
      simp [PolyBound.const, PolyBound.eval]; omega
    have hc2 : (PolyBound.const 20).eval x.length = 40 := by
      simp [PolyBound.const, PolyBound.eval]
    dsimp only [s, simBound, t] at hmul hadd ⊢
    rw [hc1] at hmul; rw [hc2] at hadd
    constructor <;> nlinarith
  have hleaf : ∀ (bits : Word),
      evalProgBool A s s simProg [x, bits] =
        evalProgBool A t t M.prog
          (x :: (List.range k).map (fun i =>
            everyOther ((bits.drop (i * (2 * t + 1))).take (2 * t)))) := by
    intro bits
    obtain ⟨f, hfeq⟩ : ∃ f, s = f + 12 := ⟨s - 12, by omega⟩
    have hargs : evalProgList (fun q => evalProgFuel A s (f + 11) q [x, bits]) extractArgs =
        some (x :: (List.range k).map (fun i =>
          everyOther ((bits.drop (i * (2 * t + 1))).take (2 * t)))) := by
      dsimp only [extractArgs]
      simp only [evalProgList, evalProgFuel, List.getD_cons_zero]
      have hr := evalProgList_range_map (fun q => evalProgFuel A s (f + 11) q [x, bits])
        (extractBlockProg M.bound)
        (fun i => everyOther ((bits.drop (i * (2 * t + 1))).take (2 * t))) k (fun i _ => by
          simpa [t] using eval_extractBlockProg A s (f + 11) M.bound i x bits (by omega))
      rw [hr]
    have hcl := evalProgFuel_clamped_poly A s (f + 11) M.bound M.prog x
      ((List.range k).map (fun i => everyOther ((bits.drop (i * (2 * t + 1))).take (2 * t))))
      (by omega) (by omega)
    dsimp only [simProg]
    conv_lhs => unfold evalProgBool
    rw [show evalProgFuel A s s _ [x, bits] = evalProgFuel A s (f + 12) _ [x, bits] by
      exact congrArg (fun n => evalProgFuel A s n _ [x, bits]) hfeq]
    rw [evalProgFuel_mapArgs, hargs]
    dsimp only
    rw [hcl]
    cases evalProgBool A t t M.prog
      (x :: (List.range k).map (fun i =>
        everyOther ((bits.drop (i * (2 * t + 1))).take (2 * t)))) <;> rfl
  have htrail : ∀ (pref : Word) (pol : Bool) (rem : Nat),
      pref.length = k * (2 * t + 1) →
      evalAltBits A s s simProg x rem pol pref = evalProgBool A s s simProg [x, pref] := by
    intro pref pol rem hpref
    induction rem generalizing pref pol with
    | zero => rfl
    | succ rem ih =>
      have hstep_eq : ∀ (b : Bool),
          evalAltBits A s s simProg x rem (!pol) (pref ++ [b]) =
            evalProgBool A s s simProg [x, pref] := by
        intro b
        have hc : evalAltBits A s s simProg x rem (!pol) (pref ++ [b]) =
            evalAltBits A s s simProg x rem (!pol) pref := by
          apply evalAltBits_congr_bits
          intro suf _
          rw [hleaf, hleaf]
          congr 2
          apply List.map_congr_left
          intro i hi
          rw [List.mem_range] at hi
          have hle : i * (2 * t + 1) + 2 * t ≤ pref.length := by
            rw [hpref]
            have : (i + 1) * (2 * t + 1) ≤ k * (2 * t + 1) := Nat.mul_le_mul_right _ hi
            nlinarith
          rw [List.append_assoc, List.drop_append_of_le_length (by omega),
            List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega),
            List.take_append_of_le_length (by simp; omega)]
        rw [hc, ih pref (!pol) hpref]
      cases pol with
      | true =>
        simp only [Bool.not_true] at hstep_eq
        simp only [evalAltBits, hstep_eq false, hstep_eq true, Bool.or_self]
      | false =>
        simp only [Bool.not_false] at hstep_eq
        simp only [evalAltBits, hstep_eq false, hstep_eq true, Bool.and_self]
  have hblocks : ∀ (j : Nat) (pol : Bool) (acc : List Word) (pref : Word),
      acc.length + j = k →
      pref.length = acc.length * (2 * t + 1) →
      (∀ i, i < acc.length →
        everyOther ((pref.drop (i * (2 * t + 1))).take (2 * t)) = acc.getD i []) →
      (evalQuant t (fun ys => evalProgBool A t t M.prog (x :: ys)) j pol acc ↔
        evalAltBits A s s simProg x (j * (2 * t + 1) + (s - k * (2 * t + 1))) pol pref = true) := by
    intro j
    induction j with
    | zero =>
      intro pol acc pref hlen hplen hacc
      have hak : acc.length = k := by omega
      have hp : pref.length = k * (2 * t + 1) := by rw [hplen, hak]
      simp only [Nat.zero_mul, Nat.zero_add, evalQuant]
      rw [htrail pref pol (s - k * (2 * t + 1)) hp, hleaf]
      have hlist : (List.range k).map (fun i =>
          everyOther ((pref.drop (i * (2 * t + 1))).take (2 * t))) = acc := by
        apply List.ext_getElem
        · simp [hak]
        · intro i h1 _
          simp only [List.getElem_map, List.getElem_range]
          have hi : i < acc.length := by omega
          rw [hacc i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hlist]
    | succ j ihj =>
      intro pol acc pref hlen hplen hacc
      have hsplit : (j + 1) * (2 * t + 1) + (s - k * (2 * t + 1)) =
          2 * t + 1 + (j * (2 * t + 1) + (s - k * (2 * t + 1))) := by ring
      rw [hsplit]
      have hblk := evalAltBits_quant_block A s s simProg x pol t
        (j * (2 * t + 1) + (s - k * (2 * t + 1))) pref (by
          intro u v suf hu hv _ heq
          rw [hleaf, hleaf]
          congr 2
          apply List.map_congr_left
          intro i hi
          rw [List.mem_range] at hi
          by_cases hlt : i < acc.length
          · have hle : i * (2 * t + 1) + 2 * t ≤ pref.length := by
              rw [hplen]
              have : (i + 1) * (2 * t + 1) ≤ acc.length * (2 * t + 1) := Nat.mul_le_mul_right _ hlt
              nlinarith
            rw [List.append_assoc, List.append_assoc,
              List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp; omega),
              List.take_append_of_le_length (by simp; omega)]
          · by_cases heqi : i = acc.length
            · subst heqi
              rw [List.append_assoc, List.append_assoc, ← hplen, List.drop_left, List.drop_left,
                List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
                heq]
            · have hge : pref.length + (2 * t + 1) ≤ i * (2 * t + 1) := by
                rw [hplen]
                have : acc.length + 1 ≤ i := by omega
                have : (acc.length + 1) * (2 * t + 1) ≤ i * (2 * t + 1) :=
                  Nat.mul_le_mul_right _ this
                nlinarith
              have hlen1 : (pref ++ u).length = pref.length + (2 * t + 1) := by simp [hu]
              have hlen2 : (pref ++ v).length = pref.length + (2 * t + 1) := by simp [hv]
              have hd1 : (pref ++ u ++ suf).drop (i * (2 * t + 1)) =
                  suf.drop (i * (2 * t + 1) - (pref.length + (2 * t + 1))) := by
                rw [List.drop_append, hlen1, List.drop_eq_nil_of_le (by omega), List.nil_append]
              have hd2 : (pref ++ v ++ suf).drop (i * (2 * t + 1)) =
                  suf.drop (i * (2 * t + 1) - (pref.length + (2 * t + 1))) := by
                rw [List.drop_append, hlen2, List.drop_eq_nil_of_le (by omega), List.nil_append]
              rw [hd1, hd2])
      rw [hblk]
      have hstep_ih : ∀ (y : Word), y.length = t →
          (evalQuant t (fun ys => evalProgBool A t t M.prog (x :: ys)) j (!pol) (acc ++ [y]) ↔
            evalAltBits A s s simProg x (j * (2 * t + 1) + (s - k * (2 * t + 1))) (!pol)
              (pref ++ interleaveFalse y ++ [false]) = true) := by
        intro y hy
        apply ihj (!pol) (acc ++ [y]) (pref ++ interleaveFalse y ++ [false])
          (by simp; omega)
          (by simp [hplen, interleaveFalse_length, hy]; ring)
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < acc.length
        · have hle : i * (2 * t + 1) + 2 * t ≤ pref.length := by
            rw [hplen]
            have : (i + 1) * (2 * t + 1) ≤ acc.length * (2 * t + 1) := Nat.mul_le_mul_right _ hlt
            nlinarith
          rw [List.append_assoc, List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega), hacc i hlt]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · have heqi : i = acc.length := by omega
          subst heqi
          rw [List.append_assoc, ← hplen, List.drop_left,
            List.take_append_of_le_length (by rw [interleaveFalse_length, hy]),
            List.take_of_length_le (by rw [interleaveFalse_length, hy]),
            everyOther_interleaveFalse]
          simp [List.getD_eq_getElem?_getD]
      cases pol with
      | true =>
        simp only [evalQuant, ↓reduceIte, Bool.not_true]
        exact exists_congr (fun y => and_congr_right (fun hy => hstep_ih y hy))
      | false =>
        simp only [evalQuant, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact forall_congr' (fun y => imp_congr_right (fun hy => hstep_ih y hy))
  have hmain := hblocks k true [] [] (by simp) (by simp) (by simp)
  have hsum : k * (2 * t + 1) + (s - k * (2 * t + 1)) = s := by omega
  rwa [hsum] at hmain

/-- `PH^A ⊆ PSPACE^A`: every language in the relativized polynomial hierarchy lies in `PSPACE^A`. -/
theorem inPH_subset_pspace (A : Oracle) (L : Word → Bool) (hL : InPH A L) : InPSPACE A L := by
  rcases hL with ⟨k, hk⟩
  exact inSigmaP_subset_pspace k A L hk

/-- `PSPACE^A` is closed under complement. -/
theorem inPSPACE_compl (A : Oracle) (L : Word → Bool) (hL : InPSPACE A L) :
    InPSPACE A (fun x => !L x) := by
  rcases hL with ⟨M, hM⟩
  let dropFirst : WordProg :=
    .takeLen (.polyUnary M.bound (.arg 0)) (.dropLen (.const [false]) (.arg 1))
  let compProg : WordProg :=
    .notB (.mapArgs [.arg 0, dropFirst] (.clamped (.polyUnary M.bound (.arg 0)) M.prog))
  let compBound : PolyBound := M.bound.add (PolyBound.const 12)
  refine ⟨⟨compProg, compBound⟩, fun x => ?_⟩
  dsimp only
  rw [hM x]
  set s := M.bound.eval x.length
  set s' := compBound.eval x.length
  have hs : s + 12 ≤ s' := by
    have hadd := PolyBound.add_ge_sum M.bound (PolyBound.const 12) x.length
    have h12 : (PolyBound.const 12).eval x.length = 24 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [s, s', compBound] at hadd ⊢; omega
  have hleaf : ∀ (bits : Word),
      evalProgBool A s' s' compProg [x, bits] =
        !evalProgBool A s s M.prog [x, (bits.drop 1).take s] := by
    intro bits
    obtain ⟨f, hfeq⟩ : ∃ f, s' = f + 12 := ⟨s' - 12, by omega⟩
    have hcl := evalProgFuel_clamped_poly A s' (f + 10) M.bound M.prog x
      [(bits.drop 1).take s] (by omega) (by omega)
    have hargs : evalProgList (fun q => evalProgFuel A s' (f + 10) q [x, bits])
        [.arg 0, dropFirst] = some [x, (bits.drop 1).take s] := by
      dsimp only [dropFirst]
      simp only [evalProgList, evalProgFuel, List.getD_cons_zero, List.getD_cons_succ,
        Option.map_some, List.length_replicate, List.length_singleton, s]
    dsimp only [compProg]
    conv_lhs => unfold evalProgBool
    rw [show evalProgFuel A s' s' _ [x, bits] = evalProgFuel A s' (f + 12) _ [x, bits] by
      exact congrArg (fun n => evalProgFuel A s' n _ [x, bits]) hfeq]
    rw [evalProgFuel_notB, evalProgFuel_mapArgs, hargs]
    dsimp only
    rw [hcl]
    cases evalProgBool A s s M.prog [x, (bits.drop 1).take s] <;> rfl
  have htrail : ∀ (pref : Word) (pol : Bool) (rem : Nat),
      pref.length = s + 1 →
      evalAltBits A s' s' compProg x rem pol pref =
        !evalProgBool A s s M.prog [x, (pref.drop 1).take s] := by
    intro pref pol rem hpref
    induction rem generalizing pref pol with
    | zero => exact hleaf pref
    | succ rem ih =>
      have hstep_b : ∀ b : Bool,
          evalAltBits A s' s' compProg x rem (!pol) (pref ++ [b]) =
            !evalProgBool A s s M.prog [x, (pref.drop 1).take s] := by
        intro b
        have hc : evalAltBits A s' s' compProg x rem (!pol) (pref ++ [b]) =
            evalAltBits A s' s' compProg x rem (!pol) pref := by
          apply evalAltBits_congr_bits
          intro suf _
          rw [hleaf, hleaf]
          have h1 : ((pref ++ [b] ++ suf).drop 1).take s = (pref.drop 1).take s := by
            rw [List.append_assoc, List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp [hpref])]
          have h2 : ((pref ++ suf).drop 1).take s = (pref.drop 1).take s := by
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp [hpref])]
          rw [h1, h2]
        rw [hc, ih pref (!pol) hpref]
      cases pol with
      | true =>
        simp only [Bool.not_true] at hstep_b
        simp only [evalAltBits, hstep_b false, hstep_b true, Bool.or_self]
      | false =>
        simp only [Bool.not_false] at hstep_b
        simp only [evalAltBits, hstep_b false, hstep_b true, Bool.and_self]
  have hsim : ∀ (d : Nat) (pol : Bool) (b0 : Bool) (bits : Word),
      bits.length + d = s →
      evalAltBits A s' s' compProg x (d + (s' - (s + 1))) (!pol) (b0 :: bits) =
        !evalAltBits A s s M.prog x d pol bits := by
    intro d
    induction d with
    | zero =>
      intro pol b0 bits hlen
      simp only [Nat.zero_add, evalAltBits]
      rw [htrail (b0 :: bits) (!pol) (s' - (s + 1)) (by simp; omega)]
      have htake : ((b0 :: bits).drop 1).take s = bits := by
        simp [List.take_of_length_le (by omega : bits.length ≤ s)]
      rw [htake]
    | succ d ihd =>
      intro pol b0 bits hlen
      have hstep : (d + 1) + (s' - (s + 1)) = (d + (s' - (s + 1))) + 1 := by omega
      rw [hstep]
      cases pol with
      | true =>
        simp only [Bool.not_true, evalAltBits, Bool.not_or]
        have h0 := ihd false b0 (bits ++ [false]) (by simp; omega)
        have h1 := ihd false b0 (bits ++ [true]) (by simp; omega)
        simp only [Bool.not_false, List.cons_append] at h0 h1 ⊢
        rw [h0, h1]
      | false =>
        simp only [Bool.not_false, evalAltBits, Bool.not_and]
        have h0 := ihd true b0 (bits ++ [false]) (by simp; omega)
        have h1 := ihd true b0 (bits ++ [true]) (by simp; omega)
        simp only [Bool.not_true, List.cons_append] at h0 h1 ⊢
        rw [h0, h1]
  have hs'_eq : s' = (s + (s' - (s + 1))) + 1 := by omega
  have hrhs : evalAltBits A s' s' compProg x s' true [] =
      evalAltBits A s' s' compProg x ((s + (s' - (s + 1))) + 1) true [] := by
    conv_lhs => arg 6; rw [hs'_eq]
  rw [hrhs]
  simp only [evalAltBits, List.nil_append]
  have h0 := hsim s true false [] (by simp)
  have h1 := hsim s true true [] (by simp)
  simp only [Bool.not_true] at h0 h1
  rw [h0, h1, Bool.or_self]

/-- **Upward Collapse Step:** For `k ≥ 1`, if `Π_k^{P,A} ⊆ Σ_k^{P,A}`, then
`Σ_{k+1}^{P,A} ⊆ Σ_k^{P,A}` (merging the two outer existential blocks via `pairWord`). -/
theorem pi_subset_sigma_implies_sigma_succ_collapse {k : Nat} (hk : 1 ≤ k) (A : Oracle)
    (hcol : ∀ L : Word → Bool, InPiP k A L → InSigmaP k A L) :
    ∀ L : Word → Bool, InSigmaP (k + 1) A L → InSigmaP k A L := by
  intro L hL
  rcases hL with ⟨M, hM⟩
  -- Define the inner `Π_k` language `L'` on `u = pairWord x y₁`:
  let L' : Word → Bool := fun u =>
    let (x, y₁) := unpairWord u
    let t := M.bound.eval x.length
    decide (y₁.length = t) &&
      evalQuantBool t (fun ys => evalProgBool A t t M.prog (x :: y₁ :: ys)) k false []
  have hL'_pi : InPiP k A L' := by
    let tExpr := WordProg.polyUnary M.bound (.fst (.arg 0))
    let lenCheck := WordProg.eqWord (.repUnary 1 (.snd (.arg 0))) tExpr
    let innerArgs : List WordProg :=
      .fst (.arg 0) :: .snd (.arg 0) ::
        (List.range k).map (fun i => .takeLen tExpr (.arg (i + 1)))
    let piProg : WordProg :=
      .ite lenCheck (.mapArgs innerArgs (.clamped (.polyUnary M.bound (.arg 0)) M.prog)) (.const [])
    let piBound : PolyBound := M.bound.add (PolyBound.const 16)
    refine ⟨⟨piProg, piBound⟩, fun u => ?_⟩
    set x := (unpairWord u).1
    set y₁ := (unpairWord u).2
    set t := M.bound.eval x.length
    set t' := piBound.eval u.length
    have hx_le : x.length ≤ u.length := unpairWord_fst_length_le u
    have ht_le : t + 16 ≤ t' := by
      have hm := M.bound.mono hx_le
      have hadd := PolyBound.add_ge_sum M.bound (PolyBound.const 16) u.length
      have h16 : (PolyBound.const 16).eval u.length = 32 := by simp [PolyBound.const, PolyBound.eval]
      dsimp only [t, t', piBound] at hm hadd ⊢; omega
    have hL'_iff : L' u = true ↔ y₁.length = t ∧
        evalQuant t (fun ys => evalProgBool A t t M.prog (x :: y₁ :: ys)) k false [] := by
      dsimp only [L', x, y₁, t]
      rw [Bool.and_eq_true, decide_eq_true_eq, evalQuantBool_iff]
    rw [hL'_iff]
    unfold OracleMachine.acceptsAlt
    have hcongr : evalQuant t' (fun ys => evalProgBool A t' t' piProg (u :: ys)) k false [] ↔
        evalQuant t' (fun ys =>
          decide (y₁.length = t) &&
            evalProgBool A t t M.prog (x :: y₁ :: ys.map (·.take t))) k false [] := by
      apply evalQuant_congr t' k false []
      intro ys hy _
      obtain ⟨f, hfeq⟩ : ∃ f, t' = f + 16 := ⟨t' - 16, by omega⟩
      have hlen_eval : evalProgFuel A t' (f + 15) lenCheck (u :: ys) =
          some (if y₁.length = t then [true] else []) := by
        dsimp only [lenCheck, tExpr]
        simp only [evalProgFuel, List.getD_cons_zero, Option.map_some, one_mul]
        by_cases heq : y₁.length = t
        · simp [x, y₁, t, heq]
        · have hne : (List.replicate y₁.length true == List.replicate t true) = false := by
            rw [beq_eq_false_iff_ne]
            intro hrep
            exact heq (by simpa using congrArg List.length hrep)
          simp [x, y₁, t, heq, hne]
      have hargs_eval : evalProgList (fun q => evalProgFuel A t' (f + 14) q (u :: ys)) innerArgs =
          some (x :: y₁ :: ys.map (·.take t)) := by
        dsimp only [innerArgs]
        simp only [evalProgList, evalProgFuel, List.getD_cons_zero, Option.map_some]
        have hr := evalProgList_range_map (fun q => evalProgFuel A t' (f + 14) q (u :: ys))
          (fun i => WordProg.takeLen tExpr (.arg (i + 1)))
          (fun i => (ys.getD i []).take t) k (by
            intro i _
            dsimp only [tExpr]
            simp only [evalProgFuel, List.getD_cons_zero, Option.map_some,
              List.length_replicate, List.getD_cons_succ, x, t])
        rw [hr, range_map_getD_eq_take ys (·.take t) k (by omega), ← hy, List.take_length]
      have hcl := evalProgFuel_clamped_poly A t' (f + 14) M.bound M.prog x
        (y₁ :: ys.map (·.take t)) (by omega) (by omega)
      simp only [List.nil_append]
      dsimp only [piProg]
      conv_lhs => unfold evalProgBool
      rw [show evalProgFuel A t' t' _ (u :: ys) = evalProgFuel A t' (f + 16) _ (u :: ys) by
        exact congrArg (fun n => evalProgFuel A t' n _ (u :: ys)) hfeq]
      rw [evalProgFuel_ite, hlen_eval]
      by_cases heq : y₁.length = t
      · simp only [heq, ↓reduceIte, decide_true, Bool.true_and]
        rw [evalProgFuel_mapArgs, hargs_eval]
        dsimp only
        rw [hcl]
        cases evalProgBool A t t M.prog (x :: y₁ :: ys.map (·.take t)) <;> rfl
      · simp only [heq, ↓reduceIte, decide_false, Bool.false_and]
        simp [evalProgFuel]
    rw [hcongr, evalQuant_and_const, decide_eq_true_eq]
    exact and_congr_right (fun _ => by
      simpa [List.map_nil] using
        (evalQuant_take_prefix (by omega : t ≤ t')
          (fun ys => evalProgBool A t t M.prog (x :: y₁ :: ys)) k false []).symm)
  -- Apply `hcol` to get a `Σ_k` machine `E` for `L'`, and merge `∃ y₁ ∃ z₁` into `∃ w₁`:
  rcases hcol L' hL'_pi with ⟨E, hE⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let pPair : PolyBound := (PolyBound.linear 2 1).add M.bound
  let pZ : PolyBound := E.bound.comp pPair
  let pW : PolyBound := ((PolyBound.const 4).mul (M.bound.add pZ)).add (PolyBound.const 24)
  -- Unpack `w₁ = pairWord y₁ (pairWord z₁ pad)` via `y₁ = fst (arg 1)`, `z₁ = fst (snd (arg 1))`:
  let y1Expr := WordProg.fst (.arg 1)
  let z1Expr := WordProg.fst (.snd (.arg 1))
  let uExpr := WordProg.pair (.arg 0) y1Expr
  let tzExpr := WordProg.polyUnary E.bound uExpr
  let chkY := WordProg.eqWord (.repUnary 1 y1Expr) (.polyUnary M.bound (.arg 0))
  let chkZ := WordProg.eqWord (.repUnary 1 z1Expr) tzExpr
  let mergedArgs : List WordProg :=
    uExpr :: z1Expr :: (List.range k').map (fun i => .takeLen tzExpr (.arg (i + 2)))
  let mergedProg : WordProg :=
    .ite chkY (.ite chkZ (.mapArgs mergedArgs (.clamped (.polyUnary E.bound (.arg 0)) E.prog))
      (.const [])) (.const [])
  refine ⟨⟨mergedProg, pW⟩, fun x => ?_⟩
  rw [hM x]
  unfold OracleMachine.acceptsAlt
  set t := M.bound.eval x.length
  set W := pW.eval x.length
  have hW_ge : ∀ (y₁ : Word), y₁.length = t →
      let u := pairWord x y₁
      let tz := E.bound.eval u.length
      2 * t + 2 * tz + 2 ≤ W ∧ tz + 20 ≤ W ∧ t + 20 ≤ W := by
    intro y₁ hy₁ u tz
    have hu : u.length ≤ pPair.eval x.length := by
      have hlin := PolyBound.linear_ge 2 1 x.length
      have hadd := PolyBound.add_ge_sum (PolyBound.linear 2 1) M.bound x.length
      dsimp only [u, pPair, t] at hadd ⊢
      rw [pairWord_length, hy₁]; omega
    have htz : tz ≤ pZ.eval x.length :=
      le_trans (E.bound.mono hu) (PolyBound.comp_ge E.bound pPair x.length)
    have hmul := PolyBound.mul_ge_prod (PolyBound.const 4) (M.bound.add pZ) x.length
    have hadd1 := PolyBound.add_ge_sum M.bound pZ x.length
    have hadd2 := PolyBound.add_ge_sum ((PolyBound.const 4).mul (M.bound.add pZ))
      (PolyBound.const 24) x.length
    have hc4 : (PolyBound.const 4).eval x.length = 8 := by simp [PolyBound.const, PolyBound.eval]
    have hc24 : (PolyBound.const 24).eval x.length = 48 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [W, pW, t] at hmul hadd1 hadd2 ⊢
    rw [hc4] at hmul; rw [hc24] at hadd2
    refine ⟨by omega, by omega, by omega⟩
  -- Rewrite LHS via `L'` and `E`:
  have hlhs : evalQuant t (fun ys => evalProgBool A t t M.prog (x :: ys)) (k' + 2) true [] ↔
      ∃ y₁ : Word, y₁.length = t ∧
        ∃ z₁ : Word, z₁.length = E.bound.eval (pairWord x y₁).length ∧
          evalQuant (E.bound.eval (pairWord x y₁).length)
            (fun zs => evalProgBool A (E.bound.eval (pairWord x y₁).length)
              (E.bound.eval (pairWord x y₁).length) E.prog (pairWord x y₁ :: z₁ :: zs))
            k' false [] := by
    have hstep1 : evalQuant t (fun ys => evalProgBool A t t M.prog (x :: ys)) (k' + 2) true [] ↔
        ∃ y₁ : Word, y₁.length = t ∧
          evalQuant t (fun ys => evalProgBool A t t M.prog (x :: ys)) (k' + 1) false [y₁] := by
      rfl
    rw [hstep1]
    apply exists_congr; intro y₁
    apply and_congr_right; intro hy₁
    have hL'_eq : L' (pairWord x y₁) = true ↔
        evalQuant t (fun ys => evalProgBool A t t M.prog (x :: y₁ :: ys)) (k' + 1) false [] := by
      dsimp only [L']
      rw [unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq, evalQuantBool_iff]
      simp [hy₁, t]
    rw [evalQuant_cons_acc, ← hL'_eq, hE (pairWord x y₁)]
    unfold OracleMachine.acceptsAlt
    have hstep2 : evalQuant (E.bound.eval (pairWord x y₁).length)
        (fun zs => evalProgBool A (E.bound.eval (pairWord x y₁).length)
          (E.bound.eval (pairWord x y₁).length) E.prog (pairWord x y₁ :: zs)) (k' + 1) true [] ↔
        ∃ z₁ : Word, z₁.length = E.bound.eval (pairWord x y₁).length ∧
          evalQuant (E.bound.eval (pairWord x y₁).length)
            (fun zs => evalProgBool A (E.bound.eval (pairWord x y₁).length)
              (E.bound.eval (pairWord x y₁).length) E.prog (pairWord x y₁ :: zs)) k' false [z₁] := by
      rfl
    rw [hstep2]
    exact exists_congr (fun z₁ => and_congr_right (fun _ => evalQuant_cons_acc _ _ z₁ k' false []))
  rw [hlhs]
  -- Evaluate `mergedProg` on any `(w₁, zs)` with `zs.length = k'`:
  have hmerged_eval : ∀ (w₁ : Word) (zs : List Word), zs.length = k' →
      let y₁ := (unpairWord w₁).1
      let z₁ := (unpairWord (unpairWord w₁).2).1
      let u := pairWord x y₁
      let tz := E.bound.eval u.length
      evalProgBool A W W mergedProg (x :: w₁ :: zs) =
        (decide (y₁.length = t) && decide (z₁.length = tz) &&
          evalProgBool A tz tz E.prog (u :: z₁ :: zs.map (·.take tz))) := by
    intro w₁ zs hzs y₁ z₁ u tz
    have hW24 : 24 ≤ W := by
      have hadd := PolyBound.add_ge_sum ((PolyBound.const 4).mul (M.bound.add pZ))
        (PolyBound.const 24) x.length
      have hc24 : (PolyBound.const 24).eval x.length = 48 := by simp [PolyBound.const, PolyBound.eval]
      dsimp only [W, pW] at hadd ⊢; omega
    obtain ⟨f, hfeq⟩ : ∃ f, W = f + 20 := ⟨W - 20, by omega⟩
    have hchkY : evalProgFuel A W (f + 19) chkY (x :: w₁ :: zs) =
        some (if y₁.length = t then [true] else []) := by
      dsimp only [chkY, y1Expr]
      simp only [evalProgFuel, List.getD_cons_zero, List.getD_cons_succ, Option.map_some, one_mul]
      by_cases heq : y₁.length = t
      · simp [y₁, t, heq]
      · have hne : (List.replicate y₁.length true == List.replicate t true) = false := by
          rw [beq_eq_false_iff_ne]
          intro hrep; exact heq (by simpa using congrArg List.length hrep)
        simp [y₁, t, heq, hne]
    dsimp only [mergedProg]
    conv_lhs => unfold evalProgBool
    rw [show evalProgFuel A W W _ (x :: w₁ :: zs) = evalProgFuel A W (f + 20) _ (x :: w₁ :: zs) by
      exact congrArg (fun n => evalProgFuel A W n _ (x :: w₁ :: zs)) hfeq]
    rw [evalProgFuel_ite, hchkY]
    by_cases hy : y₁.length = t
    · simp only [hy, ↓reduceIte, decide_true, Bool.true_and]
      have ⟨_, htzW, _⟩ := hW_ge y₁ hy
      have hchkZ : evalProgFuel A W (f + 18) chkZ (x :: w₁ :: zs) =
          some (if z₁.length = tz then [true] else []) := by
        dsimp only [chkZ, z1Expr, tzExpr, uExpr, y1Expr]
        simp only [evalProgFuel, List.getD_cons_zero, List.getD_cons_succ, Option.map_some, one_mul]
        by_cases heq : z₁.length = tz
        · simp [z₁, tz, u, y₁, heq]
        · have hne : (List.replicate z₁.length true == List.replicate tz true) = false := by
            rw [beq_eq_false_iff_ne]
            intro hrep; exact heq (by simpa using congrArg List.length hrep)
          simp [z₁, tz, u, y₁, heq, hne]
      rw [evalProgFuel_ite, hchkZ]
      by_cases hz : z₁.length = tz
      · simp only [hz, ↓reduceIte, decide_true, Bool.true_and]
        have hargs : evalProgList (fun q => evalProgFuel A W (f + 17) q (x :: w₁ :: zs)) mergedArgs =
            some (u :: z₁ :: zs.map (·.take tz)) := by
          dsimp only [mergedArgs, uExpr, y1Expr, z1Expr]
          simp only [evalProgList, evalProgFuel, List.getD_cons_zero, List.getD_cons_succ,
            Option.map_some]
          have hr := evalProgList_range_map
            (fun q => evalProgFuel A W (f + 17) q (x :: w₁ :: zs))
            (fun i => WordProg.takeLen tzExpr (.arg (i + 2)))
            (fun i => (zs.getD i []).take tz) k' (by
              intro i _
              dsimp only [tzExpr, uExpr, y1Expr]
              simp only [evalProgFuel, List.getD_cons_zero, List.getD_cons_succ, Option.map_some,
                List.length_replicate, tz, u, y₁])
          rw [hr, range_map_getD_eq_take zs (·.take tz) k' (by omega), ← hzs, List.take_length]
        have htzW' : E.bound.eval u.length + 20 ≤ W := htzW
        have hcl := evalProgFuel_clamped_poly A W (f + 17) E.bound E.prog u
          (z₁ :: zs.map (·.take tz)) (by omega) (by omega)
        rw [evalProgFuel_mapArgs, hargs]
        dsimp only
        rw [hcl]
        cases evalProgBool A tz tz E.prog (u :: z₁ :: zs.map (·.take tz)) <;> rfl
      · simp only [hz, ↓reduceIte, decide_false, Bool.false_and]
        simp [evalProgFuel]
    · simp only [hy, ↓reduceIte, decide_false, Bool.false_and]
      simp [evalProgFuel]
  -- Now match the outer `∃ w₁` with `∃ y₁ ∃ z₁`:
  have hstep3 : evalQuant W (fun ys => evalProgBool A W W mergedProg (x :: ys)) (k' + 1) true [] ↔
      ∃ w₁ : Word, w₁.length = W ∧
        evalQuant W (fun ys => evalProgBool A W W mergedProg (x :: ys)) k' false [w₁] := by
    rfl
  rw [hstep3]
  constructor
  · rintro ⟨y₁, hy₁, z₁, hz₁, hinner⟩
    have hpack : 2 * t + 2 * E.bound.eval (pairWord x y₁).length + 2 ≤ W ∧
        E.bound.eval (pairWord x y₁).length + 20 ≤ W ∧ t + 20 ≤ W := hW_ge y₁ hy₁
    let pad := List.replicate (W - (2 * t + 2 * E.bound.eval (pairWord x y₁).length + 2)) false
    let w₁ := pairWord y₁ (pairWord z₁ pad)
    have hw₁_len : w₁.length = W := by
      have hp1 : 2 * t + 2 * E.bound.eval (pairWord x y₁).length + 2 ≤ W := hpack.1
      have hlen : w₁.length = 2 * y₁.length + (2 * z₁.length + pad.length + 1) + 1 := by
        dsimp only [w₁]
        rw [pairWord_length, pairWord_length]
      rw [hlen, hy₁, hz₁]
      have hpad : pad.length = W - (2 * t + 2 * E.bound.eval (pairWord x y₁).length + 2) :=
        List.length_replicate
      rw [hpad]
      omega
    have hu1 : (unpairWord w₁).1 = y₁ := by simp [w₁, unpairWord_pairWord]
    have hu2 : (unpairWord (unpairWord w₁).2).1 = z₁ := by simp [w₁, unpairWord_pairWord]
    refine ⟨w₁, hw₁_len, ?_⟩
    rw [evalQuant_cons_acc]
    have hcongr : evalQuant W (fun zs => evalProgBool A W W mergedProg (x :: w₁ :: zs)) k' false [] ↔
        evalQuant W (fun zs => evalProgBool A (E.bound.eval (pairWord x y₁).length)
          (E.bound.eval (pairWord x y₁).length) E.prog
          (pairWord x y₁ :: z₁ :: zs.map (·.take (E.bound.eval (pairWord x y₁).length))))
          k' false [] := by
      apply evalQuant_congr W k' false []
      intro zs hzs _
      have hev := hmerged_eval w₁ zs hzs
      simp only [hu1, hu2, hy₁, hz₁, decide_true, Bool.true_and] at hev
      simpa [List.nil_append] using hev
    rw [hcongr]
    have htzW : E.bound.eval (pairWord x y₁).length ≤ W := by
      have h2 := hpack.2.1; omega
    simpa [List.map_nil] using
      (evalQuant_take_prefix htzW
        (fun zs => evalProgBool A (E.bound.eval (pairWord x y₁).length)
          (E.bound.eval (pairWord x y₁).length) E.prog (pairWord x y₁ :: z₁ :: zs))
        k' false []).mpr hinner
  · rintro ⟨w₁, _, hinner⟩
    let y₁ := (unpairWord w₁).1
    let z₁ := (unpairWord (unpairWord w₁).2).1
    let u := pairWord x y₁
    let tz := E.bound.eval u.length
    rw [evalQuant_cons_acc] at hinner
    have hcongr : evalQuant W (fun zs => evalProgBool A W W mergedProg (x :: w₁ :: zs)) k' false [] ↔
        evalQuant W (fun zs =>
          (decide (y₁.length = t) && decide (z₁.length = tz)) &&
          evalProgBool A tz tz E.prog (u :: z₁ :: zs.map (·.take tz))) k' false [] := by
      apply evalQuant_congr W k' false []
      intro zs hzs _
      simpa [List.nil_append] using hmerged_eval w₁ zs hzs
    rw [hcongr, evalQuant_and_const, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hinner
    rcases hinner with ⟨⟨hy₁, hz₁⟩, hq⟩
    have hpack : 2 * t + 2 * tz + 2 ≤ W ∧ tz + 20 ≤ W ∧ t + 20 ≤ W := hW_ge y₁ hy₁
    have htzW : tz ≤ W := by have h2 := hpack.2.1; omega
    refine ⟨y₁, hy₁, z₁, hz₁, ?_⟩
    simpa [List.map_nil] using
      (evalQuant_take_prefix htzW
        (fun zs => evalProgBool A tz tz E.prog (u :: z₁ :: zs)) k' false []).mp hq

/-- **Upward Collapse Theorem (for `k ≥ 1`):**
If `Σ_k^{P,A} = Π_k^{P,A}` (even `Π_k^{P,A} ⊆ Σ_k^{P,A}`), then for every `j ≥ k`,
`Σ_j^{P,A} = Π_j^{P,A} = Σ_k^{P,A}` and `PH^A = Σ_k^{P,A}`. -/
theorem sigma_eq_pi_implies_upward_collapse {k : Nat} (hk : 1 ≤ k) (A : Oracle)
    (hcol : ∀ L : Word → Bool, InPiP k A L → InSigmaP k A L) :
    (∀ j : Nat, k ≤ j →
      (∀ L : Word → Bool, InSigmaP j A L ↔ InSigmaP k A L) ∧
      (∀ L : Word → Bool, InPiP j A L ↔ InSigmaP k A L)) ∧
    (∀ L : Word → Bool, InPH A L ↔ InSigmaP k A L) := by
  have hpi_eq : ∀ L : Word → Bool, InPiP k A L ↔ InSigmaP k A L := by
    intro L
    refine ⟨hcol L, fun hS => ?_⟩
    rw [inPiP_iff_compl_inSigmaP]
    exact hcol (fun x => !L x) ((inSigmaP_iff_compl_inPiP k A L).mp hS)
  have hstep : ∀ d : Nat,
      (∀ L : Word → Bool, InSigmaP (k + d) A L ↔ InSigmaP k A L) ∧
      (∀ L : Word → Bool, InPiP (k + d) A L ↔ InSigmaP k A L) := by
    intro d
    induction d with
    | zero => exact ⟨fun _ => Iff.rfl, hpi_eq⟩
    | succ d ih =>
      have hpi_kd : ∀ L : Word → Bool, InPiP (k + d) A L → InSigmaP (k + d) A L :=
        fun L hL => (ih.1 L).mpr ((ih.2 L).mp hL)
      have hsig_succ : ∀ L : Word → Bool, InSigmaP (k + d + 1) A L ↔ InSigmaP k A L := by
        intro L
        constructor
        · intro h
          exact (ih.1 L).mp (pi_subset_sigma_implies_sigma_succ_collapse (by omega) A hpi_kd L h)
        · intro h
          exact inSigmaP_mono (by omega) A L h
      have hpi_succ : ∀ L : Word → Bool, InPiP (k + d + 1) A L ↔ InSigmaP k A L := by
        intro L
        rw [inPiP_iff_compl_inSigmaP, hsig_succ, ← hpi_eq, inPiP_iff_compl_inSigmaP]
        simp
      exact ⟨hsig_succ, hpi_succ⟩
  constructor
  · intro j hkj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact hstep d
  · intro L
    constructor
    · rintro ⟨j, hj⟩
      by_cases hkj : k ≤ j
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
        exact (hstep d).1 L |>.mp hj
      · exact inSigmaP_mono (by omega) A L hj
    · intro hL
      exact ⟨k, hL⟩

/-- If `Σ_k^{P,A} = Σ_{k+1}^{P,A}` (for any `k ≥ 0`), then `Σ_k^{P,A} = Π_k^{P,A}` and the entire
hierarchy collapses to level `k` (`∀ j ≥ k, Σ_j = Π_j = Σ_k ∧ PH = Σ_k`). -/
theorem sigma_eq_succ_implies_collapse (k : Nat) (A : Oracle)
    (heq : ∀ L : Word → Bool, InSigmaP (k + 1) A L → InSigmaP k A L) :
    (∀ L : Word → Bool, InSigmaP k A L ↔ InPiP k A L) ∧
    (∀ j : Nat, k ≤ j →
      (∀ L : Word → Bool, InSigmaP j A L ↔ InSigmaP k A L) ∧
      (∀ L : Word → Bool, InPiP j A L ↔ InSigmaP k A L)) ∧
    (∀ L : Word → Bool, InPH A L ↔ InSigmaP k A L) := by
  have hpi : ∀ L : Word → Bool, InPiP k A L → InSigmaP k A L :=
    fun L hL => heq L (inPiP_subset_sigma_succ k A L hL)
  have hsig_pi : ∀ L : Word → Bool, InSigmaP k A L ↔ InPiP k A L := fun L =>
    ⟨fun h => (inPiP_iff_compl_inSigmaP k A L).mpr
      (hpi (fun x => !L x) ((inSigmaP_iff_compl_inPiP k A L).mp h)), hpi L⟩
  cases k with
  | zero =>
    have hpi1 : ∀ L : Word → Bool, InPiP 1 A L → InSigmaP 1 A L := by
      intro L hL
      rw [inPiP_iff_compl_inSigmaP] at hL
      have h0 : InSigmaP 0 A (fun x => !L x) := heq _ hL
      have h0' : InSigmaP 0 A L := by
        have hp : InPiP 0 A L := (inPiP_iff_compl_inSigmaP 0 A L).mpr h0
        exact (inSigmaP_zero_iff_inPiP_zero A L).mpr hp
      exact inSigmaP_subset_succ 0 A L h0'
    have h1 := sigma_eq_pi_implies_upward_collapse (k := 1) (le_refl 1) A hpi1
    refine ⟨hsig_pi, ?_, ?_⟩
    · intro j _
      cases j with
      | zero => exact ⟨fun _ => Iff.rfl, fun L => (inSigmaP_zero_iff_inPiP_zero A L).symm⟩
      | succ m =>
        have hm := h1.1 (m + 1) (by omega)
        exact ⟨fun L => (hm.1 L).trans ⟨heq L, inSigmaP_subset_succ 0 A L⟩,
          fun L => (hm.2 L).trans ⟨heq L, inSigmaP_subset_succ 0 A L⟩⟩
    · intro L
      exact (h1.2 L).trans ⟨heq L, inSigmaP_subset_succ 0 A L⟩
  | succ m =>
    have hup := sigma_eq_pi_implies_upward_collapse (k := m + 1) (by omega) A hpi
    exact ⟨hsig_pi, hup.1, hup.2⟩

/-- Predicate asserting that the relativized polynomial hierarchy `PH^A` has **exact collapse
depth `K`**: strictly ascending for every `j < K` (`Σ_j ⊊ Σ_{j+1}` and `Σ_j ≠ Π_j` for
`1 ≤ j < K`), and completely collapsed at and above `K` (`∀ j ≥ K, Σ_j = Π_j = Σ_K = PH^A`). -/
def HasExactPHDepth (A : Oracle) (K : Nat) : Prop :=
  (∀ j : Nat, j < K → ∃ L : Word → Bool, InSigmaP (j + 1) A L ∧ ¬ InSigmaP j A L) ∧
  (∀ j : Nat, 1 ≤ j → j < K → ∃ L : Word → Bool, InSigmaP j A L ∧ ¬ InPiP j A L) ∧
  (∀ j : Nat, K ≤ j →
    (∀ L : Word → Bool, InSigmaP j A L ↔ InSigmaP K A L) ∧
    (∀ L : Word → Bool, InPiP j A L ↔ InSigmaP K A L)) ∧
  (∀ L : Word → Bool, InPH A L ↔ InSigmaP K A L)

/-- **Exact-Depth Frontier Theorem:**
For any `k ≥ 1`, if `Σ_k^{P,A} ≠ Π_k^{P,A}` (witnessed by `L_sep ∈ Σ_k^{P,A} \ Π_k^{P,A}`) AND
`PSPACE^A ⊆ Σ_{k+1}^{P,A}`, then `PH^A` has **exact collapse depth `k + 1`**
(`P^A = Σ_0 ⊊ Σ_1 ⊊ ... ⊊ Σ_k ⊊ Σ_{k+1} = Π_{k+1} = PH^A = PSPACE^A`). -/
theorem hasExactPHDepth_of_frontier {k : Nat} (hk : 1 ≤ k) (A : Oracle)
    (hsep : ∃ L : Word → Bool, InSigmaP k A L ∧ ¬ InPiP k A L)
    (hcol : ∀ L : Word → Bool, InPSPACE A L → InSigmaP (k + 1) A L) :
    HasExactPHDepth A (k + 1) ∧
    (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP (k + 1) A L) := by
  have hpspace_iff : ∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP (k + 1) A L :=
    fun L => ⟨hcol L, inSigmaP_subset_pspace (k + 1) A L⟩
  have hpi_col : ∀ L : Word → Bool, InPiP (k + 1) A L → InSigmaP (k + 1) A L := by
    intro L hL
    have hcomp : InSigmaP (k + 1) A (fun x => !L x) := (inPiP_iff_compl_inSigmaP _ A L).mp hL
    have hps : InPSPACE A (fun x => !L x) := inSigmaP_subset_pspace (k + 1) A _ hcomp
    have hps' : InPSPACE A L := by
      have h := inPSPACE_compl A (fun x => !L x) hps
      simpa using h
    exact hcol L hps'
  have hup := sigma_eq_pi_implies_upward_collapse (k := k + 1) (by omega) A hpi_col
  have hsep_below : ∀ j : Nat, 1 ≤ j → j ≤ k →
      ∃ L : Word → Bool, InSigmaP j A L ∧ ¬ InPiP j A L := by
    intro j hj1 hjk
    by_contra hno
    push Not at hno
    have hpi_j : ∀ L : Word → Bool, InPiP j A L → InSigmaP j A L := by
      intro L hL
      have hS := (inPiP_iff_compl_inSigmaP j A L).mp hL
      have hP := hno (fun x => !L x) hS
      simpa [inPiP_iff_compl_inSigmaP] using hP
    have hup_j := sigma_eq_pi_implies_upward_collapse hj1 A hpi_j
    rcases hsep with ⟨L, hLS, hLP⟩
    exact hLP ((hup_j.1 k hjk).2 L |>.mpr ((hup_j.1 k hjk).1 L |>.mp hLS))
  have hstrict : ∀ j : Nat, j < k + 1 →
      ∃ L : Word → Bool, InSigmaP (j + 1) A L ∧ ¬ InSigmaP j A L := by
    intro j hj
    by_contra hno
    push Not at hno
    have hcol_j := sigma_eq_succ_implies_collapse j A hno
    rcases hsep with ⟨L, hLS, hLP⟩
    have hjk : j ≤ k := by omega
    exact hLP ((hcol_j.2.1 k hjk).2 L |>.mpr ((hcol_j.2.1 k hjk).1 L |>.mp hLS))
  exact ⟨⟨hstrict, fun j hj1 hj => hsep_below j hj1 (by omega), hup.1, hup.2⟩, hpspace_iff⟩


/-! ## Section 6: Circuit-to-Oracle Correspondence (`ValDT`, `AltCircuit`, & `Π_k` Compilation) -/

/-- Adaptive value-returning oracle decision tree querying words in `Word`. -/
inductive ValDT (α : Type*) where
  -- Constant output leaf.
  | leaf (val : α)
  -- Adaptive oracle query branching on `A q = false` (`lo`) vs `A q = true` (`hi`).
  | branch (q : Word) (lo hi : ValDT α)

/-- Evaluates a `ValDT` against an oracle `A`. -/
def ValDT.eval {α : Type*} (A : Oracle) : ValDT α → α
  | .leaf v => v
  | .branch q lo hi => if A q then hi.eval A else lo.eval A

/-- Maximum number of adaptive oracle queries along any root-to-leaf path. -/
def ValDT.depth {α : Type*} : ValDT α → Nat
  | .leaf _ => 0
  | .branch _ lo hi => max lo.depth hi.depth + 1

/-- Predicate stating that every query word in a `ValDT` satisfies `P`. -/
def ValDT.allQueries {α : Type*} (P : Word → Prop) : ValDT α → Prop
  | .leaf _ => True
  | .branch q lo hi => P q ∧ lo.allQueries P ∧ hi.allQueries P

/-- Monadic bind on `ValDT` (sequential composition of adaptive oracle trees). -/
def ValDT.bind {α β : Type*} : ValDT α → (α → ValDT β) → ValDT β
  | .leaf v, f => f v
  | .branch q lo hi, f => .branch q (lo.bind f) (hi.bind f)

/-- Functorial map on `ValDT`. -/
def ValDT.map {α β : Type*} (f : α → β) : ValDT α → ValDT β
  | .leaf v => .leaf (f v)
  | .branch q lo hi => .branch q (lo.map f) (hi.map f)

/-- Evaluation of `ValDT.bind` composes leaf evaluation. -/
theorem ValDT.eval_bind {α β : Type*} (A : Oracle) (t : ValDT α) (f : α → ValDT β) :
    (t.bind f).eval A = (f (t.eval A)).eval A := by
  induction t with
  | leaf v => rfl
  | branch q lo hi ihlo ihhi =>
    simp only [ValDT.bind, ValDT.eval]; cases A q <;> simp [ihlo, ihhi]

/-- Evaluation of `ValDT.map` commutes with `f`. -/
theorem ValDT.eval_map {α β : Type*} (A : Oracle) (f : α → β) (t : ValDT α) :
    (t.map f).eval A = f (t.eval A) := by
  induction t with
  | leaf v => rfl
  | branch q lo hi ihlo ihhi =>
    simp only [ValDT.map, ValDT.eval]; cases A q <;> simp [ihlo, ihhi]

/-- Depth bound for `ValDT.bind` when every continuation tree has depth `≤ d`. -/
theorem ValDT.depth_bind_le {α β : Type*} (t : ValDT α) (f : α → ValDT β) {d : Nat}
    (hf : ∀ a, (f a).depth ≤ d) : (t.bind f).depth ≤ t.depth + d := by
  induction t with
  | leaf v => simpa [ValDT.bind, ValDT.depth] using hf v
  | branch q lo hi ihlo ihhi => simp only [ValDT.bind, ValDT.depth]; omega

/-- Depth of `ValDT.map` equals the depth of the original tree. -/
theorem ValDT.depth_map {α β : Type*} (f : α → β) (t : ValDT α) :
    (t.map f).depth = t.depth := by
  induction t with
  | leaf v => rfl
  | branch q lo hi ihlo ihhi => simp [ValDT.map, ValDT.depth, ihlo, ihhi]

/-- `ValDT.allQueries` is preserved by `ValDT.bind`. -/
theorem ValDT.allQueries_bind {α β : Type*} {P : Word → Prop} {t : ValDT α} {f : α → ValDT β}
    (ht : t.allQueries P) (hf : ∀ a, (f a).allQueries P) : (t.bind f).allQueries P := by
  induction t with
  | leaf v => exact hf v
  | branch q lo hi ihlo ihhi => exact ⟨ht.1, ihlo ht.2.1, ihhi ht.2.2⟩

/-- `ValDT.allQueries` is preserved by `ValDT.map`. -/
theorem ValDT.allQueries_map {α β : Type*} {P : Word → Prop} (f : α → β) {t : ValDT α}
    (ht : t.allQueries P) : (t.map f).allQueries P := by
  induction t with
  | leaf v => trivial
  | branch q lo hi ihlo ihhi => exact ⟨ht.1, ihlo ht.2.1, ihhi ht.2.2⟩

/-- Binary `Option Word` combinator on `ValDT`. -/
def ValDT.binOpt (op : Word → Word → Word) (t₁ t₂ : ValDT (Option Word)) : ValDT (Option Word) :=
  t₁.bind fun
    | none => .leaf none
    | some w₁ => t₂.map fun
        | none => none
        | some w₂ => some (op w₁ w₂)

/-- Soundness, depth, and query-predicate preservation for `ValDT.binOpt`. -/
theorem ValDT.binOpt_spec (op : Word → Word → Word) {t₁ t₂ : ValDT (Option Word)}
    {e₁ e₂ : Oracle → Option Word} {d₁ d₂ : Nat} {P : Word → Prop}
    (h₁ : (∀ A, t₁.eval A = e₁ A) ∧ t₁.depth ≤ d₁ ∧ t₁.allQueries P)
    (h₂ : (∀ A, t₂.eval A = e₂ A) ∧ t₂.depth ≤ d₂ ∧ t₂.allQueries P) :
    (∀ A, (ValDT.binOpt op t₁ t₂).eval A =
      match e₁ A, e₂ A with | some w₁, some w₂ => some (op w₁ w₂) | _, _ => none) ∧
    (ValDT.binOpt op t₁ t₂).depth ≤ d₁ + d₂ ∧
    (ValDT.binOpt op t₁ t₂).allQueries P := by
  refine ⟨fun A => ?_, ?_, ?_⟩
  · simp only [ValDT.binOpt, ValDT.eval_bind, h₁.1 A]
    cases e₁ A with
    | none => rfl
    | some w₁ => simp only [ValDT.eval_map, h₂.1 A]; cases e₂ A <;> rfl
  · have h := ValDT.depth_bind_le t₁ (fun
        | none => .leaf none
        | some w₁ => t₂.map fun | none => none | some w₂ => some (op w₁ w₂))
      (d := d₂) (fun a => by
        cases a with
        | none => exact Nat.zero_le _
        | some _ => rw [ValDT.depth_map]; exact h₂.2.1)
    exact le_trans h (Nat.add_le_add_right h₁.2.1 d₂)
  · exact ValDT.allQueries_bind h₁.2.2 (fun a => by
      cases a with
      | none => trivial
      | some _ => exact ValDT.allQueries_map _ h₂.2.2)

/-- Syntactic upper bound on the adaptive oracle query depth of `WordProg` at fuel `f`. -/
def WordProg.dtDepthBound : WordProg → Nat → Nat
  | .const _, _ => 0
  | .arg _, _ => 0
  | .pair p₁ p₂, f => p₁.dtDepthBound f + p₂.dtDepthBound f
  | .fst p, f => p.dtDepthBound f
  | .snd p, f => p.dtDepthBound f
  | .append p₁ p₂, f => p₁.dtDepthBound f + p₂.dtDepthBound f
  | .takeLen p₁ p₂, f => p₁.dtDepthBound f + p₂.dtDepthBound f
  | .dropLen p₁ p₂, f => p₁.dtDepthBound f + p₂.dtDepthBound f
  | .repUnary _ p, f => p.dtDepthBound f
  | .polyUnary _ p, f => p.dtDepthBound f
  | .everyOther p, f => p.dtDepthBound f
  | .eqWord p₁ p₂, f => p₁.dtDepthBound f + p₂.dtDepthBound f
  | .isAllTrue p, f => p.dtDepthBound f
  | .notB p, f => p.dtDepthBound f
  | .ite pc pt pe, f => pc.dtDepthBound f + max (pt.dtDepthBound f) (pe.dtDepthBound f)
  | .query pa, f => pa.dtDepthBound f + 1
  | .mapArgs args body, f => dtDepthBoundList args f + body.dtDepthBound f
  | .clamped pcap body, f => pcap.dtDepthBound f + body.dtDepthBound f
  | .iter pb pi ps, f => pb.dtDepthBound f + pi.dtDepthBound f + f * ps.dtDepthBound f
where
  -- Sum of `dtDepthBound` over a list of argument programs.
  dtDepthBoundList : List WordProg → Nat → Nat
    | [], _ => 0
    | p :: ps, f => p.dtDepthBound f + dtDepthBoundList ps f

/-- Combined monotonicity and polynomial domination of `WordProg.dtDepthBound`. -/
theorem WordProg.dtDepthBound_props (p : WordProg) :
    (∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → p.dtDepthBound f₁ ≤ p.dtDepthBound f₂) ∧
    (∃ pb : PolyBound, ∀ f : Nat, p.dtDepthBound f ≤ pb.eval f) := by
  have hrec : ∀ (n : Nat),
      (∀ q : WordProg, encodeWordProg q = n →
        (∀ {f₁ f₂}, f₁ ≤ f₂ → q.dtDepthBound f₁ ≤ q.dtDepthBound f₂) ∧
        (∃ pb : PolyBound, ∀ f, q.dtDepthBound f ≤ pb.eval f)) ∧
      (∀ qs : List WordProg, encodeWordProg.encodeWordProgList qs = n →
        (∀ {f₁ f₂}, f₁ ≤ f₂ →
          WordProg.dtDepthBound.dtDepthBoundList qs f₁ ≤
            WordProg.dtDepthBound.dtDepthBoundList qs f₂) ∧
        (∃ pb : PolyBound, ∀ f, WordProg.dtDepthBound.dtDepthBoundList qs f ≤ pb.eval f)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hlt : ∀ tag x, tag ≥ 1 → Nat.pair tag x = n → x < n := by
        intro tag x ht h; rw [← h]; unfold Nat.pair; split_ifs <;> nlinarith
      have hbin : ∀ {a b : Nat}, Nat.pair a b < n →
          ∀ {p₁ p₂ : WordProg}, encodeWordProg p₁ = a → encodeWordProg p₂ = b →
          (∀ {f₁ f₂}, f₁ ≤ f₂ →
            p₁.dtDepthBound f₁ + p₂.dtDepthBound f₁ ≤ p₁.dtDepthBound f₂ + p₂.dtDepthBound f₂) ∧
          (∃ pb : PolyBound, ∀ f, p₁.dtDepthBound f + p₂.dtDepthBound f ≤ pb.eval f) := by
        intro a b hab p₁ p₂ h₁ h₂
        have s1 := (ih _ (lt_of_le_of_lt (Nat.left_le_pair a b) hab)).1 p₁ h₁
        have s2 := (ih _ (lt_of_le_of_lt (Nat.right_le_pair a b) hab)).1 p₂ h₂
        obtain ⟨b₁, hb₁⟩ := s1.2; obtain ⟨b₂, hb₂⟩ := s2.2
        exact ⟨fun hf => Nat.add_le_add (s1.1 hf) (s2.1 hf),
          ⟨b₁.add b₂, fun f => le_trans (Nat.add_le_add (hb₁ f) (hb₂ f)) (b₁.add_ge_sum b₂ f)⟩⟩
      constructor
      · intro q hq
        cases q with
        | const _ => exact ⟨fun _ => le_refl 0, PolyBound.const 0, fun _ => Nat.zero_le _⟩
        | arg _ => exact ⟨fun _ => le_refl 0, PolyBound.const 0, fun _ => Nat.zero_le _⟩
        | pair p₁ p₂ => exact hbin (hlt 2 _ (by omega) hq) rfl rfl
        | fst p => exact (ih _ (hlt 3 _ (by omega) hq)).1 p rfl
        | snd p => exact (ih _ (hlt 4 _ (by omega) hq)).1 p rfl
        | append p₁ p₂ => exact hbin (hlt 5 _ (by omega) hq) rfl rfl
        | takeLen p₁ p₂ => exact hbin (hlt 6 _ (by omega) hq) rfl rfl
        | dropLen p₁ p₂ => exact hbin (hlt 7 _ (by omega) hq) rfl rfl
        | repUnary _ p =>
          exact (ih _ (lt_of_le_of_lt (Nat.right_le_pair _ _) (hlt 8 _ (by omega) hq))).1 p rfl
        | polyUnary _ p =>
          exact (ih _ (lt_of_le_of_lt (Nat.right_le_pair _ _) (hlt 9 _ (by omega) hq))).1 p rfl
        | everyOther p => exact (ih _ (hlt 10 _ (by omega) hq)).1 p rfl
        | eqWord p₁ p₂ => exact hbin (hlt 11 _ (by omega) hq) rfl rfl
        | isAllTrue p => exact (ih _ (hlt 12 _ (by omega) hq)).1 p rfl
        | notB p => exact (ih _ (hlt 13 _ (by omega) hq)).1 p rfl
        | ite pc pt pe =>
          have ha := hlt 14 _ (by omega) hq
          have hr := lt_of_le_of_lt (Nat.right_le_pair _ _) ha
          have sc := (ih _ (lt_of_le_of_lt (Nat.left_le_pair _ _) ha)).1 pc rfl
          have st := (ih _ (lt_of_le_of_lt (Nat.left_le_pair _ _) hr)).1 pt rfl
          have se := (ih _ (lt_of_le_of_lt (Nat.right_le_pair _ _) hr)).1 pe rfl
          obtain ⟨bc, hbc⟩ := sc.2; obtain ⟨bt, hbt⟩ := st.2; obtain ⟨be, hbe⟩ := se.2
          refine ⟨fun hf => Nat.add_le_add (sc.1 hf) (max_le_max (st.1 hf) (se.1 hf)),
            bc.add (bt.add be), fun f => ?_⟩
          have hm : max (pt.dtDepthBound f) (pe.dtDepthBound f) ≤ (bt.add be).eval f :=
            max_le (le_trans (hbt f) (le_trans (Nat.le_add_right _ _) (bt.add_ge_sum be f)))
              (le_trans (hbe f) (le_trans (Nat.le_add_left _ _) (bt.add_ge_sum be f)))
          exact le_trans (Nat.add_le_add (hbc f) hm) (bc.add_ge_sum _ f)
        | query pa =>
          have sa := (ih _ (hlt 15 _ (by omega) hq)).1 pa rfl
          obtain ⟨ba, hba⟩ := sa.2
          refine ⟨fun hf => Nat.add_le_add_right (sa.1 hf) 1, ba.add (PolyBound.const 1), fun f => ?_⟩
          have h1 : 1 ≤ (PolyBound.const 1).eval f := by simp [PolyBound.const, PolyBound.eval]
          exact le_trans (Nat.add_le_add (hba f) h1) (ba.add_ge_sum _ f)
        | mapArgs args body =>
          have ha := hlt 16 _ (by omega) hq
          have s1 := (ih _ (lt_of_le_of_lt (Nat.left_le_pair _ _) ha)).2 args rfl
          have s2 := (ih _ (lt_of_le_of_lt (Nat.right_le_pair _ _) ha)).1 body rfl
          obtain ⟨b₁, hb₁⟩ := s1.2; obtain ⟨b₂, hb₂⟩ := s2.2
          exact ⟨fun hf => Nat.add_le_add (s1.1 hf) (s2.1 hf),
            b₁.add b₂, fun f => le_trans (Nat.add_le_add (hb₁ f) (hb₂ f)) (b₁.add_ge_sum b₂ f)⟩
        | clamped pcap body => exact hbin (hlt 17 _ (by omega) hq) rfl rfl
        | iter pb pi ps =>
          have ha := hlt 18 _ (by omega) hq
          have hr := lt_of_le_of_lt (Nat.right_le_pair _ _) ha
          have sb := (ih _ (lt_of_le_of_lt (Nat.left_le_pair _ _) ha)).1 pb rfl
          have si := (ih _ (lt_of_le_of_lt (Nat.left_le_pair _ _) hr)).1 pi rfl
          have ss := (ih _ (lt_of_le_of_lt (Nat.right_le_pair _ _) hr)).1 ps rfl
          obtain ⟨bb, hbb⟩ := sb.2; obtain ⟨bi, hbi⟩ := si.2; obtain ⟨bs, hbs⟩ := ss.2
          refine ⟨fun hf => Nat.add_le_add (Nat.add_le_add (sb.1 hf) (si.1 hf))
              (Nat.mul_le_mul hf (ss.1 hf)),
            (bb.add bi).add ((PolyBound.linear 1 0).mul bs), fun f => ?_⟩
          have hf1 : f ≤ (PolyBound.linear 1 0).eval f := by simpa using PolyBound.linear_ge 1 0 f
          have h1 := le_trans (Nat.add_le_add (hbb f) (hbi f)) (bb.add_ge_sum bi f)
          have h2 := le_trans (Nat.mul_le_mul hf1 (hbs f)) ((PolyBound.linear 1 0).mul_ge_prod bs f)
          exact le_trans (Nat.add_le_add h1 h2) ((bb.add bi).add_ge_sum _ f)
      · intro qs hqs
        cases qs with
        | nil => exact ⟨fun _ => le_refl 0, PolyBound.const 0, fun _ => Nat.zero_le _⟩
        | cons a as =>
          simp only [encodeWordProg.encodeWordProgList] at hqs
          have hl : encodeWordProg a < n := by
            have := Nat.left_le_pair (encodeWordProg a) (encodeWordProg.encodeWordProgList as); omega
          have hr : encodeWordProg.encodeWordProgList as < n := by
            have := Nat.right_le_pair (encodeWordProg a) (encodeWordProg.encodeWordProgList as); omega
          have s1 := (ih _ hl).1 a rfl; have s2 := (ih _ hr).2 as rfl
          obtain ⟨b₁, hb₁⟩ := s1.2; obtain ⟨b₂, hb₂⟩ := s2.2
          exact ⟨fun hf => Nat.add_le_add (s1.1 hf) (s2.1 hf),
            b₁.add b₂, fun f => le_trans (Nat.add_le_add (hb₁ f) (hb₂ f)) (b₁.add_ge_sum b₂ f)⟩
  exact (hrec (encodeWordProg p)).1 p rfl

/-- Helper compiling a list of `WordProg`s into a single `ValDT (Option (List Word))`. -/
def compileProgListDT (compileOne : WordProg → ValDT (Option Word)) :
    List WordProg → ValDT (Option (List Word))
  | [] => .leaf (some [])
  | p :: ps =>
    (compileOne p).bind fun
      | none => .leaf none
      | some w =>
        (compileProgListDT compileOne ps).map fun
          | none => none
          | some ws => some (w :: ws)

/-- Compiles `evalProgFuel A maxLen fuel p env` into an oracle-independent `ValDT (Option Word)`
whose queries all have length `≤ maxLen` and whose depth is `≤ p.dtDepthBound fuel`. -/
def compileProgDT (maxLen : Nat) : Nat → WordProg → List Word → ValDT (Option Word)
  | 0, _, _ => .leaf none
  | fuel + 1, p, env =>
    match p with
    | .const w => .leaf (some w)
    | .arg i => .leaf (some (env.getD i []))
    | .pair p₁ p₂ => ValDT.binOpt pairWord (compileProgDT maxLen fuel p₁ env) (compileProgDT maxLen fuel p₂ env)
    | .fst p₁ => (compileProgDT maxLen fuel p₁ env).map (·.map fun w => (unpairWord w).1)
    | .snd p₁ => (compileProgDT maxLen fuel p₁ env).map (·.map fun w => (unpairWord w).2)
    | .append p₁ p₂ => ValDT.binOpt (· ++ ·) (compileProgDT maxLen fuel p₁ env) (compileProgDT maxLen fuel p₂ env)
    | .takeLen pn p₁ => ValDT.binOpt (fun wn w₁ => w₁.take wn.length)
        (compileProgDT maxLen fuel pn env) (compileProgDT maxLen fuel p₁ env)
    | .dropLen pn p₁ => ValDT.binOpt (fun wn w₁ => w₁.drop wn.length)
        (compileProgDT maxLen fuel pn env) (compileProgDT maxLen fuel p₁ env)
    | .repUnary k p₁ =>
      (compileProgDT maxLen fuel p₁ env).map (·.map fun w => List.replicate (k * w.length) true)
    | .polyUnary b p₁ =>
      (compileProgDT maxLen fuel p₁ env).map (·.map fun w => List.replicate (b.eval w.length) true)
    | .everyOther p₁ => (compileProgDT maxLen fuel p₁ env).map (·.map everyOther)
    | .eqWord p₁ p₂ => ValDT.binOpt (fun w₁ w₂ => if w₁ == w₂ then [true] else [])
        (compileProgDT maxLen fuel p₁ env) (compileProgDT maxLen fuel p₂ env)
    | .isAllTrue p₁ =>
      (compileProgDT maxLen fuel p₁ env).map (·.map fun w => if w.all (· == true) then [true] else [])
    | .notB p₁ =>
      (compileProgDT maxLen fuel p₁ env).map (·.map fun w => if w.isEmpty then [true] else [])
    | .ite pc pt pe =>
      (compileProgDT maxLen fuel pc env).bind fun
        | none => .leaf none
        | some [] => compileProgDT maxLen fuel pe env
        | some (_ :: _) => compileProgDT maxLen fuel pt env
    | .query pa =>
      (compileProgDT maxLen fuel pa env).bind fun
        | none => .leaf none
        | some addr =>
          if addr.length ≤ maxLen then .branch addr (.leaf (some [])) (.leaf (some [true]))
          else .leaf none
    | .mapArgs args body =>
      (compileProgListDT (fun q => compileProgDT maxLen fuel q env) args).bind fun
        | none => .leaf none
        | some env' => compileProgDT maxLen fuel body env'
    | .clamped pcap body =>
      (compileProgDT maxLen fuel pcap env).bind fun
        | none => .leaf none
        | some wcap =>
          let cap := wcap.length
          if cap ≤ fuel ∧ cap ≤ maxLen then
            (compileProgDT cap cap body env).map fun
              | some (_ :: _) => some [true]
              | _ => some []
          else .leaf none
    | .iter pbound pinit pstep =>
      (compileProgDT maxLen fuel pbound env).bind fun
        | none => .leaf none
        | some wb =>
          (compileProgDT maxLen fuel pinit env).bind fun
            | none => .leaf none
            | some w0 =>
              let rec loopDT : Nat → Nat → Word → ValDT (Option Word)
                | 0, _, acc => .leaf (some acc)
                | _ + 1, 0, _ => .leaf none
                | rem + 1, f + 1, acc =>
                  (compileProgDT maxLen f pstep (acc :: env)).bind fun
                    | none => .leaf none
                    | some acc' => loopDT rem f acc'
              loopDT wb.length fuel w0

/-- Helper: `compileProgListDT` soundness, depth bound, and query-length bound. -/
theorem compileProgListDT_spec (fDT : WordProg → ValDT (Option Word))
    (fEval : Oracle → WordProg → Option Word) (f : Nat) {P : Word → Prop}
    (hf : ∀ p, (∀ A, (fDT p).eval A = fEval A p) ∧ (fDT p).depth ≤ p.dtDepthBound f ∧
      (fDT p).allQueries P) :
    ∀ ps : List WordProg,
      (∀ A, (compileProgListDT fDT ps).eval A = evalProgList (fEval A) ps) ∧
      (compileProgListDT fDT ps).depth ≤ WordProg.dtDepthBound.dtDepthBoundList ps f ∧
      (compileProgListDT fDT ps).allQueries P
  | [] => ⟨fun _ => rfl, le_refl 0, trivial⟩
  | p :: ps => by
    obtain ⟨he1, hd1, hq1⟩ := hf p
    obtain ⟨he2, hd2, hq2⟩ := compileProgListDT_spec fDT fEval f hf ps
    refine ⟨fun A => ?_, ?_, ?_⟩
    · simp only [compileProgListDT, evalProgList, ValDT.eval_bind, he1 A]
      cases fEval A p with
      | none => rfl
      | some w => simp only [ValDT.eval_map, he2 A]; cases evalProgList (fEval A) ps <;> rfl
    · simp only [compileProgListDT, WordProg.dtDepthBound.dtDepthBoundList]
      have h := ValDT.depth_bind_le (fDT p)
        (fun
          | none => .leaf none
          | some w => (compileProgListDT fDT ps).map fun | none => none | some ws => some (w :: ws))
        (d := WordProg.dtDepthBound.dtDepthBoundList ps f) (fun a => by
          cases a with
          | none => exact Nat.zero_le _
          | some _ => rw [ValDT.depth_map]; exact hd2)
      exact le_trans h (Nat.add_le_add_right hd1 _)
    · exact ValDT.allQueries_bind hq1 (fun a => by
        cases a with
        | none => trivial
        | some _ => exact ValDT.allQueries_map _ hq2)

/-- Soundness, depth bound, and query-length bound of `compileProgDT`. -/
theorem compileProgDT_spec :
    ∀ (fuel maxLen : Nat) (p : WordProg) (env : List Word),
      (∀ A : Oracle, (compileProgDT maxLen fuel p env).eval A = evalProgFuel A maxLen fuel p env) ∧
      (compileProgDT maxLen fuel p env).depth ≤ p.dtDepthBound fuel ∧
      (compileProgDT maxLen fuel p env).allQueries (fun w => w.length ≤ maxLen) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro maxLen p env
    cases fuel with
    | zero =>
      exact ⟨fun _ => by simp [compileProgDT, evalProgFuel, ValDT.eval],
        by simp [compileProgDT, ValDT.depth], by simp [compileProgDT, ValDT.allQueries]⟩
    | succ f =>
      have ihf := fun q e => ih f (Nat.lt_succ_self f) maxLen q e
      have hmono := fun q => (WordProg.dtDepthBound_props q).1 (by omega : f ≤ f + 1)
      have hun : ∀ (op : Word → Word) (p₁ : WordProg),
          (∀ A, ((compileProgDT maxLen f p₁ env).map (·.map op)).eval A =
            (evalProgFuel A maxLen f p₁ env).map op) ∧
          ((compileProgDT maxLen f p₁ env).map (·.map op)).depth ≤ p₁.dtDepthBound (f + 1) ∧
          ((compileProgDT maxLen f p₁ env).map (·.map op)).allQueries (fun w => w.length ≤ maxLen) := by
        intro op p₁
        obtain ⟨he1, hd1, hq1⟩ := ihf p₁ env
        exact ⟨fun A => by simp [ValDT.eval_map, he1 A],
          by rw [ValDT.depth_map]; exact le_trans hd1 (hmono p₁), ValDT.allQueries_map _ hq1⟩
      have hbin : ∀ (op : Word → Word → Word) (p₁ p₂ : WordProg),
          (∀ A, (ValDT.binOpt op (compileProgDT maxLen f p₁ env)
            (compileProgDT maxLen f p₂ env)).eval A =
            match evalProgFuel A maxLen f p₁ env, evalProgFuel A maxLen f p₂ env with
            | some w₁, some w₂ => some (op w₁ w₂)
            | _, _ => none) ∧
          (ValDT.binOpt op (compileProgDT maxLen f p₁ env)
            (compileProgDT maxLen f p₂ env)).depth ≤
            p₁.dtDepthBound (f + 1) + p₂.dtDepthBound (f + 1) ∧
          (ValDT.binOpt op (compileProgDT maxLen f p₁ env)
            (compileProgDT maxLen f p₂ env)).allQueries (fun w => w.length ≤ maxLen) := by
        intro op p₁ p₂
        obtain ⟨he1, hd1, hq1⟩ := ihf p₁ env
        obtain ⟨he2, hd2, hq2⟩ := ihf p₂ env
        exact ValDT.binOpt_spec op ⟨he1, le_trans hd1 (hmono p₁), hq1⟩
          ⟨he2, le_trans hd2 (hmono p₂), hq2⟩
      cases p with
      | const _ | arg _ =>
        exact ⟨fun _ => by simp [compileProgDT, evalProgFuel, ValDT.eval],
          by simp [compileProgDT, ValDT.depth], by simp [compileProgDT, ValDT.allQueries]⟩
      | pair p₁ p₂ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using hbin pairWord p₁ p₂
      | fst p₁ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using hun (· |> unpairWord |>.1) p₁
      | snd p₁ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using hun (· |> unpairWord |>.2) p₁
      | append p₁ p₂ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using hbin (· ++ ·) p₁ p₂
      | takeLen pn p₁ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using
          hbin (fun wn w₁ => w₁.take wn.length) pn p₁
      | dropLen pn p₁ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using
          hbin (fun wn w₁ => w₁.drop wn.length) pn p₁
      | repUnary k p₁ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using
          hun (fun w => List.replicate (k * w.length) true) p₁
      | polyUnary b p₁ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using
          hun (fun w => List.replicate (b.eval w.length) true) p₁
      | everyOther p₁ => simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using hun everyOther p₁
      | eqWord p₁ p₂ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using
          hbin (fun w₁ w₂ => if w₁ == w₂ then [true] else []) p₁ p₂
      | isAllTrue p₁ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using
          hun (fun w => if w.all (· == true) then [true] else []) p₁
      | notB p₁ =>
        simpa only [compileProgDT, evalProgFuel, WordProg.dtDepthBound] using
          hun (fun w => if w.isEmpty then [true] else []) p₁
      | ite pc pt pe =>
        obtain ⟨hec, hdc, hqc⟩ := ihf pc env; obtain ⟨het, hdt, hqt⟩ := ihf pt env
        obtain ⟨hee, hde, hqe⟩ := ihf pe env
        refine ⟨fun A => ?_, ?_, ?_⟩
        · simp only [compileProgDT, evalProgFuel, ValDT.eval_bind, hec A]
          cases evalProgFuel A maxLen f pc env with
          | none => rfl
          | some w => cases w with | nil => exact hee A | cons _ _ => exact het A
        · simp only [compileProgDT, WordProg.dtDepthBound]
          have h1 := ValDT.depth_bind_le (compileProgDT maxLen f pc env)
            (fun | none => .leaf none | some [] => compileProgDT maxLen f pe env
                 | some (_ :: _) => compileProgDT maxLen f pt env)
            (d := max (pt.dtDepthBound f) (pe.dtDepthBound f)) fun a => by
              cases a with
              | none => exact Nat.zero_le _
              | some w => cases w with
                | nil => exact le_trans hde (le_max_right _ _)
                | cons _ _ => exact le_trans hdt (le_max_left _ _)
          exact le_trans h1 (Nat.add_le_add (le_trans hdc (hmono pc)) (max_le_max (hmono pt) (hmono pe)))
        · simp only [compileProgDT]
          exact ValDT.allQueries_bind hqc fun a => by
            cases a with | none => trivial | some w => cases w <;> assumption
      | query pa =>
        obtain ⟨hea, hda, hqa⟩ := ihf pa env
        refine ⟨fun A => ?_, ?_, ?_⟩
        · simp only [compileProgDT, evalProgFuel, ValDT.eval_bind, hea A]
          cases evalProgFuel A maxLen f pa env with
          | none => rfl
          | some addr =>
            dsimp only
            by_cases hle : addr.length ≤ maxLen
            · simp only [hle, ↓reduceIte, ValDT.eval]; cases A addr <;> rfl
            · simp [hle, ValDT.eval]
        · simp only [compileProgDT, WordProg.dtDepthBound]
          have h1 := ValDT.depth_bind_le (compileProgDT maxLen f pa env)
            (fun | none => .leaf none
                 | some addr => if addr.length ≤ maxLen then
                     .branch addr (.leaf (some [])) (.leaf (some [true])) else .leaf none)
            (d := 1) fun a => by
              cases a with | none => exact Nat.zero_le _ | some addr => dsimp only; split_ifs <;> simp [ValDT.depth]
          exact le_trans h1 (Nat.add_le_add_right (le_trans hda (hmono pa)) 1)
        · simp only [compileProgDT]
          exact ValDT.allQueries_bind hqa fun a => by
            cases a with
            | none => trivial
            | some addr => by_cases hle : addr.length ≤ maxLen <;> simp [hle, ValDT.allQueries]
      | mapArgs args body =>
        have hlSpec := compileProgListDT_spec (fun q => compileProgDT maxLen f q env)
          (fun A q => evalProgFuel A maxLen f q env) f (fun q => ihf q env) args
        refine ⟨fun A => ?_, ?_, ?_⟩
        · simp only [compileProgDT, evalProgFuel, ValDT.eval_bind, hlSpec.1 A]
          cases evalProgList (fun q => evalProgFuel A maxLen f q env) args with
          | none => rfl
          | some env' => exact (ihf body env').1 A
        · simp only [compileProgDT, WordProg.dtDepthBound]
          have h1 := ValDT.depth_bind_le
            (compileProgListDT (fun q => compileProgDT maxLen f q env) args)
            (fun | none => .leaf none | some env' => compileProgDT maxLen f body env')
            (d := body.dtDepthBound f) (fun a => by
              cases a with | none => exact Nat.zero_le _ | some env' => exact (ihf body env').2.1)
          have hml : WordProg.dtDepthBound.dtDepthBoundList args f ≤
              WordProg.dtDepthBound.dtDepthBoundList args (f + 1) := by
            clear h1 hlSpec
            induction args with
            | nil => exact le_refl 0
            | cons a as ihas => exact Nat.add_le_add (hmono a) ihas
          exact le_trans h1 (Nat.add_le_add (le_trans hlSpec.2.1 hml) (hmono body))
        · simp only [compileProgDT]
          exact ValDT.allQueries_bind hlSpec.2.2 (fun a => by
            cases a with | none => trivial | some env' => exact (ihf body env').2.2)
      | clamped pcap body =>
        obtain ⟨hec, hdc, hqc⟩ := ihf pcap env
        refine ⟨fun A => ?_, ?_, ?_⟩
        · simp only [compileProgDT, evalProgFuel, ValDT.eval_bind, hec A]
          cases evalProgFuel A maxLen f pcap env with
          | none => rfl
          | some wcap =>
            dsimp only
            by_cases hcap : wcap.length ≤ f ∧ wcap.length ≤ maxLen
            · simp only [hcap, and_self, ↓reduceIte, ValDT.eval_map,
                (ih wcap.length (by omega) wcap.length body env).1 A]
            · simp [hcap, ValDT.eval]
        · simp only [compileProgDT, WordProg.dtDepthBound]
          have h1 := ValDT.depth_bind_le (compileProgDT maxLen f pcap env)
            (fun | none => .leaf none
                 | some wcap =>
                   if wcap.length ≤ f ∧ wcap.length ≤ maxLen then
                     (compileProgDT wcap.length wcap.length body env).map fun
                       | some (_ :: _) => some [true] | _ => some []
                   else .leaf none)
            (d := body.dtDepthBound f) (fun a => by
              cases a with
              | none => exact Nat.zero_le _
              | some wcap =>
                by_cases hcap : wcap.length ≤ f ∧ wcap.length ≤ maxLen
                · simp only [hcap, and_self, ↓reduceIte, ValDT.depth_map]
                  exact le_trans (ih wcap.length (by omega) wcap.length body env).2.1
                    ((WordProg.dtDepthBound_props body).1 hcap.1)
                · simp [hcap, ValDT.depth])
          exact le_trans h1 (Nat.add_le_add (le_trans hdc (hmono pcap)) (hmono body))
        · simp only [compileProgDT]
          exact ValDT.allQueries_bind hqc (fun a => by
            cases a with
            | none => trivial
            | some wcap =>
              by_cases hcap : wcap.length ≤ f ∧ wcap.length ≤ maxLen
              · simp only [hcap, and_self, ↓reduceIte]
                apply ValDT.allQueries_map
                have hq := (ih wcap.length (by omega) wcap.length body env).2.2
                have hweaken : ∀ {α} (t : ValDT α),
                    t.allQueries (fun w => w.length ≤ wcap.length) →
                    t.allQueries (fun w => w.length ≤ maxLen) := by
                  intro α t; induction t with
                  | leaf _ => intro _; trivial
                  | branch q lo hi ihlo ihhi =>
                    rintro ⟨hq0, hlo, hhi⟩; exact ⟨le_trans hq0 hcap.2, ihlo hlo, ihhi hhi⟩
                exact hweaken _ hq
              · simp [hcap, ValDT.allQueries])
      | iter pb pi ps =>
        obtain ⟨heb, hdb, hqb⟩ := ihf pb env
        obtain ⟨hei, hdi, hqi⟩ := ihf pi env
        have hloop : ∀ rem g acc, g ≤ f →
            (∀ A : Oracle, (compileProgDT.loopDT maxLen env ps rem g acc).eval A =
              evalProgFuel.loop A maxLen env ps rem g acc) ∧
            (compileProgDT.loopDT maxLen env ps rem g acc).depth ≤ g * ps.dtDepthBound f ∧
            (compileProgDT.loopDT maxLen env ps rem g acc).allQueries (fun w => w.length ≤ maxLen) := by
          intro rem
          induction rem with
          | zero =>
            intro g acc _
            exact ⟨fun _ => by simp [compileProgDT.loopDT, evalProgFuel.loop, ValDT.eval],
              by simp [compileProgDT.loopDT, ValDT.depth],
              by simp [compileProgDT.loopDT, ValDT.allQueries]⟩
          | succ rem ihrem =>
            intro g acc hg
            cases g with
            | zero =>
              exact ⟨fun _ => by simp [compileProgDT.loopDT, evalProgFuel.loop, ValDT.eval],
                by simp [compileProgDT.loopDT, ValDT.depth],
                by simp [compileProgDT.loopDT, ValDT.allQueries]⟩
            | succ g0 =>
              obtain ⟨hes, hds, hqs⟩ := ih g0 (by omega) maxLen ps (acc :: env)
              refine ⟨fun A => ?_, ?_, ?_⟩
              · simp only [compileProgDT.loopDT, evalProgFuel.loop, ValDT.eval_bind, hes A]
                cases evalProgFuel A maxLen g0 ps (acc :: env) with
                | none => rfl
                | some acc' => exact (ihrem g0 acc' (by omega)).1 A
              · simp only [compileProgDT.loopDT]
                have h1 := ValDT.depth_bind_le (compileProgDT maxLen g0 ps (acc :: env))
                  (fun | none => .leaf none
                       | some acc' => compileProgDT.loopDT maxLen env ps rem g0 acc')
                  (d := g0 * ps.dtDepthBound f) (fun a => by
                    cases a with
                    | none => exact Nat.zero_le _
                    | some acc' => exact (ihrem g0 acc' (by omega)).2.1)
                have hds' : ps.dtDepthBound g0 ≤ ps.dtDepthBound f :=
                  (WordProg.dtDepthBound_props ps).1 (by omega)
                have h2 := le_trans h1 (Nat.add_le_add_right hds _)
                have h3 : ps.dtDepthBound g0 + g0 * ps.dtDepthBound f ≤
                    (g0 + 1) * ps.dtDepthBound f := by
                  rw [add_mul, one_mul]; omega
                exact le_trans h2 h3
              · simp only [compileProgDT.loopDT]
                exact ValDT.allQueries_bind hqs (fun a => by
                  cases a with
                  | none => trivial
                  | some acc' => exact (ihrem g0 acc' (by omega)).2.2)
        refine ⟨fun A => ?_, ?_, ?_⟩
        · simp only [compileProgDT, evalProgFuel, ValDT.eval_bind, heb A]
          cases evalProgFuel A maxLen f pb env with
          | none => rfl
          | some wb =>
            simp only [ValDT.eval_bind, hei A]
            cases evalProgFuel A maxLen f pi env with
            | none => rfl
            | some w0 => exact (hloop wb.length f w0 (le_refl _)).1 A
        · simp only [compileProgDT, WordProg.dtDepthBound]
          have h1 := ValDT.depth_bind_le (compileProgDT maxLen f pb env)
            (fun | none => .leaf none
                 | some wb => (compileProgDT maxLen f pi env).bind fun
                     | none => .leaf none
                     | some w0 => compileProgDT.loopDT maxLen env ps wb.length f w0)
            (d := pi.dtDepthBound f + f * ps.dtDepthBound f) (fun a => by
              cases a with
              | none => exact Nat.zero_le _
              | some wb =>
                have h2 := ValDT.depth_bind_le (compileProgDT maxLen f pi env)
                  (fun | none => .leaf none
                       | some w0 => compileProgDT.loopDT maxLen env ps wb.length f w0)
                  (d := f * ps.dtDepthBound f) (fun b => by
                    cases b with
                    | none => exact Nat.zero_le _
                    | some w0 => exact (hloop wb.length f w0 (le_refl _)).2.1)
                exact le_trans h2 (Nat.add_le_add_right hdi _))
          have hmul : f * ps.dtDepthBound f ≤ (f + 1) * ps.dtDepthBound (f + 1) :=
            Nat.mul_le_mul (Nat.le_succ f) (hmono ps)
          have h1' := le_trans h1 (Nat.add_le_add_right hdb _)
          have hsum := Nat.add_le_add (Nat.add_le_add (hmono pb) (hmono pi)) hmul
          omega
        · simp only [compileProgDT]
          exact ValDT.allQueries_bind hqb (fun a => by
            cases a with
            | none => trivial
            | some wb =>
              exact ValDT.allQueries_bind hqi (fun b => by
                cases b with
                | none => trivial
                | some w0 => exact (hloop wb.length f w0 (le_refl _)).2.2))

/-- A literal over variable universe `V` (`pos = true` for `v`, `pos = false` for `¬v`). -/
structure Lit (V : Type*) where
  -- Queried variable.
  var : V
  -- Polarity (`true` = positive, `false` = negated).
  pos : Bool
  deriving DecidableEq, Repr

/-- Evaluates a literal under assignment `α : V → Bool`. -/
def Lit.eval {V : Type*} (α : V → Bool) (l : Lit V) : Bool :=
  α l.var == l.pos

/-- Depth-`(d + 2)` alternating `AND/OR` circuit over variable universe `V` with top gate
polarity `p` (`true` = `OR`, `false` = `AND`).
At `d = 0`, a circuit is a list of clauses/terms (`DNF` if `p = true`, `CNF` if `p = false`). -/
abbrev AltCircuit (V : Type*) : Nat → Bool → Type _
  | 0, _ => List (List (Lit V))
  | d + 1, p => List (AltCircuit V d (!p))

/-- Evaluates a depth-`(d + 2)` alternating circuit under assignment `α : V → Bool`. -/
def AltCircuit.eval {V : Type*} (α : V → Bool) : (d : Nat) → (p : Bool) → AltCircuit V d p → Bool
  | 0, true, cs => cs.any (fun c => c.all (Lit.eval α))
  | 0, false, cs => cs.all (fun c => c.any (Lit.eval α))
  | d + 1, true, cs => cs.any (AltCircuit.eval α d false)
  | d + 1, false, cs => cs.all (AltCircuit.eval α d true)

/-- Number of depth-2 bottom leaves (`DNF`/`CNF` subformulas) in an `AltCircuit`. -/
def AltCircuit.bottomCount {V : Type*} : (d : Nat) → (p : Bool) → AltCircuit V d p → Nat
  | 0, _, _ => 1
  | d + 1, p, cs => (cs.map (AltCircuit.bottomCount d (!p))).sum

/-- Helper: `foldl max` bounds every element's value by `w`. -/
theorem foldl_max_le {α : Type*} (g : α → Nat) :
    ∀ (l : List α) (init w : Nat),
      init ≤ w → (∀ x ∈ l, g x ≤ w) →
      l.foldl (fun acc x => max acc (g x)) init ≤ w
  | [], _, _, hi, _ => hi
  | a :: as, init, w, hi, hall =>
    foldl_max_le g as (max init (g a)) w
      (max_le hi (hall a (List.mem_cons_self ..)))
      (fun x hx => hall x (List.mem_cons_of_mem a hx))

/-- Helper: `foldl max` dominates every element of `l`. -/
theorem foldl_max_ge {α : Type*} (g : α → Nat) :
    ∀ (l : List α) (init : Nat),
      init ≤ l.foldl (fun acc x => max acc (g x)) init ∧
      ∀ x ∈ l, g x ≤ l.foldl (fun acc y => max acc (g y)) init
  | [], init => ⟨le_refl init, by simp⟩
  | a :: as, init => by
    have ih := foldl_max_ge g as (max init (g a))
    refine ⟨le_trans (le_max_left _ _) ih.1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right _ _) ih.1
    · exact ih.2 x hx

/-- Maximum clause/term width across all bottom leaves in an `AltCircuit`. -/
def AltCircuit.maxWidth {V : Type*} : (d : Nat) → (p : Bool) → AltCircuit V d p → Nat
  | 0, _, cs => cs.foldl (fun acc c => max acc c.length) 0
  | d + 1, p, cs => cs.foldl (fun acc c => max acc (AltCircuit.maxWidth d (!p) c)) 0

/-- Predicate stating that every literal variable occurring in `C` satisfies `P`. -/
def AltCircuit.allVars {V : Type*} (P : V → Prop) : (d : Nat) → (p : Bool) → AltCircuit V d p → Prop
  | 0, _, cs => ∀ c ∈ cs, ∀ l ∈ c, P l.var
  | d + 1, p, cs => ∀ c ∈ cs, AltCircuit.allVars P d (!p) c

/-- Compiles a Boolean `ValDT Bool` into a list of terms (`pol = true`, DNF) or clauses
(`pol = false`, CNF). -/
def dtToClauses (pol : Bool) : ValDT Bool → List (List (Lit Word))
  | .leaf b => if b == pol then [[]] else []
  | .branch q lo hi =>
    (dtToClauses pol lo).map (fun c => ⟨q, !pol⟩ :: c) ++
    (dtToClauses pol hi).map (fun c => ⟨q, pol⟩ :: c)

/-- `dtToClauses pol t` evaluated at depth `0` agrees with `t.eval A` on every oracle `A`. -/
theorem dtToClauses_eval (pol : Bool) (t : ValDT Bool) (A : Oracle) :
    AltCircuit.eval A 0 pol (dtToClauses pol t) = t.eval A := by
  induction t with
  | leaf b => cases pol <;> cases b <;> rfl
  | branch q lo hi ihlo ihhi =>
    cases pol with
    | true =>
      simp only [AltCircuit.eval, dtToClauses, List.any_append, List.any_map, ValDT.eval,
        Bool.not_true, Function.comp_def, List.all_cons, Lit.eval] at ihlo ihhi ⊢
      cases A q <;> simp [ihlo, ihhi]
    | false =>
      simp only [AltCircuit.eval, dtToClauses, List.all_append, List.all_map, ValDT.eval,
        Bool.not_false, Function.comp_def, List.any_cons, Lit.eval] at ihlo ihhi ⊢
      cases A q <;> simp [ihlo, ihhi]

/-- Every clause/term in `dtToClauses pol t` has width `≤ t.depth` and queries only `P`-words. -/
theorem dtToClauses_width_and_queries (pol : Bool) {P : Word → Prop} (t : ValDT Bool)
    (hP : t.allQueries P) :
    ∀ c ∈ dtToClauses pol t, c.length ≤ t.depth ∧ ∀ l ∈ c, P l.var := by
  induction t with
  | leaf b =>
    intro c hc; simp only [dtToClauses] at hc
    split_ifs at hc with hb
    · simp only [List.mem_singleton] at hc; subst hc; exact ⟨le_refl 0, by simp⟩
    · simp at hc
  | branch q lo hi ihlo ihhi =>
    intro c hc
    simp only [dtToClauses, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
    · obtain ⟨hlen, hvars⟩ := ihlo hP.2.1 c₀ hc₀
      refine ⟨by simp only [List.length_cons, ValDT.depth]; omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact hP.1
      · exact hvars l hl
    · obtain ⟨hlen, hvars⟩ := ihhi hP.2.2 c₀ hc₀
      refine ⟨by simp only [List.length_cons, ValDT.depth]; omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact hP.1
      · exact hvars l hl

/-- Compiles a `k`-quantifier alternating `WordProg` computation (`k = d + 1`) into an exact
depth-`(d + 2)` alternating circuit `AltCircuit Word d pol`. -/
def compileQuantCircuit (w maxLen fuel : Nat) (prog : WordProg) (x : Word) :
    (d : Nat) → (pol : Bool) → List Word → AltCircuit Word d pol
  | 0, pol, acc =>
    ((wordsOfLen w).map fun y =>
      let dt := (compileProgDT maxLen fuel prog (x :: (acc ++ [y]))).map fun
        | some (_ :: _) => true | _ => false
      dtToClauses pol dt).flatten
  | d + 1, pol, acc =>
    (wordsOfLen w).map fun y =>
      compileQuantCircuit w maxLen fuel prog x d (!pol) (acc ++ [y])

/-- **Furst–Saxe–Sipser / Yao / Håstad / Ko Circuit-to-Oracle Correspondence:**
Every `(d + 1)`-alternating `WordProg` computation compiles into an exact depth-`(d + 2)`
alternating circuit with bottom leaf count `≤ (2 ^ w) ^ d`, bottom width `≤ prog.dtDepthBound fuel`,
and all queried words of length `≤ maxLen`. -/
theorem compileQuantCircuit_spec (w maxLen fuel : Nat) (prog : WordProg) (x : Word) :
    ∀ (d : Nat) (pol : Bool) (acc : List Word),
      let C := compileQuantCircuit w maxLen fuel prog x d pol acc
      (∀ A : Oracle, AltCircuit.eval A d pol C = true ↔
        evalQuant w (fun ys => evalProgBool A maxLen fuel prog (x :: ys)) (d + 1) pol acc) ∧
      AltCircuit.bottomCount d pol C ≤ (2 ^ w) ^ d ∧
      AltCircuit.maxWidth d pol C ≤ prog.dtDepthBound fuel ∧
      AltCircuit.allVars (fun q => q.length ≤ maxLen) d pol C := by
  intro d
  induction d with
  | zero =>
    intro pol acc
    dsimp only [compileQuantCircuit]
    refine ⟨fun A => ?_, le_refl 1, ?_, ?_⟩
    · have hbranch : ∀ y : Word,
          AltCircuit.eval A 0 pol (dtToClauses pol
            ((compileProgDT maxLen fuel prog (x :: (acc ++ [y]))).map
              fun | some (_ :: _) => true | _ => false)) =
          evalProgBool A maxLen fuel prog (x :: (acc ++ [y])) := by
        intro y
        rw [dtToClauses_eval, ValDT.eval_map, (compileProgDT_spec fuel maxLen prog _).1 A]
        rfl
      cases pol with
      | true =>
        simp only [AltCircuit.eval, List.any_flatten, List.any_map, Function.comp_def,
          List.any_eq_true, mem_wordsOfLen_iff, evalQuant]
        apply exists_congr; intro y; apply and_congr_right; intro _
        have hb := hbranch y
        simp only [AltCircuit.eval] at hb
        rw [← hb]; simp [List.any_eq_true]
      | false =>
        simp only [AltCircuit.eval, List.all_flatten, List.all_map, Function.comp_def,
          List.all_eq_true, mem_wordsOfLen_iff, evalQuant]
        apply forall_congr'; intro y; apply imp_congr_right; intro _
        have hb := hbranch y
        simp only [AltCircuit.eval] at hb
        rw [← hb]; simp [List.all_eq_true]
    · simp only [AltCircuit.maxWidth]
      apply foldl_max_le List.length _ 0 _ (Nat.zero_le _)
      intro c hc
      simp only [List.mem_flatten, List.mem_map] at hc
      rcases hc with ⟨cs, ⟨y, _, rfl⟩, hc⟩
      have hspec := compileProgDT_spec fuel maxLen prog (x :: (acc ++ [y]))
      have hcl := dtToClauses_width_and_queries pol
        ((compileProgDT maxLen fuel prog (x :: (acc ++ [y]))).map
          fun | some (_ :: _) => true | _ => false)
        (ValDT.allQueries_map _ hspec.2.2) c hc
      rw [ValDT.depth_map] at hcl
      exact le_trans hcl.1 hspec.2.1
    · simp only [AltCircuit.allVars]
      intro c hc l hl
      simp only [List.mem_flatten, List.mem_map] at hc
      rcases hc with ⟨cs, ⟨y, _, rfl⟩, hc⟩
      have hspec := compileProgDT_spec fuel maxLen prog (x :: (acc ++ [y]))
      exact (dtToClauses_width_and_queries pol _
        (ValDT.allQueries_map _ hspec.2.2) c hc).2 l hl
  | succ d ihd =>
    intro pol acc
    dsimp only [compileQuantCircuit]
    refine ⟨fun A => ?_, ?_, ?_, ?_⟩
    · cases pol with
      | true =>
        simp only [AltCircuit.eval, List.any_map, Function.comp_def, List.any_eq_true,
          mem_wordsOfLen_iff, evalQuant]
        exact exists_congr (fun y => and_congr_right (fun _ => (ihd false (acc ++ [y])).1 A))
      | false =>
        simp only [AltCircuit.eval, List.all_map, Function.comp_def, List.all_eq_true,
          mem_wordsOfLen_iff, evalQuant]
        exact forall_congr' (fun y => imp_congr_right (fun _ => (ihd true (acc ++ [y])).1 A))
    · simp only [AltCircuit.bottomCount, List.map_map, Function.comp_def]
      have hsum : ∀ l : List Word,
          (l.map (fun y => AltCircuit.bottomCount d (!pol)
            (compileQuantCircuit w maxLen fuel prog x d (!pol) (acc ++ [y])))).sum ≤
          l.length * (2 ^ w) ^ d := by
        intro l; induction l with
        | nil => simp
        | cons y ys ihys =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := (ihd (!pol) (acc ++ [y])).2.1; nlinarith
      calc ((wordsOfLen w).map _).sum
          ≤ (wordsOfLen w).length * (2 ^ w) ^ d := hsum (wordsOfLen w)
        _ = (2 ^ w) ^ (d + 1) := by rw [wordsOfLen_length, pow_succ']
    · simp only [AltCircuit.maxWidth]
      apply foldl_max_le (AltCircuit.maxWidth d (!pol)) _ 0 _ (Nat.zero_le _)
      intro c hc
      simp only [List.mem_map] at hc
      rcases hc with ⟨y, _, rfl⟩
      exact (ihd (!pol) (acc ++ [y])).2.2.1
    · simp only [AltCircuit.allVars]
      intro c hc
      simp only [List.mem_map] at hc
      rcases hc with ⟨y, _, rfl⟩
      exact (ihd (!pol) (acc ++ [y])).2.2.2

/-- Corollary: every `Π_k^{P,A}` machine (`k ≥ 1`) at input `x` compiles into an exact
depth-`(k + 1)` top-`AND` alternating circuit `AltCircuit Word (k - 1) false`. -/
theorem piK_compiles_to_altCircuit {k : Nat} (hk : 1 ≤ k) (M : OracleMachine) (x : Word) :
    let t := M.bound.eval x.length
    ∃ C : AltCircuit Word (k - 1) false,
      (∀ A : Oracle, AltCircuit.eval A (k - 1) false C = true ↔ M.acceptsAlt k false A x) ∧
      AltCircuit.bottomCount (k - 1) false C ≤ (2 ^ t) ^ (k - 1) ∧
      AltCircuit.maxWidth (k - 1) false C ≤ M.prog.dtDepthBound t ∧
      AltCircuit.allVars (fun q => q.length ≤ t) (k - 1) false C := by
  have hk' : (k - 1) + 1 = k := by omega
  refine ⟨compileQuantCircuit (M.bound.eval x.length) (M.bound.eval x.length)
    (M.bound.eval x.length) M.prog x (k - 1) false [], ?_⟩
  have hspec := compileQuantCircuit_spec (M.bound.eval x.length) (M.bound.eval x.length)
    (M.bound.eval x.length) M.prog x (k - 1) false []
  simpa [OracleMachine.acceptsAlt, hk'] using hspec

/-! ## Section 7: Ko's `f_k` Depth-`k` Alternating Tree & `L_k(A) ∈ Σ_k^{P,A}` -/

/-- Bit-width of level `j` (`0 ≤ j < k`) in Ko's diagonalization tree at input length `n`:
`diagWidth j n = 2 ^ (j + 1) * n`. -/
def diagWidth (j n : Nat) : Nat := 2 ^ (j + 1) * n

/-- Disjoint diagonalization oracle address at stage `n` for witness tuple `ys`.
Starts with tag bit `false` (reserving `true`-prefixed addresses for `PSPACE` coding slices). -/
def diagAddr (n : Nat) (ys : List Word) : Word :=
  false :: List.replicate n true ++ [false] ++ ys.flatten

/-- Exact length of `diagAddr n ys` for fixed-width tuples `ys` at depth `k`. -/
def diagAddrLen (k n : Nat) : Nat :=
  1 + n + 1 + ((List.range k).map (fun j => diagWidth j n)).sum

/-- Helper: flattening fixed-width lists is injective when the widths agree. -/
theorem flatten_injective_of_lengths :
    ∀ {ws : List Nat} {xs ys : List Word},
      xs.map List.length = ws → ys.map List.length = ws →
      xs.flatten = ys.flatten → xs = ys
  | [], [], [], _, _, _ => rfl
  | _ :: _, [], _, hx, _, _ => by simp at hx
  | _ :: _, _, [], _, hy, _ => by simp at hy
  | [], _ :: _, _, hx, _, _ => by simp at hx
  | [], _, _ :: _, _, hy, _ => by simp at hy
  | w :: ws, x :: xs, y :: ys, hx, hy, hflat => by
    simp only [List.map_cons, List.cons.injEq] at hx hy
    simp only [List.flatten_cons] at hflat
    have hxy : x = y := by
      have ht := congrArg (List.take w) hflat
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
      exact ht
    subst hxy
    exact congrArg (x :: ·) (flatten_injective_of_lengths hx.2 hy.2 (List.append_cancel_left hflat))

/-- `diagAddr` is injective across `(n, ys)` for fixed-width tuples `ys`. -/
theorem diagAddr_injective {k n₁ n₂ : Nat} {ys₁ ys₂ : List Word}
    (h₁ : ys₁.map List.length = (List.range k).map (fun j => diagWidth j n₁))
    (h₂ : ys₂.map List.length = (List.range k).map (fun j => diagWidth j n₂))
    (heq : diagAddr n₁ ys₁ = diagAddr n₂ ys₂) : n₁ = n₂ ∧ ys₁ = ys₂ := by
  have htail : List.replicate n₁ true ++ false :: ys₁.flatten =
      List.replicate n₂ true ++ false :: ys₂.flatten := by
    simpa [diagAddr, List.append_assoc] using (List.cons.inj heq).2
  have hn : n₁ = n₂ := by
    have hc := congrArg countLeadingTrue htail
    rwa [countLeadingTrue_replicate_false, countLeadingTrue_replicate_false] at hc
  subst hn
  have hflat : ys₁.flatten = ys₂.flatten := by
    have hdrop := congrArg (List.drop (n₁ + 1)) htail
    have hd : ∀ l : Word, (List.replicate n₁ true ++ false :: l).drop (n₁ + 1) = l := by
      intro l
      have hlen : (List.replicate n₁ true ++ [false]).length = n₁ + 1 := by simp
      have h2 : List.replicate n₁ true ++ false :: l = (List.replicate n₁ true ++ [false]) ++ l := by
        simp [List.append_assoc]
      rw [h2, ← hlen, List.drop_left]
    rwa [hd, hd] at hdrop
  exact ⟨rfl, flatten_injective_of_lengths h₁ h₂ hflat⟩

/-- Evaluates a Ko alternating `OR/AND` tree with explicit level bit-width schedule `widths`,
leading polarity `pol`, and leaf oracle function `leaf`. -/
def evalKoTree : List Nat → Bool → (List Word → Bool) → List Word → Bool
  | [], _, leaf, acc => leaf acc
  | w :: ws, true, leaf, acc =>
    (wordsOfLen w).any (fun y => evalKoTree ws false leaf (acc ++ [y]))
  | w :: ws, false, leaf, acc =>
    (wordsOfLen w).all (fun y => evalKoTree ws true leaf (acc ++ [y]))

/-- Ko's level-`k` alternating-tree test language `L_k(A)`. -/
def koDiagLang (k : Nat) (A : Oracle) (x : Word) : Bool :=
  x.all (· == true) &&
    evalKoTree ((List.range k).map (fun j => diagWidth j x.length)) true
      (fun ys => A (diagAddr x.length ys)) []

/-- Helper: concatenates a list of `WordProg`s via `.append`. -/
def appendProgList : List WordProg → WordProg
  | [] => .const []
  | p :: ps => .append p (appendProgList ps)

/-- Evaluates `appendProgList ps` when every element evaluates cleanly under fuel `≥ 3`. -/
theorem eval_appendProgList (A : Oracle) (maxLen : Nat) :
    ∀ (ps : List WordProg) (ws : List Word) (fuel : Nat) (env : List Word),
      ps.length = ws.length →
      (∀ i (hi : i < ps.length), ∀ f, 3 ≤ f →
        evalProgFuel A maxLen f ps[i] env = some (ws.getD i [])) →
      ps.length + 3 ≤ fuel →
      evalProgFuel A maxLen fuel (appendProgList ps) env = some ws.flatten
  | [], [], fuel, env, _, _, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [appendProgList, evalProgFuel]
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | p :: ps, w :: ws, fuel, env, hlen, hev, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_cons] at hlen hf
    have hp : evalProgFuel A maxLen f p env = some w := by
      have h0 := hev 0 (by simp) f (by omega); simpa using h0
    have hps := eval_appendProgList A maxLen ps ws f env (by omega)
      (fun i hi g hg => by
        have h' := hev (i + 1) (by simp; omega) g hg
        simpa using h')
      (by omega)
    simp only [appendProgList, evalProgFuel, hp, hps, List.flatten_cons]

/-- Helper: `evalKoTree` on `widths` equals `evalQuant W` when each witness `y_j` is truncated
to `widths[j] ≤ W`. -/
theorem evalKoTree_iff_evalQuant (W : Nat) (leaf : List Word → Bool) :
    ∀ (ws : List Nat) (pol : Bool) (acc : List Word),
      (∀ w ∈ ws, w ≤ W) →
      (evalKoTree ws pol leaf acc = true ↔
        evalQuant W (fun ys => leaf (acc ++ (List.zipWith (fun w y => y.take w) ws ys)))
          ws.length pol [])
  | [], _, acc, _ => by simp [evalKoTree, evalQuant]
  | w :: ws, true, acc, hW => by
    have hw : w ≤ W := hW w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u ≤ W := fun u hu => hW u (List.mem_cons_of_mem w hu)
    simp only [evalKoTree, List.any_eq_true, mem_wordsOfLen_iff, List.length_cons, evalQuant,
      List.nil_append]
    refine ⟨fun ⟨y, hy, hrec⟩ => ?_, fun ⟨y', hy', hq⟩ => ?_⟩
    · let y' := y ++ List.replicate (W - w) false
      have htake : y'.take w = y := by
        simp [y', List.take_append_of_le_length (by omega : w ≤ y.length), hy]
      refine ⟨y', by simp [y', hy]; omega, ?_⟩
      rw [evalQuant_cons_acc]
      simpa [List.zipWith_cons_cons, htake, List.append_assoc] using
        (evalKoTree_iff_evalQuant W leaf ws false (acc ++ [y]) hws).mp hrec
    · refine ⟨y'.take w, by simp [List.length_take, hy', hw],
        (evalKoTree_iff_evalQuant W leaf ws false (acc ++ [y'.take w]) hws).mpr ?_⟩
      rw [evalQuant_cons_acc] at hq
      simpa [List.zipWith_cons_cons, List.append_assoc] using hq
  | w :: ws, false, acc, hW => by
    have hw : w ≤ W := hW w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u ≤ W := fun u hu => hW u (List.mem_cons_of_mem w hu)
    simp only [evalKoTree, List.all_eq_true, mem_wordsOfLen_iff, List.length_cons, evalQuant,
      List.nil_append]
    refine ⟨fun hall y' hy' => ?_, fun hall y hy => ?_⟩
    · rw [evalQuant_cons_acc]
      simpa [List.zipWith_cons_cons, List.append_assoc] using
        (evalKoTree_iff_evalQuant W leaf ws true (acc ++ [y'.take w]) hws).mp
          (hall (y'.take w) (by simp [List.length_take, hy', hw]))
    · let y' := y ++ List.replicate (W - w) false
      have htake : y'.take w = y := by
        simp [y', List.take_append_of_le_length (by omega : w ≤ y.length), hy]
      have hq := hall y' (by simp [y', hy]; omega)
      rw [evalQuant_cons_acc] at hq
      exact (evalKoTree_iff_evalQuant W leaf ws true (acc ++ [y]) hws).mpr
        (by simpa [List.zipWith_cons_cons, htake, List.append_assoc] using hq)

/-- **Unconditional Upper Bound (`koDiagLang_mem_sigmaP`):**
For every `k : Nat` and every oracle `A`, Ko's alternating-tree language `koDiagLang k A` lies
in `Σ_k^{P,A}`. -/
theorem koDiagLang_mem_sigmaP (k : Nat) (A : Oracle) : InSigmaP k A (koDiagLang k A) := by
  let slices : List WordProg :=
    (List.range k).map (fun j => .takeLen (.repUnary (2 ^ (j + 1)) (.arg 0)) (.arg (j + 1)))
  let addrProg : WordProg :=
    .append (.const [false])
      (.append (.repUnary 1 (.arg 0))
        (.append (.const [false]) (appendProgList slices)))
  let diagProg : WordProg := .ite (.isAllTrue (.arg 0)) (.query addrProg) (.const [])
  let diagBound : PolyBound := PolyBound.linear (2 ^ (k + 2)) (k + 16)
  refine ⟨⟨diagProg, diagBound⟩, fun x => ?_⟩
  set t := diagBound.eval x.length
  have ht_ge : 2 ^ (k + 2) * x.length + (k + 16) ≤ t := PolyBound.linear_ge _ _ x.length
  have hsum_le : ((List.range k).map (fun j => diagWidth j x.length)).sum ≤ 2 ^ (k + 1) * x.length := by
    clear ht_ge t diagBound diagProg addrProg slices
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      have hpow : 2 ^ (m + 2) * x.length = 2 ^ (m + 1) * x.length + 2 ^ (m + 1) * x.length := by
        rw [pow_succ']; ring
      have hd : diagWidth m x.length = 2 ^ (m + 1) * x.length := rfl
      rw [hd, hpow]; omega
  have hwidths_le : ∀ w ∈ (List.range k).map (fun j => diagWidth j x.length), w ≤ t := by
    intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    rcases hw with ⟨j, hj, rfl⟩
    unfold diagWidth
    have hpow : 2 ^ (j + 1) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  unfold koDiagLang OracleMachine.acceptsAlt
  rw [Bool.and_eq_true, evalKoTree_iff_evalQuant t
    (fun ys => A (diagAddr x.length ys)) _ true [] hwidths_le]
  simp only [List.length_map, List.length_range, List.nil_append]
  rw [← evalQuant_and_const]
  apply evalQuant_congr t k true []
  intro ys hys _
  simp only [List.nil_append]
  let ws := (List.range k).map (fun j => diagWidth j x.length)
  let ys' := List.zipWith (fun w y => y.take w) ws ys
  have hys'_len : ys'.length = k := by simp [ys', ws, hys]
  have hflat_len : ys'.flatten.length ≤ 2 ^ (k + 1) * x.length := by
    have hsum_flat : ∀ (l : List Word) (us : List Nat),
        (List.zipWith (fun w y => y.take w) us l).flatten.length ≤ us.sum := by
      intro l us
      induction us generalizing l with
      | nil => simp
      | cons u us ihus =>
        cases l with
        | nil => simp
        | cons a as =>
          simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, List.sum_cons]
          exact Nat.add_le_add (List.length_take_le u a) (ihus as)
    exact le_trans (hsum_flat ys ws) hsum_le
  have haddr_len : (diagAddr x.length ys').length ≤ t := by
    have hlen : (diagAddr x.length ys').length = x.length + ys'.flatten.length + 2 := by
      simp only [diagAddr, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil]; omega
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ']; ring
    have hge1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : (2 ^ (k + 1) + 1) * x.length ≤ 2 ^ (k + 2) * x.length :=
      Nat.mul_le_mul_right x.length (by omega)
    nlinarith
  obtain ⟨f, hfeq⟩ : ∃ f, t = f + k + 10 := ⟨t - (k + 10), by omega⟩
  have happ : evalProgFuel A t (f + k + 5) (appendProgList slices) (x :: ys) = some ys'.flatten := by
    apply eval_appendProgList A t slices ys' (f + k + 5) (x :: ys)
      (by simp [slices, hys'_len])
      (fun i hi g hg => by
        have hik : i < k := by simp [slices] at hi; exact hi
        obtain ⟨g0, rfl⟩ : ∃ g0, g = g0 + 3 := ⟨g - 3, by omega⟩
        simp only [slices, List.getElem_map, List.getElem_range, evalProgFuel, List.getD_cons_zero,
          Option.map_some, List.length_replicate, List.getD_cons_succ]
        congr 1
        have hi_ys' : i < ys'.length := by omega
        have hi_ys : i < ys.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ys, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ys', Option.getD_some]
        simp only [ys', ws, List.getElem_zipWith, List.getElem_map, List.getElem_range, diagWidth])
      (by simp [slices]; omega)
  have haddr_eval : evalProgFuel A t (f + k + 8) addrProg (x :: ys) = some (diagAddr x.length ys') := by
    dsimp only [addrProg]
    simp only [evalProgFuel, List.getD_cons_zero, Option.map_some, one_mul]
    rw [happ]
    simp [diagAddr, List.append_assoc]
  have hcond : evalProgFuel A t (f + k + 9) (.isAllTrue (.arg 0)) (x :: ys) =
      some (if x.all (· == true) then [true] else []) := by
    simp only [evalProgFuel, List.getD_cons_zero, Option.map_some]
  conv_rhs => unfold evalProgBool
  dsimp only [diagProg]
  rw [show evalProgFuel A t t _ (x :: ys) = evalProgFuel A t ((f + k + 9) + 1) _ (x :: ys) by
    exact congrArg (fun n => evalProgFuel A t n _ (x :: ys)) (by omega : t = (f + k + 9) + 1)]
  rw [evalProgFuel_ite, hcond]
  cases hx : x.all (· == true) with
  | false => simp [evalProgFuel]
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    have hq_step : evalProgFuel A t (f + k + 9) (.query addrProg) (x :: ys) =
        some (if A (diagAddr x.length ys') then [true] else []) := by
      simp only [evalProgFuel, haddr_eval, haddr_len, ↓reduceIte]
    rw [hq_step]
    cases A (diagAddr x.length ys') <;> rfl

/-- **Unconditional Dual Upper Bound (`coKoDiagLang_mem_piP`):**
For every `k : Nat` and every oracle `A`, the complement of `koDiagLang k A` lies in `Π_k^{P,A}`. -/
theorem coKoDiagLang_mem_piP (k : Nat) (A : Oracle) :
    InPiP k A (fun x => !koDiagLang k A x) :=
  (inSigmaP_iff_compl_inPiP k A (koDiagLang k A)).mp (koDiagLang_mem_sigmaP k A)

end PNP.Ko88
