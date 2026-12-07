/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Derandomization Notions and Unconditional Relativizing Implications (Fortnow 2001)

This module establishes the concrete relativized computational model, oracle circuit semantics,
six full-derandomization hypotheses, and unconditional relativizing implication chain for
Lance Fortnow, *"Comparing Notions of Full Derandomization"*, in *Proceedings of the 16th Annual
IEEE Conference on Computational Complexity (CCC '01)*, pp. 28–34, IEEE Computer Society, 2001
(`doi:10.1109/ccc.2001.933869`).

## Main Contents

1. **Binary Words, Self-Delimiting Pairing, Binary Numerals, and Polynomial Bounds (`Section 1`):**
   - `Word`, `Oracle`, `Language`, `BinVec`, `PromiseProblem`, `SolvesPromise`, `languageToPromise`.
   - Prefix-free word pairing (`encodePrefixed`, `decodePrefixed`, `pairWord`, `unpairWord`) and
     canonical binary numeral encoding (`natToBin`, `binToNat`) with exact inversion and length
     bounds.
   - `PolyBound` (`coeff * (n + 1) ^ deg`) closed under constants, addition, multiplication, and
     composition, plus elementary exponential-vs-polynomial dominance lemmas.
2. **Relativized Oracle Boolean Circuits (`Section 2`):**
   - Concrete DAG model `OracleGate` / `OracleBoolCircuit` with `size`, `maxQueryLen`, executable
     evaluation `eval`, exact query trace `queries`, oracle-agreement theorems
     (`eval_congr_queries`, `eval_congr_lt`), exact `acceptCount` and rational `acceptProb`, and
     self-delimiting circuit encoding (`encodeCircuit`, `decodeCircuit`) satisfying
     `C.size ≤ (encodeCircuit C).length`.
   - Quadratically padded `CAPP` query format (`cappQuery`, `decodeCAPPQuery`) guaranteeing
     `C.size ^ 2 < w.length` for every decoded query `w`.
3. **Concrete Countable Clocked Oracle Program Model (`Section 3`):**
   - Finitary inductive AST `OracleWordProg` with executable semantics `eval`, intrinsic step count
     `steps`, exact query trace `queries`, and universal invariants `eval_congr_queries`,
     `eval_length_le_steps`, `queries_length_le_steps`, and `query_len_le_steps`.
   - Explicit injective `Nat`-coding (`encodeProg`, `decodeProg`) establishing countability for
     stage-by-stage oracle diagonalization.
4. **Relativized Complexity Classes and Six Full-Derandomization Notions (`Section 4`):**
   - Classes `InPA`, `InPromisePA`, `InPromiseBPPA`, `InPromiseRPA`, `InBPPA`, `InRPA`, `InNPA`,
     `InMAA`, `InAMA`, `InEA`, and `InSIZEPolyA`.
   - Fortnow's six full-derandomization notions relative to an arbitrary oracle `A`:
     `HasBlackBoxPRG A`, `HasBlackBoxHSG A`, `CAPPInP A`, `PromiseBPPeqPromiseP A`,
     `PromiseRPeqPromiseP A`, `BPPEqP A`, `RPEqP A`, `MAEqNP A`, and `AMEqNP A`.
5. **Unconditional Relativizing Implications and Circuit Lower Bounds (`Section 5`):**
   - `prg_implies_hsg : HasBlackBoxPRG A → HasBlackBoxHSG A`,
   - `prg_implies_capp : HasBlackBoxPRG A → CAPPInP A`,
   - `capp_implies_promiseBPP_eq_promiseP : CAPPInP A → PromiseBPPeqPromiseP A`,
   - `promiseBPP_eq_promiseP_implies_bpp_rp_ma : PromiseBPPeqPromiseP A → BPPEqP A ∧ RPEqP A ∧ MAEqNP A`,
   - `hsg_implies_promiseRP_eq_promiseP : HasBlackBoxHSG A → PromiseRPeqPromiseP A`,
   - `promiseRP_eq_promiseP_implies_rp_eq_p : PromiseRPeqPromiseP A → RPEqP A`,
   - `hsg_implies_exp_not_size_poly : HasBlackBoxHSG A → ∃ L, InEA A L ∧ ¬ InSIZEPolyA A L`,
   - `prg_implies_exp_not_size_poly : HasBlackBoxPRG A → ∃ L, InEA A L ∧ ¬ InSIZEPolyA A L`.
-/

namespace PNP.FT01

open scoped BigOperators

/-! ## Section 1: Binary Words, Pairing, Binary Numerals, and Polynomial Bounds -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Boolean oracle mapping binary query words to single bits. -/
abbrev Oracle := Word → Bool

/-- Total Boolean decision language over binary words. -/
abbrev Language := Word → Bool

/-- Fixed-length binary vector of width `m`. -/
abbrev BinVec (m : Nat) := Fin m → Bool

/-- A promise problem consists of disjoint `yes` and `no` instance sets over binary words. -/
structure PromiseProblem where
  -- Set of YES instances.
  yes : Word → Prop
  -- Set of NO instances.
  no : Word → Prop
  -- Disjointness between YES and NO instances.
  disjoint : ∀ x, ¬ (yes x ∧ no x)

/-- A total Boolean function `D` solves promise problem `P` if it outputs `true` on every YES
instance and `false` on every NO instance. -/
def SolvesPromise (D : Word → Bool) (P : PromiseProblem) : Prop :=
  (∀ x, P.yes x → D x = true) ∧ (∀ x, P.no x → D x = false)

/-- View a total decision language `L` as a total promise problem with empty gap. -/
def languageToPromise (L : Language) : PromiseProblem where
  yes := fun x => L x = true
  no := fun x => L x = false
  disjoint := fun _ ⟨ht, hf⟩ => Bool.noConfusion (ht.symm.trans hf)

/-- Convert a binary word `w` into a fixed-length vector `BinVec m` by zero-padding or truncating. -/
def wordToBinVec (m : Nat) (w : Word) : BinVec m :=
  fun i => w.getD i.val false

/-- Round-trip: `wordToBinVec m (List.ofFn v) = v`. -/
@[simp] theorem wordToBinVec_ofFn {m : Nat} (v : BinVec m) :
    wordToBinVec m (List.ofFn v) = v := by
  funext i
  simp [wordToBinVec, List.getD, i.isLt]

/-- Round-trip: `List.ofFn (wordToBinVec m w) = w` whenever `w.length = m`. -/
theorem ofFn_wordToBinVec {m : Nat} {w : Word} (hw : w.length = m) :
    List.ofFn (wordToBinVec m w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi _
    have hi' : i < w.length := by simpa [hw] using hi
    simp [wordToBinVec, List.getD, hi']

/-- Prefix-free encoding of a binary word (`2 * w.length + 1` bits). -/
def encodePrefixed : Word → Word
  | [] => [false]
  | b :: bs => true :: b :: encodePrefixed bs

/-- Prefix-free decoder inverse to `encodePrefixed`. -/
def decodePrefixed : Word → Option (Word × Word)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
      match decodePrefixed rest with
      | some (w, tail) => some (b :: w, tail)
      | none => none
  | true :: [] => none

/-- Exact length of `encodePrefixed w`. -/
@[simp] theorem encodePrefixed_length (w : Word) :
    (encodePrefixed w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ bs ih => simp [encodePrefixed, ih]; omega

/-- Decoding `encodePrefixed w ++ rest` recovers `(w, rest)` exactly. -/
@[simp] theorem decodePrefixed_encodePrefixed (w rest : Word) :
    decodePrefixed (encodePrefixed w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [encodePrefixed, decodePrefixed, ih]

/-- Self-delimiting pairing of two binary words. -/
def pairWord (a b : Word) : Word :=
  encodePrefixed a ++ b

/-- Inverse of `pairWord`. -/
def unpairWord (w : Word) : Option (Word × Word) :=
  decodePrefixed w

/-- Exact length of `pairWord a b`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp [pairWord]

/-- `unpairWord` is a left inverse of `pairWord`. -/
@[simp] theorem unpairWord_pairWord (a b : Word) :
    unpairWord (pairWord a b) = some (a, b) :=
  decodePrefixed_encodePrefixed a b

/-- Little-endian binary encoding of a natural number without trailing zeros. -/
def natToBin (n : Nat) : Word :=
  if h : n = 0 then []
  else (n % 2 == 1) :: natToBin (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Little-endian binary decoding of a word into a natural number. -/
def binToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binToNat bs

/-- `binToNat` is a left inverse to `natToBin`. -/
@[simp] theorem binToNat_natToBin (n : Nat) : binToNat (natToBin n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold natToBin
    split_ifs with h
    · subst h; rfl
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      simp only [binToNat, ih (n / 2) hlt]
      cases hmod : n % 2 with
      | zero => simp; omega
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; simp; omega

/-- Length bound `(natToBin n).length ≤ n`. -/
theorem natToBin_length_le (n : Nat) : (natToBin n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold natToBin
    split_ifs with h
    · subst h; simp
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      have hsub := ih (n / 2) hlt
      simp only [List.length_cons]
      omega

/-- Encode a pair of natural numbers `(num, denom)` as a paired binary word. -/
def encodeRatPair (num denom : Nat) : Word :=
  pairWord (natToBin num) (natToBin denom)

/-- Decode a paired binary word into `(num, denom)`. -/
def decodeRatPair (w : Word) : Option (Nat × Nat) :=
  match unpairWord w with
  | some (a, b) => some (binToNat a, binToNat b)
  | none => none

/-- `decodeRatPair` inverts `encodeRatPair`. -/
@[simp] theorem decodeRatPair_encodeRatPair (num denom : Nat) :
    decodeRatPair (encodeRatPair num denom) = some (num, denom) := by
  simp [decodeRatPair, encodeRatPair]

/-- Extract a slice of length `len` starting at offset `off`, right-padded with `false`. -/
def slicePad (w : Word) (off len : Nat) : Word :=
  (List.range len).map (fun i => w.getD (off + i) false)

/-- Exact length of `slicePad w off len`. -/
@[simp] theorem slicePad_length (w : Word) (off len : Nat) :
    (slicePad w off len).length = len := by
  simp [slicePad]

/-- Explicit polynomial resource bound `p.eval n = p.coeff * (n + 1) ^ p.deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate `p : PolyBound` at input size `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `c * (n + 1)`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Sum dominating `p₁.eval n + p₂.eval n`. -/
def PolyBound.add (p₁ p₂ : PolyBound) : PolyBound :=
  ⟨p₁.coeff + p₂.coeff, max p₁.deg p₂.deg⟩

/-- Product equal to `p₁.eval n * p₂.eval n`. -/
def PolyBound.mul (p₁ p₂ : PolyBound) : PolyBound :=
  ⟨p₁.coeff * p₂.coeff, p₁.deg + p₂.deg⟩

/-- Composition dominating `p₁.eval (p₂.eval n)`. -/
def PolyBound.comp (p₁ p₂ : PolyBound) : PolyBound :=
  ⟨p₁.coeff * (p₂.coeff + 1) ^ p₁.deg, p₁.deg * p₂.deg⟩

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.eval_mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (by omega) p.deg)

/-- Evaluation of `PolyBound.const`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.linear`. -/
@[simp] theorem PolyBound.eval_linear (c n : Nat) :
    (PolyBound.linear c).eval n = c * (n + 1) := by
  simp [PolyBound.linear, PolyBound.eval]

/-- Dominance of `PolyBound.add`. -/
theorem PolyBound.eval_add_le (p₁ p₂ : PolyBound) (n : Nat) :
    p₁.eval n + p₂.eval n ≤ (p₁.add p₂).eval n := by
  simp only [PolyBound.add, PolyBound.eval]
  have h1 : (n + 1) ^ p₁.deg ≤ (n + 1) ^ max p₁.deg p₂.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ p₂.deg ≤ (n + 1) ^ max p₁.deg p₂.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- Exact evaluation of `PolyBound.mul`. -/
theorem PolyBound.eval_mul (p₁ p₂ : PolyBound) (n : Nat) :
    (p₁.mul p₂).eval n = p₁.eval n * p₂.eval n := by
  simp only [PolyBound.mul, PolyBound.eval, pow_add]
  ring

/-- Dominance of `PolyBound.comp`. -/
theorem PolyBound.eval_comp_le (p₁ p₂ : PolyBound) (n : Nat) :
    p₁.eval (p₂.eval n) ≤ (p₁.comp p₂).eval n := by
  simp only [PolyBound.comp, PolyBound.eval]
  have h1 : p₂.coeff * (n + 1) ^ p₂.deg + 1 ≤ (p₂.coeff + 1) * (n + 1) ^ p₂.deg := by
    have hpos : 1 ≤ (n + 1) ^ p₂.deg := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h2 : (p₂.coeff * (n + 1) ^ p₂.deg + 1) ^ p₁.deg ≤
      ((p₂.coeff + 1) * (n + 1) ^ p₂.deg) ^ p₁.deg :=
    Nat.pow_le_pow_left h1 p₁.deg
  rw [mul_pow, ← pow_mul, mul_comm p₂.deg p₁.deg] at h2
  calc p₁.coeff * (p₂.coeff * (n + 1) ^ p₂.deg + 1) ^ p₁.deg
      ≤ p₁.coeff * ((p₂.coeff + 1) ^ p₁.deg * (n + 1) ^ (p₁.deg * p₂.deg)) :=
        Nat.mul_le_mul_left _ h2
    _ = p₁.coeff * (p₂.coeff + 1) ^ p₁.deg * (n + 1) ^ (p₁.deg * p₂.deg) := by ring

/-- Positive evaluation of a `PolyBound` with `1 ≤ p.coeff`. -/
theorem PolyBound.eval_pos (p : PolyBound) (hp : 1 ≤ p.coeff) (n : Nat) :
    0 < p.eval n := by
  unfold PolyBound.eval
  have h1 : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- Elementary inequality `k + 1 ≤ 2 ^ k` for all `k ≥ 1`, and `k ≤ 2 ^ k` for all `k`. -/
theorem nat_le_two_pow (k : Nat) : k ≤ 2 ^ k :=
  Nat.le_of_lt Nat.lt_two_pow_self

/-- Elementary quadratic-vs-exponential domination: `k ^ 2 < 2 ^ k` for all `k ≥ 5`. -/
theorem sq_lt_two_pow {k : Nat} (hk : 5 ≤ k) : k ^ 2 < 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 5
    · have : m = 4 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hsq : (m + 1) ^ 2 < 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 < 2 * m ^ 2 := hsq
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

/-- Exponential growth eventually dominates any polynomial bound `p.eval n < 2 ^ n`. -/
theorem exists_poly_lt_two_pow (p : PolyBound) :
    ∃ N : Nat, ∀ n ≥ N, p.eval n < 2 ^ n := by
  -- Use `n + 1 ≤ 2 ^ (n / (d + 2))` via simple doubling: choose `k = p.deg + 2`,
  -- and bound `p.coeff * (n + 1) ^ p.deg` by `2 ^ (c + p.deg * (n / (2 * p.deg + 1)))`.
  -- Even simpler: prove `∀ d c, ∃ N, ∀ n ≥ N, c * (n + 1) ^ d < 2 ^ n` by induction on `d`
  -- using `(2 * m + 1) < 2 ^ m` or `2 ^ (n / 2)`!
  suffices hmain : ∀ (d c : Nat), ∃ N : Nat, ∀ n ≥ N, c * (n + 1) ^ d < 2 ^ n from
    hmain p.deg p.coeff
  intro d
  induction d with
  | zero =>
    intro c
    refine ⟨c + 1, fun n hn => ?_⟩
    simp only [pow_zero, mul_one]
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  | succ d ih =>
    intro c
    -- Notice `2 ^ (n + 1) = 2 * 2 ^ n`. Instead split `n` via `n + 1 ≤ 2 ^ (n / 4)`?
    -- Even cleaner: prove `∀ d, ∃ M, ∀ n ≥ M, (n + 1) ^ d < 2 ^ (n / 2)`? No, just use
    -- the step ratio `((n + 2) / (n + 1)) ^ (d + 1) < 2` for `n ≥ 2 * (d + 1)`!
    -- Wait: `(n + 2) ^ (d + 1) < 2 * (n + 1) ^ (d + 1)` holds for `n ≥ 2 * d + 2`?
    -- Check: by Bernoulli / binomial, `(n + 1 + 1) ^ k ≤ (n + 1) ^ k * ...`.
    -- Actually, using `ih (c * (d + 1 + 2))` or direct induction on `n` starting from a base `N`!
    -- Let's prove `∀ k, ∃ N0, ∀ n ≥ N0, (n + 1) ^ k * 2 ≤ 2 ^ n` directly via `m = 2 * k`:
    -- Wait: for `n = 2 * m`, `((2m+1)^k)` — even simpler:
    -- `ih` gives `N1` such that `∀ m ≥ N1, (c + 1) * (2 * m + 2) ^ d < 2 ^ m`?
    -- YES! Check:
    -- `c * (n + 1) ^ (d + 1) = c * (n + 1) * (n + 1) ^ d`.
    -- Split `2 ^ n = 2 ^ (n / 2) * 2 ^ (n - n / 2)`.
    -- For `n ≥ 10`, `n + 1 < 2 ^ (n / 2)` (since `n + 1 ≤ 2 * (n / 2) + 2 < 2 ^ (n / 2)` for `n / 2 ≥ 4`)!
    -- And by `ih`, `∃ N1, ∀ m ≥ N1, (c + 1) * 2 ^ d * (m + 1) ^ d < 2 ^ m`!
    -- Plug `m = n - n / 2` (so `n + 1 ≤ 2 * (m + 1)`):
    -- `c * (n + 1) ^ (d + 1) ≤ c * (n + 1) * (2 * (m + 1)) ^ d = (n + 1) * (c * 2 ^ d * (m + 1) ^ d)`
    -- `< 2 ^ (n / 2) * 2 ^ (n - n / 2) = 2 ^ n`!!
    obtain ⟨N1, hN1⟩ := ih ((c + 1) * 2 ^ d)
    refine ⟨max 10 (2 * N1), fun n hn => ?_⟩
    set a := n / 2
    set b := n - n / 2
    have hab : a + b = n := by omega
    have ha4 : 4 ≤ a := by omega
    have hbN1 : N1 ≤ b := by omega
    have hn1_le : n + 1 ≤ 2 * (b + 1) := by omega
    have hpow_d : (n + 1) ^ d ≤ 2 ^ d * (b + 1) ^ d := by
      calc (n + 1) ^ d ≤ (2 * (b + 1)) ^ d := Nat.pow_le_pow_left hn1_le d
        _ = 2 ^ d * (b + 1) ^ d := mul_pow 2 (b + 1) d
    have hfactor1 : n + 1 ≤ 2 ^ a := by
      have ha5 : 5 ≤ a := by omega
      have hna : n ≤ 2 * a + 1 := by omega
      have hsq := sq_lt_two_pow ha5
      have hlin : n + 1 ≤ a ^ 2 := by nlinarith
      omega
    have hfactor2 : c * 2 ^ d * (b + 1) ^ d < 2 ^ b := by
      have hlt := hN1 b hbN1
      have hle : c * 2 ^ d * (b + 1) ^ d ≤ (c + 1) * 2 ^ d * (b + 1) ^ d := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        omega
      omega
    have hprod : (n + 1) * (c * 2 ^ d * (b + 1) ^ d) < 2 ^ a * 2 ^ b := by
      have ha_pos : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
      calc (n + 1) * (c * 2 ^ d * (b + 1) ^ d)
          ≤ 2 ^ a * (c * 2 ^ d * (b + 1) ^ d) := Nat.mul_le_mul_right _ hfactor1
        _ < 2 ^ a * 2 ^ b := Nat.mul_lt_mul_of_pos_left hfactor2 ha_pos
    rw [← pow_add, hab] at hprod
    calc c * (n + 1) ^ (d + 1)
        = (n + 1) * (c * (n + 1) ^ d) := by rw [pow_succ]; ring
      _ ≤ (n + 1) * (c * (2 ^ d * (b + 1) ^ d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_d)
      _ = (n + 1) * (c * 2 ^ d * (b + 1) ^ d) := by ring
      _ < 2 ^ n := hprod

/-- Stronger exponential-vs-polynomial dominance with fractional exponent `n / k`: for any positive
divisor `k ≥ 1` and polynomial `p`, eventually `p.eval n < 2 ^ (n / k)`. -/
theorem exists_poly_lt_two_pow_div (p : PolyBound) {k : Nat} (hk : 1 ≤ k) :
    ∃ N : Nat, ∀ n ≥ N, p.eval n < 2 ^ (n / k) := by
  let q : PolyBound := ⟨p.coeff * k ^ p.deg, p.deg⟩
  obtain ⟨M, hM⟩ := exists_poly_lt_two_pow q
  refine ⟨k * M, fun n hn => ?_⟩
  have hm : M ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hn)
  have hlt := hM (n / k) hm
  have hn_le : n + 1 ≤ k * (n / k + 1) := by
    have hdiv := Nat.div_add_mod n k
    have hmod := Nat.mod_lt n (by omega : 0 < k)
    nlinarith
  have hpow : (n + 1) ^ p.deg ≤ k ^ p.deg * (n / k + 1) ^ p.deg := by
    calc (n + 1) ^ p.deg ≤ (k * (n / k + 1)) ^ p.deg := Nat.pow_le_pow_left hn_le p.deg
      _ = k ^ p.deg * (n / k + 1) ^ p.deg := mul_pow k (n / k + 1) p.deg
  calc p.eval n = p.coeff * (n + 1) ^ p.deg := rfl
    _ ≤ p.coeff * (k ^ p.deg * (n / k + 1) ^ p.deg) := Nat.mul_le_mul_left _ hpow
    _ = q.eval (n / k) := by simp [q, PolyBound.eval]; ring
    _ < 2 ^ (n / k) := hlt

/-! ## Section 2: Relativized Oracle Boolean Circuits and Canonical Encoding -/

/-- A single gate in a relativized Boolean circuit DAG. -/
inductive OracleGate where
  -- Constant Boolean gate.
  | const (b : Bool)
  -- Input wire reading input coordinate `idx`.
  | input (idx : Nat)
  -- Negation of an earlier gate wire `w`.
  | not (w : Nat)
  -- Conjunction of earlier gate wires `w₁` and `w₂`.
  | and (w₁ w₂ : Nat)
  -- Disjunction of earlier gate wires `w₁` and `w₂`.
  | or (w₁ w₂ : Nat)
  -- Oracle query gate feeding earlier gate wires `wires` into the oracle `A`.
  | oracle (wires : List Nat)
  deriving DecidableEq, Repr

/-- Size contribution of a single gate: an oracle gate of arity `q` costs `q + 1` wires. -/
def OracleGate.size : OracleGate → Nat
  | .const _ => 1
  | .input _ => 1
  | .not _ => 1
  | .and _ _ => 1
  | .or _ _ => 1
  | .oracle ws => ws.length + 1

/-- Every gate has positive size (`1 ≤ g.size`). -/
theorem OracleGate.one_le_size (g : OracleGate) : 1 ≤ g.size := by
  cases g <;> simp [OracleGate.size]

/-- Query length of a single gate (`0` for non-oracle gates). -/
def OracleGate.queryLen : OracleGate → Nat
  | .oracle ws => ws.length
  | _ => 0

/-- Every gate's query length is strictly smaller than its size. -/
theorem OracleGate.queryLen_lt_size (g : OracleGate) : g.queryLen < g.size := by
  cases g <;> simp [OracleGate.queryLen, OracleGate.size]

/-- Concrete relativized Boolean circuit with `numInputs` input bits, a topological gate list,
and a designated output gate index `outWire`. -/
structure OracleBoolCircuit where
  -- Number of Boolean inputs.
  numInputs : Nat
  -- Ordered list of circuit gates.
  gates : List OracleGate
  -- Output wire index into the evaluated gate list.
  outWire : Nat
  deriving DecidableEq, Repr

/-- Sum of gate sizes over a list of gates. -/
def gatesSize : List OracleGate → Nat
  | [] => 0
  | g :: gs => g.size + gatesSize gs

/-- Total circuit size: `numInputs + gatesSize gates + 1` (always `≥ 1` and `> numInputs`). -/
def OracleBoolCircuit.size (C : OracleBoolCircuit) : Nat :=
  C.numInputs + gatesSize C.gates + 1

/-- Maximum oracle query length across all gates in a list. -/
def gatesMaxQueryLen : List OracleGate → Nat
  | [] => 0
  | g :: gs => max g.queryLen (gatesMaxQueryLen gs)

/-- Maximum oracle query length made by any gate in `C`. -/
def OracleBoolCircuit.maxQueryLen (C : OracleBoolCircuit) : Nat :=
  gatesMaxQueryLen C.gates

/-- `gatesMaxQueryLen gs ≤ gatesSize gs`. -/
theorem gatesMaxQueryLen_le_gatesSize (gs : List OracleGate) :
    gatesMaxQueryLen gs ≤ gatesSize gs := by
  induction gs with
  | nil => simp [gatesMaxQueryLen, gatesSize]
  | cons g gs ih =>
    simp only [gatesMaxQueryLen, gatesSize]
    have hlt := g.queryLen_lt_size
    omega

/-- `gs.length ≤ gatesSize gs`. -/
theorem length_le_gatesSize (gs : List OracleGate) :
    gs.length ≤ gatesSize gs := by
  induction gs with
  | nil => simp [gatesSize]
  | cons g gs ih =>
    simp only [List.length_cons, gatesSize]
    have h1 := g.one_le_size
    omega

/-- Strict upper bound `C.maxQueryLen < C.size`. -/
theorem OracleBoolCircuit.maxQueryLen_lt_size (C : OracleBoolCircuit) :
    C.maxQueryLen < C.size := by
  unfold OracleBoolCircuit.maxQueryLen OracleBoolCircuit.size
  have h := gatesMaxQueryLen_le_gatesSize C.gates
  omega

/-- Strict upper bound `C.numInputs < C.size`. -/
theorem OracleBoolCircuit.numInputs_lt_size (C : OracleBoolCircuit) :
    C.numInputs < C.size := by
  unfold OracleBoolCircuit.size
  omega

/-- Strict upper bound `C.gates.length < C.size`. -/
theorem OracleBoolCircuit.gates_length_lt_size (C : OracleBoolCircuit) :
    C.gates.length < C.size := by
  unfold OracleBoolCircuit.size
  have h := length_le_gatesSize C.gates
  omega

/-- Evaluate a single gate given already-computed wire values `vals`. -/
def evalGate (A : Oracle) (numInputs : Nat) (x : BinVec numInputs)
    (vals : List Bool) : OracleGate → Bool
  | .const b => b
  | .input i => if h : i < numInputs then x ⟨i, h⟩ else false
  | .not w => !(vals.getD w false)
  | .and w₁ w₂ => vals.getD w₁ false && vals.getD w₂ false
  | .or w₁ w₂ => vals.getD w₁ false || vals.getD w₂ false
  | .oracle ws => A (ws.map fun w => vals.getD w false)

/-- Query emitted by a single gate (if it is an oracle gate), given current wire values `vals`. -/
def gateQuery (vals : List Bool) : OracleGate → List Word
  | .oracle ws => [ws.map fun w => vals.getD w false]
  | _ => []

/-- Jointly evaluate a list of gates, returning `(finalVals, queryTrace)`. -/
def evalGatesTrace (A : Oracle) (numInputs : Nat) (x : BinVec numInputs) :
    List OracleGate → List Bool → List Bool × List Word
  | [], vals => (vals, [])
  | g :: gs, vals =>
    let q := gateQuery vals g
    let v := evalGate A numInputs x vals g
    let (vals', qs) := evalGatesTrace A numInputs x gs (vals ++ [v])
    (vals', q ++ qs)

/-- Evaluate an `OracleBoolCircuit` on input `x : BinVec C.numInputs` with oracle `A`. -/
def OracleBoolCircuit.eval (A : Oracle) (C : OracleBoolCircuit) (x : BinVec C.numInputs) : Bool :=
  (evalGatesTrace A C.numInputs x C.gates []).1.getD C.outWire false

/-- Exact list of oracle queries asked by `C` on input `x` with oracle `A`. -/
def OracleBoolCircuit.queries (A : Oracle) (C : OracleBoolCircuit)
    (x : BinVec C.numInputs) : List Word :=
  (evalGatesTrace A C.numInputs x C.gates []).2

/-- Query-list length bound for `evalGatesTrace`. -/
theorem evalGatesTrace_queries_length_le (A : Oracle) (numInputs : Nat) (x : BinVec numInputs)
    (gs : List OracleGate) (vals : List Bool) :
    (evalGatesTrace A numInputs x gs vals).2.length ≤ gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalGatesTrace]
  | cons g gs ih =>
    simp only [evalGatesTrace, List.length_append, List.length_cons]
    have hq : (gateQuery vals g).length ≤ 1 := by cases g <;> simp [gateQuery]
    have hih := ih (vals ++ [evalGate A numInputs x vals g])
    omega

/-- Every query emitted during `evalGatesTrace` has length `≤ gatesMaxQueryLen gs`. -/
theorem evalGatesTrace_query_len_le (A : Oracle) (numInputs : Nat) (x : BinVec numInputs)
    (gs : List OracleGate) (vals : List Bool) :
    ∀ q ∈ (evalGatesTrace A numInputs x gs vals).2, q.length ≤ gatesMaxQueryLen gs := by
  induction gs generalizing vals with
  | nil => intro q hq; simp [evalGatesTrace] at hq
  | cons g gs ih =>
    intro q hq
    simp only [evalGatesTrace, List.mem_append] at hq
    simp only [gatesMaxQueryLen]
    rcases hq with h1 | h2
    · cases g with
      | oracle ws =>
        simp [gateQuery] at h1
        subst h1
        simp [OracleGate.queryLen]
      | const _ | input _ | not _ | and _ _ | or _ _ =>
        simp [gateQuery] at h1
    · have hih := ih (vals ++ [evalGate A numInputs x vals g]) q h2
      omega

/-- Exact oracle-agreement invariance for `evalGatesTrace`. -/
theorem evalGatesTrace_congr_queries (A₁ A₂ : Oracle) (numInputs : Nat) (x : BinVec numInputs)
    (gs : List OracleGate) (vals : List Bool)
    (hagree : ∀ q ∈ (evalGatesTrace A₁ numInputs x gs vals).2, A₂ q = A₁ q) :
    evalGatesTrace A₂ numInputs x gs vals = evalGatesTrace A₁ numInputs x gs vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGatesTrace] at hagree ⊢
    have hv : evalGate A₂ numInputs x vals g = evalGate A₁ numInputs x vals g := by
      cases g with
      | const _ | input _ | not _ | and _ _ | or _ _ => rfl
      | oracle ws =>
        simp only [evalGate]
        exact hagree (ws.map fun w => vals.getD w false) (by simp [gateQuery])
    rw [hv]
    have htail : evalGatesTrace A₂ numInputs x gs (vals ++ [evalGate A₁ numInputs x vals g]) =
        evalGatesTrace A₁ numInputs x gs (vals ++ [evalGate A₁ numInputs x vals g]) :=
      ih (vals ++ [evalGate A₁ numInputs x vals g]) (fun q hq => hagree q (List.mem_append_right _ hq))
    rw [htail]

/-- Number of queries made by `C` is at most `C.gates.length`. -/
theorem OracleBoolCircuit.queries_length_le (A : Oracle) (C : OracleBoolCircuit)
    (x : BinVec C.numInputs) : (C.queries A x).length ≤ C.gates.length :=
  evalGatesTrace_queries_length_le A C.numInputs x C.gates []

/-- Every query made by `C` has length at most `C.maxQueryLen`. -/
theorem OracleBoolCircuit.query_len_le_maxQueryLen (A : Oracle) (C : OracleBoolCircuit)
    (x : BinVec C.numInputs) {q : Word} (hq : q ∈ C.queries A x) :
    q.length ≤ C.maxQueryLen :=
  evalGatesTrace_query_len_le A C.numInputs x C.gates [] q hq

/-- If `A₂` agrees with `A₁` on all queries in `C.queries A₁ x`, then `C` evaluates identically
and asks the exact same queries under `A₂`. -/
theorem OracleBoolCircuit.eval_congr_queries (A₁ A₂ : Oracle) (C : OracleBoolCircuit)
    (x : BinVec C.numInputs) (hagree : ∀ q ∈ C.queries A₁ x, A₂ q = A₁ q) :
    C.eval A₂ x = C.eval A₁ x ∧ C.queries A₂ x = C.queries A₁ x := by
  have h := evalGatesTrace_congr_queries A₁ A₂ C.numInputs x C.gates [] hagree
  exact ⟨congrArg (fun p => p.1.getD C.outWire false) h, congrArg Prod.snd h⟩

/-- If `A₂` agrees with `A₁` on all strings of length `≤ C.maxQueryLen`, then `C` evaluates
identically under `A₁` and `A₂`. -/
theorem OracleBoolCircuit.eval_congr_le (A₁ A₂ : Oracle) (C : OracleBoolCircuit)
    (hagree : ∀ q : Word, q.length ≤ C.maxQueryLen → A₂ q = A₁ q)
    (x : BinVec C.numInputs) :
    C.eval A₂ x = C.eval A₁ x :=
  (C.eval_congr_queries A₁ A₂ x (fun q hq => hagree q (C.query_len_le_maxQueryLen A₁ x hq))).1

/-- Exact number of inputs `x : BinVec C.numInputs` accepted by `C` under oracle `A`. -/
def acceptCount (A : Oracle) (C : OracleBoolCircuit) : Nat :=
  (Finset.univ.filter fun x : BinVec C.numInputs => C.eval A x = true).card

/-- Exact rational acceptance probability of `C` under oracle `A`. -/
def acceptProb (A : Oracle) (C : OracleBoolCircuit) : ℚ :=
  (acceptCount A C : ℚ) / (2 ^ C.numInputs : ℚ)

/-- `acceptCount A C ≤ 2 ^ C.numInputs`. -/
theorem acceptCount_le_two_pow (A : Oracle) (C : OracleBoolCircuit) :
    acceptCount A C ≤ 2 ^ C.numInputs := by
  calc acceptCount A C ≤ (Finset.univ : Finset (BinVec C.numInputs)).card :=
        Finset.card_filter_le _ _
    _ = 2 ^ C.numInputs := by simp [BinVec]

/-- `0 ≤ acceptProb A C`. -/
theorem acceptProb_nonneg (A : Oracle) (C : OracleBoolCircuit) :
    0 ≤ acceptProb A C := by
  unfold acceptProb
  positivity

/-- `acceptProb A C ≤ 1`. -/
theorem acceptProb_le_one (A : Oracle) (C : OracleBoolCircuit) :
    acceptProb A C ≤ 1 := by
  unfold acceptProb
  have hpos : (0 : ℚ) < (2 ^ C.numInputs : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast acceptCount_le_two_pow A C

/-- Oracle agreement below `C.maxQueryLen` preserves `acceptCount`. -/
theorem acceptCount_congr_le (A₁ A₂ : Oracle) (C : OracleBoolCircuit)
    (hagree : ∀ q : Word, q.length ≤ C.maxQueryLen → A₂ q = A₁ q) :
    acceptCount A₂ C = acceptCount A₁ C := by
  unfold acceptCount
  congr 1
  ext x
  simp [C.eval_congr_le A₁ A₂ hagree x]

/-- Oracle agreement below `C.maxQueryLen` preserves `acceptProb`. -/
theorem acceptProb_congr_le (A₁ A₂ : Oracle) (C : OracleBoolCircuit)
    (hagree : ∀ q : Word, q.length ≤ C.maxQueryLen → A₂ q = A₁ q) :
    acceptProb A₂ C = acceptProb A₁ C := by
  simp [acceptProb, acceptCount_congr_le A₁ A₂ C hagree]

/-- Prefix-free encoding of a list of natural numbers using `natToBin`. -/
def encodeNatList : List Nat → Word
  | [] => [false]
  | k :: ks => true :: encodePrefixed (natToBin k) ++ encodeNatList ks

/-- Helper decoder for `encodeNatList` with explicit fuel. -/
def decodeNatListAux : Nat → Word → Option (List Nat × Word)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
      match decodePrefixed rest with
      | some (w, afterW) =>
          match decodeNatListAux fuel afterW with
          | some (ks, tail) => some (binToNat w :: ks, tail)
          | none => none
      | none => none
  | _ + 1, [] => none

/-- Decoding `encodeNatList ks ++ rest` recovers `(ks, rest)` whenever fuel exceeds `ks.length`. -/
theorem decodeNatListAux_encodeNatList (ks : List Nat) (rest : Word) :
    ∀ fuel : Nat, ks.length < fuel →
      decodeNatListAux fuel (encodeNatList ks ++ rest) = some (ks, rest) := by
  induction ks with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | cons k ks ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeNatList, List.cons_append, List.append_assoc, decodeNatListAux,
        decodePrefixed_encodePrefixed, binToNat_natToBin]
      rw [ih f (by simp at hfuel; omega)]

/-- Length lower bound `ks.length + 1 ≤ (encodeNatList ks).length`. -/
theorem length_add_one_le_encodeNatList (ks : List Nat) :
    ks.length + 1 ≤ (encodeNatList ks).length := by
  induction ks with
  | nil => simp [encodeNatList]
  | cons k ks ih =>
    simp only [encodeNatList, List.length_cons, List.length_append, encodePrefixed_length]
    omega

/-- Prefix-free encoding of a single `OracleGate` (`encodeGate g ++ rest` decodes uniquely). -/
def encodeGate : OracleGate → Word
  | .const b => [false, false, false, b]
  | .input i => [false, false, true] ++ encodePrefixed (natToBin i)
  | .not w => [false, true, false] ++ encodePrefixed (natToBin w)
  | .and w₁ w₂ =>
      [false, true, true] ++ encodePrefixed (natToBin w₁) ++ encodePrefixed (natToBin w₂)
  | .or w₁ w₂ =>
      [true, false, false] ++ encodePrefixed (natToBin w₁) ++ encodePrefixed (natToBin w₂)
  | .oracle ws => [true, false, true] ++ encodeNatList ws

/-- Decoder for a single prefix-free `OracleGate`. -/
def decodeGate : Word → Option (OracleGate × Word)
  | false :: false :: false :: b :: rest => some (.const b, rest)
  | false :: false :: true :: rest =>
      match decodePrefixed rest with
      | some (w, tail) => some (.input (binToNat w), tail)
      | none => none
  | false :: true :: false :: rest =>
      match decodePrefixed rest with
      | some (w, tail) => some (.not (binToNat w), tail)
      | none => none
  | false :: true :: true :: rest =>
      match decodePrefixed rest with
      | some (w₁, r₁) =>
          match decodePrefixed r₁ with
          | some (w₂, tail) => some (.and (binToNat w₁) (binToNat w₂), tail)
          | none => none
      | none => none
  | true :: false :: false :: rest =>
      match decodePrefixed rest with
      | some (w₁, r₁) =>
          match decodePrefixed r₁ with
          | some (w₂, tail) => some (.or (binToNat w₁) (binToNat w₂), tail)
          | none => none
      | none => none
  | true :: false :: true :: rest =>
      match decodeNatListAux (rest.length + 1) rest with
      | some (ws, tail) => some (.oracle ws, tail)
      | none => none
  | _ => none

/-- Decoding `encodeGate g ++ rest` recovers `(g, rest)` exactly. -/
theorem decodeGate_encodeGate (g : OracleGate) (rest : Word) :
    decodeGate (encodeGate g ++ rest) = some (g, rest) := by
  cases g with
  | const b => rfl
  | input i =>
    simp [encodeGate, decodeGate]
  | not w =>
    simp [encodeGate, decodeGate]
  | and w₁ w₂ =>
    simp [encodeGate, decodeGate, List.append_assoc]
  | or w₁ w₂ =>
    simp [encodeGate, decodeGate, List.append_assoc]
  | oracle ws =>
    simp only [encodeGate, List.cons_append, List.nil_append, decodeGate]
    have hlt : ws.length < (encodeNatList ws ++ rest).length + 1 := by
      have h1 := length_add_one_le_encodeNatList ws
      simp only [List.length_append]
      omega
    rw [decodeNatListAux_encodeNatList ws rest _ hlt]

/-- Every gate's encoded bit-length is at least its circuit size `g.size`. -/
theorem gate_size_le_encodeGate_length (g : OracleGate) :
    g.size ≤ (encodeGate g).length := by
  cases g with
  | const _ => simp [OracleGate.size, encodeGate]
  | input i => simp [OracleGate.size, encodeGate]
  | not w => simp [OracleGate.size, encodeGate]
  | and w₁ w₂ => simp [OracleGate.size, encodeGate]
  | or w₁ w₂ => simp [OracleGate.size, encodeGate]
  | oracle ws =>
    have h := length_add_one_le_encodeNatList ws
    simp only [OracleGate.size, encodeGate, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Prefix-free encoding of a list of oracle gates. -/
def encodeGateList : List OracleGate → Word
  | [] => [false]
  | g :: gs => true :: encodeGate g ++ encodeGateList gs

/-- Helper decoder for `encodeGateList` with explicit fuel. -/
def decodeGateListAux : Nat → Word → Option (List OracleGate × Word)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
      match decodeGate rest with
      | some (g, afterG) =>
          match decodeGateListAux fuel afterG with
          | some (gs, tail) => some (g :: gs, tail)
          | none => none
      | none => none
  | _ + 1, [] => none

/-- Decoding `encodeGateList gs ++ rest` recovers `(gs, rest)` whenever fuel exceeds `gs.length`. -/
theorem decodeGateListAux_encodeGateList (gs : List OracleGate) (rest : Word) :
    ∀ fuel : Nat, gs.length < fuel →
      decodeGateListAux fuel (encodeGateList gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | cons g gs ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeGateList, List.cons_append, List.append_assoc, decodeGateListAux,
        decodeGate_encodeGate]
      rw [ih f (by simp at hfuel; omega)]

/-- Length lower bound `gatesSize gs + 1 ≤ (encodeGateList gs).length`. -/
theorem gatesSize_add_one_le_encodeGateList (gs : List OracleGate) :
    gatesSize gs + 1 ≤ (encodeGateList gs).length := by
  induction gs with
  | nil => simp [gatesSize, encodeGateList]
  | cons g gs ih =>
    have hg := gate_size_le_encodeGate_length g
    simp only [gatesSize, encodeGateList, List.length_cons, List.length_append]
    omega

/-- Canonical self-delimiting binary encoding of an `OracleBoolCircuit` (with unary `numInputs`
so that `C.size ≤ (encodeCircuit C).length` holds unconditionally for every circuit). -/
def encodeCircuit (C : OracleBoolCircuit) : Word :=
  pairWord (List.replicate C.numInputs true)
    (encodeGateList C.gates ++ natToBin C.outWire)

/-- Exact inverse decoder for `encodeCircuit`. -/
def decodeCircuit (w : Word) : Option OracleBoolCircuit :=
  match unpairWord w with
  | some (inUnary, body) =>
      if inUnary.all id then
        match decodeGateListAux (body.length + 1) body with
        | some (gs, outBits) => some ⟨inUnary.length, gs, binToNat outBits⟩
        | none => none
      else none
  | none => none

/-- `decodeCircuit` is a left inverse to `encodeCircuit`. -/
@[simp] theorem decodeCircuit_encodeCircuit (C : OracleBoolCircuit) :
    decodeCircuit (encodeCircuit C) = some C := by
  unfold decodeCircuit encodeCircuit
  rw [unpairWord_pairWord]
  dsimp only
  have hall : (List.replicate C.numInputs true).all id = true := by simp
  simp only [hall, ↓reduceIte]
  have hlt : C.gates.length < (encodeGateList C.gates ++ natToBin C.outWire).length + 1 := by
    have h1 := length_le_gatesSize C.gates
    have h2 := gatesSize_add_one_le_encodeGateList C.gates
    simp only [List.length_append]
    omega
  rw [decodeGateListAux_encodeGateList C.gates (natToBin C.outWire) _ hlt]
  simp

/-- Unconditional size lower bound: every circuit's bit-encoding is at least as long as `C.size`. -/
theorem circuit_size_le_encodeCircuit_length (C : OracleBoolCircuit) :
    C.size ≤ (encodeCircuit C).length := by
  unfold OracleBoolCircuit.size encodeCircuit
  have hg := gatesSize_add_one_le_encodeGateList C.gates
  simp only [pairWord_length, List.length_replicate, List.length_append]
  omega

/-- Quadratically padded Band-1 `CAPP` query for circuit `C` and threshold index `j`:
has leading tag `false` and strict length bound `C.size ^ 2 < (cappQuery C j).length`. -/
def cappQuery (C : OracleBoolCircuit) (j : Nat) : Word :=
  false :: pairWord (pairWord (natToBin j) (encodeCircuit C)) (List.replicate (C.size ^ 2) false)

/-- Strict quadratic length lower bound `C.size ^ 2 < (cappQuery C j).length`. -/
theorem size_sq_lt_cappQuery_length (C : OracleBoolCircuit) (j : Nat) :
    C.size ^ 2 < (cappQuery C j).length := by
  simp only [cappQuery, List.length_cons, pairWord_length, List.length_replicate]
  omega

/-- Upper bound on `(cappQuery C j).length` in terms of `j` and `(encodeCircuit C).length`. -/
theorem cappQuery_length_le (C : OracleBoolCircuit) (j : Nat) :
    (cappQuery C j).length ≤
      4 * j + 2 * (encodeCircuit C).length + (encodeCircuit C).length ^ 2 + 4 := by
  have hj := natToBin_length_le j
  have hsz := circuit_size_le_encodeCircuit_length C
  have hsq : C.size ^ 2 ≤ (encodeCircuit C).length ^ 2 := Nat.pow_le_pow_left hsz 2
  simp only [cappQuery, List.length_cons, pairWord_length, List.length_replicate]
  omega

/-- Strict decoder for quadratically padded Band-1 `CAPP` queries, checking `C.size ^ 2 < w.length`. -/
def decodeCAPPQuery (w : Word) : Option (OracleBoolCircuit × Nat) :=
  match w with
  | false :: rest =>
      match unpairWord rest with
      | some (hdr, _) =>
          match unpairWord hdr with
          | some (jBits, cBits) =>
              match decodeCircuit cBits with
              | some C => if C.size ^ 2 < w.length then some (C, binToNat jBits) else none
              | none => none
          | none => none
      | none => none
  | _ => none

/-- `decodeCAPPQuery` inverts `cappQuery` exactly. -/
@[simp] theorem decodeCAPPQuery_cappQuery (C : OracleBoolCircuit) (j : Nat) :
    decodeCAPPQuery (cappQuery C j) = some (C, j) := by
  have hlt := size_sq_lt_cappQuery_length C j
  unfold decodeCAPPQuery cappQuery
  simp only [unpairWord_pairWord, decodeCircuit_encodeCircuit, binToNat_natToBin]
  simp only [cappQuery] at hlt
  simp only [hlt, ↓reduceIte]

/-- Any word decoded by `decodeCAPPQuery` starts with `false` and satisfies `C.size ^ 2 < w.length`. -/
theorem decodeCAPPQuery_size_sq_lt {w : Word} {C : OracleBoolCircuit} {j : Nat}
    (h : decodeCAPPQuery w = some (C, j)) :
    C.size ^ 2 < w.length := by
  cases w with
  | nil => simp [decodeCAPPQuery] at h
  | cons b rest =>
    cases b with
    | true => simp [decodeCAPPQuery] at h
    | false =>
      simp only [decodeCAPPQuery] at h
      cases h1 : unpairWord rest with
      | none => simp [h1] at h
      | some p1 =>
        rcases p1 with ⟨hdr, snd⟩
        rw [h1] at h
        dsimp only at h
        cases h2 : unpairWord hdr with
        | none => simp [h2] at h
        | some p2 =>
          rcases p2 with ⟨jBits, cBits⟩
          rw [h2] at h
          dsimp only at h
          cases h3 : decodeCircuit cBits with
          | none => simp [h3] at h
          | some C' =>
            rw [h3] at h
            dsimp only at h
            by_cases hlt : C'.size ^ 2 < (false :: rest).length
            · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩; exact hlt
            · simp only [hlt, ↓reduceIte, reduceCtorEq] at h

/-- Single-oracle-gate circuit on `m` inputs querying the oracle directly on its `m`-bit input. -/
def oracleIdCircuit (m : Nat) : OracleBoolCircuit where
  numInputs := m
  gates := (List.range m).map OracleGate.input ++ [OracleGate.oracle (List.range m)]
  outWire := m

/-- Evaluation of `evalGatesTrace` on `(List.range m).map OracleGate.input` produces `List.ofFn x`. -/
private theorem evalGatesTrace_inputs (A : Oracle) (m : Nat) (x : BinVec m) :
    ∀ (k : Nat) (hk : k ≤ m) (pref : List Bool),
      evalGatesTrace A m x ((List.range k).map OracleGate.input) pref =
        (pref ++ List.ofFn (fun i : Fin k => x ⟨i.val, by omega⟩), []) := by
  intro k
  induction k with
  | zero =>
    intro _ pref
    simp [evalGatesTrace]
  | succ k ih =>
    intro hk pref
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hsplit : ∀ (gs₁ gs₂ : List OracleGate) (vals : List Bool),
        evalGatesTrace A m x (gs₁ ++ gs₂) vals =
          let p := evalGatesTrace A m x gs₁ vals
          let q := evalGatesTrace A m x gs₂ p.1
          (q.1, p.2 ++ q.2) := by
      intro gs₁
      induction gs₁ with
      | nil => intro gs₂ vals; simp [evalGatesTrace]
      | cons g gs₁ ih1 =>
        intro gs₂ vals
        simp [evalGatesTrace, ih1, List.append_assoc]
    rw [hsplit, ih (by omega) pref]
    simp only [evalGatesTrace, gateQuery, evalGate, show k < m by omega, ↓reduceDIte,
      List.append_nil]
    apply Prod.ext
    · dsimp only
      rw [List.append_assoc]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi _
        by_cases hik : i < k
        · have hlen : i < (List.ofFn fun j : Fin k => x ⟨j.val, by omega⟩).length := by
            simp [hik]
          rw [List.getElem_append_left hlen]
          simp only [List.getElem_ofFn]
        · have hieq : i = k := by simp at hi; omega
          subst i
          have hlen : (List.ofFn fun j : Fin k => x ⟨j.val, by omega⟩).length ≤ k := by simp
          rw [List.getElem_append_right hlen]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]
    · rfl

/-- `oracleIdCircuit m` evaluates directly to `A (List.ofFn x)`. -/
theorem oracleIdCircuit_eval (A : Oracle) (m : Nat) (x : BinVec m) :
    (oracleIdCircuit m).eval A x = A (List.ofFn x) := by
  unfold OracleBoolCircuit.eval oracleIdCircuit
  have hsplit : ∀ (gs₁ gs₂ : List OracleGate) (vals : List Bool),
      evalGatesTrace A m x (gs₁ ++ gs₂) vals =
        let p := evalGatesTrace A m x gs₁ vals
        let q := evalGatesTrace A m x gs₂ p.1
        (q.1, p.2 ++ q.2) := by
    intro gs₁
    induction gs₁ with
    | nil => intro gs₂ vals; simp [evalGatesTrace]
    | cons g gs₁ ih1 =>
      intro gs₂ vals
      simp [evalGatesTrace, ih1, List.append_assoc]
  rw [hsplit, evalGatesTrace_inputs A m x m le_rfl []]
  simp only [List.nil_append, evalGatesTrace, evalGate]
  have hmap : (List.range m).map (fun w => (List.ofFn x).getD w false) = List.ofFn x := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < m := by simpa using hi
      simp [List.getD, hi']
  rw [hmap]
  have hlen : (List.ofFn x).length = m := List.length_ofFn
  rw [List.getD, List.getElem?_append_right (le_of_eq hlen)]
  simp [hlen]

/-- Exact size of `oracleIdCircuit m`: `3 * m + 2`. -/
theorem oracleIdCircuit_size (m : Nat) : (oracleIdCircuit m).size = 3 * m + 2 := by
  have hsum : ∀ k : Nat, gatesSize ((List.range k).map OracleGate.input) = k := by
    intro k
    induction k with
    | zero => simp [gatesSize]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      have happ : ∀ gs₁ gs₂, gatesSize (gs₁ ++ gs₂) = gatesSize gs₁ + gatesSize gs₂ := by
        intro gs₁; induction gs₁ with
        | nil => intro _; simp [gatesSize]
        | cons g gs ih1 => intro _; simp [gatesSize, ih1]; omega
      rw [happ, ih]
      simp [gatesSize, OracleGate.size]
  have happ : ∀ gs₁ gs₂, gatesSize (gs₁ ++ gs₂) = gatesSize gs₁ + gatesSize gs₂ := by
    intro gs₁; induction gs₁ with
    | nil => intro _; simp [gatesSize]
    | cons g gs ih1 => intro _; simp [gatesSize, ih1]; omega
  simp only [OracleBoolCircuit.size, oracleIdCircuit, happ, hsum, gatesSize, OracleGate.size,
    List.length_range]
  omega

/-- Polynomial upper bound on `(encodeCircuit (oracleIdCircuit m)).length`. -/
theorem encodeCircuit_oracleIdCircuit_length_le (m : Nat) :
    (encodeCircuit (oracleIdCircuit m)).length ≤ 10 * (m + 1) ^ 2 := by
  have hnatlist : ∀ k : Nat, (encodeNatList (List.range k)).length ≤ 3 * k * k + 1 := by
    intro k
    induction k with
    | zero => simp [encodeNatList]
    | succ k ih =>
      have happ : ∀ xs ys, (encodeNatList (xs ++ ys)).length + 1 =
          (encodeNatList xs).length + (encodeNatList ys).length := by
        intro xs
        induction xs with
        | nil => intro ys; simp [encodeNatList]; omega
        | cons a xs ih1 =>
          intro ys
          simp only [List.cons_append, encodeNatList, List.length_cons, List.length_append]
          have := ih1 ys
          omega
      rw [List.range_succ]
      have h1 := happ (List.range k) [k]
      have h2 := natToBin_length_le k
      simp only [encodeNatList, List.length_cons, List.length_nil, List.length_append,
        encodePrefixed_length] at h1
      nlinarith
  have hgates : ∀ k : Nat,
      (encodeGateList ((List.range k).map OracleGate.input)).length ≤ 3 * k * k + 5 * k + 1 := by
    intro k
    induction k with
    | zero => simp [encodeGateList]
    | succ k ih =>
      have happ : ∀ xs ys, (encodeGateList (xs ++ ys)).length + 1 =
          (encodeGateList xs).length + (encodeGateList ys).length := by
        intro xs
        induction xs with
        | nil => intro ys; simp [encodeGateList]; omega
        | cons a xs ih1 =>
          intro ys
          simp only [List.cons_append, encodeGateList, List.length_cons, List.length_append]
          have := ih1 ys
          omega
      rw [List.range_succ, List.map_append, List.map_singleton]
      have h1 := happ ((List.range k).map OracleGate.input) [OracleGate.input k]
      have h2 := natToBin_length_le k
      simp only [encodeGateList, encodeGate, List.length_cons, List.length_nil, List.length_append,
        encodePrefixed_length] at h1
      nlinarith
  have happG : ∀ xs ys, (encodeGateList (xs ++ ys)).length + 1 =
      (encodeGateList xs).length + (encodeGateList ys).length := by
    intro xs
    induction xs with
    | nil => intro ys; simp [encodeGateList]; omega
    | cons a xs ih1 =>
      intro ys
      simp only [List.cons_append, encodeGateList, List.length_cons, List.length_append]
      have := ih1 ys
      omega
  unfold encodeCircuit oracleIdCircuit
  simp only [pairWord_length, List.length_replicate, List.length_append]
  have h1 := happG ((List.range m).map OracleGate.input) [OracleGate.oracle (List.range m)]
  have h2 := hgates m
  have h3 := hnatlist m
  have h4 := natToBin_length_le m
  simp only [encodeGateList, encodeGate, List.length_cons, List.length_nil, List.length_append] at h1
  nlinarith

/-! ## Section 3: Concrete Countable Clocked Oracle Program Model (`OracleWordProg`) -/

/-- Concrete finitary AST of clocked relativized oracle word-programs.
Every program has executable semantics `eval`, intrinsic step count `steps`, and exact query trace
`queries`, and admits an injective encoding into `Nat` for stage-by-stage diagonalization. -/
inductive OracleWordProg where
  -- Constant word output.
  | const (w : Word)
  -- Identity program returning the input word.
  | id
  -- Concatenation of two subprograms' outputs.
  | append (p q : OracleWordProg)
  -- Fixed slice `(off, len)` padded with `false`.
  | slice (off len : Nat) (p : OracleWordProg)
  -- Boolean negation of head bit.
  | bitNot (p : OracleWordProg)
  -- Boolean conjunction of head bits.
  | bitAnd (p q : OracleWordProg)
  -- Boolean disjunction of head bits.
  | bitOr (p q : OracleWordProg)
  -- Conditional branch on head bit of `c`.
  | ifHead (c t e : OracleWordProg)
  -- Sequential composition `f ∘ g`.
  | comp (f g : OracleWordProg)
  -- Self-delimiting pair `pairWord (p x) (q x)`.
  | pair (p q : OracleWordProg)
  -- First projection of `unpairWord (p x)`.
  | unpairFst (p : OracleWordProg)
  -- Second projection of `unpairWord (p x)`.
  | unpairSnd (p : OracleWordProg)
  -- Single oracle query `A (p x)` returning `[A (p x)]`.
  | query (p : OracleWordProg)
  -- Decodes `cProg x` as an `OracleBoolCircuit` and evaluates it on `inProg x`.
  | evalCircuitAt (cProg inProg : OracleWordProg)
  -- Fixed 12-query Band-1 `CAPP` evaluator returning `encodeRatPair cnt 12`.
  | cappBand12
  -- Black-box PRG-to-CAPP averager over `seedPoly.eval C.size` seeds of `gen`.
  | prgAvgCirc (gen : OracleWordProg) (seedPoly : PolyBound)
  -- Black-box HSG-to-PromiseRP searcher over `seedPoly.eval C.size` seeds of `gen`.
  | hsgSearch (gen circGen : OracleWordProg) (seedPoly : PolyBound)
  -- Range-complement diagonalizer against `gen` at size `2 ^ (|y| / (seedPoly.deg + 2))`.
  | prgRangeDiag (gen : OracleWordProg) (seedPoly : PolyBound)
  -- Rational threshold test `denom < 2 * num` on `decodeRatPair (p x)`.
  | ratGtHalf (p : OracleWordProg)
  -- Pure circuit constructor emitting `encodeCircuit (oracleIdCircuit x.length)`.
  | mkOracleIdCirc
  deriving DecidableEq, Repr

/-- Joint result of executing an `OracleWordProg`: output word, intrinsic step cost, and exact
list of oracle queries asked during execution. -/
structure ProgRun where
  -- Output binary word.
  out : Word
  -- Intrinsic step count.
  steps : Nat
  -- Exact chronological list of oracle queries asked.
  queries : List Word

/-- Helper executing `gen` on seeds `0 .. count - 1` at size `s`, evaluating `C` on each output,
and accumulating `(accepts, totalSteps, totalQueries)`. -/
def runPrgAvgLoop (A : Oracle) (genRun : Word → ProgRun) (C : OracleBoolCircuit) (s : Nat) :
    Nat → Nat × Nat × List Word
  | 0 => (0, 0, [])
  | k + 1 =>
    let (acc, st, qs) := runPrgAvgLoop A genRun C s k
    let arg := pairWord (List.replicate s true) (natToBin k)
    let r := genRun arg
    let v := wordToBinVec C.numInputs r.out
    let b := C.eval A v
    let cqs := C.queries A v
    (acc + (if b then 1 else 0), st + r.steps + C.size + arg.length + 1, qs ++ r.queries ++ cqs)

/-- Helper executing `gen` on seeds `0 .. count - 1` at size `s`, testing whether `C` accepts
any output, and accumulating `(hit, totalSteps, totalQueries)`. -/
def runHsgSearchLoop (A : Oracle) (genRun : Word → ProgRun) (C : OracleBoolCircuit) (s : Nat) :
    Nat → Bool × Nat × List Word
  | 0 => (false, 0, [])
  | k + 1 =>
    let (hit, st, qs) := runHsgSearchLoop A genRun C s k
    let arg := pairWord (List.replicate s true) (natToBin k)
    let r := genRun arg
    let v := wordToBinVec C.numInputs r.out
    let b := C.eval A v
    let cqs := C.queries A v
    (hit || b, st + r.steps + C.size + arg.length + 1, qs ++ r.queries ++ cqs)

/-- Helper executing `gen` on seeds `0 .. count - 1` at size `s`, testing whether any `n`-bit
prefix matches target word `y`. -/
def runPrgRangeLoop (genRun : Word → ProgRun) (y : Word) (s : Nat) :
    Nat → Bool × Nat × List Word
  | 0 => (false, 0, [])
  | k + 1 =>
    let (hit, st, qs) := runPrgRangeLoop genRun y s k
    let arg := pairWord (List.replicate s true) (natToBin k)
    let r := genRun arg
    let pref := List.ofFn (wordToBinVec y.length r.out)
    (hit || decide (pref = y), st + r.steps + y.length + arg.length + 1, qs ++ r.queries)

/-- Helper executing the 12 Band-1 `CAPP` queries `j = 1 .. 12` for circuit `C`. -/
def runCappBand12Loop (A : Oracle) (C : OracleBoolCircuit) : Nat → Nat × Nat × List Word
  | 0 => (0, 0, [])
  | k + 1 =>
    let (acc, st, qs) := runCappBand12Loop A C k
    let q := cappQuery C (k + 1)
    let b := A q
    (acc + (if b then 1 else 0), st + q.length + 1, qs ++ [q])

/-- Joint executable semantics `(out, steps, queries)` of `OracleWordProg`. -/
def OracleWordProg.run (A : Oracle) : OracleWordProg → Word → ProgRun
  | .const w, _ => ⟨w, w.length + 1, []⟩
  | .id, x => ⟨x, x.length + 1, []⟩
  | .append p q, x =>
    let rp := p.run A x
    let rq := q.run A x
    ⟨rp.out ++ rq.out, rp.steps + rq.steps + 1, rp.queries ++ rq.queries⟩
  | .slice off len p, x =>
    let rp := p.run A x
    ⟨slicePad rp.out off len, rp.steps + len + 1, rp.queries⟩
  | .bitNot p, x =>
    let rp := p.run A x
    ⟨[!(rp.out.headD false)], rp.steps + 1, rp.queries⟩
  | .bitAnd p q, x =>
    let rp := p.run A x
    let rq := q.run A x
    ⟨[rp.out.headD false && rq.out.headD false], rp.steps + rq.steps + 1, rp.queries ++ rq.queries⟩
  | .bitOr p q, x =>
    let rp := p.run A x
    let rq := q.run A x
    ⟨[rp.out.headD false || rq.out.headD false], rp.steps + rq.steps + 1, rp.queries ++ rq.queries⟩
  | .ifHead c t e, x =>
    let rc := c.run A x
    if rc.out.headD false then
      let rt := t.run A x
      ⟨rt.out, rc.steps + rt.steps + 1, rc.queries ++ rt.queries⟩
    else
      let re := e.run A x
      ⟨re.out, rc.steps + re.steps + 1, rc.queries ++ re.queries⟩
  | .comp f g, x =>
    let rg := g.run A x
    let rf := f.run A rg.out
    ⟨rf.out, rg.steps + rf.steps + 1, rg.queries ++ rf.queries⟩
  | .pair p q, x =>
    let rp := p.run A x
    let rq := q.run A x
    let out := pairWord rp.out rq.out
    ⟨out, rp.steps + rq.steps + out.length + 1, rp.queries ++ rq.queries⟩
  | .unpairFst p, x =>
    let rp := p.run A x
    let out := (unpairWord rp.out).map Prod.fst |>.getD []
    ⟨out, rp.steps + out.length + 1, rp.queries⟩
  | .unpairSnd p, x =>
    let rp := p.run A x
    let out := (unpairWord rp.out).map Prod.snd |>.getD []
    ⟨out, rp.steps + out.length + 1, rp.queries⟩
  | .query p, x =>
    let rp := p.run A x
    let b := A rp.out
    ⟨[b], rp.steps + rp.out.length + 1, rp.queries ++ [rp.out]⟩
  | .evalCircuitAt cProg inProg, x =>
    let rc := cProg.run A x
    let ri := inProg.run A x
    match decodeCircuit rc.out with
    | some C =>
      let v := wordToBinVec C.numInputs ri.out
      let b := C.eval A v
      ⟨[b], rc.steps + ri.steps + C.size + 1, rc.queries ++ ri.queries ++ C.queries A v⟩
    | none => ⟨[false], rc.steps + ri.steps + 1, rc.queries ++ ri.queries⟩
  | .cappBand12, x =>
    match decodeCircuit x with
    | some C =>
      let (cnt, st, qs) := runCappBand12Loop A C 12
      let out := encodeRatPair cnt 12
      ⟨out, x.length + st + out.length + 1, qs⟩
    | none =>
      let out := encodeRatPair 0 1
      ⟨out, x.length + out.length + 1, []⟩
  | .prgAvgCirc gen seedPoly, x =>
    match decodeCircuit x with
    | some C =>
      let s := C.size
      let denom := max 1 (seedPoly.eval s)
      let (cnt, st, qs) := runPrgAvgLoop A (gen.run A) C s denom
      let out := encodeRatPair cnt denom
      ⟨out, x.length + st + out.length + 1, qs⟩
    | none =>
      let out := encodeRatPair 0 1
      ⟨out, x.length + out.length + 1, []⟩
  | .hsgSearch gen circGen seedPoly, x =>
    let rc := circGen.run A x
    match decodeCircuit rc.out with
    | some C =>
      let s := C.size
      let denom := max 1 (seedPoly.eval s)
      let (hit, st, qs) := runHsgSearchLoop A (gen.run A) C s denom
      ⟨[hit], rc.steps + st + 1, rc.queries ++ qs⟩
    | none => ⟨[false], rc.steps + 1, rc.queries⟩
  | .prgRangeDiag gen seedPoly, x =>
    let s := 2 ^ (x.length / (seedPoly.deg + 2))
    let count := seedPoly.eval s
    let (hit, st, qs) := runPrgRangeLoop (gen.run A) x s count
    ⟨[!hit], x.length + st + 1, qs⟩
  | .ratGtHalf p, x =>
    let rp := p.run A x
    let ans := match decodeRatPair rp.out with
      | some (num, denom) => decide (denom < 2 * num)
      | none => false
    ⟨[ans], rp.steps + 1, rp.queries⟩
  | .mkOracleIdCirc, x =>
    let out := encodeCircuit (oracleIdCircuit x.length)
    ⟨out, out.length + 1, []⟩

/-- Output binary word of `p` on input `x` with oracle `A`. -/
def OracleWordProg.eval (A : Oracle) (p : OracleWordProg) (x : Word) : Word :=
  (p.run A x).out

/-- Acceptance Boolean (head bit of output) of `p` on input `x` with oracle `A`. -/
def OracleWordProg.accepts (A : Oracle) (p : OracleWordProg) (x : Word) : Bool :=
  (p.eval A x).headD false

/-- Intrinsic step cost of `p` on input `x` with oracle `A`. -/
def OracleWordProg.steps (A : Oracle) (p : OracleWordProg) (x : Word) : Nat :=
  (p.run A x).steps

/-- Exact list of oracle queries asked by `p` on input `x` with oracle `A`. -/
def OracleWordProg.queries (A : Oracle) (p : OracleWordProg) (x : Word) : List Word :=
  (p.run A x).queries

/-- Output-length bound: every `OracleWordProg` satisfies `(p.eval A x).length ≤ p.steps A x`. -/
theorem OracleWordProg.eval_length_le_steps (A : Oracle) (p : OracleWordProg) (x : Word) :
    (p.eval A x).length ≤ p.steps A x := by
  unfold OracleWordProg.eval OracleWordProg.steps
  cases p with
  | const w => simp [OracleWordProg.run]
  | id => simp [OracleWordProg.run]
  | append p q =>
    have hp := p.eval_length_le_steps A x
    have hq := q.eval_length_le_steps A x
    unfold OracleWordProg.eval OracleWordProg.steps at hp hq
    simp only [OracleWordProg.run, List.length_append]
    omega
  | slice off len p => simp [OracleWordProg.run]; omega
  | bitNot p => simp [OracleWordProg.run]
  | bitAnd p q => simp [OracleWordProg.run]
  | bitOr p q => simp [OracleWordProg.run]
  | ifHead c t e =>
    simp only [OracleWordProg.run]
    split_ifs
    · have ht := t.eval_length_le_steps A x
      unfold OracleWordProg.eval OracleWordProg.steps at ht; dsimp only; omega
    · have he := e.eval_length_le_steps A x
      unfold OracleWordProg.eval OracleWordProg.steps at he; dsimp only; omega
  | comp f g =>
    have hf := f.eval_length_le_steps A (g.run A x).out
    unfold OracleWordProg.eval OracleWordProg.steps at hf
    simp only [OracleWordProg.run]; omega
  | pair p q => simp [OracleWordProg.run]; omega
  | unpairFst p => simp [OracleWordProg.run]; omega
  | unpairSnd p => simp [OracleWordProg.run]; omega
  | query p => simp [OracleWordProg.run]
  | evalCircuitAt cProg inProg =>
    simp only [OracleWordProg.run]
    cases decodeCircuit (cProg.run A x).out <;> simp
  | cappBand12 =>
    simp only [OracleWordProg.run]
    cases decodeCircuit x <;> simp <;> omega
  | prgAvgCirc gen seedPoly =>
    simp only [OracleWordProg.run]
    cases decodeCircuit x <;> simp <;> omega
  | hsgSearch gen circGen seedPoly =>
    simp only [OracleWordProg.run]
    cases decodeCircuit (circGen.run A x).out <;> simp
  | prgRangeDiag gen seedPoly => simp [OracleWordProg.run]
  | ratGtHalf p => simp [OracleWordProg.run]
  | mkOracleIdCirc => simp [OracleWordProg.run]

/-- Helper invariants (`queries.length ≤ steps` and `∀ q ∈ queries, q.length ≤ steps`) for
`runPrgAvgLoop`. -/
private theorem runPrgAvgLoop_bounds (A : Oracle) (gen : OracleWordProg)
    (hgen : ∀ y, (gen.run A y).queries.length ≤ (gen.run A y).steps ∧
      ∀ q ∈ (gen.run A y).queries, q.length ≤ (gen.run A y).steps)
    (C : OracleBoolCircuit) (s k : Nat) :
    (runPrgAvgLoop A (gen.run A) C s k).2.2.length ≤ (runPrgAvgLoop A (gen.run A) C s k).2.1 ∧
    ∀ q ∈ (runPrgAvgLoop A (gen.run A) C s k).2.2,
      q.length ≤ (runPrgAvgLoop A (gen.run A) C s k).2.1 := by
  induction k with
  | zero => simp [runPrgAvgLoop]
  | succ k ih =>
    simp only [runPrgAvgLoop]
    rcases hprev : runPrgAvgLoop A (gen.run A) C s k with ⟨acc, st, qs⟩
    rw [hprev] at ih
    dsimp only at ih ⊢
    set arg := pairWord (List.replicate s true) (natToBin k)
    have hg := hgen arg
    have hc1 := C.queries_length_le A (wordToBinVec C.numInputs (gen.run A arg).out)
    have hc2 := C.gates_length_lt_size
    have hcm := C.maxQueryLen_lt_size
    constructor
    · simp only [List.length_append]
      omega
    · intro q hq
      simp only [List.mem_append] at hq
      rcases hq with (h1 | h2) | h3
      · have := ih.2 q h1; omega
      · have := hg.2 q h2; omega
      · have := C.query_len_le_maxQueryLen A _ h3; omega

/-- Helper invariants for `runHsgSearchLoop`. -/
private theorem runHsgSearchLoop_bounds (A : Oracle) (gen : OracleWordProg)
    (hgen : ∀ y, (gen.run A y).queries.length ≤ (gen.run A y).steps ∧
      ∀ q ∈ (gen.run A y).queries, q.length ≤ (gen.run A y).steps)
    (C : OracleBoolCircuit) (s k : Nat) :
    (runHsgSearchLoop A (gen.run A) C s k).2.2.length ≤
      (runHsgSearchLoop A (gen.run A) C s k).2.1 ∧
    ∀ q ∈ (runHsgSearchLoop A (gen.run A) C s k).2.2,
      q.length ≤ (runHsgSearchLoop A (gen.run A) C s k).2.1 := by
  induction k with
  | zero => simp [runHsgSearchLoop]
  | succ k ih =>
    simp only [runHsgSearchLoop]
    rcases hprev : runHsgSearchLoop A (gen.run A) C s k with ⟨hit, st, qs⟩
    rw [hprev] at ih
    dsimp only at ih ⊢
    set arg := pairWord (List.replicate s true) (natToBin k)
    have hg := hgen arg
    have hc1 := C.queries_length_le A (wordToBinVec C.numInputs (gen.run A arg).out)
    have hc2 := C.gates_length_lt_size
    have hcm := C.maxQueryLen_lt_size
    constructor
    · simp only [List.length_append]
      omega
    · intro q hq
      simp only [List.mem_append] at hq
      rcases hq with (h1 | h2) | h3
      · have := ih.2 q h1; omega
      · have := hg.2 q h2; omega
      · have := C.query_len_le_maxQueryLen A _ h3; omega

/-- Helper invariants for `runPrgRangeLoop`. -/
private theorem runPrgRangeLoop_bounds (A : Oracle) (gen : OracleWordProg)
    (hgen : ∀ y, (gen.run A y).queries.length ≤ (gen.run A y).steps ∧
      ∀ q ∈ (gen.run A y).queries, q.length ≤ (gen.run A y).steps)
    (y : Word) (s k : Nat) :
    (runPrgRangeLoop (gen.run A) y s k).2.2.length ≤
      (runPrgRangeLoop (gen.run A) y s k).2.1 ∧
    ∀ q ∈ (runPrgRangeLoop (gen.run A) y s k).2.2,
      q.length ≤ (runPrgRangeLoop (gen.run A) y s k).2.1 := by
  induction k with
  | zero => simp [runPrgRangeLoop]
  | succ k ih =>
    simp only [runPrgRangeLoop]
    rcases hprev : runPrgRangeLoop (gen.run A) y s k with ⟨hit, st, qs⟩
    rw [hprev] at ih
    dsimp only at ih ⊢
    have hg := hgen (pairWord (List.replicate s true) (natToBin k))
    constructor
    · simp only [List.length_append]; omega
    · intro q hq
      simp only [List.mem_append] at hq
      rcases hq with h1 | h2
      · have := ih.2 q h1; omega
      · have := hg.2 q h2; omega

/-- Helper invariants for `runCappBand12Loop`. -/
private theorem runCappBand12Loop_bounds (A : Oracle) (C : OracleBoolCircuit) (k : Nat) :
    (runCappBand12Loop A C k).2.2.length ≤ (runCappBand12Loop A C k).2.1 ∧
    ∀ q ∈ (runCappBand12Loop A C k).2.2, q.length ≤ (runCappBand12Loop A C k).2.1 := by
  induction k with
  | zero => simp [runCappBand12Loop]
  | succ k ih =>
    simp only [runCappBand12Loop]
    rcases hprev : runCappBand12Loop A C k with ⟨acc, st, qs⟩
    rw [hprev] at ih
    dsimp only at ih ⊢
    constructor
    · simp only [List.length_append, List.length_singleton]; omega
    · intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with h1 | rfl
      · have := ih.2 q h1; omega
      · omega

/-- Fundamental resource invariants for every `OracleWordProg`: the number of oracle queries and
the bit-length of every oracle query are both bounded by `p.steps A x`. -/
theorem OracleWordProg.query_bounds (A : Oracle) (p : OracleWordProg) :
    ∀ x : Word, (p.run A x).queries.length ≤ (p.run A x).steps ∧
      ∀ q ∈ (p.run A x).queries, q.length ≤ (p.run A x).steps := by
  induction p with
  | const w => intro x; simp [OracleWordProg.run]
  | id => intro x; simp [OracleWordProg.run]
  | append p q ihp ihq =>
    intro x
    have hp := ihp x; have hq := ihq x
    refine ⟨by simp [OracleWordProg.run]; omega, fun u hu => ?_⟩
    simp only [OracleWordProg.run, List.mem_append] at hu ⊢
    rcases hu with h1 | h2
    · have := hp.2 u h1; omega
    · have := hq.2 u h2; omega
  | slice off len p ihp =>
    intro x
    have hp := ihp x
    exact ⟨by simp [OracleWordProg.run]; omega, fun u hu => by
      have := hp.2 u hu; simp [OracleWordProg.run]; omega⟩
  | bitNot p ihp =>
    intro x
    have hp := ihp x
    exact ⟨by simp [OracleWordProg.run]; omega, fun u hu => by
      have := hp.2 u hu; simp [OracleWordProg.run]; omega⟩
  | bitAnd p q ihp ihq =>
    intro x
    have hp := ihp x; have hq := ihq x
    refine ⟨by simp [OracleWordProg.run]; omega, fun u hu => ?_⟩
    simp only [OracleWordProg.run, List.mem_append] at hu ⊢
    rcases hu with h1 | h2
    · have := hp.2 u h1; omega
    · have := hq.2 u h2; omega
  | bitOr p q ihp ihq =>
    intro x
    have hp := ihp x; have hq := ihq x
    refine ⟨by simp [OracleWordProg.run]; omega, fun u hu => ?_⟩
    simp only [OracleWordProg.run, List.mem_append] at hu ⊢
    rcases hu with h1 | h2
    · have := hp.2 u h1; omega
    · have := hq.2 u h2; omega
  | ifHead c t e ihc iht ihe =>
    intro x
    have hc := ihc x
    simp only [OracleWordProg.run]
    split_ifs
    · have ht := iht x
      refine ⟨by simp; omega, fun u hu => ?_⟩
      dsimp only at hu ⊢
      simp only [List.mem_append] at hu
      rcases hu with h1 | h2
      · have := hc.2 u h1; omega
      · have := ht.2 u h2; omega
    · have he := ihe x
      refine ⟨by simp; omega, fun u hu => ?_⟩
      dsimp only at hu ⊢
      simp only [List.mem_append] at hu
      rcases hu with h1 | h2
      · have := hc.2 u h1; omega
      · have := he.2 u h2; omega
  | comp f g ihf ihg =>
    intro x
    have hg := ihg x
    have hf := ihf (g.run A x).out
    refine ⟨by simp [OracleWordProg.run]; omega, fun u hu => ?_⟩
    simp only [OracleWordProg.run, List.mem_append] at hu ⊢
    rcases hu with h1 | h2
    · have := hg.2 u h1; omega
    · have := hf.2 u h2; omega
  | pair p q ihp ihq =>
    intro x
    have hp := ihp x; have hq := ihq x
    refine ⟨by simp [OracleWordProg.run]; omega, fun u hu => ?_⟩
    simp only [OracleWordProg.run, List.mem_append] at hu ⊢
    rcases hu with h1 | h2
    · have := hp.2 u h1; omega
    · have := hq.2 u h2; omega
  | unpairFst p ihp =>
    intro x; have hp := ihp x
    exact ⟨by simp [OracleWordProg.run]; omega, fun u hu => by
      have := hp.2 u hu; simp [OracleWordProg.run]; omega⟩
  | unpairSnd p ihp =>
    intro x; have hp := ihp x
    exact ⟨by simp [OracleWordProg.run]; omega, fun u hu => by
      have := hp.2 u hu; simp [OracleWordProg.run]; omega⟩
  | query p ihp =>
    intro x; have hp := ihp x
    refine ⟨by simp [OracleWordProg.run]; omega, fun u hu => ?_⟩
    simp only [OracleWordProg.run, List.mem_append, List.mem_singleton] at hu ⊢
    rcases hu with h1 | rfl
    · have := hp.2 u h1; omega
    · omega
  | evalCircuitAt cProg inProg ihc ihi =>
    intro x
    have hc := ihc x; have hi := ihi x
    simp only [OracleWordProg.run]
    cases hdec : decodeCircuit (cProg.run A x).out with
    | none =>
      refine ⟨by simp; omega, fun u hu => ?_⟩
      dsimp only at hu ⊢
      simp only [List.mem_append] at hu
      rcases hu with h1 | h2
      · have := hc.2 u h1; omega
      · have := hi.2 u h2; omega
    | some C =>
      have hcq := C.queries_length_le A (wordToBinVec C.numInputs (inProg.run A x).out)
      have hcg := C.gates_length_lt_size
      have hcm := C.maxQueryLen_lt_size
      refine ⟨by simp; omega, fun u hu => ?_⟩
      dsimp only at hu ⊢
      simp only [List.mem_append] at hu
      rcases hu with (h1 | h2) | h3
      · have := hc.2 u h1; omega
      · have := hi.2 u h2; omega
      · have := C.query_len_le_maxQueryLen A _ h3; omega
  | cappBand12 =>
    intro x
    simp only [OracleWordProg.run]
    cases decodeCircuit x with
    | none => simp
    | some C =>
      dsimp only
      have hb := runCappBand12Loop_bounds A C 12
      rcases hlp : runCappBand12Loop A C 12 with ⟨cnt, st, qs⟩
      rw [hlp] at hb
      dsimp only at hb ⊢
      exact ⟨by omega, fun u hu => by have := hb.2 u hu; omega⟩
  | prgAvgCirc gen seedPoly ihg =>
    intro x
    simp only [OracleWordProg.run]
    cases decodeCircuit x with
    | none => simp
    | some C =>
      dsimp only
      have hb := runPrgAvgLoop_bounds A gen ihg C C.size (max 1 (seedPoly.eval C.size))
      rcases hlp : runPrgAvgLoop A (gen.run A) C C.size (max 1 (seedPoly.eval C.size)) with
        ⟨cnt, st, qs⟩
      rw [hlp] at hb
      dsimp only at hb ⊢
      exact ⟨by omega, fun u hu => by have := hb.2 u hu; omega⟩
  | hsgSearch gen circGen seedPoly ihg ihc =>
    intro x
    have hc := ihc x
    simp only [OracleWordProg.run]
    cases decodeCircuit (circGen.run A x).out with
    | none => exact ⟨by dsimp only; omega, fun u hu => by have := hc.2 u hu; dsimp only; omega⟩
    | some C =>
      dsimp only
      have hb := runHsgSearchLoop_bounds A gen ihg C C.size (max 1 (seedPoly.eval C.size))
      rcases hlp : runHsgSearchLoop A (gen.run A) C C.size (max 1 (seedPoly.eval C.size)) with
        ⟨hit, st, qs⟩
      rw [hlp] at hb
      dsimp only at hb ⊢
      refine ⟨by simp; omega, fun u hu => ?_⟩
      simp only [List.mem_append] at hu
      rcases hu with h1 | h2
      · have := hc.2 u h1; omega
      · have := hb.2 u h2; omega
  | prgRangeDiag gen seedPoly ihg =>
    intro x
    have hb := runPrgRangeLoop_bounds A gen ihg x
      (2 ^ (x.length / (seedPoly.deg + 2))) (seedPoly.eval (2 ^ (x.length / (seedPoly.deg + 2))))
    simp only [OracleWordProg.run]
    rcases hlp : runPrgRangeLoop (gen.run A) x
      (2 ^ (x.length / (seedPoly.deg + 2))) (seedPoly.eval (2 ^ (x.length / (seedPoly.deg + 2)))) with
      ⟨hit, st, qs⟩
    rw [hlp] at hb
    dsimp only at hb ⊢
    exact ⟨by omega, fun u hu => by have := hb.2 u hu; omega⟩
  | ratGtHalf p ihp =>
    intro x; have hp := ihp x
    exact ⟨by simp [OracleWordProg.run]; omega, fun u hu => by
      have := hp.2 u hu; simp [OracleWordProg.run]; omega⟩
  | mkOracleIdCirc => intro x; simp [OracleWordProg.run]

/-- Number of queries asked by `p` is bounded by `p.steps A x`. -/
theorem OracleWordProg.queries_length_le_steps (A : Oracle) (p : OracleWordProg) (x : Word) :
    (p.queries A x).length ≤ p.steps A x :=
  (p.query_bounds A x).1

/-- Every query asked by `p` has length bounded by `p.steps A x`. -/
theorem OracleWordProg.query_len_le_steps (A : Oracle) (p : OracleWordProg) (x : Word)
    {q : Word} (hq : q ∈ p.queries A x) : q.length ≤ p.steps A x :=
  (p.query_bounds A x).2 q hq

/-- Oracle agreement helper for `runPrgAvgLoop`. -/
private theorem runPrgAvgLoop_congr (A₁ A₂ : Oracle) (gen : OracleWordProg)
    (ihg : ∀ y, (∀ q ∈ (gen.run A₁ y).queries, A₂ q = A₁ q) → gen.run A₂ y = gen.run A₁ y)
    (C : OracleBoolCircuit) (s k : Nat)
    (hagree : ∀ q ∈ (runPrgAvgLoop A₁ (gen.run A₁) C s k).2.2, A₂ q = A₁ q) :
    runPrgAvgLoop A₂ (gen.run A₂) C s k = runPrgAvgLoop A₁ (gen.run A₁) C s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runPrgAvgLoop] at hagree ⊢
    have hprev := ih (fun q hq => hagree q (List.mem_append_left _ (List.mem_append_left _ hq)))
    rw [hprev]
    have hgen := ihg (pairWord (List.replicate s true) (natToBin k))
      (fun q hq => hagree q (List.mem_append_left _ (List.mem_append_right _ hq)))
    rw [hgen]
    have hcirc := C.eval_congr_queries A₁ A₂
      (wordToBinVec C.numInputs (gen.run A₁ (pairWord (List.replicate s true) (natToBin k))).out)
      (fun q hq => hagree q (List.mem_append_right _ hq))
    rw [hcirc.1, hcirc.2]

/-- Oracle agreement helper for `runHsgSearchLoop`. -/
private theorem runHsgSearchLoop_congr (A₁ A₂ : Oracle) (gen : OracleWordProg)
    (ihg : ∀ y, (∀ q ∈ (gen.run A₁ y).queries, A₂ q = A₁ q) → gen.run A₂ y = gen.run A₁ y)
    (C : OracleBoolCircuit) (s k : Nat)
    (hagree : ∀ q ∈ (runHsgSearchLoop A₁ (gen.run A₁) C s k).2.2, A₂ q = A₁ q) :
    runHsgSearchLoop A₂ (gen.run A₂) C s k = runHsgSearchLoop A₁ (gen.run A₁) C s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runHsgSearchLoop] at hagree ⊢
    have hprev := ih (fun q hq => hagree q (List.mem_append_left _ (List.mem_append_left _ hq)))
    rw [hprev]
    have hgen := ihg (pairWord (List.replicate s true) (natToBin k))
      (fun q hq => hagree q (List.mem_append_left _ (List.mem_append_right _ hq)))
    rw [hgen]
    have hcirc := C.eval_congr_queries A₁ A₂
      (wordToBinVec C.numInputs (gen.run A₁ (pairWord (List.replicate s true) (natToBin k))).out)
      (fun q hq => hagree q (List.mem_append_right _ hq))
    rw [hcirc.1, hcirc.2]

/-- Oracle agreement helper for `runPrgRangeLoop`. -/
private theorem runPrgRangeLoop_congr (A₁ A₂ : Oracle) (gen : OracleWordProg)
    (ihg : ∀ y, (∀ q ∈ (gen.run A₁ y).queries, A₂ q = A₁ q) → gen.run A₂ y = gen.run A₁ y)
    (y : Word) (s k : Nat)
    (hagree : ∀ q ∈ (runPrgRangeLoop (gen.run A₁) y s k).2.2, A₂ q = A₁ q) :
    runPrgRangeLoop (gen.run A₂) y s k = runPrgRangeLoop (gen.run A₁) y s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runPrgRangeLoop] at hagree ⊢
    have hprev := ih (fun q hq => hagree q (List.mem_append_left _ hq))
    have hgen := ihg (pairWord (List.replicate s true) (natToBin k))
      (fun q hq => hagree q (List.mem_append_right _ hq))
    rw [hprev, hgen]

/-- Oracle agreement helper for `runCappBand12Loop`. -/
private theorem runCappBand12Loop_congr (A₁ A₂ : Oracle) (C : OracleBoolCircuit) (k : Nat)
    (hagree : ∀ q ∈ (runCappBand12Loop A₁ C k).2.2, A₂ q = A₁ q) :
    runCappBand12Loop A₂ C k = runCappBand12Loop A₁ C k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runCappBand12Loop] at hagree ⊢
    have hprev := ih (fun q hq => hagree q (List.mem_append_left _ hq))
    have hcur := hagree (cappQuery C (k + 1)) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [hprev, hcur]

/-- Exact oracle-agreement invariance for `OracleWordProg.run`: if `A₂` agrees with `A₁` on every
query in `p.queries A₁ x`, then `p` produces the exact same output, steps, and query trace. -/
theorem OracleWordProg.run_congr_queries (A₁ A₂ : Oracle) (p : OracleWordProg) :
    ∀ x : Word, (∀ q ∈ (p.run A₁ x).queries, A₂ q = A₁ q) →
      p.run A₂ x = p.run A₁ x := by
  induction p with
  | const w => intro _ _; rfl
  | id => intro _ _; rfl
  | append p q ihp ihq =>
    intro x hagree
    simp only [OracleWordProg.run] at hagree ⊢
    rw [ihp x (fun u hu => hagree u (List.mem_append_left _ hu)),
        ihq x (fun u hu => hagree u (List.mem_append_right _ hu))]
  | slice off len p ihp =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢; rw [ihp x hagree]
  | bitNot p ihp =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢; rw [ihp x hagree]
  | bitAnd p q ihp ihq =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    rw [ihp x (fun u hu => hagree u (List.mem_append_left _ hu)),
        ihq x (fun u hu => hagree u (List.mem_append_right _ hu))]
  | bitOr p q ihp ihq =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    rw [ihp x (fun u hu => hagree u (List.mem_append_left _ hu)),
        ihq x (fun u hu => hagree u (List.mem_append_right _ hu))]
  | ifHead c t e ihc iht ihe =>
    intro x hagree
    simp only [OracleWordProg.run] at hagree ⊢
    cases hcond : (c.run A₁ x).out.headD false with
    | true =>
      simp only [hcond, ↓reduceIte] at hagree
      have hc := ihc x (fun u hu => hagree u (List.mem_append_left _ hu))
      have ht := iht x (fun u hu => hagree u (List.mem_append_right _ hu))
      rw [hc]
      simp only [hcond, ↓reduceIte, ht]
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hagree
      have hc := ihc x (fun u hu => hagree u (List.mem_append_left _ hu))
      have he := ihe x (fun u hu => hagree u (List.mem_append_right _ hu))
      rw [hc]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, he]
  | comp f g ihf ihg =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    have hg := ihg x (fun u hu => hagree u (List.mem_append_left _ hu))
    rw [hg, ihf (g.run A₁ x).out (fun u hu => hagree u (List.mem_append_right _ hu))]
  | pair p q ihp ihq =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    rw [ihp x (fun u hu => hagree u (List.mem_append_left _ hu)),
        ihq x (fun u hu => hagree u (List.mem_append_right _ hu))]
  | unpairFst p ihp =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢; rw [ihp x hagree]
  | unpairSnd p ihp =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢; rw [ihp x hagree]
  | query p ihp =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    have hp := ihp x (fun u hu => hagree u (List.mem_append_left _ hu))
    have hq := hagree (p.run A₁ x).out (List.mem_append_right _ (List.mem_singleton_self _))
    rw [hp, hq]
  | evalCircuitAt cProg inProg ihc ihi =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    cases hdec : decodeCircuit (cProg.run A₁ x).out with
    | none =>
      rw [hdec] at hagree; dsimp only at hagree
      have hc := ihc x (fun u hu => hagree u (List.mem_append_left _ hu))
      have hi := ihi x (fun u hu => hagree u (List.mem_append_right _ hu))
      rw [hc, hi, hdec]
    | some C =>
      rw [hdec] at hagree; dsimp only at hagree
      have hc := ihc x (fun u hu => hagree u (List.mem_append_left _ (List.mem_append_left _ hu)))
      have hi := ihi x (fun u hu => hagree u (List.mem_append_left _ (List.mem_append_right _ hu)))
      rw [hc, hi, hdec]; dsimp only
      have hcirc := C.eval_congr_queries A₁ A₂
        (wordToBinVec C.numInputs (inProg.run A₁ x).out)
        (fun u hu => hagree u (List.mem_append_right _ hu))
      rw [hcirc.1, hcirc.2]
  | cappBand12 =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    cases hdec : decodeCircuit x with
    | none => rfl
    | some C =>
      rw [hdec] at hagree; dsimp only at hagree ⊢
      rw [runCappBand12Loop_congr A₁ A₂ C 12 hagree]
  | prgAvgCirc gen seedPoly ihg =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    cases hdec : decodeCircuit x with
    | none => rfl
    | some C =>
      rw [hdec] at hagree; dsimp only at hagree ⊢
      rw [runPrgAvgLoop_congr A₁ A₂ gen ihg C C.size (max 1 (seedPoly.eval C.size)) hagree]
  | hsgSearch gen circGen seedPoly ihg ihc =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    cases hdec : decodeCircuit (circGen.run A₁ x).out with
    | none =>
      rw [hdec] at hagree; dsimp only at hagree
      have hc := ihc x hagree
      rw [hc, hdec]
    | some C =>
      rw [hdec] at hagree; dsimp only at hagree
      have hc := ihc x (fun u hu => hagree u (List.mem_append_left _ hu))
      rw [hc, hdec]; dsimp only
      rw [runHsgSearchLoop_congr A₁ A₂ gen ihg C C.size (max 1 (seedPoly.eval C.size))
        (fun u hu => hagree u (List.mem_append_right _ hu))]
  | prgRangeDiag gen seedPoly ihg =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢
    rw [runPrgRangeLoop_congr A₁ A₂ gen ihg x (2 ^ (x.length / (seedPoly.deg + 2)))
      (seedPoly.eval (2 ^ (x.length / (seedPoly.deg + 2)))) hagree]
  | ratGtHalf p ihp =>
    intro x hagree; simp only [OracleWordProg.run] at hagree ⊢; rw [ihp x hagree]
  | mkOracleIdCirc => intro _ _; rfl

/-- Explicit encoding of a `Word` into `Nat` via `Nat.pair`. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeWordNat bs) + 1

/-- Exact inverse decoder for `encodeWordNat`. -/
def decodeWordNat (n : Nat) : Word :=
  match n with
  | 0 => []
  | m + 1 =>
    let p := Nat.unpair m
    (p.1 == 1) :: decodeWordNat p.2
termination_by n
decreasing_by
  have hle := Nat.unpair_right_le m
  omega

/-- `decodeWordNat` inverts `encodeWordNat`. -/
@[simp] theorem decodeWordNat_encodeWordNat (w : Word) :
    decodeWordNat (encodeWordNat w) = w := by
  induction w with
  | nil => unfold encodeWordNat; rw [decodeWordNat]
  | cons b bs ih =>
    unfold encodeWordNat
    rw [decodeWordNat]
    simp only [Nat.unpair_pair, ih]
    cases b <;> rfl

/-- Explicit encoding of `PolyBound` into `Nat`. -/
def encodePolyNat (p : PolyBound) : Nat :=
  Nat.pair p.coeff p.deg

/-- Exact inverse decoder for `encodePolyNat`. -/
def decodePolyNat (n : Nat) : PolyBound :=
  let p := Nat.unpair n
  ⟨p.1, p.2⟩

/-- `decodePolyNat` inverts `encodePolyNat`. -/
@[simp] theorem decodePolyNat_encodePolyNat (p : PolyBound) :
    decodePolyNat (encodePolyNat p) = p := by
  cases p; simp [decodePolyNat, encodePolyNat]

/-- Explicit injective `Nat` encoding of `OracleWordProg` (tagged via `20 * payload + tag`). -/
def encodeProg : OracleWordProg → Nat
  | .const w => 20 * encodeWordNat w + 0
  | .id => 1
  | .append p q => 20 * Nat.pair (encodeProg p) (encodeProg q) + 2
  | .slice off len p => 20 * Nat.pair (Nat.pair off len) (encodeProg p) + 3
  | .bitNot p => 20 * encodeProg p + 4
  | .bitAnd p q => 20 * Nat.pair (encodeProg p) (encodeProg q) + 5
  | .bitOr p q => 20 * Nat.pair (encodeProg p) (encodeProg q) + 6
  | .ifHead c t e => 20 * Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e)) + 7
  | .comp f g => 20 * Nat.pair (encodeProg f) (encodeProg g) + 8
  | .pair p q => 20 * Nat.pair (encodeProg p) (encodeProg q) + 9
  | .unpairFst p => 20 * encodeProg p + 10
  | .unpairSnd p => 20 * encodeProg p + 11
  | .query p => 20 * encodeProg p + 12
  | .evalCircuitAt c i => 20 * Nat.pair (encodeProg c) (encodeProg i) + 13
  | .cappBand12 => 14
  | .prgAvgCirc g s => 20 * Nat.pair (encodeProg g) (encodePolyNat s) + 15
  | .hsgSearch g c s => 20 * Nat.pair (encodeProg g) (Nat.pair (encodeProg c) (encodePolyNat s)) + 16
  | .prgRangeDiag g s => 20 * Nat.pair (encodeProg g) (encodePolyNat s) + 17
  | .ratGtHalf p => 20 * encodeProg p + 18
  | .mkOracleIdCirc => 19

/-- Total inverse decoder `Nat → OracleWordProg` (returning `.id` on non-canonical codes). -/
def decodeProg (n : Nat) : OracleWordProg :=
  if _h0 : n = 0 then .const []
  else
    let pay := n / 20
    match n % 20 with
    | 0 => .const (decodeWordNat pay)
    | 1 => .id
    | 2 => let p := Nat.unpair pay; .append (decodeProg p.1) (decodeProg p.2)
    | 3 => let p := Nat.unpair pay; let q := Nat.unpair p.1; .slice q.1 q.2 (decodeProg p.2)
    | 4 => .bitNot (decodeProg pay)
    | 5 => let p := Nat.unpair pay; .bitAnd (decodeProg p.1) (decodeProg p.2)
    | 6 => let p := Nat.unpair pay; .bitOr (decodeProg p.1) (decodeProg p.2)
    | 7 =>
      let p := Nat.unpair pay; let q := Nat.unpair p.2
      .ifHead (decodeProg p.1) (decodeProg q.1) (decodeProg q.2)
    | 8 => let p := Nat.unpair pay; .comp (decodeProg p.1) (decodeProg p.2)
    | 9 => let p := Nat.unpair pay; .pair (decodeProg p.1) (decodeProg p.2)
    | 10 => .unpairFst (decodeProg pay)
    | 11 => .unpairSnd (decodeProg pay)
    | 12 => .query (decodeProg pay)
    | 13 => let p := Nat.unpair pay; .evalCircuitAt (decodeProg p.1) (decodeProg p.2)
    | 14 => .cappBand12
    | 15 => let p := Nat.unpair pay; .prgAvgCirc (decodeProg p.1) (decodePolyNat p.2)
    | 16 =>
      let p := Nat.unpair pay; let q := Nat.unpair p.2
      .hsgSearch (decodeProg p.1) (decodeProg q.1) (decodePolyNat q.2)
    | 17 => let p := Nat.unpair pay; .prgRangeDiag (decodeProg p.1) (decodePolyNat p.2)
    | 18 => .ratGtHalf (decodeProg pay)
    | _ => .mkOracleIdCirc
termination_by n
decreasing_by
  all_goals
    have h1 := Nat.unpair_left_le (n / 20)
    have h2 := Nat.unpair_right_le (n / 20)
    have h3 := Nat.unpair_left_le (Nat.unpair (n / 20)).2
    have h4 := Nat.unpair_right_le (Nat.unpair (n / 20)).2
    omega

/-- `decodeProg` is a left inverse to `encodeProg`, proving surjectivity of `decodeProg`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleWordProg) :
    decodeProg (encodeProg p) = p := by
  induction p with
  | const w =>
    cases w with
    | nil => unfold encodeProg encodeWordNat; rw [decodeProg]; simp
    | cons b bs =>
      unfold encodeProg; rw [decodeProg]
      have hne : encodeWordNat (b :: bs) ≠ 0 := by
        unfold encodeWordNat; omega
      simp [hne]
  | id => unfold encodeProg; rw [decodeProg]; simp
  | append p q ihp ihq =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp, ihq]
  | slice off len p ihp =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp]
  | bitNot p ihp =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp]
  | bitAnd p q ihp ihq =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp, ihq]
  | bitOr p q ihp ihq =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp, ihq]
  | ifHead c t e ihc iht ihe =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihc, iht, ihe]
  | comp f g ihf ihg =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihf, ihg]
  | pair p q ihp ihq =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp, ihq]
  | unpairFst p ihp =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp]
  | unpairSnd p ihp =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp]
  | query p ihp =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp]
  | evalCircuitAt c i ihc ihi =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihc, ihi]
  | cappBand12 => unfold encodeProg; rw [decodeProg]; simp
  | prgAvgCirc g s ihg =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihg]
  | hsgSearch g c s ihg ihc =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihg, ihc]
  | prgRangeDiag g s ihg =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihg]
  | ratGtHalf p ihp =>
    unfold encodeProg; rw [decodeProg]; simp [Nat.mul_add_div, ihp]
  | mkOracleIdCirc => unfold encodeProg; rw [decodeProg]; simp

/-! ## Section 4: Relativized Complexity Classes and Six Full-Derandomization Notions -/

/-- Relativized deterministic polynomial time `P^A`. -/
def InPA (A : Oracle) (L : Language) : Prop :=
  ∃ (p : OracleWordProg) (t : PolyBound),
    ∀ x : Word, p.steps A x ≤ t.eval x.length ∧ p.accepts A x = L x

/-- Relativized deterministic promise polynomial time `PromiseP^A`. -/
def InPromisePA (A : Oracle) (P : PromiseProblem) : Prop :=
  ∃ (p : OracleWordProg) (t : PolyBound),
    (∀ x : Word, p.steps A x ≤ t.eval x.length) ∧ SolvesPromise (p.accepts A) P

/-- Relativized `PromiseBPP^A` via `P`-uniform `A`-oracle circuit verifiers (`≥ 2/3` vs `≤ 1/3`). -/
def InPromiseBPPA (A : Oracle) (P : PromiseProblem) : Prop :=
  ∃ (circGen : OracleWordProg) (t : PolyBound),
    (∀ x : Word, circGen.steps A x ≤ t.eval x.length) ∧
    (∀ x : Word, ∃ C : OracleBoolCircuit, circGen.eval A x = encodeCircuit C ∧
      (P.yes x → (2 : ℚ) / 3 ≤ acceptProb A C) ∧
      (P.no x → acceptProb A C ≤ (1 : ℚ) / 3))

/-- Relativized `PromiseRP^A` via `P`-uniform `A`-oracle circuit verifiers (`≥ 1/2` vs `= 0`). -/
def InPromiseRPA (A : Oracle) (P : PromiseProblem) : Prop :=
  ∃ (circGen : OracleWordProg) (t : PolyBound),
    (∀ x : Word, circGen.steps A x ≤ t.eval x.length) ∧
    (∀ x : Word, ∃ C : OracleBoolCircuit, circGen.eval A x = encodeCircuit C ∧
      (P.yes x → (1 : ℚ) / 2 ≤ acceptProb A C) ∧
      (P.no x → acceptProb A C = 0))

/-- Relativized bounded-error probabilistic polynomial time `BPP^A`. -/
def InBPPA (A : Oracle) (L : Language) : Prop :=
  InPromiseBPPA A (languageToPromise L)

/-- Relativized one-sided-error probabilistic polynomial time `RP^A` (with `2/3` vs `0` gap so
`RP^A ⊆ BPP^A` and `RP^A ⊆ PromiseRP^A` hold directly without amplification overhead). -/
def InRPA (A : Oracle) (L : Language) : Prop :=
  ∃ (circGen : OracleWordProg) (t : PolyBound),
    (∀ x : Word, circGen.steps A x ≤ t.eval x.length) ∧
    (∀ x : Word, ∃ C : OracleBoolCircuit, circGen.eval A x = encodeCircuit C ∧
      (L x = true → (2 : ℚ) / 3 ≤ acceptProb A C) ∧
      (L x = false → acceptProb A C = 0))

/-- Relativized nondeterministic polynomial time `NP^A`. -/
def InNPA (A : Oracle) (L : Language) : Prop :=
  ∃ (V : OracleWordProg) (t wit : PolyBound),
    (∀ u : Word, V.steps A u ≤ t.eval u.length) ∧
    (∀ x : Word, L x = true ↔ ∃ w : Word, w.length = wit.eval x.length ∧
      V.accepts A (pairWord x w) = true)

/-- Relativized Merlin–Arthur class `MA^A`. -/
def InMAA (A : Oracle) (L : Language) : Prop :=
  ∃ (circGen : OracleWordProg) (t wit : PolyBound),
    (∀ u : Word, circGen.steps A u ≤ t.eval u.length) ∧
    (∀ u : Word, ∃ C : OracleBoolCircuit, circGen.eval A u = encodeCircuit C) ∧
    (∀ x : Word,
      (L x = true → ∃ w : Word, w.length = wit.eval x.length ∧
        ∀ C : OracleBoolCircuit, circGen.eval A (pairWord x w) = encodeCircuit C →
          (2 : ℚ) / 3 ≤ acceptProb A C) ∧
      (L x = false → ∀ w : Word, w.length = wit.eval x.length →
        ∀ C : OracleBoolCircuit, circGen.eval A (pairWord x w) = encodeCircuit C →
          acceptProb A C ≤ (1 : ℚ) / 3))

/-- Relativized Arthur–Merlin class `AM^A`: Arthur draws public coins `r : BinVec (coin.eval |x|)`
first and Merlin responds with a polynomial-length witness `w` verified by `V^A`. -/
noncomputable def InAMA (A : Oracle) (L : Language) : Prop :=
  open Classical in
  ∃ (V : OracleWordProg) (t coin wit : PolyBound),
    (∀ u : Word, V.steps A u ≤ t.eval u.length) ∧
    (∀ x : Word,
      let m := coin.eval x.length
      let good := (Finset.univ.filter fun r : BinVec m =>
        ∃ w : Word, w.length = wit.eval x.length ∧
          V.accepts A (pairWord (pairWord x (List.ofFn r)) w) = true).card
      (L x = true → (2 : ℚ) / 3 ≤ (good : ℚ) / (2 ^ m : ℚ)) ∧
      (L x = false → (good : ℚ) / (2 ^ m : ℚ) ≤ (1 : ℚ) / 3))

/-- Relativized linear-exponential deterministic time `E^A = DTIME^A(2^{O(n)})`. -/
def InEA (A : Oracle) (L : Language) : Prop :=
  ∃ (p : OracleWordProg) (c : Nat),
    ∀ x : Word, p.steps A x ≤ 2 ^ (c * (x.length + 1)) ∧ p.accepts A x = L x

/-- Non-uniform polynomial-size `A`-oracle circuit class `SIZE^A(poly)`. -/
def InSIZEPolyA (A : Oracle) (L : Language) : Prop :=
  ∃ (sizePoly : PolyBound), ∀ n : Nat,
    ∃ C : OracleBoolCircuit, C.numInputs = n ∧ C.size ≤ sizePoly.eval n ∧
      ∀ x : BinVec C.numInputs, C.eval A x = L (List.ofFn x)

/-- Acceptance count of circuit `C` over the first `seedCount` seeds of generator `gen`. -/
def prgAcceptCount (A : Oracle) (gen : OracleWordProg) (C : OracleBoolCircuit)
    (s seedCount : Nat) : Nat :=
  ((Finset.range seedCount).filter fun i =>
    C.eval A (wordToBinVec C.numInputs
      (gen.eval A (pairWord (List.replicate s true) (natToBin i)))) = true).card

/-- Empirical acceptance probability of circuit `C` over the `seedCount` seeds of `gen`. -/
def prgAcceptProb (A : Oracle) (gen : OracleWordProg) (C : OracleBoolCircuit)
    (s seedCount : Nat) : ℚ :=
  (prgAcceptCount A gen C s seedCount : ℚ) / (seedCount : ℚ)

/-- **Notion 1 (`HasBlackBoxPRG A`):** Existence of a polynomial-time computable `A`-oracle PRG
stretching `O(log s)` seed bits (`seedPoly.eval s` seeds) that strictly `1/6`-fools every
size-`≤ s` `A`-oracle circuit. -/
def HasBlackBoxPRG (A : Oracle) : Prop :=
  ∃ (gen : OracleWordProg) (timePoly seedPoly : PolyBound),
    1 ≤ seedPoly.coeff ∧
    (∀ s i : Nat, i < seedPoly.eval s →
      gen.steps A (pairWord (List.replicate s true) (natToBin i)) ≤ timePoly.eval s) ∧
    (∀ (s : Nat) (C : OracleBoolCircuit), C.size ≤ s →
      |prgAcceptProb A gen C s (seedPoly.eval s) - acceptProb A C| < (1 : ℚ) / 6)

/-- **Notion 2 (`HasBlackBoxHSG A`):** Existence of a polynomial-time computable `A`-oracle
hitting-set generator (`seedPoly.eval s` seeds) hitting every size-`≤ s` `A`-oracle circuit with
`acceptProb A C ≥ 1/2`. -/
def HasBlackBoxHSG (A : Oracle) : Prop :=
  ∃ (gen : OracleWordProg) (timePoly seedPoly : PolyBound),
    1 ≤ seedPoly.coeff ∧
    (∀ s i : Nat, i < seedPoly.eval s →
      gen.steps A (pairWord (List.replicate s true) (natToBin i)) ≤ timePoly.eval s) ∧
    (∀ (s : Nat) (C : OracleBoolCircuit), C.size ≤ s → (1 : ℚ) / 2 ≤ acceptProb A C →
      ∃ i < seedPoly.eval s,
        C.eval A (wordToBinVec C.numInputs
          (gen.eval A (pairWord (List.replicate s true) (natToBin i)))) = true)

/-- **Notion 3 (`CAPPInP A`):** Deterministic `P^A` algorithm approximating `acceptProb A C` of
every `A`-oracle circuit `C` within strict additive error `1/6`. -/
def CAPPInP (A : Oracle) : Prop :=
  ∃ (prog : OracleWordProg) (timePoly : PolyBound),
    (∀ C : OracleBoolCircuit,
      prog.steps A (encodeCircuit C) ≤ timePoly.eval (encodeCircuit C).length) ∧
    (∀ C : OracleBoolCircuit,
      ∃ num denom : Nat,
        decodeRatPair (prog.eval A (encodeCircuit C)) = some (num, denom) ∧
        0 < denom ∧
        |(num : ℚ) / (denom : ℚ) - acceptProb A C| < (1 : ℚ) / 6)

/-- **Notion 4 (`PromiseBPPeqPromiseP A`):** Every promise problem in `PromiseBPP^A` lies in
`PromiseP^A`. -/
def PromiseBPPeqPromiseP (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InPromiseBPPA A P → InPromisePA A P

/-- Companion promise derandomization notion: `PromiseRP^A ⊆ PromiseP^A`. -/
def PromiseRPeqPromiseP (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InPromiseRPA A P → InPromisePA A P

/-- **Notion 5a (`BPPEqP A`):** Every total language in `BPP^A` lies in `P^A`. -/
def BPPEqP (A : Oracle) : Prop :=
  ∀ L : Language, InBPPA A L → InPA A L

/-- **Notion 5b (`RPEqP A`):** Every total language in `RP^A` lies in `P^A`. -/
def RPEqP (A : Oracle) : Prop :=
  ∀ L : Language, InRPA A L → InPA A L

/-- **Notion 6a (`MAEqNP A`):** Every Merlin–Arthur language in `MA^A` lies in `NP^A`. -/
def MAEqNP (A : Oracle) : Prop :=
  ∀ L : Language, InMAA A L → InNPA A L

/-- **Notion 6b (`AMEqNP A`):** Every Arthur–Merlin language in `AM^A` lies in `NP^A`. -/
def AMEqNP (A : Oracle) : Prop :=
  ∀ L : Language, InAMA A L → InNPA A L

/-! ## Section 5: Unconditional Relativizing Implications and Circuit Lower Bounds -/

/-- Exact correspondence between `runPrgAvgLoop` accumulator and `prgAcceptCount`. -/
private theorem runPrgAvgLoop_fst_eq (A : Oracle) (gen : OracleWordProg)
    (C : OracleBoolCircuit) (s k : Nat) :
    (runPrgAvgLoop A (gen.run A) C s k).1 = prgAcceptCount A gen C s k := by
  induction k with
  | zero => simp [runPrgAvgLoop, prgAcceptCount]
  | succ k ih =>
    simp only [runPrgAvgLoop, prgAcceptCount, Finset.range_add_one, Finset.filter_insert]
    rw [ih]
    unfold prgAcceptCount OracleWordProg.eval
    by_cases h : C.eval A (wordToBinVec C.numInputs
        (gen.run A (pairWord (List.replicate s true) (natToBin k))).out) = true
    · simp [h]
    · simp [h]

/-- Step bound for `runPrgAvgLoop` when `gen` runs in `timePoly.eval s` steps. -/
private theorem runPrgAvgLoop_steps_le (A : Oracle) (gen : OracleWordProg)
    (timePoly : PolyBound) (C : OracleBoolCircuit) (s k : Nat)
    (hgen : ∀ i < k, gen.steps A (pairWord (List.replicate s true) (natToBin i)) ≤
      timePoly.eval s) :
    (runPrgAvgLoop A (gen.run A) C s k).2.1 ≤
      k * (timePoly.eval s + C.size + 2 * s + 2 + k) := by
  induction k with
  | zero => simp [runPrgAvgLoop]
  | succ k ih =>
    simp only [runPrgAvgLoop]
    have hprev := ih (fun i hi => hgen i (by omega))
    have hcur := hgen k (by omega)
    unfold OracleWordProg.steps at hcur
    have hbin := natToBin_length_le k
    simp only [pairWord_length, List.length_replicate]
    nlinarith

/-- Exact correspondence between `runHsgSearchLoop` hit flag and existential seed hitting. -/
private theorem runHsgSearchLoop_fst_iff (A : Oracle) (gen : OracleWordProg)
    (C : OracleBoolCircuit) (s k : Nat) :
    (runHsgSearchLoop A (gen.run A) C s k).1 = true ↔
      ∃ i < k, C.eval A (wordToBinVec C.numInputs
        (gen.eval A (pairWord (List.replicate s true) (natToBin i)))) = true := by
  induction k with
  | zero => simp [runHsgSearchLoop]
  | succ k ih =>
    simp only [runHsgSearchLoop, Bool.or_eq_true, ih, OracleWordProg.eval]
    constructor
    · rintro (⟨i, hi, hhit⟩ | hcur)
      · exact ⟨i, by omega, hhit⟩
      · exact ⟨k, by omega, hcur⟩
    · rintro ⟨i, hi, hhit⟩
      by_cases hik : i < k
      · exact Or.inl ⟨i, hik, hhit⟩
      · have : i = k := by omega
        subst this; exact Or.inr hhit

/-- Step bound for `runHsgSearchLoop`. -/
private theorem runHsgSearchLoop_steps_le (A : Oracle) (gen : OracleWordProg)
    (timePoly : PolyBound) (C : OracleBoolCircuit) (s k : Nat)
    (hgen : ∀ i < k, gen.steps A (pairWord (List.replicate s true) (natToBin i)) ≤
      timePoly.eval s) :
    (runHsgSearchLoop A (gen.run A) C s k).2.1 ≤
      k * (timePoly.eval s + C.size + 2 * s + 2 + k) := by
  induction k with
  | zero => simp [runHsgSearchLoop]
  | succ k ih =>
    simp only [runHsgSearchLoop]
    have hprev := ih (fun i hi => hgen i (by omega))
    have hcur := hgen k (by omega)
    unfold OracleWordProg.steps at hcur
    have hbin := natToBin_length_le k
    simp only [pairWord_length, List.length_replicate]
    nlinarith

/-- Exact correspondence between `runPrgRangeLoop` hit flag and range membership of `y`. -/
private theorem runPrgRangeLoop_fst_iff (A : Oracle) (gen : OracleWordProg)
    (y : Word) (s k : Nat) :
    (runPrgRangeLoop (gen.run A) y s k).1 = true ↔
      ∃ i < k, List.ofFn (wordToBinVec y.length
        (gen.eval A (pairWord (List.replicate s true) (natToBin i)))) = y := by
  induction k with
  | zero => simp [runPrgRangeLoop]
  | succ k ih =>
    simp only [runPrgRangeLoop, Bool.or_eq_true, decide_eq_true_eq, ih, OracleWordProg.eval]
    constructor
    · rintro (⟨i, hi, heq⟩ | hcur)
      · exact ⟨i, by omega, heq⟩
      · exact ⟨k, by omega, hcur⟩
    · rintro ⟨i, hi, heq⟩
      by_cases hik : i < k
      · exact Or.inl ⟨i, hik, heq⟩
      · have : i = k := by omega
        subst this; exact Or.inr heq

/-- Step bound for `runPrgRangeLoop`. -/
private theorem runPrgRangeLoop_steps_le (A : Oracle) (gen : OracleWordProg)
    (timePoly : PolyBound) (y : Word) (s k : Nat)
    (hgen : ∀ i < k, gen.steps A (pairWord (List.replicate s true) (natToBin i)) ≤
      timePoly.eval s) :
    (runPrgRangeLoop (gen.run A) y s k).2.1 ≤
      k * (timePoly.eval s + y.length + 2 * s + 2 + k) := by
  induction k with
  | zero => simp [runPrgRangeLoop]
  | succ k ih =>
    simp only [runPrgRangeLoop]
    have hprev := ih (fun i hi => hgen i (by omega))
    have hcur := hgen k (by omega)
    unfold OracleWordProg.steps at hcur
    have hbin := natToBin_length_le k
    simp only [pairWord_length, List.length_replicate]
    nlinarith

/-- **Implication 1 (`HasBlackBoxPRG A → HasBlackBoxHSG A`):** Any black-box `1/6`-PRG is a
black-box hitting-set generator for all circuits accepting at least `1/2` of their inputs. -/
theorem prg_implies_hsg (A : Oracle) (hprg : HasBlackBoxPRG A) : HasBlackBoxHSG A := by
  obtain ⟨gen, timePoly, seedPoly, hcoeff, hsteps, hfools⟩ := hprg
  refine ⟨gen, timePoly, seedPoly, hcoeff, hsteps, fun s C hsz hacc => ?_⟩
  have hfool := hfools s C hsz
  have hpos_seed : 0 < seedPoly.eval s := seedPoly.eval_pos hcoeff s
  have hprg_gt : (1 : ℚ) / 3 < prgAcceptProb A gen C s (seedPoly.eval s) := by
    have habs := abs_lt.mp hfool
    linarith
  have hcnt_pos : 0 < prgAcceptCount A gen C s (seedPoly.eval s) := by
    by_contra h0
    have hzero : prgAcceptCount A gen C s (seedPoly.eval s) = 0 := by omega
    simp [prgAcceptProb, hzero] at hprg_gt
    linarith
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcnt_pos
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  exact ⟨i, hi.1, hi.2⟩

/-- **Implication 2 (`HasBlackBoxPRG A → CAPPInP A`):** Averaging a circuit's outputs over all
`seedPoly.eval C.size` seeds of a black-box PRG approximates `acceptProb A C` within `< 1/6` in
deterministic polynomial time `P^A`. -/
theorem prg_implies_capp (A : Oracle) (hprg : HasBlackBoxPRG A) : CAPPInP A := by
  obtain ⟨gen, timePoly, seedPoly, hcoeff, hsteps, hfools⟩ := hprg
  let innerPoly : PolyBound :=
    (timePoly.add (PolyBound.linear 4)).add seedPoly
  let totalPoly : PolyBound :=
    ((seedPoly.mul innerPoly).add (PolyBound.linear 4)).add (seedPoly.mul (PolyBound.const 4))
  refine ⟨.prgAvgCirc gen seedPoly, totalPoly, ?_, ?_⟩
  · intro C
    have hsz : C.size ≤ (encodeCircuit C).length := circuit_size_le_encodeCircuit_length C
    have hpos : 1 ≤ seedPoly.eval C.size := seedPoly.eval_pos hcoeff C.size
    have hmax : max 1 (seedPoly.eval C.size) = seedPoly.eval C.size := Nat.max_eq_right hpos
    simp only [OracleWordProg.steps, OracleWordProg.run, decodeCircuit_encodeCircuit, hmax]
    have hloop := runPrgAvgLoop_steps_le A gen timePoly C C.size (seedPoly.eval C.size)
      (fun i hi => hsteps C.size i hi)
    have hcnt_le : (runPrgAvgLoop A (gen.run A) C C.size (seedPoly.eval C.size)).1 ≤
        seedPoly.eval C.size := by
      rw [runPrgAvgLoop_fst_eq]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hout_le : (encodeRatPair
        (runPrgAvgLoop A (gen.run A) C C.size (seedPoly.eval C.size)).1
        (seedPoly.eval C.size)).length ≤ 3 * seedPoly.eval C.size + 1 := by
      unfold encodeRatPair
      have h1 := natToBin_length_le (runPrgAvgLoop A (gen.run A) C C.size (seedPoly.eval C.size)).1
      have h2 := natToBin_length_le (seedPoly.eval C.size)
      simp only [pairWord_length]
      omega
    have hinner : timePoly.eval C.size + C.size + 2 * C.size + 2 + seedPoly.eval C.size ≤
        innerPoly.eval (encodeCircuit C).length := by
      have hm1 := timePoly.eval_mono hsz
      have hm2 := seedPoly.eval_mono hsz
      have hlin : C.size + 2 * C.size + 2 ≤ (PolyBound.linear 4).eval (encodeCircuit C).length := by
        simp only [PolyBound.eval_linear]; omega
      have ha1 := (timePoly.add (PolyBound.linear 4)).eval_add_le seedPoly (encodeCircuit C).length
      have ha2 := timePoly.eval_add_le (PolyBound.linear 4) (encodeCircuit C).length
      change _ ≤ ((timePoly.add (PolyBound.linear 4)).add seedPoly).eval (encodeCircuit C).length
      omega
    have hmul : seedPoly.eval C.size *
        (timePoly.eval C.size + C.size + 2 * C.size + 2 + seedPoly.eval C.size) ≤
        (seedPoly.mul innerPoly).eval (encodeCircuit C).length := by
      rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul (seedPoly.eval_mono hsz) hinner
    have ha3 := ((seedPoly.mul innerPoly).add (PolyBound.linear 4)).eval_add_le
      (seedPoly.mul (PolyBound.const 4)) (encodeCircuit C).length
    have ha4 := (seedPoly.mul innerPoly).eval_add_le (PolyBound.linear 4) (encodeCircuit C).length
    have hseed4 : 3 * seedPoly.eval C.size + 1 ≤
        (seedPoly.mul (PolyBound.const 4)).eval (encodeCircuit C).length := by
      rw [PolyBound.eval_mul, PolyBound.eval_const]
      have hm := seedPoly.eval_mono hsz
      omega
    have hxlin : (encodeCircuit C).length + 2 ≤ (PolyBound.linear 4).eval (encodeCircuit C).length := by
      simp only [PolyBound.eval_linear]; omega
    rcases hlp : runPrgAvgLoop A (gen.run A) C C.size (seedPoly.eval C.size) with ⟨cnt, st, qs⟩
    rw [hlp] at hloop hcnt_le hout_le
    dsimp only at hloop hcnt_le hout_le ⊢
    change (encodeCircuit C).length + st + (encodeRatPair cnt (seedPoly.eval C.size)).length + 1 ≤
      (((seedPoly.mul innerPoly).add (PolyBound.linear 4)).add
        (seedPoly.mul (PolyBound.const 4))).eval (encodeCircuit C).length
    omega
  · intro C
    have hpos : 1 ≤ seedPoly.eval C.size := seedPoly.eval_pos hcoeff C.size
    have hmax : max 1 (seedPoly.eval C.size) = seedPoly.eval C.size := Nat.max_eq_right hpos
    refine ⟨prgAcceptCount A gen C C.size (seedPoly.eval C.size), seedPoly.eval C.size, ?_,
      by omega, ?_⟩
    · simp only [OracleWordProg.eval, OracleWordProg.run, decodeCircuit_encodeCircuit, hmax,
        runPrgAvgLoop_fst_eq, decodeRatPair_encodeRatPair]
    · exact hfools C.size C le_rfl

/-- **Implication 3 (`CAPPInP A → PromiseBPPeqPromiseP A`):** Any deterministic `P^A` algorithm
approximating circuit acceptance probabilities within `< 1/6` decides every `PromiseBPP^A`
problem by thresholding the approximation at `1/2`. -/
theorem capp_implies_promiseBPP_eq_promiseP (A : Oracle) (hcapp : CAPPInP A) :
    PromiseBPPeqPromiseP A := by
  obtain ⟨cappProg, cappTime, hcappSteps, hcappApprox⟩ := hcapp
  intro P ⟨circGen, genTime, hgenSteps, hgenSpec⟩
  let D : OracleWordProg := .ratGtHalf (.comp cappProg circGen)
  let totalTime : PolyBound := (genTime.add (cappTime.comp genTime)).add (PolyBound.const 4)
  refine ⟨D, totalTime, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨C, hCeq, _, _⟩ := hgenSpec x
    have hg := hgenSteps x
    have hlen : (encodeCircuit C).length ≤ genTime.eval x.length := by
      have hl := circGen.eval_length_le_steps A x
      rw [hCeq] at hl
      omega
    have hc := hcappSteps C
    have hc' : cappProg.steps A (encodeCircuit C) ≤ (cappTime.comp genTime).eval x.length :=
      le_trans hc (le_trans (cappTime.eval_mono hlen) (cappTime.eval_comp_le genTime x.length))
    have ha1 := (genTime.add (cappTime.comp genTime)).eval_add_le (PolyBound.const 4) x.length
    have ha2 := genTime.eval_add_le (cappTime.comp genTime) x.length
    simp only [D, OracleWordProg.steps, OracleWordProg.run]
    have heval : (circGen.run A x).out = encodeCircuit C := hCeq
    rw [heval]
    unfold OracleWordProg.steps at hg hc'
    simp only [PolyBound.eval_const] at ha1
    change _ ≤ ((genTime.add (cappTime.comp genTime)).add (PolyBound.const 4)).eval x.length
    omega
  · intro x hyes
    obtain ⟨C, hCeq, hCyes, _⟩ := hgenSpec x
    obtain ⟨num, denom, hdec, hdenom, herr⟩ := hcappApprox C
    have hp : (2 : ℚ) / 3 ≤ acceptProb A C := hCyes hyes
    have hgt : (1 : ℚ) / 2 < (num : ℚ) / (denom : ℚ) := by
      have habs := abs_lt.mp herr
      linarith
    have hden_pos : (0 : ℚ) < (denom : ℚ) := by exact_mod_cast hdenom
    have hnat : denom < 2 * num := by
      have hq : (denom : ℚ) < 2 * (num : ℚ) := by
        rw [div_lt_div_iff₀ (by positivity) hden_pos] at hgt
        linarith
      exact_mod_cast hq
    simp only [D, OracleWordProg.accepts, OracleWordProg.eval, OracleWordProg.run]
    have heval : (circGen.run A x).out = encodeCircuit C := hCeq
    rw [heval]
    change (match decodeRatPair (cappProg.eval A (encodeCircuit C)) with
      | some (n, d) => decide (d < 2 * n)
      | none => false) = true
    rw [hdec]
    simpa using hnat
  · intro x hno
    obtain ⟨C, hCeq, _, hCno⟩ := hgenSpec x
    obtain ⟨num, denom, hdec, hdenom, herr⟩ := hcappApprox C
    have hp : acceptProb A C ≤ (1 : ℚ) / 3 := hCno hno
    have hlt : (num : ℚ) / (denom : ℚ) < (1 : ℚ) / 2 := by
      have habs := abs_lt.mp herr
      linarith
    have hden_pos : (0 : ℚ) < (denom : ℚ) := by exact_mod_cast hdenom
    have hnat : ¬ (denom < 2 * num) := by
      have hq : 2 * (num : ℚ) < (denom : ℚ) := by
        rw [div_lt_div_iff₀ hden_pos (by positivity)] at hlt
        linarith
      have hlt_nat : 2 * num < denom := by exact_mod_cast hq
      omega
    simp only [D, OracleWordProg.accepts, OracleWordProg.eval, OracleWordProg.run]
    have heval : (circGen.run A x).out = encodeCircuit C := hCeq
    rw [heval]
    change (match decodeRatPair (cappProg.eval A (encodeCircuit C)) with
      | some (n, d) => decide (d < 2 * n)
      | none => false) = false
    rw [hdec]
    simpa using hnat

/-- Every `RP^A` language lies in `BPP^A`. -/
theorem inRPA_implies_inBPPA (A : Oracle) {L : Language} (h : InRPA A L) : InBPPA A L := by
  obtain ⟨circGen, t, hsteps, hspec⟩ := h
  refine ⟨circGen, t, hsteps, fun x => ?_⟩
  obtain ⟨C, hCeq, hyes, hno⟩ := hspec x
  exact ⟨C, hCeq, hyes, fun hf => by rw [hno hf]; norm_num⟩

/-- Every `RP^A` language defines a `PromiseRP^A` instance via `languageToPromise`. -/
theorem inRPA_implies_inPromiseRPA (A : Oracle) {L : Language} (h : InRPA A L) :
    InPromiseRPA A (languageToPromise L) := by
  obtain ⟨circGen, t, hsteps, hspec⟩ := h
  refine ⟨circGen, t, hsteps, fun x => ?_⟩
  obtain ⟨C, hCeq, hyes, hno⟩ := hspec x
  exact ⟨C, hCeq, fun ht => by linarith [hyes ht], hno⟩

/-- Solving `languageToPromise L` in `PromiseP^A` decides `L` in `P^A`. -/
theorem inPromisePA_languageToPromise_implies_inPA (A : Oracle) {L : Language}
    (h : InPromisePA A (languageToPromise L)) : InPA A L := by
  obtain ⟨p, t, hsteps, hyes, hno⟩ := h
  refine ⟨p, t, fun x => ⟨hsteps x, ?_⟩⟩
  cases hLx : L x with
  | true => exact hyes x hLx
  | false => exact hno x hLx

/-- **Implication 4a (`PromiseBPPeqPromiseP A → BPPEqP A`):** Collapsing promise `BPP^A` to
promise `P^A` collapses total `BPP^A` to `P^A`. -/
theorem promiseBPP_eq_promiseP_implies_bpp_eq_p (A : Oracle) (h : PromiseBPPeqPromiseP A) :
    BPPEqP A :=
  fun _ hL => inPromisePA_languageToPromise_implies_inPA A (h _ hL)

/-- **Implication 4b (`BPPEqP A → RPEqP A`):** Derandomizing `BPP^A` derandomizes `RP^A`. -/
theorem bpp_eq_p_implies_rp_eq_p (A : Oracle) (h : BPPEqP A) : RPEqP A :=
  fun _ hL => h _ (inRPA_implies_inBPPA A hL)

/-- **Implication 4c (`PromiseBPPeqPromiseP A → MAEqNP A`):** Witness-checking reduction from
`MA^A` to `NP^A` via `PromiseBPP^A = PromiseP^A`: given an `MA^A` verifier `circGen(x, w)`,
the promise problem on `(x, w)` separating `≥ 2/3` from `≤ 1/3` lies in `PromiseBPP^A`, so its
`PromiseP^A` decider yields an `NP^A` verifier for `L`. -/
theorem promiseBPP_eq_promiseP_implies_ma_eq_np (A : Oracle) (h : PromiseBPPeqPromiseP A) :
    MAEqNP A := by
  intro L ⟨circGen, t, wit, hsteps, hvalid, hspec⟩
  let P : PromiseProblem := {
    yes := fun u => ∃ C : OracleBoolCircuit,
      circGen.eval A u = encodeCircuit C ∧ (2 : ℚ) / 3 ≤ acceptProb A C
    no := fun u => ∃ C : OracleBoolCircuit,
      circGen.eval A u = encodeCircuit C ∧ acceptProb A C ≤ (1 : ℚ) / 3
    disjoint := fun u ⟨⟨C₁, h1, hp1⟩, ⟨C₂, h2, hp2⟩⟩ => by
      have hdec := congrArg decodeCircuit (h1.symm.trans h2)
      simp only [decodeCircuit_encodeCircuit, Option.some.injEq] at hdec
      subst hdec
      linarith
  }
  have hP : InPromiseBPPA A P := by
    refine ⟨circGen, t, hsteps, fun u => ?_⟩
    obtain ⟨C, hCeq⟩ := hvalid u
    refine ⟨C, hCeq, ?_, ?_⟩
    · rintro ⟨C', hC', hp⟩
      have hdec := congrArg decodeCircuit (hCeq.symm.trans hC')
      simp only [decodeCircuit_encodeCircuit, Option.some.injEq] at hdec
      subst hdec; exact hp
    · rintro ⟨C', hC', hp⟩
      have hdec := congrArg decodeCircuit (hCeq.symm.trans hC')
      simp only [decodeCircuit_encodeCircuit, Option.some.injEq] at hdec
      subst hdec; exact hp
  obtain ⟨D, tD, hDsteps, hDyes, hDno⟩ := h P hP
  refine ⟨D, tD, wit, hDsteps, fun x => ?_⟩
  constructor
  · intro hLx
    obtain ⟨w, hwlen, hwacc⟩ := (hspec x).1 hLx
    obtain ⟨C, hCeq⟩ := hvalid (pairWord x w)
    exact ⟨w, hwlen, hDyes (pairWord x w) ⟨C, hCeq, hwacc C hCeq⟩⟩
  · rintro ⟨w, hwlen, hDacc⟩
    cases hLx : L x with
    | true => rfl
    | false =>
      obtain ⟨C, hCeq⟩ := hvalid (pairWord x w)
      have hfalse := hDno (pairWord x w) ⟨C, hCeq, (hspec x).2 hLx w hwlen C hCeq⟩
      rw [hfalse] at hDacc
      cases hDacc

/-- Combined consequence of `PromiseBPPeqPromiseP A`: simultaneously `BPP^A = P^A`, `RP^A = P^A`,
and `MA^A = NP^A`. -/
theorem promiseBPP_eq_promiseP_implies_bpp_rp_ma (A : Oracle) (h : PromiseBPPeqPromiseP A) :
    BPPEqP A ∧ RPEqP A ∧ MAEqNP A :=
  ⟨promiseBPP_eq_promiseP_implies_bpp_eq_p A h,
   bpp_eq_p_implies_rp_eq_p A (promiseBPP_eq_promiseP_implies_bpp_eq_p A h),
   promiseBPP_eq_promiseP_implies_ma_eq_np A h⟩

/-- **Implication 5 (`HasBlackBoxHSG A → PromiseRPeqPromiseP A`):** Evaluating a `PromiseRP^A`
circuit across all seeds of a black-box hitting-set generator solves `PromiseRP^A` in `PromiseP^A`. -/
theorem hsg_implies_promiseRP_eq_promiseP (A : Oracle) (hhsg : HasBlackBoxHSG A) :
    PromiseRPeqPromiseP A := by
  obtain ⟨gen, timePoly, seedPoly, hcoeff, hsteps, hhit⟩ := hhsg
  intro P ⟨circGen, genTime, hgenSteps, hgenSpec⟩
  let D : OracleWordProg := .hsgSearch gen circGen seedPoly
  let innerPoly : PolyBound := (timePoly.add (PolyBound.linear 4)).add seedPoly
  let loopPoly : PolyBound := (seedPoly.mul innerPoly).comp genTime
  let totalTime : PolyBound := (genTime.add loopPoly).add (PolyBound.const 2)
  refine ⟨D, totalTime, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨C, hCeq, _, _⟩ := hgenSpec x
    have hg := hgenSteps x
    have hsz : C.size ≤ genTime.eval x.length := by
      have h1 := circuit_size_le_encodeCircuit_length C
      have h2 := circGen.eval_length_le_steps A x
      rw [hCeq] at h2
      omega
    have hpos : 1 ≤ seedPoly.eval C.size := seedPoly.eval_pos hcoeff C.size
    have hmax : max 1 (seedPoly.eval C.size) = seedPoly.eval C.size := Nat.max_eq_right hpos
    have hloop := runHsgSearchLoop_steps_le A gen timePoly C C.size (seedPoly.eval C.size)
      (fun i hi => hsteps C.size i hi)
    have hinner : timePoly.eval C.size + C.size + 2 * C.size + 2 + seedPoly.eval C.size ≤
        innerPoly.eval C.size := by
      have hlin : C.size + 2 * C.size + 2 ≤ (PolyBound.linear 4).eval C.size := by
        simp only [PolyBound.eval_linear]; omega
      have ha1 := (timePoly.add (PolyBound.linear 4)).eval_add_le seedPoly C.size
      have ha2 := timePoly.eval_add_le (PolyBound.linear 4) C.size
      change _ ≤ ((timePoly.add (PolyBound.linear 4)).add seedPoly).eval C.size
      omega
    have hmul : (runHsgSearchLoop A (gen.run A) C C.size (seedPoly.eval C.size)).2.1 ≤
        loopPoly.eval x.length := by
      have h1 : seedPoly.eval C.size *
          (timePoly.eval C.size + C.size + 2 * C.size + 2 + seedPoly.eval C.size) ≤
          (seedPoly.mul innerPoly).eval C.size := by
        rw [PolyBound.eval_mul]
        exact Nat.mul_le_mul_left _ hinner
      have h2 := (seedPoly.mul innerPoly).eval_mono hsz
      have h3 := (seedPoly.mul innerPoly).eval_comp_le genTime x.length
      exact le_trans hloop (le_trans h1 (le_trans h2 h3))
    have ha3 := (genTime.add loopPoly).eval_add_le (PolyBound.const 2) x.length
    have ha4 := genTime.eval_add_le loopPoly x.length
    simp only [D, OracleWordProg.steps, OracleWordProg.run]
    have heval : (circGen.run A x).out = encodeCircuit C := hCeq
    rw [heval, decodeCircuit_encodeCircuit]; dsimp only; rw [hmax]
    rcases hlp : runHsgSearchLoop A (gen.run A) C C.size (seedPoly.eval C.size) with ⟨hit, st, qs⟩
    rw [hlp] at hmul
    dsimp only at hmul ⊢
    unfold OracleWordProg.steps at hg
    simp only [PolyBound.eval_const] at ha3
    change (circGen.run A x).steps + st + 1 ≤
      ((genTime.add loopPoly).add (PolyBound.const 2)).eval x.length
    omega
  · intro x hyes
    obtain ⟨C, hCeq, hCyes, _⟩ := hgenSpec x
    have hpos : 1 ≤ seedPoly.eval C.size := seedPoly.eval_pos hcoeff C.size
    have hmax : max 1 (seedPoly.eval C.size) = seedPoly.eval C.size := Nat.max_eq_right hpos
    obtain ⟨i, hi, hCi⟩ := hhit C.size C le_rfl (hCyes hyes)
    simp only [D, OracleWordProg.accepts, OracleWordProg.eval, OracleWordProg.run]
    have heval : (circGen.run A x).out = encodeCircuit C := hCeq
    rw [heval, decodeCircuit_encodeCircuit]; dsimp only; rw [hmax]
    exact (runHsgSearchLoop_fst_iff A gen C C.size (seedPoly.eval C.size)).mpr ⟨i, hi, hCi⟩
  · intro x hno
    obtain ⟨C, hCeq, _, hCno⟩ := hgenSpec x
    have hpos : 1 ≤ seedPoly.eval C.size := seedPoly.eval_pos hcoeff C.size
    have hmax : max 1 (seedPoly.eval C.size) = seedPoly.eval C.size := Nat.max_eq_right hpos
    have hzero : acceptCount A C = 0 := by
      have hp := hCno hno
      unfold acceptProb at hp
      have h2 : (2 ^ C.numInputs : ℚ) ≠ 0 := by positivity
      rw [div_eq_zero_iff] at hp
      rcases hp with hnum | hden
      · exact_mod_cast hnum
      · exact absurd hden h2
    have hall_false : ∀ v : BinVec C.numInputs, C.eval A v = false := by
      intro v
      cases hv : C.eval A v with
      | false => rfl
      | true =>
        have hpos_c : 0 < acceptCount A C :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        omega
    simp only [D, OracleWordProg.accepts, OracleWordProg.eval, OracleWordProg.run]
    have heval : (circGen.run A x).out = encodeCircuit C := hCeq
    rw [heval, decodeCircuit_encodeCircuit]; dsimp only; rw [hmax]
    cases hres : (runHsgSearchLoop A (gen.run A) C C.size (seedPoly.eval C.size)).1 with
    | false => rfl
    | true =>
      obtain ⟨i, _, hhit_i⟩ :=
        (runHsgSearchLoop_fst_iff A gen C C.size (seedPoly.eval C.size)).mp hres
      rw [hall_false] at hhit_i
      cases hhit_i

/-- **Implication 6 (`PromiseRPeqPromiseP A → RPEqP A`):** Collapsing promise `RP^A` to
promise `P^A` collapses total `RP^A` to `P^A`. -/
theorem promiseRP_eq_promiseP_implies_rp_eq_p (A : Oracle) (h : PromiseRPeqPromiseP A) : RPEqP A :=
  fun _ hL => inPromisePA_languageToPromise_implies_inPA A (h _ (inRPA_implies_inPromiseRPA A hL))

/-- **Implication 7 (`HasBlackBoxHSG A → ∃ L, InEA A L ∧ ¬ InSIZEPolyA A L`):**
Any polynomial-time black-box hitting-set generator with `O(log s)` seed bits unconditionally
yields a range-complement diagonal language in `E^A` that cannot be computed by polynomial-size
`A`-oracle circuits (`SIZE^A(poly)`). -/
theorem hsg_implies_exp_not_size_poly (A : Oracle) (hhsg : HasBlackBoxHSG A) :
    ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L := by
  obtain ⟨gen, timePoly, seedPoly, hcoeff, hsteps, hhit⟩ := hhsg
  let diagProg : OracleWordProg := .prgRangeDiag gen seedPoly
  let L : Language := fun y => diagProg.accepts A y
  refine ⟨L, ?_, ?_⟩
  · -- Part 1: `L ∈ E^A` (time bounded by `2 ^ (c * (n + 1))`).
    let kDiv := seedPoly.deg + 2
    let pBound : PolyBound :=
      (seedPoly.mul ((timePoly.add (PolyBound.linear 4)).add seedPoly)).add (PolyBound.linear 2)
    -- Since `s = 2 ^ (n / kDiv) ≤ 2 ^ n`, `pBound.eval s ≤ (pBound.coeff + 1) * (2 ^ (n + 1)) ^ pBound.deg`.
    let c : Nat := pBound.coeff + pBound.deg + 4
    refine ⟨diagProg, c, fun y => ⟨?_, rfl⟩⟩
    set n := y.length
    set s := 2 ^ (n / kDiv)
    have hsn : s ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.div_le_self n kDiv)
    have hn_le_2n : n ≤ 2 ^ n := nat_le_two_pow n
    have hloop := runPrgRangeLoop_steps_le A gen timePoly y s (seedPoly.eval s)
      (fun i hi => hsteps s i hi)
    have hinner : timePoly.eval s + n + 2 * s + 2 + seedPoly.eval s ≤
        ((timePoly.add (PolyBound.linear 4)).add seedPoly).eval (2 ^ n) := by
      have hm1 := timePoly.eval_mono hsn
      have hm2 := seedPoly.eval_mono hsn
      have hlin : n + 2 * s + 2 ≤ (PolyBound.linear 4).eval (2 ^ n) := by
        simp only [PolyBound.eval_linear]; omega
      have ha1 := (timePoly.add (PolyBound.linear 4)).eval_add_le seedPoly (2 ^ n)
      have ha2 := timePoly.eval_add_le (PolyBound.linear 4) (2 ^ n)
      omega
    have htotal_p : diagProg.steps A y ≤ pBound.eval (2 ^ n) := by
      simp only [diagProg, OracleWordProg.steps, OracleWordProg.run]
      have hmul : seedPoly.eval s * (timePoly.eval s + n + 2 * s + 2 + seedPoly.eval s) ≤
          (seedPoly.mul ((timePoly.add (PolyBound.linear 4)).add seedPoly)).eval (2 ^ n) := by
        rw [PolyBound.eval_mul]
        exact Nat.mul_le_mul (seedPoly.eval_mono hsn) hinner
      have ha3 := (seedPoly.mul ((timePoly.add (PolyBound.linear 4)).add seedPoly)).eval_add_le
        (PolyBound.linear 2) (2 ^ n)
      have hn1 : n + 1 ≤ (PolyBound.linear 2).eval (2 ^ n) := by
        simp only [PolyBound.eval_linear]; omega
      have hst_le : (runPrgRangeLoop (gen.run A) y s (seedPoly.eval s)).2.1 ≤
          (seedPoly.mul ((timePoly.add (PolyBound.linear 4)).add seedPoly)).eval (2 ^ n) :=
        le_trans hloop hmul
      rcases hlp : runPrgRangeLoop (gen.run A) y s (seedPoly.eval s) with ⟨hit, st, qs⟩
      rw [hlp] at hst_le
      dsimp only at hst_le ⊢
      change n + st + 1 ≤ pBound.eval (2 ^ n)
      dsimp only [pBound]
      omega
    have h2n1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ']; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    have hpow : (2 ^ n + 1) ^ pBound.deg ≤ 2 ^ ((n + 1) * pBound.deg) := by
      calc (2 ^ n + 1) ^ pBound.deg ≤ (2 ^ (n + 1)) ^ pBound.deg :=
            Nat.pow_le_pow_left h2n1 pBound.deg
        _ = 2 ^ ((n + 1) * pBound.deg) := (pow_mul 2 (n + 1) pBound.deg).symm
    have hcoeff_pow : pBound.coeff ≤ 2 ^ pBound.coeff := nat_le_two_pow pBound.coeff
    have hexp_le : pBound.coeff + (n + 1) * pBound.deg ≤ c * (n + 1) := by
      dsimp only [c]; nlinarith
    calc diagProg.steps A y ≤ pBound.eval (2 ^ n) := htotal_p
      _ = pBound.coeff * (2 ^ n + 1) ^ pBound.deg := rfl
      _ ≤ 2 ^ pBound.coeff * 2 ^ ((n + 1) * pBound.deg) := Nat.mul_le_mul hcoeff_pow hpow
      _ = 2 ^ (pBound.coeff + (n + 1) * pBound.deg) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (c * (n + 1)) := Nat.pow_le_pow_right (by decide) hexp_le
  · -- Part 2: `L ∉ SIZE^A(poly)` by counting + HSG evasion.
    rintro ⟨sizePoly, hCfam⟩
    let kDiv := seedPoly.deg + 2
    -- Choose `N1` so `sizePoly.eval n < 2 ^ (n / kDiv)` for all `n ≥ N1`.
    obtain ⟨N1, hN1⟩ := exists_poly_lt_two_pow_div sizePoly (k := kDiv) (by omega)
    -- Choose `N2` so `2 * seedPoly.coeff * 2 ^ seedPoly.deg < 2 ^ (n / kDiv)` for all `n ≥ N2`.
    obtain ⟨N2, hN2⟩ := exists_poly_lt_two_pow_div
      (PolyBound.const (2 * seedPoly.coeff * 2 ^ seedPoly.deg)) (k := kDiv) (by omega)
    let n := max N1 (max N2 kDiv)
    have hn1 : N1 ≤ n := le_max_left _ _
    have hn2 : N2 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    obtain ⟨C, hCin, hCsz, hCeval⟩ := hCfam n
    set s := 2 ^ (n / kDiv)
    have hCsz_le_s : C.size ≤ s := le_trans hCsz (Nat.le_of_lt (hN1 n hn1))
    -- Show `2 * seedPoly.eval s ≤ 2 ^ n` using `seedPoly.deg * (n / kDiv) + n / kDiv ≤ n`.
    have hseed_small : 2 * seedPoly.eval s ≤ 2 ^ n := by
      have hs1 : s + 1 ≤ 2 * s := by
        have hpos : 1 ≤ s := Nat.one_le_two_pow
        omega
      have hspow : (s + 1) ^ seedPoly.deg ≤ 2 ^ seedPoly.deg * s ^ seedPoly.deg := by
        calc (s + 1) ^ seedPoly.deg ≤ (2 * s) ^ seedPoly.deg :=
              Nat.pow_le_pow_left hs1 seedPoly.deg
          _ = 2 ^ seedPoly.deg * s ^ seedPoly.deg := mul_pow 2 s seedPoly.deg
      have hcoef_lt : 2 * seedPoly.coeff * 2 ^ seedPoly.deg < s := by
        simpa [PolyBound.eval_const] using hN2 n hn2
      have hs_pow_eq : s ^ seedPoly.deg = 2 ^ (n / kDiv * seedPoly.deg) := by
        dsimp only [s]; rw [← pow_mul]
      have hexp_bound : n / kDiv + n / kDiv * seedPoly.deg ≤ n := by
        have hmul : kDiv * (n / kDiv) ≤ n := Nat.mul_div_le n kDiv
        dsimp only [kDiv] at hmul ⊢
        nlinarith
      calc 2 * seedPoly.eval s
          = 2 * seedPoly.coeff * (s + 1) ^ seedPoly.deg := by unfold PolyBound.eval; ring
        _ ≤ 2 * seedPoly.coeff * (2 ^ seedPoly.deg * s ^ seedPoly.deg) :=
            Nat.mul_le_mul_left _ hspow
        _ = (2 * seedPoly.coeff * 2 ^ seedPoly.deg) * s ^ seedPoly.deg := by ring
        _ ≤ s * s ^ seedPoly.deg := Nat.mul_le_mul_right _ (Nat.le_of_lt hcoef_lt)
        _ = 2 ^ (n / kDiv + n / kDiv * seedPoly.deg) := by
            rw [hs_pow_eq]; dsimp only [s]; rw [← pow_add]
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hexp_bound
    -- Bound rejected inputs of `C` by the image size `≤ seedPoly.eval s`.
    let imgSet : Finset (BinVec C.numInputs) :=
      (Finset.range (seedPoly.eval s)).image fun i =>
        wordToBinVec C.numInputs (gen.eval A (pairWord (List.replicate s true) (natToBin i)))
    have himg_card : imgSet.card ≤ seedPoly.eval s :=
      (Finset.card_image_le).trans (by simp)
    have hnot_img_accept : ∀ v : BinVec C.numInputs, v ∉ imgSet → C.eval A v = true := by
      intro v hv
      rw [hCeval v]
      have hlen_v : (List.ofFn v).length = n := by rw [List.length_ofFn, hCin]
      simp only [L, diagProg, OracleWordProg.accepts, OracleWordProg.eval, OracleWordProg.run,
        List.headD_cons]
      rw [hlen_v]
      change (!(runPrgRangeLoop (gen.run A) (List.ofFn v) s (seedPoly.eval s)).1) = true
      cases hhit_v : (runPrgRangeLoop (gen.run A) (List.ofFn v) s (seedPoly.eval s)).1 with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨i, hi, heq⟩ :=
          (runPrgRangeLoop_fst_iff A gen (List.ofFn v) s (seedPoly.eval s)).mp hhit_v
        apply hv
        refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
        have hvec := congrArg (wordToBinVec C.numInputs) heq
        rw [wordToBinVec_ofFn] at hvec
        rw [← hvec]
        funext j
        simp [wordToBinVec, List.getD]
    have hsub : Finset.univ \ imgSet ⊆
        Finset.univ.filter (fun v : BinVec C.numInputs => C.eval A v = true) := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_img_accept v hv⟩
    have hcard_ge : 2 ^ C.numInputs ≤ 2 * acceptCount A C := by
      have h1 : (Finset.univ \ imgSet).card ≤ acceptCount A C := Finset.card_le_card hsub
      have h2 : (Finset.univ \ imgSet).card + imgSet.card = 2 ^ C.numInputs := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ imgSet)
        simpa [BinVec] using hs
      have hpow_eq : 2 ^ C.numInputs = 2 ^ n := by rw [hCin]
      omega
    have hprob_ge : (1 : ℚ) / 2 ≤ acceptProb A C := by
      unfold acceptProb
      have hpos : (0 : ℚ) < (2 ^ C.numInputs : ℚ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hpos]
      have hq : (2 ^ C.numInputs : ℚ) ≤ 2 * (acceptCount A C : ℚ) := by exact_mod_cast hcard_ge
      linarith
    -- Apply HSG to `C` at size `s` and derive contradiction with `L` vanishing on `imgSet`!
    obtain ⟨i, hi, hCi⟩ := hhit s C hCsz_le_s hprob_ge
    let v : BinVec C.numInputs :=
      wordToBinVec C.numInputs (gen.eval A (pairWord (List.replicate s true) (natToBin i)))
    have hLv_true : L (List.ofFn v) = true := (hCeval v).symm.trans hCi
    have hLv_false : L (List.ofFn v) = false := by
      have hlen_v : (List.ofFn v).length = n := by rw [List.length_ofFn, hCin]
      simp only [L, diagProg, OracleWordProg.accepts, OracleWordProg.eval, OracleWordProg.run,
        List.headD_cons, Bool.not_eq_false']
      rw [hlen_v]
      change (runPrgRangeLoop (gen.run A) (List.ofFn v) s (seedPoly.eval s)).1 = true
      refine (runPrgRangeLoop_fst_iff A gen (List.ofFn v) s (seedPoly.eval s)).mpr ⟨i, hi, ?_⟩
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp [v, wordToBinVec, List.getD]
    rw [hLv_false] at hLv_true
    cases hLv_true

/-- **Implication 8 (`HasBlackBoxPRG A → ∃ L, InEA A L ∧ ¬ InSIZEPolyA A L`):**
Immediate corollary of `prg_implies_hsg` and `hsg_implies_exp_not_size_poly`. -/
theorem prg_implies_exp_not_size_poly (A : Oracle) (hprg : HasBlackBoxPRG A) :
    ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L :=
  hsg_implies_exp_not_size_poly A (prg_implies_hsg A hprg)

/-- **Master Unconditional Relativizing Chain (Fortnow 2001):** Bundles all forward implications
that hold unconditionally relative to EVERY oracle `A`. -/
theorem ft01_unconditional_implication_chain (A : Oracle) :
    (HasBlackBoxPRG A → HasBlackBoxHSG A) ∧
    (HasBlackBoxPRG A → CAPPInP A) ∧
    (CAPPInP A → PromiseBPPeqPromiseP A) ∧
    (PromiseBPPeqPromiseP A → BPPEqP A ∧ RPEqP A ∧ MAEqNP A) ∧
    (HasBlackBoxHSG A → PromiseRPeqPromiseP A) ∧
    (PromiseRPeqPromiseP A → RPEqP A) ∧
    (HasBlackBoxHSG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
    (HasBlackBoxPRG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) :=
  ⟨prg_implies_hsg A,
   prg_implies_capp A,
   capp_implies_promiseBPP_eq_promiseP A,
   promiseBPP_eq_promiseP_implies_bpp_rp_ma A,
   hsg_implies_promiseRP_eq_promiseP A,
   promiseRP_eq_promiseP_implies_rp_eq_p A,
   hsg_implies_exp_not_size_poly A,
   prg_implies_exp_not_size_poly A⟩

end PNP.FT01
