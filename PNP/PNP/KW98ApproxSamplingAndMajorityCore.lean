/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Köbler–Watanabe (1998): Clocked Oracle Programs, `ZPP^{NP}`, `GF(2)` Isolation, & Majority Halving

This module establishes the computational and probabilistic foundation for the collapse theorem of
Johannes Köbler and Osamu Watanabe, *"New Collapse Consequences of `NP` Having Small Circuits"*,
*SIAM Journal on Computing* **27**(3):632–646 (1998, `doi:10.1137/s0097539795296206`; conference
version: *22nd ICALP '95*, LNCS 944, pp. 196–207, `doi:10.1007/3-540-60084-1_74`).

## Contents

1. **Words, Polynomial Bounds, and Exact Length Splitting (Section 1):**
   - Binary words `Word := List Bool`, languages `Lang := Word → Bool`, fixed-length bit-vectors
     `BinVec n := Fin n → Bool`, monotone polynomial bounds `PolyBound`, polynomial shape
     expressions `PolyExpr`, fixed-width binary arithmetic `natToBits`/`bitsToNat`, `slicePad`,
     `binOpPad`, and strictly monotone pair-length inversion `findSplit`.
2. **Concrete Fan-in-2 Boolean Circuits and `InPPoly` (Section 2):**
   - Multi-output fan-in-2 DAG circuits (`Gate`, `Circuit`), well-formedness, evaluation invariants,
     and non-uniform polynomial-size circuits `InPPoly` with `unaryLang_inPPoly`.
3. **Concrete Clocked Syntactic Programs (`PolyProg`) & Oracle Machines (`OracleProg`) (Section 3):**
   - Countable syntactic polynomial-time bit-vector program AST `PolyProg` (`DecidableEq`) with
     data-independent output length `outLenExpr` and polynomial clock `timeBound`, plus clocked
     adaptive oracle machines `OracleProg` built directly over `PolyProg`, countability
     (`encodePolyProgNat_injective`), and unconditional separation `inP_strict_subset_inPPoly`.
4. **Complexity Classes (`InP`, `InNP`, `InSigmaP`, `InPiP`, `InPH`, `InZPPNP`) (Section 4):**
   - Exact zero-error `InZPPNP` via pure-`ℕ` counting over `{0, 1}^{r(n)}`, complement closure
     `inZPPNP_compl`, `k`-fold success-probability amplification `inZPPNP_amplification`,
     transcript-verification inclusion `inZPPNP_subset_sigma2_and_pi2` (`ZPP^{NP} ⊆ Σ_2^P ∩ Π_2^P`),
     and the full Polynomial Hierarchy collapse engine `ph_collapse_from_sigma2_in_zppnp`.
5. **Pure-`ℕ` `GF(2)` Pairwise-Independent Hash Isolation (Section 5):**
   - Exact marginal uniformity (`card_hash_hit_eq`), exact pairwise independence
     (`card_hash_hit_pair_eq`), factor-of-2 pointwise isolation uniformity
     (`gf2_hash_approx_uniform_sample`), total isolation probability `≥ 1/8` at the matching scale
     `k = Nat.clog 2 (2 * |H|)`, and subset conditioning bound `Pr[sample ∈ B | unique] ≤ 2 |B|/|H|`.
6. **Pure-`ℕ` `O(n)`-Sample Majority Concentration Lemma (Section 6):**
   - Exact pure-`ℕ` binomial counting showing that for `t = 2 m + 1` independent near-uniform
     samples, any subset `B ⊆ H` of density `≤ 1/16` (per-sample hit probability `≤ 1/8`) achieves
     a majority vote with probability `≤ 2^{-(m + 3)}`, yielding the union-bound majority halving
     theorems (`majority_error_implies_sixteenth_bad` and `majority_error_implies_quarter_bad`).
-/

set_option autoImplicit false

namespace PNP.KW98

/-! ## Section 1: Words, Polynomial Bounds, and Exact Length Splitting -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- A decision language (or oracle) is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- Fixed-length `n`-bit vectors. -/
abbrev BinVec (n : Nat) := Fin n → Bool

/-- The constant-`false` empty oracle. -/
def emptyOracle : Lang := fun _ => false

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !(L x)

/-- Double complement of a language is the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x; simp [compLang]

/-- Explicit monotone polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Multiplicative leading coefficient.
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

/-- Monotonicity of `PolyBound.eval` in `n`. -/
theorem PolyBound.mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Evaluation of `PolyBound.const c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.lin`. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.lin, PolyBound.eval]

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)))
    (Nat.mul_le_mul_left q.coeff (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)))

/-- `p.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add_left (p q : PolyBound) (n : Nat) :
    p.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_right _ _) (PolyBound.le_add p q n)

/-- `q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add_right (p q : PolyBound) (n : Nat) :
    q.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_left _ _) (PolyBound.le_add p q n)

/-- Exact product formula `(p.mul q).eval n = p.eval n * q.eval n`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.mul PolyBound.eval; rw [Nat.pow_add]; ring

/-- Composition upper bound `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval
  have hpow1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hpow1 _
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
        ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase p.deg)
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- Syntactic polynomial arithmetic expressions in the input-length parameter `n`. -/
inductive PolyExpr : Type
  -- Constant natural number `c`.
  | const (c : Nat)
  -- Input-length parameter `n`.
  | varN
  -- Sum of two polynomial expressions.
  | add (a b : PolyExpr)
  -- Product of two polynomial expressions.
  | mul (a b : PolyExpr)
  deriving DecidableEq, Repr

/-- Evaluates a `PolyExpr` at `n`. -/
def PolyExpr.eval : PolyExpr → Nat → Nat
  | .const c, _ => c
  | .varN, n => n
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n

/-- Substitutes `s` for `varN` inside a `PolyExpr`. -/
def PolyExpr.subst : PolyExpr → PolyExpr → PolyExpr
  | .const c, _ => .const c
  | .varN, s => s
  | .add a b, s => .add (a.subst s) (b.subst s)
  | .mul a b, s => .mul (a.subst s) (b.subst s)

/-- Substitution commutes with evaluation. -/
@[simp] theorem PolyExpr.eval_subst (e s : PolyExpr) (n : Nat) :
    (e.subst s).eval n = e.eval (s.eval n) := by
  induction e with
  | const _ | varN => rfl
  | add _ _ iha ihb => simp [subst, eval, iha, ihb]
  | mul _ _ iha ihb => simp [subst, eval, iha, ihb]

/-- Monotonicity of `PolyExpr.eval`. -/
theorem PolyExpr.mono (e : PolyExpr) {m n : Nat} (h : m ≤ n) : e.eval m ≤ e.eval n := by
  induction e with
  | const _ => exact le_rfl
  | varN => exact h
  | add _ _ iha ihb => exact Nat.add_le_add iha ihb
  | mul _ _ iha ihb => exact Nat.mul_le_mul iha ihb

/-- Converts a `PolyExpr` into an upper-bounding `PolyBound`. -/
def PolyExpr.toPolyBound : PolyExpr → PolyBound
  | .const c => PolyBound.const c
  | .varN => PolyBound.lin
  | .add a b => a.toPolyBound.add b.toPolyBound
  | .mul a b => a.toPolyBound.mul b.toPolyBound

/-- Every `PolyExpr` is bounded above by its `PolyBound`. -/
theorem PolyExpr.eval_le_toPolyBound (e : PolyExpr) (n : Nat) :
    e.eval n ≤ e.toPolyBound.eval n := by
  induction e with
  | const _ | varN => simp [eval, toPolyBound]
  | add _ _ iha ihb => exact Nat.le_trans (Nat.add_le_add iha ihb) (PolyBound.le_add _ _ n)
  | mul _ _ iha ihb =>
    rw [eval, toPolyBound, PolyBound.eval_mul]; exact Nat.mul_le_mul iha ihb

/-- Raises a `PolyExpr` to a constant natural power `k`. -/
def PolyExpr.pow (e : PolyExpr) : Nat → PolyExpr
  | 0 => .const 1
  | k + 1 => .mul e (e.pow k)

/-- Evaluation of `PolyExpr.pow`. -/
@[simp] theorem PolyExpr.eval_pow (e : PolyExpr) (k n : Nat) :
    (e.pow k).eval n = (e.eval n) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow, eval, ih, Nat.pow_succ, Nat.mul_comm]

/-- Converts a `PolyBound` into an exact `PolyExpr`. -/
def PolyBound.toPolyExpr (p : PolyBound) : PolyExpr :=
  .mul (.const p.coeff) ((PolyExpr.add .varN (.const 1)).pow p.deg)

/-- `PolyBound.toPolyExpr` evaluates identically to `PolyBound.eval`. -/
@[simp] theorem PolyBound.eval_toPolyExpr (p : PolyBound) (n : Nat) :
    p.toPolyExpr.eval n = p.eval n := by
  simp [toPolyExpr, eval, PolyExpr.eval]

/-- Encodes `k : Nat` in LSB-first binary of exact width `w`. -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, k => (k % 2 == 1) :: natToBits w (k / 2)

/-- `natToBits w k` has exact length `w`. -/
@[simp] theorem natToBits_length (w k : Nat) : (natToBits w k).length = w := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih => simp [natToBits, ih]

/-- Decodes an LSB-first binary list into a natural number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Round-trip law: `bitsToNat (natToBits w k) = k % 2 ^ w`. -/
theorem bitsToNat_natToBits_mod (w k : Nat) : bitsToNat (natToBits w k) = k % 2 ^ w := by
  induction w generalizing k with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ w ih =>
    simp only [natToBits, bitsToNat, ih]
    have hdiv : k % 2 ^ (w + 1) = k % 2 + 2 * ((k / 2) % 2 ^ w) := by
      have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
      rw [hpow, Nat.mod_mul]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Exact round-trip law for `k < 2 ^ w`. -/
theorem bitsToNat_natToBits {w k : Nat} (hk : k < 2 ^ w) :
    bitsToNat (natToBits w k) = k := by
  rw [bitsToNat_natToBits_mod, Nat.mod_eq_of_lt hk]

/-- `bitsToNat xs` is strictly below `2 ^ xs.length`. -/
theorem bitsToNat_lt_two_pow (xs : List Bool) : bitsToNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Inverse round-trip law: `natToBits xs.length (bitsToNat xs) = xs`. -/
theorem natToBits_bitsToNat (xs : List Bool) : natToBits xs.length (bitsToNat xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, bitsToNat, natToBits]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hm : (2 * bitsToNat bs) % 2 = 0 := by omega
      have hd : (2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [hm, hd, ih]
    · simp only [↓reduceIte]
      have hm : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
      have hd : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [hm, hd, ih]

/-- Exact characterization of `bitsToNat idx = j` via fixed-width bit equality. -/
theorem bitsToNat_eq_iff (idx : List Bool) (j : Nat) :
    bitsToNat idx = j ↔ j < 2 ^ idx.length ∧ idx = natToBits idx.length j := by
  constructor
  · intro h; subst h
    exact ⟨bitsToNat_lt_two_pow idx, (natToBits_bitsToNat idx).symm⟩
  · rintro ⟨hj, heq⟩; rw [heq, bitsToNat_natToBits hj]

/-- Slices `len` bits starting at `start` from `xs`, padding out-of-range positions with `false`. -/
def slicePad (xs : List Bool) (start len : Nat) : List Bool :=
  (List.range len).map fun i => xs.getD (start + i) false

/-- `slicePad xs start len` always has length `len`. -/
@[simp] theorem slicePad_length (xs : List Bool) (start len : Nat) :
    (slicePad xs start len).length = len := by
  simp [slicePad]

/-- Index lookup into `slicePad`. -/
theorem slicePad_getD (xs : List Bool) (start len i : Nat) :
    (slicePad xs start len).getD i false =
      if i < len then xs.getD (start + i) false else false := by
  unfold slicePad
  by_cases hi : i < len <;> simp [List.getD_eq_getElem?_getD, hi]

/-- Slicing the full prefix of `xs` recovers `xs`. -/
@[simp] theorem slicePad_self (xs : List Bool) : slicePad xs 0 xs.length = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hget := slicePad_getD xs 0 xs.length i
    simp only [List.getD_eq_getElem?_getD, h2, Nat.zero_add, ↓reduceIte] at hget
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hget
    simpa using hget

/-- Slicing the left factor of `xs ++ ys` recovers `xs`. -/
@[simp] theorem slicePad_append_left (xs ys : List Bool) :
    slicePad (xs ++ ys) 0 xs.length = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hget := slicePad_getD (xs ++ ys) 0 xs.length i
    simp only [List.getD_eq_getElem?_getD, h2, Nat.zero_add, ↓reduceIte] at hget
    rw [List.getElem?_eq_getElem h1, List.getElem?_append_left h2,
      List.getElem?_eq_getElem h2] at hget
    simpa using hget

/-- Slicing the right factor of `xs ++ ys` recovers `ys`. -/
@[simp] theorem slicePad_append_right (xs ys : List Bool) :
    slicePad (xs ++ ys) xs.length ys.length = ys := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hget := slicePad_getD (xs ++ ys) xs.length ys.length i
    have hlen : i < ys.length := by simpa using h1
    simp only [List.getD_eq_getElem?_getD, hlen, ↓reduceIte] at hget
    rw [List.getElem?_eq_getElem h1, List.getElem?_append_right (Nat.le_add_right _ _)] at hget
    simp only [Nat.add_sub_cancel_left] at hget
    rw [List.getElem?_eq_getElem h2] at hget
    simpa using hget

/-- Slicing a prefix of length `k ≤ xs.length` from `xs ++ ys` ignores `ys`. -/
theorem slicePad_append_prefix (xs ys : List Bool) {k : Nat} (hk : k ≤ xs.length) :
    slicePad (xs ++ ys) 0 k = slicePad xs 0 k := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hix : i < xs.length := Nat.lt_of_lt_of_le (by simpa using h1) hk
    simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_append_left hix]

/-- Slicing past `xs` in `xs ++ ys` shifts directly into `ys`. -/
theorem slicePad_append_shift (xs ys : List Bool) (start len : Nat) :
    slicePad (xs ++ ys) (xs.length + start) len = slicePad ys start len := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [slicePad, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp

/-- Slicing at `xs.length` from `xs ++ ys` gives `slicePad ys 0 len`. -/
theorem slicePad_append_shift_zero (xs ys : List Bool) (len : Nat) :
    slicePad (xs ++ ys) xs.length len = slicePad ys 0 len := by
  simpa using slicePad_append_shift xs ys 0 len

/-- Pointwise binary Boolean operation on two words, outputting length `a.length`. -/
def binOpPad (op : Bool → Bool → Bool) (a b : List Bool) : List Bool :=
  (List.range a.length).map fun i => op (a.getD i false) (b.getD i false)

/-- `binOpPad op a b` always has length `a.length`. -/
@[simp] theorem binOpPad_length (op : Bool → Bool → Bool) (a b : List Bool) :
    (binOpPad op a b).length = a.length := by
  simp [binOpPad]

/-- Unique preimage finder for the strictly increasing length map `n ↦ n + w.eval n`. -/
def findSplit (w : PolyBound) (N : Nat) : Option Nat :=
  (List.range (N + 1)).find? fun n => n + w.eval n == N

/-- The map `n ↦ n + w.eval n` is strictly increasing for every `PolyBound` `w`. -/
theorem add_polyBound_strictMono (w : PolyBound) {m n : Nat} (h : m < n) :
    m + w.eval m < n + w.eval n := by
  have hw := w.mono (Nat.le_of_lt h); omega

/-- Injectivity of `n ↦ n + w.eval n`. -/
theorem add_polyBound_injective (w : PolyBound) {m n : Nat}
    (h : m + w.eval m = n + w.eval n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd h (Nat.ne_of_lt (add_polyBound_strictMono w hlt))
  · rfl
  · exact absurd h.symm (Nat.ne_of_lt (add_polyBound_strictMono w hgt))

/-- Exact characterization of `findSplit w N = some n`. -/
theorem findSplit_eq_some_iff (w : PolyBound) (N n : Nat) :
    findSplit w N = some n ↔ n + w.eval n = N := by
  constructor
  · intro h; simpa using List.find?_some h
  · intro h
    unfold findSplit
    rcases hopt : (List.range (N + 1)).find? (fun k => k + w.eval k == N) with _ | m
    · exfalso
      have hfalse := List.find?_eq_none.mp hopt n (List.mem_range.mpr (by omega))
      simp [h] at hfalse
    · have hm : m + w.eval m = N := by simpa using List.find?_some hopt
      have heq : m = n := add_polyBound_injective w (hm.trans h.symm)
      subst heq; rfl

/-- `findSplit w (n + w.eval n)` always returns `some n`. -/
@[simp] theorem findSplit_add_eval (w : PolyBound) (n : Nat) :
    findSplit w (n + w.eval n) = some n :=
  (findSplit_eq_some_iff w (n + w.eval n) n).mpr rfl

/-- If `findSplit w N = some n`, then `n ≤ N`. -/
theorem findSplit_le {w : PolyBound} {N n : Nat} (h : findSplit w N = some n) : n ≤ N := by
  have heq := (findSplit_eq_some_iff w N n).mp h; omega

/-! ## Section 2: Concrete Fan-in-2 Boolean Circuits and `InPPoly` -/

/-- A single gate in a fan-in-2 Boolean circuit over `inBits` input bits. Gate `k` in a well-formed
circuit may reference only wire indices `< k`. -/
inductive Gate (inBits : Nat) : Type
  -- Constant Boolean output `b`.
  | const (b : Bool)
  -- Input bit `i`.
  | input (i : Fin inBits)
  -- Logical negation of wire `g`.
  | not (g : Nat)
  -- Logical conjunction of wires `g₁` and `g₂`.
  | and (g₁ g₂ : Nat)
  -- Logical disjunction of wires `g₁` and `g₂`.
  | or (g₁ g₂ : Nat)
  deriving DecidableEq, Repr

/-- Multi-output fan-in-2 Boolean DAG circuit over `inBits` input bits. -/
structure Circuit (inBits : Nat) where
  -- Ordered list of fan-in-2 gates forming a DAG (gate `k` reads wires `< k`).
  gates : List (Gate inBits)
  -- Designated output wire indices.
  outputs : List Nat
  deriving DecidableEq, Repr

/-- Evaluates a single `Gate` given input `x` and prior wire values `vals`. -/
def Gate.eval {inBits : Nat} (x : BinVec inBits) (vals : List Bool) : Gate inBits → Bool
  | .const b => b
  | .input i => x i
  | .not g => !(vals.getD g false)
  | .and g₁ g₂ => vals.getD g₁ false && vals.getD g₂ false
  | .or g₁ g₂ => vals.getD g₁ false || vals.getD g₂ false

/-- Sequential wire-evaluation helper accumulating gate outputs into `vals`. -/
def evalGatesAux {inBits : Nat} (x : BinVec inBits) :
    List Bool → List (Gate inBits) → List Bool
  | vals, [] => vals
  | vals, g :: gs => evalGatesAux x (vals ++ [g.eval x vals]) gs

/-- Evaluates all gate wires of a `Circuit`. -/
def Circuit.evalWires {inBits : Nat} (c : Circuit inBits) (x : BinVec inBits) : List Bool :=
  evalGatesAux x [] c.gates

/-- Evaluates the designated output vector of a `Circuit`. -/
def Circuit.evalVec {inBits : Nat} (c : Circuit inBits) (x : BinVec inBits) : List Bool :=
  let vals := c.evalWires x
  c.outputs.map fun idx => vals.getD idx false

/-- Evaluates the primary (leading) Boolean output of a `Circuit`. -/
def Circuit.eval {inBits : Nat} (c : Circuit inBits) (x : BinVec inBits) : Bool :=
  (c.evalVec x).headD false

/-- Gate count (size) of a `Circuit`. -/
def Circuit.size {inBits : Nat} (c : Circuit inBits) : Nat := c.gates.length

/-- Predicate certifying that every wire referenced by a gate is strictly below `bound`. -/
def Gate.Bounded {inBits : Nat} (bound : Nat) : Gate inBits → Prop
  | .const _ | .input _ => True
  | .not g => g < bound
  | .and g₁ g₂ | .or g₁ g₂ => g₁ < bound ∧ g₂ < bound

/-- Predicate certifying that gate list `gs` starting at offset `off` is acyclic. -/
def GatesWellFormed {inBits : Nat} : Nat → List (Gate inBits) → Prop
  | _, [] => True
  | off, g :: gs => g.Bounded off ∧ GatesWellFormed (off + 1) gs

/-- Well-formedness of a `Circuit`: acyclic gates and in-bounds output indices. -/
def Circuit.WellFormed {inBits : Nat} (c : Circuit inBits) : Prop :=
  GatesWellFormed 0 c.gates ∧ ∀ o ∈ c.outputs, o < c.gates.length

/-- Length of `evalGatesAux` equals `vals.length + gs.length`. -/
theorem evalGatesAux_length {inBits : Nat} (x : BinVec inBits)
    (vals : List Bool) (gs : List (Gate inBits)) :
    (evalGatesAux x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalGatesAux]
  | cons g gs ih =>
    simp only [evalGatesAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Appending further gates never mutates earlier wire values in `evalGatesAux`. -/
theorem evalGatesAux_getD_lt {inBits : Nat} (x : BinVec inBits)
    (vals : List Bool) (gs : List (Gate inBits)) {i : Nat} (hi : i < vals.length) :
    (evalGatesAux x vals gs).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGatesAux]
    have hi' : i < (vals ++ [g.eval x vals]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Sequential composition of `evalGatesAux` across appended gate lists. -/
theorem evalGatesAux_append {inBits : Nat} (x : BinVec inBits)
    (vals : List Bool) (gs₁ gs₂ : List (Gate inBits)) :
    evalGatesAux x vals (gs₁ ++ gs₂) = evalGatesAux x (evalGatesAux x vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => exact ih (vals ++ [g.eval x vals])

/-- Value of a newly appended gate at index `vals.length`. -/
theorem evalGatesAux_getD_cons_head {inBits : Nat} (x : BinVec inBits)
    (vals : List Bool) (g : Gate inBits) (gs : List (Gate inBits)) :
    (evalGatesAux x vals (g :: gs)).getD vals.length false = g.eval x vals := by
  simp only [evalGatesAux]
  have hlt : vals.length < (vals ++ [g.eval x vals]).length := by simp
  rw [evalGatesAux_getD_lt x (vals ++ [g.eval x vals]) gs hlt]
  simp [List.getD_eq_getElem?_getD]

/-- Appending one gate `g` onto `gs` sets wire `gs.length` to `g.eval x (evalGatesAux x [] gs)`. -/
theorem evalGatesAux_snoc_last {inBits : Nat} (x : BinVec inBits)
    (gs : List (Gate inBits)) (g : Gate inBits) :
    (evalGatesAux x [] (gs ++ [g])).getD gs.length false = g.eval x (evalGatesAux x [] gs) := by
  rw [evalGatesAux_append]
  have hlen : (evalGatesAux x [] gs).length = gs.length := by rw [evalGatesAux_length]; simp
  rw [← hlen]; exact evalGatesAux_getD_cons_head x _ g []

/-- Appending `extra` onto `gs` preserves every wire `< gs.length`. -/
theorem evalGatesAux_append_getD_lt {inBits : Nat} (x : BinVec inBits)
    (gs extra : List (Gate inBits)) {i : Nat} (hi : i < gs.length) :
    (evalGatesAux x [] (gs ++ extra)).getD i false = (evalGatesAux x [] gs).getD i false := by
  rw [evalGatesAux_append]
  have hlen : i < (evalGatesAux x [] gs).length := by rw [evalGatesAux_length]; simpa using hi
  exact evalGatesAux_getD_lt x _ extra hlen

/-- Appending a well-formed gate list `gs₂` onto `gs₁` preserves `GatesWellFormed`. -/
theorem gatesWellFormed_append {inBits : Nat} {off : Nat} {gs₁ gs₂ : List (Gate inBits)}
    (h1 : GatesWellFormed off gs₁) (h2 : GatesWellFormed (off + gs₁.length) gs₂) :
    GatesWellFormed off (gs₁ ++ gs₂) := by
  induction gs₁ generalizing off with
  | nil => simpa using h2
  | cons g gs ih =>
    simp only [List.cons_append, GatesWellFormed] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2

/-- Appending one bounded gate preserves `GatesWellFormed 0`. -/
theorem gatesWellFormed_snoc {inBits : Nat} {gs : List (Gate inBits)} {g : Gate inBits}
    (hwf : GatesWellFormed 0 gs) (hb : g.Bounded gs.length) :
    GatesWellFormed 0 (gs ++ [g]) :=
  gatesWellFormed_append hwf (by simpa [GatesWellFormed] using hb)

/-- Constant-output fan-in-2 Boolean circuit of size `1`. -/
def Circuit.constCircuit (inBits : Nat) (b : Bool) : Circuit inBits := ⟨[.const b], [0]⟩

/-- Evaluation of `Circuit.constCircuit`. -/
@[simp] theorem Circuit.eval_constCircuit (inBits : Nat) (b : Bool) (x : BinVec inBits) :
    (Circuit.constCircuit inBits b).eval x = b := by
  simp [constCircuit, eval, evalVec, evalWires, evalGatesAux, Gate.eval]

/-- Non-uniform polynomial-size fan-in-2 Boolean circuit class `P/poly`. -/
def InPPoly (L : Lang) : Prop :=
  ∃ S : PolyBound, ∀ n : Nat, ∃ c : Circuit n,
    c.WellFormed ∧ c.size ≤ S.eval n ∧ ∀ x : BinVec n, c.eval x = L (List.ofFn x)

/-- Every unary language `x ↦ f x.length` lies in `InPPoly` via size-1 constant circuits. -/
theorem unaryLang_inPPoly (f : Nat → Bool) : InPPoly (fun x => f x.length) := by
  refine ⟨PolyBound.const 1, fun n => ⟨Circuit.constCircuit n (f n), ?_, ?_, ?_⟩⟩
  · refine ⟨⟨trivial, trivial⟩, fun o ho => ?_⟩
    simp only [Circuit.constCircuit, List.mem_singleton] at ho
    subst ho; simp [Circuit.constCircuit]
  · simp [Circuit.constCircuit, Circuit.size]
  · intro x; simp [Circuit.eval_constCircuit]

/-! ## Section 3: Concrete Clocked Polynomial Programs (`PolyProg`) & Oracle Machines (`OracleProg`) -/

/-- Countable syntactic language of deterministic clocked uniform bit-vector programs (`P`). -/
inductive PolyProg : Type
  -- Emit constant bitstring `bs`.
  | constBits (bs : List Bool)
  -- Return the input bitstring unchanged.
  | id
  -- Slice `len` bits starting at `start` (padding with `false`).
  | slice (start len : PolyExpr)
  -- Concatenate outputs of `p` and `q`.
  | concat (p q : PolyProg)
  -- Bitwise negation of `p`.
  | bitNot (p : PolyProg)
  -- Bitwise AND of `p` and `q` (output length matches `p`).
  | bitAnd (p q : PolyProg)
  -- Single-bit AND-reduction of `p`.
  | reduceAnd (p : PolyProg)
  -- Single-bit XOR-reduction (parity) of `p`.
  | reduceXor (p : PolyProg)
  -- Multiplexer: if `(c x).headD false` then `t x` else `e x` (padded/truncated to `t`).
  | mux (c t e : PolyProg)
  -- Sequential composition: run `q` on the output of `p`.
  | comp (p q : PolyProg)
  -- Run `p` with scale parameter replaced by `s.eval n`.
  | rescale (s : PolyExpr) (p : PolyProg)
  -- Exact length-split guard for PH collapse induction: splits `N = m + w(m)` and truncates
  -- subsequent quantifier blocks `ws` from width `w_i(N)` down to `w_i(m)`.
  | onSplit (w : PolyBound) (ws : List PolyBound) (p : PolyProg)
  -- Dynamic bit lookup `[arr[bitsToNat idx]]`.
  | dynLookup (arr idx : PolyProg)
  -- Bounded loop over `i = 0 .. count - 1` with fixed state width `init.outLen`.
  | forRange (count idxWidth : PolyExpr) (init step : PolyProg)
  deriving DecidableEq, Repr

/-- Derived bitwise OR on `PolyProg`. -/
def PolyProg.bitOr (p q : PolyProg) : PolyProg :=
  .bitNot (.bitAnd (.bitNot p) (.bitNot q))

/-- Derived single-bit OR-reduction on `PolyProg`. -/
def PolyProg.reduceOr (p : PolyProg) : PolyProg :=
  .bitNot (.reduceAnd (.bitNot p))

/-- Derived bitwise XOR on `PolyProg`. -/
def PolyProg.bitXor (p q : PolyProg) : PolyProg :=
  .bitAnd (PolyProg.bitOr p q) (.bitNot (.bitAnd p q))

/-- Truncates each block of width `w_i(N)` down to `w_i(m)` starting at offset `off` in `xs`. -/
def unpackSplitBlocks (m N : Nat) : List PolyBound → Nat → List Bool → List Bool
  | [], _, _ => []
  | b :: bs, off, xs =>
    slicePad xs off (b.eval m) ++ unpackSplitBlocks m N bs (off + b.eval N) xs

/-- Bounded loop evaluator for `PolyProg.forRange`. -/
def forRangeAux (stepEval : List Bool → List Bool) (xs : List Bool) (idxW w : Nat) :
    Nat → Nat → List Bool → List Bool
  | 0, _, s => s
  | k + 1, i, s =>
    forRangeAux stepEval xs idxW w k (i + 1) (slicePad (stepEval (xs ++ s ++ natToBits idxW i)) 0 w)

/-- `forRangeAux` preserves state width `w`. -/
theorem forRangeAux_length (stepEval : List Bool → List Bool) (xs : List Bool) (idxW w : Nat) :
    ∀ k i s, s.length = w → (forRangeAux stepEval xs idxW w k i s).length = w
  | 0, _, _, hs => hs
  | k + 1, i, _, _ => forRangeAux_length stepEval xs idxW w k (i + 1) _ (slicePad_length _ 0 w)

/-- Total operational semantics of `PolyProg` at scale `n` on input `xs`. -/
def PolyProg.eval : PolyProg → Nat → List Bool → List Bool
  | .constBits bs, _, _ => bs
  | .id, _, xs => xs
  | .slice start len, n, xs => slicePad xs (start.eval n) (len.eval n)
  | .concat p q, n, xs => p.eval n xs ++ q.eval n xs
  | .bitNot p, n, xs => (p.eval n xs).map (! ·)
  | .bitAnd p q, n, xs => binOpPad (· && ·) (p.eval n xs) (q.eval n xs)
  | .reduceAnd p, n, xs => [(p.eval n xs).all (fun b => b)]
  | .reduceXor p, n, xs => [(p.eval n xs).foldl xor false]
  | .mux c t e, n, xs =>
    let tv := t.eval n xs
    let ev := e.eval n xs
    if (c.eval n xs).headD false then tv else slicePad ev 0 tv.length
  | .comp p q, n, xs => q.eval n (p.eval n xs)
  | .rescale s p, n, xs => p.eval (s.eval n) xs
  | .onSplit w ws p, n, xs =>
    match findSplit w n with
    | some m => [(p.eval m (slicePad xs 0 n ++ unpackSplitBlocks m n ws n xs)).headD false]
    | none => [false]
  | .dynLookup arr idx, n, xs => [(arr.eval n xs).getD (bitsToNat (idx.eval n xs)) false]
  | .forRange count idxW init step, n, xs =>
    let s0 := init.eval n xs
    forRangeAux (step.eval n) xs (idxW.eval n) s0.length (count.eval n) 0 s0

/-- Boolean acceptance of `p : PolyProg` at explicit scale `n`. -/
def PolyProg.acceptsAt (p : PolyProg) (n : Nat) (xs : List Bool) : Bool :=
  (p.eval n xs).headD false

/-- Boolean acceptance of `p : PolyProg` on a word `x` (scale `x.length`). -/
def PolyProg.accepts (p : PolyProg) (x : Word) : Bool :=
  p.acceptsAt x.length x

/-- Exact data-independent output-length expression of `PolyProg`. -/
def PolyProg.outLenExpr : PolyProg → PolyExpr → PolyExpr → PolyExpr
  | .constBits bs, _, _ => .const bs.length
  | .id, _, inLen => inLen
  | .slice _ len, scale, _ => len.subst scale
  | .concat p q, scale, inLen => .add (p.outLenExpr scale inLen) (q.outLenExpr scale inLen)
  | .bitNot p, scale, inLen | .bitAnd p _, scale, inLen | .mux _ p _, scale, inLen
  | .forRange _ _ p _, scale, inLen => p.outLenExpr scale inLen
  | .reduceAnd _, _, _ | .reduceXor _, _, _ | .onSplit _ _ _, _, _ | .dynLookup _ _, _, _ => .const 1
  | .comp p q, scale, inLen => q.outLenExpr scale (p.outLenExpr scale inLen)
  | .rescale s p, scale, inLen => p.outLenExpr (s.subst scale) inLen

/-- Exact output-length invariance of `PolyProg.eval`. -/
theorem PolyProg.eval_length (p : PolyProg) (scale inLen : PolyExpr) (n : Nat)
    (xs : List Bool) (hxs : xs.length = inLen.eval n) :
    (p.eval (scale.eval n) xs).length = (p.outLenExpr scale inLen).eval n := by
  induction p generalizing scale inLen xs with
  | constBits _ | reduceAnd _ | reduceXor _ | dynLookup _ _ => rfl
  | id => exact hxs
  | slice _ _ => simp [eval, outLenExpr]
  | concat _ _ ihp ihq =>
    simp only [eval, outLenExpr, List.length_append, PolyExpr.eval, ihp scale inLen xs hxs,
      ihq scale inLen xs hxs]
  | bitNot _ ih => simp only [eval, outLenExpr, List.length_map, ih scale inLen xs hxs]
  | bitAnd _ _ ih _ => simp only [eval, outLenExpr, binOpPad_length, ih scale inLen xs hxs]
  | mux _ _ _ _ iht _ => simp only [eval, outLenExpr]; split <;> simp [iht scale inLen xs hxs]
  | comp p _ ihp ihq => exact ihq scale (p.outLenExpr scale inLen) _ (ihp scale inLen xs hxs)
  | rescale s _ ih => simpa [eval, outLenExpr] using ih (s.subst scale) inLen xs hxs
  | onSplit _ _ _ => simp only [eval, outLenExpr, PolyExpr.eval]; split <;> rfl
  | forRange _ _ _ _ ihi _ =>
    simp only [eval, outLenExpr]
    rw [forRangeAux_length _ _ _ _ _ _ _ rfl]
    exact ihi scale inLen xs hxs

/-- Elementary step-cost expression of `PolyProg` (explicit polynomial clock). -/
def PolyProg.stepCostExpr : PolyProg → PolyExpr → PolyExpr → PolyExpr
  | .constBits bs, _, _ => .const (bs.length + 1)
  | .id, _, il => .add il (.const 1)
  | .slice _ len, s, _ => .add (len.subst s) (.const 1)
  | .concat p q, s, il => .add (p.stepCostExpr s il) (q.stepCostExpr s il)
  | .bitNot p, s, il => .add (p.stepCostExpr s il) (p.outLenExpr s il)
  | .bitAnd p q, s, il =>
    .add (p.stepCostExpr s il) (.add (q.stepCostExpr s il) (p.outLenExpr s il))
  | .reduceAnd p, s, il | .reduceXor p, s, il => .add (p.stepCostExpr s il) (p.outLenExpr s il)
  | .mux c t e, s, il =>
    .add (c.stepCostExpr s il)
      (.add (t.stepCostExpr s il) (.add (e.stepCostExpr s il) (t.outLenExpr s il)))
  | .comp p q, s, il => .add (p.stepCostExpr s il) (q.stepCostExpr s (p.outLenExpr s il))
  | .rescale r p, s, il => p.stepCostExpr (r.subst s) il
  | .onSplit _ _ p, s, il => .add (p.stepCostExpr s il) (.const 1)
  | .dynLookup a i, s, il =>
    .add (a.stepCostExpr s il)
      (.add (i.stepCostExpr s il) (.add (a.outLenExpr s il) (i.outLenExpr s il)))
  | .forRange count idxW init step, s, il =>
    .add (init.stepCostExpr s il)
      (.mul (count.subst s)
        (.add (step.stepCostExpr s (.add (.add il (init.outLenExpr s il)) (idxW.subst s)))
          (.const 1)))

/-- Automatic polynomial clock bound of any `PolyProg`. -/
def PolyProg.timeBound (p : PolyProg) : PolyBound :=
  (p.stepCostExpr .varN .varN).toPolyBound

/-- Every `PolyProg` satisfies its polynomial clock bound at every input length `n`. -/
theorem PolyProg.stepCost_le_timeBound (p : PolyProg) (n : Nat) :
    (p.stepCostExpr .varN .varN).eval n ≤ p.timeBound.eval n :=
  PolyExpr.eval_le_toPolyBound _ n

/-- Concrete clocked adaptive oracle machine (`OracleProg`) built directly over `PolyProg`.
At scale `n` on input `xs`, it initializes a work state of width `stateLen.eval n`, executes
`queryCount.eval n` adaptive oracle queries of width `queryLen.eval n`, and produces its final
output via `outProg`. -/
structure OracleProg where
  -- Polynomial expression for the number of adaptive oracle queries.
  queryCount : PolyExpr
  -- Polynomial expression for each oracle query's bit-length.
  queryLen : PolyExpr
  -- Polynomial expression for the internal work-state width.
  stateLen : PolyExpr
  -- Deterministic polynomial-time state initializer: `xs ↦ s₀`.
  initProg : PolyProg
  -- Deterministic polynomial-time query generator: `xs ++ s_i ↦ q_i`.
  queryProg : PolyProg
  -- Deterministic polynomial-time state transition: `xs ++ s_i ++ [a_i] ↦ s_{i+1}`.
  stepProg : PolyProg
  -- Deterministic polynomial-time output extractor: `xs ++ s_Q ↦ out`.
  outProg : PolyProg
  deriving DecidableEq, Repr

/-- Adaptive oracle-query loop helper for `OracleProg.eval`. -/
def oracleLoopAux (M : OracleProg) (O : Lang) (n : Nat) (xs : List Bool) :
    Nat → List Bool → List Bool
  | 0, s => s
  | k + 1, s =>
    let q := slicePad (M.queryProg.eval n (xs ++ s)) 0 (M.queryLen.eval n)
    let ansBit := O q
    let s' := slicePad (M.stepProg.eval n (xs ++ s ++ [ansBit])) 0 (M.stateLen.eval n)
    oracleLoopAux M O n xs k s'

/-- `oracleLoopAux` preserves state width `M.stateLen.eval n`. -/
theorem oracleLoopAux_length (M : OracleProg) (O : Lang) (n : Nat) (xs : List Bool) :
    ∀ k s, s.length = M.stateLen.eval n →
      (oracleLoopAux M O n xs k s).length = M.stateLen.eval n
  | 0, _, hs => hs
  | k + 1, _, _ => oracleLoopAux_length M O n xs k _ (slicePad_length ..)

/-- Total operational semantics of a clocked adaptive `OracleProg` at scale `n`. -/
def OracleProg.eval (M : OracleProg) (O : Lang) (n : Nat) (xs : List Bool) : List Bool :=
  let s0 := slicePad (M.initProg.eval n xs) 0 (M.stateLen.eval n)
  let sFinal := oracleLoopAux M O n xs (M.queryCount.eval n) s0
  M.outProg.eval n (xs ++ sFinal)

/-- Boolean acceptance of `M : OracleProg` on word `x` (scale `x.length`). -/
def OracleProg.accepts (M : OracleProg) (O : Lang) (x : Word) : Bool :=
  (M.eval O x.length x).headD false

/-- Concrete deterministic polynomial-time class `P`: languages decided by a `PolyProg`. -/
def InP (L : Lang) : Prop :=
  ∃ p : PolyProg, ∀ x : Word, p.accepts x = L x

/-- Injective encoding of `List Bool` into `Nat`. -/
def encodeBitsNat : List Bool → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeBitsNat bs) + 1

/-- `encodeBitsNat` is injective. -/
theorem encodeBitsNat_injective : Function.Injective encodeBitsNat := by
  intro a
  induction a with
  | nil =>
    intro b hb; cases b with | nil => rfl | cons _ _ => simp [encodeBitsNat] at hb
  | cons x xs ih =>
    intro b hb; cases b with
    | nil => simp [encodeBitsNat] at hb
    | cons y ys =>
      simp only [encodeBitsNat, Nat.add_right_cancel_iff] at hb
      have hp := Nat.pair_eq_pair.mp hb
      have hxy : x = y := by cases x <;> cases y <;> simp at hp ⊢
      exact congrArg₂ List.cons hxy (ih hp.2)

/-- Injective encoding of `PolyExpr` into `Nat`. -/
def encodePolyExprNat : PolyExpr → Nat
  | .const c => Nat.pair 0 c
  | .varN => Nat.pair 1 0
  | .add a b => Nat.pair 2 (Nat.pair (encodePolyExprNat a) (encodePolyExprNat b))
  | .mul a b => Nat.pair 3 (Nat.pair (encodePolyExprNat a) (encodePolyExprNat b))

/-- `encodePolyExprNat` is injective. -/
theorem encodePolyExprNat_injective : Function.Injective encodePolyExprNat := by
  intro a
  induction a with
  | const _ =>
    intro b hb; cases b <;> simp only [encodePolyExprNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg PolyExpr.const hb.2
  | varN =>
    intro b hb; cases b <;> simp only [encodePolyExprNat, Nat.pair_eq_pair] at hb <;> try omega
    rfl
  | add _ _ ih1 ih2 =>
    intro b hb; cases b <;> simp only [encodePolyExprNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg₂ PolyExpr.add (ih1 hb.2.1) (ih2 hb.2.2)
  | mul _ _ ih1 ih2 =>
    intro b hb; cases b <;> simp only [encodePolyExprNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg₂ PolyExpr.mul (ih1 hb.2.1) (ih2 hb.2.2)

/-- Injective encoding of `List PolyBound` into `Nat`. -/
def encodePolyBoundListNat : List PolyBound → Nat
  | [] => 0
  | w :: ws => Nat.pair (Nat.pair w.coeff w.deg) (encodePolyBoundListNat ws) + 1

/-- `encodePolyBoundListNat` is injective. -/
theorem encodePolyBoundListNat_injective : Function.Injective encodePolyBoundListNat := by
  intro a
  induction a with
  | nil =>
    intro b hb; cases b with | nil => rfl | cons _ _ => simp [encodePolyBoundListNat] at hb
  | cons w ws ih =>
    intro b hb; cases b with
    | nil => simp [encodePolyBoundListNat] at hb
    | cons w' ws' =>
      simp only [encodePolyBoundListNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at hb
      cases w; cases w'; simp only at hb
      rcases hb with ⟨⟨rfl, rfl⟩, htl⟩
      exact congrArg (List.cons _) (ih htl)

/-- Injective encoding of `PolyProg` into `Nat`, witnessing countability of uniform programs. -/
def encodePolyProgNat : PolyProg → Nat
  | .constBits bs => Nat.pair 0 (encodeBitsNat bs)
  | .id => Nat.pair 1 0
  | .slice s l => Nat.pair 2 (Nat.pair (encodePolyExprNat s) (encodePolyExprNat l))
  | .concat p q => Nat.pair 3 (Nat.pair (encodePolyProgNat p) (encodePolyProgNat q))
  | .bitNot p => Nat.pair 4 (encodePolyProgNat p)
  | .bitAnd p q => Nat.pair 5 (Nat.pair (encodePolyProgNat p) (encodePolyProgNat q))
  | .reduceAnd p => Nat.pair 6 (encodePolyProgNat p)
  | .reduceXor p => Nat.pair 7 (encodePolyProgNat p)
  | .mux c t e =>
    Nat.pair 8 (Nat.pair (encodePolyProgNat c) (Nat.pair (encodePolyProgNat t) (encodePolyProgNat e)))
  | .comp p q => Nat.pair 9 (Nat.pair (encodePolyProgNat p) (encodePolyProgNat q))
  | .rescale s p => Nat.pair 10 (Nat.pair (encodePolyExprNat s) (encodePolyProgNat p))
  | .onSplit w ws p =>
    Nat.pair 11 (Nat.pair (Nat.pair (Nat.pair w.coeff w.deg) (encodePolyBoundListNat ws))
      (encodePolyProgNat p))
  | .dynLookup a i => Nat.pair 12 (Nat.pair (encodePolyProgNat a) (encodePolyProgNat i))
  | .forRange c iw init step =>
    Nat.pair 13 (Nat.pair (Nat.pair (encodePolyExprNat c) (encodePolyExprNat iw))
      (Nat.pair (encodePolyProgNat init) (encodePolyProgNat step)))

/-- `encodePolyProgNat` is injective. -/
theorem encodePolyProgNat_injective : Function.Injective encodePolyProgNat := by
  intro a
  induction a with
  | constBits _ =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg PolyProg.constBits (encodeBitsNat_injective hb.2)
  | id =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    rfl
  | slice _ _ =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg₂ PolyProg.slice (encodePolyExprNat_injective hb.2.1)
      (encodePolyExprNat_injective hb.2.2)
  | concat _ _ ih1 ih2 =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg₂ PolyProg.concat (ih1 hb.2.1) (ih2 hb.2.2)
  | bitNot _ ih =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg PolyProg.bitNot (ih hb.2)
  | bitAnd _ _ ih1 ih2 =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg₂ PolyProg.bitAnd (ih1 hb.2.1) (ih2 hb.2.2)
  | reduceAnd _ ih =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg PolyProg.reduceAnd (ih hb.2)
  | reduceXor _ ih =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg PolyProg.reduceXor (ih hb.2)
  | mux _ _ _ ih1 ih2 ih3 =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    rw [ih1 hb.2.1, ih2 hb.2.2.1, ih3 hb.2.2.2]
  | comp _ _ ih1 ih2 =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg₂ PolyProg.comp (ih1 hb.2.1) (ih2 hb.2.2)
  | rescale _ _ ih =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg₂ PolyProg.rescale (encodePolyExprNat_injective hb.2.1) (ih hb.2.2)
  | onSplit w ws _ ih =>
    intro b hb; cases b with
    | onSplit w' ws' _ =>
      simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb
      cases w; cases w'; simp only at hb
      rcases hb with ⟨_, ⟨⟨rfl, rfl⟩, hws⟩, hp⟩
      rw [encodePolyBoundListNat_injective hws, ih hp]
    | _ => simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb; omega
  | dynLookup _ _ ih1 ih2 =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    exact congrArg₂ PolyProg.dynLookup (ih1 hb.2.1) (ih2 hb.2.2)
  | forRange _ _ _ _ ih1 ih2 =>
    intro b hb; cases b <;> simp only [encodePolyProgNat, Nat.pair_eq_pair] at hb <;> try omega
    rw [encodePolyExprNat_injective hb.2.1.1, encodePolyExprNat_injective hb.2.1.2,
      ih1 hb.2.2.1, ih2 hb.2.2.2]

/-- Diagonal unary language separating `InPPoly` from `InP`. -/
noncomputable def diagUnaryLang : Lang := fun x =>
  open Classical in
  if h : ∃ p : PolyProg, encodePolyProgNat p = x.length then
    !(h.choose.accepts (List.replicate x.length false))
  else false

/-- Unconditional non-vacuity separation: `InP ⊊ InPPoly`. -/
theorem inP_strict_subset_inPPoly : ∃ L : Lang, InPPoly L ∧ ¬ InP L := by
  refine ⟨diagUnaryLang, ?_, ?_⟩
  · exact unaryLang_inPPoly (fun n =>
      open Classical in
      if h : ∃ p : PolyProg, encodePolyProgNat p = n then
        !(h.choose.accepts (List.replicate n false))
      else false)
  · rintro ⟨p, hp⟩
    let n := encodePolyProgNat p
    have hex : ∃ q : PolyProg, encodePolyProgNat q = n := ⟨p, rfl⟩
    have hch : hex.choose = p := encodePolyProgNat_injective hex.choose_spec
    have h1 := hp (List.replicate n false)
    have hlen : (List.replicate n false).length = n := List.length_replicate
    unfold diagUnaryLang at h1
    rw [hlen] at h1
    simp only [hex, ↓reduceDIte, hch] at h1
    cases h : p.accepts (List.replicate n false) <;> simp [h] at h1

/-! ## Section 4: Complexity Classes (`NP`, `Σ_k^P`, `Π_k^P`, `PH`, `ZPP^{NP}`) & Structural Closure -/

/-- Nondeterministic polynomial time `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : PolyProg) (w : PolyBound), ∀ x : Word, L x = true ↔
    ∃ y : BinVec (w.eval x.length), V.acceptsAt x.length (x ++ List.ofFn y) = true

/-- Co-nondeterministic polynomial time `co-NP`. -/
def InCoNP (L : Lang) : Prop := InNP (compLang L)

/-- Evaluates `k` alternating bounded quantifiers starting with existential (`ex = true`) or
universal (`ex = false`) over bit-vectors of widths `(ws i).eval n`. -/
def evalAltQuant (n : Nat) : (k : Nat) → (ex : Bool) → (Fin k → PolyBound) →
    (List Bool → Bool) → List Bool → Prop
  | 0, _, _, V, acc => V acc = true
  | k + 1, true, ws, V, acc =>
      ∃ y : BinVec ((ws 0).eval n),
        evalAltQuant n k false (fun i => ws i.succ) V (acc ++ List.ofFn y)
  | k + 1, false, ws, V, acc =>
      ∀ y : BinVec ((ws 0).eval n),
        evalAltQuant n k true (fun i => ws i.succ) V (acc ++ List.ofFn y)

/-- `k`-th existential level `Σ_k^P` of the Polynomial Hierarchy. -/
def InSigmaP (k : Nat) (L : Lang) : Prop :=
  ∃ (V : PolyProg) (ws : Fin k → PolyBound), ∀ x : Word, L x = true ↔
    evalAltQuant x.length k true ws (fun acc => V.acceptsAt x.length acc) x

/-- `k`-th universal level `Π_k^P` of the Polynomial Hierarchy. -/
def InPiP (k : Nat) (L : Lang) : Prop :=
  ∃ (V : PolyProg) (ws : Fin k → PolyBound), ∀ x : Word, L x = true ↔
    evalAltQuant x.length k false ws (fun acc => V.acceptsAt x.length acc) x

/-- The Polynomial Hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (L : Lang) : Prop := ∃ k : Nat, InSigmaP k L

/-- Polynomial-time adaptive Turing reducibility `A ≤_T^p B`. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ M : OracleProg, ∀ x : Word, M.accepts B x = A x

/-- Decodes a 2-bit `Option Bool` word: bit `0` is the validity flag and bit `1` is the value. -/
def decodeOptBool (ws : List Bool) : Option Bool :=
  if ws.getD 0 false then some (ws.getD 1 false) else none

/-- Runs a probabilistic `OracleProg` `M` on `(x, ρ)` with oracle `O`, decoding `Option Bool`. -/
def OracleProg.evalOpt (M : OracleProg) (O : Lang) (x : Word) (ρ : List Bool) : Option Bool :=
  decodeOptBool (M.eval O x.length (x ++ ρ))

/-- Zero-error probabilistic polynomial time with an `NP` oracle (`ZPP^{NP}`):
1. **Zero error:** whenever `M` outputs `some b`, `b = true ↔ L x = true`;
2. **Success probability `≥ 1/2`:** at least half of all `ρ ∈ {0, 1}^{r(|x|)}` yield `isSome`. -/
def InZPPNP (L : Lang) : Prop :=
  ∃ (A : Lang) (M : OracleProg) (r : PolyBound),
    InNP A ∧
    (∀ x : Word, ∀ ρ : BinVec (r.eval x.length), ∀ b : Bool,
      M.evalOpt A x (List.ofFn ρ) = some b → (b = true ↔ L x = true)) ∧
    (∀ x : Word,
      2 ^ (r.eval x.length) ≤
        2 * (Finset.univ.filter fun ρ : BinVec (r.eval x.length) =>
          (M.evalOpt A x (List.ofFn ρ)).isSome).card)

/-- De Morgan negation of `evalAltQuant`. -/
theorem evalAltQuant_not (n : Nat) :
    ∀ (k : Nat) (ex : Bool) (ws : Fin k → PolyBound) (V : List Bool → Bool) (acc : List Bool),
      ¬ evalAltQuant n k ex ws V acc ↔ evalAltQuant n k (!ex) ws (fun w => !(V w)) acc
  | 0, ex, _, V, acc => by cases ex <;> simp [evalAltQuant]
  | k + 1, true, ws, V, acc => by
    simp only [evalAltQuant, Bool.not_true, not_exists]
    exact forall_congr' fun y => evalAltQuant_not n k false (fun i => ws i.succ) V (acc ++ List.ofFn y)
  | k + 1, false, ws, V, acc => by
    simp only [evalAltQuant, Bool.not_false, not_forall]
    exact exists_congr fun y => evalAltQuant_not n k true (fun i => ws i.succ) V (acc ++ List.ofFn y)

/-- Negates the leading acceptance bit of a `PolyProg`. -/
def negateHeadProg (V : PolyProg) : PolyProg :=
  .bitNot (.comp V (.slice (.const 0) (.const 1)))

/-- `negateHeadProg` exactly negates `acceptsAt`. -/
@[simp] theorem negateHeadProg_acceptsAt (V : PolyProg) (n : Nat) (acc : List Bool) :
    (negateHeadProg V).acceptsAt n acc = !(V.acceptsAt n acc) := by
  simp only [negateHeadProg, PolyProg.acceptsAt, PolyProg.eval, PolyExpr.eval, slicePad,
    List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.headD_cons]
  cases V.eval n acc <;> rfl

/-- Exact duality between `Σ_k^P` and `Π_k^P`: `L ∈ Π_k^P ↔ compLang L ∈ Σ_k^P`. -/
theorem inPiP_iff_inSigmaP_compl (k : Nat) (L : Lang) :
    InPiP k L ↔ InSigmaP k (compLang L) := by
  constructor
  · rintro ⟨V, ws, hV⟩
    refine ⟨negateHeadProg V, ws, fun x => ?_⟩
    have hcomp : compLang L x = true ↔ ¬ (L x = true) := by simp [compLang]
    rw [hcomp, hV x, evalAltQuant_not]
    simp only [Bool.not_false, negateHeadProg_acceptsAt]
  · rintro ⟨V, ws, hV⟩
    refine ⟨negateHeadProg V, ws, fun x => ?_⟩
    have hcomp : L x = true ↔ ¬ (compLang L x = true) := by simp [compLang]
    rw [hcomp, hV x, evalAltQuant_not]
    simp only [Bool.not_true, negateHeadProg_acceptsAt]

/-- Exact duality `L ∈ Σ_k^P ↔ compLang L ∈ Π_k^P`. -/
theorem inSigmaP_iff_inPiP_compl (k : Nat) (L : Lang) :
    InSigmaP k L ↔ InPiP k (compLang L) := by
  rw [inPiP_iff_inSigmaP_compl, compLang_compLang]

/-- `Σ_0^P = P`. -/
theorem inSigmaP_zero_iff_inP (L : Lang) : InSigmaP 0 L ↔ InP L := by
  constructor
  · rintro ⟨V, _, hV⟩; exact ⟨V, fun x => Bool.eq_iff_iff.mpr (hV x).symm⟩
  · rintro ⟨V, hV⟩; exact ⟨V, Fin.elim0, fun x => by simp [evalAltQuant, ← hV x, PolyProg.accepts]⟩

/-- `Π_0^P = P`. -/
theorem inPiP_zero_iff_inP (L : Lang) : InPiP 0 L ↔ InP L := by
  constructor
  · rintro ⟨V, _, hV⟩; exact ⟨V, fun x => Bool.eq_iff_iff.mpr (hV x).symm⟩
  · rintro ⟨V, hV⟩; exact ⟨V, Fin.elim0, fun x => by simp [evalAltQuant, ← hV x, PolyProg.accepts]⟩

/-- `Σ_1^P = NP`. -/
theorem inSigmaP_one_iff_inNP (L : Lang) : InSigmaP 1 L ↔ InNP L := by
  constructor
  · rintro ⟨V, ws, hV⟩; exact ⟨V, ws 0, fun x => by simpa [evalAltQuant] using hV x⟩
  · rintro ⟨V, w, hV⟩; exact ⟨V, fun _ => w, fun x => by simpa [evalAltQuant] using hV x⟩

/-- `Π_1^P = co-NP`. -/
theorem inPiP_one_iff_inCoNP (L : Lang) : InPiP 1 L ↔ InCoNP L := by
  rw [inPiP_iff_inSigmaP_compl, inSigmaP_one_iff_inNP]; rfl

/-- `evalAltQuant` with a leading 0-width block drops that block identically. -/
private theorem evalAltQuant_cons_zero (n k : Nat) (ex : Bool) (ws : Fin k → PolyBound)
    (V : List Bool → Bool) (acc : List Bool) :
    evalAltQuant n (k + 1) ex (Fin.cons (PolyBound.const 0) ws) V acc ↔
      evalAltQuant n k (!ex) ws V acc := by
  cases ex
  · simp only [evalAltQuant, Bool.not_false, Fin.cons_zero, Fin.cons_succ, PolyBound.eval_const]
    exact ⟨fun h => by simpa [List.ofFn_zero] using h Fin.elim0,
      fun h _ => by simpa [List.ofFn_zero] using h⟩
  · simp only [evalAltQuant, Bool.not_true, Fin.cons_zero, Fin.cons_succ, PolyBound.eval_const]
    exact ⟨fun ⟨_, hy⟩ => by simpa [List.ofFn_zero] using hy,
      fun h => ⟨Fin.elim0, by simpa [List.ofFn_zero] using h⟩⟩

/-- `Σ_k^P ⊆ Π_{k+1}^P`. -/
theorem inSigmaP_subset_inPiP_succ (k : Nat) {L : Lang} (h : InSigmaP k L) : InPiP (k + 1) L := by
  rcases h with ⟨V, ws, hV⟩
  exact ⟨V, Fin.cons (PolyBound.const 0) ws, fun x => by rw [evalAltQuant_cons_zero]; exact hV x⟩

/-- `Π_k^P ⊆ Σ_{k+1}^P`. -/
theorem inPiP_subset_inSigmaP_succ (k : Nat) {L : Lang} (h : InPiP k L) : InSigmaP (k + 1) L := by
  rcases h with ⟨V, ws, hV⟩
  exact ⟨V, Fin.cons (PolyBound.const 0) ws, fun x => by rw [evalAltQuant_cons_zero]; exact hV x⟩

/-- `InSigmaP` is monotone: `Σ_k^P ⊆ Σ_{k+1}^P`. -/
theorem inSigmaP_mono_succ (k : Nat) {L : Lang} (h : InSigmaP k L) : InSigmaP (k + 1) L := by
  rcases h with ⟨V, ws, hV⟩
  let ws' : Fin (k + 1) → PolyBound := Fin.snoc ws (PolyBound.const 0)
  have haux : ∀ (n m : Nat) (ex : Bool) (u : Fin m → PolyBound) (acc : List Bool),
      evalAltQuant n (m + 1) ex (Fin.snoc u (PolyBound.const 0))
        (fun w => V.acceptsAt n w) acc ↔
      evalAltQuant n m ex u (fun w => V.acceptsAt n w) acc := by
    intro n m
    induction m with
    | zero =>
      intro ex u acc
      cases ex
      · simp only [evalAltQuant, Fin.snoc_zero, PolyBound.eval_const]
        exact ⟨fun h => by simpa [List.ofFn_zero] using h Fin.elim0,
          fun h _ => by simpa [List.ofFn_zero] using h⟩
      · simp only [evalAltQuant, Fin.snoc_zero, PolyBound.eval_const]
        exact ⟨fun ⟨_, hy⟩ => by simpa [List.ofFn_zero] using hy,
          fun h => ⟨Fin.elim0, by simpa [List.ofFn_zero] using h⟩⟩
    | succ m ihm =>
      intro ex u acc
      have hsucc : (fun i : Fin (m + 1) =>
          Fin.snoc (α := fun _ => PolyBound) u (PolyBound.const 0) i.succ) =
          Fin.snoc (α := fun _ => PolyBound) (fun i : Fin m => u i.succ) (PolyBound.const 0) := by
        funext i
        refine Fin.lastCases (by simp [Fin.snoc]) (fun j => ?_) i
        have hj1 : (j.castSucc.succ : Fin (m + 2)) = j.succ.castSucc := rfl
        rw [hj1, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have h0 : Fin.snoc (α := fun _ => PolyBound) u (PolyBound.const 0) 0 = u 0 := by
        have hz : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [hz, Fin.snoc_castSucc]
      cases ex
      · simp only [evalAltQuant]; rw [h0]
        refine forall_congr' fun y => ?_
        have h' := ihm true (fun i => u i.succ) (acc ++ List.ofFn y)
        rwa [← hsucc] at h'
      · simp only [evalAltQuant]; rw [h0]
        refine exists_congr fun y => ?_
        have h' := ihm false (fun i => u i.succ) (acc ++ List.ofFn y)
        rwa [← hsucc] at h'
  exact ⟨V, ws', fun x => (hV x).trans (haux x.length k true ws x).symm⟩

/-- `InSigmaP` is monotone for all `j ≤ k`. -/
theorem inSigmaP_mono {j k : Nat} (hjk : j ≤ k) {L : Lang} (h : InSigmaP j L) : InSigmaP k L := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact inSigmaP_mono_succ _ ih

/-- `InPiP` is monotone for all `j ≤ k`. -/
theorem inPiP_mono {j k : Nat} (hjk : j ≤ k) {L : Lang} (h : InPiP j L) : InPiP k L := by
  rw [inPiP_iff_inSigmaP_compl] at h ⊢; exact inSigmaP_mono hjk h

/-- Every language in `InP` lies in `InNP`. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L := by
  rw [← inSigmaP_one_iff_inNP]
  exact inSigmaP_mono (by omega : 0 ≤ 1) ((inSigmaP_zero_iff_inP L).mpr h)

/-- Every language in `InNP` lies in `InZPPNP` (1 oracle query to `L`, 0 random bits). -/
theorem inNP_subset_inZPPNP {L : Lang} (h : InNP L) : InZPPNP L := by
  let M : OracleProg :=
    { queryCount := .const 1
      queryLen := .varN
      stateLen := .const 1
      initProg := .constBits [false]
      queryProg := .slice (.const 0) .varN
      stepProg := .slice (.add .varN (.const 1)) (.const 1)
      outProg := .concat (.constBits [true]) (.slice .varN (.const 1)) }
  refine ⟨L, M, PolyBound.const 0, h, ?_, ?_⟩
  · intro x ρ b hb
    have hρ : List.ofFn ρ = [] := by simp
    simp only [M, OracleProg.evalOpt, OracleProg.eval, oracleLoopAux, PolyProg.eval,
      PolyExpr.eval, hρ, List.append_nil, decodeOptBool] at hb
    have h0 : slicePad x 0 x.length = x := slicePad_self x
    have h1 : slicePad [false] 0 1 = [false] := rfl
    have h2 : slicePad (x ++ [false]) 0 x.length = x := slicePad_append_left x [false]
    have h3 : slicePad (x ++ [false] ++ [L x]) (x.length + 1) 1 = [L x] := by
      have hl : (x ++ [false]).length = x.length + 1 := by simp
      rw [← hl, slicePad_append_shift_zero]; rfl
    have h3b : slicePad [L x] 0 1 = [L x] := rfl
    have h4 : slicePad (x ++ [L x]) x.length 1 = [L x] := slicePad_append_right x [L x]
    rw [h1, h2, h0, h3, h3b, h4] at hb
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
      ↓reduceIte, Option.some.injEq] at hb
    subst hb; rfl
  · intro x
    have hfilt : (Finset.univ.filter fun ρ : BinVec 0 =>
        (M.evalOpt L x (List.ofFn ρ)).isSome) = Finset.univ := by
      ext ρ
      simp [M, OracleProg.evalOpt, OracleProg.eval, oracleLoopAux, PolyProg.eval,
        PolyExpr.eval, decodeOptBool]
    rw [PolyBound.eval_const, hfilt]; simp

/-- Every language in `InP` lies in `InZPPNP`. -/
theorem inP_subset_inZPPNP {L : Lang} (h : InP L) : InZPPNP L :=
  inNP_subset_inZPPNP (inP_subset_inNP h)

/-- Changing only `outProg` does not affect `oracleLoopAux`. -/
private theorem oracleLoopAux_with_outProg (M : OracleProg) (p : PolyProg) (A : Lang)
    (n : Nat) (xs : List Bool) (k : Nat) (s : List Bool) :
    oracleLoopAux { M with outProg := p } A n xs k s = oracleLoopAux M A n xs k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih _

/-- **Structural Closure 1 (`ZPP^{NP} = co-ZPP^{NP}`):**
`InZPPNP` is closed under Boolean complementation. -/
theorem inZPPNP_compl {L : Lang} (hL : InZPPNP L) : InZPPNP (compLang L) := by
  rcases hL with ⟨A, M, r, hA, hZero, hProb⟩
  let pOut : PolyProg := .comp M.outProg
    (.concat (.slice (.const 0) (.const 1)) (.bitNot (.slice (.const 1) (.const 1))))
  let M' : OracleProg := { M with outProg := pOut }
  have hEvalOpt : ∀ (x : Word) (ρ : List Bool),
      M'.evalOpt A x ρ = (M.evalOpt A x ρ).map (! ·) := by
    intro x ρ
    have hEval : M'.eval A x.length (x ++ ρ) =
        [(M.eval A x.length (x ++ ρ)).getD 0 false,
         !((M.eval A x.length (x ++ ρ)).getD 1 false)] := by
      simp only [M', OracleProg.eval, oracleLoopAux_with_outProg, pOut, PolyProg.eval,
        PolyExpr.eval, slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero,
        List.cons_append, List.nil_append]
    simp only [OracleProg.evalOpt, decodeOptBool, hEval, List.getD_cons_zero, List.getD_cons_succ]
    cases (M.eval A x.length (x ++ ρ)).getD 0 false <;> simp
  refine ⟨A, M', r, hA, fun x ρ b hb => ?_, fun x => ?_⟩
  · rw [hEvalOpt] at hb
    cases h : M.evalOpt A x (List.ofFn ρ) with
    | none => simp [h] at hb
    | some b0 =>
      simp only [h, Option.map_some, Option.some.injEq] at hb
      subst hb
      have h0 := hZero x ρ b0 h
      cases b0 <;> cases hLx : L x <;> simp [compLang, hLx] at h0 ⊢
  · have hEq : (Finset.univ.filter fun ρ : BinVec (r.eval x.length) =>
        (M'.evalOpt A x (List.ofFn ρ)).isSome) =
      (Finset.univ.filter fun ρ : BinVec (r.eval x.length) =>
        (M.evalOpt A x (List.ofFn ρ)).isSome) := by
      ext ρ; simp [hEvalOpt]
    rw [hEq]; exact hProb x

/-- Bijection splitting a `(k * m)`-bit vector into `k` independent `m`-bit chunks. -/
def chunkEquiv (k m : Nat) : BinVec (k * m) ≃ (Fin k → BinVec m) where
  toFun ρ i j := ρ ⟨i.1 * m + j.1, by
    have hmul : (i.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m i.2
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  invFun f idx :=
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact absurd idx.2 (by simp)
      · exact hpos
    have hlt : idx.1 < m * k := Nat.lt_of_lt_of_eq idx.2 (Nat.mul_comm k m)
    f ⟨idx.1 / m, Nat.div_lt_of_lt_mul hlt⟩ ⟨idx.1 % m, Nat.mod_lt _ hm⟩
  left_inv ρ := by
    funext idx
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact absurd idx.2 (by simp)
      · exact hpos
    dsimp only; congr 1; apply Fin.ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv f := by
    funext i j
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    have hdiv : (i.1 * m + j.1) / m = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, Nat.add_zero]
    have hmod : (i.1 * m + j.1) % m = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    dsimp only
    have hbound : i.1 * m + j.1 < m * k := by
      have h1 : (i.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m i.2
      have hj : j.1 < m := j.2
      rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.mul_comm m k]; omega
    have hi : (⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul hbound⟩ : Fin k) = i := Fin.ext hdiv
    have hj : (⟨(i.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
    rw [hi, hj]

/-- `k`-fold zero-error amplification oracle machine for `M : OracleProg` with random tape `r`.
Uses a `(Q + 1)`-bit one-hot phase register inside `state` so each of the `k` chunks executes
`Q` genuine queries of `M` followed by 1 finalize/latch/advance transition.
State layout (width `2 + rk + (Q + 1) + S`):
`res (2) ++ rem (rk) ++ cnt (Q + 1) ++ innerS (S)`. -/
def ampOracleProg (M : OracleProg) (r : PolyBound) (k : Nat) : OracleProg :=
  let rk : PolyExpr := ((PolyBound.const k).mul r).toPolyExpr
  let rE : PolyExpr := r.toPolyExpr
  let Q : PolyExpr := M.queryCount
  let Q1 : PolyExpr := .add Q (.const 1)
  let S : PolyExpr := M.stateLen
  let inLen : PolyExpr := .add .varN rk
  let xSlice : PolyProg := .slice (.const 0) .varN
  -- Inside `initProg`: input is `x ++ ρ` (length `n + rk`).
  let chunk0Init : PolyProg := .slice .varN rE
  let s0Init : PolyProg := .comp (.comp (.concat xSlice chunk0Init) M.initProg) (.slice (.const 0) S)
  let cnt0 : PolyProg := .comp (.constBits [true]) (.slice (.const 0) Q1)
  let initP : PolyProg :=
    .concat (.constBits [false, false]) (.concat (.slice .varN rk) (.concat cnt0 s0Init))
  -- Inside `queryProg`: input is `x ++ ρ ++ res ++ rem ++ cnt ++ innerS`.
  let remQ : PolyProg := .slice (.add inLen (.const 2)) rk
  let chunkQ : PolyProg := .comp remQ (.slice (.const 0) rE)
  let innerSQ : PolyProg := .slice (.add inLen (.add (.const 2) (.add rk Q1))) S
  let queryP : PolyProg := .comp (.concat xSlice (.concat chunkQ innerSQ)) M.queryProg
  -- Inside `stepProg`: input is `x ++ ρ ++ res ++ rem ++ cnt ++ innerS ++ [ansBit]`.
  let resS : PolyProg := .slice inLen (.const 2)
  let resV : PolyProg := .slice inLen (.const 1)
  let remS : PolyProg := .slice (.add inLen (.const 2)) rk
  let chunkS : PolyProg := .comp remS (.slice (.const 0) rE)
  let cntS : PolyProg := .slice (.add inLen (.add (.const 2) rk)) Q1
  let isFinal : PolyProg := .slice (.add inLen (.add (.const 2) (.add rk Q))) (.const 1)
  let innerSS : PolyProg := .slice (.add inLen (.add (.const 2) (.add rk Q1))) S
  let ansS : PolyProg := .slice (.add inLen (.add (.const 2) (.add rk (.add Q1 S)))) (.const 1)
  -- Normal query step (`isFinal = false`):
  let nextCntNorm : PolyProg := .comp (.concat (.constBits [false]) cntS) (.slice (.const 0) Q1)
  let nextSNorm : PolyProg :=
    .comp (.comp (.concat xSlice (.concat chunkS (.concat innerSS ansS))) M.stepProg) (.slice (.const 0) S)
  let stateNorm : PolyProg := .concat resS (.concat remS (.concat nextCntNorm nextSNorm))
  -- Finalize chunk step (`isFinal = true`):
  let tryOut : PolyProg :=
    .comp (.comp (.concat xSlice (.concat chunkS innerSS)) M.outProg) (.slice (.const 0) (.const 2))
  let nextResFin : PolyProg := .mux resV resS tryOut
  let nextRemFin : PolyProg := .comp remS (.slice rE rk)
  let nextChunkFin : PolyProg := .comp nextRemFin (.slice (.const 0) rE)
  let nextSFin : PolyProg :=
    .comp (.comp (.concat xSlice nextChunkFin) M.initProg) (.slice (.const 0) S)
  let stateFin : PolyProg := .concat nextResFin (.concat nextRemFin (.concat cnt0 nextSFin))
  { queryCount := .mul (.const k) Q1
    queryLen := M.queryLen
    stateLen := .add (.const 2) (.add rk (.add Q1 S))
    initProg := initP
    queryProg := queryP
    stepProg := .mux isFinal stateFin stateNorm
    outProg := .slice inLen (.const 2) }

/-- One-hot vector of length `len` with `true` at position `pos` (when `pos < len`). -/
private def oneHot (pos len : Nat) : List Bool :=
  (List.range len).map fun i => decide (i = pos)

/-- Length of `oneHot pos len` is `len`. -/
@[simp] private theorem oneHot_length (pos len : Nat) : (oneHot pos len).length = len := by
  simp [oneHot]

/-- Index lookup into `oneHot pos len`. -/
private theorem oneHot_getD (pos len i : Nat) :
    (oneHot pos len).getD i false = if i < len then decide (i = pos) else false := by
  unfold oneHot
  by_cases hi : i < len <;> simp [List.getD_eq_getElem?_getD, hi]

/-- Shifting `oneHot pos len` right by 1 prepending `false` yields `oneHot (pos + 1) len`. -/
private theorem slicePad_false_cons_oneHot (pos len : Nat) :
    slicePad (false :: oneHot pos len) 0 len = oneHot (pos + 1) len := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < len := by simpa using h1
    simp only [slicePad, oneHot, List.getElem_map, List.getElem_range, Nat.zero_add]
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < len := by omega
      simp [List.getD_eq_getElem?_getD, hi']

/-- Slicing `[true]` to length `Q + 1` gives `oneHot 0 (Q + 1)`. -/
private theorem slicePad_true_eq_oneHot_zero (Q : Nat) :
    slicePad [true] 0 (Q + 1) = oneHot 0 (Q + 1) := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [slicePad, oneHot, List.getElem_map, List.getElem_range, Nat.zero_add]
    cases i <;> simp

/-- Helper: running `M`'s `ampOracleProg` through `j` normal steps + 1 finalize step executes
exactly `oracleLoopAux M` for the remaining `j` queries and latches the chunk result. -/
private theorem ampOracleProg_chunk_steps (A : Lang) (M : OracleProg) (r : PolyBound) (k : Nat)
    (x : Word) (ρ : List Bool) (hρ : ρ.length = k * r.eval x.length)
    (v0 b0 : Bool) (rem : List Bool) (hrem : rem.length = k * r.eval x.length) :
    let n := x.length
    let Q := M.queryCount.eval n
    let S := M.stateLen.eval n
    let rk := k * r.eval n
    let ch := slicePad rem 0 (r.eval n)
    ∀ (p j : Nat), p + j = Q → ∀ (s : List Bool), s.length = S →
      oracleLoopAux (ampOracleProg M r k) A n (x ++ ρ) (j + 1)
        ([v0, b0] ++ rem ++ oneHot p (Q + 1) ++ s) =
        (if v0 then [v0, b0]
         else slicePad (M.outProg.eval n (x ++ ch ++ oracleLoopAux M A n (x ++ ch) j s)) 0 2) ++
          slicePad rem (r.eval n) rk ++ oneHot 0 (Q + 1) ++
          slicePad (M.initProg.eval n (x ++ slicePad (slicePad rem (r.eval n) rk) 0 (r.eval n))) 0 S := by
  intro n Q S rk ch p j
  have hρ' : ρ.length = rk := hρ
  have hrem' : rem.length = rk := hrem
  induction j generalizing p with
  | zero =>
    intro hpj s hs
    have hpQ : p = Q := by omega
    subst hpQ
    have hInLen : (x ++ ρ).length = n + rk := by simp [n, hρ']
    have hRkEq : ((PolyBound.const k).mul r).eval n = rk := by simp [rk, PolyBound.eval_mul]
    simp only [oracleLoopAux, ampOracleProg, PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr,
      hRkEq, List.append_assoc]
    -- Show `isFinal` evaluates to `[true]` since `oneHot Q (Q + 1)` has `true` at index `Q`:
    have hstOff : ∀ tail : List Bool, (x ++ ρ ++ ([v0, b0] ++ (rem ++ (oneHot Q (Q + 1) ++ (s ++ tail))))).getD
        (n + rk + (2 + (rk + Q))) false = true := by
      intro tail
      have hxl : x.length = n := rfl
      have hpref : (x ++ ρ ++ [v0, b0] ++ rem).length = n + rk + 2 + rk := by
        simp [hxl, hρ', hrem']; omega
      have hre : x ++ ρ ++ ([v0, b0] ++ (rem ++ (oneHot Q (Q + 1) ++ (s ++ tail)))) =
          (x ++ ρ ++ [v0, b0] ++ rem) ++ (oneHot Q (Q + 1) ++ (s ++ tail)) := by
        simp [List.append_assoc]
      rw [hre, List.getD_eq_getElem?_getD]
      have hidx : n + rk + (2 + (rk + Q)) = (x ++ ρ ++ [v0, b0] ++ rem).length + Q := by omega
      rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp)]
      have hget := oneHot_getD Q (Q + 1) Q
      simpa [List.getD_eq_getElem?_getD] using hget
    -- Extract all slices cleanly using the exact tail in the goal:
    set qTail : List Bool := [A (slicePad (M.queryProg.eval n (slicePad (x ++ (ρ ++ ([v0, b0] ++ (rem ++
      (oneHot Q (Q + 1) ++ s))))) 0 n ++ (slicePad (slicePad (x ++ (ρ ++ ([v0, b0] ++ (rem ++
        (oneHot Q (Q + 1) ++ s))))) (n + rk + 2) rk) 0 (r.eval n) ++
        slicePad (x ++ (ρ ++ ([v0, b0] ++ (rem ++ (oneHot Q (Q + 1) ++ s)))))
          (n + rk + (2 + (rk + (Q + 1)))) S))) 0 (M.queryLen.eval n))]
    let big := x ++ (ρ ++ ([v0, b0] ++ (rem ++ (oneHot Q (Q + 1) ++ (s ++ qTail)))))
    have hBigRe : big = x ++ ρ ++ ([v0, b0] ++ (rem ++ (oneHot Q (Q + 1) ++ (s ++ qTail)))) := by
      simp [big, List.append_assoc]
    have hIsFin : (slicePad big (n + rk + (2 + (rk + Q))) 1).headD false = true := by
      simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.headD_cons]
      rw [hBigRe]; exact hstOff qTail
    have hX : slicePad big 0 n = x := by
      exact slicePad_append_left x _
    have hResV : (slicePad big (n + rk) 1).headD false = v0 := by
      have hre : big = (x ++ ρ) ++ ([v0, b0] ++ (rem ++ (oneHot Q (Q + 1) ++ (s ++ qTail)))) := by
        simp [big, List.append_assoc]
      rw [hre, ← hInLen, slicePad_append_shift_zero]; simp [slicePad]
    have hRes : slicePad big (n + rk) 2 = [v0, b0] := by
      have hre : big = (x ++ ρ) ++ ([v0, b0] ++ (rem ++ (oneHot Q (Q + 1) ++ (s ++ qTail)))) := by
        simp [big, List.append_assoc]
      rw [hre, ← hInLen, slicePad_append_shift_zero]; simp [slicePad, List.range_succ]
    have hRem : slicePad big (n + rk + 2) rk = rem := by
      have hxl : x.length = n := rfl
      have hre : big = (x ++ ρ ++ [v0, b0]) ++ (rem ++ (oneHot Q (Q + 1) ++ (s ++ qTail))) := by
        simp [big, List.append_assoc]
      have hl : (x ++ ρ ++ [v0, b0]).length = n + rk + 2 := by simp [hxl, hρ']; omega
      rw [hre, ← hl, slicePad_append_shift_zero, ← hrem', slicePad_append_left]
    have hInS : slicePad big (n + rk + (2 + (rk + (Q + 1)))) S = s := by
      have hxl : x.length = n := rfl
      have hre : big = (x ++ ρ ++ [v0, b0] ++ rem ++ oneHot Q (Q + 1)) ++ (s ++ qTail) := by
        simp [big, List.append_assoc]
      have hl : (x ++ ρ ++ [v0, b0] ++ rem ++ oneHot Q (Q + 1)).length =
          n + rk + (2 + (rk + (Q + 1))) := by simp [hxl, hρ', hrem']; omega
      rw [hre, ← hl, slicePad_append_shift_zero, ← hs, slicePad_append_left]
    change slicePad (if (slicePad big (n + rk + (2 + (rk + Q))) 1).headD false = true then _ else _)
      0 (2 + (rk + (Q + 1 + S))) = _
    rw [hIsFin]
    simp only [↓reduceIte]
    change slicePad ((if (slicePad big (n + rk) 1).headD false = true then slicePad big (n + rk) 2
      else slicePad (slicePad (M.outProg.eval n (slicePad big 0 n ++
        (slicePad (slicePad big (n + rk + 2) rk) 0 (r.eval n) ++
          slicePad big (n + rk + (2 + (rk + (Q + 1)))) S))) 0 2) 0 (slicePad big (n + rk) 2).length) ++
      (slicePad (slicePad big (n + rk + 2) rk) (r.eval n) rk ++
        (slicePad [true] 0 (Q + 1) ++
          slicePad (M.initProg.eval n (slicePad big 0 n ++
            slicePad (slicePad (slicePad big (n + rk + 2) rk) (r.eval n) rk) 0 (r.eval n))) 0 S)))
      0 (2 + (rk + (Q + 1 + S))) = _
    rw [hResV, hRes, hRem, hInS, hX, slicePad_true_eq_oneHot_zero]
    have h2 : ([v0, b0] : List Bool).length = 2 := rfl
    rw [h2]
    have hpad2 : slicePad (slicePad (M.outProg.eval n (x ++ (ch ++ s))) 0 2) 0 2 =
        slicePad (M.outProg.eval n (x ++ ch ++ s)) 0 2 := by
      have h := slicePad_self (slicePad (M.outProg.eval n (x ++ ch ++ s)) 0 2)
      simpa [List.append_assoc] using h
    have hlenOut : ((if v0 = true then [v0, b0] else slicePad (M.outProg.eval n (x ++ ch ++ s)) 0 2) ++
        (slicePad rem (r.eval n) rk ++ (oneHot 0 (Q + 1) ++
          slicePad (M.initProg.eval n (x ++ slicePad (slicePad rem (r.eval n) rk) 0 (r.eval n))) 0 S))).length =
        2 + (rk + (Q + 1 + S)) := by
      cases v0
      · simp
      · simp; omega
    cases v0
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlenOut ⊢
      rw [hpad2, ← hlenOut, slicePad_self]; simp [List.append_assoc]
    · simp only [↓reduceIte] at hlenOut ⊢
      rw [← hlenOut, slicePad_self]
  | succ j ih =>
    intro hpj s hs
    have hxl : x.length = n := rfl
    have hInLen : (x ++ ρ).length = n + rk := by simp [hxl, hρ']
    have hRkEq : ((PolyBound.const k).mul r).eval n = rk := by simp [rk, PolyBound.eval_mul]
    rw [oracleLoopAux]
    conv_rhs => rw [oracleLoopAux]
    -- Show query equals `slicePad (M.queryProg.eval n (x ++ ch ++ s)) 0 (M.queryLen.eval n)`
    -- and `isFinal` is `false` since `p < Q`:
    let st := [v0, b0] ++ rem ++ oneHot p (Q + 1) ++ s
    have hQArg : slicePad ((ampOracleProg M r k).queryProg.eval n (x ++ ρ ++ st)) 0 (M.queryLen.eval n) =
        slicePad (M.queryProg.eval n (x ++ ch ++ s)) 0 (M.queryLen.eval n) := by
      simp only [ampOracleProg, PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hRkEq]
      have hX : slicePad (x ++ ρ ++ st) 0 n = x := by
        have hre : x ++ ρ ++ st = x ++ (ρ ++ st) := by simp [List.append_assoc]
        rw [hre]; exact slicePad_append_left x _
      have hRem : slicePad (x ++ ρ ++ st) (n + rk + 2) rk = rem := by
        have hre : x ++ ρ ++ st = (x ++ ρ ++ [v0, b0]) ++ (rem ++ (oneHot p (Q + 1) ++ s)) := by
          simp [st, List.append_assoc]
        have hl : (x ++ ρ ++ [v0, b0]).length = n + rk + 2 := by simp [hxl, hρ']; omega
        rw [hre, ← hl, slicePad_append_shift_zero, ← hrem', slicePad_append_left]
      have hS : slicePad (x ++ ρ ++ st) (n + rk + (2 + (rk + (Q + 1)))) S = s := by
        have hre : x ++ ρ ++ st = (x ++ ρ ++ [v0, b0] ++ rem ++ oneHot p (Q + 1)) ++ s := by
          simp [st, List.append_assoc]
        have hl : (x ++ ρ ++ [v0, b0] ++ rem ++ oneHot p (Q + 1)).length =
            n + rk + (2 + (rk + (Q + 1))) := by simp [hxl, hρ', hrem']; omega
        rw [hre, ← hl, ← hs, slicePad_append_right]
      rw [hX, hRem, hS]; simp [ch, List.append_assoc]
    have hqLenEq : (ampOracleProg M r k).queryLen.eval n = M.queryLen.eval n := rfl
    have hstLenEq : (ampOracleProg M r k).stateLen.eval n = 2 + (rk + (Q + 1 + S)) := by
      simp [ampOracleProg, PolyExpr.eval, PolyBound.eval_toPolyExpr, hRkEq, Q, S]
    rw [hqLenEq, hQArg, hstLenEq]
    set ansBit := A (slicePad (M.queryProg.eval n (x ++ ch ++ s)) 0 (M.queryLen.eval n))
    let big := x ++ ρ ++ st ++ [ansBit]
    have hIsFin : (slicePad big (n + rk + (2 + (rk + Q))) 1).headD false = false := by
      have hre : big = (x ++ ρ ++ [v0, b0] ++ rem) ++ (oneHot p (Q + 1) ++ (s ++ [ansBit])) := by
        simp [big, st, List.append_assoc]
      have hl : (x ++ ρ ++ [v0, b0] ++ rem).length = n + rk + 2 + rk := by
        simp [hxl, hρ', hrem']; omega
      simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.headD_cons]
      rw [hre, List.getD_eq_getElem?_getD]
      have hidx : n + rk + (2 + (rk + Q)) = (x ++ ρ ++ [v0, b0] ++ rem).length + Q := by omega
      rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp)]
      have hget := oneHot_getD p (Q + 1) Q
      have hne : Q ≠ p := by omega
      simpa [List.getD_eq_getElem?_getD, hne] using hget
    have hX : slicePad big 0 n = x := by
      have hre : big = x ++ (ρ ++ st ++ [ansBit]) := by simp [big, List.append_assoc]
      rw [hre]; exact slicePad_append_left x _
    have hRes : slicePad big (n + rk) 2 = [v0, b0] := by
      have hre : big = (x ++ ρ) ++ ([v0, b0] ++ (rem ++ (oneHot p (Q + 1) ++ (s ++ [ansBit])))) := by
        simp [big, st, List.append_assoc]
      rw [hre, ← hInLen, slicePad_append_shift_zero]; simp [slicePad, List.range_succ]
    have hRem : slicePad big (n + rk + 2) rk = rem := by
      have hre : big = (x ++ ρ ++ [v0, b0]) ++ (rem ++ (oneHot p (Q + 1) ++ (s ++ [ansBit]))) := by
        simp [big, st, List.append_assoc]
      have hl : (x ++ ρ ++ [v0, b0]).length = n + rk + 2 := by simp [hxl, hρ']; omega
      rw [hre, ← hl, slicePad_append_shift_zero, ← hrem', slicePad_append_left]
    have hCnt : slicePad big (n + rk + (2 + rk)) (Q + 1) = oneHot p (Q + 1) := by
      have hre : big = (x ++ ρ ++ [v0, b0] ++ rem) ++ (oneHot p (Q + 1) ++ (s ++ [ansBit])) := by
        simp [big, st, List.append_assoc]
      have hl : (x ++ ρ ++ [v0, b0] ++ rem).length = n + rk + (2 + rk) := by
        simp [hxl, hρ', hrem']; omega
      rw [hre, ← hl, slicePad_append_shift_zero]
      simpa [oneHot_length] using slicePad_append_left (oneHot p (Q + 1)) (s ++ [ansBit])
    have hInS : slicePad big (n + rk + (2 + (rk + (Q + 1)))) S = s := by
      have hre : big = (x ++ ρ ++ [v0, b0] ++ rem ++ oneHot p (Q + 1)) ++ (s ++ [ansBit]) := by
        simp [big, st, List.append_assoc]
      have hl : (x ++ ρ ++ [v0, b0] ++ rem ++ oneHot p (Q + 1)).length =
          n + rk + (2 + (rk + (Q + 1))) := by simp [hxl, hρ', hrem']; omega
      rw [hre, ← hl, slicePad_append_shift_zero, ← hs, slicePad_append_left]
    have hAns : slicePad big (n + rk + (2 + (rk + (Q + 1 + S)))) 1 = [ansBit] := by
      have hre : big = (x ++ ρ ++ [v0, b0] ++ rem ++ oneHot p (Q + 1) ++ s) ++ [ansBit] := by
        simp [big, st, List.append_assoc]
      have hl : (x ++ ρ ++ [v0, b0] ++ rem ++ oneHot p (Q + 1) ++ s).length =
          n + rk + (2 + (rk + (Q + 1 + S))) := by simp [hxl, hρ', hrem', hs]; omega
      rw [hre, ← hl, slicePad_append_shift_zero]; rfl
    have hStepEq : slicePad ((ampOracleProg M r k).stepProg.eval n big) 0 (2 + (rk + (Q + 1 + S))) =
        [v0, b0] ++ rem ++ oneHot (p + 1) (Q + 1) ++
          slicePad (M.stepProg.eval n (x ++ ch ++ s ++ [ansBit])) 0 S := by
      simp only [ampOracleProg, PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hRkEq]
      change slicePad (if (slicePad big (n + rk + (2 + (rk + Q))) 1).headD false = true then _ else _)
        0 (2 + (rk + (Q + 1 + S))) = _
      rw [hIsFin]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNormBody : slicePad (slicePad big (n + rk) 2 ++ (slicePad big (n + rk + 2) rk ++
          (slicePad ([false] ++ slicePad big (n + rk + (2 + rk)) (Q + 1)) 0 (Q + 1) ++
            slicePad (M.stepProg.eval n (slicePad big 0 n ++
              (slicePad (slicePad big (n + rk + 2) rk) 0 (r.eval n) ++
                (slicePad big (n + rk + (2 + (rk + (Q + 1)))) S ++
                  slicePad big (n + rk + (2 + (rk + (Q + 1 + S)))) 1)))) 0 S)))
          0 (2 + (rk + (Q + 1 + S))) =
          [v0, b0] ++ rem ++ oneHot (p + 1) (Q + 1) ++
            slicePad (M.stepProg.eval n (x ++ ch ++ s ++ [ansBit])) 0 S := by
        rw [hRes, hRem, hCnt, hX, hInS, hAns, List.singleton_append, slicePad_false_cons_oneHot]
        have hlenN : ([v0, b0] ++ (rem ++ (oneHot (p + 1) (Q + 1) ++
            slicePad (M.stepProg.eval n (x ++ (ch ++ (s ++ [ansBit])))) 0 S))).length =
            2 + (rk + (Q + 1 + S)) := by simp [hrem']; omega
        rw [← hlenN, slicePad_self]; simp [ch, List.append_assoc]
      have hlenLHS : ((if (slicePad big (n + rk) 1).headD false = true then slicePad big (n + rk) 2
          else slicePad (slicePad (M.outProg.eval n (slicePad big 0 n ++
            (slicePad (slicePad big (n + rk + 2) rk) 0 (r.eval n) ++
              slicePad big (n + rk + (2 + (rk + (Q + 1)))) S))) 0 2) 0 (slicePad big (n + rk) 2).length) ++
          (slicePad (slicePad big (n + rk + 2) rk) (r.eval n) rk ++
            (slicePad [true] 0 (Q + 1) ++
              slicePad (M.initProg.eval n (slicePad big 0 n ++
                slicePad (slicePad (slicePad big (n + rk + 2) rk) (r.eval n) rk) 0 (r.eval n))) 0 S))).length =
          2 + (rk + (Q + 1 + S)) := by
        split_ifs <;> simp
      rw [hlenLHS]
      have hpadSelf : slicePad ([v0, b0] ++ rem ++ oneHot (p + 1) (Q + 1) ++
          slicePad (M.stepProg.eval n (x ++ ch ++ s ++ [ansBit])) 0 S) 0 (2 + (rk + (Q + 1 + S))) =
          [v0, b0] ++ rem ++ oneHot (p + 1) (Q + 1) ++
            slicePad (M.stepProg.eval n (x ++ ch ++ s ++ [ansBit])) 0 S := by
        have hl : ([v0, b0] ++ rem ++ oneHot (p + 1) (Q + 1) ++
            slicePad (M.stepProg.eval n (x ++ ch ++ s ++ [ansBit])) 0 S).length =
            2 + (rk + (Q + 1 + S)) := by simp [hrem']; omega
        rw [← hl, slicePad_self]
      rw [hNormBody, hpadSelf]
    rw [hStepEq]
    have hIH := ih (p + 1) (by omega)
      (slicePad (M.stepProg.eval n (x ++ ch ++ s ++ [ansBit])) 0 S) (slicePad_length ..)
    exact hIH

/-- **Structural Closure 2 (`ZPP^{NP}` Amplification):**
Repeating any `InZPPNP` machine `k ≥ 1` independent times preserves **exact zero error** and
boosts the non-abort probability from `≥ 1/2` to **`≥ 1 - 2^{-k}`** (exact pure-`ℕ` counting). -/
theorem inZPPNP_amplification {L : Lang} (hL : InZPPNP L) (k : Nat) (_hk : 1 ≤ k) :
    ∃ (A : Lang) (M' : OracleProg) (rk : PolyBound),
      InNP A ∧
      (∀ x : Word, ∀ ρ : BinVec (rk.eval x.length), ∀ b : Bool,
        M'.evalOpt A x (List.ofFn ρ) = some b → (b = true ↔ L x = true)) ∧
      (∀ x : Word,
        2 ^ k * (Finset.univ.filter fun ρ : BinVec (rk.eval x.length) =>
          (M'.evalOpt A x (List.ofFn ρ)).isNone).card ≤ 2 ^ (rk.eval x.length)) ∧
      (∀ x : Word,
        (2 ^ k - 1) * 2 ^ (rk.eval x.length) ≤
          2 ^ k * (Finset.univ.filter fun ρ : BinVec (rk.eval x.length) =>
            (M'.evalOpt A x (List.ofFn ρ)).isSome).card) := by
  rcases hL with ⟨A, M, r, hA, hZero, hProb⟩
  let rk : PolyBound := (PolyBound.const k).mul r
  let M' : OracleProg := ampOracleProg M r k
  have hrkEval : ∀ n, rk.eval n = k * r.eval n := fun n => by simp [rk, PolyBound.eval_mul]
  have hLoopAdd : ∀ (O : Lang) (n : Nat) (xs : List Bool) (a b : Nat) (s : List Bool),
      oracleLoopAux M' O n xs (a + b) s = oracleLoopAux M' O n xs b (oracleLoopAux M' O n xs a s) := by
    intro O n xs a
    induction a with
    | zero => intro b s; simp [oracleLoopAux]
    | succ a ih =>
      intro b s
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h, oracleLoopAux, oracleLoopAux, ih]
  -- Multi-chunk loop invariant over `c` remaining chunks starting at chunk index `i`:
  have hChunks : ∀ (x : Word) (ρ : BinVec (rk.eval x.length)) (c i : Nat) (hci : c + i ≤ k)
      (v0 b0 : Bool) (rem : List Bool),
      rem.length = rk.eval x.length →
      (∀ t : Nat, (ht : t < c) →
        slicePad rem (t * r.eval x.length) (r.eval x.length) =
          List.ofFn (chunkEquiv k (r.eval x.length) (ρ ∘ Fin.cast (hrkEval x.length).symm)
            ⟨i + t, by omega⟩)) →
      let n := x.length
      let Q := M.queryCount.eval n
      let S := M.stateLen.eval n
      let ch0 := slicePad rem 0 (r.eval n)
      let res := slicePad (oracleLoopAux M' A n (x ++ List.ofFn ρ) (c * (Q + 1))
        ([v0, b0] ++ rem ++ oneHot 0 (Q + 1) ++ slicePad (M.initProg.eval n (x ++ ch0)) 0 S)) 0 2
      (v0 = true → res = [true, b0]) ∧
      (v0 = false →
        (decodeOptBool res = none ↔
          ∀ t : Nat, (ht : t < c) →
            M.evalOpt A x (List.ofFn (chunkEquiv k (r.eval n)
              (ρ ∘ Fin.cast (hrkEval n).symm) ⟨i + t, by omega⟩)) = none) ∧
        (∀ b : Bool, decodeOptBool res = some b → (b = true ↔ L x = true))) := by
    intro x ρ c
    induction c with
    | zero =>
      intro i _ v0 b0 rem _ _
      refine ⟨fun hv => by subst hv; simp [oracleLoopAux, slicePad, List.range_succ],
        fun hv => by
          subst hv
          refine ⟨by simp [oracleLoopAux, slicePad, decodeOptBool],
            fun b hb => by simp [oracleLoopAux, slicePad, decodeOptBool] at hb⟩⟩
    | succ c ih =>
      intro i hci v0 b0 rem hremLen hrem
      let n := x.length
      let Q := M.queryCount.eval n
      let S := M.stateLen.eval n
      let chunk0 := List.ofFn (chunkEquiv k (r.eval n) (ρ ∘ Fin.cast (hrkEval n).symm) ⟨i, by omega⟩)
      have hChunk0 : slicePad rem 0 (r.eval n) = chunk0 := by simpa using hrem 0 (Nat.zero_lt_succ c)
      let rem' := slicePad rem (r.eval n) (rk.eval n)
      have hrem'Len : rem'.length = rk.eval n := slicePad_length ..
      have hrem' : ∀ t : Nat, (ht : t < c) →
          slicePad rem' (t * r.eval n) (r.eval n) =
            List.ofFn (chunkEquiv k (r.eval n) (ρ ∘ Fin.cast (hrkEval n).symm) ⟨i + 1 + t, by omega⟩) := by
        intro t ht
        have hle : (t + 1) * r.eval n ≤ rk.eval n := by
          rw [hrkEval]; exact Nat.mul_le_mul_right _ (by omega)
        have hsl : slicePad rem' (t * r.eval n) (r.eval n) =
            slicePad rem ((t + 1) * r.eval n) (r.eval n) := by
          apply List.ext_getElem
          · simp
          · intro u hu _
            have hu' : u < r.eval n := by simpa using hu
            have hlt : t * r.eval n + u < rk.eval n := by
              have hmul' : (t + 1) * r.eval n = t * r.eval n + r.eval n := by ring
              omega
            simp only [rem', slicePad, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem (by simpa using hlt)]
            simp only [List.getElem_map, List.getElem_range, Option.getD_some]
            have heq : r.eval n + (t * r.eval n + u) = (t + 1) * r.eval n + u := by ring
            rw [heq]
        rw [hsl]
        have hidx : (⟨i + (t + 1), by omega⟩ : Fin k) = ⟨i + 1 + t, by omega⟩ :=
          Fin.ext (show i + (t + 1) = i + 1 + t by omega)
        simpa [hidx] using hrem (t + 1) (by omega)
      have hMul : (c + 1) * (Q + 1) = (Q + 1) + c * (Q + 1) := by ring
      have hStep1 := ampOracleProg_chunk_steps A M r k x (List.ofFn ρ) (by simp [hrkEval])
        v0 b0 rem (by simpa [hrkEval] using hremLen) 0 Q (Nat.zero_add Q)
        (slicePad (M.initProg.eval n (x ++ slicePad rem 0 (r.eval n))) 0 S) (slicePad_length ..)
      dsimp only
      rw [hMul, hLoopAdd, hStep1]
      have hRemEq : slicePad rem (r.eval n) (k * r.eval n) = rem' := by simp [rem', hrkEval]
      rw [hRemEq, hChunk0]
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · subst hv
        exact (ih (i + 1) (by omega) true b0 rem' hrem'Len hrem').1 rfl
      · subst hv
        simp only [Bool.false_eq_true, ↓reduceIte]
        set out0 := M.eval A n (x ++ chunk0)
        set v1 := out0.getD 0 false
        set b1 := out0.getD 1 false
        have hPair : slicePad (M.outProg.eval n (x ++ chunk0 ++ oracleLoopAux M A n (x ++ chunk0) Q
            (slicePad (M.initProg.eval n (x ++ chunk0)) 0 S))) 0 2 = [v1, b1] := by
          simp [slicePad, v1, b1, out0, OracleProg.eval, Q, S, List.range_succ]
        rw [hPair]
        cases hv1 : v1
        · obtain ⟨hNone, hSound⟩ := (ih (i + 1) (by omega) false b1 rem' hrem'Len hrem').2 rfl
          have h0None : M.evalOpt A x chunk0 = none := by
            simp [OracleProg.evalOpt, decodeOptBool, out0, v1] at hv1 ⊢; exact hv1
          refine ⟨?_, hSound⟩
          rw [hNone]
          constructor
          · intro hall t ht
            cases t with
            | zero => simpa [chunk0] using h0None
            | succ t' =>
              have hidx : (⟨i + 1 + t', by omega⟩ : Fin k) = ⟨i + (t' + 1), by omega⟩ :=
                Fin.ext (show i + 1 + t' = i + (t' + 1) by omega)
              simpa [hidx] using hall t' (by omega)
          · intro hall t ht
            have hidx : (⟨i + (t + 1), by omega⟩ : Fin k) = ⟨i + 1 + t, by omega⟩ :=
              Fin.ext (show i + (t + 1) = i + 1 + t by omega)
            simpa [hidx] using hall (t + 1) (by omega)
        · have hOut := (ih (i + 1) (by omega) true b1 rem' hrem'Len hrem').1 rfl
          have h0Some : M.evalOpt A x chunk0 = some b1 := by
            unfold OracleProg.evalOpt decodeOptBool
            rw [show (M.eval A n (x ++ chunk0)).getD 0 false = true from hv1]; rfl
          have hZero0 := hZero x (chunkEquiv k (r.eval n)
            (ρ ∘ Fin.cast (hrkEval n).symm) ⟨i, by omega⟩) b1 h0Some
          rw [hOut]
          refine ⟨?_, fun b hb => ?_⟩
          · simp only [decodeOptBool, List.getD_cons_zero, ↓reduceIte, reduceCtorEq, false_iff,
              not_forall]
            refine ⟨0, Nat.zero_lt_succ c, fun hNone => ?_⟩
            have hidx : (⟨i + 0, by omega⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (Nat.add_zero i)
            rw [hidx] at hNone
            change M.evalOpt A x chunk0 = none at hNone
            rw [h0Some] at hNone; cases hNone
          · simp only [decodeOptBool, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
              Option.some.injEq] at hb
            subst hb; exact hZero0
  have hMain : ∀ (x : Word) (ρ : BinVec (rk.eval x.length)),
      (M'.evalOpt A x (List.ofFn ρ) = none ↔
        ∀ idx : Fin k, M.evalOpt A x (List.ofFn (chunkEquiv k (r.eval x.length)
          (ρ ∘ Fin.cast (hrkEval x.length).symm) idx)) = none) ∧
      (∀ b : Bool, M'.evalOpt A x (List.ofFn ρ) = some b → (b = true ↔ L x = true)) := by
    intro x ρ
    let n := x.length
    have hrem : ∀ t : Nat, (ht : t < k) →
        slicePad (List.ofFn ρ) (t * r.eval n) (r.eval n) =
          List.ofFn (chunkEquiv k (r.eval n) (ρ ∘ Fin.cast (hrkEval n).symm) ⟨0 + t, by omega⟩) := by
      intro t ht
      apply List.ext_getElem
      · simp
      · intro u hu _
        have hu' : u < r.eval n := by simpa using hu
        have hlt : t * r.eval n + u < rk.eval n := by
          rw [hrkEval]
          have h1 : (t + 1) * r.eval n ≤ k * r.eval n := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        simp only [slicePad, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem_ofFn, chunkEquiv, Equiv.coe_fn_mk, Function.comp_apply, Fin.cast_mk,
          Nat.zero_add]
        rw [List.getElem?_eq_getElem (by simpa using hlt)]; simp
    have hEval := (hChunks x ρ k 0 (by omega) false false (List.ofFn ρ) (by simp) hrem).2 rfl
    have hEqM' : M'.evalOpt A x (List.ofFn ρ) =
        decodeOptBool (slicePad (oracleLoopAux M' A n (x ++ List.ofFn ρ)
          (k * (M.queryCount.eval n + 1))
          ([false, false] ++ List.ofFn ρ ++ oneHot 0 (M.queryCount.eval n + 1) ++
            slicePad (M.initProg.eval n (x ++ slicePad (List.ofFn ρ) 0 (r.eval n))) 0
              (M.stateLen.eval n))) 0 2) := by
      simp only [M', ampOracleProg, OracleProg.evalOpt, OracleProg.eval, PolyProg.eval,
        PolyExpr.eval, PolyBound.eval_toPolyExpr]
      have hX : slicePad (x ++ List.ofFn ρ) 0 n = x := slicePad_append_left x _
      have hR : slicePad (x ++ List.ofFn ρ) n (rk.eval n) = List.ofFn ρ := by
        simpa [n] using slicePad_append_right x (List.ofFn ρ)
      have hCh0 : slicePad (x ++ List.ofFn ρ) n (r.eval n) = slicePad (List.ofFn ρ) 0 (r.eval n) :=
        slicePad_append_shift_zero x _ _
      rw [hX, hR, hCh0, slicePad_true_eq_oneHot_zero]
      have hρLen : (List.ofFn ρ).length = rk.eval n := List.length_ofFn
      have hInitLen : ([false, false] ++ (List.ofFn ρ ++ (oneHot 0 (M.queryCount.eval n + 1) ++
          slicePad (M.initProg.eval n (x ++ slicePad (List.ofFn ρ) 0 (r.eval n))) 0
            (M.stateLen.eval n)))).length =
          2 + (rk.eval n + (M.queryCount.eval n + 1 + M.stateLen.eval n)) := by
        simp only [List.length_append, List.length_cons, List.length_nil, hρLen,
          oneHot_length, slicePad_length]
      have hInitPad := slicePad_self ([false, false] ++ (List.ofFn ρ ++ (oneHot 0 (M.queryCount.eval n + 1) ++
          slicePad (M.initProg.eval n (x ++ slicePad (List.ofFn ρ) 0 (r.eval n))) 0
            (M.stateLen.eval n))))
      rw [hInitLen] at hInitPad
      change decodeOptBool (slicePad (x ++ List.ofFn ρ ++ oracleLoopAux M' A n (x ++ List.ofFn ρ)
        (k * (M.queryCount.eval n + 1)) (slicePad _ 0 (2 + (rk.eval n + (M.queryCount.eval n + 1 +
          M.stateLen.eval n))))) (n + rk.eval n) 2) = _
      rw [hInitPad]
      have hInLen : (x ++ List.ofFn ρ).length = n + rk.eval n := by simp [n]
      have hSh := slicePad_append_shift_zero (x ++ List.ofFn ρ)
        (oracleLoopAux M' A n (x ++ List.ofFn ρ) (k * (M.queryCount.eval n + 1))
          ([false, false] ++ (List.ofFn ρ ++ (oneHot 0 (M.queryCount.eval n + 1) ++
            slicePad (M.initProg.eval n (x ++ slicePad (List.ofFn ρ) 0 (r.eval n))) 0
              (M.stateLen.eval n))))) 2
      rw [hInLen] at hSh
      rw [hSh]; simp only [List.append_assoc]; rfl
    rw [hEqM']
    refine ⟨?_, hEval.2⟩
    rw [hEval.1]
    exact ⟨fun h idx => by simpa using h idx.1 idx.2, fun h t ht => by simpa using h ⟨t, ht⟩⟩
  have hBadBound : ∀ x : Word,
      2 ^ k * (Finset.univ.filter fun ρ : BinVec (rk.eval x.length) =>
        (M'.evalOpt A x (List.ofFn ρ)).isNone).card ≤ 2 ^ (rk.eval x.length) := by
    intro x
    let m := r.eval x.length
    let bad1 : Finset (BinVec m) := Finset.univ.filter fun ρ₀ => (M.evalOpt A x (List.ofFn ρ₀)).isNone
    let good1 : Finset (BinVec m) := Finset.univ.filter fun ρ₀ => (M.evalOpt A x (List.ofFn ρ₀)).isSome
    have hPart1 : bad1.card + good1.card = 2 ^ m := by
      have hdisj : Disjoint bad1 good1 := Finset.disjoint_filter.mpr fun ρ _ h1 h2 => by
        cases h : M.evalOpt A x (List.ofFn ρ) <;> simp [h] at h1 h2
      have hunion : bad1 ∪ good1 = Finset.univ := by
        ext ρ
        simp only [bad1, good1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases M.evalOpt A x (List.ofFn ρ) <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
      simp [Fintype.card_bool]
    have hBad1 : 2 * bad1.card ≤ 2 ^ m := by
      have hP : 2 ^ m ≤ 2 * good1.card := hProb x
      omega
    have hCardEq : (Finset.univ.filter fun ρ : BinVec (rk.eval x.length) =>
        (M'.evalOpt A x (List.ofFn ρ)).isNone).card = bad1.card ^ k := by
      have hbij : (Finset.univ.filter fun ρ : BinVec (rk.eval x.length) =>
          (M'.evalOpt A x (List.ofFn ρ)).isNone).card =
        (Fintype.piFinset (fun _ : Fin k => bad1)).card := by
        refine Finset.card_bij (fun ρ _ => chunkEquiv k m (ρ ∘ Fin.cast (hrkEval x.length).symm))
          ?_ ?_ ?_
        · intro ρ hρ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none] at hρ
          rw [Fintype.mem_piFinset]; intro idx
          simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none]
          exact (hMain x ρ).1.mp hρ idx
        · intro ρ₁ _ ρ₂ _ heq
          have hinj := (chunkEquiv k m).injective heq
          funext idx
          simpa using congrFun hinj (Fin.cast (hrkEval x.length) idx)
        · intro f hf
          rw [Fintype.mem_piFinset] at hf
          let ρ : BinVec (rk.eval x.length) := (chunkEquiv k m).symm f ∘ Fin.cast (hrkEval x.length)
          have hcomp : ρ ∘ Fin.cast (hrkEval x.length).symm = (chunkEquiv k m).symm f := by
            funext u; simp [ρ]
          refine ⟨ρ, ?_, by rw [hcomp, Equiv.apply_symm_apply]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none]
          apply (hMain x ρ).1.mpr; intro idx
          rw [hcomp, Equiv.apply_symm_apply]
          have hfi := hf idx
          simpa [bad1, Option.isNone_iff_eq_none] using hfi
      rw [hbij, Fintype.card_piFinset]; simp
    rw [hCardEq, hrkEval, Nat.mul_comm k m, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hBad1 k
  refine ⟨A, M', rk, hA, fun x ρ b hb => (hMain x ρ).2 b hb, hBadBound, fun x => ?_⟩
  let badK := Finset.univ.filter fun ρ : BinVec (rk.eval x.length) =>
    (M'.evalOpt A x (List.ofFn ρ)).isNone
  let goodK := Finset.univ.filter fun ρ : BinVec (rk.eval x.length) =>
    (M'.evalOpt A x (List.ofFn ρ)).isSome
  have hPartK : badK.card + goodK.card = 2 ^ (rk.eval x.length) := by
    have hdisj : Disjoint badK goodK := Finset.disjoint_filter.mpr fun ρ _ h1 h2 => by
      cases h : M'.evalOpt A x (List.ofFn ρ) <;> simp [h] at h1 h2
    have hunion : badK ∪ goodK = Finset.univ := by
      ext ρ
      simp only [badK, goodK, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases M'.evalOpt A x (List.ofFn ρ) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_bool]
  have hB : 2 ^ k * badK.card ≤ 2 ^ (rk.eval x.length) := hBadBound x
  have hpowPos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hmul : 2 ^ k * badK.card + 2 ^ k * goodK.card = 2 ^ k * 2 ^ (rk.eval x.length) := by
    rw [← Nat.mul_add, hPartK]
  have hsub : (2 ^ k - 1) * 2 ^ (rk.eval x.length) + 2 ^ (rk.eval x.length) =
      2 ^ k * 2 ^ (rk.eval x.length) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ hpowPos
  change (2 ^ k - 1) * 2 ^ (rk.eval x.length) ≤ 2 ^ k * goodK.card
  omega

/-- Single-step helper for `zppnpSigma2Verifier`'s transcript replay loop. -/
private def zppnpReplayStep (M : OracleProg) (r : PolyBound) (V_A : PolyProg) (w_A : PolyBound) :
    PolyProg :=
  let rE : PolyExpr := r.toPolyExpr
  let Q : PolyExpr := M.queryCount
  let qLen : PolyExpr := M.queryLen
  let S : PolyExpr := M.stateLen
  let W : PolyExpr := w_A.toPolyExpr.subst qLen
  let QW : PolyExpr := .mul Q W
  let y1E : PolyExpr := (PolyExpr.add rE (.add Q QW)).toPolyBound.toPolyExpr
  let y2E : PolyExpr := W.toPolyBound.toPolyExpr
  let totIn : PolyExpr := .add .varN (.add y1E y2E)
  let xρ : PolyProg := .slice (.const 0) (.add .varN rE)
  let neg0 : PolyProg := .slice (.add .varN y1E) W
  let okCur : PolyProg := .slice totIn (.const 1)
  let ansCur : PolyProg := .slice (.add totIn (.const 1)) Q
  let aBit : PolyProg := .comp ansCur (.slice (.const 0) (.const 1))
  let posCur : PolyProg := .slice (.add totIn (.add (.const 1) Q)) QW
  let pWit : PolyProg := .comp posCur (.slice (.const 0) W)
  let sCur : PolyProg := .slice (.add totIn (.add (.const 1) (.add Q QW))) S
  let qVec : PolyProg := .comp (.comp (.concat xρ sCur) M.queryProg) (.slice (.const 0) qLen)
  let posOk : PolyProg :=
    .comp (.concat qVec pWit) (.rescale qLen (.comp V_A (.slice (.const 0) (.const 1))))
  let negHit : PolyProg :=
    .comp (.concat qVec neg0) (.rescale qLen (.comp V_A (.slice (.const 0) (.const 1))))
  let qOk : PolyProg := .mux aBit posOk (.bitNot negHit)
  let nextOk : PolyProg := .bitAnd okCur qOk
  let nextAns : PolyProg := .comp ansCur (.slice (.const 1) Q)
  let nextPos : PolyProg := .comp posCur (.slice W QW)
  let nextS : PolyProg :=
    .comp (.comp (.concat xρ (.concat sCur aBit)) M.stepProg) (.slice (.const 0) S)
  .concat nextOk (.concat nextAns (.concat nextPos nextS))

/-- Deterministic `Σ_2^P` transcript-verification `PolyProg` for a `ZPP^{NP}` machine `M` with
`NP` oracle verifier `(V_A, w_A)` and random-tape bound `r`.
Input layout (`x ++ y₁ ++ y₂`):
- `x` (length `n`),
- `y₁ = ρ (r) ++ ans (Q) ++ pos (Q * W) ++ pad` (length `y1Bound.eval n`),
- `y₂ = neg (W) ++ pad` (length `y2Bound.eval n`). -/
def zppnpSigma2Verifier (M : OracleProg) (r : PolyBound) (V_A : PolyProg) (w_A : PolyBound) :
    PolyProg :=
  let rE : PolyExpr := r.toPolyExpr
  let Q : PolyExpr := M.queryCount
  let qLen : PolyExpr := M.queryLen
  let S : PolyExpr := M.stateLen
  let W : PolyExpr := w_A.toPolyExpr.subst qLen
  let QW : PolyExpr := .mul Q W
  let xρ : PolyProg := .slice (.const 0) (.add .varN rE)
  let ans0 : PolyProg := .slice (.add .varN rE) Q
  let pos0 : PolyProg := .slice (.add .varN (.add rE Q)) QW
  let s0 : PolyProg := .comp (.comp xρ M.initProg) (.slice (.const 0) S)
  let initSt : PolyProg := .concat (.constBits [true]) (.concat ans0 (.concat pos0 s0))
  let loopRun : PolyProg := .forRange Q (.const 0) initSt (zppnpReplayStep M r V_A w_A)
  let finalBuf : PolyProg := .concat xρ loopRun
  let offF : PolyExpr := .add .varN rE
  let okFin : PolyProg := .slice offF (.const 1)
  let sFin : PolyProg := .slice (.add offF (.add (.const 1) (.add Q QW))) S
  let outRes : PolyProg := .comp (.concat (.slice (.const 0) offF) sFin) M.outProg
  .comp finalBuf (.bitAnd okFin (.bitAnd (.comp outRes (.slice (.const 0) (.const 1)))
    (.comp outRes (.slice (.const 1) (.const 1)))))

/-- Pure specification of `zppnpSigma2Verifier`'s transcript replay loop. -/
private def replaySpec (M : OracleProg) (V_A : PolyProg) (w_A : PolyBound) (n : Nat)
    (xρ neg : List Bool) : Nat → Bool → List Bool → List Bool → List Bool → Bool × List Bool
  | 0, ok, _, _, s => (ok, s)
  | steps + 1, ok, ansR, posR, s =>
    let qLen := M.queryLen.eval n
    let Q := M.queryCount.eval n
    let S := M.stateLen.eval n
    let W := w_A.eval qLen
    let q := slicePad (M.queryProg.eval n (xρ ++ s)) 0 qLen
    let a := ansR.getD 0 false
    let pw := slicePad posR 0 W
    let qOk := if a then V_A.acceptsAt qLen (q ++ pw) else !(V_A.acceptsAt qLen (q ++ neg))
    replaySpec M V_A w_A n xρ neg steps (ok && qOk)
      (slicePad ansR 1 Q) (slicePad posR W (Q * W))
      (slicePad (M.stepProg.eval n (xρ ++ s ++ [a])) 0 S)

/-- Once `ok = false`, `replaySpec` always returns `.1 = false`. -/
private theorem replaySpec_false (M : OracleProg) (V_A : PolyProg) (w_A : PolyBound) (n : Nat)
    (xρ neg : List Bool) (steps : Nat) (ansR posR s : List Bool) :
    (replaySpec M V_A w_A n xρ neg steps false ansR posR s).1 = false := by
  induction steps generalizing ansR posR s with
  | zero => rfl
  | succ steps ih => simpa [replaySpec] using ih _ _ _

/-- One step of `zppnpReplayStep` matches `replaySpec`. -/
private theorem zppnpReplayStep_eval (M : OracleProg) (r : PolyBound) (V_A : PolyProg)
    (w_A : PolyBound) (x : Word) (ρ : BinVec (r.eval x.length)) (y1Rest : List Bool)
    (y2 : BinVec ((w_A.toPolyExpr.subst M.queryLen).toPolyBound.eval x.length))
    (ok : Bool) (ansR posR s : List Bool) :
    let n := x.length
    let Q := M.queryCount.eval n
    let qLen := M.queryLen.eval n
    let S := M.stateLen.eval n
    let W := w_A.eval qLen
    let y1B := (PolyExpr.add r.toPolyExpr (.add M.queryCount
      (.mul M.queryCount (w_A.toPolyExpr.subst M.queryLen)))).toPolyBound
    (List.ofFn ρ ++ y1Rest).length = y1B.eval n →
    ansR.length = Q → posR.length = Q * W → s.length = S →
    let outer := x ++ (List.ofFn ρ ++ y1Rest) ++ List.ofFn y2
    let xρ := x ++ List.ofFn ρ
    let q := slicePad (M.queryProg.eval n (xρ ++ s)) 0 qLen
    let a := ansR.getD 0 false
    let pw := slicePad posR 0 W
    let nw := slicePad (List.ofFn y2) 0 W
    let qOk := if a then V_A.acceptsAt qLen (q ++ pw) else !(V_A.acceptsAt qLen (q ++ nw))
    (zppnpReplayStep M r V_A w_A).eval n (outer ++ ([ok] ++ ansR ++ posR ++ s) ++ []) =
      [ok && qOk] ++ (slicePad ansR 1 Q ++ (slicePad posR W (Q * W) ++
        slicePad (M.stepProg.eval n (xρ ++ s ++ [a])) 0 S)) := by
  intro n Q qLen S W y1B hy1Len haR hpR hs
  have hWVal : (w_A.toPolyExpr.subst M.queryLen).eval n = W := by
    simp [W, qLen, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr]
  have hy2Le : W ≤ (w_A.toPolyExpr.subst M.queryLen).toPolyBound.eval n := by
    rw [← hWVal]; exact (w_A.toPolyExpr.subst M.queryLen).eval_le_toPolyBound n
  let outer := x ++ (List.ofFn ρ ++ y1Rest) ++ List.ofFn y2
  let y2B := (w_A.toPolyExpr.subst M.queryLen).toPolyBound
  have hOuterLen : outer.length = n + (y1B.eval n + y2B.eval n) := by
    simp only [outer, List.length_append, hy1Len, List.length_ofFn]
    dsimp only [n, y2B]; omega
  simp only [List.append_nil, zppnpReplayStep, PolyProg.eval, PolyExpr.eval,
    PolyBound.eval_toPolyExpr, hWVal]
  have hxρ : slicePad (outer ++ ([ok] ++ ansR ++ posR ++ s)) 0 (n + r.eval n) =
      x ++ List.ofFn ρ := by
    have hre : outer ++ ([ok] ++ ansR ++ posR ++ s) =
        (x ++ List.ofFn ρ) ++ (y1Rest ++ List.ofFn y2 ++ ([ok] ++ ansR ++ posR ++ s)) := by
      simp [outer, List.append_assoc]
    have hl : (x ++ List.ofFn ρ).length = n + r.eval n := by simp [n]
    rw [hre, ← hl, slicePad_append_left]
  have hNeg : slicePad (outer ++ ([ok] ++ ansR ++ posR ++ s)) (n + y1B.eval n) W =
      slicePad (List.ofFn y2) 0 W := by
    have hre : outer ++ ([ok] ++ ansR ++ posR ++ s) =
        (x ++ (List.ofFn ρ ++ y1Rest)) ++ (List.ofFn y2 ++ ([ok] ++ ansR ++ posR ++ s)) := by
      simp [outer, List.append_assoc]
    have hl : (x ++ (List.ofFn ρ ++ y1Rest)).length = n + y1B.eval n := by
      rw [List.length_append, hy1Len]
    rw [hre, ← hl, slicePad_append_shift_zero, slicePad_append_prefix _ _ (by simpa [y2B] using hy2Le)]
  have hOk : slicePad (outer ++ ([ok] ++ ansR ++ posR ++ s)) (n + (y1B.eval n + y2B.eval n)) 1 =
      [ok] := by
    rw [← hOuterLen, slicePad_append_shift_zero]; simp [slicePad]
  have hAns : slicePad (outer ++ ([ok] ++ ansR ++ posR ++ s))
      (n + (y1B.eval n + y2B.eval n) + 1) Q = ansR := by
    rw [← hOuterLen, slicePad_append_shift]
    have hre : [ok] ++ ansR ++ posR ++ s = [ok] ++ (ansR ++ (posR ++ s)) := by
      simp [List.append_assoc]
    have h1 : ([ok] : List Bool).length = 1 := rfl
    rw [hre, ← h1, slicePad_append_shift_zero, ← haR, slicePad_append_left]
  have hPos : slicePad (outer ++ ([ok] ++ ansR ++ posR ++ s))
      (n + (y1B.eval n + y2B.eval n) + (1 + Q)) (Q * W) = posR := by
    rw [← hOuterLen, slicePad_append_shift]
    have hre : [ok] ++ ansR ++ posR ++ s = ([ok] ++ ansR) ++ (posR ++ s) := by
      simp [List.append_assoc]
    have h1 : ([ok] ++ ansR).length = 1 + Q := by simp [haR]; omega
    rw [hre, ← h1, slicePad_append_shift_zero, ← hpR, slicePad_append_left]
  have hS : slicePad (outer ++ ([ok] ++ ansR ++ posR ++ s))
      (n + (y1B.eval n + y2B.eval n) + (1 + (Q + Q * W))) S = s := by
    rw [← hOuterLen, slicePad_append_shift]
    have h1 : ([ok] ++ ansR ++ posR).length = 1 + (Q + Q * W) := by simp [haR, hpR]; omega
    rw [← h1, ← hs, slicePad_append_right]
  change binOpPad (· && ·) (slicePad (outer ++ ([ok] ++ ansR ++ posR ++ s))
      (n + (y1B.eval n + y2B.eval n)) 1) _ ++ _ = _
  rw [hxρ, hNeg, hOk, hAns, hPos, hS]
  have ha1 : slicePad ansR 0 1 = [ansR.getD 0 false] := by simp [slicePad, List.range_one]
  rw [ha1]
  have hgetHead : ∀ bs : List Bool, slicePad bs 0 1 = [bs.headD false] := fun bs => by
    cases bs <;> simp [slicePad, List.range_one]
  have hPosBit : slicePad (V_A.eval qLen (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0 qLen ++
      slicePad posR 0 W)) 0 1 =
      [V_A.acceptsAt qLen (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0 qLen ++
        slicePad posR 0 W)] := hgetHead _
  have hNegBit : slicePad (V_A.eval qLen (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0 qLen ++
      slicePad (List.ofFn y2) 0 W)) 0 1 =
      [V_A.acceptsAt qLen (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0 qLen ++
        slicePad (List.ofFn y2) 0 W)] := hgetHead _
  rw [hPosBit, hNegBit]
  have hsp1 : ∀ b : Bool, slicePad [b] 0 1 = [b] := fun _ => rfl
  cases ansR.getD 0 false <;>
    simp [binOpPad, List.range_one, List.append_assoc, hsp1, Q, S]

/-- Slicing `xs` from `0` to `xs.length + m` pads with `m` copies of `false`. -/
private theorem slicePad_zero_add (xs : List Bool) (m : Nat) :
    slicePad xs 0 (xs.length + m) = xs ++ List.replicate m false := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add,
      List.getD_eq_getElem?_getD]
    by_cases hi : i < xs.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_append_left hi]
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.getElem_append_right (by omega),
        List.getElem_replicate]

/-- Soundness of `replaySpec`: if `replaySpec` passes for every negative witness `nw`,
then every answer bit matches the true `NP` oracle `A` and the final state matches `oracleLoopAux`. -/
private theorem replaySpec_sound (A : Lang) (M : OracleProg) (V_A : PolyProg) (w_A : PolyBound)
    (hVA : ∀ q : Word, A q = true ↔ ∃ w : BinVec (w_A.eval q.length),
      V_A.acceptsAt q.length (q ++ List.ofFn w) = true)
    (n : Nat) (xρ : List Bool) (steps : Nat) (ok : Bool) (ansR posR s : List Bool)
    (hall : ∀ nw : List Bool, nw.length = w_A.eval (M.queryLen.eval n) →
      (replaySpec M V_A w_A n xρ nw steps ok ansR posR s).1 = true) :
    ok = true ∧ ∀ nw : List Bool, nw.length = w_A.eval (M.queryLen.eval n) →
      (replaySpec M V_A w_A n xρ nw steps ok ansR posR s).2 =
        oracleLoopAux M A n xρ steps s := by
  induction steps generalizing ok ansR posR s with
  | zero =>
    exact ⟨hall (List.replicate (w_A.eval (M.queryLen.eval n)) false) (by simp), fun _ _ => rfl⟩
  | succ steps ih =>
    have hok : ok = true := by
      cases ok
      · have h0 := hall (List.replicate (w_A.eval (M.queryLen.eval n)) false) (by simp)
        rw [replaySpec_false] at h0; cases h0
      · rfl
    subst hok
    let qLen := M.queryLen.eval n
    let q := slicePad (M.queryProg.eval n (xρ ++ s)) 0 qLen
    let a := ansR.getD 0 false
    let pw := slicePad posR 0 (w_A.eval qLen)
    have hqLen : q.length = qLen := slicePad_length ..
    have hqOkAll : ∀ nw : List Bool, nw.length = w_A.eval qLen →
        (if a = true then V_A.acceptsAt qLen (q ++ pw) else !V_A.acceptsAt qLen (q ++ nw)) = true := by
      intro nw hnw
      by_contra hne
      have hfalse : (if a = true then V_A.acceptsAt qLen (q ++ pw)
          else !V_A.acceptsAt qLen (q ++ nw)) = false := by
        cases h : (if a = true then V_A.acceptsAt qLen (q ++ pw)
          else !V_A.acceptsAt qLen (q ++ nw)) <;> simp_all
      have h0 := hall nw hnw
      simp only [replaySpec, Bool.true_and] at h0
      rw [hfalse, replaySpec_false] at h0
      cases h0
    have haEq : a = A q := by
      cases ha : a
      · symm; apply Bool.eq_false_iff.mpr; intro hAq
        obtain ⟨w, hw⟩ := (hVA q).mp hAq
        have hqOk := hqOkAll (List.ofFn w) (by simp [hqLen])
        simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hqOk
        have hw' : V_A.acceptsAt qLen (q ++ List.ofFn w) = true := by rw [← hqLen]; exact hw
        rw [hw'] at hqOk; cases hqOk
      · symm; apply (hVA q).mpr
        have hqOk := hqOkAll (List.replicate (w_A.eval qLen) false) (by simp)
        simp only [ha, ↓reduceIte] at hqOk
        let w : BinVec (w_A.eval q.length) := fun i => pw.getD i.1 false
        have hwList : List.ofFn w = pw := by
          apply List.ext_getElem
          · simp [pw, hqLen]
          · intro i h1 _
            have hi : i < pw.length := by simpa [pw, hqLen] using h1
            simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        refine ⟨w, ?_⟩
        rw [hwList, hqLen]; exact hqOk
    have hTail : ∀ nw : List Bool, nw.length = w_A.eval qLen →
        (replaySpec M V_A w_A n xρ nw steps true (slicePad ansR 1 (M.queryCount.eval n))
          (slicePad posR (w_A.eval qLen) (M.queryCount.eval n * w_A.eval qLen))
          (slicePad (M.stepProg.eval n (xρ ++ s ++ [a])) 0 (M.stateLen.eval n))).1 = true := by
      intro nw hnw
      have h0 := hall nw hnw
      simp only [replaySpec, Bool.true_and] at h0
      rwa [hqOkAll nw hnw] at h0
    obtain ⟨_, hRec⟩ := ih true _ _ _ hTail
    refine ⟨rfl, fun nw hnw => ?_⟩
    simp only [replaySpec, Bool.true_and, oracleLoopAux]
    rw [hqOkAll nw hnw, hRec nw hnw, ← haEq]

/-- Completeness of `replaySpec`: honest oracle answers and `NP` witnesses make `replaySpec`
succeed for every negative witness `nw` and match `oracleLoopAux`. -/
private theorem replaySpec_complete (A : Lang) (M : OracleProg) (V_A : PolyProg) (w_A : PolyBound)
    (hVA : ∀ q : Word, A q = true ↔ ∃ w : BinVec (w_A.eval q.length),
      V_A.acceptsAt q.length (q ++ List.ofFn w) = true)
    (n : Nat) (xρ : List Bool) (steps : Nat) (hsteps : steps ≤ M.queryCount.eval n) (s : List Bool) :
    ∃ (ansL posL : List Bool),
      ansL.length = steps ∧ posL.length = steps * w_A.eval (M.queryLen.eval n) ∧
      ∀ (ansPad posPad nw : List Bool),
        ansPad.length = M.queryCount.eval n - steps →
        posPad.length = (M.queryCount.eval n - steps) * w_A.eval (M.queryLen.eval n) →
        nw.length = w_A.eval (M.queryLen.eval n) →
        replaySpec M V_A w_A n xρ nw steps true (ansL ++ ansPad) (posL ++ posPad) s =
          (true, oracleLoopAux M A n xρ steps s) := by
  induction steps generalizing s with
  | zero => exact ⟨[], [], rfl, by simp, fun _ _ _ _ _ _ => rfl⟩
  | succ steps ih =>
    let qLen := M.queryLen.eval n
    let Q := M.queryCount.eval n
    let W := w_A.eval qLen
    let q := slicePad (M.queryProg.eval n (xρ ++ s)) 0 qLen
    have hqLen : q.length = qLen := slicePad_length ..
    let a := A q
    have hpw : ∃ pw : List Bool, pw.length = W ∧
        ∀ nw : List Bool, nw.length = W →
          (if a = true then V_A.acceptsAt qLen (q ++ pw) else !V_A.acceptsAt qLen (q ++ nw)) = true := by
      cases ha : a
      · refine ⟨List.replicate W false, by simp, fun nw hnw => ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
        cases hAcc : V_A.acceptsAt qLen (q ++ nw)
        · rfl
        · exfalso
          let w : BinVec (w_A.eval q.length) := fun i => nw.getD i.1 false
          have hwList : List.ofFn w = nw := by
            apply List.ext_getElem
            · simp [hnw, hqLen, W]
            · intro i h1 _
              have hi : i < nw.length := by simpa [hnw, hqLen, W] using h1
              simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          have hAq : A q = true := (hVA q).mpr ⟨w, by rw [hwList, hqLen]; exact hAcc⟩
          simp [a, hAq] at ha
      · obtain ⟨w, hw⟩ := (hVA q).mp ha
        refine ⟨List.ofFn w, by simp [hqLen, W], fun _ _ => ?_⟩
        simp only [↓reduceIte]; rw [← hqLen]; exact hw
    obtain ⟨pw, hpwLen, hpwOk⟩ := hpw
    let s' := slicePad (M.stepProg.eval n (xρ ++ s ++ [a])) 0 (M.stateLen.eval n)
    obtain ⟨ansT, posT, haT, hpT, hRec⟩ := ih (by omega) s'
    refine ⟨a :: ansT, pw ++ posT, by simp [haT],
      by simp [hpwLen, hpT, Nat.succ_mul, Nat.add_comm, W, qLen], fun ansPad posPad nw haP hpP hnw => ?_⟩
    simp only [replaySpec, oracleLoopAux, Bool.true_and, List.cons_append, List.getD_cons_zero]
    have hSlPos : slicePad (pw ++ posT ++ posPad) 0 W = pw := by
      rw [List.append_assoc, ← hpwLen, slicePad_append_left]
    rw [hSlPos, hpwOk nw hnw]
    have hSlAns : slicePad (a :: (ansT ++ ansPad)) 1 Q = ansT ++ (ansPad ++ [false]) := by
      have h1 : ([a] : List Bool).length = 1 := rfl
      have hre : a :: (ansT ++ ansPad) = [a] ++ (ansT ++ ansPad) := rfl
      rw [hre, ← h1, slicePad_append_shift_zero]
      have hQeq : Q = (ansT ++ ansPad).length + 1 := by simp [haT, haP, Q]; omega
      rw [hQeq, slicePad_zero_add, List.replicate_one, List.append_assoc]
    have hSlPos2 : slicePad (pw ++ posT ++ posPad) W (Q * W) =
        posT ++ (posPad ++ List.replicate W false) := by
      have hsh := slicePad_append_shift_zero pw (posT ++ posPad) (Q * W)
      rw [hpwLen] at hsh
      rw [List.append_assoc, hsh]
      have hQWeq : Q * W = (posT ++ posPad).length + W := by
        simp only [List.length_append, hpT, hpP]
        have hsum : steps + (Q - (steps + 1)) + 1 = Q := by omega
        calc Q * W = (steps + (Q - (steps + 1)) + 1) * W := by rw [hsum]
          _ = steps * W + (Q - (steps + 1)) * W + W := by ring
      rw [hQWeq, slicePad_zero_add, List.append_assoc]
    rw [hSlAns, hSlPos2]
    exact hRec (ansPad ++ [false]) (posPad ++ List.replicate W false) nw
      (by simp [haP]; omega)
      (by simp only [List.length_append, hpP, List.length_replicate]
          have hsub : Q - steps = (Q - (steps + 1)) + 1 := by omega
          rw [hsub, Nat.add_one_mul]) hnw

/-- **Structural Closure 3 (`ZPP^{NP} ⊆ Σ_2^P ∩ Π_2^P`):**
Every language in `InZPPNP` belongs to both `InSigmaP 2` and `InPiP 2` via exact zero-error
`NP`-oracle transcript replay (`∃ (ρ, ans, pos), ∀ neg, ...`) and complement closure. -/
theorem inZPPNP_subset_sigma2_and_pi2 {L : Lang} (hL : InZPPNP L) :
    InSigmaP 2 L ∧ InPiP 2 L := by
  have hSubSigma2 : ∀ {L' : Lang}, InZPPNP L' → InSigmaP 2 L' := by
    intro L' hL'
    rcases hL' with ⟨A, M, r, ⟨V_A, w_A, hVA⟩, hZero, hProb⟩
    let Q := M.queryCount
    let qLen := M.queryLen
    let S := M.stateLen
    let W := w_A.toPolyExpr.subst qLen
    let y1B : PolyBound := (PolyExpr.add r.toPolyExpr (.add Q (.mul Q W))).toPolyBound
    let y2B : PolyBound := W.toPolyBound
    let V : PolyProg := zppnpSigma2Verifier M r V_A w_A
    let ws2 : Fin 2 → PolyBound := fun i => match i with | ⟨0, _⟩ => y1B | ⟨1, _⟩ => y2B
    refine ⟨V, ws2, fun x => ?_⟩
    let n := x.length
    have hWVal : W.eval n = w_A.eval (qLen.eval n) := by
      simp [W, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr]
    have hy1Le : r.eval n + (Q.eval n + Q.eval n * W.eval n) ≤ y1B.eval n := by
      have h := (PolyExpr.add r.toPolyExpr (.add Q (.mul Q W))).eval_le_toPolyBound n
      simpa [y1B, PolyExpr.eval, PolyBound.eval_toPolyExpr] using h
    have hy2Le : W.eval n ≤ y2B.eval n := W.eval_le_toPolyBound n
    let stW : Nat := 1 + Q.eval n + Q.eval n * W.eval n + S.eval n
    -- Multi-step correspondence between `forRangeAux` and `replaySpec`:
    have hLoopCorr : ∀ (ρ : BinVec (r.eval n)) (y1Rest : List Bool) (y2 : BinVec (y2B.eval n))
        (steps i0 : Nat) (ok : Bool) (ansR posR s : List Bool),
        (List.ofFn ρ ++ y1Rest).length = y1B.eval n →
        ansR.length = Q.eval n → posR.length = Q.eval n * W.eval n → s.length = S.eval n →
        let outer := x ++ (List.ofFn ρ ++ y1Rest) ++ List.ofFn y2
        let res := forRangeAux ((zppnpReplayStep M r V_A w_A).eval n) outer 0 stW steps i0
          ([ok] ++ ansR ++ posR ++ s)
        let sp := replaySpec M V_A w_A n (x ++ List.ofFn ρ) (slicePad (List.ofFn y2) 0 (W.eval n))
          steps ok ansR posR s
        res.length = stW ∧
        slicePad res 0 1 = [sp.1] ∧
        slicePad res (1 + (Q.eval n + Q.eval n * W.eval n)) (S.eval n) = sp.2 := by
      intro ρ y1Rest y2 steps
      induction steps with
      | zero =>
        intro i0 ok ansR posR s _ haR hpR hs
        simp only [forRangeAux, replaySpec]
        refine ⟨by simp [stW, haR, hpR, hs]; omega, ?_, ?_⟩
        · simp [slicePad, List.range_one]
        · have h1 : ([ok] ++ ansR ++ posR).length = 1 + (Q.eval n + Q.eval n * W.eval n) := by
            simp [haR, hpR]; omega
          rw [← h1, ← hs, slicePad_append_right]
      | succ steps ih =>
        intro i0 ok ansR posR s hy1Len haR hpR hs
        simp only [forRangeAux]
        have hnt0 : natToBits 0 i0 = [] := rfl
        rw [hnt0]
        have hstep := zppnpReplayStep_eval M r V_A w_A x ρ y1Rest y2 ok ansR posR s
          hy1Len haR (by simpa [hWVal] using hpR) hs
        dsimp only at hstep
        rw [hstep]
        have hNextLen : ([ok && (if ansR.getD 0 false = true then
              V_A.acceptsAt (qLen.eval n) (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0
                (qLen.eval n) ++ slicePad posR 0 (w_A.eval (qLen.eval n)))
            else !V_A.acceptsAt (qLen.eval n) (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0
              (qLen.eval n) ++ slicePad (List.ofFn y2) 0 (w_A.eval (qLen.eval n))))] ++
            (slicePad ansR 1 (Q.eval n) ++ (slicePad posR (w_A.eval (qLen.eval n))
              (Q.eval n * w_A.eval (qLen.eval n)) ++
              slicePad (M.stepProg.eval n (x ++ List.ofFn ρ ++ s ++ [ansR.getD 0 false])) 0
                (S.eval n)))).length = stW := by
          simp [stW, hWVal]; omega
        have hNextPad := slicePad_self ([ok && (if ansR.getD 0 false = true then
              V_A.acceptsAt (qLen.eval n) (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0
                (qLen.eval n) ++ slicePad posR 0 (w_A.eval (qLen.eval n)))
            else !V_A.acceptsAt (qLen.eval n) (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0
              (qLen.eval n) ++ slicePad (List.ofFn y2) 0 (w_A.eval (qLen.eval n))))] ++
            (slicePad ansR 1 (Q.eval n) ++ (slicePad posR (w_A.eval (qLen.eval n))
              (Q.eval n * w_A.eval (qLen.eval n)) ++
              slicePad (M.stepProg.eval n (x ++ List.ofFn ρ ++ s ++ [ansR.getD 0 false])) 0
                (S.eval n))))
        rw [hNextLen] at hNextPad
        rw [hNextPad]
        have hre : ∀ (b : Bool) (l1 l2 l3 : List Bool),
            [b] ++ (l1 ++ (l2 ++ l3)) = [b] ++ l1 ++ l2 ++ l3 := by simp [List.append_assoc]
        rw [hre]
        have hposLen : (slicePad posR (w_A.eval (qLen.eval n)) (Q.eval n * w_A.eval (qLen.eval n))).length =
            Q.eval n * W.eval n := by rw [slicePad_length, hWVal]
        have hIH := ih (i0 + 1)
          (ok && (if ansR.getD 0 false = true then
              V_A.acceptsAt (qLen.eval n) (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0
                (qLen.eval n) ++ slicePad posR 0 (w_A.eval (qLen.eval n)))
            else !V_A.acceptsAt (qLen.eval n) (slicePad (M.queryProg.eval n (x ++ List.ofFn ρ ++ s)) 0
              (qLen.eval n) ++ slicePad (List.ofFn y2) 0 (w_A.eval (qLen.eval n)))))
          (slicePad ansR 1 (Q.eval n))
          (slicePad posR (w_A.eval (qLen.eval n)) (Q.eval n * w_A.eval (qLen.eval n)))
          (slicePad (M.stepProg.eval n (x ++ List.ofFn ρ ++ s ++ [ansR.getD 0 false])) 0 (S.eval n))
          hy1Len (slicePad_length ..) hposLen (slicePad_length ..)
        dsimp only [replaySpec]
        rw [hWVal] at hIH ⊢
        exact hIH
    -- Evaluating `V.acceptsAt n (x ++ List.ofFn y1 ++ List.ofFn y2)` reduces to `replaySpec`:
    have hVAccepts : ∀ (y1 : BinVec (y1B.eval n)) (y2 : BinVec (y2B.eval n)),
        let ρVec : BinVec (r.eval n) := fun i => y1 ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
        let ans0 := slicePad (List.ofFn y1) (r.eval n) (Q.eval n)
        let pos0 := slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n)
        let s0 := slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n)
        let sp := replaySpec M V_A w_A n (x ++ List.ofFn ρVec) (slicePad (List.ofFn y2) 0 (W.eval n))
          (Q.eval n) true ans0 pos0 s0
        V.acceptsAt n (x ++ List.ofFn y1 ++ List.ofFn y2) =
          (sp.1 && ((M.outProg.eval n (x ++ List.ofFn ρVec ++ sp.2)).getD 0 false &&
            (M.outProg.eval n (x ++ List.ofFn ρVec ++ sp.2)).getD 1 false)) := by
      intro y1 y2
      let ρVec : BinVec (r.eval n) := fun i => y1 ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
      let y1Rest : List Bool := (List.ofFn y1).drop (r.eval n)
      have hy1Split : List.ofFn y1 = List.ofFn ρVec ++ y1Rest := by
        have htake : (List.ofFn y1).take (r.eval n) = List.ofFn ρVec := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 _; simp [ρVec]
        rw [← htake, List.take_append_drop]
      have hy1RestLen : (List.ofFn ρVec ++ y1Rest).length = y1B.eval n := by
        rw [← hy1Split]; simp
      let outer := x ++ List.ofFn y1 ++ List.ofFn y2
      have hXρ : slicePad outer 0 (n + r.eval n) = x ++ List.ofFn ρVec := by
        have hre : outer = (x ++ List.ofFn ρVec) ++ (y1Rest ++ List.ofFn y2) := by
          simp [outer, hy1Split, List.append_assoc]
        have hl : (x ++ List.ofFn ρVec).length = n + r.eval n := by simp [n]
        rw [hre, ← hl, slicePad_append_left]
      have hAns0 : slicePad outer (n + r.eval n) (Q.eval n) =
          slicePad (List.ofFn y1) (r.eval n) (Q.eval n) := by
        have hre : outer = x ++ (List.ofFn y1 ++ List.ofFn y2) := by simp [outer, List.append_assoc]
        have hsh : slicePad (x ++ (List.ofFn y1 ++ List.ofFn y2)) (n + r.eval n) (Q.eval n) =
            slicePad (List.ofFn y1 ++ List.ofFn y2) (r.eval n) (Q.eval n) :=
          slicePad_append_shift x (List.ofFn y1 ++ List.ofFn y2) (r.eval n) (Q.eval n)
        rw [hre, hsh]
        apply List.ext_getElem
        · simp
        · intro i h1 _
          have hi : i < Q.eval n := by simpa using h1
          have hlt : r.eval n + i < (List.ofFn y1).length := by simp; omega
          simp [slicePad, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hPos0 : slicePad outer (n + (r.eval n + Q.eval n)) (Q.eval n * W.eval n) =
          slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n) := by
        have hre : outer = x ++ (List.ofFn y1 ++ List.ofFn y2) := by simp [outer, List.append_assoc]
        have hsh : slicePad (x ++ (List.ofFn y1 ++ List.ofFn y2)) (n + (r.eval n + Q.eval n))
            (Q.eval n * W.eval n) =
            slicePad (List.ofFn y1 ++ List.ofFn y2) (r.eval n + Q.eval n) (Q.eval n * W.eval n) :=
          slicePad_append_shift x (List.ofFn y1 ++ List.ofFn y2) (r.eval n + Q.eval n) (Q.eval n * W.eval n)
        rw [hre, hsh]
        apply List.ext_getElem
        · simp
        · intro i h1 _
          have hi : i < Q.eval n * W.eval n := by simpa using h1
          have hlt : r.eval n + Q.eval n + i < (List.ofFn y1).length := by simp; omega
          simp [slicePad, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      simp only [PolyProg.acceptsAt, V, zppnpSigma2Verifier, PolyProg.eval, PolyExpr.eval,
        PolyBound.eval_toPolyExpr]
      change (binOpPad (· && ·) _ _).headD false = _
      rw [hXρ, hAns0, hPos0]
      have hInitLen : ([true] ++ (slicePad (List.ofFn y1) (r.eval n) (Q.eval n) ++
          (slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n) ++
            slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n)))).length = stW := by
        simp [stW]; omega
      rw [hInitLen]
      have hreInit : [true] ++ (slicePad (List.ofFn y1) (r.eval n) (Q.eval n) ++
          (slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n) ++
            slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n))) =
          [true] ++ slicePad (List.ofFn y1) (r.eval n) (Q.eval n) ++
            slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n) ++
            slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n) := by
        simp [List.append_assoc]
      rw [hreInit]
      obtain ⟨_, hOkF, hSF⟩ := hLoopCorr ρVec y1Rest y2 (Q.eval n) 0 true
        (slicePad (List.ofFn y1) (r.eval n) (Q.eval n))
        (slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n))
        (slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n))
        hy1RestLen (slicePad_length ..) (slicePad_length ..) (slicePad_length ..)
      have hOutLoop : forRangeAux ((zppnpReplayStep M r V_A w_A).eval n)
          (x ++ List.ofFn y1 ++ List.ofFn y2) 0 stW (Q.eval n) 0
          ([true] ++ slicePad (List.ofFn y1) (r.eval n) (Q.eval n) ++
            slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n) ++
            slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n)) =
          forRangeAux ((zppnpReplayStep M r V_A w_A).eval n)
          (x ++ (List.ofFn ρVec ++ y1Rest) ++ List.ofFn y2) 0 stW (Q.eval n) 0
          ([true] ++ slicePad (List.ofFn y1) (r.eval n) (Q.eval n) ++
            slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n) ++
            slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n)) := by
        rw [hy1Split]
      rw [hOutLoop]
      set loopRes := forRangeAux ((zppnpReplayStep M r V_A w_A).eval n)
        (x ++ (List.ofFn ρVec ++ y1Rest) ++ List.ofFn y2) 0 stW (Q.eval n) 0
        ([true] ++ slicePad (List.ofFn y1) (r.eval n) (Q.eval n) ++
          slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n) ++
          slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n))
      have hXρLen : (x ++ List.ofFn ρVec).length = n + r.eval n := by simp [n]
      have hF1 : slicePad (x ++ List.ofFn ρVec ++ loopRes) (n + r.eval n) 1 = slicePad loopRes 0 1 := by
        rw [← hXρLen, slicePad_append_shift_zero]
      have hF2 : slicePad (x ++ List.ofFn ρVec ++ loopRes) 0 (n + r.eval n) = x ++ List.ofFn ρVec := by
        rw [← hXρLen, slicePad_append_left]
      have hF3 : slicePad (x ++ List.ofFn ρVec ++ loopRes)
          (n + r.eval n + (1 + (Q.eval n + Q.eval n * W.eval n))) (S.eval n) =
          slicePad loopRes (1 + (Q.eval n + Q.eval n * W.eval n)) (S.eval n) := by
        rw [← hXρLen, slicePad_append_shift]
      rw [hF1, hF2, hF3, hOkF, hSF]
      have hBin1 : ∀ (a b : Bool) (bs : List Bool),
          (binOpPad (· && ·) [a] (binOpPad (· && ·) (slicePad bs 0 1) (slicePad bs 1 1))).headD false =
            (a && (bs.getD 0 false && bs.getD 1 false)) := fun a b bs => by
        simp [binOpPad, slicePad, List.range_one]
      exact hBin1 _ false _
    -- Now prove the `Σ_2^P` equivalence:
    change L' x = true ↔
      ∃ y1 : BinVec (y1B.eval n), ∀ y2 : BinVec (y2B.eval n),
        V.acceptsAt n (x ++ List.ofFn y1 ++ List.ofFn y2) = true
    constructor
    · intro hLx
      have hCardPos : 0 < (Finset.univ.filter fun ρ : BinVec (r.eval n) =>
          (M.evalOpt A x (List.ofFn ρ)).isSome).card := by
        have hP : 2 ^ (r.eval n) ≤ 2 * (Finset.univ.filter fun ρ : BinVec (r.eval n) =>
            (M.evalOpt A x (List.ofFn ρ)).isSome).card := hProb x
        have hPowPos : 1 ≤ 2 ^ (r.eval n) := Nat.one_le_pow (r.eval n) 2 (by omega)
        omega
      obtain ⟨ρ, hρMem⟩ := Finset.card_pos.mp hCardPos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hρMem
      obtain ⟨b, hb⟩ := hρMem
      have hbTrue : b = true := (hZero x ρ b hb).mpr hLx
      subst hbTrue
      have hOutBits : (M.eval A n (x ++ List.ofFn ρ)).getD 0 false = true ∧
          (M.eval A n (x ++ List.ofFn ρ)).getD 1 false = true := by
        unfold OracleProg.evalOpt decodeOptBool at hb
        split_ifs at hb with h0
        · exact ⟨h0, by simpa using hb⟩
      let s0 := slicePad (M.initProg.eval n (x ++ List.ofFn ρ)) 0 (S.eval n)
      obtain ⟨ansL, posL, haL, hpL, hComp⟩ := replaySpec_complete A M V_A w_A hVA n
        (x ++ List.ofFn ρ) (Q.eval n) (le_refl _) s0
      let packed : List Bool := List.ofFn ρ ++ ansL ++ posL ++
        List.replicate (y1B.eval n - (r.eval n + Q.eval n + Q.eval n * W.eval n)) false
      have hPackLen : packed.length = y1B.eval n := by
        simp only [packed, List.length_append, List.length_ofFn, haL, hpL, List.length_replicate]
        dsimp only [Q, qLen] at hy1Le hWVal ⊢
        rw [← hWVal]
        omega
      let y1 : BinVec (y1B.eval n) := fun i => packed.getD i.1 false
      have hy1List : List.ofFn y1 = packed := by
        apply List.ext_getElem
        · simp [hPackLen]
        · intro i h1 _
          have hi : i < packed.length := by simpa [hPackLen] using h1
          simp [y1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      refine ⟨y1, fun y2 => ?_⟩
      rw [hVAccepts y1 y2]
      have hρEq : (fun i : Fin (r.eval n) => y1 ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) = ρ := by
        funext i
        have hi : i.1 < (List.ofFn ρ).length := by simp
        simp only [y1, packed, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi, List.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some]
      have hAnsEq : slicePad (List.ofFn y1) (r.eval n) (Q.eval n) = ansL := by
        rw [hy1List]
        have hre : packed = List.ofFn ρ ++ (ansL ++ (posL ++
            List.replicate (y1B.eval n - (r.eval n + Q.eval n + Q.eval n * W.eval n)) false)) := by
          simp [packed, List.append_assoc]
        have hsh := slicePad_append_shift_zero (List.ofFn ρ) (ansL ++ (posL ++
            List.replicate (y1B.eval n - (r.eval n + Q.eval n + Q.eval n * W.eval n)) false)) (Q.eval n)
        simp only [List.length_ofFn] at hsh
        rw [hre, hsh, ← haL, slicePad_append_left]
      have hPosEq : slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n) = posL := by
        rw [hy1List]
        have hre : packed = (List.ofFn ρ ++ ansL) ++ (posL ++
            List.replicate (y1B.eval n - (r.eval n + Q.eval n + Q.eval n * W.eval n)) false) := by
          simp [packed, List.append_assoc]
        have hsh := slicePad_append_shift_zero (List.ofFn ρ ++ ansL) (posL ++
            List.replicate (y1B.eval n - (r.eval n + Q.eval n + Q.eval n * W.eval n)) false)
            (Q.eval n * W.eval n)
        simp only [List.length_append, List.length_ofFn, haL] at hsh
        rw [hre, hsh]
        have hpL' : posL.length = Q.eval n * W.eval n := by simpa [hWVal, qLen] using hpL
        rw [← hpL', slicePad_append_left]
      simp only [hρEq, hAnsEq, hPosEq]
      have hSpec := hComp [] [] (slicePad (List.ofFn y2) 0 (W.eval n))
        (by simp [Q]) (by simp [Q]) (by simp [hWVal, qLen])
      simp only [List.append_nil] at hSpec
      rw [hSpec]
      have ⟨h0, h1⟩ := hOutBits
      unfold OracleProg.eval at h0 h1
      change (true && ((M.outProg.eval n (x ++ List.ofFn ρ ++ oracleLoopAux M A n
        (x ++ List.ofFn ρ) (Q.eval n) s0)).getD 0 false &&
        (M.outProg.eval n (x ++ List.ofFn ρ ++ oracleLoopAux M A n
          (x ++ List.ofFn ρ) (Q.eval n) s0)).getD 1 false)) = true
      rw [h0, h1]; rfl
    · rintro ⟨y1, hy1⟩
      let ρVec : BinVec (r.eval n) := fun i => y1 ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
      let ans0 := slicePad (List.ofFn y1) (r.eval n) (Q.eval n)
      let pos0 := slicePad (List.ofFn y1) (r.eval n + Q.eval n) (Q.eval n * W.eval n)
      let s0 := slicePad (M.initProg.eval n (x ++ List.ofFn ρVec)) 0 (S.eval n)
      have hallSpec : ∀ nw : List Bool, nw.length = w_A.eval (qLen.eval n) →
          (replaySpec M V_A w_A n (x ++ List.ofFn ρVec) nw (Q.eval n) true ans0 pos0 s0).1 = true := by
        intro nw hnw
        let y2 : BinVec (y2B.eval n) := fun i => nw.getD i.1 false
        have hnwSl : slicePad (List.ofFn y2) 0 (W.eval n) = nw := by
          apply List.ext_getElem
          · simp [hWVal, hnw]
          · intro i h1 _
            have hi : i < W.eval n := by simpa using h1
            have hi2 : i < y2B.eval n := lt_of_lt_of_le hi hy2Le
            have hinw : i < nw.length := by omega
            simp [slicePad, y2, List.getD_eq_getElem?_getD, hi2, List.getElem?_eq_getElem hinw]
        have hAcc := hy1 y2
        rw [hVAccepts y1 y2, hnwSl] at hAcc
        simp only [Bool.and_eq_true] at hAcc
        exact hAcc.1
      obtain ⟨_, hSFinal⟩ := replaySpec_sound A M V_A w_A hVA n (x ++ List.ofFn ρVec)
        (Q.eval n) true ans0 pos0 s0 hallSpec
      let y2Zero : BinVec (y2B.eval n) := fun _ => false
      have hAcc0 := hy1 y2Zero
      rw [hVAccepts y1 y2Zero] at hAcc0
      have hSF := hSFinal (slicePad (List.ofFn y2Zero) 0 (W.eval n)) (by simp [hWVal, qLen])
      rw [hSF] at hAcc0
      simp only [Bool.and_eq_true] at hAcc0
      have hOpt : M.evalOpt A x (List.ofFn ρVec) = some true := by
        unfold OracleProg.evalOpt decodeOptBool OracleProg.eval
        change (if (M.outProg.eval n (x ++ List.ofFn ρVec ++ oracleLoopAux M A n
          (x ++ List.ofFn ρVec) (Q.eval n) s0)).getD 0 false = true then _ else _) = some true
        rw [hAcc0.2.1, hAcc0.2.2]; rfl
      exact (hZero x ρVec true hOpt).mp rfl
  refine ⟨hSubSigma2 hL, ?_⟩
  rw [inPiP_iff_inSigmaP_compl]
  exact hSubSigma2 (inZPPNP_compl hL)

/-- `PolyBound.eval` is monotone in its input size argument. -/
theorem PolyBound.eval_mono (p : PolyBound) {m N : Nat} (h : m ≤ N) :
    p.eval m ≤ p.eval N :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

/-- `evalAltQuant` with constant-`false` verifier is always `False` (every `BinVec` is nonempty). -/
private theorem evalAltQuant_false (n : Nat) :
    ∀ (k : Nat) (ex : Bool) (ws : Fin k → PolyBound) (acc : List Bool),
      ¬ evalAltQuant n k ex ws (fun _ => false) acc
  | 0, ex, _, _ => by cases ex <;> simp [evalAltQuant]
  | k + 1, true, ws, acc => by
    simp only [evalAltQuant, not_exists]
    intro y; exact evalAltQuant_false n k false (fun i => ws i.succ) (acc ++ List.ofFn y)
  | k + 1, false, ws, acc => by
    simp only [evalAltQuant, not_forall]
    exact ⟨fun _ => false, evalAltQuant_false n k true (fun i => ws i.succ) _⟩

/-- Prefix-truncation invariance for `evalAltQuant` when `unpackSplitBlocks` projects wider
quantifier blocks `(ws i).eval N` onto narrower blocks `(ws i).eval m` (`m ≤ N`). -/
private theorem evalAltQuant_unpackSplit (m N : Nat) (hmN : m ≤ N) (V : List Bool → Bool) :
    ∀ (k : Nat) (ex : Bool) (ws : Fin k → PolyBound) (accN accM : List Bool),
      (evalAltQuant N k ex ws
        (fun full => V (accM ++ unpackSplitBlocks m N (List.ofFn ws) accN.length full))
        accN ↔
       evalAltQuant m k ex ws V accM) := by
  intro k
  induction k with
  | zero =>
    intro ex ws accN accM
    cases ex <;> simp [evalAltQuant, unpackSplitBlocks]
  | succ k ih =>
    intro ex ws accN accM
    have hle : (ws 0).eval m ≤ (ws 0).eval N := PolyBound.eval_mono (ws 0) hmN
    let trunc : BinVec ((ws 0).eval N) → BinVec ((ws 0).eval m) :=
      fun y j => y ⟨j.1, lt_of_lt_of_le j.2 hle⟩
    have hSurj : ∀ yM : BinVec ((ws 0).eval m), ∃ yN : BinVec ((ws 0).eval N), trunc yN = yM := by
      intro yM
      refine ⟨fun j => if h : j.1 < (ws 0).eval m then yM ⟨j.1, h⟩ else false, ?_⟩
      funext j; simp [trunc, j.2]
    have hStep : ∀ yN : BinVec ((ws 0).eval N),
        evalAltQuant N k (!ex) (fun i => ws i.succ)
          (fun full => V (accM ++ unpackSplitBlocks m N (List.ofFn ws) accN.length full))
          (accN ++ List.ofFn yN) ↔
        evalAltQuant m k (!ex) (fun i => ws i.succ) V (accM ++ List.ofFn (trunc yN)) := by
      intro yN
      have hEvalCongr : ∀ (k' : Nat) (ex' : Bool) (ws' : Fin k' → PolyBound)
          (f g : List Bool → Bool) (pref : List Bool),
          (∀ rest : List Bool, f (pref ++ rest) = g (pref ++ rest)) →
          (evalAltQuant N k' ex' ws' f pref ↔ evalAltQuant N k' ex' ws' g pref) := by
        intro k'
        induction k' with
        | zero =>
          intro ex' _ f g pref hfg
          have h0 := hfg []; simp only [List.append_nil] at h0
          cases ex' <;> simp [evalAltQuant, h0]
        | succ k' ih' =>
          intro ex' ws' f g pref hfg
          cases ex'
          · simp only [evalAltQuant]
            exact forall_congr' fun y => ih' true (fun i => ws' i.succ) f g (pref ++ List.ofFn y)
              fun rest => by simpa [List.append_assoc] using hfg (List.ofFn y ++ rest)
          · simp only [evalAltQuant]
            exact exists_congr fun y => ih' false (fun i => ws' i.succ) f g (pref ++ List.ofFn y)
              fun rest => by simpa [List.append_assoc] using hfg (List.ofFn y ++ rest)
      rw [hEvalCongr k (!ex) (fun i => ws i.succ)
        (fun full => V (accM ++ unpackSplitBlocks m N (List.ofFn ws) accN.length full))
        (fun full => V ((accM ++ List.ofFn (trunc yN)) ++
          unpackSplitBlocks m N (List.ofFn fun i => ws i.succ) (accN ++ List.ofFn yN).length full))
        (accN ++ List.ofFn yN)]
      · exact ih (!ex) (fun i => ws i.succ) (accN ++ List.ofFn yN) (accM ++ List.ofFn (trunc yN))
      · intro rest
        have hList : List.ofFn ws = ws 0 :: List.ofFn (fun i => ws i.succ) := List.ofFn_succ
        rw [hList]
        simp only [unpackSplitBlocks, List.length_append, List.length_ofFn, List.append_assoc]
        have hsl : slicePad (accN ++ (List.ofFn yN ++ rest)) accN.length ((ws 0).eval m) =
            List.ofFn (trunc yN) := by
          rw [slicePad_append_shift_zero, slicePad_append_prefix _ _ (by simp [hle])]
          apply List.ext_getElem
          · simp
          · intro i h1 _
            have hi : i < (ws 0).eval m := by simpa using h1
            have hiN : i < (ws 0).eval N := lt_of_lt_of_le hi hle
            simp [slicePad, trunc, List.getD_eq_getElem?_getD, hiN]
        rw [hsl]
    cases ex
    · simp only [evalAltQuant]
      constructor
      · intro hAll yM; obtain ⟨yN, rfl⟩ := hSurj yM; exact (hStep yN).mp (hAll yN)
      · intro hAll yN; exact (hStep yN).mpr (hAll (trunc yN))
    · simp only [evalAltQuant]
      constructor
      · rintro ⟨yN, hY⟩; exact ⟨trunc yN, (hStep yN).mp hY⟩
      · rintro ⟨yM, hY⟩; obtain ⟨yN, rfl⟩ := hSurj yM; exact ⟨yN, (hStep yN).mpr hY⟩

/-- **Inductive Polynomial Hierarchy Collapse (`Σ_2^P ⊆ ZPP^{NP} ⇒ PH = ZPP^{NP}`):**
If `Σ_2^P ⊆ ZPP^{NP}`, then `PH = ZPP^{NP}` and every level `Σ_k^P = Π_k^P = ZPP^{NP}` for `k ≥ 2`. -/
theorem ph_collapse_from_sigma2_in_zppnp
    (hSig2 : ∀ L : Lang, InSigmaP 2 L → InZPPNP L) :
    (∀ L : Lang, InPH L ↔ InZPPNP L) ∧
    (∀ k : Nat, 2 ≤ k → ∀ L : Lang, (InSigmaP k L ↔ InZPPNP L) ∧ (InPiP k L ↔ InZPPNP L)) := by
  have hPi2ToSig2 : ∀ L : Lang, InPiP 2 L → InSigmaP 2 L := by
    intro L hPi2
    rw [inPiP_iff_inSigmaP_compl] at hPi2
    have hZ : InZPPNP L := by
      have hZc := inZPPNP_compl (hSig2 _ hPi2)
      rwa [compLang_compLang] at hZc
    exact (inZPPNP_subset_sigma2_and_pi2 hZ).1
  have hAllToSig2 : ∀ k : Nat, ∀ L : Lang, InSigmaP k L → InSigmaP 2 L := by
    intro k
    induction k with
    | zero => intro L h; exact inSigmaP_mono (by omega : 0 ≤ 2) h
    | succ k ih =>
      intro L hLk
      by_cases hk : k < 2
      · exact inSigmaP_mono (by omega : k + 1 ≤ 2) hLk
      · -- `k ≥ 2`: peel off the outermost `∃ y₀`, apply IH to the inner `Π_k^P` language,
        -- convert `Π_k^P → Σ_2^P`, and merge the two adjacent `∃` quantifiers into one `∃`.
        rcases hLk with ⟨V, ws, hV⟩
        let w0 : PolyBound := ws 0
        let wsTail : Fin k → PolyBound := fun i => ws i.succ
        let L_inner : Lang := fun z =>
          match findSplit w0 z.length with
          | some m =>
            @decide (evalAltQuant m k false wsTail (fun acc => V.acceptsAt m acc) z) (Classical.dec _)
          | none => false
        have hInnerPiK : InPiP k L_inner := by
          let V_in : PolyProg := .onSplit w0 (List.ofFn wsTail) V
          refine ⟨V_in, wsTail, fun z => ?_⟩
          cases hsp : findSplit w0 z.length with
          | none =>
            simp only [L_inner, hsp, Bool.false_eq_true, false_iff]
            have hFalse : (fun acc => V_in.acceptsAt z.length acc) = (fun _ => false) := by
              funext acc; simp [V_in, PolyProg.acceptsAt, PolyProg.eval, hsp]
            rw [hFalse]; exact evalAltQuant_false z.length k false wsTail z
          | some m =>
            simp only [L_inner, hsp, decide_eq_true_eq]
            have hmN : m ≤ z.length := findSplit_le hsp
            have hCongr : ∀ (k' : Nat) (ex' : Bool) (ws' : Fin k' → PolyBound)
                (f g : List Bool → Bool) (pref : List Bool),
                (∀ rest : List Bool, f (pref ++ rest) = g (pref ++ rest)) →
                (evalAltQuant z.length k' ex' ws' f pref ↔ evalAltQuant z.length k' ex' ws' g pref) := by
              intro k'
              induction k' with
              | zero =>
                intro ex' _ f g pref hfg
                have h0 := hfg []; simp only [List.append_nil] at h0
                cases ex' <;> simp [evalAltQuant, h0]
              | succ k' ih' =>
                intro ex' ws' f g pref hfg
                cases ex'
                · simp only [evalAltQuant]
                  exact forall_congr' fun y => ih' true (fun i => ws' i.succ) f g (pref ++ List.ofFn y)
                    fun rest => by simpa [List.append_assoc] using hfg (List.ofFn y ++ rest)
                · simp only [evalAltQuant]
                  exact exists_congr fun y => ih' false (fun i => ws' i.succ) f g (pref ++ List.ofFn y)
                    fun rest => by simpa [List.append_assoc] using hfg (List.ofFn y ++ rest)
            rw [hCongr k false wsTail (fun acc => V_in.acceptsAt z.length acc)
              (fun full => V.acceptsAt m (z ++ unpackSplitBlocks m z.length (List.ofFn wsTail) z.length full)) z]
            · exact (evalAltQuant_unpackSplit m z.length hmN (fun acc => V.acceptsAt m acc)
                k false wsTail z z).symm
            · intro rest
              simp only [V_in, PolyProg.acceptsAt, PolyProg.eval, hsp, List.headD_cons]
              rw [slicePad_append_left]
        have hInnerSig2 : InSigmaP 2 L_inner := by
          rw [inPiP_iff_inSigmaP_compl] at hInnerPiK
          have hCompSig2 : InSigmaP 2 (compLang L_inner) := ih _ hInnerPiK
          exact hPi2ToSig2 L_inner ((inPiP_iff_inSigmaP_compl 2 L_inner).mpr hCompSig2)
        rcases hInnerSig2 with ⟨W, bws, hW⟩
        let b1 : PolyBound := bws 0
        let b2 : PolyBound := bws 1
        let sExpr : PolyExpr := .add .varN w0.toPolyExpr
        let b1' : PolyBound := (PolyExpr.add w0.toPolyExpr (b1.toPolyExpr.subst sExpr)).toPolyBound
        let b2' : PolyBound := (b2.toPolyExpr.subst sExpr).toPolyBound
        let zSlice : PolyProg := .slice (.const 0) sExpr
        let u1Slice : PolyProg := .slice sExpr (b1.toPolyExpr.subst sExpr)
        let u2Slice : PolyProg := .slice (.add .varN b1'.toPolyExpr) (b2.toPolyExpr.subst sExpr)
        let V' : PolyProg := .comp (.concat zSlice (.concat u1Slice u2Slice)) (.rescale sExpr W)
        let ws2 : Fin 2 → PolyBound := fun i => match i with | ⟨0, _⟩ => b1' | ⟨1, _⟩ => b2'
        refine ⟨V', ws2, fun x => ?_⟩
        let n := x.length
        let N := n + w0.eval n
        have hxl : x.length = n := rfl
        have hb1Le : w0.eval n + b1.eval N ≤ b1'.eval n := by
          have h := (PolyExpr.add w0.toPolyExpr (b1.toPolyExpr.subst sExpr)).eval_le_toPolyBound n
          simpa [b1', sExpr, N, PolyExpr.eval, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr] using h
        have hb2Le : b2.eval N ≤ b2'.eval n := by
          have h := (b2.toPolyExpr.subst sExpr).eval_le_toPolyBound n
          simpa [b2', sExpr, N, PolyExpr.eval, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr] using h
        have hV'Eval : ∀ (y1 : BinVec (b1'.eval n)) (y2 : BinVec (b2'.eval n)),
            let y0 : BinVec (w0.eval n) := fun i => y1 ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
            let u1 : BinVec (b1.eval N) := fun i => y1 ⟨w0.eval n + i.1, lt_of_lt_of_le (by omega) hb1Le⟩
            let u2 : BinVec (b2.eval N) := fun i => y2 ⟨i.1, lt_of_lt_of_le i.2 hb2Le⟩
            V'.acceptsAt n (x ++ List.ofFn y1 ++ List.ofFn y2) =
              W.acceptsAt N ((x ++ List.ofFn y0) ++ List.ofFn u1 ++ List.ofFn u2) := by
          intro y1 y2
          let y0 : BinVec (w0.eval n) := fun i => y1 ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
          let u1 : BinVec (b1.eval N) := fun i => y1 ⟨w0.eval n + i.1, lt_of_lt_of_le (by omega) hb1Le⟩
          let u2 : BinVec (b2.eval N) := fun i => y2 ⟨i.1, lt_of_lt_of_le i.2 hb2Le⟩
          simp only [V', PolyProg.acceptsAt, PolyProg.eval, PolyExpr.eval, PolyExpr.eval_subst,
            PolyBound.eval_toPolyExpr, sExpr, zSlice, u1Slice, u2Slice]
          have hZ : slicePad (x ++ List.ofFn y1 ++ List.ofFn y2) 0 N = x ++ List.ofFn y0 := by
            apply List.ext_getElem
            · simp [N, hxl]
            · intro i h1 _
              have hi : i < N := by simpa using h1
              simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add,
                List.getD_eq_getElem?_getD]
              have hlt : i < (x ++ List.ofFn y1).length := by
                simp only [List.length_append, List.length_ofFn, hxl]; dsimp only [N] at hi; omega
              rw [List.getElem?_append_left hlt]
              by_cases hix : i < x.length
              · rw [List.getElem?_append_left hix, List.getElem?_eq_getElem hix, Option.getD_some,
                  List.getElem_append_left hix]
              · have hge : x.length ≤ i := Nat.le_of_not_lt hix
                rw [List.getElem?_append_right hge, List.getElem_append_right hge]
                have hi1 : i - x.length < w0.eval n := by dsimp only [N] at hi; omega
                have hi1' : i - x.length < (List.ofFn y1).length := by
                  rw [List.length_ofFn]; exact lt_of_lt_of_le hi1 (by omega)
                rw [List.getElem?_eq_getElem hi1', Option.getD_some]
                simp [y0]
          have hU1 : slicePad (x ++ List.ofFn y1 ++ List.ofFn y2) N (b1.eval N) = List.ofFn u1 := by
            apply List.ext_getElem
            · simp
            · intro i h1 _
              have hi : i < b1.eval N := by simpa using h1
              have hlt : N + i < (x ++ List.ofFn y1).length := by
                simp only [List.length_append, List.length_ofFn, hxl]; dsimp only [N]; omega
              simp only [slicePad, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left hlt, List.getElem?_append_right (by dsimp only [N]; omega)]
              have hidx : N + i - x.length = w0.eval n + i := by dsimp only [N]; omega
              have hi1 : w0.eval n + i < (List.ofFn y1).length := by rw [List.length_ofFn]; omega
              rw [hidx, List.getElem?_eq_getElem hi1, Option.getD_some]
              simp [u1]
          have hU2 : slicePad (x ++ List.ofFn y1 ++ List.ofFn y2) (n + b1'.eval n) (b2.eval N) =
              List.ofFn u2 := by
            have hl : (x ++ List.ofFn y1).length = n + b1'.eval n := by simp [hxl]
            rw [← hl, slicePad_append_shift_zero]
            apply List.ext_getElem
            · simp
            · intro i h1 _
              have hi : i < b2.eval N := by simpa using h1
              have hi2 : i < b2'.eval n := lt_of_lt_of_le hi hb2Le
              simp [slicePad, u2, List.getD_eq_getElem?_getD, hi2]
          change (W.eval N (slicePad (x ++ List.ofFn y1 ++ List.ofFn y2) 0 N ++
            (slicePad (x ++ List.ofFn y1 ++ List.ofFn y2) N (b1.eval N) ++
              slicePad (x ++ List.ofFn y1 ++ List.ofFn y2) (n + b1'.eval n) (b2.eval N)))).headD false = _
          rw [hZ, hU1, hU2]; simp only [List.append_assoc]; rfl
        change L x = true ↔
          ∃ y1 : BinVec (b1'.eval n), ∀ y2 : BinVec (b2'.eval n),
            V'.acceptsAt n (x ++ List.ofFn y1 ++ List.ofFn y2) = true
        rw [hV x]
        simp only [evalAltQuant]
        have hLink : ∀ y0 : BinVec (w0.eval n),
            evalAltQuant n k false wsTail (fun acc => V.acceptsAt n acc) (x ++ List.ofFn y0) ↔
            ∃ u1 : BinVec (b1.eval N), ∀ u2 : BinVec (b2.eval N),
              W.acceptsAt N ((x ++ List.ofFn y0) ++ List.ofFn u1 ++ List.ofFn u2) = true := by
          intro y0
          have hLenZ : (x ++ List.ofFn y0).length = N := by simp [hxl, N]
          have hIn : L_inner (x ++ List.ofFn y0) = true ↔
              evalAltQuant n k false wsTail (fun acc => V.acceptsAt n acc) (x ++ List.ofFn y0) := by
            unfold L_inner; rw [hLenZ]; simp [N]
          rw [← hIn]
          have hWz := hW (x ++ List.ofFn y0)
          generalize hN' : (x ++ List.ofFn y0).length = N' at hWz hLenZ
          subst hLenZ
          simpa [evalAltQuant, b1, b2] using hWz
        constructor
        · rintro ⟨y0, hy0⟩
          obtain ⟨u1, hu1⟩ := (hLink y0).mp hy0
          let packed : List Bool := List.ofFn y0 ++ List.ofFn u1 ++
            List.replicate (b1'.eval n - (w0.eval n + b1.eval N)) false
          let y1 : BinVec (b1'.eval n) := fun i => packed.getD i.1 false
          have hy0Eq : (fun i : Fin (w0.eval n) => y1 ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) = y0 := by
            funext i
            have hi : i.1 < (List.ofFn y0).length := by simp [w0, n]
            simp only [y1, packed, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some,
              List.getElem_ofFn]
            rfl
          have hu1Eq : (fun i : Fin (b1.eval N) => y1 ⟨w0.eval n + i.1, lt_of_lt_of_le (by omega) hb1Le⟩) = u1 := by
            funext i
            have h0len : (List.ofFn y0).length = w0.eval n := by simp [w0, n]
            have hi : w0.eval n + i.1 < (List.ofFn y0 ++ List.ofFn u1).length := by
              simp only [List.length_append, h0len, List.length_ofFn]; omega
            simp only [y1, packed, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
            have hge : (List.ofFn y0).length ≤ w0.eval n + i.1 := by rw [h0len]; omega
            rw [List.getElem?_append_right hge]
            have hsub : w0.eval n + i.1 - (List.ofFn y0).length = i.1 := by rw [h0len]; omega
            rw [hsub, List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
          refine ⟨y1, fun y2 => ?_⟩
          rw [hV'Eval y1 y2]
          simp only [hy0Eq, hu1Eq]
          exact hu1 _
        · rintro ⟨y1, hy1⟩
          let y0 : BinVec (w0.eval n) := fun i => y1 ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
          let u1 : BinVec (b1.eval N) := fun i => y1 ⟨w0.eval n + i.1, lt_of_lt_of_le (by omega) hb1Le⟩
          refine ⟨y0, (hLink y0).mpr ⟨u1, fun u2 => ?_⟩⟩
          let y2 : BinVec (b2'.eval n) := fun i => if h : i.1 < b2.eval N then u2 ⟨i.1, h⟩ else false
          have hu2Eq : (fun i : Fin (b2.eval N) => y2 ⟨i.1, lt_of_lt_of_le i.2 hb2Le⟩) = u2 := by
            funext i; simp [y2, i.2]
          have hAcc := hy1 y2
          rw [hV'Eval y1 y2] at hAcc
          simpa [y0, u1, hu2Eq] using hAcc
  have hSig2IffZ : ∀ L : Lang, InSigmaP 2 L ↔ InZPPNP L := fun L =>
    ⟨hSig2 L, fun h => (inZPPNP_subset_sigma2_and_pi2 h).1⟩
  refine ⟨fun L => ⟨fun ⟨k, hk⟩ => (hSig2IffZ L).mp (hAllToSig2 k L hk),
    fun hZ => ⟨2, (hSig2IffZ L).mpr hZ⟩⟩, fun k hk L => ?_⟩
  have hSigK : ∀ L' : Lang, InSigmaP k L' ↔ InZPPNP L' := fun L' =>
    ⟨fun h => (hSig2IffZ L').mp (hAllToSig2 k L' h),
     fun h => inSigmaP_mono hk ((hSig2IffZ L').mpr h)⟩
  have hPiK : InPiP k L ↔ InZPPNP L := by
    rw [inPiP_iff_inSigmaP_compl, hSigK (compLang L)]
    exact ⟨fun h => by simpa [compLang_compLang] using inZPPNP_compl h, inZPPNP_compl⟩
  exact ⟨hSigK L, hPiK⟩

/-! ## Section 5: Pure-`ℕ` `GF(2)` Pairwise-Independent Hash Sampling and Isolation -/

/-- Specification of an affine `GF(2)` hash function `h_{A, b}(z) = A z ⊕ b` mapping
`{0, 1}^M → {0, 1}^k`, represented by `k` row vectors `A : Fin k → BinVec M` and a shift
`b : BinVec k`. -/
abbrev HashSpec (M k : Nat) : Type := (Fin k → BinVec M) × BinVec k

/-- `GF(2)` inner product of two `M`-bit vectors. -/
def gf2Dot {M : Nat} (a z : BinVec M) : Bool :=
  (List.finRange M).foldl (fun acc i => xor acc (a i && z i)) false

/-- Evaluates the affine `GF(2)` hash `h = (A, b)` on `z ∈ {0, 1}^M`. -/
def evalHash {M k : Nat} (h : HashSpec M k) (z : BinVec M) : BinVec k :=
  fun j => xor (gf2Dot (h.1 j) z) (h.2 j)

/-- Predicate stating that `h(z) = 0^k`. -/
def hashZero {M k : Nat} (h : HashSpec M k) (z : BinVec M) : Prop :=
  evalHash h z = fun _ => false

instance instDecidableHashZero {M k : Nat} (h : HashSpec M k) (z : BinVec M) :
    Decidable (hashZero h z) :=
  inferInstanceAs (Decidable (evalHash h z = fun _ => false))

/-- Predicate stating that `z` is the unique element of `H` hashed to `0^k` by `h`. -/
def Isolates {M k : Nat} (h : HashSpec M k) (H : Finset (BinVec M)) (z : BinVec M) : Prop :=
  z ∈ H ∧ hashZero h z ∧ ∀ z' ∈ H, hashZero h z' → z' = z

instance instDecidableIsolates {M k : Nat} (h : HashSpec M k) (H : Finset (BinVec M))
    (z : BinVec M) : Decidable (Isolates h H z) :=
  inferInstanceAs (Decidable (z ∈ H ∧ hashZero h z ∧ ∀ z' ∈ H, hashZero h z' → z' = z))

/-- Predicate stating that `h` isolates some unique element `z ∈ H`. -/
def HasUniqueHit {M k : Nat} (h : HashSpec M k) (H : Finset (BinVec M)) : Prop :=
  ∃ z ∈ H, Isolates h H z

instance instDecidableHasUniqueHit {M k : Nat} (h : HashSpec M k) (H : Finset (BinVec M)) :
    Decidable (HasUniqueHit h H) :=
  Finset.decidableExistsAndFinset

/-- Helper: shifting the initial accumulator of an XOR `foldl`. -/
private theorem kw98_foldl_xor_init {α : Type} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

/-- Bilinearity of `gf2Dot` in its second argument over `GF(2)`. -/
private theorem gf2Dot_xor_right {M : Nat} (a z₁ z₂ : BinVec M) :
    gf2Dot a (fun i => xor (z₁ i) (z₂ i)) = xor (gf2Dot a z₁) (gf2Dot a z₂) := by
  unfold gf2Dot
  suffices h : ∀ l : List (Fin M),
      l.foldl (fun acc i => xor acc (a i && xor (z₁ i) (z₂ i))) false =
      xor (l.foldl (fun acc i => xor acc (a i && z₁ i)) false)
          (l.foldl (fun acc i => xor acc (a i && z₂ i)) false) from h (List.finRange M)
  intro l
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [kw98_foldl_xor_init (fun j => a j && xor (z₁ j) (z₂ j)) t,
      kw98_foldl_xor_init (fun j => a j && z₁ j) t, kw98_foldl_xor_init (fun j => a j && z₂ j) t, ih]
    cases a i <;> cases z₁ i <;> cases z₂ i <;>
      cases t.foldl (fun acc j => xor acc (a j && z₁ j)) false <;>
      cases t.foldl (fun acc j => xor acc (a j && z₂ j)) false <;> rfl

/-- Flips coordinate `i₀` of a Boolean vector `a`. -/
private def flipAt {M : Nat} (i₀ : Fin M) (a : BinVec M) : BinVec M :=
  fun i => if i = i₀ then !(a i) else a i

/-- `flipAt i₀` is an involution. -/
private theorem flipAt_involutive {M : Nat} (i₀ : Fin M) (a : BinVec M) :
    flipAt i₀ (flipAt i₀ a) = a := by
  funext i; by_cases h : i = i₀ <;> simp [flipAt, h]

/-- Flipping coordinate `i₀` flips `gf2Dot a d` whenever `d i₀ = true`. -/
private theorem gf2Dot_flipAt {M : Nat} (i₀ : Fin M) (a d : BinVec M) (hd : d i₀ = true) :
    gf2Dot (flipAt i₀ a) d = !(gf2Dot a d) := by
  unfold gf2Dot
  suffices h : ∀ l : List (Fin M), l.Nodup →
      l.foldl (fun acc i => xor acc (flipAt i₀ a i && d i)) false =
      xor (decide (i₀ ∈ l)) (l.foldl (fun acc i => xor acc (a i && d i)) false) by
    simpa [List.mem_finRange] using h (List.finRange M) (List.nodup_finRange M)
  intro l hnd
  induction l with
  | nil => simp
  | cons j t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Bool.false_xor, List.mem_cons]
    rw [kw98_foldl_xor_init (fun i => flipAt i₀ a i && d i) t,
      kw98_foldl_xor_init (fun i => a i && d i) t, ih hnd.2]
    by_cases hj : j = i₀
    · subst hj
      have hnot : j ∉ t := hnd.1
      simp only [flipAt, ↓reduceIte, hd, Bool.and_true, hnot, or_false, decide_true, decide_false,
        Bool.false_xor]
      cases a j <;> cases t.foldl (fun acc i => xor acc (a i && d i)) false <;> rfl
    · have hne : i₀ ≠ j := fun h => hj h.symm
      simp only [flipAt, hj, ↓reduceIte, hne, false_or]
      cases a j && d j <;> cases decide (i₀ ∈ t) <;>
        cases t.foldl (fun acc i => xor acc (a i && d i)) false <;> rfl

/-- Cardinality of `HashSpec M k` is `2 ^ (k * M) * 2 ^ k`. -/
theorem card_hashSpec (M k : Nat) :
    Fintype.card (HashSpec M k) = 2 ^ (k * M) * 2 ^ k := by
  simp only [HashSpec, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.pow_mul, Nat.mul_comm M k]

/-- **Marginal Exactness:** For every `z ∈ {0, 1}^M`, exactly `2 ^ (k * M)` hashes satisfy
`h(z) = 0^k` (probability `2^{-k}`). -/
theorem card_hashZero_eq {M k : Nat} (z : BinVec M) :
    (Finset.univ.filter fun h : HashSpec M k => hashZero h z).card = 2 ^ (k * M) := by
  have hbij : (Finset.univ.filter fun h : HashSpec M k => hashZero h z).card =
      (Finset.univ : Finset (Fin k → BinVec M)).card := by
    refine Finset.card_bij (fun h _ => h.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro h₁ hh₁ h₂ hh₂ hEq
      have hh₁' : evalHash h₁ z = fun _ => false := (Finset.mem_filter.mp hh₁).2
      have hh₂' : evalHash h₂ z = fun _ => false := (Finset.mem_filter.mp hh₂).2
      apply Prod.ext hEq
      funext j
      have h1 := congrFun hh₁' j
      have h2 := congrFun hh₂' j
      dsimp only [evalHash] at h1 h2
      rw [hEq] at h1
      revert h1 h2; cases gf2Dot (h₂.1 j) z <;> cases h₁.2 j <;> cases h₂.2 j <;> decide
    · intro A _
      refine ⟨(A, fun j => gf2Dot (A j) z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      funext j; simp [evalHash]
  rw [hbij, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.pow_mul, Nat.mul_comm M k]

/-- **Pairwise Independence:** For every distinct pair `z₁ ≠ z₂ ∈ {0, 1}^M`,
`2 ^ k * #{h | h(z₁) = 0^k ∧ h(z₂) = 0^k} = 2 ^ (k * M)` (probability `2^{-2k}`). -/
theorem card_hashZero_pair_eq {M k : Nat} {z₁ z₂ : BinVec M} (hne : z₁ ≠ z₂) :
    2 ^ k * (Finset.univ.filter fun h : HashSpec M k => hashZero h z₁ ∧ hashZero h z₂).card =
      2 ^ (k * M) := by
  have hex : ∃ i₀ : Fin M, z₁ i₀ ≠ z₂ i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let d : BinVec M := fun i => xor (z₁ i) (z₂ i)
  have hd : d i₀ = true := by
    cases h1 : z₁ i₀ <;> cases h2 : z₂ i₀ <;> simp [d, h1, h2] at hi₀ ⊢
  let rowZero : Finset (BinVec M) := Finset.univ.filter fun a => gf2Dot a d = false
  let rowOne : Finset (BinVec M) := Finset.univ.filter fun a => gf2Dot a d = true
  have hRowEq : rowZero.card = rowOne.card := by
    refine Finset.card_bij (fun a _ => flipAt i₀ a) ?_ ?_ ?_
    · intro a ha
      have ha' : gf2Dot a d = false := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [gf2Dot_flipAt i₀ a d hd, ha']; rfl
    · intro a₁ _ a₂ _ heq
      have h := congrArg (flipAt i₀) heq
      rwa [flipAt_involutive, flipAt_involutive] at h
    · intro b hb
      have hb' : gf2Dot b d = true := (Finset.mem_filter.mp hb).2
      refine ⟨flipAt i₀ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, flipAt_involutive i₀ b⟩
      rw [gf2Dot_flipAt i₀ b d hd, hb']; rfl
  have hRowSum : rowZero.card + rowOne.card = 2 ^ M := by
    have hdisj : Disjoint rowZero rowOne := Finset.disjoint_filter.mpr fun a _ h0 h1 => by
      rw [h0] at h1; cases h1
    have hunion : rowZero ∪ rowOne = Finset.univ := by
      ext a; simp only [rowZero, rowOne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases gf2Dot a d <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_bool]
  have hRowHalf : 2 * rowZero.card = 2 ^ M := by omega
  have hPairCard : (Finset.univ.filter fun h : HashSpec M k => hashZero h z₁ ∧ hashZero h z₂).card =
      rowZero.card ^ k := by
    have hbij : (Finset.univ.filter fun h : HashSpec M k => hashZero h z₁ ∧ hashZero h z₂).card =
        (Fintype.piFinset fun _ : Fin k => rowZero).card := by
      refine Finset.card_bij (fun h _ => h.1) ?_ ?_ ?_
      · intro h hh
        obtain ⟨hh1, hh2⟩ := (Finset.mem_filter.mp hh).2
        rw [Fintype.mem_piFinset]; intro j
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [d, gf2Dot_xor_right]
        have h1 := congrFun hh1 j
        have h2 := congrFun hh2 j
        dsimp only [evalHash] at h1 h2
        revert h1 h2; cases gf2Dot (h.1 j) z₁ <;> cases gf2Dot (h.1 j) z₂ <;> cases h.2 j <;> decide
      · intro h₁ hh₁ h₂ hh₂ hEq
        have hh1 := (Finset.mem_filter.mp hh₁).2.1
        have hh2 := (Finset.mem_filter.mp hh₂).2.1
        apply Prod.ext hEq
        funext j
        have h1 := congrFun hh1 j
        have h2 := congrFun hh2 j
        dsimp only [evalHash] at h1 h2
        rw [hEq] at h1
        revert h1 h2; cases gf2Dot (h₂.1 j) z₁ <;> cases h₁.2 j <;> cases h₂.2 j <;> decide
      · intro A hA
        rw [Fintype.mem_piFinset] at hA
        refine ⟨(A, fun j => gf2Dot (A j) z₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · funext j; simp [evalHash]
        · funext j
          have hj := (Finset.mem_filter.mp (hA j)).2
          simp only [d, gf2Dot_xor_right] at hj
          dsimp only [evalHash]
          revert hj; cases gf2Dot (A j) z₁ <;> cases gf2Dot (A j) z₂ <;> decide
    rw [hbij, Fintype.card_piFinset]; simp
  rw [hPairCard, ← Nat.mul_pow, hRowHalf, ← Nat.pow_mul, Nat.mul_comm M k]

/-- **Pointwise Factor-of-2 Isolation Uniformity (`gf2_hash_approx_uniform_sample`):**
Whenever `2 * |H| ≤ 2 ^ k`, EVERY element `z ∈ H` is isolated by `h_{A, b}` with count in
`[2^(k*M)/2, 2^(k*M)]` (probability in `[2^{-k}/2, 2^{-k}]`). -/
theorem gf2_hash_approx_uniform_sample {M k : Nat} (H : Finset (BinVec M))
    (hScale : 2 * H.card ≤ 2 ^ k) {z : BinVec M} (hz : z ∈ H) :
    2 ^ (k * M) ≤ 2 * (Finset.univ.filter fun h : HashSpec M k => Isolates h H z).card ∧
    (Finset.univ.filter fun h : HashSpec M k => Isolates h H z).card ≤ 2 ^ (k * M) := by
  let S_hit : Finset (HashSpec M k) := Finset.univ.filter fun h => hashZero h z
  let S_iso : Finset (HashSpec M k) := Finset.univ.filter fun h => Isolates h H z
  let S_col : Finset (HashSpec M k) :=
    (H.erase z).biUnion fun z' => Finset.univ.filter fun h => hashZero h z ∧ hashZero h z'
  have hSub : S_iso ⊆ S_hit := fun h hh => by
    have hh' := (Finset.mem_filter.mp hh).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh'.2.1⟩
  have hHitCard : S_hit.card = 2 ^ (k * M) := card_hashZero_eq z
  have hUpper : S_iso.card ≤ 2 ^ (k * M) := hHitCard ▸ Finset.card_le_card hSub
  have hCover : S_hit ⊆ S_iso ∪ S_col := by
    intro h hh
    have hh' : hashZero h z := (Finset.mem_filter.mp hh).2
    by_cases hiso : ∀ z' ∈ H, hashZero h z' → z' = z
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hh', hiso⟩)
    · push Not at hiso
      obtain ⟨z', hz'H, hz'0, hne⟩ := hiso
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z', Finset.mem_erase.mpr ⟨hne, hz'H⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh', hz'0⟩⟩)
  have hCardLe : S_hit.card ≤ S_iso.card + S_col.card :=
    (Finset.card_le_card hCover).trans (Finset.card_union_le S_iso S_col)
  have hColBound : 2 ^ k * S_col.card ≤ (H.card - 1) * 2 ^ (k * M) := by
    have h1 : S_col.card ≤ ∑ z' ∈ H.erase z,
        (Finset.univ.filter fun h : HashSpec M k => hashZero h z ∧ hashZero h z').card :=
      Finset.card_biUnion_le
    calc 2 ^ k * S_col.card
        ≤ 2 ^ k * ∑ z' ∈ H.erase z,
            (Finset.univ.filter fun h : HashSpec M k => hashZero h z ∧ hashZero h z').card :=
          Nat.mul_le_mul_left _ h1
      _ = ∑ z' ∈ H.erase z, 2 ^ k *
            (Finset.univ.filter fun h : HashSpec M k => hashZero h z ∧ hashZero h z').card := by
          rw [Finset.mul_sum]
      _ = ∑ _z' ∈ H.erase z, 2 ^ (k * M) := by
          refine Finset.sum_congr rfl fun z' hz' => ?_
          exact card_hashZero_pair_eq (Finset.ne_of_mem_erase hz').symm
      _ = (H.card - 1) * 2 ^ (k * M) := by
          simp [Finset.sum_const, Finset.card_erase_of_mem hz]
  have hPowPos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  have h2Scale : 2 * (H.card - 1) ≤ 2 ^ k := by omega
  have hMain : 2 ^ k * 2 ^ (k * M) ≤ 2 ^ k * (2 * S_iso.card) := by
    have hmul : 2 * 2 ^ k * 2 ^ (k * M) ≤ 2 * 2 ^ k * S_iso.card + 2 * (2 ^ k * S_col.card) := by
      have hA : 2 ^ k * 2 ^ (k * M) ≤ 2 ^ k * S_iso.card + 2 ^ k * S_col.card := by
        rw [← Nat.mul_add, ← hHitCard]; exact Nat.mul_le_mul_left _ hCardLe
      linarith
    have hmul2 : 2 * (2 ^ k * S_col.card) ≤ 2 ^ k * 2 ^ (k * M) := by
      calc 2 * (2 ^ k * S_col.card)
          ≤ 2 * ((H.card - 1) * 2 ^ (k * M)) := Nat.mul_le_mul_left 2 hColBound
        _ = (2 * (H.card - 1)) * 2 ^ (k * M) := by ring
        _ ≤ 2 ^ k * 2 ^ (k * M) := Nat.mul_le_mul_right _ h2Scale
    linarith
  exact ⟨Nat.le_of_mul_le_mul_left hMain hPowPos, hUpper⟩

/-- For any subset `B ⊆ H`, the unique-hit events landing in `B` decompose disjointly over `B`. -/
theorem card_uniqueHit_in_subset {M k : Nat} (H B : Finset (BinVec M)) :
    (Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ B, Isolates h H z).card =
      ∑ z ∈ B, (Finset.univ.filter fun h : HashSpec M k => Isolates h H z).card := by
  have hEq : (Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ B, Isolates h H z) =
      B.biUnion fun z => Finset.univ.filter fun h : HashSpec M k => Isolates h H z := by
    ext h; simp
  rw [hEq]
  refine Finset.card_biUnion fun z₁ _ z₂ _ hne => Finset.disjoint_filter.mpr fun h _ h1 h2 => ?_
  exact hne (h1.2.2 z₂ h2.1 h2.2.1).symm

/-- **Subset Near-Uniformity (`gf2_hash_subset_cond_le_two_mul`):**
Whenever `2 * |H| ≤ 2 ^ k`, for EVERY subset `B ⊆ H`, the conditional probability that an
isolated sample lands in `B` is at most `2 * |B| / |H|` (pure-`ℕ` cross-multiplied form). -/
theorem gf2_hash_subset_cond_le_two_mul {M k : Nat} (H B : Finset (BinVec M))
    (hBH : B ⊆ H) (hScale : 2 * H.card ≤ 2 ^ k) :
    H.card * (Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ B, Isolates h H z).card ≤
      2 * B.card * (Finset.univ.filter fun h : HashSpec M k => HasUniqueHit h H).card := by
  have hBUpper : (Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ B, Isolates h H z).card ≤
      B.card * 2 ^ (k * M) := by
    rw [card_uniqueHit_in_subset]
    calc ∑ z ∈ B, (Finset.univ.filter fun h : HashSpec M k => Isolates h H z).card
        ≤ ∑ _z ∈ B, 2 ^ (k * M) :=
          Finset.sum_le_sum fun z hz => (gf2_hash_approx_uniform_sample H hScale (hBH hz)).2
      _ = B.card * 2 ^ (k * M) := by simp [Finset.sum_const]
  have hHLower : H.card * 2 ^ (k * M) ≤
      2 * (Finset.univ.filter fun h : HashSpec M k => HasUniqueHit h H).card := by
    change H.card * 2 ^ (k * M) ≤
      2 * (Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ H, Isolates h H z).card
    rw [card_uniqueHit_in_subset, Finset.mul_sum]
    calc H.card * 2 ^ (k * M) = ∑ _z ∈ H, 2 ^ (k * M) := by simp [Finset.sum_const]
      _ ≤ ∑ z ∈ H, 2 * (Finset.univ.filter fun h : HashSpec M k => Isolates h H z).card :=
        Finset.sum_le_sum fun z hz => (gf2_hash_approx_uniform_sample H hScale hz).1
  calc H.card * (Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ B, Isolates h H z).card
      ≤ H.card * (B.card * 2 ^ (k * M)) := Nat.mul_le_mul_left _ hBUpper
    _ = B.card * (H.card * 2 ^ (k * M)) := by ring
    _ ≤ B.card * (2 * (Finset.univ.filter fun h : HashSpec M k => HasUniqueHit h H).card) :=
        Nat.mul_le_mul_left _ hHLower
    _ = 2 * B.card * (Finset.univ.filter fun h : HashSpec M k => HasUniqueHit h H).card := by ring

/-- **Matching Hash Scale Existence & `≥ 1/8` Isolation Probability:**
For every non-empty `H ⊆ {0, 1}^M`, there exists `k ∈ [1, M + 1]` with `2 * |H| ≤ 2 ^ k ≤ 4 * |H|`,
at which a random `GF(2)` hash isolates a unique element of `H` with probability `≥ 1/8`. -/
theorem exists_hash_scale_match {M : Nat} (H : Finset (BinVec M)) (hNe : H.Nonempty) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ M + 1 ∧ 2 * H.card ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * H.card ∧
      Fintype.card (HashSpec M k) ≤
        8 * (Finset.univ.filter fun h : HashSpec M k => HasUniqueHit h H).card := by
  let k := Nat.clog 2 (2 * H.card)
  have hHpos : 1 ≤ H.card := Finset.card_pos.mpr hNe
  have hHle : H.card ≤ 2 ^ M := by
    calc H.card ≤ (Finset.univ : Finset (BinVec M)).card := Finset.card_le_univ H
      _ = 2 ^ M := by simp [Fintype.card_pi, Fintype.card_bool]
  have hkLo : 2 * H.card ≤ 2 ^ k := Nat.le_pow_clog (by omega : 1 < 2) (2 * H.card)
  have hkGe1 : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0] at hkLo; omega
  have hkLeM1 : k ≤ M + 1 := by
    have h2H : 2 * H.card ≤ 2 ^ (M + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; omega
    exact Nat.clog_le_of_le_pow h2H
  have hkHi : 2 ^ k ≤ 4 * H.card := by
    have hlt : 2 ^ (k - 1) < 2 * H.card := by
      have h1 : k - 1 < k := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp h1
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  have hHLower : H.card * 2 ^ (k * M) ≤
      2 * (Finset.univ.filter fun h : HashSpec M k => HasUniqueHit h H).card := by
    change H.card * 2 ^ (k * M) ≤
      2 * (Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ H, Isolates h H z).card
    rw [card_uniqueHit_in_subset, Finset.mul_sum]
    calc H.card * 2 ^ (k * M) = ∑ _z ∈ H, 2 ^ (k * M) := by simp [Finset.sum_const]
      _ ≤ ∑ z ∈ H, 2 * (Finset.univ.filter fun h : HashSpec M k => Isolates h H z).card :=
        Finset.sum_le_sum fun z hz => (gf2_hash_approx_uniform_sample H hkLo hz).1
  refine ⟨k, hkGe1, hkLeM1, hkLo, hkHi, ?_⟩
  rw [card_hashSpec]
  calc 2 ^ (k * M) * 2 ^ k
      ≤ 2 ^ (k * M) * (4 * H.card) := Nat.mul_le_mul_left _ hkHi
    _ = 4 * (H.card * 2 ^ (k * M)) := by ring
    _ ≤ 4 * (2 * (Finset.univ.filter fun h : HashSpec M k => HasUniqueHit h H).card) :=
        Nat.mul_le_mul_left 4 hHLower
    _ = 8 * (Finset.univ.filter fun h : HashSpec M k => HasUniqueHit h H).card := by ring

/-! ## Section 6: Pure-`ℕ` `O(n)`-Sample Majority Concentration and Halving Arithmetic -/

/-- Strict majority Boolean function on a tuple of `t` Booleans. -/
def majBool {t : Nat} (v : Fin t → Bool) : Bool :=
  decide (t < 2 * (Finset.univ.filter fun i => v i = true).card)

/-- For odd `t = 2 * m + 1`, `majBool v = b` iff at least `m + 1` coordinates equal `b`. -/
theorem majBool_eq_iff {m : Nat} (v : Fin (2 * m + 1) → Bool) (b : Bool) :
    majBool v = b ↔ m + 1 ≤ (Finset.univ.filter fun i => v i = b).card := by
  let Strue := Finset.univ.filter fun i : Fin (2 * m + 1) => v i = true
  let Sfalse := Finset.univ.filter fun i : Fin (2 * m + 1) => v i = false
  have hPart : Strue.card + Sfalse.card = 2 * m + 1 := by
    have hdisj : Disjoint Strue Sfalse := Finset.disjoint_filter.mpr fun i _ h1 h2 => by
      rw [h1] at h2; cases h2
    have hunion : Strue ∪ Sfalse = Finset.univ := by
      ext i; simp only [Strue, Sfalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases v i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  cases b
  · simp only [majBool, decide_eq_false_iff_not]
    change ¬ (2 * m + 1 < 2 * Strue.card) ↔ m + 1 ≤ Sfalse.card
    omega
  · simp only [majBool, decide_eq_true_eq]
    change 2 * m + 1 < 2 * Strue.card ↔ m + 1 ≤ Strue.card
    omega

/-- Binomial upper bound `Nat.choose (2 * m + 1) (m + 1) ≤ 2 ^ (2 * m)`. -/
theorem choose_two_mul_add_one_le (m : Nat) : Nat.choose (2 * m + 1) (m + 1) ≤ 2 ^ (2 * m) := by
  have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using h.symm
  have hsum : ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hmem1 : m ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
  have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
  have hpair : ({m, m + 1} : Finset Nat) ⊆ Finset.range (2 * m + 2) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤ 2 ^ (2 * m + 1) := by
    rw [← hsum]
    have h2 : ∑ i ∈ ({m, m + 1} : Finset Nat), Nat.choose (2 * m + 1) i ≤
        ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i :=
      Finset.sum_le_sum_of_subset hpair
    simpa [Finset.sum_pair (by omega : m ≠ m + 1)] using h2
  rw [hsym, Nat.pow_succ] at hle
  omega

/-- Set of `(2 * m + 1)`-tuples from `U` with at least `m + 1` entries landing in `Bad`. -/
def majBadTuples {α : Type} [DecidableEq α] (m : Nat) (U Bad : Finset α) :
    Finset (Fin (2 * m + 1) → α) :=
  (Fintype.piFinset fun _ : Fin (2 * m + 1) => U).filter fun f =>
    m + 1 ≤ (Finset.univ.filter fun i => f i ∈ Bad).card

/-- **Pure-`ℕ` Exact Majority Concentration Lemma:**
If `Bad ⊆ U` satisfies `8 * |Bad| ≤ |U|`, then at most `2^{-(m + 3)}` of all `(2 * m + 1)`-tuples
in `U^{2m+1}` have `≥ m + 1` coordinates in `Bad`. -/
theorem majority_bad_card_bound {α : Type} [DecidableEq α] (m : Nat) (U Bad : Finset α)
    (hSub : Bad ⊆ U) (hEighth : 8 * Bad.card ≤ U.card) :
    2 ^ (m + 3) * (majBadTuples m U Bad).card ≤ U.card ^ (2 * m + 1) := by
  let cover : Finset (Fin (2 * m + 1) → α) :=
    (Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin (2 * m + 1)))).biUnion fun S =>
      Fintype.piFinset fun i => if i ∈ S then Bad else U
  have hCov : majBadTuples m U Bad ⊆ cover := by
    intro f hf
    simp only [majBadTuples, Finset.mem_filter, Fintype.mem_piFinset] at hf
    obtain ⟨S, hSSub, hSCard⟩ := Finset.exists_subset_card_eq hf.2
    simp only [cover, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Fintype.mem_piFinset]
    refine ⟨S, hSCard, fun i => ?_⟩
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hfi := hSSub hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfi
      exact hfi
    · simp only [hi, ↓reduceIte]; exact hf.1 i
  have hEachCard : ∀ S ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin (2 * m + 1))),
      (Fintype.piFinset fun i : Fin (2 * m + 1) => if i ∈ S then Bad else U).card =
        Bad.card ^ (m + 1) * U.card ^ m := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Fintype.card_piFinset, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have hF1 : (Finset.univ.filter fun i : Fin (2 * m + 1) => i ∈ S) = S := by ext i; simp
    have hF2Card : (Finset.univ.filter fun i : Fin (2 * m + 1) => i ∉ S).card = m := by
      have hcompl : (Finset.univ.filter fun i : Fin (2 * m + 1) => i ∉ S) = Sᶜ := by ext i; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin, hS.2]; omega
    have hP1 : ∏ i ∈ Finset.univ.filter (· ∈ S), (if i ∈ S then Bad else U).card =
        Bad.card ^ (m + 1) := by
      calc ∏ i ∈ Finset.univ.filter (· ∈ S), (if i ∈ S then Bad else U).card
          = ∏ _i ∈ Finset.univ.filter (· ∈ S), Bad.card :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        _ = Bad.card ^ (m + 1) := by rw [Finset.prod_const, hF1, hS.2]
    have hP2 : ∏ i ∈ Finset.univ.filter (· ∉ S), (if i ∈ S then Bad else U).card = U.card ^ m := by
      calc ∏ i ∈ Finset.univ.filter (· ∉ S), (if i ∈ S then Bad else U).card
          = ∏ _i ∈ Finset.univ.filter (· ∉ S), U.card :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        _ = U.card ^ m := by rw [Finset.prod_const, hF2Card]
    rw [hP1, hP2]
  have hCardLe : (majBadTuples m U Bad).card ≤
      Nat.choose (2 * m + 1) (m + 1) * (Bad.card ^ (m + 1) * U.card ^ m) := by
    calc (majBadTuples m U Bad).card
        ≤ cover.card := Finset.card_le_card hCov
      _ ≤ ∑ S ∈ Finset.powersetCard (m + 1) Finset.univ,
            (Fintype.piFinset fun i : Fin (2 * m + 1) => if i ∈ S then Bad else U).card :=
          Finset.card_biUnion_le
      _ = ∑ _S ∈ Finset.powersetCard (m + 1) Finset.univ, (Bad.card ^ (m + 1) * U.card ^ m) :=
          Finset.sum_congr rfl hEachCard
      _ = Nat.choose (2 * m + 1) (m + 1) * (Bad.card ^ (m + 1) * U.card ^ m) := by
          simp [Finset.sum_const, Finset.card_powersetCard]
  have _ := hSub
  have hPow8 : 2 ^ (m + 3) * 2 ^ (2 * m) = 8 ^ (m + 1) := by
    rw [← Nat.pow_add, show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_mul]
    congr 1; omega
  have hPowBad : 8 ^ (m + 1) * Bad.card ^ (m + 1) ≤ U.card ^ (m + 1) := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hEighth (m + 1)
  calc 2 ^ (m + 3) * (majBadTuples m U Bad).card
      ≤ 2 ^ (m + 3) * (Nat.choose (2 * m + 1) (m + 1) * (Bad.card ^ (m + 1) * U.card ^ m)) :=
        Nat.mul_le_mul_left _ hCardLe
    _ ≤ 2 ^ (m + 3) * (2 ^ (2 * m) * (Bad.card ^ (m + 1) * U.card ^ m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (choose_two_mul_add_one_le m))
    _ = (2 ^ (m + 3) * 2 ^ (2 * m)) * Bad.card ^ (m + 1) * U.card ^ m := by ring
    _ = (8 ^ (m + 1) * Bad.card ^ (m + 1)) * U.card ^ m := by rw [hPow8]
    _ ≤ U.card ^ (m + 1) * U.card ^ m := Nat.mul_le_mul_right _ hPowBad
    _ = U.card ^ (2 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega

/-- **Köbler–Watanabe `O(n)`-Sample Majority Halving Theorem
(`majority_error_implies_sixteenth_bad`):**
Over any non-empty hypothesis space `H ⊆ {0, 1}^M` and hash scale `k` with `2 * |H| ≤ 2 ^ k`,
let `U = {h : HashSpec M k | HasUniqueHit h H}` be the isolated hash samples.
Across any family of `≤ 2 ^ n` test inputs `φ ∈ {0, 1}^n` with error predicate `err φ z`,
at most `1/8` of all `(2 * n + 1)`-tuples in `U^{2n+1}` allow ANY formula `φ` with small
disagreement set `16 * |B_φ| ≤ |H|` to suffer a majority error (`≥ n + 1` disagreeing samples).
Equivalently, with probability `≥ 7/8`, EVERY counterexample to the `(2n+1)`-majority eliminates
more than `|H| / 16` hypotheses, shrinking `|H|` to `< (15/16) * |H|`. -/
theorem majority_error_implies_sixteenth_bad {M k n : Nat} (H : Finset (BinVec M))
    (hNe : H.Nonempty) (hScale : 2 * H.card ≤ 2 ^ k) (err : BinVec n → BinVec M → Bool) :
    let U : Finset (HashSpec M k) := Finset.univ.filter fun h => HasUniqueHit h H
    let smallErr : Finset (BinVec n) :=
      Finset.univ.filter fun φ => 16 * (H.filter fun z => err φ z = true).card ≤ H.card
    let badTuples : Finset (Fin (2 * n + 1) → HashSpec M k) :=
      (Fintype.piFinset fun _ : Fin (2 * n + 1) => U).filter fun hs =>
        ∃ φ ∈ smallErr,
          n + 1 ≤ (Finset.univ.filter fun i =>
            ∃ z ∈ H, Isolates (hs i) H z ∧ err φ z = true).card
    8 * badTuples.card ≤ U.card ^ (2 * n + 1) := by
  intro U smallErr badTuples
  let badHit (φ : BinVec n) : Finset (HashSpec M k) :=
    U.filter fun h => ∃ z ∈ H, Isolates h H z ∧ err φ z = true
  have hSubU : ∀ φ, badHit φ ⊆ U := fun _ => Finset.filter_subset ..
  have hEighth : ∀ φ ∈ smallErr, 8 * (badHit φ).card ≤ U.card := by
    intro φ hφ
    have hφ' : 16 * (H.filter fun z => err φ z = true).card ≤ H.card := (Finset.mem_filter.mp hφ).2
    let B : Finset (BinVec M) := H.filter fun z => err φ z = true
    have hEqHit : badHit φ = Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ B, Isolates h H z := by
      ext h
      constructor
      · intro hh
        obtain ⟨_, z, hzH, hiso, herr⟩ := Finset.mem_filter.mp hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, Finset.mem_filter.mpr ⟨hzH, herr⟩, hiso⟩
      · intro hh
        obtain ⟨_, z, hzB, hiso⟩ := Finset.mem_filter.mp hh
        obtain ⟨hzH, herr⟩ := Finset.mem_filter.mp hzB
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzH, hiso⟩, z, hzH, hiso, herr⟩
    have hCond := gf2_hash_subset_cond_le_two_mul H B (Finset.filter_subset ..) hScale
    rw [← hEqHit] at hCond
    have hHpos : 0 < H.card := Finset.card_pos.mpr hNe
    have hMul : H.card * (8 * (badHit φ).card) ≤ H.card * U.card := by
      calc H.card * (8 * (badHit φ).card) = 8 * (H.card * (badHit φ).card) := by ring
        _ ≤ 8 * (2 * B.card * U.card) := Nat.mul_le_mul_left 8 hCond
        _ = (16 * B.card) * U.card := by ring
        _ ≤ H.card * U.card := Nat.mul_le_mul_right U.card hφ'
    exact Nat.le_of_mul_le_mul_left hMul hHpos
  have hCov : badTuples ⊆ smallErr.biUnion fun φ => majBadTuples n U (badHit φ) := by
    intro hs hhs
    simp only [badTuples, Finset.mem_filter, Fintype.mem_piFinset] at hhs
    obtain ⟨hInU, φ, hφ, hMaj⟩ := hhs
    simp only [Finset.mem_biUnion, majBadTuples, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨φ, hφ, hInU, ?_⟩
    have hEqF : (Finset.univ.filter fun i : Fin (2 * n + 1) => hs i ∈ badHit φ) =
        (Finset.univ.filter fun i : Fin (2 * n + 1) =>
          ∃ z ∈ H, Isolates (hs i) H z ∧ err φ z = true) := by
      ext i; simp [badHit, hInU i]
    rw [hEqF]; exact hMaj
  have hSmallLe : smallErr.card ≤ 2 ^ n := by
    calc smallErr.card ≤ (Finset.univ : Finset (BinVec n)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_pi, Fintype.card_bool]
  have hPowPos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  have hMulBound : 2 ^ n * (8 * badTuples.card) ≤ 2 ^ n * U.card ^ (2 * n + 1) := by
    have h2 : 2 ^ (n + 3) = 2 ^ n * 8 := by rw [Nat.pow_add]
    calc 2 ^ n * (8 * badTuples.card)
        = 2 ^ (n + 3) * badTuples.card := by rw [h2]; ring
      _ ≤ 2 ^ (n + 3) * (smallErr.biUnion fun φ => majBadTuples n U (badHit φ)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hCov)
      _ ≤ 2 ^ (n + 3) * ∑ φ ∈ smallErr, (majBadTuples n U (badHit φ)).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ φ ∈ smallErr, 2 ^ (n + 3) * (majBadTuples n U (badHit φ)).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _φ ∈ smallErr, U.card ^ (2 * n + 1) :=
          Finset.sum_le_sum fun φ hφ => majority_bad_card_bound n U (badHit φ) (hSubU φ) (hEighth φ hφ)
      _ = smallErr.card * U.card ^ (2 * n + 1) := by simp [Finset.sum_const]
      _ ≤ 2 ^ n * U.card ^ (2 * n + 1) := Nat.mul_le_mul_right _ hSmallLe
  exact Nat.le_of_mul_le_mul_left hMulBound hPowPos

/-- Exact arithmetic witness showing `11` rounds of `15/16`-shrinkage beat `1/2`:
`2 * 15^11 < 16^11`. -/
theorem two_mul_fifteen_pow_eleven_lt_sixteen_pow_eleven : 2 * 15 ^ 11 < 16 ^ 11 := by
  decide

/-- After `11 * (M + 1)` consecutive `(15/16)`-shrinkage rounds starting from `h₀ ≤ 2 ^ M`,
the remaining size must reach `0` (so any non-empty consistent hypothesis space `H` must halt
with a certified majority circuit before round `11 * (M + 1)`). -/
theorem fifteen_sixteenths_rounds_exhaust (M : Nat) (h : Nat → Nat)
    (h0 : h 0 ≤ 2 ^ M) (hStep : ∀ r < 11 * (M + 1), 16 * h (r + 1) ≤ 15 * h r) :
    h (11 * (M + 1)) = 0 := by
  have hInd : ∀ r ≤ 11 * (M + 1), 16 ^ r * h r ≤ 15 ^ r * h 0 := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hStep r (by omega)
      calc 16 ^ (r + 1) * h (r + 1) = 16 ^ r * (16 * h (r + 1)) := by rw [Nat.pow_succ]; ring
        _ ≤ 16 ^ r * (15 * h r) := Nat.mul_le_mul_left _ h2
        _ = 15 * (16 ^ r * h r) := by ring
        _ ≤ 15 * (15 ^ r * h 0) := Nat.mul_le_mul_left 15 h1
        _ = 15 ^ (r + 1) * h 0 := by rw [Nat.pow_succ]; ring
  have hFin := hInd (11 * (M + 1)) (le_refl _)
  have hStrict : 2 ^ (M + 1) * 15 ^ (11 * (M + 1)) < 16 ^ (11 * (M + 1)) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_lt_pow_left two_mul_fifteen_pow_eleven_lt_sixteen_pow_eleven (by omega)
  by_contra hne
  have hpos : 1 ≤ h (11 * (M + 1)) := Nat.pos_of_ne_zero hne
  have h2pow : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 15 ^ (11 * (M + 1)) * h 0 < 16 ^ (11 * (M + 1)) := by
    calc 15 ^ (11 * (M + 1)) * h 0
        ≤ 15 ^ (11 * (M + 1)) * 2 ^ M := Nat.mul_le_mul_left _ h0
      _ ≤ 15 ^ (11 * (M + 1)) * 2 ^ (M + 1) := Nat.mul_le_mul_left _ h2pow
      _ = 2 ^ (M + 1) * 15 ^ (11 * (M + 1)) := Nat.mul_comm _ _
      _ < 16 ^ (11 * (M + 1)) := hStrict
  have h3 : 16 ^ (11 * (M + 1)) ≤ 16 ^ (11 * (M + 1)) * h (11 * (M + 1)) :=
    Nat.le_mul_of_pos_right _ hpos
  omega

end PNP.KW98
