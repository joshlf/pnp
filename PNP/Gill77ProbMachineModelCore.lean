/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gill (1977) Concrete Clocked Probabilistic Machine Model, CNF Codecs, and Circuits

This module provides the concrete clocked machine foundation for John Gill,
*"Computational Complexity of Probabilistic Turing Machines"*, *SIAM Journal on Computing*
**6**(4):675–695, 1977 (`doi:10.1137/0206049`; preliminary version in *6th ACM STOC '74*,
pp. 91–95, `doi:10.1145/800119.803889`).

## Main Contents

1. **Words, Polynomial Bounds, Coin-Space Bijections, and Prefix Codecs (`Section 1`):**
   - `Word := List Bool`, `complLang`, `PolyBound`, `bitsOfFin` / `natOfBits`, exact coin-splitting
     equivalences `splitCoinEquiv` and `blockCoinsEquiv`, and self-delimiting codecs.
2. **Concrete CNF Formulas, Threshold Instances, Boolean Circuits, and Tseitin Compiler
   (`Section 2`):**
   - `Lit`, `Clause`, `CNFFormula`, `satCount`, polynomial-length round-trip codecs `encodeCNF` /
     `decodeCNF` and `encodeThreshold` / `decodeThreshold`, DAG Boolean circuits `Gate` /
     `BoolCirc` with `evalGatesEnv`, parsimonious Tseitin transformation `tseitinCNF`, and
     single-selector majority padding `padMajCNF`.
3. **Concrete Clocked `WordProg`, `WordTrans`, `ProbProg`, `ZPPProg`, and `SpaceProg`
   (`Section 3`):**
   - Countable clocked programs `WordProg` and word transducers `WordTrans` with executable
     evaluation (`eval`), explicit step/space costs (`steps`, `space`), circuit compiler
     `compileToGates`, and joint polynomial bounds (`poly_bound_wordProg_and_trans`).
   - Probabilistic machines `ProbProg` (`accCount`, `accProb : ℚ`), zero-error Las Vegas
     machines `ZPPProg` (`ZPPOut`, `dunnoProb : ℚ`), and space-bounded `SpaceProg`.
-/

set_option autoImplicit false

namespace PNP.Gill77ProbMachineModelCore

open scoped BigOperators

/-! ## Section 1: Words, Polynomial Bounds, Coin-Space Bijections, and Codecs -/

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-- Language complement flipping every Boolean decision bit. -/
def complLang (L : Word → Bool) : Word → Bool := fun x => !L x

/-- Double complementation is the identity on Boolean languages. -/
@[simp] theorem complLang_complLang (L : Word → Bool) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Concrete polynomial bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading nonnegative integer coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial `n ↦ n + 1`. -/
def PolyBound.idPlusOne : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bound sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact pointwise product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Polynomial upper bound on `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Ensure the polynomial evaluates to at least `1` everywhere. -/
def PolyBound.atLeastOne (p : PolyBound) : PolyBound :=
  ⟨p.coeff + 1, p.deg⟩

/-- Constant polynomial evaluates to `c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]

/-- `PolyBound.eval` is monotone in the input length `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- `PolyBound.add` upper-bounds the sum of its two summands. -/
theorem PolyBound.eval_add_ge (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right h1 (le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right h1 (le_max_right _ _)
  simp only [PolyBound.eval, PolyBound.add, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)

/-- `PolyBound.mul` equals the product of its two factors. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  simp only [PolyBound.eval, PolyBound.mul, Nat.pow_add]
  ring

/-- `PolyBound.comp` upper-bounds `p.eval (q.eval n)`. -/
theorem PolyBound.eval_comp_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  have h1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
  have hq : q.eval n + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    simp only [PolyBound.eval, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left h1 _
  have hpow : (q.eval n + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hq p.deg
  calc p.eval (q.eval n)
      = p.coeff * (q.eval n + 1) ^ p.deg := rfl
    _ ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
        Nat.mul_le_mul_left _ hpow
    _ = p.coeff * ((q.coeff + 1) ^ p.deg * ((n + 1) ^ q.deg) ^ p.deg) := by
        rw [Nat.mul_pow]
    _ = (p.comp q).eval n := by
        simp only [PolyBound.eval, PolyBound.comp, ← Nat.pow_mul]
        ring

/-- `PolyBound.atLeastOne` is always at least `1` and at least `p.eval n`. -/
theorem PolyBound.eval_atLeastOne (p : PolyBound) (n : Nat) :
    1 ≤ p.atLeastOne.eval n ∧ p.eval n ≤ p.atLeastOne.eval n := by
  have h1 : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow p.deg (n + 1) (Nat.succ_pos n)
  simp only [PolyBound.eval, PolyBound.atLeastOne, Nat.add_mul, Nat.one_mul]
  exact ⟨by omega, by omega⟩

/-- Convert `r : Fin (2 ^ k)` into its little-endian length-`k` bitstring. -/
def bitsOfFin (k : Nat) (r : Fin (2 ^ k)) : Word :=
  List.ofFn fun j : Fin k => r.val.testBit j.val

/-- Convert a little-endian bitstring into a natural number. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- `bitsOfFin k r` has exact length `k`. -/
@[simp] theorem bitsOfFin_length (k : Nat) (r : Fin (2 ^ k)) :
    (bitsOfFin k r).length = k := by
  simp [bitsOfFin]

/-- `getD` of `bitsOfFin k r` at index `j < k` equals `r.val.testBit j`. -/
theorem bitsOfFin_getD (k : Nat) (r : Fin (2 ^ k)) (j : Nat) :
    (bitsOfFin k r).getD j false = if j < k then r.val.testBit j else false := by
  by_cases hj : j < k
  · simp [bitsOfFin, List.getD_eq_getElem?_getD, hj]
  · simp [bitsOfFin, List.getD_eq_getElem?_getD, hj]

/-- `natOfBits w` is strictly less than `2 ^ w.length`. -/
theorem natOfBits_lt_two_pow (w : Word) : natOfBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfBits]
  | cons b bs ih =>
      simp only [natOfBits, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `natOfBits` of a word with a single bit `testBit` matches bit reconstruction. -/
theorem testBit_natOfBits (w : Word) (j : Nat) :
    (natOfBits w).testBit j = w.getD j false := by
  induction w generalizing j with
  | nil => simp [natOfBits]
  | cons b bs ih =>
      cases j with
      | zero =>
          cases b <;> simp [natOfBits, Nat.testBit_zero]
      | succ j =>
          have hdiv : natOfBits (b :: bs) / 2 = natOfBits bs := by
            cases b
            · simp [natOfBits]
            · simp [natOfBits]; omega
          rw [Nat.testBit_succ, hdiv, ih j]
          rfl

/-- `natOfBits` is a left inverse of `bitsOfFin`. -/
theorem natOfBits_bitsOfFin (k : Nat) (r : Fin (2 ^ k)) :
    natOfBits (bitsOfFin k r) = r.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_natOfBits, bitsOfFin_getD]
  by_cases hj : j < k
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r.isLt
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))

/-- `bitsOfFin` is a left inverse of `natOfBits` on words of length `k`. -/
theorem bitsOfFin_natOfBits (w : Word) :
    bitsOfFin w.length ⟨natOfBits w, natOfBits_lt_two_pow w⟩ = w := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [bitsOfFin, List.getElem_ofFn, testBit_natOfBits]
    simp [List.getD_eq_getElem?_getD, h2]

/-- `bitsOfFin k` is injective on `Fin (2 ^ k)`. -/
theorem bitsOfFin_injective (k : Nat) : Function.Injective (bitsOfFin k) := by
  intro r₁ r₂ h
  apply Fin.ext
  have h1 := congrArg natOfBits h
  simpa [natOfBits_bitsOfFin] using h1

/-- `natOfBits` of an appended word decomposes as `natOfBits a + 2 ^ a.length * natOfBits b`. -/
theorem natOfBits_append (a b : Word) :
    natOfBits (a ++ b) = natOfBits a + 2 ^ a.length * natOfBits b := by
  induction a with
  | nil => simp [natOfBits]
  | cons x xs ih =>
      simp only [List.cons_append, natOfBits, ih, List.length_cons, Nat.pow_succ]
      ring

/-- Exact bijection splitting `k + m` uniform coins into a `k`-coin prefix and `m`-coin suffix. -/
def splitCoinEquiv (k m : Nat) : Fin (2 ^ (k + m)) ≃ Fin (2 ^ k) × Fin (2 ^ m) where
  toFun r :=
    (⟨r.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
     ⟨r.val / 2 ^ k, by
       rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
       simpa [Nat.pow_add, Nat.mul_comm] using r.isLt⟩)
  invFun p :=
    ⟨p.1.val + 2 ^ k * p.2.val, by
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      have hmul : 2 ^ k * (p.2.val + 1) ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_left _ h2
      rw [Nat.pow_add]
      nlinarith⟩
  left_inv r := by
    apply Fin.ext
    dsimp only
    have := Nat.mod_add_div r.val (2 ^ k)
    omega
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt p.1.isLt, Nat.zero_add]

/-- Splitting `k + m` coins splits `bitsOfFin` into exact list concatenation. -/
theorem bitsOfFin_splitCoinEquiv_symm (k m : Nat) (r₁ : Fin (2 ^ k)) (r₂ : Fin (2 ^ m)) :
    bitsOfFin (k + m) ((splitCoinEquiv k m).symm (r₁, r₂)) =
      bitsOfFin k r₁ ++ bitsOfFin m r₂ := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hval : ((splitCoinEquiv k m).symm (r₁, r₂)).val =
        natOfBits (bitsOfFin k r₁ ++ bitsOfFin m r₂) := by
      rw [natOfBits_append, bitsOfFin_length, natOfBits_bitsOfFin, natOfBits_bitsOfFin]
      rfl
    have hget : (bitsOfFin k r₁ ++ bitsOfFin m r₂).getD j false =
        (bitsOfFin k r₁ ++ bitsOfFin m r₂)[j]'hj2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
    simp only [bitsOfFin, List.getElem_ofFn, hval, testBit_natOfBits]
    exact hget

/-- Exact bijection splitting `t * m` uniform coins into `t` independent `m`-bit blocks. -/
def blockCoinsEquiv (t m : Nat) : Fin (2 ^ (t * m)) ≃ (Fin t → Fin (2 ^ m)) :=
  match t with
  | 0 =>
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun r => by
          apply Fin.ext
          have h := r.isLt
          simp only [Nat.zero_mul, Nat.pow_zero] at h
          change 0 = r.val; omega
        right_inv := fun f => by funext i; exact Fin.elim0 i }
  | t + 1 =>
      let e0 : Fin (2 ^ ((t + 1) * m)) ≃ Fin (2 ^ (m + t * m)) :=
        Equiv.cast (by congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])
      let e1 : Fin (2 ^ (m + t * m)) ≃ Fin (2 ^ m) × Fin (2 ^ (t * m)) :=
        splitCoinEquiv m (t * m)
      let e2 : Fin (2 ^ m) × Fin (2 ^ (t * m)) ≃ Fin (2 ^ m) × (Fin t → Fin (2 ^ m)) :=
        Equiv.prodCongr (Equiv.refl _) (blockCoinsEquiv t m)
      let e3 : Fin (2 ^ m) × (Fin t → Fin (2 ^ m)) ≃ (Fin (t + 1) → Fin (2 ^ m)) :=
        (Fin.consEquiv (fun _ : Fin (t + 1) => Fin (2 ^ m)))
      e0.trans (e1.trans (e2.trans e3))

/-- The `i`-th `m`-bit slice of `bitsOfFin (t * m) ((blockCoinsEquiv t m).symm f)` equals
`bitsOfFin m (f i)`. -/
theorem bitsOfFin_blockCoinsEquiv_symm_slice (t m : Nat) (f : Fin t → Fin (2 ^ m)) (i : Fin t) :
    ((bitsOfFin (t * m) ((blockCoinsEquiv t m).symm f)).drop (i.val * m)).take m =
      bitsOfFin m (f i) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
      have hbits :
          bitsOfFin ((t + 1) * m) ((blockCoinsEquiv (t + 1) m).symm f) =
            bitsOfFin m (f 0) ++
              bitsOfFin (t * m) ((blockCoinsEquiv t m).symm (fun j : Fin t => f j.succ)) := by
        have hcast : ∀ (n₁ n₂ : Nat) (h : n₁ = n₂) (r : Fin (2 ^ n₁)),
            bitsOfFin n₂ (Equiv.cast (by rw [h]) r) = bitsOfFin n₁ r := by
          intro n₁ n₂ h r; subst h; rfl
        have hsymm :
            (blockCoinsEquiv (t + 1) m).symm f =
              Equiv.cast (by congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])
                ((splitCoinEquiv m (t * m)).symm
                  (f 0, (blockCoinsEquiv t m).symm (fun j : Fin t => f j.succ))) := by
          rfl
        rw [hsymm, hcast (m + t * m) ((t + 1) * m) (by ring)]
        exact bitsOfFin_splitCoinEquiv_symm m (t * m) _ _
      rw [hbits]
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
          rw [List.take_left' (bitsOfFin_length m (f 0))]
      | succ j =>
          have hidx : j.succ.val * m = m + j.val * m := by
            simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]; ring
          rw [hidx, ← List.drop_drop, List.drop_left' (bitsOfFin_length m (f 0))]
          exact ih (fun k => f k.succ) j

/-- Self-delimiting unary encoding of `n`: `n` `true` bits followed by a `false` terminator. -/
def encodeUnary (n : Nat) : Word :=
  List.replicate n true ++ [false]

/-- Length of `encodeUnary n` is `n + 1`. -/
@[simp] theorem encodeUnary_length (n : Nat) : (encodeUnary n).length = n + 1 := by
  simp [encodeUnary]

/-- Parse a leading self-delimiting unary natural number, returning `(value, remainder)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match parseUnary rest with
      | some (n, rem) => some (n + 1, rem)
      | none => none

/-- Exact round-trip for `parseUnary (encodeUnary n ++ rest)`. -/
@[simp] theorem parseUnary_encodeUnary (n : Nat) (rest : Word) :
    parseUnary (encodeUnary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [encodeUnary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate n true ++ [false] ++ rest = encodeUnary n ++ rest from rfl, ih]

/-- Any successful `parseUnary xs = some (n, rem)` satisfies `n + 1 + rem.length = xs.length`. -/
theorem parseUnary_length {xs rem : Word} {n : Nat} (h : parseUnary xs = some (n, rem)) :
    n + 1 + rem.length = xs.length := by
  induction xs generalizing n rem with
  | nil => simp [parseUnary] at h
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [List.length_cons]; omega
      | true =>
          simp only [parseUnary] at h
          cases hp : parseUnary bs with
          | none => simp [hp] at h
          | some p =>
              simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hlen := ih hp
              simp only [List.length_cons]
              omega

/-- Minimal binary bit-length needed to represent `k : Nat` (at least `0` bits for `0`). -/
def binBitsOfNat (k : Nat) : Word :=
  if k = 0 then [] else List.ofFn fun j : Fin (Nat.log2 k + 1) => k.testBit j.val

/-- `natOfBits (binBitsOfNat k) = k`. -/
theorem natOfBits_binBitsOfNat (k : Nat) : natOfBits (binBitsOfNat k) = k := by
  by_cases hk : k = 0
  · subst hk; rfl
  · simp only [binBitsOfNat, hk, ↓reduceIte]
    have hlt : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
    exact natOfBits_bitsOfFin (Nat.log2 k + 1) ⟨k, hlt⟩

/-- Length of `binBitsOfNat k` is at most `m` whenever `k < 2 ^ m`. -/
theorem binBitsOfNat_length_le {k m : Nat} (hk : k < 2 ^ m) :
    (binBitsOfNat k).length ≤ m := by
  by_cases h0 : k = 0
  · simp [binBitsOfNat, h0]
  · simp only [binBitsOfNat, h0, ↓reduceIte, List.length_ofFn]
    have hlog : Nat.log2 k < m := (Nat.log2_lt h0).mpr hk
    omega

/-- Self-delimiting binary encoding of `k : Nat`. -/
def encodeBinNat (k : Nat) : Word :=
  let bs := binBitsOfNat k
  encodeUnary bs.length ++ bs

/-- Parse a self-delimiting binary natural number. -/
def parseBinNat (xs : Word) : Option (Nat × Word) :=
  match parseUnary xs with
  | some (len, rest) =>
      if len ≤ rest.length then
        some (natOfBits (rest.take len), rest.drop len)
      else none
  | none => none

/-- Exact round-trip for `parseBinNat (encodeBinNat k ++ rest)`. -/
@[simp] theorem parseBinNat_encodeBinNat (k : Nat) (rest : Word) :
    parseBinNat (encodeBinNat k ++ rest) = some (k, rest) := by
  simp only [encodeBinNat, List.append_assoc, parseBinNat, parseUnary_encodeUnary]
  have hle : (binBitsOfNat k).length ≤ (binBitsOfNat k ++ rest).length := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left, natOfBits_binBitsOfNat]

/-- Self-delimiting pairing of two binary words. -/
def pairWord (a b : Word) : Word :=
  encodeUnary a.length ++ a ++ b

/-- Exact inverse of `pairWord`. -/
def unpairWord (z : Word) : Option (Word × Word) :=
  match parseUnary z with
  | some (len, rest) =>
      if len ≤ rest.length then some (rest.take len, rest.drop len) else none
  | none => none

/-- `unpairWord (pairWord a b) = some (a, b)`. -/
@[simp] theorem unpairWord_pairWord (a b : Word) : unpairWord (pairWord a b) = some (a, b) := by
  simp only [pairWord, List.append_assoc, unpairWord, parseUnary_encodeUnary]
  have hle : a.length ≤ (a ++ b).length := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left]

/-- Exact bit-length of `pairWord a b`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + b.length + 1 := by
  simp only [pairWord, List.length_append, encodeUnary_length]
  omega

/-! ## Section 2: Concrete CNF Formulas, Threshold Instances, Circuits, and Tseitin Compiler -/

/-- Propositional literal pairing a variable index with a negation flag. -/
structure Lit where
  -- Zero-based variable index.
  var : Nat
  -- `true` means negated (`¬x_var`), `false` means positive (`x_var`).
  neg : Bool
  deriving DecidableEq, Repr

/-- Construct a positive literal `x_v`. -/
def Lit.pos (v : Nat) : Lit := ⟨v, false⟩

/-- Construct a negative literal `¬x_v`. -/
def Lit.negLit (v : Nat) : Lit := ⟨v, true⟩

/-- Evaluate a literal under truth assignment `α : Nat → Bool`. -/
def Lit.eval (α : Nat → Bool) (l : Lit) : Bool :=
  if l.neg then !(α l.var) else α l.var

/-- Propositional clause as a disjunction of literals. -/
abbrev Clause := List Lit

/-- Evaluate a clause under truth assignment `α : Nat → Bool`. -/
def Clause.eval (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval α)

/-- Concrete CNF formula with explicit variable count `numVars` and clause list `clauses`. -/
structure CNFFormula where
  -- Number of propositional variables `0 .. numVars - 1`.
  numVars : Nat
  -- Conjunction of clauses.
  clauses : List Clause
  deriving DecidableEq, Repr

/-- Evaluate a `CNFFormula` under truth assignment `α : Nat → Bool`. -/
def CNFFormula.eval (α : Nat → Bool) (φ : CNFFormula) : Bool :=
  φ.clauses.all (Clause.eval α)

/-- A `CNFFormula` is well-formed iff every literal references a variable `< numVars`. -/
def CNFFormula.WellFormed (φ : CNFFormula) : Prop :=
  ∀ c ∈ φ.clauses, ∀ l ∈ c, l.var < φ.numVars

/-- Decidable check for `CNFFormula.WellFormed`. -/
def CNFFormula.checkWF (φ : CNFFormula) : Bool :=
  φ.clauses.all (fun c => c.all (fun l => decide (l.var < φ.numVars)))

/-- `checkWF φ = true` iff `φ.WellFormed`. -/
theorem CNFFormula.checkWF_iff (φ : CNFFormula) :
    φ.checkWF = true ↔ φ.WellFormed := by
  simp [CNFFormula.checkWF, CNFFormula.WellFormed]

/-- Total literal occurrences across all clauses of `φ`. -/
def CNFFormula.totalLits (φ : CNFFormula) : Nat :=
  (φ.clauses.map List.length).sum

/-- Exact number of satisfying truth assignments in `{0, 1}^{φ.numVars}`. -/
def satCount (φ : CNFFormula) : Nat :=
  (Finset.univ.filter fun a : Fin (2 ^ φ.numVars) =>
    φ.eval (fun i => a.val.testBit i) = true).card

/-- `satCount φ` never exceeds `2 ^ φ.numVars`. -/
theorem satCount_le_two_pow (φ : CNFFormula) : satCount φ ≤ 2 ^ φ.numVars := by
  simpa [satCount] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin (2 ^ φ.numVars))))
      (p := fun a => φ.eval (fun i => a.val.testBit i) = true))

/-- Two truth assignments agreeing on `< φ.numVars` give the same value on a well-formed `φ`. -/
theorem CNFFormula.eval_congr {φ : CNFFormula} (hwf : φ.WellFormed)
    {α β : Nat → Bool} (h : ∀ i < φ.numVars, α i = β i) :
    φ.eval α = φ.eval β := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNFFormula.eval, Clause.eval, List.all_eq_true, List.any_eq_true]
  constructor
  · intro hall c hc
    obtain ⟨l, hl, hlt⟩ := hall c hc
    exact ⟨l, hl, by simpa [Lit.eval, h l.var (hwf c hc l hl)] using hlt⟩
  · intro hall c hc
    obtain ⟨l, hl, hlt⟩ := hall c hc
    exact ⟨l, hl, by simpa [Lit.eval, h l.var (hwf c hc l hl)] using hlt⟩

/-- Encode a single literal with variable index clamped to `n` (`neg :: encodeUnary (min var n)`). -/
def encodeLitBound (n : Nat) (l : Lit) : Word :=
  l.neg :: encodeUnary (min l.var n)

/-- Parse a single literal from the prefix of a word. -/
def parseLit : Word → Option (Lit × Word)
  | [] => none
  | neg :: rest =>
      match parseUnary rest with
      | some (v, rem) => some (⟨v, neg⟩, rem)
      | none => none

/-- Exact round-trip for `parseLit (encodeLitBound n l ++ rest)` when `l.var < n`. -/
theorem parseLit_encodeLitBound {n : Nat} {l : Lit} (hlt : l.var < n) (rest : Word) :
    parseLit (encodeLitBound n l ++ rest) = some (l, rest) := by
  simp [encodeLitBound, parseLit, Nat.min_eq_left (le_of_lt hlt)]

/-- Encode a clause by its unary length followed by clamped encoded literals. -/
def encodeClause (n : Nat) (c : Clause) : Word :=
  encodeUnary c.length ++ c.flatMap (encodeLitBound n)

/-- Parse `k` literals sequentially from a word. -/
def parseLits : Nat → Word → Option (List Lit × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs =>
      match parseLit xs with
      | some (l, rem) =>
          match parseLits k rem with
          | some (ls, rem') => some (l :: ls, rem')
          | none => none
      | none => none

/-- Exact round-trip for `parseLits c.length (c.flatMap (encodeLitBound n) ++ rest)` on valid vars. -/
theorem parseLits_encode {n : Nat} {c : Clause} (hc : ∀ l ∈ c, l.var < n) (rest : Word) :
    parseLits c.length (c.flatMap (encodeLitBound n) ++ rest) = some (c, rest) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseLits,
        parseLit_encodeLitBound (hc l (List.mem_cons_self ..)),
        ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))]

/-- Parse a single clause from a word prefix. -/
def parseClause (xs : Word) : Option (Clause × Word) :=
  match parseUnary xs with
  | some (k, rest) => parseLits k rest
  | none => none

/-- Exact round-trip for `parseClause (encodeClause n c ++ rest)` when every literal has `var < n`. -/
theorem parseClause_encodeClause {n : Nat} {c : Clause} (hc : ∀ l ∈ c, l.var < n) (rest : Word) :
    parseClause (encodeClause n c ++ rest) = some (c, rest) := by
  simp [encodeClause, List.append_assoc, parseClause, parseLits_encode hc]

/-- Parse `k` clauses sequentially from a word. -/
def parseClauses : Nat → Word → Option (List Clause × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs =>
      match parseClause xs with
      | some (c, rem) =>
          match parseClauses k rem with
          | some (cs, rem') => some (c :: cs, rem')
          | none => none
      | none => none

/-- Exact round-trip for `parseClauses cs.length (cs.flatMap (encodeClause n) ++ rest)`. -/
theorem parseClauses_encode {n : Nat} {cs : List Clause}
    (hcs : ∀ c ∈ cs, ∀ l ∈ c, l.var < n) (rest : Word) :
    parseClauses cs.length (cs.flatMap (encodeClause n) ++ rest) = some (cs, rest) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseClauses,
        parseClause_encodeClause (hcs c (List.mem_cons_self ..)),
        ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]

/-- Encode a `CNFFormula` into a self-delimiting binary word. -/
def encodeCNF (φ : CNFFormula) : Word :=
  encodeUnary φ.numVars ++ encodeUnary φ.clauses.length ++
    φ.clauses.flatMap (encodeClause φ.numVars)

/-- Parse a `CNFFormula` from the prefix of a word, enforcing `WellFormed`. -/
def parseCNFPrefix (xs : Word) : Option (CNFFormula × Word) :=
  match parseUnary xs with
  | some (n, r1) =>
      match parseUnary r1 with
      | some (m, r2) =>
          match parseClauses m r2 with
          | some (cs, rem) =>
              let φ : CNFFormula := ⟨n, cs⟩
              if φ.checkWF then some (φ, rem) else none
          | none => none
      | none => none
  | none => none

/-- Decode an entire binary word as a well-formed `CNFFormula`. -/
def decodeCNF (xs : Word) : Option CNFFormula :=
  match parseCNFPrefix xs with
  | some (φ, []) => some φ
  | _ => none

/-- Exact prefix round-trip for `parseCNFPrefix (encodeCNF φ ++ rest)` on well-formed `φ`. -/
theorem parseCNFPrefix_encodeCNF {φ : CNFFormula} (hwf : φ.WellFormed) (rest : Word) :
    parseCNFPrefix (encodeCNF φ ++ rest) = some (φ, rest) := by
  simp only [encodeCNF, List.append_assoc, parseCNFPrefix, parseUnary_encodeUnary,
    parseClauses_encode hwf]
  have hchk : φ.checkWF = true := (CNFFormula.checkWF_iff φ).mpr hwf
  simp [hchk]

/-- Exact round-trip `decodeCNF (encodeCNF φ) = some φ` for every well-formed `CNFFormula`. -/
theorem decodeCNF_encodeCNF {φ : CNFFormula} (hwf : φ.WellFormed) :
    decodeCNF (encodeCNF φ) = some φ := by
  have hp := parseCNFPrefix_encodeCNF hwf []
  simp only [List.append_nil] at hp
  simp [decodeCNF, hp]

/-- Length accounting helper for `parseLit`. -/
private theorem parseLit_length {xs rem : Word} {l : Lit} (h : parseLit xs = some (l, rem)) :
    2 + rem.length ≤ xs.length := by
  cases xs with
  | nil => simp [parseLit] at h
  | cons neg bs =>
      simp only [parseLit] at h
      cases hp : parseUnary bs with
      | none => simp [hp] at h
      | some p =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hlen := parseUnary_length hp
          simp only [List.length_cons]; omega

/-- Length accounting helper for `parseLits`. -/
private theorem parseLits_length {k : Nat} {xs rem : Word} {ls : List Lit}
    (h : parseLits k xs = some (ls, rem)) :
    2 * ls.length + rem.length ≤ xs.length := by
  induction k generalizing xs rem ls with
  | zero =>
      simp only [parseLits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | succ k ih =>
      simp only [parseLits] at h
      cases h1 : parseLit xs with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : parseLits k p1.2 with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hl1 := parseLit_length h1
              have hl2 := ih h2
              simp only [List.length_cons]; omega

/-- Length accounting helper for `parseClauses`. -/
private theorem parseClauses_length {m : Nat} {xs rem : Word} {cs : List Clause}
    (h : parseClauses m xs = some (cs, rem)) :
    cs.length + 2 * (cs.map List.length).sum + rem.length ≤ xs.length := by
  induction m generalizing xs rem cs with
  | zero =>
      simp only [parseClauses, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | succ m ih =>
      simp only [parseClauses] at h
      cases h1 : parseClause xs with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : parseClauses m p1.2 with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [parseClause] at h1
              cases hu : parseUnary xs with
              | none => simp [hu] at h1
              | some pu =>
                  simp only [hu] at h1
                  have hlu := parseUnary_length hu
                  have hll := parseLits_length h1
                  have hl2 := ih h2
                  simp only [List.length_cons, List.map_cons, List.sum_cons]
                  omega

/-- Every prefix-parsed `CNFFormula` is well-formed and fits inside the consumed word length. -/
theorem parseCNFPrefix_sound {xs rem : Word} {φ : CNFFormula}
    (h : parseCNFPrefix xs = some (φ, rem)) :
    φ.WellFormed ∧ φ.numVars + φ.clauses.length + φ.totalLits + rem.length ≤ xs.length := by
  simp only [parseCNFPrefix] at h
  cases h1 : parseUnary xs with
  | none => simp [h1] at h
  | some p1 =>
      simp only [h1] at h
      cases h2 : parseUnary p1.2 with
      | none => simp [h2] at h
      | some p2 =>
          simp only [h2] at h
          cases h3 : parseClauses p2.1 p2.2 with
          | none => simp [h3] at h
          | some p3 =>
              simp only [h3] at h
              split at h
              · rename_i hwf
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hl1 := parseUnary_length h1
                have hl2 := parseUnary_length h2
                have hl3 := parseClauses_length h3
                exact ⟨(CNFFormula.checkWF_iff _).mp hwf, by
                  unfold CNFFormula.totalLits; dsimp only; omega⟩
              · cases h

/-- Every decoded `CNFFormula` is well-formed and has `numVars + clauses.length + totalLits ≤ |xs|`. -/
theorem decodeCNF_sound {xs : Word} {φ : CNFFormula} (h : decodeCNF xs = some φ) :
    φ.WellFormed ∧ φ.numVars + φ.clauses.length + φ.totalLits ≤ xs.length := by
  simp only [decodeCNF] at h
  cases hp : parseCNFPrefix xs with
  | none => simp [hp] at h
  | some p =>
      cases p with
      | mk ψ rem =>
          cases rem with
          | nil =>
              simp only [hp, Option.some.injEq] at h
              subst h
              have hs := parseCNFPrefix_sound hp
              exact ⟨hs.1, by simpa using hs.2⟩
          | cons b bs => simp [hp] at h

/-- Unconditional quadratic bit-length upper bound for encoding any `CNFFormula`. -/
theorem encodeCNF_length_le (φ : CNFFormula) :
    (encodeCNF φ).length ≤
      4 * (φ.numVars + φ.clauses.length + φ.totalLits + 1) ^ 2 := by
  have hclause : ∀ c : Clause,
      (encodeClause φ.numVars c).length ≤ c.length + 1 + c.length * (φ.numVars + 2) := by
    intro c
    have hlits : (c.flatMap (encodeLitBound φ.numVars)).length ≤ c.length * (φ.numVars + 2) := by
      induction c with
      | nil => simp
      | cons l ls ih =>
          have hmin : min l.var φ.numVars ≤ φ.numVars := Nat.min_le_right _ _
          simp only [List.flatMap_cons, List.length_append, encodeLitBound, List.length_cons,
            encodeUnary_length, Nat.add_mul, Nat.one_mul]
          omega
    simp only [encodeClause, List.length_append, encodeUnary_length]
    omega
  have hflat : (φ.clauses.flatMap (encodeClause φ.numVars)).length ≤
      φ.clauses.length + φ.totalLits * (φ.numVars + 3) := by
    unfold CNFFormula.totalLits
    induction φ.clauses with
    | nil => simp
    | cons c cs ih =>
        have hc := hclause c
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
          List.sum_cons]
        nlinarith
  simp only [encodeCNF, List.length_append, encodeUnary_length]
  set S := φ.numVars + φ.clauses.length + φ.totalLits + 1
  have hS : 1 ≤ S := by omega
  have h1 : φ.totalLits * (φ.numVars + 3) ≤ (S - 1) * (S + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : φ.numVars + 1 + (φ.clauses.length + 1) + φ.clauses.length ≤ 2 * S := by omega
  have h3 : (S - 1) * (S + 2) + 2 * S ≤ 4 * S ^ 2 := by
    generalize S = s at hS ⊢
    cases s with
    | zero => omega
    | succ t => simp; nlinarith
  omega

/-- Encode a `THRESHOLD_SAT` instance `(φ, k)` as `encodeCNF φ ++ encodeBinNat k`. -/
def encodeThreshold (φ : CNFFormula) (k : Nat) : Word :=
  encodeCNF φ ++ encodeBinNat k

/-- Decode a `THRESHOLD_SAT` instance `(φ, k)` enforcing `φ.WellFormed`. -/
def decodeThreshold (xs : Word) : Option (CNFFormula × Nat) :=
  match parseCNFPrefix xs with
  | some (φ, rem) =>
      match parseBinNat rem with
      | some (k, []) => some (φ, k)
      | _ => none
  | none => none

/-- Exact round-trip `decodeThreshold (encodeThreshold φ k) = some (φ, k)`. -/
theorem decodeThreshold_encodeThreshold {φ : CNFFormula} (hwf : φ.WellFormed) (k : Nat) :
    decodeThreshold (encodeThreshold φ k) = some (φ, k) := by
  simp only [decodeThreshold, encodeThreshold, parseCNFPrefix_encodeCNF hwf]
  have hp := parseBinNat_encodeBinNat k []
  simp only [List.append_nil] at hp
  simp [hp]

/-- Every decoded `THRESHOLD_SAT` instance has a well-formed formula bounded by `|xs|`. -/
theorem decodeThreshold_sound {xs : Word} {φ : CNFFormula} {k : Nat}
    (h : decodeThreshold xs = some (φ, k)) :
    φ.WellFormed ∧ φ.numVars + φ.clauses.length + φ.totalLits ≤ xs.length := by
  simp only [decodeThreshold] at h
  cases hp : parseCNFPrefix xs with
  | none => simp [hp] at h
  | some p =>
      simp only [hp] at h
      cases hb : parseBinNat p.2 with
      | none => simp [hb] at h
      | some q =>
          cases q with
          | mk k' rem' =>
              cases rem' with
              | nil =>
                  simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hs := parseCNFPrefix_sound hp
                  exact ⟨hs.1, by omega⟩
              | cons b bs => simp [hb] at h

/-- Gate of an acyclic DAG Boolean circuit over wire indices `0 .. numInputs + gates.length - 1`. -/
inductive Gate where
  -- Copy primary input wire `idx`.
  | input (idx : Nat)
  -- Constant Boolean gate.
  | const (b : Bool)
  -- Logical negation of wire `a`.
  | not (a : Nat)
  -- Logical conjunction of wires `a` and `b`.
  | and (a b : Nat)
  -- Logical disjunction of wires `a` and `b`.
  | or (a b : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a single gate given the current wire-value environment `env`. -/
def Gate.eval (env : Nat → Bool) : Gate → Bool
  | .input idx => env idx
  | .const b => b
  | .not a => !(env a)
  | .and a b => env a && env b
  | .or a b => env a || env b

/-- A gate `g` is well-formed at wire index `bound` when all referenced wires are strictly `< bound`
(and any `.input idx` is `< numInputs`). -/
def Gate.WellFormed (numInputs bound : Nat) : Gate → Prop
  | .input idx => idx < numInputs ∧ idx < bound
  | .const _ => True
  | .not a => a < bound
  | .and a b => a < bound ∧ b < bound
  | .or a b => a < bound ∧ b < bound

/-- Evaluate a list of gates sequentially starting at wire index `idx`, updating the wire map. -/
def evalGatesEnv (inp : Nat → Bool) : List Gate → Nat → (Nat → Bool)
  | [], _ => inp
  | g :: gs, idx =>
      let val := g.eval inp
      evalGatesEnv (fun w => if w = idx then val else inp w) gs (idx + 1)

/-- Appending gate lists composes `evalGatesEnv`. -/
theorem evalGatesEnv_append (inp : Nat → Bool) (gs₁ gs₂ : List Gate) (idx : Nat) :
    evalGatesEnv inp (gs₁ ++ gs₂) idx =
      evalGatesEnv (evalGatesEnv inp gs₁ idx) gs₂ (idx + gs₁.length) := by
  induction gs₁ generalizing inp idx with
  | nil => simp [evalGatesEnv]
  | cons g gs ih =>
      simp only [List.cons_append, evalGatesEnv, List.length_cons, ih]
      congr 1; omega

/-- Later gates starting at `idx` never overwrite wire indices strictly `< idx`. -/
theorem evalGatesEnv_lt (inp : Nat → Bool) (gs : List Gate) (idx w : Nat) (hw : w < idx) :
    evalGatesEnv inp gs idx w = inp w := by
  induction gs generalizing inp idx with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalGatesEnv]
      rw [ih _ (idx + 1) (by omega)]
      simp [Nat.ne_of_lt hw]

/-- `Gate.eval` depends only on wire indices `< bound` for well-formed gates. -/
theorem Gate.eval_congr {numIn bound : Nat} {g : Gate} (hwf : g.WellFormed numIn bound)
    {e₁ e₂ : Nat → Bool} (h : ∀ u < bound, e₁ u = e₂ u) :
    g.eval e₁ = g.eval e₂ := by
  cases g with
  | input idx => exact h idx hwf.2
  | const b => rfl
  | not a => simp [Gate.eval, h a hwf]
  | and a b => simp [Gate.eval, h a hwf.1, h b hwf.2]
  | or a b => simp [Gate.eval, h a hwf.1, h b hwf.2]

/-- Acyclic DAG Boolean circuit with `numInputs` primary inputs and gate list `gates`. -/
structure BoolCirc where
  -- Number of primary Boolean input wires `0 .. numInputs - 1`.
  numInputs : Nat
  -- Topologically ordered internal gates at wire indices `numInputs + i`.
  gates : List Gate
  -- Designated output wire index `< numInputs + gates.length`.
  outWire : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a `BoolCirc`: every gate references strictly earlier wires and `outWire`
is in range. -/
def BoolCirc.WellFormed (C : BoolCirc) : Prop :=
  (∀ (i : Nat) (hi : i < C.gates.length),
    (C.gates[i]'hi).WellFormed C.numInputs (C.numInputs + i)) ∧
  C.outWire < C.numInputs + C.gates.length

/-- Wire-value map produced by evaluating `C` on input assignment `inp : Nat → Bool`. -/
def BoolCirc.wireEnv (C : BoolCirc) (inp : Nat → Bool) : Nat → Bool :=
  evalGatesEnv inp C.gates C.numInputs

/-- Output Boolean value of `C` on input assignment `inp : Nat → Bool`. -/
def BoolCirc.eval (C : BoolCirc) (inp : Nat → Bool) : Bool :=
  C.wireEnv inp C.outWire

/-- Number of input vectors in `Fin (2 ^ C.numInputs)` accepted by `C`. -/
def BoolCirc.accCount (C : BoolCirc) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ C.numInputs) =>
    C.eval (fun i => r.val.testBit i) = true).card

/-- Parsimonious Tseitin clauses enforcing `w ↔ g.eval α` for a single gate `g` at wire `w`. -/
def tseitinGateClauses (w : Nat) : Gate → List Clause
  | .input idx => [[Lit.negLit w, Lit.pos idx], [Lit.pos w, Lit.negLit idx]]
  | .const true => [[Lit.pos w]]
  | .const false => [[Lit.negLit w]]
  | .not a => [[Lit.negLit w, Lit.negLit a], [Lit.pos w, Lit.pos a]]
  | .and a b =>
      [[Lit.negLit w, Lit.pos a], [Lit.negLit w, Lit.pos b],
       [Lit.pos w, Lit.negLit a, Lit.negLit b]]
  | .or a b =>
      [[Lit.negLit a, Lit.pos w], [Lit.negLit b, Lit.pos w],
       [Lit.negLit w, Lit.pos a, Lit.pos b]]

/-- Collect Tseitin clauses for all gates in `gs` starting at wire index `idx`. -/
def tseitinGatesClauses : List Gate → Nat → List Clause
  | [], _ => []
  | g :: gs, idx => tseitinGateClauses idx g ++ tseitinGatesClauses gs (idx + 1)

/-- Parsimonious Tseitin CNF of circuit `C` asserting all gate equations and `outWire = true`. -/
def tseitinCNF (C : BoolCirc) : CNFFormula where
  numVars := C.numInputs + C.gates.length
  clauses := [Lit.pos C.outWire] :: tseitinGatesClauses C.gates C.numInputs

/-- Single-selector majority padding `padMajCNF φ₀ m`: adds one selector variable `s = φ₀.numVars`
and one padding clause so `satCount (padMajCNF φ₀ m) = satCount φ₀ + 2^{φ₀.numVars} - 2^{m - 1}`,
making `MAJ_SAT` hold iff `satCount φ₀ > 2^{m - 1}` whenever `1 ≤ m ≤ φ₀.numVars`. -/
def padMajCNF (φ₀ : CNFFormula) (m : Nat) : CNFFormula :=
  let s := φ₀.numVars
  let guarded := φ₀.clauses.map fun c => Lit.pos s :: c
  let padLits := (List.range (φ₀.numVars - (m - 1))).map fun j => Lit.pos (m - 1 + j)
  let padClause := Lit.negLit s :: padLits
  ⟨s + 1, guarded ++ [padClause]⟩

/-- Every Tseitin gate clause list has at most `3` clauses and `7` literals. -/
theorem tseitinGateClauses_size (w : Nat) (g : Gate) :
    (tseitinGateClauses w g).length ≤ 3 ∧
      ((tseitinGateClauses w g).map List.length).sum ≤ 7 := by
  cases g with
  | input _ => simp [tseitinGateClauses]
  | const b => cases b <;> simp [tseitinGateClauses]
  | not _ => simp [tseitinGateClauses]
  | and _ _ => simp [tseitinGateClauses]
  | or _ _ => simp [tseitinGateClauses]

/-- Linear clause and literal bounds on `tseitinGatesClauses`. -/
theorem tseitinGatesClauses_size (gs : List Gate) (idx : Nat) :
    (tseitinGatesClauses gs idx).length ≤ 3 * gs.length ∧
      ((tseitinGatesClauses gs idx).map List.length).sum ≤ 7 * gs.length := by
  induction gs generalizing idx with
  | nil => simp [tseitinGatesClauses]
  | cons g gs ih =>
      have h1 := tseitinGateClauses_size idx g
      have h2 := ih (idx + 1)
      simp only [tseitinGatesClauses, List.length_append, List.map_append, List.sum_append,
        List.length_cons]
      omega

/-- Clause and literal size bounds for `padMajCNF φ₀ m`. -/
theorem padMajCNF_size (φ₀ : CNFFormula) (m : Nat) :
    (padMajCNF φ₀ m).numVars = φ₀.numVars + 1 ∧
    (padMajCNF φ₀ m).clauses.length = φ₀.clauses.length + 1 ∧
    (padMajCNF φ₀ m).totalLits ≤ φ₀.totalLits + φ₀.clauses.length + φ₀.numVars + 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [padMajCNF]
  · unfold padMajCNF CNFFormula.totalLits
    simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, List.length_cons, List.length_map,
      List.length_range]
    have hmap : (φ₀.clauses.map (List.length ∘ fun c => Lit.pos φ₀.numVars :: c)).sum =
        (φ₀.clauses.map List.length).sum + φ₀.clauses.length := by
      induction φ₀.clauses with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, Function.comp_apply, List.length_cons, List.sum_cons, ih]
          omega
    rw [hmap]
    omega

/-! ### Section 2b: Composable Circuit-Builder Primitives -/

/-- Append a single gate to an accumulating gate list, returning `(newGates, outputWire)`. -/
def pushGate (numIn : Nat) (gs : List Gate) (g : Gate) : List Gate × Nat :=
  (gs ++ [g], numIn + gs.length)

/-- Build a linear-size circuit evaluating `natOfBits (r[off .. off + width - 1]) < bound`. -/
def buildLtCirc (numIn off : Nat) : Nat → Nat → List Gate → List Gate × Nat
  | 0, bound, gs => pushGate numIn gs (.const (decide (0 < bound)))
  | w + 1, bound, gs =>
      let pow := 2 ^ w
      let (gs1, bitW) :=
        if off + w < numIn then pushGate numIn gs (.input (off + w))
        else pushGate numIn gs (.const false)
      let (gs2, notBit) := pushGate numIn gs1 (.not bitW)
      if pow ≤ bound then
        let (gs3, subW) := buildLtCirc numIn off w (bound - pow) gs2
        pushGate numIn gs3 (.or notBit subW)
      else
        let (gs3, subW) := buildLtCirc numIn off w bound gs2
        pushGate numIn gs3 (.and notBit subW)

/-- Build a circuit evaluating a single literal over coin slice starting at `off` of length `len`. -/
def buildLitCirc (numIn off len : Nat) (l : Lit) (gs : List Gate) : List Gate × Nat :=
  let (gs1, baseW) :=
    if l.var < len ∧ off + l.var < numIn then pushGate numIn gs (.input (off + l.var))
    else pushGate numIn gs (.const false)
  if l.neg then pushGate numIn gs1 (.not baseW) else (gs1, baseW)

/-- Build a circuit evaluating a clause over coin slice starting at `off` of length `len`. -/
def buildClauseCirc (numIn off len : Nat) : Clause → List Gate → List Gate × Nat
  | [], gs => pushGate numIn gs (.const false)
  | l :: ls, gs =>
      let (gs1, w1) := buildLitCirc numIn off len l gs
      let (gs2, w2) := buildClauseCirc numIn off len ls gs1
      pushGate numIn gs2 (.or w1 w2)

/-- Build a circuit evaluating a list of clauses (conjunction) over coin slice `(off, len)`. -/
def buildClausesCirc (numIn off len : Nat) : List Clause → List Gate → List Gate × Nat
  | [], gs => pushGate numIn gs (.const true)
  | c :: cs, gs =>
      let (gs1, w1) := buildClauseCirc numIn off len c gs
      let (gs2, w2) := buildClausesCirc numIn off len cs gs1
      pushGate numIn gs2 (.and w1 w2)

/-- Build a circuit testing `∀ j < cnt, slice[start + j] = false`. -/
def buildAllFalseCirc (numIn off len start : Nat) : Nat → List Gate → List Gate × Nat
  | 0, gs => pushGate numIn gs (.const true)
  | cnt + 1, gs =>
      let j := start + cnt
      let (gs1, bitW) :=
        if j < len ∧ off + j < numIn then pushGate numIn gs (.input (off + j))
        else pushGate numIn gs (.const false)
      let (gs2, notBit) := pushGate numIn gs1 (.not bitW)
      let (gs3, restW) := buildAllFalseCirc numIn off len start cnt gs2
      pushGate numIn gs3 (.and notBit restW)

/-- Build a DP threshold row step: given previous row `prev` of length `thresh + 1` where
`prev[j]` computes `"at least j of previous wires are true"`, incorporate new wire `w` to
produce the next row of length `thresh + 1`. -/
def buildThreshStep (numIn : Nat) (w : Nat) (prev : List Nat) (gs : List Gate) :
    Nat → List Gate × List Nat
  | 0 =>
      let (gs1, tW) := pushGate numIn gs (.const true)
      (gs1, [tW])
  | j + 1 =>
      let (gs1, rowLo) := buildThreshStep numIn w prev gs j
      let prevJ := prev.getD j 0
      let prevJ1 := prev.getD (j + 1) 0
      let (gs2, andW) := pushGate numIn gs1 (.and w prevJ)
      let (gs3, orW) := pushGate numIn gs2 (.or andW prevJ1)
      (gs3, rowLo ++ [orW])

/-- Build the initial DP threshold row `[true, false, ..., false]` of length `thresh + 1`. -/
def buildThreshInit (numIn : Nat) (gs : List Gate) : Nat → List Gate × List Nat
  | 0 =>
      let (gs1, tW) := pushGate numIn gs (.const true)
      (gs1, [tW])
  | j + 1 =>
      let (gs1, rowLo) := buildThreshInit numIn gs j
      let (gs2, fW) := pushGate numIn gs1 (.const false)
      (gs2, rowLo ++ [fW])

/-- Fold a list of wire indices through the DP threshold circuit, returning the wire computing
`"at least thresh of ws are true"`. -/
def buildAtLeastCirc (numIn thresh : Nat) (ws : List Nat) (gs : List Gate) :
    List Gate × Nat :=
  let (gs0, row0) := buildThreshInit numIn gs thresh
  let (gsFinal, rowFinal) :=
    ws.foldl (fun (acc : List Gate × List Nat) w =>
      buildThreshStep numIn w acc.2 acc.1 thresh) (gs0, row0)
  (gsFinal, rowFinal.getD thresh 0)

/-! ### Section 2c: Executable DFA Helper -/

/-- Run a concrete finite-state transition table on an input word `x`. -/
def runDFATable (stepF stepT : List Nat) (accept : List Bool) (init : Nat) (x : Word) : Bool :=
  let finalState := x.foldl (fun st b => (if b then stepT else stepF).getD st 0) init
  accept.getD finalState false

/-! ## Section 3: Concrete Clocked `WordProg`, `WordTrans`, `ProbProg`, `ZPPProg`, `SpaceProg` -/

mutual

/-- Concrete, countable, clocked deterministic word/coin program AST.
Evaluates on `(x : Word, r : Word) → Bool` with explicit intrinsic step cost `steps`, explicit
working-space cost `space`, and uniform polynomial-size Boolean circuit compilation
`compileToCircuit`. -/
inductive WordProg where
  -- Constant Boolean output.
  | const (b : Bool)
  -- Read the `i`-th bit of the input word `x` (default `false`).
  | inBit (i : Nat)
  -- Read the `j`-th bit of the random/witness tape `r` (default `false`).
  | coinBit (j : Nat)
  -- Test whether `x.length ≤ k`.
  | inLenLe (k : Nat)
  -- Test exact equality `x = w`.
  | eqInput (w : Word)
  -- Run a concrete finite-state DFA transition table on `x`.
  | dfaInput (init : Nat) (stepF stepT : List Nat) (accept : List Bool)
  -- Logical negation of subprogram `p`.
  | not (p : WordProg)
  -- Logical conjunction of subprograms `p` and `q`.
  | and (p q : WordProg)
  -- Logical disjunction of subprograms `p` and `q`.
  | or (p q : WordProg)
  -- Conditional branch `if c then t else e`.
  | ite (c t e : WordProg)
  -- Drop the first `offPoly.eval x.length` bits of the coin tape before running `p`.
  | shiftCoinsPoly (offPoly : PolyBound) (p : WordProg)
  -- Restrict the coin tape to its first `kPoly.eval x.length` bits before running `p`.
  | takeCoinsPoly (kPoly : PolyBound) (p : WordProg)
  -- Test whether coin bits `start .. start + lenPoly.eval x.length - 1` are all `false`.
  | coinAllFalse (start : Nat) (lenPoly : PolyBound)
  -- Decode `x` as a `CNFFormula` `φ`, require `φ.numVars ≤ r.length`, and evaluate `φ` on `r`.
  | cnfEval
  -- Decode `x` as `(φ, k)`, require `φ.numVars + 1 ≤ r.length ∧ k < 2 ^ φ.numVars`, and run the
  -- exact threshold-padding test (`r[0] = false → φ(r[1..])`, `r[0] = true → nat(r[1..]) < 2^m - k`).
  | thresholdEval
  -- `OR`-amplification over `tPoly.eval x.length` disjoint coin blocks of length `rPoly.eval x.length`.
  | orRepeat (tPoly rPoly : PolyBound) (p : WordProg)
  -- `AND`-amplification over `tPoly.eval x.length` disjoint coin blocks of length `rPoly.eval x.length`.
  | andRepeat (tPoly rPoly : PolyBound) (p : WordProg)
  -- Majority amplification over `2 * kHalf.eval x.length + 1` disjoint coin blocks of length
  -- `rPoly.eval x.length`, accepting iff at least `kHalf.eval x.length + 1` blocks accept.
  | majRepeat (kHalf rPoly : PolyBound) (p : WordProg)
  -- Precompose `p` with a concrete clocked word transducer `f` on the input word `x`.
  | precomp (f : WordTrans) (p : WordProg)

/-- Concrete, countable, clocked polynomial-time word transducer AST (`Word → Word`). -/
inductive WordTrans where
  -- Identity transducer `x ↦ x`.
  | id
  -- Constant output word `x ↦ w`.
  | const (w : Word)
  -- Sequential composition `x ↦ g (f x)`.
  | comp (f g : WordTrans)
  -- Pairing transducer `x ↦ pairWord (f x) (g x)`.
  | pair (f g : WordTrans)
  -- First projection of `unpairWord x` (default `[]`).
  | fst
  -- Second projection of `unpairWord x` (default `[]`).
  | snd
  -- Conditional branch on deterministic `WordProg` `p` evaluated at `(x, [])`.
  | iteProg (p : WordProg) (t f : WordTrans)
  -- Map `MAJ_SAT` encoding `encodeCNF φ` to `THRESHOLD_SAT` encoding `(φ, 2^{m-1})`.
  | majToThreshold
  -- Parsimonious Cook–Levin / Tseitin compiler mapping `x` to `encodeCNF (padMajCNF (tseitinCNF C) m)`
  -- for probabilistic program `(p, rPoly)` with `m = max 1 (rPoly.eval x.length)`.
  | compileProbToMajSAT (p : WordProg) (rPoly : PolyBound)

end

mutual

/-- Executable Boolean semantics of `WordProg` on input `x` and coin/witness word `r`. -/
def WordProg.eval : WordProg → Word → Word → Bool
  | .const b, _, _ => b
  | .inBit i, x, _ => x.getD i false
  | .coinBit j, _, r => r.getD j false
  | .inLenLe k, x, _ => decide (x.length ≤ k)
  | .eqInput w, x, _ => decide (x = w)
  | .dfaInput init stepF stepT accept, x, _ => runDFATable stepF stepT accept init x
  | .not p, x, r => !(WordProg.eval p x r)
  | .and p q, x, r => WordProg.eval p x r && WordProg.eval q x r
  | .or p q, x, r => WordProg.eval p x r || WordProg.eval q x r
  | .ite c t e, x, r => if WordProg.eval c x r then WordProg.eval t x r else WordProg.eval e x r
  | .shiftCoinsPoly offPoly p, x, r => WordProg.eval p x (r.drop (offPoly.eval x.length))
  | .takeCoinsPoly kPoly p, x, r => WordProg.eval p x (r.take (kPoly.eval x.length))
  | .coinAllFalse start lenPoly, x, r =>
      (List.range (lenPoly.eval x.length)).all (fun j => !(r.getD (start + j) false))
  | .cnfEval, x, r =>
      match decodeCNF x with
      | some φ =>
          if φ.numVars ≤ r.length then φ.eval (fun i => r.getD i false) else false
      | none => false
  | .thresholdEval, x, r =>
      match decodeThreshold x with
      | some (φ, k) =>
          if φ.numVars + 1 ≤ r.length ∧ k < 2 ^ φ.numVars then
            if r.getD 0 false then
              decide (natOfBits ((r.drop 1).take φ.numVars) < 2 ^ φ.numVars - k)
            else
              φ.eval (fun i => r.getD (1 + i) false)
          else false
      | none => false
  | .orRepeat tPoly rPoly p, x, r =>
      let b := rPoly.eval x.length
      (List.range (tPoly.eval x.length)).any (fun i =>
        WordProg.eval p x ((r.drop (i * b)).take b))
  | .andRepeat tPoly rPoly p, x, r =>
      let b := rPoly.eval x.length
      (List.range (tPoly.eval x.length)).all (fun i =>
        WordProg.eval p x ((r.drop (i * b)).take b))
  | .majRepeat kHalf rPoly p, x, r =>
      let k := kHalf.eval x.length
      let b := rPoly.eval x.length
      let cnt := ((List.range (2 * k + 1)).filter (fun i =>
        WordProg.eval p x ((r.drop (i * b)).take b))).length
      decide (k + 1 ≤ cnt)
  | .precomp f p, x, r =>
      WordProg.eval p (WordTrans.eval f x) r
termination_by p _ _ => sizeOf p

/-- Compile `p : WordProg` on fixed input `x` and coin slice `(off, len)` inside `numIn` primary
coin wires into an acyclic gate list and output wire index. -/
def compileToGates : WordProg → Word → Nat → Nat → Nat → List Gate → List Gate × Nat
  | .const b, _, numIn, _, _, gs => pushGate numIn gs (.const b)
  | .inBit i, x, numIn, _, _, gs => pushGate numIn gs (.const (x.getD i false))
  | .coinBit j, _, numIn, off, len, gs =>
      if j < len ∧ off + j < numIn then pushGate numIn gs (.input (off + j))
      else pushGate numIn gs (.const false)
  | .inLenLe k, x, numIn, _, _, gs => pushGate numIn gs (.const (decide (x.length ≤ k)))
  | .eqInput w, x, numIn, _, _, gs => pushGate numIn gs (.const (decide (x = w)))
  | .dfaInput init stepF stepT accept, x, numIn, _, _, gs =>
      pushGate numIn gs (.const (runDFATable stepF stepT accept init x))
  | .not p, x, numIn, off, len, gs =>
      let (gs1, w1) := compileToGates p x numIn off len gs
      pushGate numIn gs1 (.not w1)
  | .and p q, x, numIn, off, len, gs =>
      let (gs1, w1) := compileToGates p x numIn off len gs
      let (gs2, w2) := compileToGates q x numIn off len gs1
      pushGate numIn gs2 (.and w1 w2)
  | .or p q, x, numIn, off, len, gs =>
      let (gs1, w1) := compileToGates p x numIn off len gs
      let (gs2, w2) := compileToGates q x numIn off len gs1
      pushGate numIn gs2 (.or w1 w2)
  | .ite c t e, x, numIn, off, len, gs =>
      let (gs1, wc) := compileToGates c x numIn off len gs
      let (gs2, wt) := compileToGates t x numIn off len gs1
      let (gs3, we) := compileToGates e x numIn off len gs2
      let (gs4, wnc) := pushGate numIn gs3 (.not wc)
      let (gs5, wct) := pushGate numIn gs4 (.and wc wt)
      let (gs6, wne) := pushGate numIn gs5 (.and wnc we)
      pushGate numIn gs6 (.or wct wne)
  | .shiftCoinsPoly offPoly p, x, numIn, off, len, gs =>
      let d := offPoly.eval x.length
      compileToGates p x numIn (off + d) (len - d) gs
  | .takeCoinsPoly kPoly p, x, numIn, off, len, gs =>
      let k := kPoly.eval x.length
      compileToGates p x numIn off (min k len) gs
  | .coinAllFalse start lenPoly, x, numIn, off, len, gs =>
      buildAllFalseCirc numIn off len start (lenPoly.eval x.length) gs
  | .cnfEval, x, numIn, off, len, gs =>
      match decodeCNF x with
      | some φ =>
          if φ.numVars ≤ len then buildClausesCirc numIn off len φ.clauses gs
          else pushGate numIn gs (.const false)
      | none => pushGate numIn gs (.const false)
  | .thresholdEval, x, numIn, off, len, gs =>
      match decodeThreshold x with
      | some (φ, k) =>
          if φ.numVars + 1 ≤ len ∧ k < 2 ^ φ.numVars then
            let (gs1, wb) :=
              if 0 < len ∧ off < numIn then pushGate numIn gs (.input off)
              else pushGate numIn gs (.const false)
            let (gs2, wlt) := buildLtCirc numIn (off + 1) φ.numVars (2 ^ φ.numVars - k) gs1
            let (gs3, wcnf) := buildClausesCirc numIn (off + 1) (len - 1) φ.clauses gs2
            let (gs4, wnb) := pushGate numIn gs3 (.not wb)
            let (gs5, wt) := pushGate numIn gs4 (.and wb wlt)
            let (gs6, wf) := pushGate numIn gs5 (.and wnb wcnf)
            pushGate numIn gs6 (.or wt wf)
          else pushGate numIn gs (.const false)
      | none => pushGate numIn gs (.const false)
  | .orRepeat tPoly rPoly p, x, numIn, off, len, gs =>
      let t := tPoly.eval x.length
      let b := rPoly.eval x.length
      let (gs0, acc0) := pushGate numIn gs (.const false)
      (List.range t).foldl (fun (acc : List Gate × Nat) i =>
        let (gsCur, wCur) := acc
        let (gs1, wi) := compileToGates p x numIn (off + i * b) (min b (len - i * b)) gsCur
        pushGate numIn gs1 (.or wCur wi)) (gs0, acc0)
  | .andRepeat tPoly rPoly p, x, numIn, off, len, gs =>
      let t := tPoly.eval x.length
      let b := rPoly.eval x.length
      let (gs0, acc0) := pushGate numIn gs (.const true)
      (List.range t).foldl (fun (acc : List Gate × Nat) i =>
        let (gsCur, wCur) := acc
        let (gs1, wi) := compileToGates p x numIn (off + i * b) (min b (len - i * b)) gsCur
        pushGate numIn gs1 (.and wCur wi)) (gs0, acc0)
  | .majRepeat kHalf rPoly p, x, numIn, off, len, gs =>
      let k := kHalf.eval x.length
      let b := rPoly.eval x.length
      let (gsAll, wiresRev) :=
        (List.range (2 * k + 1)).foldl (fun (acc : List Gate × List Nat) i =>
          let (gsCur, ws) := acc
          let (gs1, wi) := compileToGates p x numIn (off + i * b) (min b (len - i * b)) gsCur
          (gs1, wi :: ws)) (gs, [])
      buildAtLeastCirc numIn (k + 1) wiresRev.reverse gsAll
  | .precomp f p, x, numIn, off, len, gs =>
      compileToGates p (WordTrans.eval f x) numIn off len gs
termination_by p _ _ _ _ _ => sizeOf p

/-- Executable word-to-word semantics of `WordTrans`. -/
def WordTrans.eval : WordTrans → Word → Word
  | .id, x => x
  | .const w, _ => w
  | .comp f g, x => WordTrans.eval g (WordTrans.eval f x)
  | .pair f g, x => pairWord (WordTrans.eval f x) (WordTrans.eval g x)
  | .fst, x =>
      match unpairWord x with
      | some (a, _) => a
      | none => []
  | .snd, x =>
      match unpairWord x with
      | some (_, b) => b
      | none => []
  | .iteProg p t f, x =>
      if WordProg.eval p x [] then WordTrans.eval t x else WordTrans.eval f x
  | .majToThreshold, x =>
      match decodeCNF x with
      | some φ =>
          let k := if φ.numVars = 0 then 0 else 2 ^ (φ.numVars - 1)
          encodeThreshold φ k
      | none => encodeThreshold ⟨1, [[Lit.pos 0], [Lit.negLit 0]]⟩ 0
  | .compileProbToMajSAT p rPoly, x =>
      let m := max 1 (rPoly.eval x.length)
      let (gs, outW) := compileToGates p x m 0 m []
      let C : BoolCirc := ⟨m, gs, outW⟩
      encodeCNF (padMajCNF (tseitinCNF C) m)
termination_by f _ => sizeOf f

end

/-- Compile a `WordProg` on fixed input `x` and `m` coins into a standalone `BoolCirc`. -/
def compileToCircuit (p : WordProg) (x : Word) (m : Nat) : BoolCirc :=
  let (gs, outW) := compileToGates p x m 0 m []
  ⟨m, gs, outW⟩

/-- Parsimonious `MAJ_SAT` compiler formula for `(p, rPoly)` on input `x`. -/
def compilePPToMajCNF (p : WordProg) (rPoly : PolyBound) (x : Word) : CNFFormula :=
  let m := max 1 (rPoly.eval x.length)
  padMajCNF (tseitinCNF (compileToCircuit p x m)) m

/-- `WordTrans.eval (.compileProbToMajSAT p rPoly) x` equals `encodeCNF (compilePPToMajCNF p rPoly x)`. -/
theorem eval_compileProbToMajSAT (p : WordProg) (rPoly : PolyBound) (x : Word) :
    WordTrans.eval (.compileProbToMajSAT p rPoly) x =
      encodeCNF (compilePPToMajCNF p rPoly x) := by
  simp only [WordTrans.eval, compilePPToMajCNF, compileToCircuit]

mutual

/-- Intrinsic step count of `WordProg` on input `(x, r)`. -/
def WordProg.steps : WordProg → Word → Word → Nat
  | .const _, _, _ => 1
  | .inBit i, _, _ => i + 1
  | .coinBit j, _, _ => j + 1
  | .inLenLe _, x, _ => x.length + 1
  | .eqInput w, x, _ => x.length + w.length + 1
  | .dfaInput _ _ _ _, x, _ => x.length + 1
  | .not p, x, r => WordProg.steps p x r + 1
  | .and p q, x, r => WordProg.steps p x r + WordProg.steps q x r + 1
  | .or p q, x, r => WordProg.steps p x r + WordProg.steps q x r + 1
  | .ite c t e, x, r =>
      WordProg.steps c x r + WordProg.steps t x r + WordProg.steps e x r + 1
  | .shiftCoinsPoly offPoly p, x, r =>
      offPoly.eval x.length + WordProg.steps p x (r.drop (offPoly.eval x.length)) + 1
  | .takeCoinsPoly kPoly p, x, r =>
      kPoly.eval x.length + WordProg.steps p x (r.take (kPoly.eval x.length)) + 1
  | .coinAllFalse start lenPoly, x, _ => start + lenPoly.eval x.length + 1
  | .cnfEval, x, r => (x.length + 1) * (x.length + r.length + 1)
  | .thresholdEval, x, r => (x.length + 1) * (x.length + r.length + 1)
  | .orRepeat tPoly rPoly p, x, r =>
      let b := rPoly.eval x.length
      ((List.range (tPoly.eval x.length)).map (fun i =>
        WordProg.steps p x ((r.drop (i * b)).take b) + b + 1)).sum + 1
  | .andRepeat tPoly rPoly p, x, r =>
      let b := rPoly.eval x.length
      ((List.range (tPoly.eval x.length)).map (fun i =>
        WordProg.steps p x ((r.drop (i * b)).take b) + b + 1)).sum + 1
  | .majRepeat kHalf rPoly p, x, r =>
      let k := kHalf.eval x.length
      let b := rPoly.eval x.length
      ((List.range (2 * k + 1)).map (fun i =>
        WordProg.steps p x ((r.drop (i * b)).take b) + b + 1)).sum + 2 * k + 2
  | .precomp f p, x, r =>
      WordTrans.steps f x + WordProg.steps p (WordTrans.eval f x) r + 1
termination_by p _ _ => sizeOf p

/-- Intrinsic step count of `WordTrans` on input `x`. -/
def WordTrans.steps : WordTrans → Word → Nat
  | .id, x => x.length + 1
  | .const w, _ => w.length + 1
  | .comp f g, x => WordTrans.steps f x + WordTrans.steps g (WordTrans.eval f x) + 1
  | .pair f g, x =>
      WordTrans.steps f x + WordTrans.steps g x +
        2 * (WordTrans.eval f x).length + (WordTrans.eval g x).length + 2
  | .fst, x => x.length + 1
  | .snd, x => x.length + 1
  | .iteProg p t f, x =>
      WordProg.steps p x [] + WordTrans.steps t x + WordTrans.steps f x + 1
  | .majToThreshold, x => 6 * (x.length + 1) ^ 2 + 32
  | .compileProbToMajSAT p rPoly, x =>
      let φ := compilePPToMajCNF p rPoly x
      (encodeCNF φ).length + φ.numVars + φ.clauses.length + φ.totalLits + 1
termination_by f _ => sizeOf f

end

/-- Intrinsic working space of `WordProg` on `(x, r)`, never exceeding `steps`. -/
def WordProg.space (p : WordProg) (x r : Word) : Nat :=
  match p with
  | .const _ => 1
  | .inBit _ => 1
  | .coinBit _ => 1
  | .inLenLe _ => 1
  | .eqInput _ => 1
  | .dfaInput _ _ _ _ => 1
  | .not q => q.space x r + 1
  | .and q₁ q₂ => max (q₁.space x r) (q₂.space x r) + 1
  | .or q₁ q₂ => max (q₁.space x r) (q₂.space x r) + 1
  | .ite c t e => max (c.space x r) (max (t.space x r) (e.space x r)) + 1
  | .shiftCoinsPoly offPoly q => q.space x (r.drop (offPoly.eval x.length)) + 1
  | .takeCoinsPoly kPoly q => q.space x (r.take (kPoly.eval x.length)) + 1
  | .coinAllFalse _ _ => 1
  | .cnfEval => x.length + 1
  | .thresholdEval => x.length + 1
  | .orRepeat tPoly rPoly q =>
      let b := rPoly.eval x.length
      ((List.range (tPoly.eval x.length)).map (fun i =>
        q.space x ((r.drop (i * b)).take b))).foldl max 0 + 1
  | .andRepeat tPoly rPoly q =>
      let b := rPoly.eval x.length
      ((List.range (tPoly.eval x.length)).map (fun i =>
        q.space x ((r.drop (i * b)).take b))).foldl max 0 + 1
  | .majRepeat kHalf rPoly q =>
      let k := kHalf.eval x.length
      let b := rPoly.eval x.length
      ((List.range (2 * k + 1)).map (fun i =>
        q.space x ((r.drop (i * b)).take b))).foldl max 0 + 2 * k + 2
  | .precomp f q =>
      (WordTrans.eval f x).length + q.space (WordTrans.eval f x) r + 1

/-- Helper: folding `max` over a list is bounded by its sum. -/
private theorem foldl_max_le_sum (xs : List Nat) (acc : Nat) :
    xs.foldl max acc ≤ acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, List.sum_cons]
      have h := ih (max acc a)
      omega

/-- Helper: sum of mapped elements bounded pointwise by `M` is at most `xs.length * M`. -/
private theorem list_sum_map_le {α : Type*} (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ a ∈ xs, f a ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have ha := h a (List.mem_cons_self ..)
      have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Gate-count growth of `buildLtCirc`. -/
private theorem buildLtCirc_len (numIn off w bound : Nat) (gs : List Gate) :
    (buildLtCirc numIn off w bound gs).1.length ≤ gs.length + 3 * w + 1 := by
  induction w generalizing bound gs with
  | zero => simp [buildLtCirc, pushGate]
  | succ w ih =>
      simp only [buildLtCirc]
      set p1 := if off + w < numIn then pushGate numIn gs (.input (off + w))
        else pushGate numIn gs (.const false)
      have hp1 : p1.1.length = gs.length + 1 := by
        dsimp only [p1]; split_ifs <;> simp [pushGate]
      set p2 := pushGate numIn p1.1 (.not p1.2)
      have hp2 : p2.1.length = gs.length + 2 := by
        simp [p2, pushGate, hp1]
      split_ifs
      · have h := ih (bound - 2 ^ w) p2.1
        simp only [pushGate, List.length_append, List.length_cons, List.length_nil] at h ⊢; omega
      · have h := ih bound p2.1
        simp only [pushGate, List.length_append, List.length_cons, List.length_nil] at h ⊢; omega

/-- Gate-count growth of `buildLitCirc`. -/
private theorem buildLitCirc_len (numIn off len : Nat) (l : Lit) (gs : List Gate) :
    (buildLitCirc numIn off len l gs).1.length ≤ gs.length + 2 := by
  unfold buildLitCirc
  split_ifs <;> simp [pushGate]

/-- Gate-count growth of `buildClauseCirc`. -/
private theorem buildClauseCirc_len (numIn off len : Nat) (c : Clause) (gs : List Gate) :
    (buildClauseCirc numIn off len c gs).1.length ≤ gs.length + 3 * c.length + 1 := by
  induction c generalizing gs with
  | nil => simp [buildClauseCirc, pushGate]
  | cons l ls ih =>
      simp only [buildClauseCirc, pushGate, List.length_append, List.length_cons, List.length_nil]
      have h1 := buildLitCirc_len numIn off len l gs
      have h2 := ih (buildLitCirc numIn off len l gs).1
      omega

/-- Gate-count growth of `buildClausesCirc`. -/
private theorem buildClausesCirc_len (numIn off len : Nat) (cs : List Clause) (gs : List Gate) :
    (buildClausesCirc numIn off len cs gs).1.length ≤
      gs.length + 2 * cs.length + 3 * (cs.map List.length).sum + 1 := by
  induction cs generalizing gs with
  | nil => simp [buildClausesCirc, pushGate]
  | cons c cs ih =>
      simp only [buildClausesCirc, pushGate, List.length_append, List.length_cons, List.length_nil,
        List.map_cons, List.sum_cons]
      have h1 := buildClauseCirc_len numIn off len c gs
      have h2 := ih (buildClauseCirc numIn off len c gs).1
      omega

/-- Gate-count growth of `buildAllFalseCirc`. -/
private theorem buildAllFalseCirc_len (numIn off len start cnt : Nat) (gs : List Gate) :
    (buildAllFalseCirc numIn off len start cnt gs).1.length ≤ gs.length + 3 * cnt + 1 := by
  induction cnt generalizing gs with
  | zero => simp [buildAllFalseCirc, pushGate]
  | succ cnt ih =>
      simp only [buildAllFalseCirc]
      set p1 := if start + cnt < len ∧ off + (start + cnt) < numIn then
        pushGate numIn gs (.input (off + (start + cnt)))
        else pushGate numIn gs (.const false)
      have hp1 : p1.1.length = gs.length + 1 := by
        dsimp only [p1]; split_ifs <;> simp [pushGate]
      set p2 := pushGate numIn p1.1 (.not p1.2)
      have hp2 : p2.1.length = gs.length + 2 := by
        simp [p2, pushGate, hp1]
      have h := ih p2.1
      simp only [pushGate, List.length_append, List.length_cons, List.length_nil] at h ⊢; omega

/-- Gate-count growth of `buildThreshInit`. -/
private theorem buildThreshInit_len (numIn thresh : Nat) (gs : List Gate) :
    (buildThreshInit numIn gs thresh).1.length = gs.length + thresh + 1 := by
  induction thresh generalizing gs with
  | zero => simp [buildThreshInit, pushGate]
  | succ j ih =>
      simp only [buildThreshInit, pushGate, List.length_append, List.length_cons, List.length_nil,
        ih]
      omega

/-- Gate-count growth of `buildThreshStep`. -/
private theorem buildThreshStep_len (numIn w : Nat) (prev : List Nat) (thresh : Nat)
    (gs : List Gate) :
    (buildThreshStep numIn w prev gs thresh).1.length = gs.length + 2 * thresh + 1 := by
  induction thresh generalizing gs with
  | zero => simp [buildThreshStep, pushGate]
  | succ j ih =>
      simp only [buildThreshStep, pushGate, List.length_append, List.length_cons, List.length_nil,
        ih]
      omega

/-- Gate-count growth of `buildAtLeastCirc`. -/
private theorem buildAtLeastCirc_len (numIn thresh : Nat) (ws : List Nat) (gs : List Gate) :
    (buildAtLeastCirc numIn thresh ws gs).1.length =
      gs.length + thresh + 1 + ws.length * (2 * thresh + 1) := by
  unfold buildAtLeastCirc
  have hfold : ∀ (ls : List Nat) (initGs : List Gate) (initRow : List Nat),
      (ls.foldl (fun (acc : List Gate × List Nat) w =>
        buildThreshStep numIn w acc.2 acc.1 thresh) (initGs, initRow)).1.length =
        initGs.length + ls.length * (2 * thresh + 1) := by
    intro ls
    induction ls with
    | nil => intro _ _; simp
    | cons w ls ih =>
        intro initGs initRow
        simp only [List.foldl_cons, List.length_cons]
        rw [ih, buildThreshStep_len]
        ring
  rw [hfold, buildThreshInit_len]

/-- Auxiliary polynomial-composition inequality: `(c * (n + 1)^k + m + 1)^d` is bounded by a
single polynomial in `n + m + 1`. -/
private theorem poly_sub_bound {c k d n m : Nat} :
    (c * (n + 1) ^ k + m + 1) ^ d ≤ (c + 1) ^ d * (n + m + 1) ^ ((k + 1) * d) := by
  have hnm : 1 ≤ n + m + 1 := by omega
  have h1 : (n + 1) ^ k ≤ (n + m + 1) ^ (k + 1) :=
    le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right hnm (Nat.le_succ k))
  have h2 : m + 1 ≤ (n + m + 1) ^ (k + 1) := by
    have hp : (n + m + 1) ^ 1 ≤ (n + m + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right hnm (by omega)
    simp only [Nat.pow_one] at hp; omega
  have hbase : c * (n + 1) ^ k + m + 1 ≤ (c + 1) * (n + m + 1) ^ (k + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_left c h1
    omega
  calc (c * (n + 1) ^ k + m + 1) ^ d
      ≤ ((c + 1) * (n + m + 1) ^ (k + 1)) ^ d := Nat.pow_le_pow_left hbase d
    _ = (c + 1) ^ d * (n + m + 1) ^ ((k + 1) * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]

/-- Well-formedness predicate on a gate list accumulated starting from `numIn` inputs. -/
def GatesWF (numIn : Nat) (gs : List Gate) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).WellFormed numIn (numIn + i)

/-- Every `WordTrans` produces an output word no longer than its step count. -/
theorem WordTrans.eval_length_le_steps (f : WordTrans) (x : Word) :
    (WordTrans.eval f x).length ≤ WordTrans.steps f x := by
  cases f with
  | id => simp [WordTrans.eval, WordTrans.steps]
  | const w => simp [WordTrans.eval, WordTrans.steps]
  | comp f₁ f₂ =>
      simp only [WordTrans.eval, WordTrans.steps]
      have := WordTrans.eval_length_le_steps f₂ (WordTrans.eval f₁ x); omega
  | pair f₁ f₂ =>
      simp only [WordTrans.eval, WordTrans.steps, pairWord_length]; omega
  | fst =>
      simp only [WordTrans.eval, WordTrans.steps]
      cases hu : unpairWord x with
      | none => simp
      | some ab =>
          simp only [unpairWord] at hu
          cases hp : parseUnary x with
          | none => simp [hp] at hu
          | some p =>
              simp only [hp] at hu
              split at hu
              · simp only [Option.some.injEq] at hu
                rcases hu with rfl
                have := parseUnary_length hp; simp only [List.length_take]; omega
              · cases hu
  | snd =>
      simp only [WordTrans.eval, WordTrans.steps]
      cases hu : unpairWord x with
      | none => simp
      | some ab =>
          simp only [unpairWord] at hu
          cases hp : parseUnary x with
          | none => simp [hp] at hu
          | some p =>
              simp only [hp] at hu
              split at hu
              · simp only [Option.some.injEq] at hu
                rcases hu with rfl
                have := parseUnary_length hp; simp only [List.length_drop]; omega
              · cases hu
  | iteProg c t f' =>
      simp only [WordTrans.eval, WordTrans.steps]
      split_ifs
      · have := WordTrans.eval_length_le_steps t x; omega
      · have := WordTrans.eval_length_le_steps f' x; omega
  | majToThreshold =>
      simp only [WordTrans.eval, WordTrans.steps]
      cases hdec : decodeCNF x with
      | none =>
          have hconst : (encodeThreshold ⟨1, [[Lit.pos 0], [Lit.negLit 0]]⟩ 0).length = 14 := by
            decide
          rw [hconst]; nlinarith
      | some φ =>
          have ⟨_, hsize⟩ := decodeCNF_sound hdec
          have hcnf := encodeCNF_length_le φ
          simp only [encodeThreshold, List.length_append, encodeBinNat, encodeUnary_length]
          have hklen : (binBitsOfNat (if φ.numVars = 0 then 0 else 2 ^ (φ.numVars - 1))).length ≤
              φ.numVars := by
            split_ifs with h0
            · simp [binBitsOfNat]
            · exact binBitsOfNat_length_le (Nat.pow_lt_pow_right (by omega) (by omega))
          have hS : φ.numVars + φ.clauses.length + φ.totalLits + 1 ≤ x.length + 1 := by omega
          have hS2 : (φ.numVars + φ.clauses.length + φ.totalLits + 1) ^ 2 ≤ (x.length + 1) ^ 2 :=
            Nat.pow_le_pow_left hS 2
          nlinarith
  | compileProbToMajSAT p rPoly =>
      simp only [WordTrans.steps, eval_compileProbToMajSAT]; omega
termination_by sizeOf f

/-- Helper bounding `foldl max` over repeated subprogram spaces by the corresponding step sum. -/
private theorem repeat_space_le_steps (b : Nat) (fS fT : Nat → Nat)
    (hle : ∀ i, fS i ≤ fT i) (ls : List Nat) :
    (ls.map fS).foldl max 0 ≤ (ls.map fun i => fT i + b + 1).sum := by
  have h2 : (ls.map fS).sum ≤ (ls.map fun i => fT i + b + 1).sum := by
    induction ls with
    | nil => simp
    | cons i is ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hle i; omega
  have h1 := foldl_max_le_sum (ls.map fS) 0
  omega

/-- Every `WordProg` uses working space bounded by its own step count. -/
theorem WordProg.space_le_steps (p : WordProg) (x r : Word) :
    p.space x r ≤ p.steps x r := by
  cases p with
  | const _ | inBit _ | coinBit _ | inLenLe _ | eqInput _ | dfaInput _ _ _ _ | coinAllFalse _ _ =>
      simp [WordProg.space, WordProg.steps]
  | not q =>
      simp only [WordProg.space, WordProg.steps]
      have := WordProg.space_le_steps q x r; omega
  | and q₁ q₂ | or q₁ q₂ =>
      simp only [WordProg.space, WordProg.steps]
      have := WordProg.space_le_steps q₁ x r
      have := WordProg.space_le_steps q₂ x r; omega
  | ite c t e =>
      simp only [WordProg.space, WordProg.steps]
      have := WordProg.space_le_steps c x r
      have := WordProg.space_le_steps t x r
      have := WordProg.space_le_steps e x r; omega
  | shiftCoinsPoly offPoly q =>
      simp only [WordProg.space, WordProg.steps]
      have := WordProg.space_le_steps q x (r.drop (offPoly.eval x.length)); omega
  | takeCoinsPoly kPoly q =>
      simp only [WordProg.space, WordProg.steps]
      have := WordProg.space_le_steps q x (r.take (kPoly.eval x.length)); omega
  | cnfEval | thresholdEval =>
      simp only [WordProg.space, WordProg.steps]; nlinarith
  | orRepeat tPoly rPoly q | andRepeat tPoly rPoly q =>
      simp only [WordProg.space, WordProg.steps]
      have := repeat_space_le_steps (rPoly.eval x.length)
        (fun i => q.space x ((r.drop (i * rPoly.eval x.length)).take (rPoly.eval x.length)))
        (fun i => q.steps x ((r.drop (i * rPoly.eval x.length)).take (rPoly.eval x.length)))
        (fun i => WordProg.space_le_steps q x _) (List.range (tPoly.eval x.length))
      omega
  | majRepeat kHalf rPoly q =>
      simp only [WordProg.space, WordProg.steps]
      have := repeat_space_le_steps (rPoly.eval x.length)
        (fun i => q.space x ((r.drop (i * rPoly.eval x.length)).take (rPoly.eval x.length)))
        (fun i => q.steps x ((r.drop (i * rPoly.eval x.length)).take (rPoly.eval x.length)))
        (fun i => WordProg.space_le_steps q x _) (List.range (2 * kHalf.eval x.length + 1))
      omega
  | precomp f q =>
      simp only [WordProg.space, WordProg.steps]
      have := WordTrans.eval_length_le_steps f x
      have := WordProg.space_le_steps q (WordTrans.eval f x) r
      omega
termination_by sizeOf p

/-- Polynomial step-count and circuit-size bound predicate for `WordProg`. -/
private def PolyProgBound (p : WordProg) : Prop :=
  ∃ c k : Nat,
    (∀ x r : Word, p.steps x r ≤ c * (x.length + r.length + 1) ^ k) ∧
    (∀ (x : Word) (numIn off len : Nat) (gs : List Gate),
      (compileToGates p x numIn off len gs).1.length ≤
        gs.length + c * (x.length + 1) ^ k)

/-- Polynomial step-count and output-length bound predicate for `WordTrans`. -/
private def PolyTransBound (f : WordTrans) : Prop :=
  ∃ c k : Nat, ∀ x : Word,
    f.steps x ≤ c * (x.length + 1) ^ k ∧
    (f.eval x).length ≤ c * (x.length + 1) ^ k

/-- Polynomial bound for `.not q`. -/
private theorem polyBound_not {q : WordProg} (hq : PolyProgBound q) :
    PolyProgBound (.not q) := by
  obtain ⟨c, k, hs, hg⟩ := hq
  refine ⟨c + 1, k, fun x r => ?_, fun x numIn off len gs => ?_⟩
  · simp only [WordProg.steps]
    have h1 := hs x r
    have hp1 : 1 ≤ (x.length + r.length + 1) ^ k := Nat.one_le_pow k _ (by omega)
    nlinarith
  · simp only [compileToGates, pushGate, List.length_append, List.length_cons, List.length_nil]
    have h1 := hg x numIn off len gs
    have hp1 : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ (by omega)
    nlinarith

/-- Polynomial bound for `.and q₁ q₂`. -/
private theorem polyBound_and {q₁ q₂ : WordProg}
    (h₁ : PolyProgBound q₁) (h₂ : PolyProgBound q₂) :
    PolyProgBound (.and q₁ q₂) := by
  obtain ⟨c₁, k₁, hs₁, hg₁⟩ := h₁
  obtain ⟨c₂, k₂, hs₂, hg₂⟩ := h₂
  refine ⟨c₁ + c₂ + 1, max k₁ k₂, fun x r => ?_, fun x numIn off len gs => ?_⟩
  · simp only [WordProg.steps]
    have h1 := hs₁ x r; have h2 := hs₂ x r
    have hp1 := Nat.pow_le_pow_right (n := x.length + r.length + 1) (by omega) (le_max_left k₁ k₂)
    have hp2 := Nat.pow_le_pow_right (n := x.length + r.length + 1) (by omega) (le_max_right k₁ k₂)
    have hp0 : 1 ≤ (x.length + r.length + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [compileToGates, pushGate, List.length_append, List.length_cons, List.length_nil]
    have h1 := hg₁ x numIn off len gs
    have h2 := hg₂ x numIn off len (compileToGates q₁ x numIn off len gs).1
    have hp1 := Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left k₁ k₂)
    have hp2 := Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_right k₁ k₂)
    have hp0 : 1 ≤ (x.length + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- Polynomial bound for `.or q₁ q₂`. -/
private theorem polyBound_or {q₁ q₂ : WordProg}
    (h₁ : PolyProgBound q₁) (h₂ : PolyProgBound q₂) :
    PolyProgBound (.or q₁ q₂) := by
  obtain ⟨c₁, k₁, hs₁, hg₁⟩ := h₁
  obtain ⟨c₂, k₂, hs₂, hg₂⟩ := h₂
  refine ⟨c₁ + c₂ + 1, max k₁ k₂, fun x r => ?_, fun x numIn off len gs => ?_⟩
  · simp only [WordProg.steps]
    have h1 := hs₁ x r; have h2 := hs₂ x r
    have hp1 := Nat.pow_le_pow_right (n := x.length + r.length + 1) (by omega) (le_max_left k₁ k₂)
    have hp2 := Nat.pow_le_pow_right (n := x.length + r.length + 1) (by omega) (le_max_right k₁ k₂)
    have hp0 : 1 ≤ (x.length + r.length + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [compileToGates, pushGate, List.length_append, List.length_cons, List.length_nil]
    have h1 := hg₁ x numIn off len gs
    have h2 := hg₂ x numIn off len (compileToGates q₁ x numIn off len gs).1
    have hp1 := Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left k₁ k₂)
    have hp2 := Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_right k₁ k₂)
    have hp0 : 1 ≤ (x.length + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- Polynomial bound for `.ite c t e`. -/
private theorem polyBound_ite {c t e : WordProg}
    (hc : PolyProgBound c) (ht : PolyProgBound t) (he : PolyProgBound e) :
    PolyProgBound (.ite c t e) := by
  obtain ⟨c₁, k₁, hs₁, hg₁⟩ := hc
  obtain ⟨c₂, k₂, hs₂, hg₂⟩ := ht
  obtain ⟨c₃, k₃, hs₃, hg₃⟩ := he
  set K := max k₁ (max k₂ k₃)
  refine ⟨c₁ + c₂ + c₃ + 4, K, fun x r => ?_, fun x numIn off len gs => ?_⟩
  · simp only [WordProg.steps]
    have h1 := hs₁ x r; have h2 := hs₂ x r; have h3 := hs₃ x r
    have hp1 := Nat.pow_le_pow_right (n := x.length + r.length + 1) (by omega)
      (le_max_left k₁ (max k₂ k₃))
    have hp2 := Nat.pow_le_pow_right (n := x.length + r.length + 1) (by omega)
      (le_trans (le_max_left k₂ k₃) (le_max_right k₁ _))
    have hp3 := Nat.pow_le_pow_right (n := x.length + r.length + 1) (by omega)
      (le_trans (le_max_right k₂ k₃) (le_max_right k₁ _))
    have hp0 : 1 ≤ (x.length + r.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [compileToGates, pushGate, List.length_append, List.length_cons, List.length_nil]
    have h1 := hg₁ x numIn off len gs
    have h2 := hg₂ x numIn off len (compileToGates c x numIn off len gs).1
    have h3 := hg₃ x numIn off len
      (compileToGates t x numIn off len (compileToGates c x numIn off len gs).1).1
    have hp1 := Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left k₁ (max k₂ k₃))
    have hp2 := Nat.pow_le_pow_right (n := x.length + 1) (by omega)
      (le_trans (le_max_left k₂ k₃) (le_max_right k₁ _))
    have hp3 := Nat.pow_le_pow_right (n := x.length + 1) (by omega)
      (le_trans (le_max_right k₂ k₃) (le_max_right k₁ _))
    have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- Polynomial bound for `.shiftCoinsPoly offPoly q`. -/
private theorem polyBound_shiftCoins (offPoly : PolyBound) {q : WordProg}
    (hq : PolyProgBound q) : PolyProgBound (.shiftCoinsPoly offPoly q) := by
  obtain ⟨c, k, hs, hg⟩ := hq
  refine ⟨offPoly.coeff + c + 1, max offPoly.deg k, fun x r => ?_,
    fun x numIn off len gs => ?_⟩
  · simp only [WordProg.steps]
    have h1 := hs x (r.drop (offPoly.eval x.length))
    have hdrop : (r.drop (offPoly.eval x.length)).length ≤ r.length := by simp
    have h1' : q.steps x (r.drop (offPoly.eval x.length)) ≤
        c * (x.length + r.length + 1) ^ k :=
      le_trans h1 (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
    have hp1 : (x.length + 1) ^ offPoly.deg ≤
        (x.length + r.length + 1) ^ max offPoly.deg k :=
      le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hoff : offPoly.eval x.length ≤
        offPoly.coeff * (x.length + r.length + 1) ^ max offPoly.deg k :=
      Nat.mul_le_mul_left _ hp1
    have hp2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_right (n := x.length + r.length + 1)
      (by omega) (le_max_right offPoly.deg k))
    have hp0 : 1 ≤ (x.length + r.length + 1) ^ max offPoly.deg k := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [compileToGates]
    have h1 := hg x numIn (off + offPoly.eval x.length) (len - offPoly.eval x.length) gs
    have hp2 := Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_right offPoly.deg k))
    have hc : c * (x.length + 1) ^ max offPoly.deg k ≤
        (offPoly.coeff + c + 1) * (x.length + 1) ^ max offPoly.deg k :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Polynomial bound for `.takeCoinsPoly kPoly q`. -/
private theorem polyBound_takeCoins (kPoly : PolyBound) {q : WordProg}
    (hq : PolyProgBound q) : PolyProgBound (.takeCoinsPoly kPoly q) := by
  obtain ⟨c, k, hs, hg⟩ := hq
  refine ⟨kPoly.coeff + c + 1, max kPoly.deg k, fun x r => ?_,
    fun x numIn off len gs => ?_⟩
  · simp only [WordProg.steps]
    have h1 := hs x (r.take (kPoly.eval x.length))
    have htake : (r.take (kPoly.eval x.length)).length ≤ r.length := by simp
    have h1' : q.steps x (r.take (kPoly.eval x.length)) ≤
        c * (x.length + r.length + 1) ^ k :=
      le_trans h1 (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
    have hp1 : (x.length + 1) ^ kPoly.deg ≤
        (x.length + r.length + 1) ^ max kPoly.deg k :=
      le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hk : kPoly.eval x.length ≤
        kPoly.coeff * (x.length + r.length + 1) ^ max kPoly.deg k :=
      Nat.mul_le_mul_left _ hp1
    have hp2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_right (n := x.length + r.length + 1)
      (by omega) (le_max_right kPoly.deg k))
    have hp0 : 1 ≤ (x.length + r.length + 1) ^ max kPoly.deg k := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [compileToGates]
    have h1 := hg x numIn off (min (kPoly.eval x.length) len) gs
    have hp2 := Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_right kPoly.deg k))
    have hc : c * (x.length + 1) ^ max kPoly.deg k ≤
        (kPoly.coeff + c + 1) * (x.length + 1) ^ max kPoly.deg k :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Polynomial bound for `.cnfEval`. -/
private theorem polyBound_cnfEval : PolyProgBound .cnfEval := by
  refine ⟨6, 2, fun x r => by simp only [WordProg.steps]; nlinarith,
    fun x numIn off len gs => ?_⟩
  simp only [compileToGates]
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  cases hdec : decodeCNF x with
  | none =>
      simp only [pushGate, List.length_append, List.length_cons, List.length_nil]
      omega
  | some φ =>
      dsimp only
      split_ifs
      · have ⟨_, hsize⟩ := decodeCNF_sound hdec
        have h1 := buildClausesCirc_len numIn off len φ.clauses gs
        unfold CNFFormula.totalLits at hsize
        omega
      · simp only [pushGate, List.length_append, List.length_cons, List.length_nil]
        omega

/-- Polynomial bound for `.thresholdEval`. -/
private theorem polyBound_thresholdEval : PolyProgBound .thresholdEval := by
  refine ⟨12, 2, fun x r => by simp only [WordProg.steps]; nlinarith,
    fun x numIn off len gs => ?_⟩
  simp only [compileToGates]
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  cases hdec : decodeThreshold x with
  | none =>
      simp only [pushGate, List.length_append, List.length_cons, List.length_nil]
      omega
  | some pk =>
      rcases pk with ⟨φ, k⟩
      dsimp only
      split_ifs with hcond hbit
      · have ⟨_, hsize⟩ := decodeThreshold_sound hdec
        have h2 := buildLtCirc_len numIn (off + 1) φ.numVars (2 ^ φ.numVars - k)
          (gs ++ [Gate.input off])
        have h3 := buildClausesCirc_len numIn (off + 1) (len - 1) φ.clauses
          (buildLtCirc numIn (off + 1) φ.numVars (2 ^ φ.numVars - k)
            (gs ++ [Gate.input off])).1
        simp only [pushGate, List.length_append, List.length_cons, List.length_nil] at h2 h3 ⊢
        unfold CNFFormula.totalLits at hsize
        omega
      · have ⟨_, hsize⟩ := decodeThreshold_sound hdec
        have h2 := buildLtCirc_len numIn (off + 1) φ.numVars (2 ^ φ.numVars - k)
          (gs ++ [Gate.const false])
        have h3 := buildClausesCirc_len numIn (off + 1) (len - 1) φ.clauses
          (buildLtCirc numIn (off + 1) φ.numVars (2 ^ φ.numVars - k)
            (gs ++ [Gate.const false])).1
        simp only [pushGate, List.length_append, List.length_cons, List.length_nil] at h2 h3 ⊢
        unfold CNFFormula.totalLits at hsize
        omega
      · simp only [pushGate, List.length_append, List.length_cons, List.length_nil]
        omega

/-- Helper bounding repeated-block steps sum for `orRepeat` and `andRepeat`. -/
private theorem repeat_steps_bound (tPoly rPoly : PolyBound) (q : WordProg) {c k : Nat}
    (hs : ∀ x r : Word, q.steps x r ≤ c * (x.length + r.length + 1) ^ k) (x r : Word) :
    ((List.range (tPoly.eval x.length)).map (fun i =>
      q.steps x ((r.drop (i * rPoly.eval x.length)).take (rPoly.eval x.length)) +
        rPoly.eval x.length + 1)).sum + 1 ≤
    ((tPoly.coeff + 1) * (c + rPoly.coeff + 2) + 2) *
      (x.length + r.length + 1) ^ (tPoly.deg + max k rPoly.deg) := by
  set b := rPoly.eval x.length
  set t := tPoly.eval x.length
  set N := x.length + r.length + 1
  have hN : 1 ≤ N := by omega
  have hitem : ∀ i ∈ List.range t,
      q.steps x ((r.drop (i * b)).take b) + b + 1 ≤
        (c + rPoly.coeff + 1) * N ^ max k rPoly.deg := by
    intro i _
    have hlen : ((r.drop (i * b)).take b).length ≤ r.length := by
      rw [List.length_take, List.length_drop]; omega
    have hq : q.steps x ((r.drop (i * b)).take b) ≤ c * N ^ k :=
      le_trans (hs x ((r.drop (i * b)).take b))
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
    have hq' := le_trans hq (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right hN (le_max_left k rPoly.deg)))
    have hpr : (x.length + 1) ^ rPoly.deg ≤ N ^ max k rPoly.deg :=
      le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right hN (le_max_right k rPoly.deg))
    have hp0 : 1 ≤ N ^ max k rPoly.deg := Nat.one_le_pow _ _ hN
    have hb : b ≤ rPoly.coeff * N ^ max k rPoly.deg := Nat.mul_le_mul_left _ hpr
    have htot : (c + rPoly.coeff + 1) * N ^ max k rPoly.deg =
        c * N ^ max k rPoly.deg + rPoly.coeff * N ^ max k rPoly.deg + N ^ max k rPoly.deg := by
      ring
    omega
  have hsum := list_sum_map_le (List.range t) _ _ hitem
  rw [List.length_range] at hsum
  have ht : t ≤ (tPoly.coeff + 1) * N ^ tPoly.deg :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) tPoly.deg))
      (Nat.mul_le_mul_right _ (by omega))
  have hinner : (c + rPoly.coeff + 1) * N ^ max k rPoly.deg ≤
      (c + rPoly.coeff + 2) * N ^ max k rPoly.deg := Nat.mul_le_mul_right _ (by omega)
  have hmul := Nat.mul_le_mul ht hinner
  have hpow : N ^ (tPoly.deg + max k rPoly.deg) = N ^ tPoly.deg * N ^ max k rPoly.deg :=
    Nat.pow_add _ _ _
  have hp0 : 1 ≤ N ^ (tPoly.deg + max k rPoly.deg) := Nat.one_le_pow _ _ hN
  have heq1 : (tPoly.coeff + 1) * N ^ tPoly.deg * ((c + rPoly.coeff + 2) * N ^ max k rPoly.deg) =
      (tPoly.coeff + 1) * (c + rPoly.coeff + 2) * N ^ (tPoly.deg + max k rPoly.deg) := by
    rw [hpow]; ring
  have heq2 : ((tPoly.coeff + 1) * (c + rPoly.coeff + 2) + 2) * N ^ (tPoly.deg + max k rPoly.deg) =
      (tPoly.coeff + 1) * (c + rPoly.coeff + 2) * N ^ (tPoly.deg + max k rPoly.deg) +
      2 * N ^ (tPoly.deg + max k rPoly.deg) := Nat.add_mul _ _ _
  omega

/-- Polynomial bound for `.orRepeat tPoly rPoly q`. -/
private theorem polyBound_orRepeat (tPoly rPoly : PolyBound) {q : WordProg}
    (hq : PolyProgBound q) : PolyProgBound (.orRepeat tPoly rPoly q) := by
  obtain ⟨c, k, hs, hg⟩ := hq
  refine ⟨(tPoly.coeff + 1) * (c + rPoly.coeff + 2) + 2, tPoly.deg + max k rPoly.deg,
    fun x r => by simpa only [WordProg.steps] using repeat_steps_bound tPoly rPoly q hs x r,
    fun x numIn off len gs => ?_⟩
  simp only [compileToGates]
  have hfold : ∀ (idxs : List Nat) (curGs : List Gate) (curW : Nat),
      (idxs.foldl (fun (acc : List Gate × Nat) i =>
        let (gs1, wi) := compileToGates q x numIn (off + i * rPoly.eval x.length)
          (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) acc.1
        pushGate numIn gs1 (.or acc.2 wi)) (curGs, curW)).1.length ≤
        curGs.length + idxs.length * (c * (x.length + 1) ^ k + 1) := by
    intro idxs
    induction idxs with
    | nil => intro _ _; simp
    | cons i is ihf =>
        intro curGs curW
        simp only [List.foldl_cons, List.length_cons]
        set res1 := compileToGates q x numIn (off + i * rPoly.eval x.length)
          (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) curGs
        have h1 : res1.1.length ≤ curGs.length + c * (x.length + 1) ^ k :=
          hg x numIn (off + i * rPoly.eval x.length)
            (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) curGs
        have h2 := ihf (pushGate numIn res1.1 (.or curW res1.2)).1
          (pushGate numIn res1.1 (.or curW res1.2)).2
        have hmul : (is.length + 1) * (c * (x.length + 1) ^ k + 1) =
            is.length * (c * (x.length + 1) ^ k + 1) + (c * (x.length + 1) ^ k + 1) := by ring
        have hlen : (pushGate numIn res1.1 (.or curW res1.2)).1.length = res1.1.length + 1 := by
          simp [pushGate]
        exact le_trans h2 (by omega)
  have hres := hfold (List.range (tPoly.eval x.length))
    (pushGate numIn gs (.const false)).1 (pushGate numIn gs (.const false)).2
  simp only [List.length_range, pushGate, List.length_append, List.length_cons,
    List.length_nil] at hres
  have hpk := Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left k rPoly.deg))
  have hp0 : 1 ≤ (x.length + 1) ^ max k rPoly.deg := Nat.one_le_pow _ _ (by omega)
  have hpt : 1 ≤ (x.length + 1) ^ tPoly.deg := Nat.one_le_pow _ _ (by omega)
  have h1 : c * (x.length + 1) ^ k + 1 ≤ (c + rPoly.coeff + 2) * (x.length + 1) ^ max k rPoly.deg := by
    have := Nat.mul_le_mul_right ((x.length + 1) ^ max k rPoly.deg) (show c + 1 ≤ c + rPoly.coeff + 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have ht : tPoly.eval x.length ≤ (tPoly.coeff + 1) * (x.length + 1) ^ tPoly.deg := by
    simp only [PolyBound.eval]; exact Nat.mul_le_mul_right _ (by omega)
  have hmul := Nat.mul_le_mul ht h1
  have hpow : (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) =
      (x.length + 1) ^ tPoly.deg * (x.length + 1) ^ max k rPoly.deg := Nat.pow_add _ _ _
  have hpall : 1 ≤ (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) := Nat.one_le_pow _ _ (by omega)
  have hmul' : tPoly.eval x.length * (c * (x.length + 1) ^ k + 1) ≤
      (tPoly.coeff + 1) * (c + rPoly.coeff + 2) * (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) := by
    rw [hpow]; linarith [show (tPoly.coeff + 1) * (x.length + 1) ^ tPoly.deg *
      ((c + rPoly.coeff + 2) * (x.length + 1) ^ max k rPoly.deg) =
      (tPoly.coeff + 1) * (c + rPoly.coeff + 2) *
        ((x.length + 1) ^ tPoly.deg * (x.length + 1) ^ max k rPoly.deg) by ring]
  have htot : ((tPoly.coeff + 1) * (c + rPoly.coeff + 2) + 2) *
      (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) =
      (tPoly.coeff + 1) * (c + rPoly.coeff + 2) * (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) +
      2 * (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) := Nat.add_mul _ _ _
  exact le_trans hres (by omega)

/-- Polynomial bound for `.andRepeat tPoly rPoly q`. -/
private theorem polyBound_andRepeat (tPoly rPoly : PolyBound) {q : WordProg}
    (hq : PolyProgBound q) : PolyProgBound (.andRepeat tPoly rPoly q) := by
  obtain ⟨c, k, hs, hg⟩ := hq
  refine ⟨(tPoly.coeff + 1) * (c + rPoly.coeff + 2) + 2, tPoly.deg + max k rPoly.deg,
    fun x r => by simpa only [WordProg.steps] using repeat_steps_bound tPoly rPoly q hs x r,
    fun x numIn off len gs => ?_⟩
  simp only [compileToGates]
  have hfold : ∀ (idxs : List Nat) (curGs : List Gate) (curW : Nat),
      (idxs.foldl (fun (acc : List Gate × Nat) i =>
        let (gs1, wi) := compileToGates q x numIn (off + i * rPoly.eval x.length)
          (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) acc.1
        pushGate numIn gs1 (.and acc.2 wi)) (curGs, curW)).1.length ≤
        curGs.length + idxs.length * (c * (x.length + 1) ^ k + 1) := by
    intro idxs
    induction idxs with
    | nil => intro _ _; simp
    | cons i is ihf =>
        intro curGs curW
        simp only [List.foldl_cons, List.length_cons]
        set res1 := compileToGates q x numIn (off + i * rPoly.eval x.length)
          (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) curGs
        have h1 : res1.1.length ≤ curGs.length + c * (x.length + 1) ^ k :=
          hg x numIn (off + i * rPoly.eval x.length)
            (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) curGs
        have h2 := ihf (pushGate numIn res1.1 (.and curW res1.2)).1
          (pushGate numIn res1.1 (.and curW res1.2)).2
        have hmul : (is.length + 1) * (c * (x.length + 1) ^ k + 1) =
            is.length * (c * (x.length + 1) ^ k + 1) + (c * (x.length + 1) ^ k + 1) := by ring
        have hlen : (pushGate numIn res1.1 (.and curW res1.2)).1.length = res1.1.length + 1 := by
          simp [pushGate]
        exact le_trans h2 (by omega)
  have hres := hfold (List.range (tPoly.eval x.length))
    (pushGate numIn gs (.const true)).1 (pushGate numIn gs (.const true)).2
  simp only [List.length_range, pushGate, List.length_append, List.length_cons,
    List.length_nil] at hres
  have hpk := Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left k rPoly.deg))
  have hp0 : 1 ≤ (x.length + 1) ^ max k rPoly.deg := Nat.one_le_pow _ _ (by omega)
  have hpt : 1 ≤ (x.length + 1) ^ tPoly.deg := Nat.one_le_pow _ _ (by omega)
  have h1 : c * (x.length + 1) ^ k + 1 ≤ (c + rPoly.coeff + 2) * (x.length + 1) ^ max k rPoly.deg := by
    have := Nat.mul_le_mul_right ((x.length + 1) ^ max k rPoly.deg) (show c + 1 ≤ c + rPoly.coeff + 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have ht : tPoly.eval x.length ≤ (tPoly.coeff + 1) * (x.length + 1) ^ tPoly.deg := by
    simp only [PolyBound.eval]; exact Nat.mul_le_mul_right _ (by omega)
  have hmul := Nat.mul_le_mul ht h1
  have hpow : (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) =
      (x.length + 1) ^ tPoly.deg * (x.length + 1) ^ max k rPoly.deg := Nat.pow_add _ _ _
  have hpall : 1 ≤ (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) := Nat.one_le_pow _ _ (by omega)
  have hmul' : tPoly.eval x.length * (c * (x.length + 1) ^ k + 1) ≤
      (tPoly.coeff + 1) * (c + rPoly.coeff + 2) * (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) := by
    rw [hpow]; linarith [show (tPoly.coeff + 1) * (x.length + 1) ^ tPoly.deg *
      ((c + rPoly.coeff + 2) * (x.length + 1) ^ max k rPoly.deg) =
      (tPoly.coeff + 1) * (c + rPoly.coeff + 2) *
        ((x.length + 1) ^ tPoly.deg * (x.length + 1) ^ max k rPoly.deg) by ring]
  have htot : ((tPoly.coeff + 1) * (c + rPoly.coeff + 2) + 2) *
      (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) =
      (tPoly.coeff + 1) * (c + rPoly.coeff + 2) * (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) +
      2 * (x.length + 1) ^ (tPoly.deg + max k rPoly.deg) := Nat.add_mul _ _ _
  exact le_trans hres (by omega)

/-- Polynomial bound for `.majRepeat kHalf rPoly q`. -/
private theorem polyBound_majRepeat (kHalf rPoly : PolyBound) {q : WordProg}
    (hq : PolyProgBound q) : PolyProgBound (.majRepeat kHalf rPoly q) := by
  obtain ⟨c, k, hs, hg⟩ := hq
  set D := kHalf.deg + max kHalf.deg (max k rPoly.deg)
  refine ⟨(2 * kHalf.coeff + 1) * (c + rPoly.coeff + 2 * kHalf.coeff + 4) +
      2 * kHalf.coeff + 4, D, fun x r => ?_, fun x numIn off len gs => ?_⟩
  · simp only [WordProg.steps]
    set kh := kHalf.eval x.length
    set b := rPoly.eval x.length
    set E := max kHalf.deg (max k rPoly.deg)
    set N := x.length + r.length + 1
    have hN : 1 ≤ N := by omega
    have hitem : ∀ i ∈ List.range (2 * kh + 1),
        q.steps x ((r.drop (i * b)).take b) + b + 1 ≤
          (c + rPoly.coeff + 1) * N ^ E := by
      intro i _
      have hlen : ((r.drop (i * b)).take b).length ≤ r.length := by
        rw [List.length_take, List.length_drop]; omega
      have hq : q.steps x ((r.drop (i * b)).take b) ≤ c * N ^ k :=
        le_trans (hs x ((r.drop (i * b)).take b))
          (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
      have hq' : q.steps x ((r.drop (i * b)).take b) ≤ c * N ^ E :=
        le_trans hq (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hN
          (le_trans (le_max_left k rPoly.deg) (le_max_right kHalf.deg _))))
      have hpr : (x.length + 1) ^ rPoly.deg ≤ N ^ E :=
        le_trans (Nat.pow_le_pow_left (by omega) _)
          (Nat.pow_le_pow_right hN
            (le_trans (le_max_right k rPoly.deg) (le_max_right kHalf.deg _)))
      have hp0 : 1 ≤ N ^ E := Nat.one_le_pow _ _ hN
      have hb : b ≤ rPoly.coeff * N ^ E := Nat.mul_le_mul_left _ hpr
      have htot : (c + rPoly.coeff + 1) * N ^ E =
          c * N ^ E + rPoly.coeff * N ^ E + N ^ E := by ring
      omega
    have hsum := list_sum_map_le (List.range (2 * kh + 1)) _ _ hitem
    rw [List.length_range] at hsum
    have hkh : kh ≤ kHalf.coeff * N ^ kHalf.deg :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) kHalf.deg)
    have hpt : 1 ≤ N ^ kHalf.deg := Nat.one_le_pow _ _ hN
    have hpE : 1 ≤ N ^ E := Nat.one_le_pow _ _ hN
    have h2kh : 2 * kh + 1 ≤ (2 * kHalf.coeff + 1) * N ^ kHalf.deg := by
      have : (2 * kHalf.coeff + 1) * N ^ kHalf.deg =
          2 * (kHalf.coeff * N ^ kHalf.deg) + N ^ kHalf.deg := by ring
      omega
    have hinner : (c + rPoly.coeff + 1) * N ^ E ≤
        (c + rPoly.coeff + 2 * kHalf.coeff + 4) * N ^ E :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul := Nat.mul_le_mul h2kh hinner
    have hpow : N ^ D = N ^ kHalf.deg * N ^ E := Nat.pow_add _ _ _
    have hpD : 1 ≤ N ^ D := Nat.one_le_pow _ _ hN
    have hkhD : kh ≤ kHalf.coeff * N ^ D :=
      le_trans hkh (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.le_add_right _ _)))
    have heq1 : (2 * kHalf.coeff + 1) * N ^ kHalf.deg *
        ((c + rPoly.coeff + 2 * kHalf.coeff + 4) * N ^ E) =
        (2 * kHalf.coeff + 1) * (c + rPoly.coeff + 2 * kHalf.coeff + 4) * N ^ D := by
      rw [hpow]; ring
    have heq2 : ((2 * kHalf.coeff + 1) * (c + rPoly.coeff + 2 * kHalf.coeff + 4) +
        2 * kHalf.coeff + 4) * N ^ D =
        (2 * kHalf.coeff + 1) * (c + rPoly.coeff + 2 * kHalf.coeff + 4) * N ^ D +
        2 * (kHalf.coeff * N ^ D) + 4 * N ^ D := by ring
    omega
  · simp only [compileToGates]
    set kh := kHalf.eval x.length
    set E := max kHalf.deg (max k rPoly.deg)
    set M := x.length + 1
    have hM : 1 ≤ M := by omega
    have hfold : ∀ (idxs : List Nat) (curGs : List Gate) (ws : List Nat),
        let res := idxs.foldl (fun (acc : List Gate × List Nat) i =>
          let (gs1, wi) := compileToGates q x numIn (off + i * rPoly.eval x.length)
            (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) acc.1
          (gs1, wi :: acc.2)) (curGs, ws)
        res.1.length ≤ curGs.length + idxs.length * (c * M ^ k) ∧
          res.2.length = ws.length + idxs.length := by
      intro idxs
      induction idxs with
      | nil => intro _ _; simp
      | cons i is ihf =>
          intro curGs ws
          simp only [List.foldl_cons, List.length_cons]
          set res1 := compileToGates q x numIn (off + i * rPoly.eval x.length)
            (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) curGs
          have h1 : res1.1.length ≤ curGs.length + c * M ^ k :=
            hg x numIn (off + i * rPoly.eval x.length)
              (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) curGs
          have ⟨h2a, h2b⟩ := ihf res1.1 (res1.2 :: ws)
          simp only [List.length_cons] at h2b
          have hmul : (is.length + 1) * (c * M ^ k) = is.length * (c * M ^ k) + c * M ^ k := by ring
          exact ⟨le_trans h2a (by omega), by rw [h2b]; omega⟩
    have ⟨hf1, hf2⟩ := hfold (List.range (2 * kh + 1)) gs []
    rw [List.length_range] at hf1 hf2
    rw [List.length_nil, Nat.zero_add] at hf2
    set accRes := (List.range (2 * kh + 1)).foldl (fun (acc : List Gate × List Nat) i =>
      let (gs1, wi) := compileToGates q x numIn (off + i * rPoly.eval x.length)
        (min (rPoly.eval x.length) (len - i * rPoly.eval x.length)) acc.1
      (gs1, wi :: acc.2)) (gs, [])
    change (buildAtLeastCirc numIn (kh + 1) accRes.2.reverse accRes.1).1.length ≤ _
    rw [buildAtLeastCirc_len, List.length_reverse]
    change accRes.1.length ≤ gs.length + (2 * kh + 1) * (c * M ^ k) at hf1
    change accRes.2.length = 2 * kh + 1 at hf2
    rw [hf2]
    have hpk : c * M ^ k ≤ c * M ^ E := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hM
      (le_trans (le_max_left k rPoly.deg) (le_max_right kHalf.deg _)))
    have hpkH : M ^ kHalf.deg ≤ M ^ E :=
      Nat.pow_le_pow_right hM (le_max_left kHalf.deg (max k rPoly.deg))
    have hpt : 1 ≤ M ^ kHalf.deg := Nat.one_le_pow _ _ hM
    have hpE : 1 ≤ M ^ E := Nat.one_le_pow _ _ hM
    have hpD : 1 ≤ M ^ D := Nat.one_le_pow _ _ hM
    have hkh1 : kh = kHalf.coeff * M ^ kHalf.deg := rfl
    have hkhE : kh ≤ kHalf.coeff * M ^ E := Nat.mul_le_mul_left _ hpkH
    have hkhD : kh ≤ kHalf.coeff * M ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (Nat.le_add_right _ _))
    have h2kh : 2 * kh + 1 ≤ (2 * kHalf.coeff + 1) * M ^ kHalf.deg := by
      have : (2 * kHalf.coeff + 1) * M ^ kHalf.deg =
          2 * (kHalf.coeff * M ^ kHalf.deg) + M ^ kHalf.deg := by ring
      omega
    have hinner : c * M ^ k + (2 * (kh + 1) + 1) ≤
        (c + rPoly.coeff + 2 * kHalf.coeff + 4) * M ^ E := by
      have : (c + rPoly.coeff + 2 * kHalf.coeff + 4) * M ^ E =
          c * M ^ E + rPoly.coeff * M ^ E + 2 * (kHalf.coeff * M ^ E) + 4 * M ^ E := by ring
      omega
    have hmul := Nat.mul_le_mul h2kh hinner
    have hpow : M ^ D = M ^ kHalf.deg * M ^ E := Nat.pow_add _ _ _
    have hdist : (2 * kh + 1) * (c * M ^ k) + (2 * kh + 1) * (2 * (kh + 1) + 1) =
        (2 * kh + 1) * (c * M ^ k + (2 * (kh + 1) + 1)) := by ring
    have heq1 : (2 * kHalf.coeff + 1) * M ^ kHalf.deg *
        ((c + rPoly.coeff + 2 * kHalf.coeff + 4) * M ^ E) =
        (2 * kHalf.coeff + 1) * (c + rPoly.coeff + 2 * kHalf.coeff + 4) * M ^ D := by
      rw [hpow]; ring
    have heq2 : ((2 * kHalf.coeff + 1) * (c + rPoly.coeff + 2 * kHalf.coeff + 4) +
        2 * kHalf.coeff + 4) * M ^ D =
        (2 * kHalf.coeff + 1) * (c + rPoly.coeff + 2 * kHalf.coeff + 4) * M ^ D +
        2 * (kHalf.coeff * M ^ D) + 4 * M ^ D := by ring
    omega

/-- Polynomial bound for `.precomp f q`. -/
private theorem polyBound_precomp {f : WordTrans} {q : WordProg}
    (hf : PolyTransBound f) (hq : PolyProgBound q) : PolyProgBound (.precomp f q) := by
  obtain ⟨cf, kf, hfb⟩ := hf
  obtain ⟨cq, kq, hqs, hqg⟩ := hq
  set K := max kf ((kf + 1) * kq)
  refine ⟨cf + cq * (cf + 1) ^ kq + 1, K, fun x r => ?_, fun x numIn off len gs => ?_⟩
  · simp only [WordProg.steps]
    have ⟨hfs, hfl⟩ := hfb x
    have hq := hqs (WordTrans.eval f x) r
    have hsub : ((WordTrans.eval f x).length + r.length + 1) ^ kq ≤
        (cf + 1) ^ kq * (x.length + r.length + 1) ^ ((kf + 1) * kq) :=
      le_trans (Nat.pow_le_pow_left (by omega) kq) poly_sub_bound
    have hpf : (x.length + 1) ^ kf ≤ (x.length + r.length + 1) ^ K :=
      le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (le_max_left kf _))
    have hpq : (x.length + r.length + 1) ^ ((kf + 1) * kq) ≤ (x.length + r.length + 1) ^ K :=
      Nat.pow_le_pow_right (by omega) (le_max_right kf _)
    have hp0 : 1 ≤ (x.length + r.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
    have hq' := le_trans hq (Nat.mul_le_mul_left cq (le_trans hsub (Nat.mul_le_mul_left _ hpq)))
    have hf' := le_trans hfs (Nat.mul_le_mul_left cf hpf)
    have htot : (cf + cq * (cf + 1) ^ kq + 1) * (x.length + r.length + 1) ^ K =
        cf * (x.length + r.length + 1) ^ K +
        cq * ((cf + 1) ^ kq * (x.length + r.length + 1) ^ K) +
        (x.length + r.length + 1) ^ K := by ring
    omega
  · simp only [compileToGates]
    have ⟨_, hfl⟩ := hfb x
    have hq := hqg (WordTrans.eval f x) numIn off len gs
    have hsub : ((WordTrans.eval f x).length + 1) ^ kq ≤
        (cf + 1) ^ kq * (x.length + 1) ^ ((kf + 1) * kq) := by
      simpa using le_trans (Nat.pow_le_pow_left (by omega) kq)
        (poly_sub_bound (c := cf) (k := kf) (d := kq) (n := x.length) (m := 0))
    have hpq : (x.length + 1) ^ ((kf + 1) * kq) ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (by omega) (le_max_right kf _)
    have hq' := le_trans hq (Nat.add_le_add_left
      (Nat.mul_le_mul_left cq (le_trans hsub (Nat.mul_le_mul_left _ hpq))) gs.length)
    have htot : (cf + cq * (cf + 1) ^ kq + 1) * (x.length + 1) ^ K =
        cf * (x.length + 1) ^ K + cq * ((cf + 1) ^ kq * (x.length + 1) ^ K) +
        (x.length + 1) ^ K := by ring
    omega

/-- Polynomial bound for `.comp f₁ f₂`. -/
private theorem polyBound_comp {f₁ f₂ : WordTrans}
    (h₁ : PolyTransBound f₁) (h₂ : PolyTransBound f₂) : PolyTransBound (.comp f₁ f₂) := by
  obtain ⟨c₁, k₁, hf₁⟩ := h₁
  obtain ⟨c₂, k₂, hf₂⟩ := h₂
  set K := max k₁ ((k₁ + 1) * k₂)
  refine ⟨c₁ + c₂ * (c₁ + 1) ^ k₂ + 1, K, fun x => ?_⟩
  have ⟨hs₁, hl₁⟩ := hf₁ x
  have ⟨hs₂, hl₂⟩ := hf₂ (WordTrans.eval f₁ x)
  have hsub : ((WordTrans.eval f₁ x).length + 1) ^ k₂ ≤
      (c₁ + 1) ^ k₂ * (x.length + 1) ^ ((k₁ + 1) * k₂) := by
    simpa using le_trans (Nat.pow_le_pow_left (by omega) k₂)
      (poly_sub_bound (c := c₁) (k := k₁) (d := k₂) (n := x.length) (m := 0))
  have hp1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_max_left k₁ _)
  have hp2 : (x.length + 1) ^ ((k₁ + 1) * k₂) ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_max_right k₁ _)
  have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hs₁' := le_trans hs₁ (Nat.mul_le_mul_left c₁ hp1)
  have hs₂' := le_trans hs₂ (Nat.mul_le_mul_left c₂ (le_trans hsub (Nat.mul_le_mul_left _ hp2)))
  have hl₂' := le_trans hl₂ (Nat.mul_le_mul_left c₂ (le_trans hsub (Nat.mul_le_mul_left _ hp2)))
  have htot : (c₁ + c₂ * (c₁ + 1) ^ k₂ + 1) * (x.length + 1) ^ K =
      c₁ * (x.length + 1) ^ K + c₂ * ((c₁ + 1) ^ k₂ * (x.length + 1) ^ K) +
      (x.length + 1) ^ K := by ring
  simp only [WordTrans.steps, WordTrans.eval]
  exact ⟨by omega, by omega⟩

/-- Polynomial bound for `.pair f₁ f₂`. -/
private theorem polyBound_pair {f₁ f₂ : WordTrans}
    (h₁ : PolyTransBound f₁) (h₂ : PolyTransBound f₂) : PolyTransBound (.pair f₁ f₂) := by
  obtain ⟨c₁, k₁, hf₁⟩ := h₁
  obtain ⟨c₂, k₂, hf₂⟩ := h₂
  set K := max k₁ k₂
  refine ⟨3 * c₁ + 2 * c₂ + 2, K, fun x => ?_⟩
  have ⟨hs₁, hl₁⟩ := hf₁ x
  have ⟨hs₂, hl₂⟩ := hf₂ x
  have hp1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_max_left k₁ k₂)
  have hp2 : (x.length + 1) ^ k₂ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_max_right k₁ k₂)
  have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hs₁' := le_trans hs₁ (Nat.mul_le_mul_left c₁ hp1)
  have hl₁' := le_trans hl₁ (Nat.mul_le_mul_left c₁ hp1)
  have hs₂' := le_trans hs₂ (Nat.mul_le_mul_left c₂ hp2)
  have hl₂' := le_trans hl₂ (Nat.mul_le_mul_left c₂ hp2)
  have htot : (3 * c₁ + 2 * c₂ + 2) * (x.length + 1) ^ K =
      3 * (c₁ * (x.length + 1) ^ K) + 2 * (c₂ * (x.length + 1) ^ K) +
      2 * (x.length + 1) ^ K := by ring
  simp only [WordTrans.steps, WordTrans.eval, pairWord_length]
  exact ⟨by omega, by omega⟩

/-- Polynomial bound for `.iteProg p t f'`. -/
private theorem polyBound_iteProg {p : WordProg} {t f' : WordTrans}
    (hp : PolyProgBound p) (ht : PolyTransBound t) (hf : PolyTransBound f') :
    PolyTransBound (.iteProg p t f') := by
  obtain ⟨cp, kp, hps, _⟩ := hp
  obtain ⟨ct, kt, htb⟩ := ht
  obtain ⟨cf', kf', hfb⟩ := hf
  set K := max kp (max kt kf')
  refine ⟨cp + ct + cf' + 1, K, fun x => ?_⟩
  have hp1 := hps x []
  simp only [List.length_nil, Nat.add_zero] at hp1
  have ⟨hts, htl⟩ := htb x
  have ⟨hfs, hfl⟩ := hfb x
  have hpp : (x.length + 1) ^ kp ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_max_left kp (max kt kf'))
  have hpt : (x.length + 1) ^ kt ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_left kt kf') (le_max_right kp (max kt kf')))
  have hpf : (x.length + 1) ^ kf' ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right kt kf') (le_max_right kp (max kt kf')))
  have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hps' := le_trans hp1 (Nat.mul_le_mul_left cp hpp)
  have hts' := le_trans hts (Nat.mul_le_mul_left ct hpt)
  have htl' := le_trans htl (Nat.mul_le_mul_left ct hpt)
  have hfs' := le_trans hfs (Nat.mul_le_mul_left cf' hpf)
  have hfl' := le_trans hfl (Nat.mul_le_mul_left cf' hpf)
  simp only [WordTrans.steps, WordTrans.eval]
  have htot : (cp + ct + cf' + 1) * (x.length + 1) ^ K =
      cp * (x.length + 1) ^ K + ct * (x.length + 1) ^ K +
      cf' * (x.length + 1) ^ K + (x.length + 1) ^ K := by ring
  refine ⟨by omega, ?_⟩
  split_ifs <;> omega

/-- Polynomial bound for `.compileProbToMajSAT p rPoly`. -/
private theorem polyBound_compileProbToMajSAT {p : WordProg} (rPoly : PolyBound)
    (hp : PolyProgBound p) : PolyTransBound (.compileProbToMajSAT p rPoly) := by
  obtain ⟨c, k, _, hg⟩ := hp
  set K := max k rPoly.deg
  set A := 2 * rPoly.coeff + 15 * c + 12
  refine ⟨5 * A ^ 2 + A, 2 * K, fun x => ?_⟩
  set φ := compilePPToMajCNF p rPoly x
  set m := max 1 (rPoly.eval x.length)
  set C := compileToCircuit p x m
  have hglen : C.gates.length ≤ c * (x.length + 1) ^ k := by
    have := hg x m 0 m []
    simpa [C, compileToCircuit] using this
  have hts := tseitinGatesClauses_size C.gates C.numInputs
  have hpad := padMajCNF_size (tseitinCNF C) m
  have hV : φ.numVars = m + C.gates.length + 1 := by
    simpa [φ, compilePPToMajCNF, tseitinCNF, C, compileToCircuit] using hpad.1
  have hCl : φ.clauses.length ≤ 3 * C.gates.length + 2 := by
    have h1 : (tseitinCNF C).clauses.length ≤ 3 * C.gates.length + 1 := by
      simp only [tseitinCNF, List.length_cons]; omega
    have := hpad.2.1
    change φ.clauses.length = (tseitinCNF C).clauses.length + 1 at this
    omega
  have hLits : φ.totalLits ≤ m + 11 * C.gates.length + 3 := by
    have h1 : (tseitinCNF C).totalLits ≤ 7 * C.gates.length + 1 := by
      unfold tseitinCNF CNFFormula.totalLits
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
      omega
    have h2 : (tseitinCNF C).clauses.length ≤ 3 * C.gates.length + 1 := by
      simp only [tseitinCNF, List.length_cons]; omega
    have h3 : (tseitinCNF C).numVars = m + C.gates.length := rfl
    have h4 := hpad.2.2
    change φ.totalLits ≤ (tseitinCNF C).totalLits + (tseitinCNF C).clauses.length +
      (tseitinCNF C).numVars + 1 at h4
    omega
  have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hm' : m ≤ rPoly.coeff * (x.length + 1) ^ K + (x.length + 1) ^ K := by
    have hpr : (x.length + 1) ^ rPoly.deg ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (by omega) (le_max_right k rPoly.deg)
    have hr : rPoly.eval x.length ≤ rPoly.coeff * (x.length + 1) ^ K :=
      Nat.mul_le_mul_left _ hpr
    simp only [m]
    exact max_le (by omega) (by omega)
  have hgk : C.gates.length ≤ c * (x.length + 1) ^ K :=
    le_trans hglen (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (by omega) (le_max_left k rPoly.deg)))
  have hS : φ.numVars + φ.clauses.length + φ.totalLits + 1 ≤ A * (x.length + 1) ^ K := by
    have hA : A * (x.length + 1) ^ K =
        2 * (rPoly.coeff * (x.length + 1) ^ K) + 15 * (c * (x.length + 1) ^ K) +
        12 * (x.length + 1) ^ K := by dsimp only [A]; ring
    omega
  have henc := encodeCNF_length_le φ
  have hS2 : (φ.numVars + φ.clauses.length + φ.totalLits + 1) ^ 2 ≤
      A ^ 2 * (x.length + 1) ^ (2 * K) := by
    calc (φ.numVars + φ.clauses.length + φ.totalLits + 1) ^ 2
        ≤ (A * (x.length + 1) ^ K) ^ 2 := Nat.pow_le_pow_left hS 2
      _ = A ^ 2 * (x.length + 1) ^ (2 * K) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K 2]
  have hpK2 : (x.length + 1) ^ K ≤ (x.length + 1) ^ (2 * K) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  simp only [WordTrans.steps, eval_compileProbToMajSAT]
  have hS_K2 : φ.numVars + φ.clauses.length + φ.totalLits + 1 ≤ A * (x.length + 1) ^ (2 * K) :=
    le_trans hS (Nat.mul_le_mul_left A hpK2)
  have henc' : (encodeCNF φ).length ≤ 4 * A ^ 2 * (x.length + 1) ^ (2 * K) := by
    have := Nat.mul_le_mul_left 4 hS2; nlinarith
  have htot : (5 * A ^ 2 + A) * (x.length + 1) ^ (2 * K) =
      5 * (A ^ 2 * (x.length + 1) ^ (2 * K)) + A * (x.length + 1) ^ (2 * K) := by ring
  have henc'' : (encodeCNF φ).length ≤ 4 * (A ^ 2 * (x.length + 1) ^ (2 * K)) := by
    simpa [Nat.mul_assoc] using henc'
  change (encodeCNF φ).length + φ.numVars + φ.clauses.length + φ.totalLits + 1 ≤
      (5 * A ^ 2 + A) * (x.length + 1) ^ (2 * K) ∧
    (encodeCNF φ).length ≤ (5 * A ^ 2 + A) * (x.length + 1) ^ (2 * K)
  exact ⟨by omega, by omega⟩

/-- Joint polynomial time, output-length, and circuit-size bound for `WordProg` and `WordTrans`. -/
theorem poly_bound_wordProg_and_trans :
    (∀ p : WordProg, ∃ c k : Nat,
      (∀ x r : Word, p.steps x r ≤ c * (x.length + r.length + 1) ^ k) ∧
      (∀ (x : Word) (numIn off len : Nat) (gs : List Gate),
        (compileToGates p x numIn off len gs).1.length ≤
          gs.length + c * (x.length + 1) ^ k)) ∧
    (∀ f : WordTrans, ∃ c k : Nat, ∀ x : Word,
      f.steps x ≤ c * (x.length + 1) ^ k ∧
      (f.eval x).length ≤ c * (x.length + 1) ^ k) := by
  have hmain : ∀ N : Nat,
      (∀ p : WordProg, sizeOf p ≤ N → PolyProgBound p) ∧
      (∀ f : WordTrans, sizeOf f ≤ N → PolyTransBound f) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
        constructor
        · intro p hp
          cases p with
          | const _ =>
              exact ⟨1, 0, fun _ _ => by simp [WordProg.steps],
                fun _ _ _ _ _ => by simp [compileToGates, pushGate]⟩
          | inBit i =>
              exact ⟨i + 1, 0, fun _ _ => by simp [WordProg.steps],
                fun _ _ _ _ _ => by simp [compileToGates, pushGate]⟩
          | coinBit j =>
              exact ⟨j + 1, 0, fun _ _ => by simp [WordProg.steps],
                fun _ _ _ _ _ => by simp only [compileToGates]; split_ifs <;> simp [pushGate]⟩
          | inLenLe _ | dfaInput _ _ _ _ =>
              exact ⟨1, 1, fun _ _ => by simp only [WordProg.steps, Nat.one_mul, Nat.pow_one]; omega,
                fun _ _ _ _ _ => by simp [compileToGates, pushGate]⟩
          | eqInput w =>
              exact ⟨w.length + 2, 1, fun _ _ => by simp only [WordProg.steps, Nat.pow_one]; nlinarith,
                fun _ _ _ _ _ => by
                  simp only [compileToGates, pushGate, List.length_append, List.length_cons,
                    List.length_nil, Nat.pow_one]; nlinarith⟩
          | not q =>
              exact polyBound_not ((ih (sizeOf q) (by simp at hp; omega)).1 q (le_refl _))
          | and q₁ q₂ =>
              exact polyBound_and
                ((ih (sizeOf q₁) (by simp at hp; omega)).1 q₁ (le_refl _))
                ((ih (sizeOf q₂) (by simp at hp; omega)).1 q₂ (le_refl _))
          | or q₁ q₂ =>
              exact polyBound_or
                ((ih (sizeOf q₁) (by simp at hp; omega)).1 q₁ (le_refl _))
                ((ih (sizeOf q₂) (by simp at hp; omega)).1 q₂ (le_refl _))
          | ite c t e =>
              exact polyBound_ite
                ((ih (sizeOf c) (by simp at hp; omega)).1 c (le_refl _))
                ((ih (sizeOf t) (by simp at hp; omega)).1 t (le_refl _))
                ((ih (sizeOf e) (by simp at hp; omega)).1 e (le_refl _))
          | shiftCoinsPoly offPoly q =>
              exact polyBound_shiftCoins offPoly
                ((ih (sizeOf q) (by simp at hp; omega)).1 q (le_refl _))
          | takeCoinsPoly kPoly q =>
              exact polyBound_takeCoins kPoly
                ((ih (sizeOf q) (by simp at hp; omega)).1 q (le_refl _))
          | coinAllFalse start lenPoly =>
              refine ⟨start + 3 * lenPoly.coeff + 1, lenPoly.deg, fun x r => ?_,
                fun x numIn off len gs => ?_⟩
              · simp only [WordProg.steps, PolyBound.eval]
                have hp1 : (x.length + 1) ^ lenPoly.deg ≤ (x.length + r.length + 1) ^ lenPoly.deg :=
                  Nat.pow_le_pow_left (by omega) lenPoly.deg
                have hmul := Nat.mul_le_mul_left lenPoly.coeff hp1
                have hp0 : 1 ≤ (x.length + r.length + 1) ^ lenPoly.deg :=
                  Nat.one_le_pow _ _ (by omega)
                nlinarith
              · simp only [compileToGates]
                have h1 := buildAllFalseCirc_len numIn off len start (lenPoly.eval x.length) gs
                have hev : lenPoly.eval x.length = lenPoly.coeff * (x.length + 1) ^ lenPoly.deg := rfl
                have hp0 : 1 ≤ (x.length + 1) ^ lenPoly.deg := Nat.one_le_pow _ _ (by omega)
                have htot : (start + 3 * lenPoly.coeff + 1) * (x.length + 1) ^ lenPoly.deg =
                    start * (x.length + 1) ^ lenPoly.deg +
                    3 * (lenPoly.coeff * (x.length + 1) ^ lenPoly.deg) +
                    (x.length + 1) ^ lenPoly.deg := by ring
                omega
          | cnfEval => exact polyBound_cnfEval
          | thresholdEval => exact polyBound_thresholdEval
          | orRepeat tPoly rPoly q =>
              exact polyBound_orRepeat tPoly rPoly
                ((ih (sizeOf q) (by simp at hp; omega)).1 q (le_refl _))
          | andRepeat tPoly rPoly q =>
              exact polyBound_andRepeat tPoly rPoly
                ((ih (sizeOf q) (by simp at hp; omega)).1 q (le_refl _))
          | majRepeat kHalf rPoly q =>
              exact polyBound_majRepeat kHalf rPoly
                ((ih (sizeOf q) (by simp at hp; omega)).1 q (le_refl _))
          | precomp f q =>
              exact polyBound_precomp
                ((ih (sizeOf f) (by simp at hp; omega)).2 f (le_refl _))
                ((ih (sizeOf q) (by simp at hp; omega)).1 q (le_refl _))
        · intro f hf
          cases f with
          | id => exact ⟨1, 1, fun x => by simp [WordTrans.steps, WordTrans.eval]⟩
          | const w => exact ⟨w.length + 1, 0, fun x => by simp [WordTrans.steps, WordTrans.eval]⟩
          | comp f₁ f₂ =>
              exact polyBound_comp
                ((ih (sizeOf f₁) (by simp at hf; omega)).2 f₁ (le_refl _))
                ((ih (sizeOf f₂) (by simp at hf; omega)).2 f₂ (le_refl _))
          | pair f₁ f₂ =>
              exact polyBound_pair
                ((ih (sizeOf f₁) (by simp at hf; omega)).2 f₁ (le_refl _))
                ((ih (sizeOf f₂) (by simp at hf; omega)).2 f₂ (le_refl _))
          | fst =>
              refine ⟨1, 1, fun x => ?_⟩
              have hlen := WordTrans.eval_length_le_steps .fst x
              simp only [WordTrans.steps] at hlen ⊢
              exact ⟨by simp, by simpa using hlen⟩
          | snd =>
              refine ⟨1, 1, fun x => ?_⟩
              have hlen := WordTrans.eval_length_le_steps .snd x
              simp only [WordTrans.steps] at hlen ⊢
              exact ⟨by simp, by simpa using hlen⟩
          | iteProg p t f' =>
              exact polyBound_iteProg
                ((ih (sizeOf p) (by simp at hf; omega)).1 p (le_refl _))
                ((ih (sizeOf t) (by simp at hf; omega)).2 t (le_refl _))
                ((ih (sizeOf f') (by simp at hf; omega)).2 f' (le_refl _))
          | majToThreshold =>
              refine ⟨38, 2, fun x => ?_⟩
              have hlen := WordTrans.eval_length_le_steps .majToThreshold x
              simp only [WordTrans.steps] at hlen ⊢
              have h1 : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
              exact ⟨by nlinarith, by nlinarith⟩
          | compileProbToMajSAT p rPoly =>
              exact polyBound_compileProbToMajSAT rPoly
                ((ih (sizeOf p) (by simp at hf; omega)).1 p (le_refl _))
  exact ⟨fun p => (hmain (sizeOf p)).1 p (le_refl _),
    fun f => (hmain (sizeOf f)).2 f (le_refl _)⟩

/-- Every `WordProg` runs in polynomial time. -/
theorem WordProg.poly_steps (p : WordProg) :
    ∃ c k : Nat, ∀ x r : Word, p.steps x r ≤ c * (x.length + r.length + 1) ^ k :=
  let ⟨c, k, hs, _⟩ := poly_bound_wordProg_and_trans.1 p; ⟨c, k, hs⟩

/-- Every `WordTrans` runs in polynomial time and produces polynomial-length outputs. -/
theorem WordTrans.poly_bound (f : WordTrans) :
    ∃ c k : Nat, ∀ x : Word,
      f.steps x ≤ c * (x.length + 1) ^ k ∧ (f.eval x).length ≤ c * (x.length + 1) ^ k :=
  poly_bound_wordProg_and_trans.2 f

/-- Concrete clocked probabilistic word/coin machine pairing a `WordProg` with a coin-length
polynomial `coinBound`. -/
structure ProbProg where
  -- Deterministic clocked decision program reading `(x, r)`.
  prog : WordProg
  -- Polynomial bound `r(|x|)` on the number of random coin bits.
  coinBound : PolyBound

/-- Number of random coin bits used by `M` on inputs of length `n`. -/
def ProbProg.coins (M : ProbProg) (n : Nat) : Nat :=
  M.coinBound.eval n

/-- Exact count of accepting coin strings in `Fin (2 ^ M.coins x.length)`. -/
def ProbProg.accCount (M : ProbProg) (x : Word) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ M.coins x.length) =>
    M.prog.eval x (bitsOfFin (M.coins x.length) r) = true).card

/-- Exact rational acceptance probability `accCount / 2 ^ coins ∈ [0, 1]`. -/
def ProbProg.accProb (M : ProbProg) (x : Word) : ℚ :=
  (M.accCount x : ℚ) / (2 ^ M.coins x.length : ℚ)

/-- `M.accCount x ≤ 2 ^ M.coins x.length`. -/
theorem ProbProg.accCount_le (M : ProbProg) (x : Word) :
    M.accCount x ≤ 2 ^ M.coins x.length := by
  simpa [ProbProg.accCount] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin (2 ^ M.coins x.length))))
      (p := fun r => M.prog.eval x (bitsOfFin (M.coins x.length) r) = true))

/-- `0 ≤ M.accProb x`. -/
theorem ProbProg.accProb_nonneg (M : ProbProg) (x : Word) :
    (0 : ℚ) ≤ M.accProb x := by
  unfold ProbProg.accProb; positivity

/-- `M.accProb x ≤ 1`. -/
theorem ProbProg.accProb_le_one (M : ProbProg) (x : Word) :
    M.accProb x ≤ 1 := by
  unfold ProbProg.accProb
  have hpos : (0 : ℚ) < (2 ^ M.coins x.length : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast M.accCount_le x

/-- Strictly greater than `1/2` in `ℚ` is equivalent to `2 * accCount > 2 ^ coins` in `ℕ`. -/
theorem ProbProg.half_lt_accProb_iff (M : ProbProg) (x : Word) :
    (1 / 2 : ℚ) < M.accProb x ↔ 2 ^ M.coins x.length < 2 * M.accCount x := by
  unfold ProbProg.accProb
  have hpos : (0 : ℚ) < (2 ^ M.coins x.length : ℚ) := by positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos]
  norm_cast
  omega

/-- Strictly less than `1/2` in `ℚ` is equivalent to `2 * accCount < 2 ^ coins` in `ℕ`. -/
theorem ProbProg.accProb_lt_half_iff (M : ProbProg) (x : Word) :
    M.accProb x < (1 / 2 : ℚ) ↔ 2 * M.accCount x < 2 ^ M.coins x.length := by
  unfold ProbProg.accProb
  have hpos : (0 : ℚ) < (2 ^ M.coins x.length : ℚ) := by positivity
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)]
  norm_cast
  omega

/-- Complementing the output bit of `M` yields `accCount = 2 ^ m - M.accCount x`. -/
theorem ProbProg.accCount_not (M : ProbProg) (x : Word) :
    (ProbProg.mk (.not M.prog) M.coinBound).accCount x =
      2 ^ M.coins x.length - M.accCount x := by
  unfold ProbProg.accCount ProbProg.coins
  set s := Finset.univ.filter fun r : Fin (2 ^ M.coinBound.eval x.length) =>
    M.prog.eval x (bitsOfFin (M.coinBound.eval x.length) r) = true
  have hcompl :
      (Finset.univ.filter fun r : Fin (2 ^ M.coinBound.eval x.length) =>
        (WordProg.not M.prog).eval x (bitsOfFin (M.coinBound.eval x.length) r) = true) =
      Finset.univ \ s := by
    ext r
    simp [s, WordProg.eval]
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Complementing the output bit of `M` transforms `accProb` to `1 - accProb`. -/
theorem ProbProg.accProb_not (M : ProbProg) (x : Word) :
    (ProbProg.mk (.not M.prog) M.coinBound).accProb x = 1 - M.accProb x := by
  unfold ProbProg.accProb
  rw [ProbProg.accCount_not]
  have hle : M.accCount x ≤ 2 ^ M.coins x.length := M.accCount_le x
  have hpos : (2 ^ M.coins x.length : ℚ) ≠ 0 := by positivity
  dsimp only [ProbProg.coins] at hle hpos ⊢
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self hpos]

/-- Ternary output of a zero-error Las Vegas (`ZPP`) machine: accept, reject, or indeterminate. -/
inductive ZPPOut where
  -- Certified acceptance.
  | accept
  -- Certified rejection.
  | reject
  -- Indeterminate (`?`, bounded by `≤ 1/2` probability).
  | dunno
  deriving DecidableEq, Repr

/-- Concrete clocked zero-error Las Vegas (`ZPP`) machine backed by two `WordProg`s. -/
structure ZPPProg where
  -- Program certifying acceptance (`accept`).
  accProg : WordProg
  -- Program certifying rejection (`reject`).
  rejProg : WordProg
  -- Polynomial bound on random coin bits.
  coinBound : PolyBound

/-- Ternary output of `Z` on input `x` and coin string `r`. -/
def ZPPProg.evalOut (Z : ZPPProg) (x r : Word) : ZPPOut :=
  if Z.accProg.eval x r then .accept
  else if Z.rejProg.eval x r then .reject
  else .dunno

/-- Zero-error soundness condition: `Z` never outputs `reject` on YES or `accept` on NO. -/
def ZPPProg.ZeroError (Z : ZPPProg) (L : Word → Bool) : Prop :=
  ∀ x : Word, ∀ r : Fin (2 ^ Z.coinBound.eval x.length),
    (L x = true → Z.evalOut x (bitsOfFin (Z.coinBound.eval x.length) r) ≠ .reject) ∧
    (L x = false → Z.evalOut x (bitsOfFin (Z.coinBound.eval x.length) r) ≠ .accept)

/-- Exact count of coin strings on which `Z` returns `.dunno`. -/
def ZPPProg.dunnoCount (Z : ZPPProg) (x : Word) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ Z.coinBound.eval x.length) =>
    Z.evalOut x (bitsOfFin (Z.coinBound.eval x.length) r) = .dunno).card

/-- Exact rational probability that `Z` returns `.dunno`. -/
def ZPPProg.dunnoProb (Z : ZPPProg) (x : Word) : ℚ :=
  (Z.dunnoCount x : ℚ) / (2 ^ Z.coinBound.eval x.length : ℚ)

/-- Concrete space-bounded decision program AST supporting sequential reuse of working memory and
exhaustive `O(m)`-space coin-majority enumeration. -/
inductive SpaceProg where
  -- Deterministic polynomial-time `WordProg` run with empty random tape.
  | fromWordProg (p : WordProg)
  -- Exhaustive `O(m + S_p)`-space coin counter deciding `2 * accCount(p, x) > 2 ^ m`.
  | countMaj (coinBound : PolyBound) (p : WordProg)
  -- Logical negation reusing working space.
  | not (s : SpaceProg)
  -- Logical conjunction reusing working space sequentially.
  | and (s₁ s₂ : SpaceProg)
  -- Logical disjunction reusing working space sequentially.
  | or (s₁ s₂ : SpaceProg)

/-- Executable Boolean semantics of `SpaceProg`. -/
def SpaceProg.eval : SpaceProg → Word → Bool
  | .fromWordProg p, x => p.eval x []
  | .countMaj coinBound p, x =>
      decide (2 ^ coinBound.eval x.length < 2 * (ProbProg.mk p coinBound).accCount x)
  | .not s, x => !(s.eval x)
  | .and s₁ s₂, x => s₁.eval x && s₂.eval x
  | .or s₁ s₂, x => s₁.eval x || s₂.eval x

/-- Intrinsic working space of `SpaceProg`: `countMaj` holds only the `m`-bit coin index, an
`(m + 1)`-bit counter, and the peak single-path working space `max_r p.space x r`. -/
def SpaceProg.workSpace : SpaceProg → Word → Nat
  | .fromWordProg p, x => p.space x []
  | .countMaj coinBound p, x =>
      let m := coinBound.eval x.length
      let peak := (Finset.univ : Finset (Fin (2 ^ m))).sup fun r => p.space x (bitsOfFin m r)
      2 * m + 1 + peak
  | .not s, x => s.workSpace x + 1
  | .and s₁ s₂, x => max (s₁.workSpace x) (s₂.workSpace x) + 1
  | .or s₁ s₂, x => max (s₁.workSpace x) (s₂.workSpace x) + 1


end PNP.Gill77ProbMachineModelCore
