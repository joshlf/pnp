/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PV1BoundedArithmetic
import Mathlib.Logic.Equiv.Defs

/-!
# Bellantoni–Cook (1992) Safe Recursion on Notation: Core Algebra, Poly-Max Bounding, & Separation

This module formalizes Stephen Bellantoni and Stephen Cook's (1992) implicit characterization of
polynomial-time computation via the two-sorted (tiered) function algebra `BC` of **safe recursion on
binary notation**, with **zero explicit size bounds, zero clocks, and zero smash (`#`) primitives**.

## Main Components

1. **Binary Words, Exact Word–Number Isomorphisms, & Tiered Environments (`Section 1`):**
   - Defines binary words `Word := List Bool`, the exact dyadic bijection `wordNatIso : Word ≃ Nat`,
     and the sentinel-terminated positive binary encoding `encodeWordBC` / `decodeWordBC`
     (`wordPosIso : Word ≃ {n : Nat // 1 ≤ n}`) satisfying `bitLen (encodeWordBC w) = w.length + 1`.
   - Provides tiered input-vector helpers (`emptyEnv`, `appendEnv`, `sumBitLen`) relating additive
     normal bit-lengths `∑ i, |x i|` to maximum bit-lengths `maxBitLen`.

2. **Bellantoni–Cook Tiered Function Algebra `BCFunc m n` (`Section 2`):**
   - Formalizes `BCFunc m n` (`m` *normal* arguments separated by `;` from `n` *safe* arguments)
     over `zeroBC`, `projNormal`, `projSafe`, safe binary successors `s0Safe (; y) = 2y` and
     `s1Safe (; y) = 2y + 1`, safe binary predecessor `predSafe (; y) = y / 2`, safe parity
     conditional `condSafe (; a, b, c)`, tier-disciplined **safe composition** (`safeComp`, forbidding
     safe arguments inside normal slots), and **safe recursion on notation** (`safeRec`, recursing on
     a normal argument while passing the recursive value strictly into a safe slot).
   - Defines standard evaluation `evalSafeRec` and `evalBC` along with structural combinators.

3. **Fundamental Poly-Max Bit-Length Bounding Lemma (`Section 3`):**
   - Proves **Theorem 1 (`bc_poly_max_bitLen_bound`)** constructively (`[propext, Quot.sound]`, zero
     `Classical.choice`): every `f : BCFunc m n` admits an explicit monotone univariate polynomial
     `polyBoundBC f` such that for all `xs : Fin m → Nat` and `ys : Fin n → Nat`,
     `bitLen (evalBC f xs ys) ≤ polyBoundBC f (sumBitLen xs) + maxBitLen ys`.
   - Derives the pure-normal polynomial bound (`bc_normal_poly_bitLen_bound`), the safe-only additive
     constant bound (`bc_safe_only_const_overhead`), and the combined-vector envelope `pv1EnvBC`
     (`bc_combined_poly_bitLen_bound`) consumed by the `BC → PV₁` compiler in
     `PNP.BellantoniCookFPCharacterization`.

4. **Pure `BC` Arithmetic, Bitwise, Smash, & Pad Library (`Section 4`):**
   - Constructs safe right/left shifts (`shrBC`, `shlBC`), bit extraction (`bitAtBC`), sentinel
     bit-reversal (`revSentinelBC`), low-bit truncation and concatenation (`modPow2BC`,
     `concatLowBC`), bounded zero/order/equality/min tests (`isZeroLowBC`, `leLowBC`, `eqLowBC`,
     `minLowBC`), ripple-carry safe and normal addition (`addSafeBC`, `addNormBC`), safe and normal
     successor and bit-length (`succSafeBC`, `succNormBC`, `bitLenSafeBC`, `bitLenNormBC`), normal
     multiplication (`mulNormBC`), normal and safe-padded smash (`smashNormBC`, `smashSafeBC`), and
     general monotone polynomial pad builders (`polyPadBC`).

5. **Impredicative Safe-Substitution Obstruction (`Section 5`):**
   - Defines `UnsafeBCFunc m n` by dropping the `n = 0` tier guard on normal slots in `safeComp`,
     constructs `exp2Unsafe : UnsafeBCFunc 1 0` (`x ↦ 2 ^ x`, bit-length `x + 1`) and
     `superTwoPowUnsafe : UnsafeBCFunc 1 0` (`x ↦ 2 ^ (2 ^ |x|)`) in `O(1)` AST constructors, and
     proves `unsafeComp_yields_exponential`, `exp2_not_in_BCFunc`, and strict containment
     `bc_strict_subset_unsafeBC`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace PNP.BellantoniCookSafeRecCore

open PNP.PV1BoundedArithmetic

/-! ## Section 1: Binary Words, Exact Isomorphisms (`wordNatIso`), & Tiered Environments -/

/-- Binary word over `{false, true}` (matching `PNP.BinaryMachine.Word`). -/
abbrev Word := List Bool

/-- Bijective dyadic encoding of binary words into `Nat` (`[] ↦ 0`, `false :: w ↦ 2n + 1`,
`true :: w ↦ 2n + 2`), distinguishing leading/trailing zeros without collisions. -/
def dyadicWordToNat : Word → Nat
  | [] => 0
  | false :: w => 2 * dyadicWordToNat w + 1
  | true :: w => 2 * dyadicWordToNat w + 2

/-- Inverse dyadic decoding of `Nat` into binary words `Word`. -/
def natToDyadicWord : Nat → Word
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: natToDyadicWord (n / 2)
termination_by n => n
decreasing_by omega

/-- `natToDyadicWord` is a left inverse to `dyadicWordToNat`. -/
@[simp] theorem natToDyadicWord_dyadicWordToNat :
    ∀ w : Word, natToDyadicWord (dyadicWordToNat w) = w
  | [] => by simp only [dyadicWordToNat]; rw [natToDyadicWord]
  | false :: w => by
      simp only [dyadicWordToNat]
      rw [natToDyadicWord]
      have hm : decide ((2 * dyadicWordToNat w) % 2 = 1) = false := decide_eq_false (by omega)
      have hd : (2 * dyadicWordToNat w) / 2 = dyadicWordToNat w := by omega
      rw [hm, hd, natToDyadicWord_dyadicWordToNat w]
  | true :: w => by
      simp only [dyadicWordToNat]
      change natToDyadicWord ((2 * dyadicWordToNat w + 1) + 1) = true :: w
      rw [natToDyadicWord]
      have hm : decide ((2 * dyadicWordToNat w + 1) % 2 = 1) = true := decide_eq_true (by omega)
      have hd : (2 * dyadicWordToNat w + 1) / 2 = dyadicWordToNat w := by omega
      rw [hm, hd, natToDyadicWord_dyadicWordToNat w]

/-- `dyadicWordToNat` is a right inverse to `natToDyadicWord`. -/
@[simp] theorem dyadicWordToNat_natToDyadicWord (n : Nat) :
    dyadicWordToNat (natToDyadicWord n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => rw [natToDyadicWord]; rfl
      | succ m =>
          rw [natToDyadicWord]
          have hsub := ih (m / 2) (by omega)
          rcases Decidable.em (m % 2 = 1) with hodd | heven
          · rw [decide_eq_true hodd, dyadicWordToNat, hsub]
            omega
          · rw [decide_eq_false heven, dyadicWordToNat, hsub]
            omega

/-- Exact choice-free bijection `Word ≃ Nat` via dyadic notation. -/
def wordNatIso : Word ≃ Nat where
  toFun := dyadicWordToNat
  invFun := natToDyadicWord
  left_inv := natToDyadicWord_dyadicWordToNat
  right_inv := dyadicWordToNat_natToDyadicWord

/-- Sentinel-terminated LSB-first binary word encoding into positive `Nat` (`[] ↦ 1`,
`b :: w ↦ 2 * encodeWordBC w + bit b`), matching `encodeWordNZ` with exact bit-length `|w| + 1`. -/
def encodeWordBC : Word → Nat
  | [] => 1
  | b :: w => 2 * encodeWordBC w + if b then 1 else 0

/-- `encodeWordBC w` is always strictly positive (`1 ≤ encodeWordBC w`). -/
theorem encodeWordBC_pos : ∀ w : Word, 1 ≤ encodeWordBC w
  | [] => Nat.le_refl 1
  | b :: w => by
      have ih := encodeWordBC_pos w
      simp only [encodeWordBC]
      cases b <;> omega

/-- Exact bit-length of `encodeWordBC w`: `bitLen (encodeWordBC w) = w.length + 1`. -/
@[simp] theorem bitLen_encodeWordBC : ∀ w : Word, bitLen (encodeWordBC w) = w.length + 1
  | [] => bitLen_one
  | false :: w => by
      have hpos := encodeWordBC_pos w
      simp only [encodeWordBC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_cons]
      rw [bitLen_pos (by omega), Nat.mul_div_right _ Nat.zero_lt_two, bitLen_encodeWordBC w]
  | true :: w => by
      simp only [encodeWordBC, ↓reduceIte, List.length_cons, bitLen_s1, bitLen_encodeWordBC w]

/-- Decode a positive sentinel-terminated natural number back into a `Word`. -/
def decodeWordBC : Nat → Word
  | 0 => []
  | n + 1 =>
      if (n + 1) / 2 = 0 then []
      else decide ((n + 1) % 2 = 1) :: decodeWordBC ((n + 1) / 2)
termination_by n => n
decreasing_by omega

/-- `decodeWordBC` is a left inverse to `encodeWordBC` on all binary words. -/
@[simp] theorem decodeWordBC_encodeWordBC : ∀ w : Word, decodeWordBC (encodeWordBC w) = w
  | [] => by simp only [encodeWordBC]; rw [decodeWordBC]; simp
  | false :: w => by
      have hpos := encodeWordBC_pos w
      simp only [encodeWordBC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hexp : 2 * encodeWordBC w = (2 * encodeWordBC w - 1) + 1 := by omega
      rw [hexp, decodeWordBC, ← hexp]
      have hdiv : (2 * encodeWordBC w) / 2 = encodeWordBC w := by omega
      have hnz : encodeWordBC w ≠ 0 := by omega
      have hmod : decide ((2 * encodeWordBC w) % 2 = 1) = false := decide_eq_false (by omega)
      simp only [hdiv, hnz, ↓reduceIte, hmod, decodeWordBC_encodeWordBC w]
  | true :: w => by
      have hpos := encodeWordBC_pos w
      simp only [encodeWordBC, ↓reduceIte]
      rw [decodeWordBC]
      have hdiv : (2 * encodeWordBC w + 1) / 2 = encodeWordBC w := by omega
      have hnz : encodeWordBC w ≠ 0 := by omega
      have hmod : decide ((2 * encodeWordBC w + 1) % 2 = 1) = true := decide_eq_true (by omega)
      simp only [hdiv, hnz, ↓reduceIte, hmod, decodeWordBC_encodeWordBC w]

/-- `encodeWordBC` is a right inverse to `decodeWordBC` on all positive natural numbers `1 ≤ n`. -/
theorem encodeWordBC_decodeWordBC {n : Nat} (hn : 1 ≤ n) : encodeWordBC (decodeWordBC n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ m =>
          rw [decodeWordBC]
          rcases Nat.eq_zero_or_pos ((m + 1) / 2) with hz | hpos
          · simp only [hz, ↓reduceIte, encodeWordBC]
            omega
          · have hne : (m + 1) / 2 ≠ 0 := Nat.ne_of_gt hpos
            have hrec := ih ((m + 1) / 2) (by omega) hpos
            simp only [hne, ↓reduceIte, encodeWordBC, hrec]
            rcases Decidable.em ((m + 1) % 2 = 1) with hodd | heven
            · rw [decide_eq_true hodd]; simp only [↓reduceIte]; omega
            · rw [decide_eq_false heven]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Exact bijection `Word ≃ {n : Nat // 1 ≤ n}` preserving linear bit-length `|w| + 1`. -/
def wordPosIso : Word ≃ {n : Nat // 1 ≤ n} where
  toFun w := ⟨encodeWordBC w, encodeWordBC_pos w⟩
  invFun n := decodeWordBC n.val
  left_inv := decodeWordBC_encodeWordBC
  right_inv n := Subtype.ext (encodeWordBC_decodeWordBC n.property)

/-- Empty `Fin 0 → α` vector for zero-arity normal or safe slots. -/
def emptyEnv {α : Type} : Fin 0 → α := fun i => Fin.elim0 i

/-- Unary `Fin 1 → α` vector (`abbrev` so `vec1BC a i` reduces at `reducible` transparency). -/
abbrev vec1BC {α : Type} (a : α) : Fin 1 → α := fun _ => a

/-- Evaluation of `vec1BC` at `0`. -/
theorem vec1BC_zero {α : Type} (a : α) : vec1BC a 0 = a := rfl

/-- Evaluation of `vec2` at `0`. -/
@[simp] theorem vec2_zero_bc {α : Type} (a b : α) : vec2 a b 0 = a := rfl

/-- Evaluation of `vec2` at `1`. -/
@[simp] theorem vec2_one_bc {α : Type} (a b : α) : vec2 a b 1 = b := rfl

/-- Evaluation of `vec3` at `0`. -/
@[simp] theorem vec3_zero_bc {α : Type} (a b c : α) : vec3 a b c 0 = a := rfl

/-- Evaluation of `vec3` at `1`. -/
@[simp] theorem vec3_one_bc {α : Type} (a b c : α) : vec3 a b c 1 = b := rfl

/-- Evaluation of `vec3` at `2`. -/
@[simp] theorem vec3_two_bc {α : Type} (a b c : α) : vec3 a b c 2 = c := rfl

/-- Evaluation of `consEnv` at literal index `1`. -/
@[simp] theorem consEnv_one {k : Nat} (v : Nat) (ρ : Fin (k + 1) → Nat) :
    consEnv v ρ 1 = ρ 0 := rfl

/-- Evaluation of `consEnv` at literal index `2`. -/
@[simp] theorem consEnv_two {k : Nat} (v : Nat) (ρ : Fin (k + 2) → Nat) :
    consEnv v ρ 2 = ρ 1 := rfl

/-- Concatenate a `Fin m → α` normal vector and a `Fin n → α` safe vector into `Fin (m + n) → α`. -/
def appendEnv {α : Type} {m n : Nat} (xs : Fin m → α) (ys : Fin n → α) : Fin (m + n) → α :=
  fun k =>
    if h : k.val < m then xs ⟨k.val, h⟩
    else ys ⟨k.val - m, by omega⟩

/-- Left index lookup in `appendEnv xs ys`. -/
@[simp] theorem appendEnv_left {α : Type} {m n : Nat} (xs : Fin m → α) (ys : Fin n → α)
    (i : Fin m) : appendEnv xs ys ⟨i.val, by omega⟩ = xs i := by
  simp only [appendEnv, i.isLt, ↓reduceDIte]

/-- Right index lookup in `appendEnv xs ys`. -/
@[simp] theorem appendEnv_right {α : Type} {m n : Nat} (xs : Fin m → α) (ys : Fin n → α)
    (j : Fin n) : appendEnv xs ys ⟨m + j.val, by omega⟩ = ys j := by
  have hnl : ¬(m + j.val < m) := by omega
  simp only [appendEnv, hnl, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- `appendEnv xs emptyEnv` on `Fin (m + 0)` agrees with `xs` up to `Nat.add_zero`. -/
@[simp] theorem appendEnv_empty_right {α : Type} {m : Nat} (xs : Fin m → α) (i : Fin m) :
    appendEnv xs (emptyEnv (α := α)) i = xs i := by
  simp only [appendEnv, i.isLt, ↓reduceDIte]

/-- Prepending `v` to `xs` commutes with `appendEnv`: `appendEnv (consEnv v xs) ys = consEnv v (appendEnv xs ys)`
up to index arithmetic. -/
theorem appendEnv_consEnv_eq {m n : Nat} (v : Nat) (xs : Fin m → Nat) (ys : Fin n → Nat)
    (k : Fin (m + 1 + n)) :
    appendEnv (consEnv v xs) ys k =
      consEnv v (appendEnv xs ys) ⟨k.val, by have := k.isLt; omega⟩ := by
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
      simp only [appendEnv, Nat.zero_lt_succ, ↓reduceDIte]
      rfl
  | succ kv' =>
      change appendEnv (consEnv v xs) ys ⟨kv' + 1, hkv⟩ =
        appendEnv xs ys ⟨kv', by omega⟩
      rcases Decidable.em (kv' < m) with hk | hk
      · have hk1 : kv' + 1 < m + 1 := by omega
        simp only [appendEnv, hk1, hk, ↓reduceDIte]
        rfl
      · have hk1 : ¬(kv' + 1 < m + 1) := by omega
        simp only [appendEnv, hk1, hk, ↓reduceDIte]
        have hsub : kv' + 1 - (m + 1) = kv' - m := by omega
        congr 1
        exact Fin.ext hsub

/-- Additive bit-length sum `∑_{i < m} bitLen (xs i)` over normal inputs `xs : Fin m → Nat`. -/
def sumBitLen : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, xs => bitLen (xs 0) + sumBitLen (tailEnv xs)

/-- `sumBitLen` on `Fin 0` is `0`. -/
@[simp] theorem sumBitLen_zero (xs : Fin 0 → Nat) : sumBitLen xs = 0 := rfl

/-- `sumBitLen` on `consEnv z xs` adds `bitLen z`. -/
@[simp] theorem sumBitLen_consEnv {m : Nat} (z : Nat) (xs : Fin m → Nat) :
    sumBitLen (consEnv z xs) = bitLen z + sumBitLen xs := rfl

/-- Every coordinate `xs i` has bit-length bounded by `sumBitLen xs`. -/
theorem bitLen_le_sumBitLen : ∀ {m : Nat} (xs : Fin m → Nat) (i : Fin m),
    bitLen (xs i) ≤ sumBitLen xs
  | 0, _, i => Fin.elim0 i
  | _ + 1, xs, i => by
      cases i using Fin.cases with
      | zero => exact Nat.le_add_right _ _
      | succ j =>
          have ih := bitLen_le_sumBitLen (tailEnv xs) j
          change bitLen (tailEnv xs j) ≤ bitLen (xs 0) + sumBitLen (tailEnv xs)
          omega

/-- Pointwise bound on `sumBitLen` by a sum of polynomial envelopes. -/
theorem sumBitLen_le_sumPolyFin : ∀ {m : Nat} (xs : Fin m → Nat) (ps : Fin m → PolyBound)
    (L : Nat), (∀ i : Fin m, bitLen (xs i) ≤ (ps i).eval L) →
    sumBitLen xs ≤ (sumPolyFin ps).eval L
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, xs, ps, L, h => by
      simp only [sumBitLen, sumPolyFin]
      have h0 := h 0
      have hrest := sumBitLen_le_sumPolyFin (tailEnv xs) (fun j => ps j.succ) L (fun j => h j.succ)
      exact Nat.le_trans (Nat.add_le_add h0 hrest) (PolyBound.le_eval_add _ _ L)

/-- `sumBitLen xs ≤ m * maxBitLen xs` for every `Fin m → Nat` vector. -/
theorem sumBitLen_le_mul_maxBitLen : ∀ {m : Nat} (xs : Fin m → Nat),
    sumBitLen xs ≤ m * maxBitLen xs
  | 0, _ => Nat.zero_le _
  | m + 1, xs => by
      simp only [sumBitLen, maxBitLen]
      have h0 : bitLen (xs 0) ≤ Nat.max (bitLen (xs 0)) (maxBitLen (tailEnv xs)) :=
        Nat.le_max_left _ _
      have htail : sumBitLen (tailEnv xs) ≤ m * Nat.max (bitLen (xs 0)) (maxBitLen (tailEnv xs)) :=
        Nat.le_trans (sumBitLen_le_mul_maxBitLen (tailEnv xs))
          (Nat.mul_le_mul_left m (Nat.le_max_right _ _))
      rw [Nat.succ_mul]
      omega

/-- Both `maxBitLen xs` and `maxBitLen ys` are bounded by `maxBitLen (appendEnv xs ys)`. -/
theorem maxBitLen_le_appendEnv {m n : Nat} (xs : Fin m → Nat) (ys : Fin n → Nat) :
    maxBitLen xs ≤ maxBitLen (appendEnv xs ys) ∧ maxBitLen ys ≤ maxBitLen (appendEnv xs ys) := by
  constructor
  · exact maxBitLen_le fun i => by
      rw [← appendEnv_left xs ys i]
      exact bitLen_le_maxBitLen (appendEnv xs ys) ⟨i.val, by omega⟩
  · exact maxBitLen_le fun j => by
      rw [← appendEnv_right xs ys j]
      exact bitLen_le_maxBitLen (appendEnv xs ys) ⟨m + j.val, by omega⟩

/-- `maxBitLen emptyEnv = 0`. -/
@[simp] theorem maxBitLen_empty : maxBitLen (emptyEnv (α := Nat)) = 0 := rfl

/-- Repeated halving decreases bit-length by `k`: `bitLen (x / 2 ^ k) = bitLen x - k`. -/
theorem bitLen_div_two_pow (x : Nat) : ∀ k : Nat, bitLen (x / 2 ^ k) = bitLen x - k
  | 0 => by simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
  | k + 1 => by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, bitLen_div_two, bitLen_div_two_pow x k]
      omega

/-! ## Section 2: Bellantoni–Cook (1992) Function Algebra `BCFunc m n` & Standard Semantics -/

/-- Exact Bellantoni–Cook (1992, Definition 2.1) two-sorted function algebra `BCFunc m n`,
taking `m` **normal** arguments `x₁, …, xₘ` and `n` **safe** arguments `y₁, …, yₙ`:
- **Zero explicit bounds, zero clocks, and zero smash (`#`) primitives** appear in the syntax.
- `safeComp` enforces tier separation: normal argument slots of `h` accept only pure-normal
  functions `gs i : BCFunc m 0` (`n = 0`), whereas safe slots accept `ts j : BCFunc m n`.
- `safeRec` recurses on binary notation of normal `z` while passing the recursive value strictly
  into safe slot `0` of `h0, h1 : BCFunc (m + 1) (n + 1)`. -/
inductive BCFunc : Nat → Nat → Type
  | zeroBC : BCFunc 0 0
  | projNormal {m n : Nat} (i : Fin m) : BCFunc m n
  | projSafe {m n : Nat} (j : Fin n) : BCFunc m n
  | s0Safe : BCFunc 0 1
  | s1Safe : BCFunc 0 1
  | predSafe : BCFunc 0 1
  | condSafe : BCFunc 0 3
  | safeComp {p q m n : Nat} (h : BCFunc p q)
      (gs : Fin p → BCFunc m 0) (ts : Fin q → BCFunc m n) : BCFunc m n
  | safeRec {m n : Nat} (g : BCFunc m n)
      (h0 h1 : BCFunc (m + 1) (n + 1)) : BCFunc (m + 1) n

/-- Unbounded binary-notation recursion operator underlying `BCFunc.safeRec`:
at `0` returns `base`; at `cur > 0` recurses on `cur / 2` and dispatches on `cur % 2` with
ZERO cap/truncation. -/
def evalSafeRec (base : Nat) (step0 step1 : Nat → Nat → Nat) : Nat → Nat
  | 0 => base
  | z + 1 =>
      let cur := z + 1
      let prev := evalSafeRec base step0 step1 (cur / 2)
      if cur % 2 = 0 then step0 (cur / 2) prev else step1 (cur / 2) prev
termination_by z => z
decreasing_by omega

/-- `evalSafeRec` at `0` reduces to `base`. -/
@[simp] theorem evalSafeRec_zero (base : Nat) (step0 step1 : Nat → Nat → Nat) :
    evalSafeRec base step0 step1 0 = base := by
  rw [evalSafeRec]

/-- `evalSafeRec` at nonzero `cur` steps from `cur / 2` using parity `cur % 2`. -/
theorem evalSafeRec_pos (base : Nat) (step0 step1 : Nat → Nat → Nat) {cur : Nat} (h : cur ≠ 0) :
    evalSafeRec base step0 step1 cur =
      if cur % 2 = 0 then step0 (cur / 2) (evalSafeRec base step0 step1 (cur / 2))
      else step1 (cur / 2) (evalSafeRec base step0 step1 (cur / 2)) := by
  cases cur with
  | zero => exact absurd rfl h
  | succ z => rw [evalSafeRec]

/-- `evalSafeRec` on nonzero `2 * z` (`z ≠ 0`) invokes `step0 z`. -/
theorem evalSafeRec_s0 (base : Nat) (step0 step1 : Nat → Nat → Nat) {z : Nat} (hz : z ≠ 0) :
    evalSafeRec base step0 step1 (2 * z) = step0 z (evalSafeRec base step0 step1 z) := by
  rw [evalSafeRec_pos base step0 step1 (by omega)]
  have hm : (2 * z) % 2 = 0 := by omega
  have hd : (2 * z) / 2 = z := by omega
  simp only [hm, hd, ↓reduceIte]

/-- `evalSafeRec` on `2 * z + 1` invokes `step1 z`. -/
@[simp] theorem evalSafeRec_s1 (base : Nat) (step0 step1 : Nat → Nat → Nat) (z : Nat) :
    evalSafeRec base step0 step1 (2 * z + 1) = step1 z (evalSafeRec base step0 step1 z) := by
  rw [evalSafeRec_pos base step0 step1 (by omega)]
  have hm : (2 * z + 1) % 2 ≠ 0 := by omega
  have hd : (2 * z + 1) / 2 = z := by omega
  simp only [hm, hd, ↓reduceIte]

/-- Standard natural-number semantics of `BCFunc m n` on normal inputs `xs : Fin m → Nat` and
safe inputs `ys : Fin n → Nat`. -/
def evalBC : ∀ {m n : Nat}, BCFunc m n → (Fin m → Nat) → (Fin n → Nat) → Nat
  | _, _, .zeroBC, _, _ => 0
  | _, _, .projNormal i, xs, _ => xs i
  | _, _, .projSafe j, _, ys => ys j
  | _, _, .s0Safe, _, ys => 2 * ys 0
  | _, _, .s1Safe, _, ys => 2 * ys 0 + 1
  | _, _, .predSafe, _, ys => ys 0 / 2
  | _, _, .condSafe, _, ys => if ys 0 % 2 = 0 then ys 1 else ys 2
  | _, _, .safeComp h gs ts, xs, ys =>
      evalBC h (fun i => evalBC (gs i) xs emptyEnv) (fun j => evalBC (ts j) xs ys)
  | _, _, .safeRec g h0 h1, xs, ys =>
      let rest := tailEnv xs
      evalSafeRec
        (evalBC g rest ys)
        (fun z' prev => evalBC h0 (consEnv z' rest) (consEnv prev ys))
        (fun z' prev => evalBC h1 (consEnv z' rest) (consEnv prev ys))
        (xs 0)

/-- Constant `0` in `BCFunc m n` at arbitrary arities `(m, n)`. -/
def zeroConstBC (m n : Nat) : BCFunc m n :=
  .safeComp .zeroBC emptyEnv emptyEnv

/-- `zeroConstBC m n` evaluates to `0`. -/
@[simp] theorem evalBC_zeroConstBC {m n : Nat} (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (zeroConstBC m n) xs ys = 0 := rfl

/-- Apply `s0Safe` (`v ↦ 2 * v`) to any `t : BCFunc m n`. -/
def s0On {m n : Nat} (t : BCFunc m n) : BCFunc m n :=
  .safeComp .s0Safe emptyEnv (vec1BC t)

/-- `s0On t` evaluates to `2 * evalBC t xs ys`. -/
@[simp] theorem evalBC_s0On {m n : Nat} (t : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (s0On t) xs ys = 2 * evalBC t xs ys := rfl

/-- Apply `s1Safe` (`v ↦ 2 * v + 1`) to any `t : BCFunc m n`. -/
def s1On {m n : Nat} (t : BCFunc m n) : BCFunc m n :=
  .safeComp .s1Safe emptyEnv (vec1BC t)

/-- `s1On t` evaluates to `2 * evalBC t xs ys + 1`. -/
@[simp] theorem evalBC_s1On {m n : Nat} (t : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (s1On t) xs ys = 2 * evalBC t xs ys + 1 := rfl

/-- Apply `predSafe` (`v ↦ v / 2`) to any `t : BCFunc m n`. -/
def predOn {m n : Nat} (t : BCFunc m n) : BCFunc m n :=
  .safeComp .predSafe emptyEnv (vec1BC t)

/-- `predOn t` evaluates to `evalBC t xs ys / 2`. -/
@[simp] theorem evalBC_predOn {m n : Nat} (t : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (predOn t) xs ys = evalBC t xs ys / 2 := rfl

/-- Apply `condSafe` (`if a % 2 = 0 then b else c`) to `a, b, c : BCFunc m n`. -/
def condOn {m n : Nat} (a b c : BCFunc m n) : BCFunc m n :=
  .safeComp .condSafe emptyEnv (vec3 a b c)

/-- `condOn a b c` evaluates to `if evalBC a xs ys % 2 = 0 then evalBC b xs ys else evalBC c xs ys`. -/
@[simp] theorem evalBC_condOn {m n : Nat} (a b c : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (condOn a b c) xs ys =
      if evalBC a xs ys % 2 = 0 then evalBC b xs ys else evalBC c xs ys := rfl

/-- Constant `1` (`2 * 0 + 1`) in `BCFunc m n` at arbitrary arities `(m, n)`. -/
def oneConstBC (m n : Nat) : BCFunc m n :=
  s1On (zeroConstBC m n)

/-- `oneConstBC m n` evaluates to `1`. -/
@[simp] theorem evalBC_oneConstBC {m n : Nat} (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (oneConstBC m n) xs ys = 1 := rfl

/-- Embed any natural number constant `k : Nat` into `BCFunc m n` in binary (`O(|k|)` size). -/
def natConstBC (m n : Nat) : Nat → BCFunc m n
  | 0 => zeroConstBC m n
  | k + 1 =>
      if (k + 1) % 2 = 0 then s0On (natConstBC m n ((k + 1) / 2))
      else s1On (natConstBC m n ((k + 1) / 2))
termination_by k => k
decreasing_by all_goals omega

/-- `natConstBC m n k` evaluates to `k` on all inputs. -/
@[simp] theorem evalBC_natConstBC (m n : Nat) (k : Nat) (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (natConstBC m n k) xs ys = k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      cases k with
      | zero => rw [natConstBC]; rfl
      | succ c =>
          rw [natConstBC]
          have hsub := ih ((c + 1) / 2) (by omega)
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm
          · simp only [hm, ↓reduceIte, evalBC_s0On, hsub]; omega
          · simp only [hm, ↓reduceIte, evalBC_s1On, hsub]; omega

/-- Promote all `n` safe arguments of `f : BCFunc m n` into normal arguments, yielding
`promoteAllNormal f : BCFunc (m + n) 0`. -/
def promoteAllNormal {m n : Nat} (f : BCFunc m n) : BCFunc (m + n) 0 :=
  .safeComp f
    (fun i => .projNormal ⟨i.val, by omega⟩)
    (fun j => .projNormal ⟨m + j.val, by omega⟩)

/-- `promoteAllNormal f` evaluates on `appendEnv xs ys` identically to `evalBC f xs ys`. -/
@[simp] theorem evalBC_promoteAllNormal {m n : Nat} (f : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (promoteAllNormal f) (appendEnv xs ys) emptyEnv = evalBC f xs ys := by
  simp only [promoteAllNormal, evalBC]
  have hx : (fun i : Fin m => appendEnv xs ys ⟨i.val, by omega⟩) = xs :=
    funext fun i => appendEnv_left xs ys i
  have hy : (fun j : Fin n => appendEnv xs ys ⟨m + j.val, by omega⟩) = ys :=
    funext fun j => appendEnv_right xs ys j
  rw [hx, hy]

/-! ## Section 3: Theorem 1 — Fundamental Poly-Max Bit-Length Bounding Lemma -/

/-- Constructive monotone polynomial envelope `polyEnvBC f : PolyBound` assigned structurally to
each `f : BCFunc m n` for Bellantoni & Cook's Poly-Max Bounding Lemma. -/
def polyEnvBC : ∀ {m n : Nat}, BCFunc m n → PolyBound
  | _, _, .zeroBC => PolyBound.const 0
  | _, _, .projNormal _ => PolyBound.id
  | _, _, .projSafe _ => PolyBound.const 0
  | _, _, .s0Safe => PolyBound.const 0
  | _, _, .s1Safe => PolyBound.const 0
  | _, _, .predSafe => PolyBound.const 0
  | _, _, .condSafe => PolyBound.const 0
  | _, _, .safeComp h gs ts =>
      ((polyEnvBC h).comp (sumPolyFin (fun i => polyEnvBC (gs i)))).add
        (maxPolyFin (fun j => polyEnvBC (ts j)))
  | _, _, .safeRec g h0 h1 =>
      (PolyBound.id.mul ((polyEnvBC h0).max (polyEnvBC h1))).add (polyEnvBC g)

/-- Explicit univariate polynomial `polyBoundBC f : Nat → Nat` bounding normal bit-length growth
of `f : BCFunc m n`. -/
def polyBoundBC {m n : Nat} (f : BCFunc m n) (L : Nat) : Nat :=
  (polyEnvBC f).eval L

/-- `polyBoundBC f` is monotone on `Nat`. -/
theorem polyBoundBC_mono {m n : Nat} (f : BCFunc m n) {L₁ L₂ : Nat} (h : L₁ ≤ L₂) :
    polyBoundBC f L₁ ≤ polyBoundBC f L₂ :=
  (polyEnvBC f).eval_mono h

/-- `polyBoundBC f` is bounded by an explicit monomial `c * (L + 1) ^ d` with `1 ≤ c`. -/
theorem polyBoundBC_is_poly {m n : Nat} (f : BCFunc m n) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ L : Nat, polyBoundBC f L ≤ c * (L + 1) ^ d :=
  ⟨(polyEnvBC f).coeff, (polyEnvBC f).deg, (polyEnvBC f).coeff_pos, fun _ => Nat.le_refl _⟩

/-- **Theorem 1 — Bellantoni–Cook (1992, Lemma 2.2) Fundamental Poly-Max Bit-Length Bounding Lemma
(`[propext, Quot.sound]`, 100% choice-free):**
For every `f : BCFunc m n`, normal inputs `xs : Fin m → Nat`, and safe inputs `ys : Fin n → Nat`,
`bitLen (evalBC f xs ys) ≤ polyBoundBC f (sumBitLen xs) + maxBitLen ys`.
Crucially, `maxBitLen ys` enters only *additively* with coefficient `1` (`+ max_j |y_j|`), never
multiplicatively or inside `polyBoundBC`, so iterating step functions along `|z|` recursive bits
adds `|z| · q(|z| + ∑ |x_i|)` rather than squaring the safe accumulator. -/
theorem bc_poly_max_bitLen_bound :
    ∀ {m n : Nat} (f : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat),
      bitLen (evalBC f xs ys) ≤ polyBoundBC f (sumBitLen xs) + maxBitLen ys
  | _, _, .zeroBC, _, _ => by
      simp only [evalBC, bitLen_zero]
      exact Nat.zero_le _
  | _, _, .projNormal i, xs, ys => by
      simp only [evalBC, polyBoundBC, polyEnvBC, PolyBound.eval_id]
      have h := bitLen_le_sumBitLen xs i
      omega
  | _, _, .projSafe j, xs, ys => by
      simp only [evalBC, polyBoundBC, polyEnvBC, PolyBound.eval_const]
      have h := bitLen_le_maxBitLen ys j
      omega
  | _, _, .s0Safe, xs, ys => by
      simp only [evalBC, polyBoundBC, polyEnvBC, PolyBound.eval_const]
      have h1 := bitLen_s0_le (ys 0)
      have h2 := bitLen_le_maxBitLen ys 0
      omega
  | _, _, .s1Safe, xs, ys => by
      simp only [evalBC, bitLen_s1, polyBoundBC, polyEnvBC, PolyBound.eval_const]
      have h2 := bitLen_le_maxBitLen ys 0
      omega
  | _, _, .predSafe, xs, ys => by
      simp only [evalBC, bitLen_div_two, polyBoundBC, polyEnvBC, PolyBound.eval_const]
      have h2 := bitLen_le_maxBitLen ys 0
      omega
  | _, _, .condSafe, xs, ys => by
      simp only [evalBC, polyBoundBC, polyEnvBC, PolyBound.eval_const]
      rcases Decidable.em (ys 0 % 2 = 0) with he | ho
      · simp only [he, ↓reduceIte]
        have h := bitLen_le_maxBitLen ys 1
        omega
      · simp only [ho, ↓reduceIte]
        have h := bitLen_le_maxBitLen ys 2
        omega
  | _, _, .safeComp h gs ts, xs, ys => by
      simp only [evalBC, polyBoundBC, polyEnvBC]
      set L := sumBitLen xs
      set M := maxBitLen ys
      set x' := fun i => evalBC (gs i) xs emptyEnv
      set y' := fun j => evalBC (ts j) xs ys
      have hx_each : ∀ i, bitLen (x' i) ≤ (polyEnvBC (gs i)).eval L := by
        intro i
        have ihg := bc_poly_max_bitLen_bound (gs i) xs emptyEnv
        simpa only [polyBoundBC, maxBitLen_empty, Nat.add_zero] using ihg
      have hx_sum : sumBitLen x' ≤ (sumPolyFin (fun i => polyEnvBC (gs i))).eval L :=
        sumBitLen_le_sumPolyFin x' (fun i => polyEnvBC (gs i)) L hx_each
      have hy_max : maxBitLen y' ≤ (maxPolyFin (fun j => polyEnvBC (ts j))).eval L + M := by
        refine maxBitLen_le fun j => ?_
        have iht : bitLen (y' j) ≤ (polyEnvBC (ts j)).eval L + M :=
          bc_poly_max_bitLen_bound (ts j) xs ys
        have hdom := le_eval_maxPolyFin (fun k => polyEnvBC (ts k)) j L
        omega
      have ihh := bc_poly_max_bitLen_bound h x' y'
      dsimp only [polyBoundBC] at ihh
      have hcomp : (polyEnvBC h).eval (sumBitLen x') ≤
          ((polyEnvBC h).comp (sumPolyFin (fun i => polyEnvBC (gs i)))).eval L :=
        Nat.le_trans ((polyEnvBC h).eval_mono hx_sum) (PolyBound.le_eval_comp _ _ L)
      have hadd := PolyBound.le_eval_add
        ((polyEnvBC h).comp (sumPolyFin (fun i => polyEnvBC (gs i))))
        (maxPolyFin (fun j => polyEnvBC (ts j))) L
      omega
  | _, _, .safeRec g h0 h1, xs, ys => by
      simp only [evalBC, polyBoundBC, polyEnvBC]
      set rest := tailEnv xs
      set Lr := sumBitLen rest
      set M := maxBitLen ys
      set q := (polyEnvBC h0).max (polyEnvBC h1)
      have hrec : ∀ cur : Nat,
          bitLen (evalSafeRec (evalBC g rest ys)
            (fun z' prev => evalBC h0 (consEnv z' rest) (consEnv prev ys))
            (fun z' prev => evalBC h1 (consEnv z' rest) (consEnv prev ys)) cur) ≤
            bitLen cur * q.eval (bitLen cur + Lr) + (polyEnvBC g).eval Lr + M := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            cases cur with
            | zero =>
                rw [evalSafeRec_zero, bitLen_zero, Nat.zero_mul, Nat.zero_add]
                exact bc_poly_max_bitLen_bound g rest ys
            | succ c =>
                have hlt : (c + 1) / 2 < c + 1 := Nat.div_lt_self (Nat.succ_pos c) Nat.one_lt_two
                have hbit : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 :=
                  bitLen_pos (Nat.succ_ne_zero c)
                have ih_prev := ih ((c + 1) / 2) hlt
                have hq_mono : q.eval (bitLen ((c + 1) / 2) + Lr) ≤ q.eval (bitLen (c + 1) + Lr) :=
                  q.eval_mono (by omega)
                set prev := evalSafeRec (evalBC g rest ys)
                  (fun z' pr => evalBC h0 (consEnv z' rest) (consEnv pr ys))
                  (fun z' pr => evalBC h1 (consEnv z' rest) (consEnv pr ys)) ((c + 1) / 2)
                have hprev_bd :
                    bitLen prev ≤
                    bitLen ((c + 1) / 2) * q.eval (bitLen (c + 1) + Lr) +
                      (polyEnvBC g).eval Lr + M := by
                  have hmul := Nat.mul_le_mul_left (bitLen ((c + 1) / 2)) hq_mono
                  omega
                have hmax_safe : maxBitLen (consEnv prev ys) ≤
                    bitLen ((c + 1) / 2) * q.eval (bitLen (c + 1) + Lr) +
                      (polyEnvBC g).eval Lr + M := by
                  rw [maxBitLen_consEnv]
                  exact Nat.max_le.mpr ⟨hprev_bd, by omega⟩
                rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
                rcases Decidable.em ((c + 1) % 2 = 0) with hev | hodd
                · simp only [hev, ↓reduceIte]
                  have ih0 : bitLen (evalBC h0 (consEnv ((c + 1) / 2) rest) (consEnv prev ys)) ≤
                      (polyEnvBC h0).eval (bitLen ((c + 1) / 2) + Lr) +
                        maxBitLen (consEnv prev ys) :=
                    bc_poly_max_bitLen_bound h0 (consEnv ((c + 1) / 2) rest) (consEnv prev ys)
                  have h0_le : (polyEnvBC h0).eval (bitLen ((c + 1) / 2) + Lr) ≤
                      q.eval (bitLen (c + 1) + Lr) :=
                    Nat.le_trans (PolyBound.le_eval_max_left _ _ _) hq_mono
                  have hstep : bitLen (evalBC h0 (consEnv ((c + 1) / 2) rest) (consEnv prev ys)) ≤
                      (bitLen ((c + 1) / 2) + 1) * q.eval (bitLen (c + 1) + Lr) +
                        (polyEnvBC g).eval Lr + M := by
                    rw [Nat.add_mul, Nat.one_mul]
                    omega
                  rwa [← hbit] at hstep
                · simp only [hodd, ↓reduceIte]
                  have ih1 : bitLen (evalBC h1 (consEnv ((c + 1) / 2) rest) (consEnv prev ys)) ≤
                      (polyEnvBC h1).eval (bitLen ((c + 1) / 2) + Lr) +
                        maxBitLen (consEnv prev ys) :=
                    bc_poly_max_bitLen_bound h1 (consEnv ((c + 1) / 2) rest) (consEnv prev ys)
                  have h1_le : (polyEnvBC h1).eval (bitLen ((c + 1) / 2) + Lr) ≤
                      q.eval (bitLen (c + 1) + Lr) :=
                    Nat.le_trans (PolyBound.le_eval_max_right _ _ _) hq_mono
                  have hstep : bitLen (evalBC h1 (consEnv ((c + 1) / 2) rest) (consEnv prev ys)) ≤
                      (bitLen ((c + 1) / 2) + 1) * q.eval (bitLen (c + 1) + Lr) +
                        (polyEnvBC g).eval Lr + M := by
                    rw [Nat.add_mul, Nat.one_mul]
                    omega
                  rwa [← hbit] at hstep
      have h0_spec := hrec (xs 0)
      set Ltot := sumBitLen xs
      have hLtot : bitLen (xs 0) + Lr = Ltot := rfl
      rw [hLtot] at h0_spec
      have h1 : bitLen (xs 0) * q.eval Ltot ≤ (PolyBound.id.mul q).eval Ltot := by
        rw [PolyBound.eval_mul, PolyBound.eval_id]
        exact Nat.mul_le_mul_right _ (by omega : bitLen (xs 0) ≤ Ltot + 1)
      have h2 : (polyEnvBC g).eval Lr ≤ (polyEnvBC g).eval Ltot :=
        (polyEnvBC g).eval_mono (by omega : Lr ≤ Ltot)
      have hadd := PolyBound.le_eval_add (PolyBound.id.mul q) (polyEnvBC g) Ltot
      omega

/-- Pure-normal specialization (`n = 0`): every `f : BCFunc m 0` has polynomial output bit-length
`bitLen (evalBC f xs emptyEnv) ≤ polyBoundBC f (sumBitLen xs)`. -/
theorem bc_normal_poly_bitLen_bound {m : Nat} (f : BCFunc m 0) (xs : Fin m → Nat) :
    bitLen (evalBC f xs emptyEnv) ≤ polyBoundBC f (sumBitLen xs) := by
  simpa only [maxBitLen_empty, Nat.add_zero] using bc_poly_max_bitLen_bound f xs emptyEnv

/-- Pure-safe specialization (`m = 0`): any `f : BCFunc 0 n` with zero normal inputs can increase
the maximum safe input bit-length by at most a fixed additive constant `polyBoundBC f 0`. -/
theorem bc_safe_only_const_overhead {n : Nat} (f : BCFunc 0 n) (ys : Fin n → Nat) :
    bitLen (evalBC f emptyEnv ys) ≤ polyBoundBC f 0 + maxBitLen ys := by
  simpa only [sumBitLen_zero] using bc_poly_max_bitLen_bound f emptyEnv ys

/-- Combined-vector polynomial envelope `pv1EnvBC f : PolyBound` bounding `bitLen (evalBC f xs ys)`
in terms of `maxBitLen (appendEnv xs ys)`. -/
def pv1EnvBC {m n : Nat} (f : BCFunc m n) : PolyBound :=
  ((polyEnvBC f).comp ⟨m + 1, 1, Nat.succ_pos m⟩).add PolyBound.id

/-- Every `f : BCFunc m n` satisfies `bitLen (evalBC f xs ys) ≤ (pv1EnvBC f).eval (maxBitLen (appendEnv xs ys))`. -/
theorem bc_combined_poly_bitLen_bound {m n : Nat} (f : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    bitLen (evalBC f xs ys) ≤ (pv1EnvBC f).eval (maxBitLen (appendEnv xs ys)) := by
  let Z := maxBitLen (appendEnv xs ys)
  have hmain := bc_poly_max_bitLen_bound f xs ys
  have ⟨hmx, hmy⟩ := maxBitLen_le_appendEnv xs ys
  have hsum : sumBitLen xs ≤ (⟨m + 1, 1, Nat.succ_pos m⟩ : PolyBound).eval Z := by
    simp only [PolyBound.eval, Nat.pow_one]
    have h1 := sumBitLen_le_mul_maxBitLen xs
    have h2 : m * maxBitLen xs ≤ m * Z := Nat.mul_le_mul_left m hmx
    have h3 : m * Z ≤ (m + 1) * (Z + 1) := Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ Z)
    omega
  have hp : polyBoundBC f (sumBitLen xs) ≤
      ((polyEnvBC f).comp ⟨m + 1, 1, Nat.succ_pos m⟩).eval Z :=
    Nat.le_trans ((polyEnvBC f).eval_mono hsum) (PolyBound.le_eval_comp _ _ Z)
  have hid : maxBitLen ys ≤ PolyBound.id.eval Z := by
    simp only [PolyBound.eval_id]; omega
  unfold pv1EnvBC
  exact Nat.le_trans hmain (Nat.le_trans (Nat.add_le_add hp hid) (PolyBound.le_eval_add _ _ Z))

/-! ## Section 4: Pure `BC` Arithmetic, Bitwise, Smash, & Polynomial Pad Library -/

/-- Projection of normal argument `i` under `evalBC`. -/
@[simp] theorem evalBC_projNormal {m n : Nat} (i : Fin m)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.projNormal i) xs ys = xs i := rfl

/-- Projection of safe argument `j` under `evalBC`. -/
@[simp] theorem evalBC_projSafe {m n : Nat} (j : Fin n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.projSafe j) xs ys = ys j := rfl

/-- Non-expanding composition rule for `BCFunc 0 1` under `evalBC`. -/
@[simp] theorem evalBC_comp01 {m n : Nat} (f : BCFunc 0 1) (t : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.safeComp f emptyEnv (vec1BC t)) xs ys =
      evalBC f emptyEnv (vec1BC (evalBC t xs ys)) := by
  simp only [evalBC]
  congr 1
  funext i; exact Fin.elim0 i

/-- Non-expanding composition rule for `BCFunc 1 0` under `evalBC`. -/
@[simp] theorem evalBC_comp10 {m n : Nat} (f : BCFunc 1 0) (g : BCFunc m 0)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.safeComp f (vec1BC g) emptyEnv) xs ys =
      evalBC f (vec1BC (evalBC g xs emptyEnv)) emptyEnv := by
  simp only [evalBC]
  congr 1
  funext j; exact Fin.elim0 j

/-- Non-expanding composition rule for `BCFunc 1 1` under `evalBC`. -/
@[simp] theorem evalBC_comp11 {m n : Nat} (f : BCFunc 1 1) (g : BCFunc m 0) (t : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.safeComp f (vec1BC g) (vec1BC t)) xs ys =
      evalBC f (vec1BC (evalBC g xs emptyEnv)) (vec1BC (evalBC t xs ys)) := rfl

/-- Non-expanding composition rule for `BCFunc 1 2` under `evalBC`. -/
@[simp] theorem evalBC_comp12 {m n : Nat} (f : BCFunc 1 2) (g : BCFunc m 0) (t1 t2 : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.safeComp f (vec1BC g) (vec2 t1 t2)) xs ys =
      evalBC f (vec1BC (evalBC g xs emptyEnv)) (vec2 (evalBC t1 xs ys) (evalBC t2 xs ys)) := by
  simp only [evalBC]
  congr 1
  funext j; simp only [vec2]; rcases Decidable.em (j.val = 0) with h | h <;> simp only [h, ↓reduceIte]

/-- Non-expanding composition rule for `BCFunc 2 0` under `evalBC`. -/
@[simp] theorem evalBC_comp20 {m n : Nat} (f : BCFunc 2 0) (g1 g2 : BCFunc m 0)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.safeComp f (vec2 g1 g2) emptyEnv) xs ys =
      evalBC f (vec2 (evalBC g1 xs emptyEnv) (evalBC g2 xs emptyEnv)) emptyEnv := by
  simp only [evalBC]
  congr 1
  · funext i; simp only [vec2]; rcases Decidable.em (i.val = 0) with h | h <;> simp only [h, ↓reduceIte]
  · funext j; exact Fin.elim0 j

/-- Non-expanding composition rule for `BCFunc 2 1` under `evalBC`. -/
@[simp] theorem evalBC_comp21 {m n : Nat} (f : BCFunc 2 1) (g1 g2 : BCFunc m 0) (t : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.safeComp f (vec2 g1 g2) (vec1BC t)) xs ys =
      evalBC f (vec2 (evalBC g1 xs emptyEnv) (evalBC g2 xs emptyEnv))
        (vec1BC (evalBC t xs ys)) := by
  simp only [evalBC]
  congr 1
  funext i; simp only [vec2]; rcases Decidable.em (i.val = 0) with h | h <;> simp only [h, ↓reduceIte]

/-- Non-expanding composition rule for `BCFunc 2 2` under `evalBC`. -/
@[simp] theorem evalBC_comp22 {m n : Nat} (f : BCFunc 2 2) (g1 g2 : BCFunc m 0)
    (t1 t2 : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (.safeComp f (vec2 g1 g2) (vec2 t1 t2)) xs ys =
      evalBC f (vec2 (evalBC g1 xs emptyEnv) (evalBC g2 xs emptyEnv))
        (vec2 (evalBC t1 xs ys) (evalBC t2 xs ys)) := by
  simp only [evalBC]
  congr 1
  · funext i; simp only [vec2]; rcases Decidable.em (i.val = 0) with h | h <;> simp only [h, ↓reduceIte]
  · funext j; simp only [vec2]; rcases Decidable.em (j.val = 0) with h | h <;> simp only [h, ↓reduceIte]

/-- Clean unary-normal unfolding of `safeRec` (`m = 0`), eliminating `tailEnv` on `Fin 1`. -/
theorem evalBC_safeRec1 {n : Nat} (g : BCFunc 0 n) (h0 h1 : BCFunc 1 (n + 1))
    (w : Nat) (ys : Fin n → Nat) :
    evalBC (.safeRec g h0 h1) (vec1BC w) ys =
      evalSafeRec (evalBC g emptyEnv ys)
        (fun z' prev => evalBC h0 (vec1BC z') (consEnv prev ys))
        (fun z' prev => evalBC h1 (vec1BC z') (consEnv prev ys))
        w := by
  simp only [evalBC]
  have he0 : tailEnv (vec1BC w) = emptyEnv := funext fun i => Fin.elim0 i
  have he1 : ∀ z', consEnv z' emptyEnv = vec1BC z' := fun z' => by
    funext i; rcases i with ⟨iv, hiv⟩
    have hiv0 : iv = 0 := by omega
    subst hiv0; rfl
  simp only [he0, he1]

/-- Clean binary-normal unfolding of `safeRec` (`m = 1`), normalizing `tailEnv (vec2 z w)`. -/
theorem evalBC_safeRec2 {n : Nat} (g : BCFunc 1 n) (h0 h1 : BCFunc 2 (n + 1))
    (z w : Nat) (ys : Fin n → Nat) :
    evalBC (.safeRec g h0 h1) (vec2 z w) ys =
      evalSafeRec (evalBC g (vec1BC w) ys)
        (fun z' prev => evalBC h0 (vec2 z' w) (consEnv prev ys))
        (fun z' prev => evalBC h1 (vec2 z' w) (consEnv prev ys))
        z := by
  simp only [evalBC]
  have he1 : tailEnv (vec2 z w) = vec1BC w := funext fun _ => rfl
  have he2 : ∀ z', consEnv z' (vec1BC w) = vec2 z' w := fun _ => by
    funext i; rcases i with ⟨iv, hiv⟩; cases iv with
    | zero => rfl
    | succ i1 =>
        have hi0 : i1 = 0 := by omega
        subst hi0; rfl
  simp only [he1, he2, vec2_zero_bc]

/-- Safe right-shift `shrBC : BCFunc 1 1` computing `(w ; y) ↦ y / 2 ^ (bitLen w)` with zero
explicit bounds or smash primitives. -/
def shrBC : BCFunc 1 1 :=
  .safeRec (.projSafe 0) (predOn (.projSafe 0)) (predOn (.projSafe 0))

/-- Exact evaluation of `shrBC`: `evalBC shrBC (vec1BC w) (vec1BC y) = y / 2 ^ (bitLen w)`. -/
@[simp] theorem evalBC_shrBC (w y : Nat) :
    evalBC shrBC (vec1BC w) (vec1BC y) = y / 2 ^ (bitLen w) := by
  rw [shrBC, evalBC_safeRec1]
  simp only [evalBC_predOn, evalBC_projSafe, consEnv_zero]
  induction w using Nat.strongRecOn with
  | ind w ih =>
      cases w with
      | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.pow_zero, Nat.div_one]
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c),
            Nat.pow_succ, ← Nat.div_div_eq_div_mul, hsub]
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;> simp only [hm, ↓reduceIte]

/-- Safe base-4 right-shift `shr4BC : BCFunc 1 1` computing `(w ; y) ↦ y / 4 ^ (bitLen w)`. -/
def shr4BC : BCFunc 1 1 :=
  .safeRec (.projSafe 0) (predOn (predOn (.projSafe 0))) (predOn (predOn (.projSafe 0)))

/-- Exact evaluation of `shr4BC`: `evalBC shr4BC (vec1BC w) (vec1BC y) = y / 4 ^ (bitLen w)`. -/
@[simp] theorem evalBC_shr4BC (w y : Nat) :
    evalBC shr4BC (vec1BC w) (vec1BC y) = y / 4 ^ (bitLen w) := by
  rw [shr4BC, evalBC_safeRec1]
  simp only [evalBC_predOn, evalBC_projSafe, consEnv_zero]
  induction w using Nat.strongRecOn with
  | ind w ih =>
      cases w with
      | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.pow_zero, Nat.div_one]
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c),
            Nat.pow_succ, ← Nat.div_div_eq_div_mul, hsub]
          have hdiv4 : ∀ v : Nat, v / 2 / 2 = v / 4 := fun _ => by omega
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;> simp only [hm, ↓reduceIte, hdiv4]

/-- Safe left-shift `shlBC : BCFunc 1 1` computing `(w ; y) ↦ 2 ^ (bitLen w) * y`. -/
def shlBC : BCFunc 1 1 :=
  .safeRec (.projSafe 0) (s0On (.projSafe 0)) (s0On (.projSafe 0))

/-- Exact evaluation of `shlBC`: `evalBC shlBC (vec1BC w) (vec1BC y) = 2 ^ (bitLen w) * y`. -/
@[simp] theorem evalBC_shlBC (w y : Nat) :
    evalBC shlBC (vec1BC w) (vec1BC y) = 2 ^ (bitLen w) * y := by
  rw [shlBC, evalBC_safeRec1]
  simp only [evalBC_s0On, evalBC_projSafe, consEnv_zero]
  induction w using Nat.strongRecOn with
  | ind w ih =>
      cases w with
      | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.pow_zero, Nat.one_mul]
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c),
            Nat.pow_succ, hsub]
          have hmul : 2 * (2 ^ bitLen ((c + 1) / 2) * y) = 2 ^ bitLen ((c + 1) / 2) * 2 * y := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ bitLen ((c + 1) / 2))]
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;> simp only [hm, ↓reduceIte, hmul]

/-- Safe parity extraction `parityBC : BCFunc 0 1` computing `(; y) ↦ y % 2`. -/
def parityBC : BCFunc 0 1 :=
  condOn (.projSafe 0) (zeroConstBC 0 1) (oneConstBC 0 1)

/-- `parityBC` evaluates to `y % 2`. -/
@[simp] theorem evalBC_parityBC (y : Nat) :
    evalBC parityBC emptyEnv (vec1BC y) = y % 2 := by
  simp only [parityBC, evalBC_condOn, evalBC_projSafe, evalBC_zeroConstBC, evalBC_oneConstBC]
  rcases Decidable.em (y % 2 = 0) with h | h <;> simp only [h, ↓reduceIte] <;> omega

/-- Safe bit extraction `bitAtBC : BCFunc 1 1` computing `(w ; y) ↦ (y / 2 ^ (bitLen w)) % 2`. -/
def bitAtBC : BCFunc 1 1 :=
  .safeComp parityBC emptyEnv (vec1BC shrBC)

/-- `bitAtBC` extracts bit `bitLen w` of safe argument `y`. -/
@[simp] theorem evalBC_bitAtBC (w y : Nat) :
    evalBC bitAtBC (vec1BC w) (vec1BC y) = (y / 2 ^ (bitLen w)) % 2 := by
  simp only [bitAtBC, evalBC_comp01, evalBC_shrBC, evalBC_parityBC]

/-- Pure-normal remaining-shift helper `remShiftNormBC : BCFunc 2 0` computing
`(z', w ;) ↦ w / 2 ^ (bitLen z' + 1)`, whose bit-length is `bitLen w - (bitLen z' + 1)`. -/
def remShiftNormBC : BCFunc 2 0 :=
  .safeComp shrBC (vec1BC (s1On (.projNormal 0))) (vec1BC (.projNormal 1))

/-- Exact evaluation of `remShiftNormBC`. -/
@[simp] theorem evalBC_remShiftNormBC (z' w : Nat) :
    evalBC remShiftNormBC (vec2 z' w) emptyEnv = w / 2 ^ (bitLen z' + 1) := by
  simp only [remShiftNormBC, evalBC_comp11, evalBC_s1On, evalBC_projNormal, vec2_zero_bc,
    vec2_one_bc, evalBC_shrBC, bitLen_s1]

/-- Bit-length of `remShiftNormBC (z', w)` equals `bitLen w - (bitLen z' + 1)`. -/
@[simp] theorem bitLen_evalBC_remShiftNormBC (z' w : Nat) :
    bitLen (evalBC remShiftNormBC (vec2 z' w) emptyEnv) = bitLen w - (bitLen z' + 1) := by
  rw [evalBC_remShiftNormBC, bitLen_div_two_pow]

/-- Arithmetic specification of `K`-bit sentinel bit-reversal: starts at `1` and shifts in bits
`0, 1, …, K - 1` of `y` from LSB to MSB. -/
def revSentinelNat : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, y => 2 * revSentinelNat k y + (y / 2 ^ k) % 2

/-- Reading bit `j < K` of `revSentinelNat K y` recovers bit `K - 1 - j` of `y`. -/
theorem revSentinelNat_bit {K j : Nat} (hj : j < K) (y : Nat) :
    (revSentinelNat K y / 2 ^ j) % 2 = (y / 2 ^ (K - 1 - j)) % 2 := by
  induction K generalizing j with
  | zero => omega
  | succ k ih =>
      simp only [revSentinelNat]
      cases j with
      | zero =>
          simp only [Nat.pow_zero, Nat.div_one, Nat.add_sub_cancel, Nat.sub_zero]
          omega
      | succ j' =>
          have hj' : j' < k := by omega
          have hdiv : (2 * revSentinelNat k y + (y / 2 ^ k) % 2) / 2 ^ (j' + 1) =
              revSentinelNat k y / 2 ^ j' := by
            rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
            have hd2 : (2 * revSentinelNat k y + (y / 2 ^ k) % 2) / 2 = revSentinelNat k y := by
              omega
            rw [hd2]
          rw [hdiv, ih hj']
          have hsub : k - 1 - j' = k + 1 - 1 - (j' + 1) := by omega
          rw [hsub]

/-- Step function for `revSentinelBC`: shifts bit `|z'|` of `y` (`projSafe 1`) into `r` (`projSafe 0`). -/
private def stepRevBitBC : BCFunc 1 2 :=
  condOn (.safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 1)))
    (s0On (.projSafe 0)) (s1On (.projSafe 0))

/-- Safe `|w|`-bit sentinel reversal `revSentinelBC : BCFunc 1 1` computing
`(w ; y) ↦ revSentinelNat (bitLen w) y`. -/
def revSentinelBC : BCFunc 1 1 :=
  .safeRec (oneConstBC 0 1) stepRevBitBC stepRevBitBC

/-- Exact evaluation of `revSentinelBC`. -/
@[simp] theorem evalBC_revSentinelBC (w y : Nat) :
    evalBC revSentinelBC (vec1BC w) (vec1BC y) = revSentinelNat (bitLen w) y := by
  rw [revSentinelBC, evalBC_safeRec1]
  simp only [evalBC_oneConstBC, stepRevBitBC, evalBC_condOn, evalBC_comp11, evalBC_projNormal,
    evalBC_projSafe, consEnv_zero, consEnv_one, evalBC_shrBC, evalBC_s0On, evalBC_s1On]
  induction w using Nat.strongRecOn with
  | ind w ih =>
      cases w with
      | zero => rw [evalSafeRec_zero, bitLen_zero]; rfl
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c), hsub]
          set k := bitLen ((c + 1) / 2)
          have hite : (if (y / 2 ^ k) % 2 = 0 then 2 * revSentinelNat k y
              else 2 * revSentinelNat k y + 1) =
              2 * revSentinelNat k y + (y / 2 ^ k) % 2 := by
            rcases Decidable.em ((y / 2 ^ k) % 2 = 0) with hb | hb <;>
              simp only [hb, ↓reduceIte] <;> omega
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;>
            simp only [hm, ↓reduceIte, revSentinelNat] <;> exact hite

/-- Step function for `shiftInFromRevBC`: shifts bit `|z'|` of `u` (`projSafe 2`) into `r` (`projSafe 0`). -/
private def stepShiftInBC : BCFunc 1 3 :=
  condOn (.safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 2)))
    (s0On (.projSafe 0)) (s1On (.projSafe 0))

/-- Shift the lowest `|w|` bits of `u` (LSB-to-MSB) onto initial accumulator `hi`. -/
def shiftInFromRevBC : BCFunc 1 2 :=
  .safeRec (.projSafe 0) stepShiftInBC stepShiftInBC

private theorem mod_mul_right_mod_core (x a b : Nat) : (x % (a * b)) % a = x % a := by
  conv_rhs => rw [← Nat.div_add_mod x (a * b), Nat.mul_assoc, Nat.mul_add_mod]

private theorem mod_two_pow_succ_eq (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := by
  have hx := Nat.div_add_mod x (2 ^ k)
  have hq := Nat.div_add_mod (x / 2 ^ k) 2
  have hr : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
  have hlt : 2 ^ k * ((x / 2 ^ k) % 2) + x % 2 ^ k < 2 ^ k * 2 := by
    rcases Decidable.em ((x / 2 ^ k) % 2 = 0) with h0 | h1
    · rw [h0, Nat.mul_zero, Nat.zero_add]; omega
    · have h1' : (x / 2 ^ k) % 2 = 1 := by omega
      rw [h1', Nat.mul_one]; omega
  have htot : x = (2 ^ k * 2) * ((x / 2 ^ k) / 2) + (2 ^ k * ((x / 2 ^ k) % 2) + x % 2 ^ k) := by
    calc x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := hx.symm
      _ = 2 ^ k * (2 * ((x / 2 ^ k) / 2) + (x / 2 ^ k) % 2) + x % 2 ^ k := by rw [hq]
      _ = (2 ^ k * 2) * ((x / 2 ^ k) / 2) + (2 ^ k * ((x / 2 ^ k) % 2) + x % 2 ^ k) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  rw [Nat.pow_succ]
  conv_lhs => rw [htot]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.add_comm]

private theorem mod_pow_succ_div_eq (z d : Nat) :
    (z % 2 ^ (d + 1)) / 2 ^ d = (z / 2 ^ d) % 2 := by
  rw [mod_two_pow_succ_eq z d, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos d),
    Nat.div_eq_of_lt (Nat.mod_lt z (Nat.two_pow_pos d)), Nat.add_zero]

private theorem mod_pow_bit_eq {K d : Nat} (hd : d < K) (lo : Nat) :
    ((lo % 2 ^ K) / 2 ^ d) % 2 = (lo / 2 ^ d) % 2 := by
  rw [← mod_pow_succ_div_eq (lo % 2 ^ K) d, ← mod_pow_succ_div_eq lo d]
  have hpow : 2 ^ K = 2 ^ (d + 1) * 2 ^ (K - (d + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, mod_mul_right_mod_core]

/-- Safe low-bit concatenation `concatLowBC : BCFunc 1 2` computing
`(w ; hi, lo) ↦ hi * 2 ^ (bitLen w) + lo % 2 ^ (bitLen w)`. -/
def concatLowBC : BCFunc 1 2 :=
  .safeComp shiftInFromRevBC (vec1BC (.projNormal 0))
    (vec2 (.projSafe 0)
      (.safeComp revSentinelBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 1))))

/-- Exact evaluation of `concatLowBC`: `hi * 2 ^ |w| + lo % 2 ^ |w|`. -/
@[simp] theorem evalBC_concatLowBC (w hi lo : Nat) :
    evalBC concatLowBC (vec1BC w) (vec2 hi lo) =
      hi * 2 ^ (bitLen w) + lo % 2 ^ (bitLen w) := by
  set K := bitLen w
  set u := revSentinelNat K lo
  rw [concatLowBC, evalBC_comp12]
  simp only [evalBC_projNormal, evalBC_projSafe, vec2_zero_bc, vec2_one_bc, evalBC_comp11,
    evalBC_revSentinelBC]
  rw [shiftInFromRevBC, evalBC_safeRec1]
  simp only [evalBC_projSafe, vec2_zero_bc, stepShiftInBC, evalBC_condOn, evalBC_comp11,
    evalBC_projNormal, consEnv_zero, consEnv_one, consEnv_two, vec2_one_bc, evalBC_shrBC,
    evalBC_s0On, evalBC_s1On]
  have hloop : ∀ cur : Nat, bitLen cur ≤ K →
      evalSafeRec hi
        (fun z' prev => if (u / 2 ^ bitLen z') % 2 = 0 then 2 * prev else 2 * prev + 1)
        (fun z' prev => if (u / 2 ^ bitLen z') % 2 = 0 then 2 * prev else 2 * prev + 1)
        cur = hi * 2 ^ (bitLen cur) + (lo % 2 ^ K) / 2 ^ (K - bitLen cur) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hle
        cases cur with
        | zero =>
            rw [evalSafeRec_zero, bitLen_zero, Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
            have hlt : lo % 2 ^ K < 2 ^ K := Nat.mod_lt lo (Nat.two_pow_pos K)
            rw [Nat.div_eq_of_lt hlt, Nat.add_zero]
        | succ c =>
            have hbit : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 :=
              bitLen_pos (Nat.succ_ne_zero c)
            set m := bitLen ((c + 1) / 2)
            have hmK : m < K := by omega
            have hsub := ih ((c + 1) / 2) (by omega) (by omega)
            set prev := hi * 2 ^ m + (lo % 2 ^ K) / 2 ^ (K - m)
            have hbit_u : (u / 2 ^ m) % 2 = ((lo % 2 ^ K) / 2 ^ (K - 1 - m)) % 2 := by
              rw [revSentinelNat_bit hmK lo, mod_pow_bit_eq (by omega) lo]
            have hdiv_step : 2 * ((lo % 2 ^ K) / 2 ^ (K - m)) +
                ((lo % 2 ^ K) / 2 ^ (K - 1 - m)) % 2 =
                (lo % 2 ^ K) / 2 ^ (K - (m + 1)) := by
              have hexp : K - m = (K - 1 - m) + 1 := by omega
              have hexp2 : K - (m + 1) = K - 1 - m := by omega
              rw [hexp, hexp2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
              omega
            have hite : (if (u / 2 ^ m) % 2 = 0 then 2 * prev else 2 * prev + 1) =
                2 * prev + (u / 2 ^ m) % 2 := by
              rcases Decidable.em ((u / 2 ^ m) % 2 = 0) with hb | hb <;>
                simp only [hb, ↓reduceIte] <;> omega
            have hcomb : 2 * prev + (u / 2 ^ m) % 2 =
                hi * 2 ^ (m + 1) + (lo % 2 ^ K) / 2 ^ (K - (m + 1)) := by
              dsimp only [prev]
              rw [hbit_u, Nat.mul_add, ← hdiv_step, Nat.pow_succ,
                Nat.mul_comm 2 (hi * 2 ^ m), Nat.mul_assoc]
              omega
            rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
            rcases Decidable.em ((c + 1) % 2 = 0) with hm0 | hm0 <;>
              simp only [hm0, ↓reduceIte, hsub, hbit] <;> exact hite.trans hcomb
  have hfin := hloop w (Nat.le_refl K)
  simpa only [K, Nat.sub_self, Nat.pow_zero, Nat.div_one] using hfin

/-- Safe low-bit truncation `modPow2BC : BCFunc 1 1` computing `(w ; y) ↦ y % 2 ^ (bitLen w)`. -/
def modPow2BC : BCFunc 1 1 :=
  .safeComp concatLowBC (vec1BC (.projNormal 0)) (vec2 (zeroConstBC 1 1) (.projSafe 0))

/-- Exact evaluation of `modPow2BC`: `y % 2 ^ (bitLen w)`. -/
@[simp] theorem evalBC_modPow2BC (w y : Nat) :
    evalBC modPow2BC (vec1BC w) (vec1BC y) = y % 2 ^ (bitLen w) := by
  simp only [modPow2BC, evalBC_comp12, evalBC_projNormal, evalBC_zeroConstBC, evalBC_projSafe,
    evalBC_concatLowBC, Nat.zero_mul, Nat.zero_add]

/-- Step function for `isZeroLowBC`: keeps `r` when bit `|z'|` of `y` is `0`, else outputs `0`. -/
private def stepIsZeroLowBC : BCFunc 1 2 :=
  condOn (.safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 1)))
    (.projSafe 0) (zeroConstBC 1 2)

/-- Bounded zero-test `isZeroLowBC : BCFunc 1 1` computing
`(w ; y) ↦ if y % 2 ^ (bitLen w) = 0 then 1 else 0`. -/
def isZeroLowBC : BCFunc 1 1 :=
  .safeRec (oneConstBC 0 1) stepIsZeroLowBC stepIsZeroLowBC

/-- Exact evaluation of `isZeroLowBC`. -/
@[simp] theorem evalBC_isZeroLowBC (w y : Nat) :
    evalBC isZeroLowBC (vec1BC w) (vec1BC y) =
      if y % 2 ^ (bitLen w) = 0 then 1 else 0 := by
  rw [isZeroLowBC, evalBC_safeRec1]
  simp only [evalBC_oneConstBC, stepIsZeroLowBC, evalBC_condOn, evalBC_comp11, evalBC_projNormal,
    evalBC_projSafe, consEnv_zero, consEnv_one, evalBC_shrBC, evalBC_zeroConstBC]
  induction w using Nat.strongRecOn with
  | ind w ih =>
      cases w with
      | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.pow_zero, Nat.mod_one]; rfl
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c), hsub]
          set k := bitLen ((c + 1) / 2)
          have hdecomp := mod_two_pow_succ_eq y k
          have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
          have hite : (if (y / 2 ^ k) % 2 = 0 then if y % 2 ^ k = 0 then 1 else 0 else 0) =
              if y % 2 ^ (k + 1) = 0 then 1 else 0 := by
            rcases Decidable.em ((y / 2 ^ k) % 2 = 0) with hb | hb
            · simp only [hb, ↓reduceIte]
              rw [hdecomp, hb, Nat.mul_zero, Nat.add_zero]
            · have hb1 : (y / 2 ^ k) % 2 = 1 := by omega
              have hnz : y % 2 ^ (k + 1) ≠ 0 := by rw [hdecomp, hb1, Nat.mul_one]; omega
              simp only [hb, hnz, ↓reduceIte]
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;>
            simp only [hm, ↓reduceIte] <;> exact hite

/-- Step function for `leLowBC`: compares bit `|z'|` of `y1` and `y2` from LSB to MSB. -/
private def stepLeLowBC : BCFunc 1 3 :=
  let b1 : BCFunc 1 3 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 1))
  let b2 : BCFunc 1 3 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 2))
  condOn b1
    (condOn b2 (.projSafe 0) (oneConstBC 1 3))
    (condOn b2 (zeroConstBC 1 3) (.projSafe 0))

/-- Bounded numeric comparison `leLowBC : BCFunc 1 2` computing
`(w ; y1, y2) ↦ if y1 % 2 ^ (bitLen w) ≤ y2 % 2 ^ (bitLen w) then 1 else 0`. -/
def leLowBC : BCFunc 1 2 :=
  .safeRec (oneConstBC 0 2) stepLeLowBC stepLeLowBC

/-- Exact evaluation of `leLowBC`. -/
@[simp] theorem evalBC_leLowBC (w y1 y2 : Nat) :
    evalBC leLowBC (vec1BC w) (vec2 y1 y2) =
      if y1 % 2 ^ (bitLen w) ≤ y2 % 2 ^ (bitLen w) then 1 else 0 := by
  rw [leLowBC, evalBC_safeRec1]
  simp only [evalBC_oneConstBC, stepLeLowBC, evalBC_condOn, evalBC_comp11, evalBC_projNormal,
    evalBC_projSafe, consEnv_zero, consEnv_one, consEnv_two, vec2_zero_bc, vec2_one_bc,
    evalBC_shrBC, evalBC_zeroConstBC]
  induction w using Nat.strongRecOn with
  | ind w ih =>
      cases w with
      | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.pow_zero, Nat.mod_one]; rfl
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c), hsub]
          set k := bitLen ((c + 1) / 2)
          have hd1 := mod_two_pow_succ_eq y1 k
          have hd2 := mod_two_pow_succ_eq y2 k
          have hlt1 : y1 % 2 ^ k < 2 ^ k := Nat.mod_lt y1 (Nat.two_pow_pos k)
          have hlt2 : y2 % 2 ^ k < 2 ^ k := Nat.mod_lt y2 (Nat.two_pow_pos k)
          have hite :
              (if (y1 / 2 ^ k) % 2 = 0 then
                if (y2 / 2 ^ k) % 2 = 0 then if y1 % 2 ^ k ≤ y2 % 2 ^ k then 1 else 0 else 1
              else
                if (y2 / 2 ^ k) % 2 = 0 then 0 else if y1 % 2 ^ k ≤ y2 % 2 ^ k then 1 else 0) =
              if y1 % 2 ^ (k + 1) ≤ y2 % 2 ^ (k + 1) then 1 else 0 := by
            rcases Decidable.em ((y1 / 2 ^ k) % 2 = 0) with hb1 | hb1 <;>
              rcases Decidable.em ((y2 / 2 ^ k) % 2 = 0) with hb2 | hb2
            · simp only [hb1, hb2, ↓reduceIte, hd1, hd2, Nat.mul_zero, Nat.add_zero]
            · have hb2' : (y2 / 2 ^ k) % 2 = 1 := by omega
              have hle : y1 % 2 ^ (k + 1) ≤ y2 % 2 ^ (k + 1) := by
                rw [hd1, hd2, hb1, hb2']; omega
              simp only [hb1, hb2, hle, ↓reduceIte]
            · have hb1' : (y1 / 2 ^ k) % 2 = 1 := by omega
              have hnle : ¬(y1 % 2 ^ (k + 1) ≤ y2 % 2 ^ (k + 1)) := by
                rw [hd1, hd2, hb1', hb2]; omega
              simp only [hb1, hb2, hnle, ↓reduceIte]
            · have hb1' : (y1 / 2 ^ k) % 2 = 1 := by omega
              have hb2' : (y2 / 2 ^ k) % 2 = 1 := by omega
              simp only [hb1, hb2, ↓reduceIte, hd1, hd2]
              rw [hb1', hb2', Nat.mul_one]
              rcases Decidable.em (y1 % 2 ^ k ≤ y2 % 2 ^ k) with hle0 | hle0
              · have hle1 : y1 % 2 ^ k + 2 ^ k ≤ y2 % 2 ^ k + 2 ^ k := by omega
                simp only [hle0, hle1, ↓reduceIte]
              · have hnle1 : ¬(y1 % 2 ^ k + 2 ^ k ≤ y2 % 2 ^ k + 2 ^ k) := by omega
                simp only [hle0, hnle1, ↓reduceIte]
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;>
            simp only [hm, ↓reduceIte] <;> exact hite

/-- Bounded equality test `eqLowBC : BCFunc 1 2` computing
`(w ; y1, y2) ↦ if y1 % 2 ^ (bitLen w) = y2 % 2 ^ (bitLen w) then 1 else 0`. -/
def eqLowBC : BCFunc 1 2 :=
  condOn leLowBC (zeroConstBC 1 2)
    (.safeComp leLowBC (vec1BC (.projNormal 0)) (vec2 (.projSafe 1) (.projSafe 0)))

/-- Exact evaluation of `eqLowBC`. -/
@[simp] theorem evalBC_eqLowBC (w y1 y2 : Nat) :
    evalBC eqLowBC (vec1BC w) (vec2 y1 y2) =
      if y1 % 2 ^ (bitLen w) = y2 % 2 ^ (bitLen w) then 1 else 0 := by
  simp only [eqLowBC, evalBC_condOn, evalBC_leLowBC, evalBC_zeroConstBC, evalBC_comp12,
    evalBC_projNormal, evalBC_projSafe, vec2_zero_bc, vec2_one_bc]
  dsimp only [vec1BC]
  have h1m : 1 % 2 ≠ 0 := by decide
  rcases Decidable.em (y1 % 2 ^ bitLen w ≤ y2 % 2 ^ bitLen w) with h1 | h1 <;>
    rcases Decidable.em (y2 % 2 ^ bitLen w ≤ y1 % 2 ^ bitLen w) with h2 | h2
  · have heq : y1 % 2 ^ bitLen w = y2 % 2 ^ bitLen w := by omega
    simp only [h1, h2, h1m, heq, Nat.le_refl, ↓reduceIte]
  · have hne : y1 % 2 ^ bitLen w ≠ y2 % 2 ^ bitLen w := by omega
    simp only [h1, h2, h1m, hne, ↓reduceIte]
  · have hne : y1 % 2 ^ bitLen w ≠ y2 % 2 ^ bitLen w := by omega
    simp only [h1, hne, ↓reduceIte]
  · omega

/-- Bounded minimum `minLowBC : BCFunc 1 2` returning `y1` if
`y1 % 2 ^ (bitLen w) ≤ y2 % 2 ^ (bitLen w)`, and `y2` otherwise. -/
def minLowBC : BCFunc 1 2 :=
  condOn leLowBC (.projSafe 1) (.projSafe 0)

/-- Exact evaluation of `minLowBC`, specializing to `Nat.min y1 y2` whenever `|y1|, |y2| ≤ |w|`. -/
@[simp] theorem evalBC_minLowBC (w y1 y2 : Nat) :
    evalBC minLowBC (vec1BC w) (vec2 y1 y2) =
      if y1 % 2 ^ (bitLen w) ≤ y2 % 2 ^ (bitLen w) then y1 else y2 := by
  simp only [minLowBC, evalBC_condOn, evalBC_leLowBC, evalBC_projSafe, vec2_zero_bc, vec2_one_bc]
  have h1m : 1 % 2 ≠ 0 := by decide
  rcases Decidable.em (y1 % 2 ^ bitLen w ≤ y2 % 2 ^ bitLen w) with h | h <;>
    simp only [h, h1m, ↓reduceIte]

/-- When `bitLen y1 ≤ bitLen w` and `bitLen y2 ≤ bitLen w`, `minLowBC` computes `Nat.min y1 y2`. -/
theorem evalBC_minLowBC_of_bitLen_le {w y1 y2 : Nat}
    (h1 : bitLen y1 ≤ bitLen w) (h2 : bitLen y2 ≤ bitLen w) :
    evalBC minLowBC (vec1BC w) (vec2 y1 y2) = Nat.min y1 y2 := by
  rw [evalBC_minLowBC,
    Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp h1),
    Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp h2)]
  rcases Decidable.em (y1 ≤ y2) with hle | hle
  · simp only [hle, ↓reduceIte]; exact (Nat.min_eq_left hle).symm
  · simp only [hle, ↓reduceIte]; exact (Nat.min_eq_right (by omega)).symm

/-- Step function for ripple-carry `carryAtBC`: majority gate on `(bit_|z'|(y1), bit_|z'|(y2), c)`. -/
private def stepCarryAtBC : BCFunc 1 3 :=
  let b1 : BCFunc 1 3 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 1))
  let b2 : BCFunc 1 3 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 2))
  condOn b1
    (condOn b2 (zeroConstBC 1 3) (.projSafe 0))
    (condOn b2 (.projSafe 0) (oneConstBC 1 3))

/-- Ripple-carry function `carryAtBC : BCFunc 1 2` computing the carry out of the lowest `|z|` bits:
`((y1 % 2 ^ |z|) + (y2 % 2 ^ |z|)) / 2 ^ |z|`. -/
def carryAtBC : BCFunc 1 2 :=
  .safeRec (zeroConstBC 0 2) stepCarryAtBC stepCarryAtBC

private theorem div_le_one_of_lt_mul_two {a b : Nat} (h : a < b * 2) : a / b ≤ 1 := by
  have hd := Nat.div_add_mod a b
  rcases Decidable.em (a / b ≤ 1) with hle | hgt
  · exact hle
  · have hge2 : 2 ≤ a / b := by omega
    have hmul : b * 2 ≤ b * (a / b) := Nat.mul_le_mul_left b hge2
    omega

/-- Exact evaluation of `carryAtBC`. -/
@[simp] theorem evalBC_carryAtBC (z y1 y2 : Nat) :
    evalBC carryAtBC (vec1BC z) (vec2 y1 y2) =
      ((y1 % 2 ^ (bitLen z)) + (y2 % 2 ^ (bitLen z))) / 2 ^ (bitLen z) := by
  rw [carryAtBC, evalBC_safeRec1]
  simp only [evalBC_zeroConstBC, stepCarryAtBC, evalBC_condOn, evalBC_comp11, evalBC_projNormal,
    evalBC_projSafe, consEnv_zero, consEnv_one, consEnv_two, vec2_zero_bc, vec2_one_bc,
    evalBC_shrBC, evalBC_oneConstBC]
  induction z using Nat.strongRecOn with
  | ind z ih =>
      cases z with
      | zero => simp only [evalSafeRec_zero, bitLen_zero, Nat.pow_zero, Nat.mod_one]
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c), hsub]
          set k := bitLen ((c + 1) / 2)
          set prev := ((y1 % 2 ^ k) + (y2 % 2 ^ k)) / 2 ^ k
          have hd1 := mod_two_pow_succ_eq y1 k
          have hd2 := mod_two_pow_succ_eq y2 k
          have hlt1 : y1 % 2 ^ k < 2 ^ k := Nat.mod_lt y1 (Nat.two_pow_pos k)
          have hlt2 : y2 % 2 ^ k < 2 ^ k := Nat.mod_lt y2 (Nat.two_pow_pos k)
          have hdiv_prev := Nat.div_add_mod ((y1 % 2 ^ k) + (y2 % 2 ^ k)) (2 ^ k)
          have hrem_lt : ((y1 % 2 ^ k) + (y2 % 2 ^ k)) % 2 ^ k < 2 ^ k :=
            Nat.mod_lt _ (Nat.two_pow_pos k)
          have hprev_le : prev ≤ 1 :=
            div_le_one_of_lt_mul_two (by omega : (y1 % 2 ^ k) + (y2 % 2 ^ k) < 2 ^ k * 2)
          have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
          have hsum_eq : (y1 % 2 ^ (k + 1)) + (y2 % 2 ^ (k + 1)) =
              2 ^ k * (((y1 / 2 ^ k) % 2) + ((y2 / 2 ^ k) % 2) + prev) +
                ((y1 % 2 ^ k) + (y2 % 2 ^ k)) % 2 ^ k := by
            dsimp only [prev]; rw [hd1, hd2, Nat.mul_add, Nat.mul_add]; omega
          have hdiv_next : ((y1 % 2 ^ (k + 1)) + (y2 % 2 ^ (k + 1))) / 2 ^ (k + 1) =
              (((y1 / 2 ^ k) % 2) + ((y2 / 2 ^ k) % 2) + prev) / 2 := by
            rw [hsum_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
              Nat.mul_add_div hposk, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
          have hite :
              (if (y1 / 2 ^ k) % 2 = 0 then if (y2 / 2 ^ k) % 2 = 0 then 0 else prev
               else if (y2 / 2 ^ k) % 2 = 0 then prev else 1) =
              ((y1 % 2 ^ (k + 1)) + (y2 % 2 ^ (k + 1))) / 2 ^ (k + 1) := by
            rw [hdiv_next]
            rcases Decidable.em ((y1 / 2 ^ k) % 2 = 0) with hb1 | hb1 <;>
              rcases Decidable.em ((y2 / 2 ^ k) % 2 = 0) with hb2 | hb2 <;>
                simp only [hb1, hb2, ↓reduceIte] <;> omega
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;>
            simp only [hm, ↓reduceIte] <;> exact hite

/-- 3-way parity XOR append helper on `(b1, b2, b3)` shifting `0` or `1` onto `r`. -/
private def xor3AppendBC {m n : Nat} (r b1 b2 b3 : BCFunc m n) : BCFunc m n :=
  let s0r := s0On r
  let s1r := s1On r
  let eq12 := condOn b3 s0r s1r
  let ne12 := condOn b3 s1r s0r
  condOn b1 (condOn b2 eq12 ne12) (condOn b2 ne12 eq12)

private theorem evalBC_xor3AppendBC {m n : Nat} (r b1 b2 b3 : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (xor3AppendBC r b1 b2 b3) xs ys =
      2 * evalBC r xs ys + (evalBC b1 xs ys % 2 + evalBC b2 xs ys % 2 + evalBC b3 xs ys % 2) % 2 := by
  simp only [xor3AppendBC, evalBC_condOn, evalBC_s0On, evalBC_s1On]
  rcases Decidable.em (evalBC b1 xs ys % 2 = 0) with h1 | h1 <;>
    rcases Decidable.em (evalBC b2 xs ys % 2 = 0) with h2 | h2 <;>
      rcases Decidable.em (evalBC b3 xs ys % 2 = 0) with h3 | h3 <;>
        simp only [h1, h2, h3, ↓reduceIte] <;> omega

/-- Step function for `addSafeLoopBC`: computes sum bit `|w| - 1 - |z'|` via `remShiftNormBC` and `carryAtBC`. -/
private def stepAddSafeBC : BCFunc 2 3 :=
  let d : BCFunc 2 0 := remShiftNormBC
  let b1 : BCFunc 2 3 := .safeComp shrBC (vec1BC d) (vec1BC (.projSafe 1))
  let b2 : BCFunc 2 3 := .safeComp shrBC (vec1BC d) (vec1BC (.projSafe 2))
  let cin : BCFunc 2 3 := .safeComp carryAtBC (vec1BC d) (vec2 (.projSafe 1) (.projSafe 2))
  xor3AppendBC (.projSafe 0) b1 b2 cin

/-- Auxiliary two-normal-input addition loop `(z, w ; y1, y2)` accumulating the MSB-to-LSB bits of
`(y1 % 2 ^ |w|) + (y2 % 2 ^ |w|)`. -/
private def addSafeLoopBC : BCFunc 2 2 :=
  .safeRec
    (.safeComp carryAtBC (vec1BC (.projNormal 0)) (vec2 (.projSafe 0) (.projSafe 1)))
    stepAddSafeBC stepAddSafeBC

/-- Safe bounded addition `addSafeBC : BCFunc 1 2` computing
`(w ; y1, y2) ↦ (y1 % 2 ^ (bitLen w)) + (y2 % 2 ^ (bitLen w))`. -/
def addSafeBC : BCFunc 1 2 :=
  .safeComp addSafeLoopBC (vec2 (.projNormal 0) (.projNormal 0)) (vec2 (.projSafe 0) (.projSafe 1))

private theorem add_mod_bit_at {K j : Nat} (hj : j < K) (y1 y2 : Nat) :
    (((y1 % 2 ^ K) + (y2 % 2 ^ K)) / 2 ^ j) % 2 =
      ((y1 / 2 ^ j) % 2 + (y2 / 2 ^ j) % 2 +
        (((y1 % 2 ^ j) + (y2 % 2 ^ j)) / 2 ^ j) % 2) % 2 := by
  have hm1 : (y1 % 2 ^ K) % 2 ^ j = y1 % 2 ^ j := by
    have hpow : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact mod_mul_right_mod_core y1 (2 ^ j) _
  have hm2 : (y2 % 2 ^ K) % 2 ^ j = y2 % 2 ^ j := by
    have hpow : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact mod_mul_right_mod_core y2 (2 ^ j) _
  have hd1 := Nat.div_add_mod (y1 % 2 ^ K) (2 ^ j)
  have hd2 := Nat.div_add_mod (y2 % 2 ^ K) (2 ^ j)
  have hrem := Nat.div_add_mod ((y1 % 2 ^ j) + (y2 % 2 ^ j)) (2 ^ j)
  have hlt : ((y1 % 2 ^ j) + (y2 % 2 ^ j)) % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hlt1 : y1 % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hlt2 : y2 % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hc_le : ((y1 % 2 ^ j) + (y2 % 2 ^ j)) / 2 ^ j ≤ 1 :=
    div_le_one_of_lt_mul_two (by omega : (y1 % 2 ^ j) + (y2 % 2 ^ j) < 2 ^ j * 2)
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have htot : (y1 % 2 ^ K) + (y2 % 2 ^ K) =
      2 ^ j * ((y1 % 2 ^ K) / 2 ^ j + (y2 % 2 ^ K) / 2 ^ j +
        ((y1 % 2 ^ j) + (y2 % 2 ^ j)) / 2 ^ j) +
      ((y1 % 2 ^ j) + (y2 % 2 ^ j)) % 2 ^ j := by
    rw [hm1] at hd1; rw [hm2] at hd2; rw [Nat.mul_add, Nat.mul_add]; omega
  rw [htot, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hp1 := mod_pow_bit_eq hj y1
  have hp2 := mod_pow_bit_eq hj y2
  omega

/-- Exact evaluation of `addSafeBC`: `(y1 % 2 ^ |w|) + (y2 % 2 ^ |w|)`. -/
@[simp] theorem evalBC_addSafeBC (w y1 y2 : Nat) :
    evalBC addSafeBC (vec1BC w) (vec2 y1 y2) =
      (y1 % 2 ^ (bitLen w)) + (y2 % 2 ^ (bitLen w)) := by
  set K := bitLen w
  set S := (y1 % 2 ^ K) + (y2 % 2 ^ K)
  rw [addSafeBC, evalBC_comp22]
  simp only [evalBC_projNormal, evalBC_projSafe, vec2_zero_bc, vec2_one_bc]
  rw [addSafeLoopBC, evalBC_safeRec2]
  simp only [evalBC_comp12, evalBC_projNormal, evalBC_projSafe, vec2_zero_bc, vec2_one_bc,
    evalBC_carryAtBC, stepAddSafeBC, evalBC_xor3AppendBC, evalBC_comp11, consEnv_zero,
    consEnv_one, consEnv_two, evalBC_remShiftNormBC, evalBC_shrBC, bitLen_div_two_pow]
  have hloop : ∀ cur : Nat, bitLen cur ≤ K →
      evalSafeRec (S / 2 ^ K)
        (fun z' prev =>
          2 * prev +
            (((y1 / 2 ^ (K - (bitLen z' + 1))) % 2 +
              (y2 / 2 ^ (K - (bitLen z' + 1))) % 2 +
              (((y1 % 2 ^ (K - (bitLen z' + 1))) + (y2 % 2 ^ (K - (bitLen z' + 1)))) /
                2 ^ (K - (bitLen z' + 1))) % 2) % 2))
        (fun z' prev =>
          2 * prev +
            (((y1 / 2 ^ (K - (bitLen z' + 1))) % 2 +
              (y2 / 2 ^ (K - (bitLen z' + 1))) % 2 +
              (((y1 % 2 ^ (K - (bitLen z' + 1))) + (y2 % 2 ^ (K - (bitLen z' + 1)))) /
                2 ^ (K - (bitLen z' + 1))) % 2) % 2))
        cur = S / 2 ^ (K - bitLen cur) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hle
        cases cur with
        | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.sub_zero]
        | succ c =>
            have hbit : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 :=
              bitLen_pos (Nat.succ_ne_zero c)
            set m := bitLen ((c + 1) / 2)
            have hmK : m + 1 ≤ K := by omega
            have hsub := ih ((c + 1) / 2) (by omega) (by omega)
            have hj : K - (m + 1) < K := by omega
            have hcomb :
                2 * (S / 2 ^ (K - m)) +
                  (((y1 / 2 ^ (K - (m + 1))) % 2 + (y2 / 2 ^ (K - (m + 1))) % 2 +
                    (((y1 % 2 ^ (K - (m + 1))) + (y2 % 2 ^ (K - (m + 1)))) /
                      2 ^ (K - (m + 1))) % 2) % 2) =
                S / 2 ^ (K - (m + 1)) := by
              rw [← add_mod_bit_at hj y1 y2]
              have hexp : K - m = (K - (m + 1)) + 1 := by omega
              rw [hexp, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
              exact Nat.div_add_mod (S / 2 ^ (K - (m + 1))) 2
            rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
            rcases Decidable.em ((c + 1) % 2 = 0) with hm0 | hm0 <;>
              simp only [hm0, ↓reduceIte, hsub, hbit] <;> exact hcomb
  have hfin := hloop w (Nat.le_refl K)
  simpa only [K, Nat.sub_self, Nat.pow_zero, Nat.div_one] using hfin

/-- When `bitLen y1 ≤ bitLen w` and `bitLen y2 ≤ bitLen w`, `addSafeBC` computes `y1 + y2`. -/
theorem evalBC_addSafeBC_of_bitLen_le {w y1 y2 : Nat}
    (h1 : bitLen y1 ≤ bitLen w) (h2 : bitLen y2 ≤ bitLen w) :
    evalBC addSafeBC (vec1BC w) (vec2 y1 y2) = y1 + y2 := by
  rw [evalBC_addSafeBC,
    Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp h1),
    Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp h2)]

/-- Pure-normal all-ones word `onesNormBC : BCFunc 1 0` computing `x ↦ 2 ^ (bitLen x) - 1`. -/
def onesNormBC : BCFunc 1 0 :=
  .safeRec (zeroConstBC 0 0) (s1On (.projSafe 0)) (s1On (.projSafe 0))

/-- `onesNormBC` evaluates to `onesWord (bitLen x)` (of exact bit-length `bitLen x`). -/
@[simp] theorem evalBC_onesNormBC (x : Nat) :
    evalBC onesNormBC (vec1BC x) emptyEnv = onesWord (bitLen x) := by
  rw [onesNormBC, evalBC_safeRec1]
  simp only [evalBC_zeroConstBC, evalBC_s1On, evalBC_projSafe, consEnv_zero]
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [evalSafeRec_zero, bitLen_zero]; rfl
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c), hsub]
          have hones : 2 * onesWord (bitLen ((c + 1) / 2)) + 1 =
              onesWord (bitLen ((c + 1) / 2) + 1) := by
            unfold onesWord; rw [Nat.pow_succ]
            have hp : 1 ≤ 2 ^ bitLen ((c + 1) / 2) := Nat.one_le_two_pow
            omega
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;>
            simp only [hm, ↓reduceIte, hones]

/-- Pure-normal concatenated ones word `concatOnesNormBC : BCFunc 2 0` computing
`(x1, x2 ;) ↦ onesWord (bitLen x1 + bitLen x2)` of exact bit-length `|x1| + |x2|`. -/
def concatOnesNormBC : BCFunc 2 0 :=
  .safeRec onesNormBC (s1On (.projSafe 0)) (s1On (.projSafe 0))

/-- `concatOnesNormBC` evaluates to `onesWord (bitLen x1 + bitLen x2)`. -/
@[simp] theorem evalBC_concatOnesNormBC (x1 x2 : Nat) :
    evalBC concatOnesNormBC (vec2 x1 x2) emptyEnv = onesWord (bitLen x1 + bitLen x2) := by
  rw [concatOnesNormBC, evalBC_safeRec2]
  simp only [evalBC_onesNormBC, evalBC_s1On, evalBC_projSafe, consEnv_zero]
  induction x1 using Nat.strongRecOn with
  | ind z ih =>
      cases z with
      | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.zero_add]
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c), hsub]
          have hones : 2 * onesWord (bitLen ((c + 1) / 2) + bitLen x2) + 1 =
              onesWord (bitLen ((c + 1) / 2) + 1 + bitLen x2) := by
            unfold onesWord
            rw [show bitLen ((c + 1) / 2) + 1 + bitLen x2 =
              (bitLen ((c + 1) / 2) + bitLen x2) + 1 by omega, Nat.pow_succ]
            have hp : 1 ≤ 2 ^ (bitLen ((c + 1) / 2) + bitLen x2) := Nat.one_le_two_pow
            omega
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;>
            simp only [hm, ↓reduceIte, hones]

/-- Exact normal binary addition `addNormBC : BCFunc 2 0` computing `(x1, x2 ;) ↦ x1 + x2`. -/
def addNormBC : BCFunc 2 0 :=
  .safeComp addSafeBC (vec1BC concatOnesNormBC) (vec2 (.projNormal 0) (.projNormal 1))

/-- `addNormBC` evaluates to `x1 + x2` for all `x1, x2 : Nat`. -/
@[simp] theorem evalBC_addNormBC (x1 x2 : Nat) :
    evalBC addNormBC (vec2 x1 x2) emptyEnv = x1 + x2 := by
  rw [addNormBC, evalBC_comp12]
  simp only [evalBC_concatOnesNormBC, evalBC_projNormal, vec2_zero_bc, vec2_one_bc]
  exact evalBC_addSafeBC_of_bitLen_le
    (by rw [bitLen_onesWord]; omega)
    (by rw [bitLen_onesWord]; omega)

/-- Safe bounded binary successor `succSafeBC : BCFunc 1 1` computing
`(w ; y) ↦ (y % 2 ^ (bitLen w + 1)) + 1 % 2 ^ (bitLen w + 1)`. -/
def succSafeBC : BCFunc 1 1 :=
  .safeComp addSafeBC (vec1BC (s1On (.projNormal 0))) (vec2 (.projSafe 0) (oneConstBC 1 1))

/-- When `bitLen y ≤ bitLen w`, `succSafeBC` evaluates to `y + 1`. -/
theorem evalBC_succSafeBC_of_bitLen_le {w y : Nat} (hy : bitLen y ≤ bitLen w) :
    evalBC succSafeBC (vec1BC w) (vec1BC y) = y + 1 := by
  rw [succSafeBC, evalBC_comp12]
  simp only [evalBC_s1On, evalBC_projNormal, evalBC_projSafe, evalBC_oneConstBC]
  dsimp only [vec1BC]
  exact evalBC_addSafeBC_of_bitLen_le
    (by rw [bitLen_s1]; omega)
    (by rw [bitLen_s1, bitLen_one]; omega)

/-- Pure-normal binary successor `succNormBC : BCFunc 1 0` computing `x ↦ x + 1`. -/
def succNormBC : BCFunc 1 0 :=
  .safeComp succSafeBC (vec1BC (.projNormal 0)) (vec1BC (.projNormal 0))

/-- `succNormBC` evaluates to `x + 1` for every `x : Nat`. -/
@[simp] theorem evalBC_succNormBC (x : Nat) :
    evalBC succNormBC (vec1BC x) emptyEnv = x + 1 := by
  rw [succNormBC, evalBC_comp11, evalBC_projNormal]
  exact evalBC_succSafeBC_of_bitLen_le (Nat.le_refl _)

/-- Step function for `bitLenSafeLoopBC`: increments `r` via `succSafeBC(w ; r)` whenever
`(u / 2 ^ |z'|) ≠ 0` (`|z'| < bitLen u`). -/
private def stepBitLenSafeBC : BCFunc 2 2 :=
  let shifted : BCFunc 2 2 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 1))
  let isZ : BCFunc 2 2 := .safeComp isZeroLowBC (vec1BC (.projNormal 1)) (vec1BC shifted)
  let incR : BCFunc 2 2 := .safeComp succSafeBC (vec1BC (.projNormal 1)) (vec1BC (.projSafe 0))
  condOn isZ incR (.projSafe 0)

/-- Auxiliary loop `(z, w ; u)` counting bit positions `j < |z|` with `u / 2 ^ j ≠ 0`. -/
private def bitLenSafeLoopBC : BCFunc 2 1 :=
  .safeRec (zeroConstBC 1 1) stepBitLenSafeBC stepBitLenSafeBC

/-- Safe bounded bit-length `bitLenSafeBC : BCFunc 1 1` computing
`(w ; y) ↦ bitLen (y % 2 ^ (bitLen w))` (hence `bitLen y` whenever `bitLen y ≤ bitLen w`). -/
def bitLenSafeBC : BCFunc 1 1 :=
  .safeComp bitLenSafeLoopBC
    (vec2 (.projNormal 0) (.projNormal 0))
    (vec1BC modPow2BC)

private theorem bitLen_le_val (p : Nat) : bitLen p ≤ p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
      cases p with
      | zero => rw [bitLen_zero]
      | succ q =>
          have hq := ih ((q + 1) / 2) (by omega)
          rw [bitLen_pos (Nat.succ_ne_zero q)]
          change bitLen ((q + 1) / 2) + 1 ≤ q + 1
          omega

/-- Exact evaluation of `bitLenSafeBC`: `bitLen (y % 2 ^ (bitLen w))`. -/
@[simp] theorem evalBC_bitLenSafeBC (w y : Nat) :
    evalBC bitLenSafeBC (vec1BC w) (vec1BC y) = bitLen (y % 2 ^ (bitLen w)) := by
  set K := bitLen w
  set u := y % 2 ^ K
  have hu_len : bitLen u ≤ K := bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt y (Nat.two_pow_pos K))
  rw [bitLenSafeBC, evalBC_comp21]
  simp only [evalBC_projNormal, evalBC_modPow2BC]
  rw [bitLenSafeLoopBC, evalBC_safeRec2, evalBC_zeroConstBC]
  have hloop : ∀ cur : Nat, bitLen cur ≤ K →
      evalSafeRec 0
        (fun z' prev => evalBC stepBitLenSafeBC (vec2 z' w) (consEnv prev (vec1BC u)))
        (fun z' prev => evalBC stepBitLenSafeBC (vec2 z' w) (consEnv prev (vec1BC u)))
        cur = min (bitLen u) (bitLen cur) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hle
        cases cur with
        | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.min_zero]
        | succ c =>
            have hbit : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 :=
              bitLen_pos (Nat.succ_ne_zero c)
            set m := bitLen ((c + 1) / 2)
            have hmK : m < K := by omega
            have hsub := ih ((c + 1) / 2) (by omega) (by omega)
            set prev := min (bitLen u) m
            have hprev_bit : bitLen prev ≤ K := by
              have hp1 : prev ≤ m := Nat.min_le_right _ _
              have hp2 := bitLen_le_val prev
              omega
            have hst : evalBC stepBitLenSafeBC (vec2 ((c + 1) / 2) w)
                (consEnv prev (vec1BC u)) = min (bitLen u) (m + 1) := by
              have hsh_len : bitLen (u / 2 ^ m) ≤ K := by rw [bitLen_div_two_pow]; omega
              have hsh_mod : (u / 2 ^ m) % 2 ^ K = u / 2 ^ m :=
                Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hsh_len)
              simp only [stepBitLenSafeBC, evalBC_condOn, evalBC_comp11, evalBC_projNormal,
                evalBC_projSafe, vec2_zero_bc, vec2_one_bc, consEnv_zero, consEnv_one,
                evalBC_shrBC, evalBC_isZeroLowBC]
              rw [hsh_mod, evalBC_succSafeBC_of_bitLen_le hprev_bit]
              have hz_iff : u / 2 ^ m = 0 ↔ bitLen u ≤ m := by
                rw [bitLen_le_iff_lt_two_pow]
                exact ⟨fun hz => by
                  have hd := Nat.div_add_mod u (2 ^ m)
                  rw [hz, Nat.mul_zero, Nat.zero_add] at hd
                  rw [← hd]
                  exact Nat.mod_lt u (Nat.two_pow_pos m), Nat.div_eq_of_lt⟩
              rcases Decidable.em (u / 2 ^ m = 0) with hz | hnz
              · have hle_u : bitLen u ≤ m := hz_iff.mp hz
                have h1mod : 1 % 2 ≠ 0 := by decide
                simp only [hz, h1mod, ↓reduceIte, prev]
                rw [Nat.min_eq_left hle_u, Nat.min_eq_left (by omega)]
              · have hgt_u : m < bitLen u := by
                  rcases Nat.lt_or_ge m (bitLen u) with h | h
                  · exact h
                  · exact absurd (hz_iff.mpr h) hnz
                simp only [hnz, ↓reduceIte, prev]
                rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
            rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
            rcases Decidable.em ((c + 1) % 2 = 0) with hm0 | hm0 <;>
              simp only [hm0, ↓reduceIte, hsub, hst, hbit]
  rw [hloop w (Nat.le_refl K), Nat.min_eq_left hu_len]

/-- When `bitLen y ≤ bitLen w`, `bitLenSafeBC` returns `bitLen y`. -/
theorem evalBC_bitLenSafeBC_of_bitLen_le {w y : Nat} (hy : bitLen y ≤ bitLen w) :
    evalBC bitLenSafeBC (vec1BC w) (vec1BC y) = bitLen y := by
  rw [evalBC_bitLenSafeBC, Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hy)]

/-- Pure-normal bit-length `bitLenNormBC : BCFunc 1 0` computing `x ↦ bitLen x`. -/
def bitLenNormBC : BCFunc 1 0 :=
  .safeComp bitLenSafeBC (vec1BC (.projNormal 0)) (vec1BC (.projNormal 0))

/-- `bitLenNormBC` evaluates to `bitLen x` for every `x : Nat`. -/
@[simp] theorem evalBC_bitLenNormBC (x : Nat) :
    evalBC bitLenNormBC (vec1BC x) emptyEnv = bitLen x := by
  rw [bitLenNormBC, evalBC_comp11, evalBC_projNormal]
  exact evalBC_bitLenSafeBC_of_bitLen_le (Nat.le_refl _)

/-- Auxiliary normal multiplication loop `(x1, x2, pad ;)` computing `x1 * x2` when `|pad| ≥ |x1| + |x2|`. -/
private def mulNormLoopBC : BCFunc 3 0 :=
  .safeRec (zeroConstBC 2 0)
    (s0On (.projSafe 0))
    (.safeComp addSafeBC (vec1BC (.projNormal 2)) (vec2 (s0On (.projSafe 0)) (.projNormal 1)))

/-- Pure-normal binary multiplication `mulNormBC : BCFunc 2 0` computing `(x1, x2 ;) ↦ x1 * x2`
with zero smash primitive in the syntax. -/
def mulNormBC : BCFunc 2 0 :=
  .safeComp mulNormLoopBC
    (vec3 (.projNormal 0) (.projNormal 1) concatOnesNormBC)
    emptyEnv

/-- `mulNormBC` evaluates to `x1 * x2` for all `x1, x2 : Nat`. -/
@[simp] theorem evalBC_mulNormBC (x1 x2 : Nat) :
    evalBC mulNormBC (vec2 x1 x2) emptyEnv = x1 * x2 := by
  set pad := onesWord (bitLen x1 + bitLen x2)
  have hpad_len : bitLen pad = bitLen x1 + bitLen x2 := bitLen_onesWord _
  have houter : evalBC mulNormBC (vec2 x1 x2) emptyEnv =
      evalBC mulNormLoopBC (vec3 x1 x2 pad) emptyEnv := by
    rw [mulNormBC, evalBC]
    congr 1
    · funext i; rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => rfl
      | succ i1 =>
          cases i1 with
          | zero => rfl
          | succ i2 =>
              have hi2 : i2 = 0 := by omega
              subst hi2
              exact evalBC_concatOnesNormBC x1 x2
    · funext j; exact Fin.elim0 j
  rw [houter, mulNormLoopBC, evalBC, evalBC_zeroConstBC, vec3_zero_bc]
  have hstep1 : ∀ z' prev,
      evalBC (.safeComp addSafeBC (vec1BC (.projNormal 2))
        (vec2 (s0On (.projSafe 0)) (.projNormal 1)))
        (consEnv z' (tailEnv (vec3 x1 x2 pad))) (consEnv prev emptyEnv) =
      evalBC addSafeBC (vec1BC pad) (vec2 (2 * prev) x2) := by
    intro z' prev
    rw [evalBC_comp12]
    simp only [evalBC_projNormal, evalBC_s0On, evalBC_projSafe, consEnv_zero, consEnv_one,
      consEnv_two, tailEnv, vec3_one_bc, vec3_two_bc]
    rfl
  have hstep0 : ∀ z' prev,
      evalBC (s0On (.projSafe 0))
        (consEnv z' (tailEnv (vec3 x1 x2 pad))) (consEnv prev emptyEnv) = 2 * prev :=
    fun _ _ => rfl
  simp only [hstep0, hstep1]
  have hloop : ∀ cur : Nat, cur ≤ x1 →
      evalSafeRec 0 (fun _ prev => 2 * prev)
        (fun _ prev => evalBC addSafeBC (vec1BC pad) (vec2 (2 * prev) x2)) cur = cur * x2 := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hcur
        cases cur with
        | zero => rw [evalSafeRec_zero, Nat.zero_mul]
        | succ c =>
            have hsub := ih ((c + 1) / 2) (by omega) (by omega)
            rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
            rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm
            · simp only [hm, ↓reduceIte, hsub]
              have hev : 2 * ((c + 1) / 2) = c + 1 := by omega
              rw [← Nat.mul_assoc, hev]
            · simp only [hm, ↓reduceIte, hsub]
              have h2r_lt : 2 * (((c + 1) / 2) * x2) < 2 ^ (bitLen x1 + bitLen x2) := by
                have hle1 : 2 * ((c + 1) / 2) ≤ x1 := by omega
                have h1 : 2 * (((c + 1) / 2) * x2) ≤ x1 * x2 := by
                  rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right x2 hle1
                rw [Nat.pow_add]
                exact Nat.lt_of_le_of_lt h1
                  (Nat.mul_lt_mul'' (lt_two_pow_bitLen x1) (lt_two_pow_bitLen x2))
              have hx2_lt : x2 < 2 ^ (bitLen x1 + bitLen x2) := by
                rw [Nat.pow_add]
                have h1 : 1 ≤ 2 ^ bitLen x1 := Nat.one_le_two_pow
                have hx2 : x2 < 2 ^ bitLen x2 := lt_two_pow_bitLen x2
                have hm1 := Nat.mul_le_mul_right (2 ^ bitLen x2) h1
                omega
              rw [evalBC_addSafeBC_of_bitLen_le
                (by rw [hpad_len]; exact bitLen_le_iff_lt_two_pow.mpr h2r_lt)
                (by rw [hpad_len]; exact bitLen_le_iff_lt_two_pow.mpr hx2_lt)]
              have hodd : 2 * ((c + 1) / 2) + 1 = c + 1 := by omega
              rw [← Nat.mul_assoc, ← Nat.add_one_mul, hodd]
  exact hloop x1 (Nat.le_refl x1)

/-- Pure-normal Cobham smash `smashNormBC : BCFunc 2 0` computing
`(x1, x2 ;) ↦ smash x1 x2 = 2 ^ (bitLen x1 * bitLen x2)` using only safe recursion on `shlBC`. -/
def smashNormBC : BCFunc 2 0 :=
  let step : BCFunc 2 1 := .safeComp shlBC (vec1BC (.projNormal 1)) (vec1BC (.projSafe 0))
  .safeRec (oneConstBC 1 0) step step

/-- `smashNormBC` evaluates to `smash x1 x2 = 2 ^ (bitLen x1 * bitLen x2)`. -/
@[simp] theorem evalBC_smashNormBC (x1 x2 : Nat) :
    evalBC smashNormBC (vec2 x1 x2) emptyEnv = smash x1 x2 := by
  rw [smashNormBC, evalBC_safeRec2]
  simp only [evalBC_oneConstBC, evalBC_comp11, evalBC_projNormal, evalBC_projSafe, vec2_one_bc,
    consEnv_zero, evalBC_shlBC]
  induction x1 using Nat.strongRecOn with
  | ind cur ih =>
      cases cur with
      | zero =>
          rw [evalSafeRec_zero]
          unfold smash
          rw [bitLen_zero, Nat.zero_mul, Nat.pow_zero]
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), hsub]
          have hcomb : 2 ^ bitLen x2 * smash ((c + 1) / 2) x2 =
              smash (c + 1) x2 := by
            unfold smash
            rw [bitLen_pos (Nat.succ_ne_zero c), Nat.succ_mul, Nat.pow_add,
              Nat.mul_comm (2 ^ (_ * _))]
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;>
            simp only [hm, ↓reduceIte, hcomb]

/-- Step function for `shlBySafeLenLoopBC`: doubles `acc` (`projSafe 0`) when `(u / 2 ^ |z'|) ≠ 0`. -/
private def stepShlBySafeLenBC : BCFunc 2 3 :=
  let shifted : BCFunc 2 3 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 1))
  let isZ : BCFunc 2 3 := .safeComp isZeroLowBC (vec1BC (.projNormal 1)) (vec1BC shifted)
  condOn isZ (s0On (.projSafe 0)) (.projSafe 0)

/-- Auxiliary loop `(z, w ; u, r0)` multiplying `r0` by `2 ^ min (bitLen u) (bitLen z)`. -/
private def shlBySafeLenLoopBC : BCFunc 2 2 :=
  .safeRec (.projSafe 1) stepShlBySafeLenBC stepShlBySafeLenBC

/-- Safe-length left-shift `shlBySafeLenBC : BCFunc 1 2` computing
`(w ; y, r0) ↦ 2 ^ (bitLen (y % 2 ^ (bitLen w))) * r0` (hence `2 ^ |y| * r0` when `|y| ≤ |w|`). -/
def shlBySafeLenBC : BCFunc 1 2 :=
  .safeComp shlBySafeLenLoopBC
    (vec2 (.projNormal 0) (.projNormal 0))
    (vec2 (.safeComp modPow2BC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 0))) (.projSafe 1))

/-- Exact evaluation of `shlBySafeLenBC`. -/
@[simp] theorem evalBC_shlBySafeLenBC (w y r0 : Nat) :
    evalBC shlBySafeLenBC (vec1BC w) (vec2 y r0) =
      2 ^ (bitLen (y % 2 ^ (bitLen w))) * r0 := by
  set K := bitLen w
  set u := y % 2 ^ K
  have hu_len : bitLen u ≤ K := bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt y (Nat.two_pow_pos K))
  rw [shlBySafeLenBC, evalBC_comp22]
  simp only [evalBC_comp11, evalBC_projNormal, evalBC_modPow2BC, evalBC_projSafe, vec2_zero_bc,
    vec2_one_bc]
  rw [shlBySafeLenLoopBC, evalBC_safeRec2, evalBC_projSafe, vec2_one_bc]
  have hloop : ∀ cur : Nat, bitLen cur ≤ K →
      evalSafeRec r0
        (fun z' prev => evalBC stepShlBySafeLenBC (vec2 z' w) (consEnv prev (vec2 u r0)))
        (fun z' prev => evalBC stepShlBySafeLenBC (vec2 z' w) (consEnv prev (vec2 u r0)))
        cur = 2 ^ (min (bitLen u) (bitLen cur)) * r0 := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hle
        cases cur with
        | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.min_zero, Nat.pow_zero, Nat.one_mul]
        | succ c =>
            have hbit : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 :=
              bitLen_pos (Nat.succ_ne_zero c)
            set m := bitLen ((c + 1) / 2)
            have hsub := ih ((c + 1) / 2) (by omega) (by omega)
            set prev := 2 ^ (min (bitLen u) m) * r0
            have hst : evalBC stepShlBySafeLenBC (vec2 ((c + 1) / 2) w)
                (consEnv prev (vec2 u r0)) = 2 ^ (min (bitLen u) (m + 1)) * r0 := by
              have hsh_len : bitLen (u / 2 ^ m) ≤ K := by rw [bitLen_div_two_pow]; omega
              have hsh_mod : (u / 2 ^ m) % 2 ^ K = u / 2 ^ m :=
                Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hsh_len)
              simp only [stepShlBySafeLenBC, evalBC_condOn, evalBC_comp11, evalBC_projNormal,
                evalBC_projSafe, vec2_zero_bc, vec2_one_bc, consEnv_zero, consEnv_one,
                evalBC_shrBC, evalBC_isZeroLowBC, evalBC_s0On]
              rw [hsh_mod]
              have hz_iff : u / 2 ^ m = 0 ↔ bitLen u ≤ m := by
                rw [bitLen_le_iff_lt_two_pow]
                exact ⟨fun hz => by
                  have hd := Nat.div_add_mod u (2 ^ m)
                  rw [hz, Nat.mul_zero, Nat.zero_add] at hd
                  rw [← hd]
                  exact Nat.mod_lt u (Nat.two_pow_pos m), Nat.div_eq_of_lt⟩
              rcases Decidable.em (u / 2 ^ m = 0) with hz | hnz
              · have hle_u : bitLen u ≤ m := hz_iff.mp hz
                have h1mod : 1 % 2 ≠ 0 := by decide
                simp only [hz, h1mod, ↓reduceIte, prev]
                rw [Nat.min_eq_left hle_u, Nat.min_eq_left (by omega)]
              · have hgt_u : m < bitLen u := by
                  rcases Nat.lt_or_ge m (bitLen u) with h | h
                  · exact h
                  · exact absurd (hz_iff.mpr h) hnz
                simp only [hnz, ↓reduceIte, prev]
                rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega),
                  Nat.pow_succ', Nat.mul_assoc]
            rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
            rcases Decidable.em ((c + 1) % 2 = 0) with hm0 | hm0 <;>
              simp only [hm0, ↓reduceIte, hsub, hst, hbit]
  rw [hloop w (Nat.le_refl K), Nat.min_eq_left hu_len]

/-- Step function for `smashSafeLoopBC`: multiplies `acc` by `2 ^ |y2 % 2 ^ |w||` when
`(u1 / 2 ^ |z'|) ≠ 0`. -/
private def stepSmashSafeBC : BCFunc 2 3 :=
  let shifted : BCFunc 2 3 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 1))
  let isZ : BCFunc 2 3 := .safeComp isZeroLowBC (vec1BC (.projNormal 1)) (vec1BC shifted)
  let mulAcc : BCFunc 2 3 :=
    .safeComp shlBySafeLenBC (vec1BC (.projNormal 1)) (vec2 (.projSafe 2) (.projSafe 0))
  condOn isZ mulAcc (.projSafe 0)

/-- Auxiliary loop `(z, w ; u1, y2)` for safe-padded smash. -/
private def smashSafeLoopBC : BCFunc 2 2 :=
  .safeRec (oneConstBC 1 2) stepSmashSafeBC stepSmashSafeBC

/-- Safe-padded smash `smashSafeBC : BCFunc 1 2` computing
`(w ; y1, y2) ↦ 2 ^ (bitLen (y1 % 2 ^ |w|) * bitLen (y2 % 2 ^ |w|))`, which equals `smash y1 y2`
whenever `bitLen y1 ≤ bitLen w` and `bitLen y2 ≤ bitLen w`. -/
def smashSafeBC : BCFunc 1 2 :=
  .safeComp smashSafeLoopBC
    (vec2 (.projNormal 0) (.projNormal 0))
    (vec2 (.safeComp modPow2BC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 0))) (.projSafe 1))

/-- Exact evaluation of `smashSafeBC` when `bitLen y1 ≤ bitLen w` and `bitLen y2 ≤ bitLen w`. -/
theorem evalBC_smashSafeBC_of_bitLen_le {w y1 y2 : Nat}
    (h1 : bitLen y1 ≤ bitLen w) (h2 : bitLen y2 ≤ bitLen w) :
    evalBC smashSafeBC (vec1BC w) (vec2 y1 y2) = smash y1 y2 := by
  set K := bitLen w
  have hu1_eq : y1 % 2 ^ K = y1 := Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp h1)
  have hu2_eq : y2 % 2 ^ K = y2 := Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp h2)
  rw [smashSafeBC, evalBC_comp22]
  simp only [evalBC_comp11, evalBC_projNormal, evalBC_modPow2BC, evalBC_projSafe, vec2_zero_bc,
    vec2_one_bc]
  dsimp only [vec1BC]
  rw [hu1_eq, smashSafeLoopBC, evalBC_safeRec2, evalBC_oneConstBC]
  have hloop : ∀ cur : Nat, bitLen cur ≤ K →
      evalSafeRec 1
        (fun z' prev => evalBC stepSmashSafeBC (vec2 z' w) (consEnv prev (vec2 y1 y2)))
        (fun z' prev => evalBC stepSmashSafeBC (vec2 z' w) (consEnv prev (vec2 y1 y2)))
        cur = 2 ^ (min (bitLen y1) (bitLen cur) * bitLen y2) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hle
        cases cur with
        | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.min_zero, Nat.zero_mul, Nat.pow_zero]
        | succ c =>
            have hbit : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 :=
              bitLen_pos (Nat.succ_ne_zero c)
            set m := bitLen ((c + 1) / 2)
            have hsub := ih ((c + 1) / 2) (by omega) (by omega)
            set prev := 2 ^ (min (bitLen y1) m * bitLen y2)
            have hst : evalBC stepSmashSafeBC (vec2 ((c + 1) / 2) w)
                (consEnv prev (vec2 y1 y2)) = 2 ^ (min (bitLen y1) (m + 1) * bitLen y2) := by
              have hsh_len : bitLen (y1 / 2 ^ m) ≤ K := by rw [bitLen_div_two_pow]; omega
              have hsh_mod : (y1 / 2 ^ m) % 2 ^ K = y1 / 2 ^ m :=
                Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hsh_len)
              simp only [stepSmashSafeBC, evalBC_condOn, evalBC_comp11, evalBC_comp12,
                evalBC_projNormal, evalBC_projSafe, vec2_zero_bc, vec2_one_bc, consEnv_zero,
                consEnv_one, consEnv_two, evalBC_shrBC, evalBC_isZeroLowBC, evalBC_shlBySafeLenBC]
              rw [hsh_mod, hu2_eq]
              have hz_iff : y1 / 2 ^ m = 0 ↔ bitLen y1 ≤ m := by
                rw [bitLen_le_iff_lt_two_pow]
                exact ⟨fun hz => by
                  have hd := Nat.div_add_mod y1 (2 ^ m)
                  rw [hz, Nat.mul_zero, Nat.zero_add] at hd
                  rw [← hd]
                  exact Nat.mod_lt y1 (Nat.two_pow_pos m), Nat.div_eq_of_lt⟩
              rcases Decidable.em (y1 / 2 ^ m = 0) with hz | hnz
              · have hle_u : bitLen y1 ≤ m := hz_iff.mp hz
                have h1mod : 1 % 2 ≠ 0 := by decide
                simp only [hz, h1mod, ↓reduceIte, prev]
                rw [Nat.min_eq_left hle_u, Nat.min_eq_left (by omega)]
              · have hgt_u : m < bitLen y1 := by
                  rcases Nat.lt_or_ge m (bitLen y1) with h | h
                  · exact h
                  · exact absurd (hz_iff.mpr h) hnz
                simp only [hnz, ↓reduceIte, prev]
                rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega),
                  Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * bitLen y2))]
            rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
            rcases Decidable.em ((c + 1) % 2 = 0) with hm0 | hm0 <;>
              simp only [hm0, ↓reduceIte, hsub, hst, hbit]
  rw [hloop w (Nat.le_refl K), Nat.min_eq_left h1]
  rfl

/-- Pure-normal sum-of-bit-lengths all-ones builder `sumOnesAllBC k : BCFunc k 0`, producing
`onesWord (sumBitLen xs)` of exact bit-length `sumBitLen xs ≥ maxBitLen xs`. -/
def sumOnesAllBC : (k : Nat) → BCFunc k 0
  | 0 => zeroConstBC 0 0
  | k + 1 =>
      .safeComp concatOnesNormBC
        (vec2 (.projNormal 0)
          (.safeComp (sumOnesAllBC k) (fun i => .projNormal i.succ) emptyEnv))
        emptyEnv

/-- `sumOnesAllBC k` evaluates to `onesWord (sumBitLen xs)` (bit-length `sumBitLen xs`). -/
@[simp] theorem evalBC_sumOnesAllBC :
    ∀ {k : Nat} (xs : Fin k → Nat),
      evalBC (sumOnesAllBC k) xs emptyEnv = onesWord (sumBitLen xs)
  | 0, _ => rfl
  | k + 1, xs => by
      rw [sumOnesAllBC, evalBC_comp20]
      have hsub : evalBC (.safeComp (sumOnesAllBC k) (fun i => .projNormal i.succ) emptyEnv)
          xs emptyEnv = onesWord (sumBitLen (tailEnv xs)) := by
        rw [evalBC]
        have hx : (fun i : Fin k => evalBC (.projNormal i.succ) xs emptyEnv) = tailEnv xs := rfl
        have hy : (fun j : Fin 0 => evalBC (emptyEnv j) xs emptyEnv) = emptyEnv :=
          funext fun j => Fin.elim0 j
        rw [hx, hy]
        exact evalBC_sumOnesAllBC (tailEnv xs)
      rw [evalBC_projNormal, hsub, evalBC_concatOnesNormBC, bitLen_onesWord, sumBitLen]

/-- `maxBitLen xs ≤ sumBitLen xs` for every `Fin k → Nat` vector. -/
theorem maxBitLen_le_sumBitLen : ∀ {k : Nat} (xs : Fin k → Nat), maxBitLen xs ≤ sumBitLen xs
  | 0, _ => Nat.zero_le _
  | _ + 1, xs =>
      Nat.max_le.mpr ⟨Nat.le_add_right _ _,
        Nat.le_trans (maxBitLen_le_sumBitLen (tailEnv xs)) (Nat.le_add_left _ _)⟩

/-- Iterate `s1On` `n` times on `f : BCFunc m n'`, adding `n` to the output bit-length. -/
def iterS1BC {m n : Nat} : Nat → BCFunc m n → BCFunc m n
  | 0, f => f
  | d + 1, f => s1On (iterS1BC d f)

/-- `iterS1BC d f` increases output bit-length by `d`. -/
@[simp] theorem bitLen_evalBC_iterS1BC {m n : Nat} (d : Nat) (f : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    bitLen (evalBC (iterS1BC d f) xs ys) = bitLen (evalBC f xs ys) + d := by
  induction d with
  | zero => exact (Nat.add_zero _).symm
  | succ d ih =>
      simp only [iterS1BC, evalBC_s1On, bitLen_s1, ih]
      omega

/-- Iterated normal `smashNormBC` builder `powSmashNormBC d f : BCFunc k 0` producing a word of
bit-length `≥ (bitLen (evalBC f xs emptyEnv) + 1) ^ d`. -/
def powSmashNormBC {k : Nat} : Nat → BCFunc k 0 → BCFunc k 0
  | 0, _ => oneConstBC k 0
  | d + 1, f => .safeComp smashNormBC (vec2 (powSmashNormBC d f) (s1On f)) emptyEnv

/-- Bit-length lower bound for `powSmashNormBC d f`. -/
theorem bitLen_evalBC_powSmashNormBC {k : Nat} (d : Nat) (f : BCFunc k 0) (xs : Fin k → Nat) :
    (bitLen (evalBC f xs emptyEnv) + 1) ^ d ≤
      bitLen (evalBC (powSmashNormBC d f) xs emptyEnv) := by
  induction d with
  | zero =>
      simp only [powSmashNormBC, Nat.pow_zero, evalBC_oneConstBC, bitLen_one]
      exact Nat.le_refl 1
  | succ d ih =>
      rw [powSmashNormBC, evalBC_comp20, evalBC_s1On, evalBC_smashNormBC, bitLen_smash,
        bitLen_s1, Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul_right _ ih) (Nat.le_succ _)

/-- Pure-normal polynomial pad/clock builder `polyPadBC k p : BCFunc k 0` constructing a unary
clock/pad word of bit-length `≥ p.eval (sumBitLen xs) ≥ p.eval (maxBitLen xs)` using zero smash
primitives in `BCFunc`. -/
def polyPadBC (k : Nat) (p : PolyBound) : BCFunc k 0 :=
  .safeComp smashNormBC
    (vec2 (iterS1BC p.coeff (zeroConstBC k 0)) (powSmashNormBC p.deg (sumOnesAllBC k)))
    emptyEnv

/-- `polyPadBC k p` produces an output of bit-length `≥ p.eval (sumBitLen xs)`. -/
theorem eval_sumBitLen_le_bitLen_polyPadBC (k : Nat) (p : PolyBound) (xs : Fin k → Nat) :
    p.eval (sumBitLen xs) ≤ bitLen (evalBC (polyPadBC k p) xs emptyEnv) := by
  rw [polyPadBC, evalBC_comp20, evalBC_smashNormBC, bitLen_smash, bitLen_evalBC_iterS1BC,
    evalBC_zeroConstBC, bitLen_zero, Nat.zero_add, PolyBound.eval]
  have hpow := bitLen_evalBC_powSmashNormBC p.deg (sumOnesAllBC k) xs
  rw [evalBC_sumOnesAllBC, bitLen_onesWord] at hpow
  exact Nat.le_trans (Nat.mul_le_mul_left p.coeff hpow) (Nat.le_succ _)

/-- `polyPadBC k p` produces an output of bit-length `≥ p.eval (maxBitLen xs)`. -/
theorem eval_maxBitLen_le_bitLen_polyPadBC (k : Nat) (p : PolyBound) (xs : Fin k → Nat) :
    p.eval (maxBitLen xs) ≤ bitLen (evalBC (polyPadBC k p) xs emptyEnv) :=
  Nat.le_trans (p.eval_mono (maxBitLen_le_sumBitLen xs))
    (eval_sumBitLen_le_bitLen_polyPadBC k p xs)

/-! ## Section 5: Impredicative Safe-Substitution Obstruction (`UnsafeBCFunc` & `exp`) -/

/-- Untiered / impredicative counterpart `UnsafeBCFunc m n` of `BCFunc m n`, identical in all 9
constructors **except** `unsafeComp`, which drops the `n = 0` guard on `gs` and permits feeding
safe-dependent functions `gs i : UnsafeBCFunc m n` into normal argument slots! -/
inductive UnsafeBCFunc : Nat → Nat → Type
  | zeroBC : UnsafeBCFunc 0 0
  | projNormal {m n : Nat} (i : Fin m) : UnsafeBCFunc m n
  | projSafe {m n : Nat} (j : Fin n) : UnsafeBCFunc m n
  | s0Safe : UnsafeBCFunc 0 1
  | s1Safe : UnsafeBCFunc 0 1
  | predSafe : UnsafeBCFunc 0 1
  | condSafe : UnsafeBCFunc 0 3
  | unsafeComp {p q m n : Nat} (h : UnsafeBCFunc p q)
      (gs : Fin p → UnsafeBCFunc m n) (ts : Fin q → UnsafeBCFunc m n) : UnsafeBCFunc m n
  | safeRec {m n : Nat} (g : UnsafeBCFunc m n)
      (h0 h1 : UnsafeBCFunc (m + 1) (n + 1)) : UnsafeBCFunc (m + 1) n

/-- Standard evaluation of `UnsafeBCFunc m n`. -/
def evalUnsafeBC : ∀ {m n : Nat}, UnsafeBCFunc m n → (Fin m → Nat) → (Fin n → Nat) → Nat
  | _, _, .zeroBC, _, _ => 0
  | _, _, .projNormal i, xs, _ => xs i
  | _, _, .projSafe j, _, ys => ys j
  | _, _, .s0Safe, _, ys => 2 * ys 0
  | _, _, .s1Safe, _, ys => 2 * ys 0 + 1
  | _, _, .predSafe, _, ys => ys 0 / 2
  | _, _, .condSafe, _, ys => if ys 0 % 2 = 0 then ys 1 else ys 2
  | _, _, .unsafeComp h gs ts, xs, ys =>
      evalUnsafeBC h (fun i => evalUnsafeBC (gs i) xs ys) (fun j => evalUnsafeBC (ts j) xs ys)
  | _, _, .safeRec g h0 h1, xs, ys =>
      let rest := tailEnv xs
      evalSafeRec
        (evalUnsafeBC g rest ys)
        (fun z' prev => evalUnsafeBC h0 (consEnv z' rest) (consEnv prev ys))
        (fun z' prev => evalUnsafeBC h1 (consEnv z' rest) (consEnv prev ys))
        (xs 0)

/-- Clean unary-normal unfolding of `UnsafeBCFunc.safeRec` (`m = 0`). -/
theorem evalUnsafeBC_safeRec1 {n : Nat} (g : UnsafeBCFunc 0 n) (h0 h1 : UnsafeBCFunc 1 (n + 1))
    (w : Nat) (ys : Fin n → Nat) :
    evalUnsafeBC (.safeRec g h0 h1) (vec1BC w) ys =
      evalSafeRec (evalUnsafeBC g emptyEnv ys)
        (fun z' prev => evalUnsafeBC h0 (vec1BC z') (consEnv prev ys))
        (fun z' prev => evalUnsafeBC h1 (vec1BC z') (consEnv prev ys))
        w := by
  simp only [evalUnsafeBC]
  have he0 : tailEnv (vec1BC w) = emptyEnv := funext fun i => Fin.elim0 i
  have he1 : ∀ z', consEnv z' emptyEnv = vec1BC z' := fun _ => by
    funext i; rcases i with ⟨iv, hiv⟩
    have hiv0 : iv = 0 := by omega
    subst hiv0; rfl
  simp only [he0, he1]

/-- Non-expanding `BCFunc 0 1`-style composition rule for `evalUnsafeBC`. -/
@[simp] theorem evalUnsafeBC_comp01 {m n : Nat} (f : UnsafeBCFunc 0 1) (t : UnsafeBCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalUnsafeBC (.unsafeComp f emptyEnv (vec1BC t)) xs ys =
      evalUnsafeBC f emptyEnv (vec1BC (evalUnsafeBC t xs ys)) := by
  simp only [evalUnsafeBC]
  congr 1
  funext i; exact Fin.elim0 i

/-- Syntactic constructor count (`astSize`) of an `UnsafeBCFunc` term. -/
def UnsafeBCFunc.astSize : ∀ {m n : Nat}, UnsafeBCFunc m n → Nat
  | _, _, .zeroBC | _, _, .projNormal _ | _, _, .projSafe _
  | _, _, .s0Safe | _, _, .s1Safe | _, _, .predSafe | _, _, .condSafe => 1
  | _, _, .unsafeComp h gs ts =>
      1 + h.astSize +
        (List.finRange _).foldl (fun acc i => acc + (gs i).astSize) 0 +
        (List.finRange _).foldl (fun acc j => acc + (ts j).astSize) 0
  | _, _, .safeRec g h0 h1 => 1 + g.astSize + h0.astSize + h1.astSize

/-- Weaken a pure-normal `UnsafeBCFunc m 0` term to ignore `n` extra safe arguments. -/
def weakenSafeUnsafe {m n : Nat} (f : UnsafeBCFunc m 0) : UnsafeBCFunc m n :=
  .unsafeComp f (fun i => .projNormal i) emptyEnv

/-- `weakenSafeUnsafe f` evaluates identically to `f` ignoring `ys`. -/
@[simp] theorem evalUnsafeBC_weakenSafeUnsafe {m n : Nat} (f : UnsafeBCFunc m 0)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalUnsafeBC (weakenSafeUnsafe f) xs ys = evalUnsafeBC f xs emptyEnv := by
  simp only [weakenSafeUnsafe, evalUnsafeBC]
  congr 1
  funext j; exact Fin.elim0 j

/-- Embed every tier-safe `BCFunc m n` faithfully into `UnsafeBCFunc m n`. -/
def embedBC : ∀ {m n : Nat}, BCFunc m n → UnsafeBCFunc m n
  | _, _, .zeroBC => .zeroBC
  | _, _, .projNormal i => .projNormal i
  | _, _, .projSafe j => .projSafe j
  | _, _, .s0Safe => .s0Safe
  | _, _, .s1Safe => .s1Safe
  | _, _, .predSafe => .predSafe
  | _, _, .condSafe => .condSafe
  | _, _, .safeComp h gs ts =>
      .unsafeComp (embedBC h)
        (fun i => weakenSafeUnsafe (embedBC (gs i)))
        (fun j => embedBC (ts j))
  | _, _, .safeRec g h0 h1 => .safeRec (embedBC g) (embedBC h0) (embedBC h1)

/-- `embedBC` preserves standard semantics pointwise for all `(xs, ys)`. -/
@[simp] theorem evalUnsafeBC_embedBC :
    ∀ {m n : Nat} (f : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat),
      evalUnsafeBC (embedBC f) xs ys = evalBC f xs ys
  | _, _, .zeroBC, _, _ | _, _, .projNormal _, _, _ | _, _, .projSafe _, _, _
  | _, _, .s0Safe, _, _ | _, _, .s1Safe, _, _ | _, _, .predSafe, _, _
  | _, _, .condSafe, _, _ => rfl
  | _, _, .safeComp h gs ts, xs, ys => by
      simp only [embedBC, evalUnsafeBC, evalBC, evalUnsafeBC_weakenSafeUnsafe]
      have hg : (fun i => evalUnsafeBC (embedBC (gs i)) xs emptyEnv) =
          (fun i => evalBC (gs i) xs emptyEnv) :=
        funext fun i => evalUnsafeBC_embedBC (gs i) xs emptyEnv
      have ht : (fun j => evalUnsafeBC (embedBC (ts j)) xs ys) =
          (fun j => evalBC (ts j) xs ys) :=
        funext fun j => evalUnsafeBC_embedBC (ts j) xs ys
      rw [hg, ht, evalUnsafeBC_embedBC h]
  | _, _, .safeRec g h0 h1, xs, ys => by
      simp only [embedBC, evalUnsafeBC, evalBC]
      congr 1
      · exact evalUnsafeBC_embedBC g _ _
      · funext z' prev; exact evalUnsafeBC_embedBC h0 _ _
      · funext z' prev; exact evalUnsafeBC_embedBC h1 _ _

/-- Embedded `shlBC` inside `UnsafeBCFunc 1 1` (`(w ; y) ↦ 2 ^ (bitLen w) * y`). -/
def shlUnsafe : UnsafeBCFunc 1 1 := embedBC shlBC

/-- Single impredicative safe-into-normal substitution `squarePow2Safe : UnsafeBCFunc 0 1`:
feeds safe `y / 2` into the **normal** slot of `shlUnsafe`, mapping `2 ^ k ↦ 2 ^ (2 * k)`! -/
def squarePow2Safe : UnsafeBCFunc 0 1 :=
  .unsafeComp shlUnsafe
    (vec1BC (.unsafeComp .predSafe emptyEnv (vec1BC (.projSafe 0))))
    (vec1BC (.projSafe 0))

/-- On any power of two `2 ^ k`, `squarePow2Safe` squares it to `2 ^ (2 * k)`. -/
@[simp] theorem evalUnsafeBC_squarePow2Safe_two_pow (k : Nat) :
    evalUnsafeBC squarePow2Safe emptyEnv (vec1BC (2 ^ k)) = 2 ^ (2 * k) := by
  rw [squarePow2Safe, shlUnsafe, evalUnsafeBC]
  have hx : (fun _ : Fin 1 =>
      evalUnsafeBC (.unsafeComp .predSafe emptyEnv (vec1BC (.projSafe 0))) emptyEnv
        (vec1BC (2 ^ k))) = vec1BC ((2 ^ k) / 2) := rfl
  have hy : (fun _ : Fin 1 => evalUnsafeBC (.projSafe 0) emptyEnv (vec1BC (2 ^ k))) =
      vec1BC (2 ^ k) := rfl
  rw [hx, hy, evalUnsafeBC_embedBC, evalBC_shlBC, bitLen_div_two, bitLen_two_pow,
    Nat.add_sub_cancel, ← Nat.pow_add, Nat.two_mul]

/-- Explicit `O(1)`-size impredicative exponential `exp2Unsafe : UnsafeBCFunc 1 0` computing
`x ↦ 2 ^ x` (of exponential bit-length `x + 1`) via binary repeated squaring! -/
def exp2Unsafe : UnsafeBCFunc 1 0 :=
  let sq : UnsafeBCFunc 1 1 := .unsafeComp squarePow2Safe emptyEnv (vec1BC (.projSafe 0))
  .safeRec
    (embedBC (oneConstBC 0 0))
    sq
    (.unsafeComp .s0Safe emptyEnv (vec1BC sq))

/-- `exp2Unsafe` uses a fixed `O(1)` number of AST constructors (`astSize ≤ 45`). -/
theorem exp2Unsafe_astSize_le : exp2Unsafe.astSize ≤ 45 := by decide

/-- **Impredicative Exponential Computation (`evalUnsafeBC_exp2Unsafe`):**
Allowing a single safe-into-normal substitution in `UnsafeBCFunc` computes `2 ^ n` exactly for
every binary input `n : Nat`. -/
@[simp] theorem evalUnsafeBC_exp2Unsafe (n : Nat) :
    evalUnsafeBC exp2Unsafe (vec1BC n) emptyEnv = 2 ^ n := by
  rw [exp2Unsafe, evalUnsafeBC_safeRec1]
  simp only [evalUnsafeBC_embedBC, evalBC_oneConstBC, evalUnsafeBC_comp01]
  have hp : ∀ z' prev, evalUnsafeBC (.projSafe 0) (vec1BC z') (consEnv prev emptyEnv) = prev :=
    fun _ _ => rfl
  have hs0 : ∀ v, evalUnsafeBC .s0Safe emptyEnv (vec1BC v) = 2 * v := fun _ => rfl
  simp only [hp, hs0]
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => rw [evalSafeRec_zero, Nat.pow_zero]
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), hsub,
            evalUnsafeBC_squarePow2Safe_two_pow]
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm
          · simp only [hm, ↓reduceIte]
            have hev : 2 * ((c + 1) / 2) = c + 1 := by omega
            rw [hev]
          · simp only [hm, ↓reduceIte]
            have hodd : 2 * ((c + 1) / 2) + 1 = c + 1 := by omega
            conv_rhs => rw [← hodd, Nat.pow_succ, Nat.mul_comm]

/-- Output bit-length of `exp2Unsafe` on `n` is `n + 1` (exponential in input bit-length `bitLen n`). -/
@[simp] theorem bitLen_evalUnsafeBC_exp2Unsafe (n : Nat) :
    bitLen (evalUnsafeBC exp2Unsafe (vec1BC n) emptyEnv) = n + 1 := by
  rw [evalUnsafeBC_exp2Unsafe, bitLen_two_pow]

/-- Explicit `O(1)`-size impredicative double-bit-length function `superTwoPowUnsafe : UnsafeBCFunc 1 0`
computing `x ↦ 2 ^ (2 ^ bitLen x)` (bit-length `2 ^ bitLen x + 1`). -/
def superTwoPowUnsafe : UnsafeBCFunc 1 0 :=
  let sq : UnsafeBCFunc 1 1 := .unsafeComp squarePow2Safe emptyEnv (vec1BC (.projSafe 0))
  .safeRec (embedBC (s0On (oneConstBC 0 0))) sq sq

/-- `superTwoPowUnsafe` evaluates to `2 ^ (2 ^ bitLen x)`. -/
@[simp] theorem evalUnsafeBC_superTwoPowUnsafe (x : Nat) :
    evalUnsafeBC superTwoPowUnsafe (vec1BC x) emptyEnv = 2 ^ (2 ^ bitLen x) := by
  rw [superTwoPowUnsafe, evalUnsafeBC_safeRec1]
  simp only [evalUnsafeBC_embedBC, evalBC_s0On, evalBC_oneConstBC, evalUnsafeBC_comp01]
  have hp : ∀ z' prev, evalUnsafeBC (.projSafe 0) (vec1BC z') (consEnv prev emptyEnv) = prev :=
    fun _ _ => rfl
  simp only [hp]
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [evalSafeRec_zero, bitLen_zero, Nat.pow_zero, Nat.pow_one]
      | succ c =>
          have hsub := ih ((c + 1) / 2) (by omega)
          rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), bitLen_pos (Nat.succ_ne_zero c),
            Nat.pow_succ, Nat.mul_comm (2 ^ bitLen ((c + 1) / 2)) 2, hsub,
            evalUnsafeBC_squarePow2Safe_two_pow]
          rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;> simp only [hm, ↓reduceIte]

/-- **Impredicative Safe-Substitution Obstruction (`unsafeComp_yields_exponential`,
`[propext, Quot.sound]`):**
Dropping the `n = 0` tier guard in `safeComp` constructs `exp2Unsafe` (`astSize ≤ 45`), which:
1. computes `n ↦ 2 ^ n` of exact bit-length `n + 1` for every `n : Nat`, and
2. refutes every polynomial bit-length bound `c * (bitLen x + 1) ^ d`. -/
theorem unsafeComp_yields_exponential :
    exp2Unsafe.astSize ≤ 45 ∧
    (∀ n : Nat, evalUnsafeBC exp2Unsafe (vec1BC n) emptyEnv = 2 ^ n ∧
      bitLen (evalUnsafeBC exp2Unsafe (vec1BC n) emptyEnv) = n + 1) ∧
    (∀ c d : Nat, ∃ x : Nat,
      c * (bitLen x + 1) ^ d < bitLen (evalUnsafeBC exp2Unsafe (vec1BC x) emptyEnv)) := by
  refine ⟨exp2Unsafe_astSize_le, fun n => ⟨evalUnsafeBC_exp2Unsafe n,
    bitLen_evalUnsafeBC_exp2Unsafe n⟩, ?_⟩
  intro c d
  let p : PolyBound := ⟨c + 1, d, Nat.succ_pos c⟩
  obtain ⟨m, hm2, hlt⟩ := poly_lt_half_exp_eventually p
  refine ⟨onesWord m, ?_⟩
  rw [bitLen_onesWord, bitLen_evalUnsafeBC_exp2Unsafe]
  have hp_le : c * (m + 1) ^ d ≤ p.eval m :=
    Nat.mul_le_mul_right _ (Nat.le_succ c)
  have hhalf_le : 2 ^ (m / 2) ≤ onesWord m + 1 := by
    unfold onesWord
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.div_le_self m 2)
    omega
  omega

/-- **Exponential Uncomputability in `BC` (`exp2_not_in_BCFunc`, `[propext, Quot.sound]`):**
No tier-disciplined function `f : BCFunc 1 0` can compute `x ↦ 2 ^ x`. -/
theorem exp2_not_in_BCFunc (f : BCFunc 1 0) :
    ∃ x : Nat, evalBC f (vec1BC x) emptyEnv ≠ 2 ^ x := by
  obtain ⟨c, d, _, hpoly⟩ := polyBoundBC_is_poly f
  obtain ⟨x, hgt⟩ := unsafeComp_yields_exponential.2.2 c d
  rw [bitLen_evalUnsafeBC_exp2Unsafe] at hgt
  refine ⟨x, fun heq => ?_⟩
  have hbd := bc_normal_poly_bitLen_bound f (vec1BC x)
  have hsum : sumBitLen (vec1BC x) = bitLen x := Nat.add_zero (bitLen x)
  rw [heq, bitLen_two_pow, hsum] at hbd
  have hp := hpoly (bitLen x)
  omega

/-- **Strict Proper Containment `BC ⊊ UnsafeBC` (`bc_strict_subset_unsafeBC`, `[propext, Quot.sound]`):**
Every `BCFunc m n` embeds faithfully into `UnsafeBCFunc m n`, while `exp2Unsafe : UnsafeBCFunc 1 0`
is computed by no `BCFunc 1 0`. -/
theorem bc_strict_subset_unsafeBC :
    (∀ {m n : Nat} (f : BCFunc m n), ∃ u : UnsafeBCFunc m n,
      ∀ xs ys, evalUnsafeBC u xs ys = evalBC f xs ys) ∧
    (∃ u : UnsafeBCFunc 1 0, ∀ f : BCFunc 1 0, ∃ x : Nat,
      evalBC f (vec1BC x) emptyEnv ≠ evalUnsafeBC u (vec1BC x) emptyEnv) := by
  refine ⟨fun f => ⟨embedBC f, evalUnsafeBC_embedBC f⟩, ⟨exp2Unsafe, fun f => ?_⟩⟩
  obtain ⟨x, hx⟩ := exp2_not_in_BCFunc f
  exact ⟨x, by rwa [evalUnsafeBC_exp2Unsafe]⟩

end PNP.BellantoniCookSafeRecCore
