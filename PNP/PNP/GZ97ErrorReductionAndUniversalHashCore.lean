/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goldreich–Zuckerman (1997 / 2011) Error Reduction, Universal Hashing, and Expander Amplification

This module provides the finite-combinatorial, algebraic, and pure-`ℕ`/`ℚ` uniform coin-counting
foundations for Oded Goldreich and David Zuckerman, *"Another Proof That `BPP ⊆ PH` (and More)"*,
in *Studies in Complexity and Cryptography: Miscellanea on the Interplay Randomness and
Computation*, LNCS 6650, pp. 40–53, Springer, 2011 (`doi:10.1007/978-3-642-22670-0_6`; originally
ECCC TR97-045, 1997).

## Main Components

1. **Concrete Clocked Randomized & Hierarchy Classes (`Section 1`):**
   - Exact pure-`ℕ`/`ℚ` uniform coin counting (`acceptCount`, `errorCount`, `acceptProb`,
     `errorProb`) over `Fin (2 ^ r)` and bitvectors `BitVecM m := Fin m → Bool`, with zero
     measure-theory overhead.
   - Explicit clocked language families `RandWordProg`, `InBPP`, `InRP`, `InMA`, `InAM`,
     `InSigma2`, `InPi2`, and `InZPPNP` over binary words `Word := List Bool`, plus explicit
     bijections between `Fin (2 ^ m)` and `BitVecM m` (`finPow2EquivBits`) and bitwise XOR on
     `Fin (2 ^ m)` (`xorFin`).
2. **Pairwise-Independent Hash Families & Chebyshev Sampler (`Section 2`):**
   - `LinearHash` (inner-product mod 2 matrix family), `AffineHash m k` (`A · x + b` over `𝔽₂`),
     and the compact `2 * m`-bit finite-field family `fieldAffineEval` (`a * x + b` over
     `GaloisField 2 m`), with exact uniformity and pairwise independence proofs
     (`affineHash_uniform`, `affineHash_pairwise_indep`, `fieldAffineEval_pairwise_indep`).
   - Abstract `PairwiseSampler`, explicit `fieldAffineSampler`, and the **Chebyshev /
     Pairwise-Independent Sampler (`pairwise_chebyshev_error_bound`,
     `pairwise_chebyshev_third_to_sixteenth`)** proving that `128` pairwise-independent samples
     reduce error from `≤ 1 / 3` to `≤ 1 / 16` using only `2 * m` random bits.
3. **Pure-`ℚ` Spectral Expander Walks & Explicit AGHP Expander (`Section 3`):**
   - Pure-`ℚ` normalized inner product, `L₂²`-norm, and eigenvalue-free / square-root-free spectral
     gap framework (`WalkGraph V L`, `walkOp`, `IsSpectralExpander G lam`, `RatSpectralOp`).
   - Square-root-free projection contraction (`proj_spectralOp_proj_norm_sq_le`), subset-time walk
     hitting (`expander_walk_subset_bound`), and majority-vote error amplification
     (`expander_walk_majority_error`): on any `lam`-spectral expander with `β + lam ≤ 1 / 8`, a
     `(2 * k - 1)`-step walk fails majority vote with probability at most `(1 / 2) ^ k`.
   - Explicit Alon–Goldreich–Håstad–Peralta Cayley expander on `Cube m := Fin m → ZMod 2` over
     `GaloisField 2 ℓ` (`aghpExpander m ℓ`), proved in pure `ℚ` via exact discrete Fourier
     inversion and Parseval's identity (`aghpExpander_isSpectralExpander`, with `lam = (m - 1) /
     2 ^ ℓ` and `2 ^ (2 * ℓ)` labels), yielding unconditional explicit expander-walk amplification
     (`gz97_explicit_expander_amplification`).
4. **Key Lemma 1 — Sub-Exponential Bad-Set Compression (`Section 4`):**
   - Pure-`ℚ` exponential-moment bound (`ind_samples_majority_bound`, using `2 * 8 ^ 6 < 9 ^ 6`)
     and finite counting existence proof (`gz97_subexp_sampler_exists`) establishing that for
     every coin length `m` and margin `b`, there is an averaging sampler on `m' = 2 * m + 2 * b +
     16` coins using `t = 12 * (m' + 2)` samples that compresses EVERY subset `B` of density
     `≤ 1 / 3` to bad-seed count `K_bad < 2 ^ (m + 6)`.
   - Consequence for `BPP` (`gz97_subexp_bad_set_compression`): every `L ∈ InBPP` admits an
     amplified `RandWordProg` on polynomial coin length `m'` with `16 * (errorCount)² < 2 ^ m'`
     (so `errorProb < 2 ^ (-(m' / 2 + 2))`) and simultaneously `< 2 ^ (-(|x| + 2))`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GZ97ErrorReductionAndUniversalHashCore

open scoped BigOperators

/-! ## Section 1: Concrete Clocked Randomized Programs & Pure-`ℕ`/`ℚ` Coin Counting -/

section ComplexityClasses

/-- A binary input word over `{false, true}`. -/
abbrev Word := List Bool

/-- Fixed-width `m`-bit string represented as `Fin m → Bool`. -/
abbrev BitVecM (m : ℕ) := Fin m → Bool

/-- Fixed-width `m`-bit vector over `𝔽₂ = ZMod 2`. -/
abbrev Cube (m : ℕ) := Fin m → ZMod 2

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

/-- Complementary filtered cardinalities in any `Finset` sum to the full cardinality. -/
theorem card_filter_add_card_filter_not {α : Type} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Bitwise XOR on fixed-width Boolean vectors `BitVecM m`. -/
def bitXor {m : ℕ} (a b : BitVecM m) : BitVecM m :=
  fun i => xor (a i) (b i)

/-- Bitwise XOR is commutative. -/
theorem bitXor_comm {m : ℕ} (a b : BitVecM m) : bitXor a b = bitXor b a := by
  funext i; unfold bitXor
  cases a i <;> cases b i <;> rfl

/-- Bitwise XOR is associative. -/
theorem bitXor_assoc {m : ℕ} (a b c : BitVecM m) :
    bitXor (bitXor a b) c = bitXor a (bitXor b c) := by
  funext i; unfold bitXor
  cases a i <;> cases b i <;> cases c i <;> rfl

/-- Bitwise XOR with oneself yields the all-zero vector. -/
theorem bitXor_self {m : ℕ} (a : BitVecM m) : bitXor a a = fun _ => false := by
  funext i; unfold bitXor
  cases a i <;> rfl

/-- Bitwise XOR with the all-zero vector on the left is the identity. -/
theorem bitXor_zero_left {m : ℕ} (a : BitVecM m) : bitXor (fun _ => false) a = a := by
  funext i; unfold bitXor
  cases a i <;> rfl

/-- Bitwise XOR with the all-zero vector on the right is the identity. -/
theorem bitXor_zero_right {m : ℕ} (a : BitVecM m) : bitXor a (fun _ => false) = a := by
  funext i; unfold bitXor
  cases a i <;> rfl

/-- Involution cancellation `(a ⊕ b) ⊕ b = a`. -/
theorem bitXor_cancel_right {m : ℕ} (a b : BitVecM m) : bitXor (bitXor a b) b = a := by
  rw [bitXor_assoc, bitXor_self, bitXor_zero_right]

/-- Involution cancellation `a ⊕ (a ⊕ b) = b`. -/
theorem bitXor_cancel_left {m : ℕ} (a b : BitVecM m) : bitXor a (bitXor a b) = b := by
  rw [← bitXor_assoc, bitXor_self, bitXor_zero_left]

/-- Solving `r ⊕ s = b` uniquely for `r = b ⊕ s`. -/
theorem bitXor_eq_iff {m : ℕ} (r s b : BitVecM m) : bitXor r s = b ↔ r = bitXor b s := by
  constructor
  · intro h; rw [← h, bitXor_cancel_right]
  · intro h; rw [h, bitXor_cancel_right]

/-- Translation by a fixed shift `s` is an involution bijection on `BitVecM m`. -/
def bitXorEquiv {m : ℕ} (s : BitVecM m) : BitVecM m ≃ BitVecM m where
  toFun r := bitXor r s
  invFun r := bitXor r s
  left_inv r := bitXor_cancel_right r s
  right_inv r := bitXor_cancel_right r s

/-- Encode a `BitVecM m` as a natural number in `< 2 ^ m` (LSB-first). -/
def bitsToNat : ∀ {m : ℕ}, BitVecM m → ℕ
  | 0, _ => 0
  | m + 1, v => (if v 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin m => v i.succ)

/-- `bitsToNat v` is strictly less than `2 ^ m`. -/
theorem bitsToNat_lt : ∀ {m : ℕ} (v : BitVecM m), bitsToNat v < 2 ^ m
  | 0, _ => by simp [bitsToNat]
  | m + 1, v => by
      have ih := bitsToNat_lt (fun i : Fin m => v i.succ)
      simp only [bitsToNat, pow_succ']
      cases v 0
      · simp; omega
      · simp; omega

/-- Decode a natural number into its low `m` bits (LSB-first). -/
def natToBits : ∀ (m : ℕ), ℕ → BitVecM m
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, n => Fin.cons (n % 2 == 1) (natToBits m (n / 2))

/-- `natToBits` is a left inverse to `bitsToNat`. -/
theorem natToBits_bitsToNat : ∀ {m : ℕ} (v : BitVecM m), natToBits m (bitsToNat v) = v
  | 0, v => by funext i; exact Fin.elim0 i
  | m + 1, v => by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [natToBits, bitsToNat, Fin.cons_zero]
        cases h : v 0 <;> simp
      · intro j
        simp only [natToBits, bitsToNat, Fin.cons_succ]
        have hdiv : ((if v 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m => v k.succ)) / 2 =
            bitsToNat (fun k : Fin m => v k.succ) := by
          cases v 0
          · simp
          · simp; omega
        rw [hdiv]
        exact congrFun (natToBits_bitsToNat (fun k : Fin m => v k.succ)) j

/-- `bitsToNat` recovers `n % 2 ^ m` from `natToBits m n`. -/
theorem bitsToNat_natToBits : ∀ (m n : ℕ), bitsToNat (natToBits m n) = n % 2 ^ m
  | 0, n => by simp [bitsToNat, Nat.mod_one]
  | m + 1, n => by
      have ih := bitsToNat_natToBits m (n / 2)
      have htail : (fun i : Fin m => natToBits (m + 1) n i.succ) = natToBits m (n / 2) := by
        funext i; simp [natToBits]
      simp only [bitsToNat, htail, ih]
      simp only [natToBits, Fin.cons_zero]
      rw [pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Computable bijection between `Fin (2 ^ m)` and `BitVecM m`. -/
def finPow2EquivBits (m : ℕ) : Fin (2 ^ m) ≃ BitVecM m where
  toFun r := natToBits m r.val
  invFun v := ⟨bitsToNat v, bitsToNat_lt v⟩
  left_inv r := Fin.ext (by dsimp only; rw [bitsToNat_natToBits, Nat.mod_eq_of_lt r.isLt])
  right_inv v := natToBits_bitsToNat v

/-- Computable bitwise XOR transferred onto `Fin (2 ^ m)`. -/
def xorFin {m : ℕ} (a b : Fin (2 ^ m)) : Fin (2 ^ m) :=
  (finPow2EquivBits m).symm (bitXor (finPow2EquivBits m a) (finPow2EquivBits m b))

/-- `xorFin` is commutative. -/
theorem xorFin_comm {m : ℕ} (a b : Fin (2 ^ m)) : xorFin a b = xorFin b a := by
  unfold xorFin
  rw [bitXor_comm]

/-- `xorFin` is associative. -/
theorem xorFin_assoc {m : ℕ} (a b c : Fin (2 ^ m)) :
    xorFin (xorFin a b) c = xorFin a (xorFin b c) := by
  unfold xorFin
  simp only [Equiv.apply_symm_apply, bitXor_assoc]

/-- `xorFin` cancels on the right: `(a ⊕ b) ⊕ b = a`. -/
theorem xorFin_cancel_right {m : ℕ} (a b : Fin (2 ^ m)) : xorFin (xorFin a b) b = a := by
  unfold xorFin
  simp only [Equiv.apply_symm_apply, bitXor_cancel_right, Equiv.symm_apply_apply]

/-- `xorFin` cancels on the left: `a ⊕ (a ⊕ b) = b`. -/
theorem xorFin_cancel_left {m : ℕ} (a b : Fin (2 ^ m)) : xorFin a (xorFin a b) = b := by
  unfold xorFin
  simp only [Equiv.apply_symm_apply, bitXor_cancel_left, Equiv.symm_apply_apply]

/-- Solving `xorFin r s = b` uniquely for `r = xorFin b s`. -/
theorem xorFin_eq_iff {m : ℕ} (r s b : Fin (2 ^ m)) : xorFin r s = b ↔ r = xorFin b s := by
  constructor
  · intro h; rw [← h, xorFin_cancel_right]
  · intro h; rw [h, xorFin_cancel_right]

/-- Translation by a fixed shift `s` is an involution bijection on `Fin (2 ^ m)`. -/
def xorFinEquiv {m : ℕ} (s : Fin (2 ^ m)) : Fin (2 ^ m) ≃ Fin (2 ^ m) where
  toFun r := xorFin r s
  invFun r := xorFin r s
  left_inv r := xorFin_cancel_right r s
  right_inv r := xorFin_cancel_right r s

/-- Bijection between `BitVecM m` and `Cube m = Fin m → ZMod 2`. -/
def bitsEquivCube (m : ℕ) : BitVecM m ≃ Cube m where
  toFun b i := if b i then 1 else 0
  invFun v i := decide (v i = 1)
  left_inv b := by
    funext i
    change decide ((if b i = true then (1 : ZMod 2) else 0) = 1) = b i
    cases b i <;> decide
  right_inv v := by
    funext i; dsimp only
    rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h]

/-- `bitsEquivCube` sends `bitXor` to addition in `𝔽₂^m`. -/
theorem bitsEquivCube_xor {m : ℕ} (a b : BitVecM m) :
    bitsEquivCube m (bitXor a b) = bitsEquivCube m a + bitsEquivCube m b := by
  funext i
  change (if xor (a i) (b i) then (1 : ZMod 2) else 0) =
    (if a i then 1 else 0) + (if b i then 1 else 0)
  cases a i <;> cases b i <;> decide

/-- Exact cardinality of `BitVecM m`. -/
theorem card_bitVecM (m : ℕ) : Fintype.card (BitVecM m) = 2 ^ m := by
  simp [BitVecM]

/-- Exact cardinality of `Cube m`. -/
theorem card_cube (m : ℕ) : Fintype.card (Cube m) = 2 ^ m := by
  simp [Cube]

/-- Exact count of coins `r : Fin (2 ^ m)` where `P r = true`. -/
def acceptCount {m : ℕ} (P : Fin (2 ^ m) → Bool) : ℕ :=
  (Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card

/-- Exact count of coins `r : Fin (2 ^ m)` where `P r ≠ target`. -/
def errorCount {m : ℕ} (P : Fin (2 ^ m) → Bool) (target : Bool) : ℕ :=
  (Finset.univ.filter fun r : Fin (2 ^ m) => P r ≠ target).card

/-- Exact rational acceptance probability over uniform `r ∈ Fin (2 ^ m)`. -/
def acceptProb {m : ℕ} (P : Fin (2 ^ m) → Bool) : ℚ :=
  (acceptCount P : ℚ) / (2 ^ m : ℚ)

/-- Exact rational error probability `Pr_r[P r ≠ target]` over uniform `r ∈ Fin (2 ^ m)`. -/
def errorProb {m : ℕ} (P : Fin (2 ^ m) → Bool) (target : Bool) : ℚ :=
  (errorCount P target : ℚ) / (2 ^ m : ℚ)

/-- Complementary coin counts sum to `2 ^ m`. -/
theorem acceptCount_add_rejectCount {m : ℕ} (P : Fin (2 ^ m) → Bool) :
    acceptCount P + errorCount P true = 2 ^ m := by
  unfold acceptCount errorCount
  have h := card_filter_add_card_filter_not
    (Finset.univ : Finset (Fin (2 ^ m))) (fun r => P r = true)
  simpa using h

/-- Error count with respect to `false` equals `acceptCount`. -/
theorem errorCount_false_eq_acceptCount {m : ℕ} (P : Fin (2 ^ m) → Bool) :
    errorCount P false = acceptCount P := by
  unfold errorCount acceptCount
  congr 1
  ext r
  cases P r <;> simp

/-- `acceptProb P + errorProb P true = 1`. -/
theorem acceptProb_add_errorProb_true {m : ℕ} (P : Fin (2 ^ m) → Bool) :
    acceptProb P + errorProb P true = 1 := by
  unfold acceptProb errorProb
  have hpos : (2 ^ m : ℚ) ≠ 0 := by positivity
  rw [← add_div, div_eq_one_iff_eq hpos]
  exact_mod_cast acceptCount_add_rejectCount P

/-- `errorProb` is nonnegative and at most `1`. -/
theorem errorProb_bounds {m : ℕ} (P : Fin (2 ^ m) → Bool) (target : Bool) :
    0 ≤ errorProb P target ∧ errorProb P target ≤ 1 := by
  unfold errorProb errorCount
  have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hpos]
  have hle : (Finset.univ.filter fun r : Fin (2 ^ m) => P r ≠ target).card ≤ 2 ^ m := by
    calc (Finset.univ.filter fun r : Fin (2 ^ m) => P r ≠ target).card
        ≤ (Finset.univ : Finset (Fin (2 ^ m))).card := Finset.card_filter_le _ _
      _ = 2 ^ m := by simp
  exact_mod_cast hle

/-- A concrete clocked randomized word program with polynomial coin length
`rLen n = cr * (n + 1) ^ kr` and deterministic evaluation bounded by clock
`ct * (|x| + 1) ^ kt`. -/
structure RandWordProg where
  -- Coin-length polynomial coefficient.
  cr : ℕ
  -- Coin-length polynomial exponent.
  kr : ℕ
  -- Time-clock polynomial coefficient.
  ct : ℕ
  -- Time-clock polynomial exponent.
  kt : ℕ
  -- Deterministic clocked decision function on input `x` and uniform random string `r`.
  eval : (x : Word) → Fin (2 ^ (cr * (x.length + 1) ^ kr)) → Bool

/-- Coin length of `P` on input length `n`. -/
def RandWordProg.rLen (P : RandWordProg) (n : ℕ) : ℕ :=
  P.cr * (n + 1) ^ P.kr

/-- Time clock of `P` on input length `n`. -/
def RandWordProg.tBound (P : RandWordProg) (n : ℕ) : ℕ :=
  P.ct * (n + 1) ^ P.kt

/-- Two-sided bounded-error randomized polynomial-time class `BPP` (`error ≤ 1 / 3`). -/
def InBPP (L : Word → Bool) : Prop :=
  ∃ P : RandWordProg, ∀ x : Word,
    errorProb (P.eval x) (L x) ≤ 1 / 3

/-- One-sided error randomized polynomial-time class `RP` (completeness `≥ 1 / 2`, zero false
positives). -/
def InRP (L : Word → Bool) : Prop :=
  ∃ P : RandWordProg, ∀ x : Word,
    (L x = true → 1 / 2 ≤ acceptProb (P.eval x)) ∧
    (L x = false → acceptCount (P.eval x) = 0)

/-- Merlin–Arthur class `MA` (Merlin proof `w : Fin (2 ^ wLen)` before Arthur's random coins
`r : Fin (2 ^ rLen)`). -/
def InMA (L : Word → Bool) : Prop :=
  ∃ (cw kw cr kr : ℕ)
    (V : (x : Word) → Fin (2 ^ (cw * (x.length + 1) ^ kw)) →
      Fin (2 ^ (cr * (x.length + 1) ^ kr)) → Bool),
    ∀ x : Word,
      (L x = true → ∃ w, 2 / 3 ≤ acceptProb (V x w)) ∧
      (L x = false → ∀ w, acceptProb (V x w) ≤ 1 / 3)

/-- Arthur–Merlin class `AM` (Arthur's coins `r` precede Merlin's response `w`). -/
def InAM (L : Word → Bool) : Prop :=
  ∃ (cr kr cw kw : ℕ)
    (V : (x : Word) → Fin (2 ^ (cr * (x.length + 1) ^ kr)) →
      Fin (2 ^ (cw * (x.length + 1) ^ kw)) → Bool),
    ∀ x : Word,
      (L x = true → 2 / 3 ≤ acceptProb (fun r => decide (∃ w, V x r w = true))) ∧
      (L x = false → acceptProb (fun r => decide (∃ w, V x r w = true)) ≤ 1 / 3)

/-- Polynomial-hierarchy class `Σ₂^P` (`∃ y ∀ z, V x y z = true`). -/
def InSigma2 (L : Word → Bool) : Prop :=
  ∃ (c1 k1 c2 k2 : ℕ)
    (V : (x : Word) → Fin (2 ^ (c1 * (x.length + 1) ^ k1)) →
      Fin (2 ^ (c2 * (x.length + 1) ^ k2)) → Bool),
    ∀ x : Word,
      L x = true ↔ ∃ y, ∀ z, V x y z = true

/-- Polynomial-hierarchy class `Π₂^P` (`∀ y ∃ z, V x y z = true`). -/
def InPi2 (L : Word → Bool) : Prop :=
  ∃ (c1 k1 c2 k2 : ℕ)
    (V : (x : Word) → Fin (2 ^ (c1 * (x.length + 1) ^ k1)) →
      Fin (2 ^ (c2 * (x.length + 1) ^ k2)) → Bool),
    ∀ x : Word,
      L x = true ↔ ∀ y, ∃ z, V x y z = true

/-- Zero-error probabilistic polynomial time with an `NP` oracle (`ZPP^{NP}`): on input `x` and
random seed `s : Fin (2 ^ rLen)`, a pair of `coNP`/`NP`-oracle certificates (`Qyes`, `Qno`) never
errs (`(∀ w, Qyes x s w = true) → L x = true` and `(∀ w, Qno x s w = true) → L x = false`) and
certifies the answer on at least half of all random seeds `s`. -/
def InZPPNP (L : Word → Bool) : Prop :=
  ∃ (cr kr c1 k1 c2 k2 : ℕ)
    (Qyes : (x : Word) → Fin (2 ^ (cr * (x.length + 1) ^ kr)) →
      Fin (2 ^ (c1 * (x.length + 1) ^ k1)) → Bool)
    (Qno : (x : Word) → Fin (2 ^ (cr * (x.length + 1) ^ kr)) →
      Fin (2 ^ (c2 * (x.length + 1) ^ k2)) → Bool),
    ∀ x : Word,
      (∀ s, (∀ w, Qyes x s w = true) → L x = true) ∧
      (∀ s, (∀ w, Qno x s w = true) → L x = false) ∧
      1 / 2 ≤ acceptProb (fun s =>
        decide ((∀ w, Qyes x s w = true) ∨ (∀ w, Qno x s w = true)))

/-- Helper bijection splitting `Fin (2 ^ (2 * m))` into `Fin (2 ^ m) × Fin (2 ^ m)`. -/
def finTwoMulEquiv (m : ℕ) : Fin (2 ^ (2 * m)) ≃ Fin (2 ^ m) × Fin (2 ^ m) :=
  (Equiv.cast (congrArg Fin (by rw [two_mul, pow_add]))).trans finProdFinEquiv.symm

/-- Every `RP` language belongs to `BPP` (taking 2 independent OR-trials raises completeness from
`1 / 2` to `3 / 4 ≥ 2 / 3` while preserving zero soundness error). -/
theorem inRP_subset_inBPP {L : Word → Bool} (hRP : InRP L) : InBPP L := by
  obtain ⟨P, hP⟩ := hRP
  let rLen (x : Word) := P.cr * (x.length + 1) ^ P.kr
  have hmul : ∀ x : Word, 2 * P.cr * (x.length + 1) ^ P.kr = 2 * rLen x := fun x => by
    dsimp only [rLen]; ring
  let split (x : Word) : Fin (2 ^ (2 * P.cr * (x.length + 1) ^ P.kr)) ≃
      Fin (2 ^ rLen x) × Fin (2 ^ rLen x) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) (hmul x))).trans (finTwoMulEquiv (rLen x))
  let P2 : RandWordProg :=
    { cr := 2 * P.cr
      kr := P.kr
      ct := 2 * P.ct + 1
      kt := P.kt
      eval := fun x s =>
        let p := split x s
        P.eval x p.1 || P.eval x p.2 }
  refine ⟨P2, fun x => ?_⟩
  have hpow : 2 ^ (2 * P.cr * (x.length + 1) ^ P.kr) = 2 ^ rLen x * 2 ^ rLen x := by
    rw [hmul x, two_mul, pow_add]
  have herr_card : errorCount (P2.eval x) (L x) =
      (Finset.univ.filter fun p : Fin (2 ^ rLen x) × Fin (2 ^ rLen x) =>
        (P.eval x p.1 || P.eval x p.2) ≠ L x).card := by
    unfold errorCount
    refine Finset.card_bij (fun s _ => split x s) ?_ ?_ ?_
    · intro s hs
      have h1 := (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · intro a _ b _ hab
      exact (split x).injective hab
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      refine ⟨(split x).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (split x).apply_symm_apply p⟩
      simpa [P2] using h1
  cases hLx : L x with
  | false =>
      rw [hLx] at herr_card
      have hzero : acceptCount (P.eval x) = 0 := (hP x).2 hLx
      have hnone : ∀ r, P.eval x r = false := by
        intro r
        by_contra hne
        have ht : P.eval x r = true := by cases hr : P.eval x r <;> simp_all
        have hpos : 0 < acceptCount (P.eval x) :=
          Finset.card_pos.mpr ⟨r, by simp [ht]⟩
        omega
      have hc0 : errorCount (P2.eval x) false = 0 := by
        rw [herr_card]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _
        simp [hnone p.1, hnone p.2]
      unfold errorProb
      rw [hc0]
      norm_num
  | true =>
      rw [hLx] at herr_card
      have hcomp : 1 / 2 ≤ acceptProb (P.eval x) := (hP x).1 hLx
      have hrej_le : 2 * errorCount (P.eval x) true ≤ 2 ^ rLen x := by
        unfold acceptProb at hcomp
        have hpos : (0 : ℚ) < (2 ^ rLen x : ℚ) := by positivity
        have hsum : acceptCount (P.eval x) + errorCount (P.eval x) true = 2 ^ rLen x :=
          acceptCount_add_rejectCount (P.eval x)
        have hq : (2 ^ rLen x : ℚ) ≤ 2 * (acceptCount (P.eval x) : ℚ) := by
          change 1 / 2 ≤ (acceptCount (P.eval x) : ℚ) / (2 ^ rLen x : ℚ) at hcomp
          rw [div_le_div_iff₀ (by norm_num) hpos] at hcomp
          linarith
        have hnat : 2 ^ rLen x ≤ 2 * acceptCount (P.eval x) := by exact_mod_cast hq
        omega
      have hprod : errorCount (P2.eval x) true = errorCount (P.eval x) true ^ 2 := by
        rw [herr_card]
        have hfilt : (Finset.univ.filter fun p : Fin (2 ^ rLen x) × Fin (2 ^ rLen x) =>
              (P.eval x p.1 || P.eval x p.2) ≠ true) =
            (Finset.univ.filter fun r => P.eval x r ≠ true) ×ˢ
              (Finset.univ.filter fun r => P.eval x r ≠ true) := by
          ext ⟨r1, r2⟩
          cases P.eval x r1 <;> cases P.eval x r2 <;> simp
        rw [hfilt, Finset.card_product, sq]
        rfl
      unfold errorProb
      rw [hprod]
      have hpowQ : (2 ^ (2 * P.cr * (x.length + 1) ^ P.kr) : ℚ) =
          (2 ^ rLen x * 2 ^ rLen x : ℚ) := by exact_mod_cast hpow
      change ((errorCount (P.eval x) true ^ 2 : ℕ) : ℚ) /
        (2 ^ (2 * P.cr * (x.length + 1) ^ P.kr) : ℚ) ≤ 1 / 3
      rw [hpowQ]
      have hsq : 4 * (errorCount (P.eval x) true) ^ 2 ≤ (2 ^ rLen x) ^ 2 := by
        have := Nat.mul_le_mul hrej_le hrej_le
        linarith
      have hsq' : 3 * (errorCount (P.eval x) true) ^ 2 ≤ (2 ^ rLen x) ^ 2 := by omega
      have hpos : (0 : ℚ) < (2 ^ rLen x * 2 ^ rLen x : ℚ) := by positivity
      rw [div_le_div_iff₀ hpos (by norm_num)]
      have hq : (3 : ℚ) * ((errorCount (P.eval x) true : ℚ) ^ 2) ≤ ((2 ^ rLen x : ℚ) ^ 2) := by
        exact_mod_cast hsq'
      push_cast
      nlinarith

/-- Every `BPP` language belongs to `MA` (ignoring Merlin's 0-bit witness). -/
theorem inBPP_subset_inMA {L : Word → Bool} (hBPP : InBPP L) : InMA L := by
  obtain ⟨P, hP⟩ := hBPP
  refine ⟨0, 0, P.cr, P.kr, fun x _ r => P.eval x r, fun x => ⟨fun hx => ?_, fun hx _ => ?_⟩⟩
  · refine ⟨⟨0, by simp⟩, ?_⟩
    have herr := hP x
    rw [hx] at herr
    have hsum := acceptProb_add_errorProb_true (P.eval x)
    linarith
  · have herr := hP x
    rw [hx] at herr
    unfold errorProb at herr
    unfold acceptProb
    rwa [← errorCount_false_eq_acceptCount]

/-- Every `BPP` language belongs to `AM`. -/
theorem inBPP_subset_inAM {L : Word → Bool} (hBPP : InBPP L) : InAM L := by
  obtain ⟨P, hP⟩ := hBPP
  refine ⟨P.cr, P.kr, 0, 0, fun x r _ => P.eval x r, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have herr := hP x
    rw [hx] at herr
    have heq : (fun r => decide (∃ _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)), P.eval x r = true)) =
        P.eval x := by
      funext r
      cases hr : P.eval x r <;> simp
    rw [heq]
    have hsum := acceptProb_add_errorProb_true (P.eval x)
    linarith
  · have herr := hP x
    rw [hx] at herr
    have heq : (fun r => decide (∃ _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)), P.eval x r = true)) =
        P.eval x := by
      funext r
      cases hr : P.eval x r <;> simp
    rw [heq]
    unfold errorProb at herr
    unfold acceptProb
    rwa [← errorCount_false_eq_acceptCount]

/-- `Σ₂^P` and `Π₂^P` are exact complements of each other. -/
theorem inSigma2_compl_iff_inPi2 (L : Word → Bool) :
    InSigma2 (fun x => !L x) ↔ InPi2 L := by
  constructor
  · rintro ⟨c1, k1, c2, k2, V, hV⟩
    refine ⟨c1, k1, c2, k2, fun x y z => !V x y z, fun x => ?_⟩
    have h := hV x
    constructor
    · intro hLx y
      by_contra hnot
      push Not at hnot
      have h1 : ∀ z, V x y z = true := fun z => by
        have := hnot z
        cases hz : V x y z <;> simp_all
      have h2 := h.mpr ⟨y, h1⟩
      simp [hLx] at h2
    · intro hall
      by_contra hLx
      have hfalse : L x = false := by cases hL : L x <;> simp_all
      have ht : (!L x) = true := by simp [hfalse]
      obtain ⟨y, hy⟩ := h.mp ht
      obtain ⟨z, hz⟩ := hall y
      have := hy z
      simp [this] at hz
  · rintro ⟨c1, k1, c2, k2, V, hV⟩
    refine ⟨c1, k1, c2, k2, fun x y z => !V x y z, fun x => ?_⟩
    have h := hV x
    constructor
    · intro hnotL
      have hfalse : L x = false := by cases hL : L x <;> simp_all
      by_contra hall
      push Not at hall
      have hpi : ∀ y, ∃ z, V x y z = true := fun y => by
        obtain ⟨z, hz⟩ := hall y
        exact ⟨z, by cases hv : V x y z <;> simp_all⟩
      have := h.mpr hpi
      simp [hfalse] at this
    · rintro ⟨y, hy⟩
      by_contra hnot
      have htrue : L x = true := by cases hL : L x <;> simp_all
      obtain ⟨z, hz⟩ := (h.mp htrue) y
      have := hy z
      simp [hz] at this

end ComplexityClasses

/-! ## Section 2: Pairwise-Independent Hash Families (`LinearHash`, `AffineHash`) & Chebyshev Sampler -/

section PairwiseHashing

/-- Inner product modulo `2` on `Cube m = Fin m → ZMod 2`. -/
def cubeDot {m : ℕ} (a b : Cube m) : ZMod 2 :=
  ∑ i : Fin m, a i * b i

/-- Linear hash family `LinearHash m k`: `k × m` binary matrix multiplication `A · x` over `𝔽₂`. -/
abbrev LinearHash (m k : ℕ) := Fin k → Cube m

/-- Evaluate `LinearHash m k` on `x : Cube m`. -/
def evalLinearHash {m k : ℕ} (A : LinearHash m k) (x : Cube m) : Cube k :=
  fun j => cubeDot (A j) x

/-- Affine hash family `AffineHash m k`: pairs `(A, b)` defining `x ↦ A · x + b` over `𝔽₂`. -/
abbrev AffineHash (m k : ℕ) := LinearHash m k × Cube k

/-- Evaluate `AffineHash m k` on `x : Cube m`. -/
def evalAffineHash {m k : ℕ} (h : AffineHash m k) (x : Cube m) : Cube k :=
  evalLinearHash h.1 x + h.2

/-- Exact cardinality of `LinearHash m k`. -/
theorem card_linearHash (m k : ℕ) : Fintype.card (LinearHash m k) = 2 ^ (k * m) := by
  simp only [LinearHash, Cube, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- Exact cardinality of `AffineHash m k`. -/
theorem card_affineHash (m k : ℕ) : Fintype.card (AffineHash m k) = 2 ^ (k * m + k) := by
  rw [Fintype.card_prod, card_linearHash, card_cube, pow_add]

/-- Every non-zero `x : Cube m` has a coordinate `i₀` with `x i₀ = 1`. -/
theorem exists_coord_one_of_ne_zero {m : ℕ} {x : Cube m} (hx : x ≠ 0) :
    ∃ i₀ : Fin m, x i₀ = 1 := by
  by_contra h
  push Not at h
  apply hx
  funext i
  rcases zmod2_eq_zero_or_one (x i) with h0 | h1
  · exact h0
  · exact absurd h1 (h i)

/-- For any fixed `x ≠ 0` in `𝔽₂^m` and any `y : Cube k`, the fiber `{A : LinearHash m k | A · x = y}`
satisfies `|fiber| * 2 ^ k = |LinearHash m k|`. -/
theorem linearHash_fiber_card {m k : ℕ} {x : Cube m} (hx : x ≠ 0) (y : Cube k) :
    (Finset.univ.filter fun A : LinearHash m k => evalLinearHash A x = y).card * 2 ^ k =
      Fintype.card (LinearHash m k) := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_one_of_ne_zero hx
  let addCol : LinearHash m k → Cube k → LinearHash m k :=
    fun A d j i => if i = i₀ then A j i + d j else A j i
  have hcol_eval : ∀ A d, evalLinearHash (addCol A d) x = evalLinearHash A x + d := by
    intro A d
    funext j
    simp only [evalLinearHash, cubeDot, Pi.add_apply, addCol]
    have hsplit : ∀ i : Fin m,
        (if i = i₀ then A j i + d j else A j i) * x i =
        A j i * x i + (if i = i₀ then d j * x i₀ else 0) := by
      intro i
      split_ifs with hi
      · subst hi; ring
      · simp
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hi₀, mul_one]
  have hbij : (Finset.univ.filter fun A : LinearHash m k => evalLinearHash A x = y).card *
      Fintype.card (Cube k) = Fintype.card (LinearHash m k) := by
    rw [← Finset.card_univ (α := Cube k), ← Finset.card_product]
    refine Finset.card_bij (fun p _ => addCol p.1 p.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 h1 p2 h2 heq
      rcases p1 with ⟨A1, d1⟩
      rcases p2 with ⟨A2, d2⟩
      have hA1 : evalLinearHash A1 x = y := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have hA2 : evalLinearHash A2 x = y := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      have hd : d1 = d2 := by
        have he := congrArg (fun A => evalLinearHash A x) heq
        rw [hcol_eval, hcol_eval, hA1, hA2] at he
        exact add_left_cancel he
      subst hd
      refine Prod.ext ?_ rfl
      funext j i
      have hij := congrFun (congrFun heq j) i
      dsimp only [addCol] at hij
      split_ifs at hij with hi
      · exact add_right_cancel hij
      · exact hij
    · intro A _
      let d : Cube k := evalLinearHash A x - y
      let A0 : LinearHash m k := addCol A d
      have hA0_eval : evalLinearHash A0 x = y := by
        rw [hcol_eval]
        funext j
        dsimp only [d, Pi.add_apply, Pi.sub_apply]
        rcases zmod2_eq_zero_or_one (evalLinearHash A x j) with h | h <;>
          rcases zmod2_eq_zero_or_one (y j) with hy | hy <;>
          rw [h, hy] <;> decide
      have hA_eq : addCol A0 d = A := by
        funext j i
        dsimp only [A0, addCol]
        split_ifs with hi
        · rcases zmod2_eq_zero_or_one (d j) with h0 | h1
          · simp [h0]
          · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h1, add_assoc, h2, add_zero]
        · rfl
      exact ⟨(A0, d), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA0_eval⟩,
        Finset.mem_univ _⟩, hA_eq⟩
  simpa [card_cube] using hbij

/-- **`AffineHash m k` is Uniform:** For every fixed `x : Cube m` and `y : Cube k`,
`Pr_h[h(x) = y] = 1 / 2 ^ k`. -/
theorem affineHash_uniform {m k : ℕ} (x : Cube m) (y : Cube k) :
    (Finset.univ.filter fun h : AffineHash m k => evalAffineHash h x = y).card * 2 ^ k =
      Fintype.card (AffineHash m k) := by
  have hbij : (Finset.univ.filter fun h : AffineHash m k => evalAffineHash h x = y).card =
      Fintype.card (LinearHash m k) := by
    refine Finset.card_bij (fun h _ => h.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 h1 p2 h2 hA
      rcases p1 with ⟨A1, b1⟩
      rcases p2 with ⟨A2, b2⟩
      simp only at hA
      subst hA
      have he1 : evalLinearHash A1 x + b1 = y := (Finset.mem_filter.mp h1).2
      have he2 : evalLinearHash A1 x + b2 = y := (Finset.mem_filter.mp h2).2
      exact Prod.ext rfl (add_left_cancel (he1.trans he2.symm))
    · intro A _
      refine ⟨(A, y - evalLinearHash A x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp [evalAffineHash]
  rw [hbij, Fintype.card_prod, card_cube]

/-- **`AffineHash m k` is Exact Pairwise Independent (2-Universal):** For any two distinct inputs
`x₁ ≠ x₂` in `𝔽₂^m` and any targets `y₁, y₂ ∈ 𝔽₂^k`, the number of affine hashes `h` with
`h(x₁) = y₁ ∧ h(x₂) = y₂` is `|AffineHash m k| / 4 ^ k`. -/
theorem affineHash_pairwise_indep {m k : ℕ} {x₁ x₂ : Cube m} (hne : x₁ ≠ x₂) (y₁ y₂ : Cube k) :
    (Finset.univ.filter fun h : AffineHash m k =>
        evalAffineHash h x₁ = y₁ ∧ evalAffineHash h x₂ = y₂).card * (2 ^ k * 2 ^ k) =
      Fintype.card (AffineHash m k) := by
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlin : ∀ (A : LinearHash m k),
      evalLinearHash A (x₁ - x₂) = evalLinearHash A x₁ - evalLinearHash A x₂ := by
    intro A
    funext j
    simp only [evalLinearHash, cubeDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hcard : (Finset.univ.filter fun h : AffineHash m k =>
        evalAffineHash h x₁ = y₁ ∧ evalAffineHash h x₂ = y₂).card =
      (Finset.univ.filter fun A : LinearHash m k => evalLinearHash A (x₁ - x₂) = y₁ - y₂).card := by
    refine Finset.card_bij (fun h _ => h.1) ?_ ?_ ?_
    · intro p hh
      rcases p with ⟨A, b⟩
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change evalLinearHash A x₁ + b = y₁ at h1
      change evalLinearHash A x₂ + b = y₂ at h2
      rw [hlin, ← h1, ← h2]
      abel
    · intro p1 h1 p2 h2 hA
      rcases p1 with ⟨A1, b1⟩
      rcases p2 with ⟨A2, b2⟩
      simp only at hA
      subst hA
      have he1 : evalLinearHash A1 x₁ + b1 = y₁ := (Finset.mem_filter.mp h1).2.1
      have he2 : evalLinearHash A1 x₁ + b2 = y₁ := (Finset.mem_filter.mp h2).2.1
      exact Prod.ext rfl (add_left_cancel (he1.trans he2.symm))
    · intro A hA
      have hA' : evalLinearHash A (x₁ - x₂) = y₁ - y₂ := (Finset.mem_filter.mp hA).2
      refine ⟨(A, y₂ - evalLinearHash A x₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      change evalLinearHash A x₁ + (y₂ - evalLinearHash A x₂) = y₁ ∧
        evalLinearHash A x₂ + (y₂ - evalLinearHash A x₂) = y₂
      refine ⟨?_, by abel⟩
      rw [hlin] at hA'
      have : evalLinearHash A x₁ = evalLinearHash A x₂ + (y₁ - y₂) := eq_add_of_sub_eq' hA'
      rw [this]
      abel
  rw [hcard, ← mul_assoc, linearHash_fiber_card hdiff (y₁ - y₂), Fintype.card_prod, card_cube]

/-- Compact `2 * m`-bit pairwise-independent family over a finite field `F`
(`h_{a,b}(x) = a * x + b`). -/
def fieldAffineEval {F : Type} [Field F] (h : F × F) (x : F) : F :=
  h.1 * x + h.2

/-- Exact uniformity of the compact `2 * m`-bit field affine hash `x ↦ a * x + b`. -/
theorem fieldAffineEval_uniform {F : Type} [Field F] [Fintype F] [DecidableEq F] (x y : F) :
    (Finset.univ.filter fun h : F × F => fieldAffineEval h x = y).card = Fintype.card F := by
  refine Finset.card_bij (fun h _ => h.1) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p1 h1 p2 h2 ha
    rcases p1 with ⟨a1, b1⟩
    rcases p2 with ⟨a2, b2⟩
    simp only at ha
    subst ha
    have he1 : a1 * x + b1 = y := (Finset.mem_filter.mp h1).2
    have he2 : a1 * x + b2 = y := (Finset.mem_filter.mp h2).2
    exact Prod.ext rfl (add_left_cancel (he1.trans he2.symm))
  · intro a _
    refine ⟨(a, y - a * x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp [fieldAffineEval]

/-- Exact pairwise independence of `fieldAffineEval`: for every `x₁ ≠ x₂` and `y₁, y₂`, there is a
unique seed `(a, b)` hitting both targets. -/
theorem fieldAffineEval_pairwise_indep {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {x₁ x₂ : F} (hne : x₁ ≠ x₂) (y₁ y₂ : F) :
    (Finset.univ.filter fun h : F × F =>
      fieldAffineEval h x₁ = y₁ ∧ fieldAffineEval h x₂ = y₂).card = 1 := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  let a0 : F := (y₁ - y₂) * (x₁ - x₂)⁻¹
  let b0 : F := y₁ - a0 * x₁
  have huniq : Finset.univ.filter (fun h : F × F =>
      fieldAffineEval h x₁ = y₁ ∧ fieldAffineEval h x₂ = y₂) = {(a0, b0)} := by
    ext p
    rcases p with ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, Prod.mk.injEq, fieldAffineEval]
    constructor
    · rintro ⟨h1, h2⟩
      have hsub : a * (x₁ - x₂) = y₁ - y₂ := by
        calc a * (x₁ - x₂) = (a * x₁ + b) - (a * x₂ + b) := by ring
          _ = y₁ - y₂ := by rw [h1, h2]
      have ha : a = a0 := by
        dsimp only [a0]
        rw [← hsub, mul_assoc, mul_inv_cancel₀ hd, mul_one]
      subst ha
      exact ⟨rfl, by dsimp only [b0]; rw [← h1]; ring⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨by dsimp only [b0]; ring, ?_⟩
      dsimp only [a0, b0]
      have hmul : (y₁ - y₂) * (x₁ - x₂)⁻¹ * (x₁ - x₂) = y₁ - y₂ := by
        rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
      have hrew : (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₂ + (y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₁) =
          y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * (x₁ - x₂) := by ring
      rw [hrew, hmul]
      ring
  rw [huniq, Finset.card_singleton]

/-- Abstract pairwise-independent `t`-tuple sampler `S : Seed → Fin t → Ω` where each marginal is
uniform on `Ω` and distinct coordinates are pairwise independent. -/
structure PairwiseSampler (Seed Ω : Type) [Fintype Seed] [Fintype Ω] [DecidableEq Ω] (t : ℕ) where
  -- Sampling map producing `t` correlated points in `Ω` from one seed.
  sample : Seed → Fin t → Ω
  -- Every marginal `sample · i` is uniform on `Ω`.
  uniform : ∀ (i : Fin t) (y : Ω),
    (Finset.univ.filter fun s : Seed => sample s i = y).card * Fintype.card Ω =
      Fintype.card Seed
  -- Distinct coordinates `(sample · i, sample · j)` are uniformly distributed on `Ω × Ω`.
  pairwise : ∀ (i j : Fin t), i ≠ j → ∀ (y₁ y₂ : Ω),
    (Finset.univ.filter fun s : Seed => sample s i = y₁ ∧ sample s j = y₂).card *
      (Fintype.card Ω * Fintype.card Ω) = Fintype.card Seed

/-- Explicit `2 * m`-bit pairwise-independent sampler over `F` for any `t ≤ |F|`: maps
`(a, b) ∈ F × F` to `i ↦ a * emb i + b`. -/
def fieldAffineSampler {F : Type} [Field F] [Fintype F] [DecidableEq F] {t : ℕ}
    (emb : Fin t ↪ F) : PairwiseSampler (F × F) F t where
  sample h i := fieldAffineEval h (emb i)
  uniform i y := by
    rw [fieldAffineEval_uniform, Fintype.card_prod]
  pairwise i j hij y₁ y₂ := by
    rw [fieldAffineEval_pairwise_indep (emb.injective.ne hij) y₁ y₂, one_mul, Fintype.card_prod]

/-- Exact rational expectation of an indicator `1_B(sample s i)` equals `|B| / |Ω|`. -/
theorem PairwiseSampler.sum_indicator {Seed Ω : Type} [Fintype Seed] [Fintype Ω] [DecidableEq Ω]
    {t : ℕ} (S : PairwiseSampler Seed Ω t) (B : Finset Ω) (i : Fin t) :
    (∑ s : Seed, if S.sample s i ∈ B then (1 : ℚ) else 0) * (Fintype.card Ω : ℚ) =
      (B.card : ℚ) * (Fintype.card Seed : ℚ) := by
  have hnat : (Finset.univ.filter fun s : Seed => S.sample s i ∈ B).card * Fintype.card Ω =
      B.card * Fintype.card Seed := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun s : Seed => S.sample s i ∈ B)
      (t := B) (f := fun s => S.sample s i) (fun s hs => (Finset.mem_filter.mp hs).2)
    rw [hfib, Finset.sum_mul]
    have hterm : ∀ y ∈ B,
        ((Finset.univ.filter fun s : Seed => S.sample s i ∈ B).filter
            fun s => S.sample s i = y).card * Fintype.card Ω = Fintype.card Seed := by
      intro y hy
      have heq : ((Finset.univ.filter fun s : Seed => S.sample s i ∈ B).filter
          fun s => S.sample s i = y) = Finset.univ.filter fun s : Seed => S.sample s i = y := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
      rw [heq, S.uniform i y]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsum : (∑ s : Seed, if S.sample s i ∈ B then (1 : ℚ) else 0) =
      ((Finset.univ.filter fun s : Seed => S.sample s i ∈ B).card : ℚ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  exact_mod_cast hnat

/-- Exact cross-moment `∑_s 1_B(sample s i) · 1_B(sample s j)` for `i ≠ j` equals
`|Seed| · (|B| / |Ω|)²`. -/
theorem PairwiseSampler.sum_indicator_mul {Seed Ω : Type} [Fintype Seed] [Fintype Ω]
    [DecidableEq Ω] {t : ℕ} (S : PairwiseSampler Seed Ω t) (B : Finset Ω)
    {i j : Fin t} (hij : i ≠ j) :
    (∑ s : Seed, (if S.sample s i ∈ B then (1 : ℚ) else 0) *
        (if S.sample s j ∈ B then (1 : ℚ) else 0)) *
      ((Fintype.card Ω : ℚ) * (Fintype.card Ω : ℚ)) =
      (B.card : ℚ) * (B.card : ℚ) * (Fintype.card Seed : ℚ) := by
  have hnat : (Finset.univ.filter fun s : Seed => S.sample s i ∈ B ∧ S.sample s j ∈ B).card *
      (Fintype.card Ω * Fintype.card Ω) = B.card * B.card * Fintype.card Seed := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun s : Seed => S.sample s i ∈ B ∧ S.sample s j ∈ B)
      (t := B ×ˢ B) (f := fun s => (S.sample s i, S.sample s j))
      (fun s hs => Finset.mem_product.mpr (Finset.mem_filter.mp hs).2)
    rw [hfib, Finset.sum_mul]
    have hterm : ∀ p ∈ B ×ˢ B,
        ((Finset.univ.filter fun s : Seed => S.sample s i ∈ B ∧ S.sample s j ∈ B).filter
            fun s => (S.sample s i, S.sample s j) = p).card *
          (Fintype.card Ω * Fintype.card Ω) = Fintype.card Seed := by
      intro ⟨y₁, y₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hy₁, hy₂⟩
      have heq : ((Finset.univ.filter fun s : Seed => S.sample s i ∈ B ∧ S.sample s j ∈ B).filter
          fun s => (S.sample s i, S.sample s j) = (y₁, y₂)) =
          Finset.univ.filter fun s : Seed => S.sample s i = y₁ ∧ S.sample s j = y₂ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun h => h.2, fun ⟨h1, h2⟩ => ⟨⟨h1 ▸ hy₁, h2 ▸ hy₂⟩, h1, h2⟩⟩
      rw [heq, S.pairwise i j hij y₁ y₂]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product, smul_eq_mul]
  have hsum : (∑ s : Seed, (if S.sample s i ∈ B then (1 : ℚ) else 0) *
        (if S.sample s j ∈ B then (1 : ℚ) else 0)) =
      ((Finset.univ.filter fun s : Seed => S.sample s i ∈ B ∧ S.sample s j ∈ B).card : ℚ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : S.sample s i ∈ B <;> by_cases h2 : S.sample s j ∈ B <;> simp [h1, h2]
  rw [hsum]
  exact_mod_cast hnat

/-- **Pairwise-Independent Chebyshev Bound (`pairwise_chebyshev_error_bound`):**
For any `B ⊆ Ω` of density `μ = |B| / |Ω| < δ` and any pairwise-independent `t`-tuple sampler `S`,
the fraction of seeds with at least `δ * t` hits in `B` is at most
`μ * (1 - μ) / (t * (δ - μ)²)`. -/
theorem pairwise_chebyshev_error_bound {Seed Ω : Type} [Fintype Seed] [Fintype Ω] [DecidableEq Ω]
    [Nonempty Seed] [Nonempty Ω] {t : ℕ} (ht : 0 < t)
    (S : PairwiseSampler Seed Ω t) (B : Finset Ω) (δ : ℚ)
    (hδ : (B.card : ℚ) / (Fintype.card Ω : ℚ) < δ) :
    let μ : ℚ := (B.card : ℚ) / (Fintype.card Ω : ℚ)
    let hitCount (s : Seed) : ℕ := (Finset.univ.filter fun i : Fin t => S.sample s i ∈ B).card
    ((Finset.univ.filter fun s : Seed => δ * (t : ℚ) ≤ (hitCount s : ℚ)).card : ℚ) /
        (Fintype.card Seed : ℚ) ≤
      μ * (1 - μ) / ((t : ℚ) * (δ - μ) ^ 2) := by
  intro μ hitCount
  have hΩ_pos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hS_pos : (0 : ℚ) < (Fintype.card Seed : ℚ) := by exact_mod_cast Fintype.card_pos (α := Seed)
  have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  have hgap_pos : (0 : ℚ) < δ - μ := sub_pos.mpr hδ
  let X (i : Fin t) (s : Seed) : ℚ := if S.sample s i ∈ B then 1 else 0
  let Z (i : Fin t) (s : Seed) : ℚ := X i s - μ
  have hX_sum : ∀ i : Fin t, ∑ s : Seed, X i s = μ * (Fintype.card Seed : ℚ) := by
    intro i
    have h := S.sum_indicator B i
    dsimp only [X, μ]
    field_simp [hΩ_pos.ne'] at h ⊢
    linarith
  have hX_mul : ∀ i j : Fin t, i ≠ j →
      ∑ s : Seed, X i s * X j s = μ * μ * (Fintype.card Seed : ℚ) := by
    intro i j hij
    have h := S.sum_indicator_mul B hij
    dsimp only [X, μ]
    field_simp [hΩ_pos.ne'] at h ⊢
    linarith
  have hZ_orth : ∀ i j : Fin t, i ≠ j → ∑ s : Seed, Z i s * Z j s = 0 := by
    intro i j hij
    have hexp : ∀ s : Seed, Z i s * Z j s = X i s * X j s - μ * X i s - μ * X j s + μ * μ := by
      intro s; dsimp only [Z]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hX_mul i j hij, hX_sum i, hX_sum j]
    ring
  have hZ_sq : ∀ i : Fin t, ∑ s : Seed, Z i s * Z i s = μ * (1 - μ) * (Fintype.card Seed : ℚ) := by
    intro i
    have hexp : ∀ s : Seed, Z i s * Z i s = (1 - 2 * μ) * X i s + μ * μ := by
      intro s
      dsimp only [Z, X]
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hX_sum i]
    ring
  have hvar : ∑ s : Seed, (∑ i : Fin t, Z i s) ^ 2 =
      (t : ℚ) * μ * (1 - μ) * (Fintype.card Seed : ℚ) := by
    have hsq_eq : ∀ s : Seed, (∑ i : Fin t, Z i s) ^ 2 =
        ∑ i : Fin t, ∑ j : Fin t, Z i s * Z j s := by
      intro s
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin t, ∑ s : Seed, ∑ j : Fin t, Z i s * Z j s =
        μ * (1 - μ) * (Fintype.card Seed : ℚ) := by
      intro i
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · exact hZ_sq i
      · intro j _ hji
        exact hZ_orth i j hji.symm
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_Z : ∀ s : Seed, ∑ i : Fin t, Z i s = (hitCount s : ℚ) - (t : ℚ) * μ := by
    intro s
    simp only [Z, X, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hitCount]
  let bad := Finset.univ.filter fun s : Seed => δ * (t : ℚ) ≤ (hitCount s : ℚ)
  have hmarkov : (bad.card : ℚ) * ((t : ℚ) * (δ - μ)) ^ 2 ≤
      ∑ s : Seed, (∑ i : Fin t, Z i s) ^ 2 := by
    calc (bad.card : ℚ) * ((t : ℚ) * (δ - μ)) ^ 2
        = ∑ _s ∈ bad, ((t : ℚ) * (δ - μ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ bad, (∑ i : Fin t, Z i s) ^ 2 := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hge : δ * (t : ℚ) ≤ (hitCount s : ℚ) := (Finset.mem_filter.mp hs).2
          rw [hsum_Z s]
          have h1 : (t : ℚ) * (δ - μ) ≤ (hitCount s : ℚ) - (t : ℚ) * μ := by linarith
          have h0 : 0 ≤ (t : ℚ) * (δ - μ) := by positivity
          nlinarith
      _ ≤ ∑ s : Seed, (∑ i : Fin t, Z i s) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun s => sq_nonneg _
  rw [hvar] at hmarkov
  have hdenom : (0 : ℚ) < (t : ℚ) * (δ - μ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hS_pos hdenom]
  have hmul_eq : (bad.card : ℚ) * ((t : ℚ) * (δ - μ) ^ 2) * (t : ℚ) =
      (bad.card : ℚ) * ((t : ℚ) * (δ - μ)) ^ 2 := by ring
  have hstep : (bad.card : ℚ) * ((t : ℚ) * (δ - μ) ^ 2) * (t : ℚ) ≤
      μ * (1 - μ) * (Fintype.card Seed : ℚ) * (t : ℚ) := by
    rw [hmul_eq]; linarith
  exact le_of_mul_le_mul_right hstep ht_pos

/-- Concrete Chebyshev specialization: reducing `BPP` error from `≤ 1 / 3` to `≤ 1 / 16` via `128`
pairwise-independent samples (costing only `2 * m` random bits over `GaloisField 2 m`). -/
theorem pairwise_chebyshev_third_to_sixteenth {Seed Ω : Type} [Fintype Seed] [Fintype Ω]
    [DecidableEq Ω] [Nonempty Seed] [Nonempty Ω]
    (S : PairwiseSampler Seed Ω 128) (B : Finset Ω)
    (hB : (B.card : ℚ) / (Fintype.card Ω : ℚ) ≤ 1 / 3) :
    let hitCount (s : Seed) : ℕ := (Finset.univ.filter fun i : Fin 128 => S.sample s i ∈ B).card
    ((Finset.univ.filter fun s : Seed => 64 ≤ hitCount s).card : ℚ) /
        (Fintype.card Seed : ℚ) ≤ 1 / 16 := by
  intro hitCount
  set μ : ℚ := (B.card : ℚ) / (Fintype.card Ω : ℚ)
  have hμ_nonneg : 0 ≤ μ := by positivity
  have hδ : μ < 1 / 2 := by linarith
  have hcheb : ((Finset.univ.filter fun s : Seed => (1 / 2 : ℚ) * (128 : ℚ) ≤ (hitCount s : ℚ)).card : ℚ) /
      (Fintype.card Seed : ℚ) ≤ μ * (1 - μ) / ((128 : ℚ) * (1 / 2 - μ) ^ 2) :=
    pairwise_chebyshev_error_bound (by decide : 0 < 128) S B (1 / 2) hδ
  have hfilt : (Finset.univ.filter fun s : Seed => 64 ≤ hitCount s) =
      (Finset.univ.filter fun s : Seed => (1 / 2 : ℚ) * (128 : ℚ) ≤ (hitCount s : ℚ)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h
    · have : (64 : ℚ) ≤ (hitCount s : ℚ) := by exact_mod_cast h
      linarith
    · have : (64 : ℚ) ≤ (hitCount s : ℚ) := by linarith
      exact_mod_cast this
  rw [hfilt]
  refine hcheb.trans ?_
  have hnum : μ * (1 - μ) ≤ 2 / 9 := by nlinarith
  have hden : (1 / 36 : ℚ) ≤ (1 / 2 - μ) ^ 2 := by nlinarith
  have hden_pos : (0 : ℚ) < (128 : ℚ) * (1 / 2 - μ) ^ 2 := by nlinarith
  exact (div_le_iff₀ hden_pos).mpr (by nlinarith)

end PairwiseHashing

/-! ## Section 3: Pure-`ℚ` Spectral Expander Walks & Explicit AGHP Cayley Expander -/

section PureRatExpanderWalks

/-- A labelled directed regular graph `(V, L, nbr)` with vertex type `V` and edge-label type `L`. -/
structure WalkGraph (V L : Type) where
  -- Next vertex reached from `u` along edge label `e`.
  nbr : V → L → V

/-- The vertex visited at step `i` of a walk starting at `v₀` with labels `e : Fin n → L`. -/
def walkVertex {V L : Type} (G : WalkGraph V L) :
    ∀ {n : ℕ}, V → (Fin n → L) → Fin (n + 1) → V
  | 0, v₀, _, _ => v₀
  | _ + 1, v₀, e, i =>
      Fin.cases v₀ (fun j => walkVertex G (G.nbr v₀ (e 0)) (Fin.tail e) j) i

/-- Step `0` of `walkVertex` is always the starting vertex `v₀`. -/
@[simp] theorem walkVertex_zero {V L : Type} (G : WalkGraph V L) {n : ℕ}
    (v₀ : V) (e : Fin n → L) : walkVertex G v₀ e 0 = v₀ := by
  cases n <;> rfl

/-- Step `j.succ` of `walkVertex` shifts by one edge `G.nbr v₀ (e 0)`. -/
@[simp] theorem walkVertex_succ {V L : Type} (G : WalkGraph V L) {n : ℕ}
    (v₀ : V) (e : Fin (n + 1) → L) (j : Fin (n + 1)) :
    walkVertex G v₀ e j.succ = walkVertex G (G.nbr v₀ (e 0)) (Fin.tail e) j := rfl

/-- Pure-`ℚ` uniform average `𝔼_{x ∈ α} f x` on a finite type `α`. -/
def qAvg {α : Type} [Fintype α] (f : α → ℚ) : ℚ :=
  (∑ x : α, f x) / (Fintype.card α : ℚ)

/-- Pure-`ℚ` normalized inner product `⟨f, g⟩ = 𝔼_x [f x · g x]`. -/
def qInner {α : Type} [Fintype α] (f g : α → ℚ) : ℚ :=
  qAvg (fun x => f x * g x)

/-- Pure-`ℚ` normalized `L₂`-norm squared `‖f‖₂² = 𝔼_x [f x²]`. -/
def qNormSq {α : Type} [Fintype α] (f : α → ℚ) : ℚ :=
  qInner f f

/-- Pure-`ℚ` `0/1` indicator of a subset `B : Finset V`. -/
def qInd {V : Type} [DecidableEq V] (B : Finset V) (x : V) : ℚ :=
  if x ∈ B then 1 else 0

/-- Pure-`ℚ` orthogonal projection `(P_B f)(x) = 1_B(x) · f(x)`. -/
def qProj {V : Type} [DecidableEq V] (B : Finset V) (f : V → ℚ) (x : V) : ℚ :=
  qInd B x * f x

/-- Pure-`ℚ` density `μ(B) = |B| / |V|`. -/
def qDensity {V : Type} [Fintype V] (B : Finset V) : ℚ :=
  (B.card : ℚ) / (Fintype.card V : ℚ)

/-- Pure-`ℚ` random-walk averaging operator `(W f)(u) = 𝔼_e [f (nbr u e)]`. -/
def walkOp {V L : Type} [Fintype L] (G : WalkGraph V L) (f : V → ℚ) (u : V) : ℚ :=
  qAvg (fun e : L => f (G.nbr u e))

/-- `qAvg` is additive. -/
theorem qAvg_add {α : Type} [Fintype α] (f g : α → ℚ) :
    qAvg (fun x => f x + g x) = qAvg f + qAvg g := by
  simp only [qAvg, Finset.sum_add_distrib, add_div]

/-- `qAvg` commutes with subtraction. -/
theorem qAvg_sub {α : Type} [Fintype α] (f g : α → ℚ) :
    qAvg (fun x => f x - g x) = qAvg f - qAvg g := by
  simp only [qAvg, Finset.sum_sub_distrib, sub_div]

/-- `qAvg` pulls out left scalar multiplication. -/
theorem qAvg_const_mul {α : Type} [Fintype α] (c : ℚ) (f : α → ℚ) :
    qAvg (fun x => c * f x) = c * qAvg f := by
  simp only [qAvg, ← Finset.mul_sum, mul_div_assoc]

/-- `qAvg` pulls out right scalar multiplication. -/
theorem qAvg_mul_const {α : Type} [Fintype α] (c : ℚ) (f : α → ℚ) :
    qAvg (fun x => f x * c) = qAvg f * c := by
  simp only [qAvg, ← Finset.sum_mul]; ring

/-- `qAvg` of a constant on a nonempty finite type is that constant. -/
theorem qAvg_const {α : Type} [Fintype α] [Nonempty α] (c : ℚ) :
    qAvg (fun _ : α => c) = c := by
  have h : (0 : ℚ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  simp only [qAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `qAvg` is monotone. -/
theorem qAvg_mono {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ x, f x ≤ g x) :
    qAvg f ≤ qAvg g := by
  unfold qAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- `qAvg` of a nonnegative function is nonnegative. -/
theorem qAvg_nonneg {α : Type} [Fintype α] {f : α → ℚ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ qAvg f := by
  unfold qAvg
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

/-- `qAvg` commutes across a bijection `e : α ≃ β`. -/
theorem qAvg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    qAvg (fun x => f (e x)) = qAvg f := by
  unfold qAvg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

/-- `qAvg` commutes over a product type (Fubini for finite sums). -/
theorem qAvg_comm {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    qAvg (fun a => qAvg (fun b => f a b)) = qAvg (fun b => qAvg (fun a => f a b)) := by
  simp only [qAvg, ← Finset.sum_div, div_div, mul_comm (Fintype.card β : ℚ)]
  rw [Finset.sum_comm]

/-- `qAvg` over a product equals the iterated `qAvg`. -/
theorem qAvg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    qAvg f = qAvg (fun a => qAvg (fun b => f (a, b))) := by
  unfold qAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

/-- `qAvg` commutes with finite sums. -/
theorem qAvg_sum {α ι : Type} [Fintype α] (s : Finset ι) (f : ι → α → ℚ) :
    qAvg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, qAvg (f i) := by
  simp only [qAvg, Finset.sum_div]
  rw [Finset.sum_comm]

/-- `qAvg` of an indicator `qInd B` is `qDensity B`. -/
theorem qAvg_qInd {V : Type} [Fintype V] [DecidableEq V] (B : Finset V) :
    qAvg (qInd B) = qDensity B := by
  unfold qAvg qInd qDensity
  rw [Finset.sum_boole]
  simp

/-- `qNormSq` of an indicator `qInd B` is `qDensity B`. -/
theorem qNormSq_qInd {V : Type} [Fintype V] [DecidableEq V] (B : Finset V) :
    qNormSq (qInd B) = qDensity B := by
  unfold qNormSq qInner
  have hsq : ∀ x, qInd B x * qInd B x = qInd B x := fun x => by
    simp only [qInd]; split_ifs <;> norm_num
  simp_rw [hsq, qAvg_qInd]

/-- `qNormSq` is nonnegative. -/
theorem qNormSq_nonneg {α : Type} [Fintype α] (f : α → ℚ) : 0 ≤ qNormSq f :=
  qAvg_nonneg fun x => mul_self_nonneg (f x)

/-- Pure-`ℚ` Cauchy–Schwarz inequality: `⟨f, g⟩² ≤ ‖f‖₂² · ‖g‖₂²`, proved purely algebraically
without square roots. -/
theorem qInner_sq_le {α : Type} [Fintype α] (f g : α → ℚ) :
    qInner f g ^ 2 ≤ qNormSq f * qNormSq g := by
  have hnonneg : 0 ≤ ∑ x : α, ∑ y : α, (f x * g y - f y * g x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ x : α, ∑ y : α, (f x * g y - f y * g x) ^ 2 =
      2 * ((∑ x : α, f x * f x) * (∑ y : α, g y * g y) - (∑ x : α, f x * g x) ^ 2) := by
    have h1 : ∀ x y : α, (f x * g y - f y * g x) ^ 2 =
        (f x * f x) * (g y * g y) + (f y * f y) * (g x * g x) - 2 * (f x * g x) * (f y * g y) := by
      intro x y; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hsum_le : (∑ x : α, f x * g x) ^ 2 ≤ (∑ x : α, f x * f x) * (∑ y : α, g y * g y) := by
    linarith
  unfold qNormSq qInner qAvg
  have hsq : ((∑ x : α, f x * g x) / (Fintype.card α : ℚ)) ^ 2 =
      (∑ x : α, f x * g x) ^ 2 / (Fintype.card α : ℚ) ^ 2 := by ring
  have hrhs : ((∑ x : α, f x * f x) / (Fintype.card α : ℚ)) *
      ((∑ x : α, g x * g x) / (Fintype.card α : ℚ)) =
      ((∑ x : α, f x * f x) * (∑ x : α, g x * g x)) / (Fintype.card α : ℚ) ^ 2 := by ring
  rw [hsq, hrhs]
  exact div_le_div_of_nonneg_right hsum_le (sq_nonneg _)

/-- In-regularity of a labelled graph: `walkOp G` preserves `qAvg`. -/
def IsInRegular {V L : Type} [Fintype V] [Fintype L] (G : WalkGraph V L) : Prop :=
  ∀ f : V → ℚ, qAvg (walkOp G f) = qAvg f

/-- Pure-`ℚ` spectral expander predicate (`IsSpectralExpander G lam`): `0 ≤ lam`, `G` is in-regular,
and for every zero-mean function `g : V → ℚ`, `‖W g‖₂² ≤ lam² · ‖g‖₂²`. -/
def IsSpectralExpander {V L : Type} [Fintype V] [Fintype L]
    (G : WalkGraph V L) (lam : ℚ) : Prop :=
  0 ≤ lam ∧ IsInRegular G ∧ ∀ g : V → ℚ, qAvg g = 0 → qNormSq (walkOp G g) ≤ lam ^ 2 * qNormSq g

/-- An abstract linear operator `T` on `V → ℚ` satisfying the pure-`ℚ` spectral gap `lam`. -/
structure RatSpectralOp (V : Type) [Fintype V] (T : (V → ℚ) → (V → ℚ)) (lam : ℚ) : Prop where
  -- Nonnegativity of `lam`.
  lam_nonneg : 0 ≤ lam
  -- `T` is additive.
  map_add : ∀ f g, T (fun x => f x + g x) = fun x => T f x + T g x
  -- `T` fixes constant functions.
  map_const : ∀ c, T (fun _ => c) = fun _ => c
  -- `T` preserves uniform average.
  preserves_avg : ∀ f, qAvg (T f) = qAvg f
  -- `T` preserves pointwise nonnegativity.
  map_nonneg : ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T f x
  -- `T` contracts zero-mean functions in `L₂²` by `lam²`.
  orth_contr : ∀ g, qAvg g = 0 → qNormSq (T g) ≤ lam ^ 2 * qNormSq g

/-- `walkOp G` satisfies `RatSpectralOp` whenever `IsSpectralExpander G lam`. -/
theorem walkOp_ratSpectralOp {V L : Type} [Fintype V] [Fintype L] [Nonempty L]
    {G : WalkGraph V L} {lam : ℚ} (hG : IsSpectralExpander G lam) :
    RatSpectralOp V (walkOp G) lam where
  lam_nonneg := hG.1
  map_add f g := by funext u; exact qAvg_add _ _
  map_const c := by funext u; exact qAvg_const c
  preserves_avg := hG.2.1
  map_nonneg f hf u := qAvg_nonneg fun e => hf (G.nbr u e)
  orth_contr := hG.2.2

/-- Weakening the spectral bound `lam ≤ lam'` of a `RatSpectralOp`. -/
theorem RatSpectralOp.mono {V : Type} [Fintype V] {T : (V → ℚ) → (V → ℚ)} {lam lam' : ℚ}
    (hT : RatSpectralOp V T lam) (hle : lam ≤ lam') : RatSpectralOp V T lam' where
  lam_nonneg := hT.lam_nonneg.trans hle
  map_add := hT.map_add
  map_const := hT.map_const
  preserves_avg := hT.preserves_avg
  map_nonneg := hT.map_nonneg
  orth_contr g hg :=
    (hT.orth_contr g hg).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.lam_nonneg hle 2) (qNormSq_nonneg g))

/-- Iterating a `lam`-spectral operator `g` times gives a `lam ^ g`-spectral operator. -/
theorem RatSpectralOp.iterate {V : Type} [Fintype V] {T : (V → ℚ) → (V → ℚ)} {lam : ℚ}
    (hT : RatSpectralOp V T lam) : ∀ g : ℕ, RatSpectralOp V (T^[g]) (lam ^ g)
  | 0 =>
      { lam_nonneg := by norm_num
        map_add := fun _ _ => rfl
        map_const := fun _ => rfl
        preserves_avg := fun _ => rfl
        map_nonneg := fun _ hf => hf
        orth_contr := fun _ _ => by simp }
  | g + 1 =>
      let ih := hT.iterate g
      { lam_nonneg := pow_nonneg hT.lam_nonneg _
        map_add := fun f1 f2 => by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih.map_add, hT.map_add]
        map_const := fun c => by
          rw [Function.iterate_succ_apply', ih.map_const, hT.map_const]
        preserves_avg := fun f => by
          rw [Function.iterate_succ_apply', hT.preserves_avg, ih.preserves_avg]
        map_nonneg := fun f hf => by
          rw [Function.iterate_succ_apply']
          exact hT.map_nonneg _ (ih.map_nonneg f hf)
        orth_contr := fun f hf => by
          rw [Function.iterate_succ_apply']
          have h0 : qAvg (T^[g] f) = 0 := by rw [ih.preserves_avg, hf]
          calc qNormSq (T (T^[g] f))
              ≤ lam ^ 2 * qNormSq (T^[g] f) := hT.orth_contr _ h0
            _ ≤ lam ^ 2 * ((lam ^ g) ^ 2 * qNormSq f) :=
                mul_le_mul_of_nonneg_left (ih.orth_contr f hf) (sq_nonneg _)
            _ = (lam ^ (g + 1)) ^ 2 * qNormSq f := by ring }

/-- **Pure-`ℚ` Square-Root-Free Two-Set Projection Contraction (`proj_spectralOp_proj_norm_sq_le`):**
If `T` is a `lam`-spectral operator and `A, B ⊆ V` both have density `≤ β₀`, then for every
vector `v : V → ℚ`,
`‖P_B (T (P_A v))‖₂² ≤ (β₀ + lam)² · ‖P_A v‖₂²`,
proved completely in `ℚ` via orthogonal decomposition and Cauchy–Schwarz without square roots. -/
theorem proj_spectralOp_proj_norm_sq_le {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : (V → ℚ) → (V → ℚ)} {lam β₀ : ℚ} (hT : RatSpectralOp V T lam)
    (A B : Finset V) (hA : qDensity A ≤ β₀) (hB : qDensity B ≤ β₀) (v : V → ℚ) :
    qNormSq (qProj B (T (qProj A v))) ≤ (β₀ + lam) ^ 2 * qNormSq (qProj A v) := by
  let u : V → ℚ := qProj A v
  let c : ℚ := qAvg u
  let g : V → ℚ := fun x => u x - c
  have hg_avg : qAvg g = 0 := by simp only [g, qAvg_sub, qAvg_const, c, sub_self]
  have hu_eq : u = fun x => (fun _ => c) x + g x := by funext x; dsimp only [g]; ring
  have hTu : T u = fun x => c + T g x := by
    conv_lhs => rw [hu_eq]
    rw [hT.map_add, hT.map_const]
  have hpyth : qNormSq u = c ^ 2 + qNormSq g := by
    have h1 : ∀ x, u x * u x = c ^ 2 + 2 * c * g x + g x * g x := by
      intro x; dsimp only [g]; ring
    unfold qNormSq qInner
    simp_rw [h1, qAvg_add, qAvg_const, qAvg_const_mul, hg_avg]
    ring
  have hc_sq : c ^ 2 ≤ qDensity A * qNormSq u := by
    have hc_eq : c = qInner (qInd A) u := by
      unfold c qInner
      congr 1; funext x
      simp only [u, qProj, qInd]
      split_ifs <;> ring
    rw [hc_eq, ← qNormSq_qInd A]
    exact qInner_sq_le (qInd A) u
  have hPB_sq : qNormSq (qProj B (T u)) =
      qDensity B * c ^ 2 + 2 * c * qInner (qInd B) (qProj B (T g)) + qNormSq (qProj B (T g)) := by
    unfold qNormSq qInner
    have h1 : ∀ x, qProj B (T u) x * qProj B (T u) x =
        qInd B x * c ^ 2 + 2 * c * (qInd B x * qProj B (T g) x) +
        qProj B (T g) x * qProj B (T g) x := by
      intro x
      simp only [qProj, hTu, qInd]
      split_ifs <;> ring
    simp_rw [h1, qAvg_add, qAvg_mul_const, qAvg_const_mul, qAvg_qInd]
  have hR_le : qNormSq (qProj B (T g)) ≤ lam ^ 2 * qNormSq u := by
    have hg_le : qNormSq g ≤ qNormSq u := by linarith [sq_nonneg c]
    calc qNormSq (qProj B (T g))
        ≤ qNormSq (T g) := qAvg_mono fun x => by
            simp only [qProj, qInd]; split_ifs <;> nlinarith [sq_nonneg (T g x)]
      _ ≤ lam ^ 2 * qNormSq g := hT.orth_contr g hg_avg
      _ ≤ lam ^ 2 * qNormSq u := mul_le_mul_of_nonneg_left hg_le (sq_nonneg lam)
  have hI_sq : qInner (qInd B) (qProj B (T g)) ^ 2 ≤ qDensity B * qNormSq (qProj B (T g)) := by
    rw [← qNormSq_qInd B]
    exact qInner_sq_le (qInd B) (qProj B (T g))
  set β := qDensity B with hβ_def
  set I := qInner (qInd B) (qProj B (T g))
  set R := qNormSq (qProj B (T g))
  set N := qNormSq u
  have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hB
  have hlam0 : 0 ≤ lam := hT.lam_nonneg
  have hN0 : 0 ≤ N := qNormSq_nonneg u
  have hR0 : 0 ≤ R := qNormSq_nonneg _
  change qNormSq (qProj B (T u)) ≤ (β₀ + lam) ^ 2 * N
  rw [hPB_sq]
  by_cases hβz : β = 0
  · have hI0 : I = 0 := by nlinarith [hI_sq]
    have hBempty : B = ∅ := by
      rw [hβ_def, qDensity] at hβz
      have hpos : (Fintype.card V : ℚ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := V)).ne'
      have hcard0 : (B.card : ℚ) = 0 := (div_eq_zero_iff.mp hβz).resolve_right hpos
      exact Finset.card_eq_zero.mp (by exact_mod_cast hcard0)
    have hRzero : R = 0 := by
      unfold R qNormSq qInner qAvg
      simp [qProj, qInd, hBempty]
    rw [hβz, hI0, hRzero]
    have h0 : (0 : ℚ) ≤ (β₀ + lam) ^ 2 * N := mul_nonneg (sq_nonneg _) hN0
    linarith
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβz)
    have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le hβ_pos hB
    by_cases hlamz : lam = 0
    · have hRzero : R = 0 := le_antisymm (by simpa [hlamz] using hR_le) hR0
      have hI0 : I = 0 := by nlinarith [hI_sq, hRzero]
      rw [hlamz, hRzero, hI0]
      have hca : c ^ 2 ≤ β₀ * N := hc_sq.trans (mul_le_mul_of_nonneg_right hA hN0)
      nlinarith
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamz)
      have hcross_mul : 2 * β₀ * lam * β * c * I ≤ β * (lam ^ 2 * β * c ^ 2 + β₀ ^ 2 * R) := by
        have hsq : 0 ≤ (lam * β * c - β₀ * I) ^ 2 := sq_nonneg _
        have hI_le : β₀ ^ 2 * I ^ 2 ≤ β₀ ^ 2 * (β * R) :=
          mul_le_mul_of_nonneg_left hI_sq (sq_nonneg β₀)
        nlinarith
      have hcross : 2 * β₀ * lam * c * I ≤ lam ^ 2 * β * c ^ 2 + β₀ ^ 2 * R := by
        have hmul : β * (2 * β₀ * lam * c * I) ≤ β * (lam ^ 2 * β * c ^ 2 + β₀ ^ 2 * R) := by
          linarith
        exact le_of_mul_le_mul_left hmul hβ_pos
      have h2cI : 2 * c * I ≤ (lam / β₀) * (β * c ^ 2) + (β₀ / lam) * R := by
        have hbl : 0 < β₀ * lam := mul_pos hβ₀_pos hlam_pos
        have hmul : (2 * c * I) * (β₀ * lam) ≤
            ((lam / β₀) * (β * c ^ 2) + (β₀ / lam) * R) * (β₀ * lam) := by
          have hlhs : (2 * c * I) * (β₀ * lam) = 2 * β₀ * lam * c * I := by ring
          have hrhs : ((lam / β₀) * (β * c ^ 2) + (β₀ / lam) * R) * (β₀ * lam) =
              lam ^ 2 * β * c ^ 2 + β₀ ^ 2 * R := by
            field_simp [hβ₀_pos.ne', hlam_pos.ne']
          rw [hlhs, hrhs]
          exact hcross
        exact le_of_mul_le_mul_right hmul hbl
      have hbc2 : β * c ^ 2 ≤ β₀ ^ 2 * N := by
        have h1 : c ^ 2 ≤ β₀ * N := hc_sq.trans (mul_le_mul_of_nonneg_right hA hN0)
        calc β * c ^ 2 ≤ β₀ * c ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg c)
          _ ≤ β₀ * (β₀ * N) := mul_le_mul_of_nonneg_left h1 hβ₀0
          _ = β₀ ^ 2 * N := by ring
      have ht1 : (1 + lam / β₀) * (β * c ^ 2) ≤ (1 + lam / β₀) * (β₀ ^ 2 * N) :=
        mul_le_mul_of_nonneg_left hbc2 (by positivity)
      have ht2 : (1 + β₀ / lam) * R ≤ (1 + β₀ / lam) * (lam ^ 2 * N) :=
        mul_le_mul_of_nonneg_left hR_le (by positivity)
      have hsum_rhs : (1 + lam / β₀) * (β₀ ^ 2 * N) + (1 + β₀ / lam) * (lam ^ 2 * N) =
          (β₀ + lam) ^ 2 * N := by
        field_simp [hβ₀_pos.ne', hlam_pos.ne']
        ring
      linarith

/-- Recursive constrained-walk probability vector `constrVec G A n` on a finite graph `G`:
`(constrVec G A n)(v₀)` is the exact rational probability that an `n`-step walk starting at `v₀`
visits `A i` at step `i` for every `i : Fin (n + 1)`. -/
def constrVec {V L : Type} [Fintype L] [DecidableEq V] (G : WalkGraph V L) :
    ∀ {n : ℕ}, (Fin (n + 1) → Finset V) → V → ℚ
  | 0, A => qInd (A 0)
  | _ + 1, A => qProj (A 0) (walkOp G (constrVec G (fun j => A j.succ)))

/-- `constrVec G A` equals the exact walk-hitting probability conditioned on the starting vertex. -/
theorem constrVec_eq_walk_avg {V L : Type} [Fintype L] [DecidableEq V] (G : WalkGraph V L) :
    ∀ {n : ℕ} (A : Fin (n + 1) → Finset V) (v₀ : V),
      constrVec G A v₀ =
        qAvg (fun e : Fin n → L =>
          if ∀ i : Fin (n + 1), walkVertex G v₀ e i ∈ A i then (1 : ℚ) else 0)
  | 0, A, v₀ => by
      have hcard : Fintype.card (Fin 0 → L) = 1 := by simp
      unfold constrVec qInd qAvg
      rw [hcard, Finset.univ_unique, Finset.sum_singleton]
      simp [walkVertex]
  | n + 1, A, v₀ => by
      let eqv : (Fin (n + 1) → L) ≃ L × (Fin n → L) :=
        { toFun := fun e => (e 0, Fin.tail e)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun e => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← qAvg_equiv eqv.symm, qAvg_prod]
      unfold constrVec qProj walkOp
      rw [← qAvg_const_mul]
      congr 1; funext e0
      rw [constrVec_eq_walk_avg G (fun j => A j.succ) (G.nbr v₀ e0), ← qAvg_const_mul]
      congr 1; funext etail
      have hiff : (∀ i : Fin (n + 2), walkVertex G v₀ (eqv.symm (e0, etail)) i ∈ A i) ↔
          (v₀ ∈ A 0 ∧ ∀ j : Fin (n + 1), walkVertex G (G.nbr v₀ e0) etail j ∈ A j.succ) := by
        constructor
        · intro h
          refine ⟨by simpa using h 0, fun j => ?_⟩
          have hj := h j.succ
          simpa [eqv] using hj
        · rintro ⟨h0, htail⟩ i
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j; simpa [eqv] using htail j
      by_cases hv : v₀ ∈ A 0 <;> by_cases ht : ∀ j : Fin (n + 1),
          walkVertex G (G.nbr v₀ e0) etail j ∈ A j.succ <;>
        simp [qInd, hiff, hv, ht]

/-- Unconditional probability that a uniform walk `(v₀, e)` stays in `A i` at every step `i`. -/
theorem qAvg_constrVec_eq_walk_prob {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    (G : WalkGraph V L) {n : ℕ} (A : Fin (n + 1) → Finset V) :
    qAvg (constrVec G A) =
      qAvg (fun p : V × (Fin n → L) =>
        if ∀ i : Fin (n + 1), walkVertex G p.1 p.2 i ∈ A i then (1 : ℚ) else 0) := by
  rw [qAvg_prod]
  congr 1; funext v₀
  exact constrVec_eq_walk_avg G A v₀

/-- Auxiliary induction tracking both support-bounded norm and gap-skipped norm along a Boolean
mask `b : Fin (n + 1) → Bool`. -/
theorem constrVec_mask_bound {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    [Nonempty V] [Nonempty L] {G : WalkGraph V L} {lam β₀ : ℚ}
    (hG : IsSpectralExpander G lam) (hlam1 : lam ≤ 1) (hβ₀ : 0 ≤ β₀) :
    ∀ {n : ℕ} (b : Fin (n + 1) → Bool) (A : Fin (n + 1) → Finset V),
      (∀ i, b i = true → qDensity (A i) ≤ β₀) →
      (∀ i, b i = false → A i = Finset.univ) →
      let k := (Finset.univ.filter fun i : Fin (n + 1) => b i = true).card
      (∀ x, 0 ≤ constrVec G A x) ∧
      qAvg (constrVec G A) ≤ (β₀ + lam) ^ k ∧
      (∀ (B : Finset V), qDensity B ≤ β₀ →
        ∃ (g : ℕ) (S : Finset V) (u : V → ℚ),
          qDensity S ≤ β₀ ∧
          (∀ x, u x = qProj S u x) ∧
          (∀ x, 0 ≤ u x) ∧
          (k = 0 → constrVec G A = fun _ => 1) ∧
          (1 ≤ k → constrVec G A = (walkOp G)^[g] u ∧
            qNormSq u ≤ β₀ * ((β₀ + lam) ^ 2) ^ (k - 1)))
  | 0, b, A, hden, huniv => by
      intro k
      have hT := walkOp_ratSpectralOp hG
      cases hb0 : b 0 with
      | false =>
          have hk : k = 0 := by
            dsimp only [k]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _; fin_cases i; simp [hb0]
          have hA0 : A 0 = Finset.univ := huniv 0 hb0
          have hcv : constrVec G A = fun _ => 1 := by
            funext x; simp [constrVec, qInd, hA0]
          refine ⟨fun _ => by rw [hcv]; norm_num, ?_, fun B hB => ?_⟩
          · rw [hk, hcv, qAvg_const, pow_zero]
          · refine ⟨0, B, fun _ => 0, hB, fun _ => by simp [qProj], fun _ => le_refl _,
              fun _ => hcv, fun h1 => by omega⟩
      | true =>
          have hk : k = 1 := by
            dsimp only [k]
            have heq : (Finset.univ.filter fun i : Fin 1 => b i = true) = {0} := by
              ext i; fin_cases i; simp [hb0]
            rw [heq, Finset.card_singleton]
          have hA0 : qDensity (A 0) ≤ β₀ := hden 0 hb0
          have hcv : constrVec G A = qInd (A 0) := rfl
          refine ⟨fun x => by simp [hcv, qInd]; split_ifs <;> norm_num, ?_, fun _ _ => ?_⟩
          · rw [hk, pow_one, hcv, qAvg_qInd]; linarith [hG.1]
          · refine ⟨0, A 0, qInd (A 0), hA0,
              fun x => by simp only [qProj, qInd]; split_ifs <;> norm_num,
              fun x => by simp only [qInd]; split_ifs <;> norm_num,
              fun h0 => by omega,
              fun _ => ⟨rfl, by rw [hk, Nat.sub_self, pow_zero, mul_one, qNormSq_qInd]; exact hA0⟩⟩
  | n + 1, b, A, hden, huniv => by
      intro k
      have hT := walkOp_ratSpectralOp hG
      let b' : Fin (n + 1) → Bool := fun j => b j.succ
      let A' : Fin (n + 1) → Finset V := fun j => A j.succ
      have ih := constrVec_mask_bound hG hlam1 hβ₀ b' A'
        (fun j hj => hden j.succ hj) (fun j hj => huniv j.succ hj)
      set k' := (Finset.univ.filter fun j : Fin (n + 1) => b' j = true).card
      have hk_split : k = (if b 0 = true then 1 else 0) + k' := by
        have hsum : k = ∑ i : Fin (n + 2), if b i = true then 1 else 0 := by
          dsimp only [k]; rw [Finset.sum_boole]; simp
        have hsum' : k' = ∑ j : Fin (n + 1), if b' j = true then 1 else 0 := by
          dsimp only [k']; rw [Finset.sum_boole]; simp
        rw [hsum, hsum', Fin.sum_univ_succ]
      have hcv_nonneg : ∀ x, 0 ≤ constrVec G A x := by
        intro x
        unfold constrVec qProj
        have hw := hT.map_nonneg (constrVec G A') ih.1 x
        have hi : 0 ≤ qInd (A 0) x := by unfold qInd; split_ifs <;> norm_num
        exact mul_nonneg hi hw
      obtain ⟨g, S, u, hS_den, hu_supp, hu_nn, hk0_eq, hk1_eq⟩ := ih.2.2 (∅) (by
        unfold qDensity; simp [hβ₀])
      cases hb0 : b 0 with
      | false =>
          have hk : k = k' := by simpa [hb0] using hk_split
          have hA0 : A 0 = Finset.univ := huniv 0 hb0
          have hcv_eq : constrVec G A = walkOp G (constrVec G A') := by
            funext x
            show qInd (A 0) x * walkOp G (constrVec G A') x = walkOp G (constrVec G A') x
            simp [qInd, hA0]
          refine ⟨hcv_nonneg, ?_, fun B hB => ?_⟩
          · rw [hk, hcv_eq, hT.preserves_avg]; exact ih.2.1
          · refine ⟨g + 1, S, u, hS_den, hu_supp, hu_nn, fun hk0 => ?_, fun hk1 => ?_⟩
            · rw [hk] at hk0
              rw [hcv_eq, hk0_eq hk0, hT.map_const]
            · rw [hk] at hk1
              obtain ⟨heq, hnorm⟩ := hk1_eq hk1
              refine ⟨?_, by rwa [hk]⟩
              rw [hcv_eq, heq, Function.iterate_succ_apply']
      | true =>
          have hk : k = k' + 1 := by rw [hk_split]; simp [hb0, add_comm]
          have hA0 : qDensity (A 0) ≤ β₀ := hden 0 hb0
          have hcv_supp : ∀ x, constrVec G A x = qProj (A 0) (constrVec G A) x := by
            intro x; unfold constrVec qProj qInd; split_ifs <;> ring
          have hnorm_bound : qNormSq (constrVec G A) ≤ β₀ * ((β₀ + lam) ^ 2) ^ k' := by
            by_cases hk'0 : k' = 0
            · rw [hk'0, pow_zero, mul_one]
              have heq1 : constrVec G A' = fun _ => 1 := hk0_eq hk'0
              have hcv1 : constrVec G A = qInd (A 0) := by
                funext x
                show qProj (A 0) (walkOp G (constrVec G A')) x = qInd (A 0) x
                rw [heq1, hT.map_const]
                unfold qProj; ring
              rw [hcv1, qNormSq_qInd]
              exact hA0
            · have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero hk'0
              obtain ⟨heq, hnorm⟩ := hk1_eq hk'1
              have hu_eq : qProj S u = u := (funext hu_supp).symm
              have hcv_step : constrVec G A = qProj (A 0) ((walkOp G)^[g + 1] u) := by
                rw [Function.iterate_succ_apply', ← heq]; rfl
              have hTg : RatSpectralOp V ((walkOp G)^[g + 1]) lam :=
                (hT.iterate (g + 1)).mono (by
                  calc lam ^ (g + 1) = lam ^ g * lam := pow_succ lam g
                    _ ≤ 1 * lam := mul_le_mul_of_nonneg_right (pow_le_one₀ hG.1 hlam1) hG.1
                    _ = lam := one_mul lam)
              have hcontr := proj_spectralOp_proj_norm_sq_le hTg S (A 0) hS_den hA0 u
              rw [hu_eq] at hcontr
              rw [hcv_step]
              calc qNormSq (qProj (A 0) ((walkOp G)^[g + 1] u))
                  ≤ (β₀ + lam) ^ 2 * qNormSq u := hcontr
                _ ≤ (β₀ + lam) ^ 2 * (β₀ * ((β₀ + lam) ^ 2) ^ (k' - 1)) :=
                    mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
                _ = β₀ * ((β₀ + lam) ^ 2) ^ ((k' - 1) + 1) := by rw [pow_succ]; ring
                _ = β₀ * ((β₀ + lam) ^ 2) ^ k' := by congr 2; omega
          have havg_bound : qAvg (constrVec G A) ≤ (β₀ + lam) ^ (k' + 1) := by
            have havg_eq : qAvg (constrVec G A) = qInner (qInd (A 0)) (constrVec G A) := by
              unfold qInner; congr 1; funext x
              rw [hcv_supp x]; unfold qProj qInd; split_ifs <;> ring
            have hsq : qAvg (constrVec G A) ^ 2 ≤ (β₀ * (β₀ + lam) ^ k') ^ 2 := by
              rw [havg_eq]
              calc qInner (qInd (A 0)) (constrVec G A) ^ 2
                  ≤ qNormSq (qInd (A 0)) * qNormSq (constrVec G A) := qInner_sq_le _ _
                _ = qDensity (A 0) * qNormSq (constrVec G A) := by rw [qNormSq_qInd]
                _ ≤ β₀ * (β₀ * ((β₀ + lam) ^ 2) ^ k') :=
                    mul_le_mul hA0 hnorm_bound (qNormSq_nonneg _) hβ₀
                _ = (β₀ * (β₀ + lam) ^ k') ^ 2 := by rw [← pow_mul, mul_comm 2 k', pow_mul]; ring
            have havg_nn : 0 ≤ qAvg (constrVec G A) := qAvg_nonneg hcv_nonneg
            have hrhs_nn : 0 ≤ β₀ * (β₀ + lam) ^ k' :=
              mul_nonneg hβ₀ (pow_nonneg (by linarith [hG.1]) _)
            have hle1 : qAvg (constrVec G A) ≤ β₀ * (β₀ + lam) ^ k' := by
              by_contra hlt
              push Not at hlt
              nlinarith
            calc qAvg (constrVec G A) ≤ β₀ * (β₀ + lam) ^ k' := hle1
              _ ≤ (β₀ + lam) * (β₀ + lam) ^ k' :=
                  mul_le_mul_of_nonneg_right (by linarith [hG.1]) (pow_nonneg (by linarith [hG.1]) _)
              _ = (β₀ + lam) ^ (k' + 1) := by rw [pow_succ']
          refine ⟨hcv_nonneg, by rw [hk]; exact havg_bound, fun _ _ => ?_⟩
          refine ⟨0, A 0, constrVec G A, hA0, hcv_supp, hcv_nonneg, fun h0 => by omega, fun _ => ?_⟩
          refine ⟨rfl, ?_⟩
          rw [hk, Nat.add_sub_cancel]
          exact hnorm_bound

/-- **Pure-`ℚ` Subset-Time Expander-Walk Hitting Bound (`expander_walk_subset_bound`):**
On any `lam`-spectral expander `G` (`0 ≤ lam ≤ 1`), for any subset `B` of density `≤ β₀` and any
set of step indices `S ⊆ Fin (n + 1)`, the exact rational probability that a uniform `n`-step walk
lands in `B` at every step `i ∈ S` is at most `(β₀ + lam) ^ |S|`. -/
theorem expander_walk_subset_bound {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    [Nonempty V] [Nonempty L] {G : WalkGraph V L} {lam β₀ : ℚ}
    (hG : IsSpectralExpander G lam) (hlam1 : lam ≤ 1) (hβ₀ : 0 ≤ β₀)
    {n : ℕ} (B : Finset V) (hB : qDensity B ≤ β₀) (S : Finset (Fin (n + 1))) :
    qAvg (fun p : V × (Fin n → L) =>
      if ∀ i ∈ S, walkVertex G p.1 p.2 i ∈ B then (1 : ℚ) else 0) ≤
      (β₀ + lam) ^ S.card := by
  let b : Fin (n + 1) → Bool := fun i => decide (i ∈ S)
  let A : Fin (n + 1) → Finset V := fun i => if b i then B else Finset.univ
  have hk : (Finset.univ.filter fun i : Fin (n + 1) => b i = true).card = S.card := by
    congr 1; ext i; simp [b]
  have hmain := (constrVec_mask_bound hG hlam1 hβ₀ b A
    (fun i hi => by simp [A, hi, hB]) (fun i hi => by simp [A, hi])).2.1
  rw [hk, qAvg_constrVec_eq_walk_prob] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 1; funext p
  have hiff : (∀ i ∈ S, walkVertex G p.1 p.2 i ∈ B) ↔
      (∀ i : Fin (n + 1), walkVertex G p.1 p.2 i ∈ A i) := by
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [A, b, hi]
      exact h i hi
    · intro h i hi
      simpa [A, b, hi] using h i
  simp [hiff]

/-- **Pure-`ℚ` Expander-Walk Majority-Vote Amplification (`expander_walk_majority_error`):**
On any `lam`-spectral expander `G` (`0 ≤ lam ≤ 1`), if `B ⊆ V` has density `≤ β₀` and
`β₀ + lam ≤ 1 / 8`, then the probability that at least `k` of the `2 * k` vertices of a
`(2 * k - 1)`-step walk (`k ≥ 1`) land in `B` is at most `(1 / 2) ^ k`. -/
theorem expander_walk_majority_error {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    [Nonempty V] [Nonempty L] {G : WalkGraph V L} {lam β₀ : ℚ}
    (hG : IsSpectralExpander G lam) (hlam1 : lam ≤ 1) (hβ₀ : 0 ≤ β₀)
    (hsum : β₀ + lam ≤ 1 / 8) {k : ℕ} (hk : 1 ≤ k) (B : Finset V) (hB : qDensity B ≤ β₀) :
    let n := 2 * k - 1
    qAvg (fun p : V × (Fin n → L) =>
      if k ≤ (Finset.univ.filter fun i : Fin (n + 1) => walkVertex G p.1 p.2 i ∈ B).card
      then (1 : ℚ) else 0) ≤ (1 / 2) ^ k := by
  intro n
  have hn : n + 1 = 2 * k := by omega
  let subsets := (Finset.univ : Finset (Fin (n + 1))).powersetCard k
  have hpt : ∀ p : V × (Fin n → L),
      (if k ≤ (Finset.univ.filter fun i : Fin (n + 1) => walkVertex G p.1 p.2 i ∈ B).card
        then (1 : ℚ) else 0) ≤
      ∑ S ∈ subsets, if ∀ i ∈ S, walkVertex G p.1 p.2 i ∈ B then (1 : ℚ) else 0 := by
    intro p
    split_ifs with hge
    · obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
      have hS_mem : S ∈ subsets :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
      have hall : ∀ i ∈ S, walkVertex G p.1 p.2 i ∈ B := fun i hi =>
        (Finset.mem_filter.mp (hS_sub hi)).2
      calc (1 : ℚ) = (if ∀ i ∈ S, walkVertex G p.1 p.2 i ∈ B then (1 : ℚ) else 0) := by
            split_ifs
            rfl
        _ ≤ ∑ T ∈ subsets, if ∀ i ∈ T, walkVertex G p.1 p.2 i ∈ B then (1 : ℚ) else 0 :=
            Finset.single_le_sum (f := fun T => if ∀ i ∈ T, walkVertex G p.1 p.2 i ∈ B then (1 : ℚ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hS_mem
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc qAvg (fun p : V × (Fin n → L) =>
          if k ≤ (Finset.univ.filter fun i : Fin (n + 1) => walkVertex G p.1 p.2 i ∈ B).card
          then (1 : ℚ) else 0)
      ≤ qAvg (fun p : V × (Fin n → L) =>
          ∑ S ∈ subsets, if ∀ i ∈ S, walkVertex G p.1 p.2 i ∈ B then (1 : ℚ) else 0) :=
        qAvg_mono hpt
    _ = ∑ S ∈ subsets, qAvg (fun p : V × (Fin n → L) =>
          if ∀ i ∈ S, walkVertex G p.1 p.2 i ∈ B then (1 : ℚ) else 0) :=
        qAvg_sum subsets _
    _ ≤ ∑ _S ∈ subsets, (β₀ + lam) ^ k := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        rw [← hcard]
        exact expander_walk_subset_bound hG hlam1 hβ₀ B hB S
    _ = (subsets.card : ℚ) * (β₀ + lam) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ (2 * k) : ℚ) * (1 / 8) ^ k := by
        have hcard_le : subsets.card ≤ 2 ^ (2 * k) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hn]
          exact Nat.choose_le_two_pow _ _
        have h1 : (subsets.card : ℚ) ≤ (2 ^ (2 * k) : ℚ) := by exact_mod_cast hcard_le
        have h2 : (β₀ + lam) ^ k ≤ (1 / 8 : ℚ) ^ k :=
          pow_le_pow_left₀ (by linarith [hG.1]) hsum k
        exact mul_le_mul h1 h2 (pow_nonneg (by linarith [hG.1]) k) (by positivity)
    _ = (1 / 2) ^ k := by
        rw [pow_mul]
        norm_num
        rw [← mul_pow]
        norm_num

/-! ### Explicit Pure-`ℚ` AGHP Cayley Spectral Expander on `Cube m` -/

section AGHPExpander

/-- Pure-`ℚ` sign `(-1)^z` for `z : ZMod 2`. -/
def qSign (z : ZMod 2) : ℚ := if z = 0 then 1 else -1

/-- `qSign` is multiplicative from `ZMod 2` addition. -/
theorem qSign_add (a b : ZMod 2) : qSign (a + b) = qSign a * qSign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [qSign]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h]
  simp

/-- `qSign z * qSign z = 1`. -/
theorem qSign_mul_self (z : ZMod 2) : qSign z * qSign z = 1 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp [qSign]

/-- Pure-`ℚ` Fourier character `χ_a(u) = (-1)^{⟨a, u⟩}` on `Cube m`. -/
def qChi {m : ℕ} (a u : Cube m) : ℚ := qSign (cubeDot a u)

/-- `qChi` is symmetric. -/
theorem qChi_comm {m : ℕ} (a u : Cube m) : qChi a u = qChi u a := by
  unfold qChi cubeDot
  congr 1; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `qChi a (u + v) = qChi a u * qChi a v`. -/
theorem qChi_add_right {m : ℕ} (a u v : Cube m) : qChi a (u + v) = qChi a u * qChi a v := by
  unfold qChi cubeDot
  have h : (∑ i : Fin m, a i * (u + v) i) = (∑ i : Fin m, a i * u i) + (∑ i : Fin m, a i * v i) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [h, qSign_add]

/-- `qChi` with zero left index is `1`. -/
theorem qChi_zero_left {m : ℕ} (u : Cube m) : qChi 0 u = 1 := by
  simp [qChi, cubeDot, qSign]

/-- `qChi` character sum vanishes for every nonzero `a : Cube m`. -/
theorem sum_qChi {m : ℕ} (a : Cube m) :
    ∑ u : Cube m, qChi a u = if a = 0 then (2 ^ m : ℚ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [qChi_zero_left, card_cube]
  · obtain ⟨i₀, hi₀⟩ := exists_coord_one_of_ne_zero ha
    let e : Cube m := fun i => if i = i₀ then 1 else 0
    have hdot : cubeDot a e = 1 := by
      unfold cubeDot e
      simp [hi₀]
    have hneg : ∀ u : Cube m, qChi a (u + e) = -qChi a u := by
      intro u
      rw [qChi_add_right]
      have hce : qChi a e = -1 := by unfold qChi; rw [hdot]; simp [qSign]
      rw [hce]; ring
    have hshift : ∑ u : Cube m, qChi a (u + e) = ∑ u : Cube m, qChi a u :=
      Equiv.sum_comp (Equiv.addRight e) (fun u => qChi a u)
    have hneg_sum : ∑ u : Cube m, qChi a (u + e) = -(∑ u : Cube m, qChi a u) := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

/-- Pure-`ℚ` Fourier coefficient `f̂(a) = 𝔼_u [f(u) χ_a(u)]`. -/
def qFhat {m : ℕ} (f : Cube m → ℚ) (a : Cube m) : ℚ :=
  qAvg (fun u => f u * qChi a u)

/-- Pure-`ℚ` Fourier inversion on `Cube m`. -/
theorem qFourier_inversion {m : ℕ} (f : Cube m → ℚ) (u : Cube m) :
    ∑ a : Cube m, qFhat f a * qChi a u = f u := by
  have h1 : ∀ a : Cube m, qFhat f a * qChi a u = qAvg (fun v => f v * qChi (v + u) a) := by
    intro a
    rw [qFhat, ← qAvg_mul_const]
    congr 1; funext v
    rw [mul_assoc, ← qChi_add_right, qChi_comm]
  simp_rw [h1]
  rw [← qAvg_sum]
  have h2 : ∀ v : Cube m, ∑ a : Cube m, f v * qChi (v + u) a =
      if v = u then f u * (2 ^ m : ℚ) else 0 := by
    intro v
    rw [← Finset.mul_sum, sum_qChi]
    have heq : v + u = 0 ↔ v = u := by
      constructor
      · intro h; funext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod2_eq_zero_or_one (v i) with h0 | h1 <;>
          rcases zmod2_eq_zero_or_one (u i) with hu0 | hu1 <;>
          simp_all
      · intro h; subst h; funext i
        simp only [Pi.add_apply, Pi.zero_apply]
        rcases zmod2_eq_zero_or_one (v i) with h0 | h1
        · simp [h0]
        · rw [h1]; decide
    by_cases hv : v = u
    · subst hv; simp [heq.mpr rfl]
    · have hne : v + u ≠ 0 := fun h => hv (heq.mp h)
      simp [hv, hne]
  simp_rw [h2]
  unfold qAvg
  rw [Finset.sum_ite_eq' Finset.univ u, card_cube]
  have hpos : (2 ^ m : ℚ) ≠ 0 := by positivity
  simp [hpos]

/-- Pure-`ℚ` Parseval identity: `‖f‖₂² = ∑_a f̂(a)²`. -/
theorem qParseval {m : ℕ} (f : Cube m → ℚ) :
    qNormSq f = ∑ a : Cube m, qFhat f a ^ 2 := by
  unfold qNormSq qInner
  have h : (fun u => f u * f u) = fun u => ∑ a : Cube m, qFhat f a * (f u * qChi a u) := by
    funext u
    conv_lhs => arg 2; rw [← qFourier_inversion f u]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h, qAvg_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [qAvg_const_mul, ← qFhat, sq]

/-- Pure-`ℚ` Cayley graph on `Cube m` generated by `gen : S → Cube m`. -/
def cayleyGraph {m : ℕ} {S : Type} (gen : S → Cube m) : WalkGraph (Cube m) S :=
  ⟨fun u e => u + gen e⟩

/-- Pure-`ℚ` character bias `𝔼_e [χ_a(gen e)]` of a generator family. -/
def qBias {m : ℕ} {S : Type} [Fintype S] (gen : S → Cube m) (a : Cube m) : ℚ :=
  qAvg (fun e => qChi a (gen e))

/-- Cayley walk operator is diagonal in the pure-`ℚ` Fourier basis. -/
theorem qFhat_walkOp_cayley {m : ℕ} {S : Type} [Fintype S] (gen : S → Cube m)
    (g : Cube m → ℚ) (a : Cube m) :
    qFhat (walkOp (cayleyGraph gen) g) a = qBias gen a * qFhat g a := by
  have hshift : ∀ x : Cube m, qAvg (fun u => g (u + x) * qChi a u) = qChi a x * qFhat g a := by
    intro x
    have hfun : (fun u => g (u + x) * qChi a u) =
        fun u => (fun v => qChi a x * (g v * qChi a v)) (Equiv.addRight x u) := by
      funext u
      simp only [Equiv.coe_addRight]
      rw [qChi_add_right]
      have hsq : qChi a x * qChi a x = 1 := qSign_mul_self _
      calc g (u + x) * qChi a u = g (u + x) * qChi a u * (qChi a x * qChi a x) := by rw [hsq, mul_one]
        _ = qChi a x * (g (u + x) * (qChi a u * qChi a x)) := by ring
    rw [hfun, qAvg_equiv (Equiv.addRight x) (fun v => qChi a x * (g v * qChi a v)), qAvg_const_mul]
    rfl
  unfold qFhat walkOp qBias
  have e1 : (fun u => qAvg (fun e => g ((cayleyGraph gen).nbr u e)) * qChi a u) =
      fun u => qAvg (fun e => g (u + gen e) * qChi a u) := by
    funext u; rw [← qAvg_mul_const]; rfl
  rw [e1, qAvg_comm]
  simp_rw [hshift]
  rw [qAvg_mul_const]
  rfl

/-- Every Cayley graph on `Cube m` with `|bias a| ≤ lam` (`a ≠ 0`) is a pure-`ℚ` `lam`-spectral
expander (`cayleyGraph_isSpectralExpander`). -/
theorem cayleyGraph_isSpectralExpander {m : ℕ} {S : Type} [Fintype S] [Nonempty S]
    (gen : S → Cube m) {lam : ℚ} (hlam : 0 ≤ lam) (hb : ∀ a, a ≠ 0 → |qBias gen a| ≤ lam) :
    IsSpectralExpander (cayleyGraph gen) lam := by
  refine ⟨hlam, fun f => ?_, fun g hg => ?_⟩
  · unfold walkOp cayleyGraph
    rw [qAvg_comm]
    have h : ∀ e : S, qAvg (fun u => f (u + gen e)) = qAvg f :=
      fun e => qAvg_equiv (Equiv.addRight (gen e)) f
    simp_rw [h]
    exact qAvg_const _
  · have hg0 : qFhat g 0 = 0 := by
      unfold qFhat
      simp only [qChi_zero_left, mul_one]
      exact hg
    rw [qParseval, qParseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [qFhat_walkOp_cayley]
    by_cases ha : a = 0
    · subst ha
      rw [hg0]
      simp
    · have hsq : qBias gen a ^ 2 ≤ lam ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb a ha) 2
      calc (qBias gen a * qFhat g a) ^ 2 = qBias gen a ^ 2 * qFhat g a ^ 2 := by ring
        _ ≤ lam ^ 2 * qFhat g a ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- The finite field `𝔽_{2^ℓ}` realized as Mathlib's `GaloisField 2 ℓ`. -/
abbrev GF2 (ℓ : ℕ) : Type := GaloisField 2 ℓ

-- Chosen `Fintype` instance on `GF2 ℓ`.
noncomputable instance instFintypeGF2 (ℓ : ℕ) : Fintype (GF2 ℓ) := Fintype.ofFinite _

-- Chosen `DecidableEq` instance on `GF2 ℓ`.
noncomputable instance instDecEqGF2 (ℓ : ℕ) : DecidableEq (GF2 ℓ) := Classical.decEq _

/-- Exact cardinality `|GF2 ℓ| = 2 ^ ℓ` for `ℓ ≠ 0`. -/
theorem card_gf2 {ℓ : ℕ} (hℓ : ℓ ≠ 0) : Fintype.card (GF2 ℓ) = 2 ^ ℓ := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 ℓ hℓ

/-- Existence of a nonzero `𝔽₂`-linear functional on `GF2 ℓ`. -/
theorem exists_gf2Functional_ne_zero (ℓ : ℕ) : ∃ φ : GF2 ℓ →ₗ[ZMod 2] ZMod 2, φ ≠ 0 := by
  obtain ⟨f, hf⟩ :=
    Module.Projective.exists_dual_ne_zero (ZMod 2) (one_ne_zero : (1 : GF2 ℓ) ≠ 0)
  exact ⟨f, fun h => hf (by rw [h]; rfl)⟩

/-- Chosen nonzero `𝔽₂`-linear functional on `GF2 ℓ`. -/
noncomputable def gf2Functional (ℓ : ℕ) : GF2 ℓ →ₗ[ZMod 2] ZMod 2 :=
  Classical.choose (exists_gf2Functional_ne_zero ℓ)

/-- `gf2Functional ℓ` is nonzero. -/
theorem gf2Functional_ne_zero (ℓ : ℕ) : gf2Functional ℓ ≠ 0 :=
  Classical.choose_spec (exists_gf2Functional_ne_zero ℓ)

/-- Explicit Alon–Goldreich–Håstad–Peralta small-bias generator over `GF2 ℓ`:
`(x, y) ↦ (φ (x ^ i * y))_{i < m}`. -/
noncomputable def aghpGen (m ℓ : ℕ) (p : GF2 ℓ × GF2 ℓ) : Cube m :=
  fun i => gf2Functional ℓ (p.1 ^ (i : ℕ) * p.2)

/-- Explicit AGHP Cayley spectral expander on `Cube m` with `2 ^ (2 * ℓ)` edge labels. -/
noncomputable def aghpExpander (m ℓ : ℕ) : WalkGraph (Cube m) (GF2 ℓ × GF2 ℓ) :=
  cayleyGraph (aghpGen m ℓ)

/-- **Pure-`ℚ` AGHP Spectral Expander Theorem (`aghpExpander_isSpectralExpander`):**
For every `m` and `ℓ ≠ 0`, `aghpExpander m ℓ` is a pure-`ℚ` spectral expander with
`lam = ((m - 1 : ℕ) : ℚ) / (2 ^ ℓ : ℚ)` and `2 ^ (2 * ℓ)` edge labels. -/
theorem aghpExpander_isSpectralExpander (m ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    IsSpectralExpander (aghpExpander m ℓ) (((m - 1 : ℕ) : ℚ) / (2 ^ ℓ : ℚ)) := by
  let φ := gf2Functional ℓ
  have hφ : φ ≠ 0 := gf2Functional_ne_zero ℓ
  have hcardF : Fintype.card (GF2 ℓ) = 2 ^ ℓ := card_gf2 hℓ
  have havg_y : ∀ c : GF2 ℓ, qAvg (fun y : GF2 ℓ => qSign (φ (c * y))) = if c = 0 then 1 else 0 := by
    intro c
    split_ifs with hc
    · subst hc
      simp only [zero_mul, map_zero]
      exact qAvg_const 1
    · obtain ⟨y0, hy0⟩ : ∃ y0 : GF2 ℓ, φ y0 ≠ 0 := by
        by_contra h; push Not at h
        exact hφ (LinearMap.ext fun y => by simpa using h y)
      have hy1 : φ y0 = 1 := (zmod2_eq_zero_or_one (φ y0)).resolve_left hy0
      have hshift : qAvg (fun y : GF2 ℓ => qSign (φ (c * (y + c⁻¹ * y0)))) =
          qAvg (fun y : GF2 ℓ => qSign (φ (c * y))) :=
        qAvg_equiv (Equiv.addRight (c⁻¹ * y0)) (fun y => qSign (φ (c * y)))
      have hneg : (fun y : GF2 ℓ => qSign (φ (c * (y + c⁻¹ * y0)))) =
          fun y : GF2 ℓ => (-1 : ℚ) * qSign (φ (c * y)) := by
        funext y
        have hmul : c * (y + c⁻¹ * y0) = c * y + y0 := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        rw [hmul, map_add, hy1, qSign_add]
        have h1 : qSign (1 : ZMod 2) = -1 := by simp [qSign]
        rw [h1]; ring
      rw [hneg, qAvg_const_mul] at hshift
      linarith
  refine cayleyGraph_isSpectralExpander (aghpGen m ℓ) (by positivity) fun a ha => ?_
  let Pa : Polynomial (GF2 ℓ) :=
    ∑ i : Fin m, Polynomial.C (algebraMap (ZMod 2) (GF2 ℓ) (a i)) * Polynomial.X ^ (i : ℕ)
  have hPa_eval : ∀ x : GF2 ℓ, Pa.eval x = ∑ i : Fin m, a i • x ^ (i : ℕ) := by
    intro x
    simp only [Pa, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Algebra.smul_def]
  have hPa_ne : Pa ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := exists_coord_one_of_ne_zero ha
    intro h0
    have hc := congrArg (fun p : Polynomial (GF2 ℓ) => p.coeff i₀.val) h0
    simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i₀] at hc
    · simp [hi₀] at hc
    · intro j _ hji
      have hne : i₀.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  have hPa_deg : Pa.natDegree ≤ m - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
    simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : d ≠ i.val := by omega
    simp [hne]
  have hdot : ∀ p : GF2 ℓ × GF2 ℓ, cubeDot a (aghpGen m ℓ p) = φ (Pa.eval p.1 * p.2) := by
    intro ⟨x, y⟩
    rw [hPa_eval x]
    unfold cubeDot aghpGen
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
    rfl
  have hbias_eq : qBias (aghpGen m ℓ) a =
      ((Finset.univ.filter fun x : GF2 ℓ => Pa.eval x = 0).card : ℚ) / (Fintype.card (GF2 ℓ) : ℚ) := by
    unfold qBias qChi
    simp_rw [hdot]
    rw [qAvg_prod]
    simp_rw [havg_y]
    unfold qAvg
    rw [Finset.sum_boole]
  rw [hbias_eq, abs_of_nonneg (by positivity), hcardF, Nat.cast_pow, Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℚ) ≤ (2 ^ ℓ : ℚ))
  have hroots : (Finset.univ.filter fun x : GF2 ℓ => Pa.eval x = 0).card ≤ m - 1 := by
    calc (Finset.univ.filter fun x : GF2 ℓ => Pa.eval x = 0).card
        ≤ Pa.roots.toFinset.card := by
          refine Finset.card_le_card fun x hx => ?_
          have hev : Pa.eval x = 0 := (Finset.mem_filter.mp hx).2
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPa_ne).mpr hev)
      _ ≤ Multiset.card Pa.roots := Multiset.toFinset_card_le _
      _ ≤ Pa.natDegree := Polynomial.card_roots' Pa
      _ ≤ m - 1 := hPa_deg
  exact_mod_cast hroots

/-- Choosing `ℓ = Nat.log 2 m + 5` gives spectral gap `lam ≤ 1 / 16` on `aghpExpander m ℓ`. -/
theorem aghpExpander_lam_le_sixteenth (m : ℕ) :
    IsSpectralExpander (aghpExpander m (Nat.log 2 m + 5)) (1 / 16) := by
  let ℓ := Nat.log 2 m + 5
  have hspec := aghpExpander_isSpectralExpander m ℓ (by omega)
  refine ⟨by norm_num, hspec.2.1, fun g hg => (hspec.2.2 g hg).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (qNormSq_nonneg g)
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hle : 16 * (m - 1) ≤ 2 ^ ℓ := by
    have hpow : 2 ^ ℓ = 16 * 2 ^ (Nat.log 2 m + 1) := by
      dsimp only [ℓ]
      rw [show Nat.log 2 m + 5 = (Nat.log 2 m + 1) + 4 by omega, pow_add]
      ring
    omega
  have hq : (16 : ℚ) * ((m - 1 : ℕ) : ℚ) ≤ (2 ^ ℓ : ℚ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **Explicit Constructive Expander-Walk Amplification (`gz97_explicit_expander_amplification`):**
For any `m`, any `k ≥ 1`, and any bad set `B ⊆ Cube m` of density `≤ 1 / 16`, a `(2 * k - 1)`-step
walk on `aghpExpander m (Nat.log 2 m + 5)` uses `m + 2 * (2 * k - 1) * (Nat.log 2 m + 5)` random
bits and errs in majority vote with probability at most `(1 / 2) ^ k`. -/
theorem gz97_explicit_expander_amplification (m k : ℕ) (hk : 1 ≤ k) (B : Finset (Cube m))
    (hB : qDensity B ≤ 1 / 16) :
    let ℓ := Nat.log 2 m + 5
    let n := 2 * k - 1
    qAvg (fun p : Cube m × (Fin n → GF2 ℓ × GF2 ℓ) =>
      if k ≤ (Finset.univ.filter fun i : Fin (n + 1) =>
          walkVertex (aghpExpander m ℓ) p.1 p.2 i ∈ B).card
      then (1 : ℚ) else 0) ≤ (1 / 2) ^ k :=
  expander_walk_majority_error (aghpExpander_lam_le_sixteenth m) (by norm_num)
    (by norm_num) (by norm_num) hk B hB

end AGHPExpander

end PureRatExpanderWalks

/-! ## Section 4: Key Lemma 1 — Sub-Exponential Bad-Set Compression (`|Bad| < 2 ^ (m' / 2) / 4`) -/

section SubExpBadSetCompression

/-- Pure-`ℕ` key exponential inequality: `2 * 8 ^ 6 < 9 ^ 6` (`524288 < 531441`). -/
theorem two_mul_eight_pow_six_lt_nine_pow_six : 2 * 8 ^ 6 < 9 ^ 6 := by decide

/-- Pure-`ℚ` exponential-moment majority bound for `2 * s` independent uniform samples from `Fin N`:
if `B ⊆ Fin N` has `3 * |B| ≤ N`, then the fraction of `2 * s`-tuples in `(Fin (2 * s) → Fin N)`
with at least `s` hits in `B` is at most `(8 / 9) ^ s`. -/
theorem ind_samples_majority_bound {N : ℕ} (hN : 0 < N) (s : ℕ) (B : Finset (Fin N))
    (hB : 3 * B.card ≤ N) :
    ((Finset.univ.filter fun v : Fin (2 * s) → Fin N =>
        s ≤ (Finset.univ.filter fun j : Fin (2 * s) => v j ∈ B).card).card : ℚ) /
      ((N ^ (2 * s) : ℕ) : ℚ) ≤ (8 / 9 : ℚ) ^ s := by
  let w : (Fin (2 * s) → Fin N) → ℚ := fun v => ∏ j : Fin (2 * s), if v j ∈ B then 2 else 1
  have hw_eq : ∀ v, w v = (2 : ℚ) ^ (Finset.univ.filter fun j : Fin (2 * s) => v j ∈ B).card := by
    intro v
    unfold w
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hsum_w : ∑ v : Fin (2 * s) → Fin N, w v = ((N + B.card : ℚ)) ^ (2 * s) := by
    unfold w
    have hprod_sum := Fintype.prod_sum (fun (_ : Fin (2 * s)) (x : Fin N) => if x ∈ B then (2 : ℚ) else 1)
    rw [← hprod_sum]
    have hfactor : ∀ _j : Fin (2 * s), ∑ x : Fin N, (if x ∈ B then (2 : ℚ) else 1) =
        (N : ℚ) + (B.card : ℚ) := by
      intro _
      have hsplit : ∀ x : Fin N, (if x ∈ B then (2 : ℚ) else 1) =
          1 + (if x ∈ B then (1 : ℚ) else 0) := by
        intro x; split_ifs <;> norm_num
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.prod_congr rfl (fun j _ => hfactor j), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  let bad := Finset.univ.filter fun v : Fin (2 * s) → Fin N =>
    s ≤ (Finset.univ.filter fun j : Fin (2 * s) => v j ∈ B).card
  have hmarkov : (bad.card : ℚ) * (2 : ℚ) ^ s ≤ ((N + B.card : ℚ)) ^ (2 * s) := by
    rw [← hsum_w]
    calc (bad.card : ℚ) * (2 : ℚ) ^ s
        = ∑ _v ∈ bad, (2 : ℚ) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ bad, w v := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [hw_eq v]
          have hge := (Finset.mem_filter.mp hv).2
          exact pow_le_pow_right₀ (by norm_num) hge
      _ ≤ ∑ v : Fin (2 * s) → Fin N, w v :=
          Finset.sum_le_univ_sum_of_nonneg fun v => by rw [hw_eq v]; positivity
  have hB_q : (N : ℚ) + (B.card : ℚ) ≤ (4 / 3 : ℚ) * (N : ℚ) := by
    have hq : (3 : ℚ) * (B.card : ℚ) ≤ (N : ℚ) := by exact_mod_cast hB
    linarith
  have hpow_le : ((N : ℚ) + (B.card : ℚ)) ^ (2 * s) ≤ ((4 / 3 : ℚ) * (N : ℚ)) ^ (2 * s) :=
    pow_le_pow_left₀ (by positivity) hB_q (2 * s)
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hNpow_pos : (0 : ℚ) < ((N ^ (2 * s) : ℕ) : ℚ) := by positivity
  rw [div_le_iff₀ hNpow_pos]
  have hstep : (bad.card : ℚ) * (2 : ℚ) ^ s ≤ (16 / 9 : ℚ) ^ s * ((N ^ (2 * s) : ℕ) : ℚ) := by
    refine hmarkov.trans (hpow_le.trans ?_)
    rw [mul_pow, pow_mul, Nat.cast_pow]
    norm_num
  have h2s_pos : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
  have hmul : (bad.card : ℚ) * (2 : ℚ) ^ s ≤
      ((8 / 9 : ℚ) ^ s * ((N ^ (2 * s) : ℕ) : ℚ)) * (2 : ℚ) ^ s := by
    calc (bad.card : ℚ) * (2 : ℚ) ^ s
        ≤ (16 / 9 : ℚ) ^ s * ((N ^ (2 * s) : ℕ) : ℚ) := hstep
      _ = ((8 / 9 : ℚ) ^ s * ((N ^ (2 * s) : ℕ) : ℚ)) * (2 : ℚ) ^ s := by
          rw [mul_right_comm, ← mul_pow]
          norm_num
  exact le_of_mul_le_mul_right hmul h2s_pos

/-- Abstract probabilistic-method sampler existence lemma with parametric `M N s K : ℕ`:
avoids unfolding concrete exponents inside `Fintype.piFinset`. -/
theorem exists_sampler_of_counting_bound {M N s K : ℕ}
    (hN : 0 < N) (hKM : K ≤ M)
    (hbound : ((2 ^ N * M ^ K : ℕ) : ℚ) * ((8 / 9 : ℚ) ^ s) ^ K < 1) :
    ∃ S : Fin M → Fin (2 * s) → Fin N,
      ∀ B : Finset (Fin N), 3 * B.card ≤ N →
        (Finset.univ.filter fun r : Fin M =>
          s ≤ (Finset.univ.filter fun j : Fin (2 * s) => S r j ∈ B).card).card < K := by
  let Sampler := Fin M → Fin (2 * s) → Fin N
  have hcard_S : Fintype.card Sampler = (N ^ (2 * s)) ^ M := by
    simp only [Sampler, Fintype.card_fun, Fintype.card_fin]
  have hcard_S_pos : 0 < Fintype.card Sampler := by
    rw [hcard_S]; exact Nat.pow_pos (Nat.pow_pos hN)
  let FailB (B : Finset (Fin N)) (T : Finset (Fin M)) : Finset Sampler :=
    Finset.univ.filter fun S : Sampler =>
      ∀ r ∈ T, s ≤ (Finset.univ.filter fun j : Fin (2 * s) => S r j ∈ B).card
  have hfail_card : ∀ (B : Finset (Fin N)) (hB : 3 * B.card ≤ N) (T : Finset (Fin M)),
      T.card = K →
      ((FailB B T).card : ℚ) / (Fintype.card Sampler : ℚ) ≤ ((8 / 9 : ℚ) ^ s) ^ K := by
    intro B hB T hT_card
    let BadRow : Finset (Fin (2 * s) → Fin N) :=
      Finset.univ.filter fun v : Fin (2 * s) → Fin N =>
        s ≤ (Finset.univ.filter fun j : Fin (2 * s) => v j ∈ B).card
    have hcard_eq : (FailB B T).card = BadRow.card ^ K * (N ^ (2 * s)) ^ (M - K) := by
      have heq : FailB B T =
          Fintype.piFinset fun r : Fin M => if r ∈ T then BadRow else Finset.univ := by
        ext S
        rw [Fintype.mem_piFinset]
        simp only [FailB, Finset.mem_filter, Finset.mem_univ, true_and, BadRow]
        constructor
        · intro h r
          split_ifs with hr
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h r hr⟩
          · exact Finset.mem_univ _
        · intro h r hr
          have h1 := h r
          simp only [hr, ↓reduceIte] at h1
          exact (Finset.mem_filter.mp h1).2
      rw [heq, Fintype.card_piFinset]
      have hprod_split : (∏ r : Fin M, (if r ∈ T then BadRow else Finset.univ).card) =
          (∏ r ∈ T, BadRow.card) *
          (∏ r ∈ Finset.univ \ T, (Finset.univ : Finset (Fin (2 * s) → Fin N)).card) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ T)]
        congr 1
        · have h1 : Finset.univ.filter (fun r : Fin M => r ∈ T) = T := by ext r; simp
          rw [h1]
          refine Finset.prod_congr rfl fun r hr => by simp [hr]
        · have h2 : Finset.univ.filter (fun r : Fin M => r ∉ T) = Finset.univ \ T := by
            ext r; simp
          rw [h2]
          refine Finset.prod_congr rfl fun r hr => by
            have hnot : r ∉ T := (Finset.mem_sdiff.mp hr).2
            simp [hnot]
      rw [hprod_split, Finset.prod_const, Finset.prod_const, hT_card,
        Finset.card_sdiff, Finset.inter_univ, hT_card]
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [hcard_eq, hcard_S]
    have hM_split : (N ^ (2 * s)) ^ M = (N ^ (2 * s)) ^ K * (N ^ (2 * s)) ^ (M - K) := by
      rw [← pow_add, Nat.add_sub_of_le hKM]
    rw [hM_split]
    have hcancel : (((BadRow.card ^ K * (N ^ (2 * s)) ^ (M - K) : ℕ) : ℚ)) /
        ((((N ^ (2 * s)) ^ K * (N ^ (2 * s)) ^ (M - K) : ℕ) : ℚ)) =
        ((BadRow.card : ℚ) / ((N ^ (2 * s) : ℕ) : ℚ)) ^ K := by
      push_cast
      rw [div_pow]
      have hne : (((N ^ (2 * s) : ℕ) : ℚ) ^ (M - K)) ≠ 0 := by positivity
      field_simp [hne]
    rw [hcancel]
    exact pow_le_pow_left₀ (by positivity) (ind_samples_majority_bound hN s B hB) K
  let GoodBs : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun B : Finset (Fin N) => 3 * B.card ≤ N
  let KSubsets : Finset (Finset (Fin M)) :=
    (Finset.univ : Finset (Fin M)).powersetCard K
  let BadSamplers : Finset Sampler :=
    (GoodBs ×ˢ KSubsets).biUnion fun p => FailB p.1 p.2
  have hbad_lt : (BadSamplers.card : ℚ) < (Fintype.card Sampler : ℚ) := by
    have hS_pos_q : (0 : ℚ) < (Fintype.card Sampler : ℚ) := by exact_mod_cast hcard_S_pos
    rw [← div_lt_one hS_pos_q]
    calc (BadSamplers.card : ℚ) / (Fintype.card Sampler : ℚ)
        ≤ (∑ p ∈ GoodBs ×ˢ KSubsets, ((FailB p.1 p.2).card : ℚ)) / (Fintype.card Sampler : ℚ) := by
          refine div_le_div_of_nonneg_right ?_ hS_pos_q.le
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ p ∈ GoodBs ×ˢ KSubsets, ((FailB p.1 p.2).card : ℚ) / (Fintype.card Sampler : ℚ) := by
          rw [Finset.sum_div]
      _ ≤ ∑ _p ∈ GoodBs ×ˢ KSubsets, ((8 / 9 : ℚ) ^ s) ^ K := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_product.mp hp with ⟨hB, hT⟩
          exact hfail_card p.1 (Finset.mem_filter.mp hB).2 p.2 (Finset.mem_powersetCard.mp hT).2
      _ = ((GoodBs.card * KSubsets.card : ℕ) : ℚ) * ((8 / 9 : ℚ) ^ s) ^ K := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
      _ ≤ ((2 ^ N * M ^ K : ℕ) : ℚ) * ((8 / 9 : ℚ) ^ s) ^ K := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hB_card : GoodBs.card ≤ 2 ^ N := by
            calc GoodBs.card ≤ (Finset.univ : Finset (Finset (Fin N))).card :=
                  Finset.card_filter_le _ _
              _ = 2 ^ N := by simp [Fintype.card_finset]
          have hT_card : KSubsets.card ≤ M ^ K := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            have hchoose : ∀ k : ℕ, M.choose k ≤ M ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                  have hrec := Nat.choose_succ_right_eq M k
                  have h1 : M.choose (k + 1) ≤ M.choose (k + 1) * (k + 1) :=
                    Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
                  have h2 : M.choose k * (M - k) ≤ M ^ k * M :=
                    Nat.mul_le_mul ih (Nat.sub_le M k)
                  rw [pow_succ]
                  exact h1.trans (hrec.le.trans h2)
            exact hchoose K
          exact_mod_cast Nat.mul_le_mul hB_card hT_card
      _ < 1 := hbound
  have hcard_lt_nat : BadSamplers.card < Fintype.card Sampler := by exact_mod_cast hbad_lt
  have hne : (Finset.univ \ BadSamplers).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Sampler) ⊆ BadSamplers :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨S, hS⟩ := hne
  have hS_not : S ∉ BadSamplers := (Finset.mem_sdiff.mp hS).2
  refine ⟨S, fun B hB => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge
  apply hS_not
  refine Finset.mem_biUnion.mpr ⟨(B, T), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, fun r hr => ?_⟩
    exact (Finset.mem_filter.mp (hT_sub hr)).2

/-- **Sub-Exponential Bad-Set Compression Sampler Existence (`gz97_subexp_sampler_exists`):**
For every coin length `m` and extra margin `b`, setting `m' = 2 * m + 2 * b + 16`,
`s = 6 * (m' + 2)`, and `t = 2 * s = 12 * (m' + 2)`, there exists a `t`-sample averaging sampler
`S : Fin (2 ^ m') → Fin t → Fin (2 ^ m)` such that for EVERY subset `B ⊆ Fin (2 ^ m)` with
`3 * |B| ≤ 2 ^ m`, the bad-seed count is strictly less than `2 ^ (m + 6)`. -/
theorem gz97_subexp_sampler_exists (m b : ℕ) :
    let m' := 2 * m + 2 * b + 16
    let s := 6 * (m' + 2)
    let t := 2 * s
    ∃ S : Fin (2 ^ m') → Fin t → Fin (2 ^ m),
      ∀ B : Finset (Fin (2 ^ m)), 3 * B.card ≤ 2 ^ m →
        (Finset.univ.filter fun r : Fin (2 ^ m') =>
          s ≤ (Finset.univ.filter fun j : Fin t => S r j ∈ B).card).card < 2 ^ (m + 6) := by
  intro m' s t
  refine exists_sampler_of_counting_bound (M := 2 ^ m') (N := 2 ^ m) (s := s) (K := 2 ^ (m + 6))
    (by positivity) (Nat.pow_le_pow_right (by decide) (by omega)) ?_
  have hN_le_K : 2 ^ m ≤ 2 ^ (m + 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have hprod_le : 2 ^ (2 ^ m) * (2 ^ m') ^ (2 ^ (m + 6)) ≤ (2 ^ (m' + 1)) ^ (2 ^ (m + 6)) := by
    calc 2 ^ (2 ^ m) * (2 ^ m') ^ (2 ^ (m + 6))
        ≤ 2 ^ (2 ^ (m + 6)) * (2 ^ m') ^ (2 ^ (m + 6)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hN_le_K)
      _ = (2 * 2 ^ m') ^ (2 ^ (m + 6)) := by rw [mul_pow]
      _ = (2 ^ (m' + 1)) ^ (2 ^ (m + 6)) := by rw [← pow_succ']
  have hbase_lt : (2 ^ (m' + 1) : ℚ) * (8 / 9 : ℚ) ^ s < 1 := by
    have h89 : (8 / 9 : ℚ) ^ 6 < 1 / 2 := by norm_num
    have hpow_lt : ((8 / 9 : ℚ) ^ 6) ^ (m' + 2) < (1 / 2 : ℚ) ^ (m' + 2) :=
      pow_lt_pow_left₀ h89 (by positivity) (by omega)
    have hs_eq : (8 / 9 : ℚ) ^ s = ((8 / 9 : ℚ) ^ 6) ^ (m' + 2) := by
      dsimp only [s]; rw [pow_mul]
    rw [hs_eq]
    have h2_pos : (0 : ℚ) < (2 ^ (m' + 1) : ℚ) := by positivity
    calc (2 ^ (m' + 1) : ℚ) * ((8 / 9 : ℚ) ^ 6) ^ (m' + 2)
        < (2 ^ (m' + 1) : ℚ) * (1 / 2 : ℚ) ^ (m' + 2) :=
          mul_lt_mul_of_pos_left hpow_lt h2_pos
      _ = 1 / 2 := by
          rw [one_div_pow, show m' + 2 = (m' + 1) + 1 by omega, pow_succ]
          have hne : (2 ^ (m' + 1) : ℚ) ≠ 0 := by positivity
          field_simp [hne]
          ring
      _ < 1 := by norm_num
  have hprod_q : ((2 ^ (2 ^ m) * (2 ^ m') ^ (2 ^ (m + 6)) : ℕ) : ℚ) ≤
      ((2 ^ (m' + 1) : ℚ)) ^ (2 ^ (m + 6)) := by
    exact_mod_cast hprod_le
  have hK_pos : 0 < 2 ^ (m + 6) := by positivity
  calc ((2 ^ (2 ^ m) * (2 ^ m') ^ (2 ^ (m + 6)) : ℕ) : ℚ) * ((8 / 9 : ℚ) ^ s) ^ (2 ^ (m + 6))
      ≤ ((2 ^ (m' + 1) : ℚ)) ^ (2 ^ (m + 6)) * ((8 / 9 : ℚ) ^ s) ^ (2 ^ (m + 6)) :=
        mul_le_mul_of_nonneg_right hprod_q (by positivity)
    _ = ((2 ^ (m' + 1) : ℚ) * (8 / 9 : ℚ) ^ s) ^ (2 ^ (m + 6)) := by rw [← mul_pow]
    _ < 1 ^ (2 ^ (m + 6)) := pow_lt_pow_left₀ hbase_lt (by positivity) hK_pos.ne'
    _ = 1 := one_pow _

/-- Chosen sub-exponential averaging sampler from `gz97_subexp_sampler_exists`. -/
noncomputable def subexpSampler (m b : ℕ) :
    Fin (2 ^ (2 * m + 2 * b + 16)) →
      Fin (2 * (6 * (2 * m + 2 * b + 16 + 2))) → Fin (2 ^ m) :=
  Classical.choose (gz97_subexp_sampler_exists m b)

/-- Specification of `subexpSampler m b`: every set `B` of density `≤ 1 / 3` has fewer than
`2 ^ (m + 6)` majority-bad seeds. -/
theorem subexpSampler_spec (m b : ℕ) (B : Finset (Fin (2 ^ m))) (hB : 3 * B.card ≤ 2 ^ m) :
    (Finset.univ.filter fun r : Fin (2 ^ (2 * m + 2 * b + 16)) =>
      6 * (2 * m + 2 * b + 16 + 2) ≤
        (Finset.univ.filter fun j : Fin (2 * (6 * (2 * m + 2 * b + 16 + 2))) =>
          subexpSampler m b r j ∈ B).card).card < 2 ^ (m + 6) :=
  Classical.choose_spec (gz97_subexp_sampler_exists m b) B hB

/-- Majority-vote aggregation of a Boolean predicate `P : Fin (2 ^ m) → Bool` along a sampler
`S : Fin (2 ^ m') → Fin (2 * s) → Fin (2 ^ m)`. -/
def majorityViaSampler {m m' s : ℕ} (S : Fin (2 ^ m') → Fin (2 * s) → Fin (2 ^ m))
    (P : Fin (2 ^ m) → Bool) (r : Fin (2 ^ m')) : Bool :=
  decide (s + 1 ≤ (Finset.univ.filter fun j : Fin (2 * s) => P (S r j) = true).card)

/-- If a sampler compresses EVERY bad set `B` (`3 * |B| ≤ 2 ^ m`) to `< K` majority-bad seeds,
then for ANY Boolean predicate `P` with `errorProb P target ≤ 1 / 3`, `majorityViaSampler S P`
has strictly fewer than `K` error coins for `target`. -/
theorem majorityViaSampler_errorCount_lt {m m' s K : ℕ}
    (S : Fin (2 ^ m') → Fin (2 * s) → Fin (2 ^ m))
    (hS : ∀ B : Finset (Fin (2 ^ m)), 3 * B.card ≤ 2 ^ m →
      (Finset.univ.filter fun r : Fin (2 ^ m') =>
        s ≤ (Finset.univ.filter fun j : Fin (2 * s) => S r j ∈ B).card).card < K)
    (P : Fin (2 ^ m) → Bool) (target : Bool) (hP : errorProb P target ≤ 1 / 3) :
    errorCount (majorityViaSampler S P) target < K := by
  let B : Finset (Fin (2 ^ m)) := Finset.univ.filter fun u => P u ≠ target
  have hB : 3 * B.card ≤ 2 ^ m := by
    unfold errorProb errorCount at hP
    have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)] at hP
    have hq : (3 : ℚ) * (B.card : ℚ) ≤ (2 ^ m : ℚ) := by linarith
    exact_mod_cast hq
  have hlt := hS B hB
  refine lt_of_le_of_lt (Finset.card_le_card fun r hr => ?_) hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, majorityViaSampler] at hr ⊢
  have hpart : (Finset.univ.filter fun j : Fin (2 * s) => P (S r j) = true).card +
      (Finset.univ.filter fun j : Fin (2 * s) => P (S r j) ≠ true).card = 2 * s := by
    simpa using card_filter_add_card_filter_not
      (Finset.univ : Finset (Fin (2 * s))) (fun j => P (S r j) = true)
  cases target with
  | true =>
      have hnot : ¬ (s + 1 ≤ (Finset.univ.filter fun j : Fin (2 * s) => P (S r j) = true).card) := by
        simpa using hr
      have hB_eq : (Finset.univ.filter fun j : Fin (2 * s) => S r j ∈ B) =
          (Finset.univ.filter fun j : Fin (2 * s) => P (S r j) ≠ true) := by
        ext j; simp [B]
      rw [hB_eq]
      omega
  | false =>
      have hge : s + 1 ≤ (Finset.univ.filter fun j : Fin (2 * s) => P (S r j) = true).card := by
        simpa using hr
      have hB_eq : (Finset.univ.filter fun j : Fin (2 * s) => S r j ∈ B) =
          (Finset.univ.filter fun j : Fin (2 * s) => P (S r j) = true) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
        cases P (S r j) <;> simp
      rw [hB_eq]
      omega

/-- Amplified evaluator applying `subexpSampler m b` and majority vote to `P : Fin (2 ^ m) → Bool`. -/
noncomputable def amplifiedEval (m b : ℕ) (P : Fin (2 ^ m) → Bool)
    (r : Fin (2 ^ (2 * m + 2 * b + 16))) : Bool :=
  majorityViaSampler (subexpSampler m b) P r

/-- `amplifiedEval m b P` has strictly fewer than `2 ^ (m + 6)` error coins whenever `P` has error
probability at most `1 / 3`. -/
theorem amplifiedEval_errorCount_lt (m b : ℕ) (P : Fin (2 ^ m) → Bool) (target : Bool)
    (hP : errorProb P target ≤ 1 / 3) :
    errorCount (amplifiedEval m b P) target < 2 ^ (m + 6) :=
  majorityViaSampler_errorCount_lt (subexpSampler m b) (subexpSampler_spec m b) P target hP

/-- Coin-width-cast wrapper around `amplifiedEval` for arbitrary target width `m' = 2 * m + 2 * b + 16`. -/
noncomputable def amplifiedEvalCast {m m' b : ℕ} (h : m' = 2 * m + 2 * b + 16)
    (P : Fin (2 ^ m) → Bool) (r : Fin (2 ^ m')) : Bool :=
  amplifiedEval m b P (Fin.cast (congrArg (fun k => 2 ^ k) h) r)

/-- Error count of `amplifiedEvalCast h P` is strictly less than `2 ^ (m + 6)` whenever
`errorProb P target ≤ 1 / 3`. -/
theorem amplifiedEvalCast_errorCount_lt {m m' b : ℕ} (h : m' = 2 * m + 2 * b + 16)
    (P : Fin (2 ^ m) → Bool) (target : Bool) (hP : errorProb P target ≤ 1 / 3) :
    errorCount (amplifiedEvalCast h P) target < 2 ^ (m + 6) := by
  subst h
  exact amplifiedEval_errorCount_lt m b P target hP

/-- Error-count invariance under coin-width casting `Fin.cast`. -/
theorem errorCount_cast {m1 m2 : ℕ} (h : m1 = m2) (P : Fin (2 ^ m2) → Bool) (target : Bool) :
    errorCount (fun r : Fin (2 ^ m1) => P (Fin.cast (congrArg (fun k => 2 ^ k) h) r)) target =
      errorCount P target := by
  subst h
  rfl

/-- **Key Lemma 1 (Sub-Exponential Bad-Set Compression for `BPP`, `gz97_subexp_bad_set_compression`):**
Every `L ∈ InBPP` admits an amplified concrete clocked program `P'` with polynomial coin length
`m'(n)` whose error count on EVERY input `x` satisfies all three simultaneous bounds:
1. `18 ≤ m'`,
2. `16 * errorCount² < 2 ^ m'` (so `errorProb < 2 ^ (-(m' / 2 + 2))`), AND
3. `2 ^ (x.length + 2) * errorCount < 2 ^ m'` (`errorProb < 2 ^ (-|x| - 2)`). -/
theorem gz97_subexp_bad_set_compression {L : Word → Bool} (hBPP : InBPP L) :
    ∃ P' : RandWordProg,
      ∀ x : Word,
        let m' := P'.rLen x.length
        18 ≤ m' ∧
        16 * (errorCount (P'.eval x) (L x)) ^ 2 < 2 ^ m' ∧
        2 ^ (x.length + 2) * errorCount (P'.eval x) (L x) < 2 ^ m' := by
  obtain ⟨P, hP⟩ := hBPP
  let cr' : ℕ := 2 * P.cr + 20
  let kr' : ℕ := P.kr + 1
  have hdom : ∀ n : ℕ, 2 * P.rLen n + 2 * n + 16 ≤ 2 * ((P.cr + 10) * (n + 1) ^ kr') := by
    intro n
    have h1 : 1 ≤ (n + 1) ^ P.kr := Nat.one_le_pow _ _ (by omega)
    have hpow : (n + 1) ^ kr' = (n + 1) ^ P.kr * (n + 1) := by dsimp only [kr']; rw [pow_succ]
    have h2 : P.rLen n ≤ P.cr * (n + 1) ^ kr' := by
      dsimp only [RandWordProg.rLen]
      rw [hpow]
      exact Nat.mul_le_mul_left P.cr (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : n + 1 ≤ (n + 1) ^ kr' := by
      rw [hpow]; exact Nat.le_mul_of_pos_left _ h1
    nlinarith
  let b (n : ℕ) : ℕ := (P.cr + 10) * (n + 1) ^ kr' - P.rLen n - 8
  have hm'_eq : ∀ n : ℕ, cr' * (n + 1) ^ kr' = 2 * P.rLen n + 2 * b n + 16 := by
    intro n
    have hge := hdom n
    have hcr : cr' * (n + 1) ^ kr' = 2 * ((P.cr + 10) * (n + 1) ^ kr') := by
      dsimp only [cr']; ring
    rw [hcr]
    dsimp only [b]
    omega
  have hb_ge : ∀ n : ℕ, n ≤ b n := by
    intro n
    have hge := hdom n
    dsimp only [b]
    omega
  let P' : RandWordProg :=
    { cr := cr'
      kr := kr'
      ct := 24 * (cr' + 2) * (P.ct + 1)
      kt := kr' + P.kt
      eval := fun x r =>
        amplifiedEval (P.rLen x.length) (b x.length) (P.eval x)
          (Fin.cast (congrArg (fun k => 2 ^ k) (hm'_eq x.length)) r) }
  refine ⟨P', fun x => ?_⟩
  intro m'
  have hm'18 : 18 ≤ m' := by
    have hpow : 1 ≤ (x.length + 1) ^ kr' := Nat.one_le_pow _ _ (by omega)
    change 18 ≤ cr' * (x.length + 1) ^ kr'
    dsimp only [cr']
    nlinarith
  have herr_eq : errorCount (P'.eval x) (L x) =
      errorCount (amplifiedEval (P.rLen x.length) (b x.length) (P.eval x)) (L x) :=
    errorCount_cast (hm'_eq x.length) (amplifiedEval (P.rLen x.length) (b x.length) (P.eval x)) (L x)
  have hK_lt : errorCount (P'.eval x) (L x) < 2 ^ (P.rLen x.length + 6) := by
    rw [herr_eq]
    exact amplifiedEval_errorCount_lt (P.rLen x.length) (b x.length) (P.eval x) (L x) (hP x)
  have h16 : 16 * (errorCount (P'.eval x) (L x)) ^ 2 < 2 ^ m' := by
    have hsq : (errorCount (P'.eval x) (L x)) ^ 2 < (2 ^ (P.rLen x.length + 6)) ^ 2 :=
      Nat.pow_lt_pow_left hK_lt (by decide)
    have hpow1 : 16 * (2 ^ (P.rLen x.length + 6)) ^ 2 = 2 ^ (2 * P.rLen x.length + 16) := by
      rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
      congr 1; ring
    have hpow2 : 2 ^ (2 * P.rLen x.length + 16) ≤ 2 ^ m' := by
      have hm'_def : m' = 2 * P.rLen x.length + 2 * b x.length + 16 := hm'_eq x.length
      rw [hm'_def]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc 16 * (errorCount (P'.eval x) (L x)) ^ 2
        < 16 * (2 ^ (P.rLen x.length + 6)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 2 ^ (2 * P.rLen x.length + 16) := hpow1
      _ ≤ 2 ^ m' := hpow2
  have hexp : 2 ^ (x.length + 2) * errorCount (P'.eval x) (L x) < 2 ^ m' := by
    have hmul : 2 ^ (x.length + 2) * errorCount (P'.eval x) (L x) <
        2 ^ (x.length + 2) * 2 ^ (P.rLen x.length + 6) :=
      Nat.mul_lt_mul_of_pos_left hK_lt (by positivity)
    have hpow1 : 2 ^ (x.length + 2) * 2 ^ (P.rLen x.length + 6) =
        2 ^ (P.rLen x.length + x.length + 8) := by
      rw [← pow_add]; congr 1; ring
    have hpow2 : 2 ^ (P.rLen x.length + x.length + 8) ≤ 2 ^ m' := by
      have hm'_def : m' = 2 * P.rLen x.length + 2 * b x.length + 16 := hm'_eq x.length
      have hbn := hb_ge x.length
      rw [hm'_def]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le (hpow1 ▸ hmul) hpow2
  exact ⟨hm'18, h16, hexp⟩

end SubExpBadSetCompression

end PNP.GZ97ErrorReductionAndUniversalHashCore
