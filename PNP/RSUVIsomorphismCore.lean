/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParisWilkieAC0FregeIndependence
import PNP.SecondOrderPSpaceExpArithCore
import PNP.PV1BoundedArithmetic
import PNP.BussS12WitnessingCore

/-!
# Takeuti–Razborov RSUV Isomorphism Core: Binary-String Bijection and Bidirectional Formula Translations

This module formalizes the syntactic and semantic core of the Takeuti (`1993`), Razborov (`1993`),
Krajíček (`1995`), and Cook–Nguyen (`2010`, Section V.4.3) **RSUV Isomorphism** bridging
two-sorted bounded arithmetic (`V⁰`, `V¹`, over numbers and finite bitstrings) and single-sorted
bounded arithmetic (`S¹₁` / sharply bounded `IΔ₀(BIT, #)` and Buss's `S¹₂`).

All definitions and theorems in this module are proved constructively without `Classical.choice`
(axiom footprint strictly within `[propext, Quot.sound]`).

## Main Components

1. **Takeuti–Razborov Binary-String ↔ Natural-Number Bijection (`Section 1`):**
   - Encodes any finite bitstring `(n, X)` (`n : Nat`, `X : Nat → Bool`) as the positive integer
     `encodeStrNat n X := 2 ^ n + ∑_{i < n} (if X i then 2 ^ i else 0)`, which has exact binary
     bit-length `n + 1` (`bitLen (encodeStrNat n X) = n + 1`) and bit `i` equal to `X i` for all
     `i < n` (`testBit_encodeStrNat_lt`).
   - Decodes any positive integer `x ≥ 1` back to `(bitLen x - 1, fun i => ...)` (`decodeNatStr`)
     and `Word` (`decodeWordRSUV`), proving the exact two-sided round-trip identities
     `decode_encodeStrNat`, `encode_decodeNatStr`, `decodeWordRSUV_encodeWordRSUV`, and
     `encodeWordRSUV_decodeWordRSUV`.
   - Proves the exact correspondence between two-sorted polynomial string-length bounds and
     single-sorted Buss `#`-smash bounds (`encodeStrNat_le_smash_poly`, `bitLen_le_of_le_smash`).

2. **Single-Sorted `PV₁` `BIT` Predicate & Unary-Length Carrier Algebra (`Section 2`):**
   - Defines `bitTestFunc` / `bitTestTerm` (`BIT(x, i) = (x / 2 ^ i) % 2`) inside pure Cobham
     `PV₁` (`PV1Func false`), together with unary-length carriers (`concatOnesTerm`,
     `halfSmashTerm`, `shlCarrierTerm`), binary-word value codecs (`binWordToNat`, `natToBinWord`,
     `padBinWord`), sentinel operations (`concatSentinelTerm`, `stripSentinelTerm`), and a
     constructive Boolean evaluator `evalBussForm` (`evalBussForm_iff_sat`).

3. **Single-Sorted RSUV Code Terms (`S11Code`, `Section 3`):**
   - Defines single-sorted binary-shift and `#`-smash code terms `S11Code` and their `PV1Term`
     embedding `S11Code.toPV1` (`evalTermPure_s11Code_toPV1`).

4. **Bidirectional Syntactic Formula Translations & Semantic Preservation (`Section 4`):**
   - Forward translation `rsuvToSingle` (`SigmaB0Form`, `Sig11`, and `SOForm` → `BussForm`) with
     exact standard-model truth preservation (`rsuvToSingle_sat_iff`).
   - Backward translation `rsuvToTwoSorted` (arbitrary `BussForm ctx` over full `PV1Term false ctx`,
     including Cobham `lrn` via `pv1FuncEval`, → `SOForm` with `IsSigma1b → IsSigma11b`) with exact
     standard-model truth preservation (`rsuvToTwoSorted_sat_iff`).

5. **Round-Trip Syntactic & Semantic Equivalences (`Section 5`):**
   - Constructs `rsuvRoundTripSingleSorted` (`ψ ↦ (ψ^{RSUV⁻¹})^RSUV`) and
     `rsuvRoundTripTwoSorted` (`φ ↦ (φ^RSUV)^{RSUV⁻¹}`), proving exact round-trip equivalence in
     both directions (`rsuvRoundTripSingleSorted_sat_iff`, `rsuvRoundTripTwoSorted_sat_iff`).
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: Takeuti–Razborov RSUV Binary-String ↔ Natural-Number Bijection -/
/-- Weighted binary sum `∑_{i < n} (if X i then 2 ^ i else 0)` of the first `n` bits of `X`. -/
def sumPow2Bits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, X => sumPow2Bits n X + (if X n then 2 ^ n else 0)
/-- `sumPow2Bits n X` is strictly bounded above by `2 ^ n`. -/
theorem sumPow2Bits_lt_two_pow : ∀ (n : Nat) (X : Nat → Bool), sumPow2Bits n X < 2 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, X => by
      have ih := sumPow2Bits_lt_two_pow n X
      dsimp only [sumPow2Bits]
      rw [Nat.pow_succ]
      cases X n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
/-- `sumPow2Bits n X` depends only on the indicator values `X i` for `i < n`. -/
theorem sumPow2Bits_congr {n : Nat} {X Y : Nat → Bool} (h : ∀ i < n, X i = Y i) :
    sumPow2Bits n X = sumPow2Bits n Y := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [sumPow2Bits]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
/-- Adding `b * 2 ^ k` to `a < 2 ^ k` preserves all lower bits `i < k` under `Nat.testBit`. -/
private theorem testBit_add_pow_two_lt {a k i : Nat} (ha : a < 2 ^ k) (hi : i < k) :
    (a + 2 ^ k).testBit i = a.testBit i := by
  have _ := ha
  have hdiv : (a + 2 ^ k) / 2 ^ i = a / 2 ^ i + 2 * 2 ^ (k - i - 1) := by
    have hpow : 2 ^ k = (2 * 2 ^ (k - i - 1)) * 2 ^ i := by
      rw [Nat.mul_comm 2 (2 ^ (k - i - 1)), ← Nat.pow_succ,
        show (k - i - 1).succ = k - i by omega, Nat.mul_comm, ← Nat.pow_add,
        show i + (k - i) = k by omega]
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv,
    Nat.add_mul_mod_self_left]
/-- Adding `2 ^ k` to `a < 2 ^ k` sets bit `k` to `true` and clears all bits `i > k`. -/
theorem div_pow_two_of_lt {a k : Nat} (ha : a < 2 ^ k) :
    (a + 2 ^ k) / 2 ^ k = 1 := by
  have h1 : a + 2 ^ k = a + 1 * 2 ^ k := by simp
  rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
/-- For `i < n`, bit `i` of `sumPow2Bits n X` equals `X i`. -/
theorem testBit_sumPow2Bits_lt :
    ∀ {n i : Nat} (X : Nat → Bool), i < n → (sumPow2Bits n X).testBit i = X i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, X, hi => by
      have hlt : sumPow2Bits k X < 2 ^ k := sumPow2Bits_lt_two_pow k X
      dsimp only [sumPow2Bits]
      rcases Nat.lt_or_ge i k with hik | hge
      · cases hX : X k with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact testBit_sumPow2Bits_lt X hik
        | true =>
            simp only [↓reduceIte, testBit_add_pow_two_lt hlt hik]
            exact testBit_sumPow2Bits_lt X hik
      · have hik_eq : i = k := by omega
        subst hik_eq
        cases hX : X i with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
            rfl
        | true =>
            simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, div_pow_two_of_lt hlt]
            rfl
/-- For `n ≤ i`, bit `i` of `sumPow2Bits n X` is `false`. -/
theorem testBit_sumPow2Bits_ge {n i : Nat} (X : Nat → Bool) (hi : n ≤ i) :
    (sumPow2Bits n X).testBit i = false := by
  have hlt : sumPow2Bits n X < 2 ^ i :=
    Nat.lt_of_lt_of_le (sumPow2Bits_lt_two_pow n X) (Nat.pow_le_pow_right (Nat.le_succ 1) hi)
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  rfl
/-- Reconstruct any natural number `m < 2 ^ n` from its binary bits via `sumPow2Bits`. -/
theorem sumPow2Bits_testBit_eq_of_lt :
    ∀ (n m : Nat), m < 2 ^ n → sumPow2Bits n (fun i => m.testBit i) = m
  | 0, m, hm => by
      have hm0 : m = 0 := by simp only [Nat.pow_zero] at hm; omega
      subst hm0; rfl
  | n + 1, m, hm => by
      dsimp only [sumPow2Bits]
      rw [Nat.pow_succ] at hm
      rcases Nat.lt_or_ge m (2 ^ n) with hlow | hhigh
      · have hbit : m.testBit n = false := by
          simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlow]; rfl
        rw [sumPow2Bits_testBit_eq_of_lt n m hlow]
        simp [hbit]
      · let r := m - 2 ^ n
        have hr_lt : r < 2 ^ n := by omega
        have hm_eq : m = r + 2 ^ n := by omega
        have hbit_n : m.testBit n = true := by
          rw [hm_eq]
          simp only [Nat.testBit_eq_decide_div_mod_eq, div_pow_two_of_lt hr_lt]
          rfl
        have hcongr : sumPow2Bits n (fun i => m.testBit i) =
            sumPow2Bits n (fun i => r.testBit i) :=
          sumPow2Bits_congr fun i hi => by
            rw [hm_eq]
            exact testBit_add_pow_two_lt hr_lt hi
        rw [hcongr, sumPow2Bits_testBit_eq_of_lt n r hr_lt]
        simp only [hbit_n, ↓reduceIte]
        omega
/-- **Takeuti–Razborov RSUV String-to-Number Encoding (`encodeStrNat`):**
Maps a finite bitstring of length `n` and bit indicator `X : Nat → Bool` to the positive integer
`2 ^ n + ∑_{i < n} (if X i then 2 ^ i else 0)`, placing a leading sentinel `1` bit at index `n`. -/
def encodeStrNat (n : Nat) (X : Nat → Bool) : Nat :=
  2 ^ n + sumPow2Bits n X
/-- Lower bound `2 ^ n ≤ encodeStrNat n X`. -/
theorem two_pow_le_encodeStrNat (n : Nat) (X : Nat → Bool) : 2 ^ n ≤ encodeStrNat n X :=
  Nat.le_add_right _ _
/-- Strict upper bound `encodeStrNat n X < 2 ^ (n + 1)`. -/
theorem encodeStrNat_lt_two_pow_succ (n : Nat) (X : Nat → Bool) :
    encodeStrNat n X < 2 ^ (n + 1) := by
  unfold encodeStrNat
  have hlt := sumPow2Bits_lt_two_pow n X
  rw [Nat.pow_succ]
  omega
/-- Every RSUV-encoded string code is strictly positive (`1 ≤ encodeStrNat n X`). -/
theorem encodeStrNat_pos (n : Nat) (X : Nat → Bool) : 1 ≤ encodeStrNat n X :=
  Nat.le_trans Nat.one_le_two_pow (two_pow_le_encodeStrNat n X)
/-- `encodeStrNat n X` depends only on `X i` for `i < n`. -/
theorem encodeStrNat_congr {n : Nat} {X Y : Nat → Bool} (h : ∀ i < n, X i = Y i) :
    encodeStrNat n X = encodeStrNat n Y :=
  congrArg (2 ^ n + ·) (sumPow2Bits_congr h)
/-- Exact binary bit-length of `encodeStrNat n X` is `n + 1`. -/
@[simp] theorem bitLen_encodeStrNat (n : Nat) (X : Nat → Bool) :
    bitLen (encodeStrNat n X) = n + 1 := by
  have hle : bitLen (encodeStrNat n X) ≤ n + 1 :=
    bitLen_le_iff_lt_two_pow.mpr (encodeStrNat_lt_two_pow_succ n X)
  have hge : n + 1 ≤ bitLen (encodeStrNat n X) := by
    rcases Nat.lt_or_ge (bitLen (encodeStrNat n X)) (n + 1) with hbad | hok
    · exfalso
      have hlt : encodeStrNat n X < 2 ^ n :=
        bitLen_le_iff_lt_two_pow.mp (Nat.le_of_lt_succ hbad)
      have hlow := two_pow_le_encodeStrNat n X
      omega
    · exact hok
  omega
/-- Halving `encodeStrNat n X` has exact binary bit-length `n` (`|x| - 1`). -/
@[simp] theorem bitLen_half_encodeStrNat (n : Nat) (X : Nat → Bool) :
    bitLen (encodeStrNat n X / 2) = n := by
  rw [bitLen_div_two, bitLen_encodeStrNat, Nat.add_sub_cancel]
/-- For every `i < n`, `Nat.testBit (encodeStrNat n X) i = X i`. -/
theorem testBit_encodeStrNat_lt {n i : Nat} (X : Nat → Bool) (hi : i < n) :
    (encodeStrNat n X).testBit i = X i := by
  unfold encodeStrNat
  rw [Nat.add_comm, testBit_add_pow_two_lt (sumPow2Bits_lt_two_pow n X) hi]
  exact testBit_sumPow2Bits_lt X hi
/-- Sentinel bit at index `n`: `Nat.testBit (encodeStrNat n X) n = true`. -/
theorem testBit_encodeStrNat_self (n : Nat) (X : Nat → Bool) :
    (encodeStrNat n X).testBit n = true := by
  unfold encodeStrNat
  rw [Nat.add_comm]
  simp only [Nat.testBit_eq_decide_div_mod_eq, div_pow_two_of_lt (sumPow2Bits_lt_two_pow n X)]
  rfl
/-- All bits strictly above `n` in `encodeStrNat n X` are `false`. -/
theorem testBit_encodeStrNat_gt {n i : Nat} (X : Nat → Bool) (hi : n < i) :
    (encodeStrNat n X).testBit i = false := by
  have hlt : encodeStrNat n X < 2 ^ i :=
    Nat.lt_of_lt_of_le (encodeStrNat_lt_two_pow_succ n X)
      (Nat.pow_le_pow_right (Nat.le_succ 1) hi)
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  rfl
/-- **Takeuti–Razborov RSUV Number-to-String Decoding (`decodeNatStr`):**
Maps a positive natural number `x ≥ 1` to its decoded string length `bitLen x - 1` and canonical
in-bounds bit indicator `fun i => decide (i < bitLen x - 1) && x.testBit i`. -/
def decodeNatStr (x : Nat) : Nat × (Nat → Bool) :=
  let n := bitLen x - 1
  (n, fun i => decide (i < n) && x.testBit i)
/-- **Forward Round-Trip Identity (`decode_encodeStrNat`):**
Decoding `encodeStrNat n X` recovers the exact string length `n` and agrees with `X` at every
index `i < n` (and equals `(n, X)` identically whenever `X` is zero-padded above `n`). -/
theorem decode_encodeStrNat (n : Nat) (X : Nat → Bool) :
    (decodeNatStr (encodeStrNat n X)).1 = n ∧
    ∀ i < n, (decodeNatStr (encodeStrNat n X)).2 i = X i := by
  dsimp only [decodeNatStr]
  rw [bitLen_encodeStrNat, Nat.add_sub_cancel]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [decide_eq_true hi, Bool.true_and, testBit_encodeStrNat_lt X hi]
/-- Canonical indicator equality form of `decode_encodeStrNat` when `X i = false` for `n ≤ i`. -/
theorem decode_encodeStrNat_canonical (n : Nat) (X : Nat → Bool)
    (hcan : ∀ i, n ≤ i → X i = false) :
    decodeNatStr (encodeStrNat n X) = (n, X) := by
  dsimp only [decodeNatStr]
  rw [bitLen_encodeStrNat, Nat.add_sub_cancel, Prod.mk.injEq]
  refine ⟨rfl, funext fun i => ?_⟩
  rcases Nat.lt_or_ge i n with hi | hge
  · rw [decide_eq_true hi, Bool.true_and, testBit_encodeStrNat_lt X hi]
  · rw [decide_eq_false (Nat.not_lt.mpr hge), Bool.false_and, hcan i hge]
/-- **Backward Round-Trip Identity (`encode_decodeNatStr`):**
For every positive natural number `x ≥ 1`, encoding `decodeNatStr x` recovers `x` identically. -/
theorem encode_decodeNatStr {x : Nat} (hx : 1 ≤ x) :
    encodeStrNat (decodeNatStr x).1 (decodeNatStr x).2 = x := by
  have hx_ne : x ≠ 0 := by omega
  have hlow : 2 ^ (bitLen x - 1) ≤ x := two_pow_bitLen_pred_le hx_ne
  have hbl_pos : 1 ≤ bitLen x := by
    rw [bitLen_pos hx_ne]; omega
  have hhigh : x < 2 ^ (bitLen x - 1 + 1) := by
    rw [show bitLen x - 1 + 1 = bitLen x by omega]; exact lt_two_pow_bitLen x
  let r := x - 2 ^ (bitLen x - 1)
  have hr_lt : r < 2 ^ (bitLen x - 1) := by omega
  have hx_eq : x = r + 2 ^ (bitLen x - 1) := by omega
  dsimp only [decodeNatStr, encodeStrNat]
  have hcongr : sumPow2Bits (bitLen x - 1) (fun i => decide (i < bitLen x - 1) && x.testBit i) =
      sumPow2Bits (bitLen x - 1) (fun i => r.testBit i) :=
    sumPow2Bits_congr fun i hi => by
      rw [decide_eq_true hi, Bool.true_and, hx_eq]
      exact testBit_add_pow_two_lt hr_lt hi
  rw [hcongr, sumPow2Bits_testBit_eq_of_lt (bitLen x - 1) r hr_lt, Nat.add_comm]
  exact hx_eq.symm
/-- Total zero-based bijection corollary on `x + 1`: `encodeStrNat` inverts `decodeNatStr (x + 1)`
for every `x : Nat`. -/
theorem encode_decodeNatStr_succ (x : Nat) :
    encodeStrNat (decodeNatStr (x + 1)).1 (decodeNatStr (x + 1)).2 = x + 1 :=
  encode_decodeNatStr (Nat.succ_pos x)
/-- Encode a concrete `Word` (`List Bool`) into a positive natural number via `encodeStrNat`. -/
def encodeWordRSUV (w : Word) : Nat :=
  encodeStrNat w.length (OracleCircuit.lookup w)
/-- Decode any natural number `x` into a `Word` (`List Bool`) of length `bitLen (x / 2)`. -/
def decodeWordRSUV (x : Nat) : Word :=
  tab (bitLen (x / 2)) (fun i => x.testBit i)
/-- Every RSUV word code is strictly positive (`1 ≤ encodeWordRSUV w`). -/
theorem encodeWordRSUV_pos (w : Word) : 1 ≤ encodeWordRSUV w :=
  encodeStrNat_pos w.length (OracleCircuit.lookup w)
/-- Exact binary bit-length of `encodeWordRSUV w` is `w.length + 1`. -/
@[simp] theorem bitLen_encodeWordRSUV (w : Word) :
    bitLen (encodeWordRSUV w) = w.length + 1 :=
  bitLen_encodeStrNat w.length (OracleCircuit.lookup w)
/-- Length of `decodeWordRSUV x` equals `bitLen (x / 2)` (`= bitLen x - 1`) for all `x : Nat`. -/
@[simp] theorem length_decodeWordRSUV (x : Nat) :
    (decodeWordRSUV x).length = bitLen (x / 2) :=
  tab_length _ _
/-- Bit lookup in `decodeWordRSUV x` at index `i` holds iff `i < bitLen (x / 2)` and `x.testBit i`. -/
theorem lookup_decodeWordRSUV (x i : Nat) :
    OracleCircuit.lookup (decodeWordRSUV x) i = (decide (i < bitLen (x / 2)) && x.testBit i) :=
  lookup_tab (bitLen (x / 2)) (fun j => x.testBit j) i
/-- **Exact `Word` Left Inverse (`decodeWordRSUV_encodeWordRSUV`):**
`decodeWordRSUV (encodeWordRSUV w) = w` for every `w : Word` (including words with trailing `false`s). -/
@[simp] theorem decodeWordRSUV_encodeWordRSUV (w : Word) :
    decodeWordRSUV (encodeWordRSUV w) = w := by
  unfold decodeWordRSUV encodeWordRSUV
  rw [bitLen_half_encodeStrNat]
  rw [show tab w.length (fun i => (encodeStrNat w.length (OracleCircuit.lookup w)).testBit i) =
      tab w.length (OracleCircuit.lookup w) from
    tab_congr w.length _ _ (fun i hi => testBit_encodeStrNat_lt _ hi)]
  exact tab_lookup_self w
/-- **Exact `Word` Right Inverse (`encodeWordRSUV_decodeWordRSUV`):**
`encodeWordRSUV (decodeWordRSUV x) = x` for every positive integer `x ≥ 1`. -/
theorem encodeWordRSUV_decodeWordRSUV {x : Nat} (hx : 1 ≤ x) :
    encodeWordRSUV (decodeWordRSUV x) = x := by
  unfold encodeWordRSUV
  rw [length_decodeWordRSUV, bitLen_div_two]
  have hcongr : encodeStrNat (bitLen x - 1) (OracleCircuit.lookup (decodeWordRSUV x)) =
      encodeStrNat (decodeNatStr x).1 (decodeNatStr x).2 :=
    encodeStrNat_congr fun i hi => by
      rw [lookup_decodeWordRSUV, bitLen_div_two]
      rfl
  rw [hcongr]
  exact encode_decodeNatStr hx

/-! ### Polynomial Length Bounds ↔ Single-Sorted Buss `#` Smash Bounds -/
/-- Iterated Buss `#` smash tower `iterSmash a d`, satisfying `bitLen (iterSmash a d) ≥ |a| ^ d + 1`. -/
def iterSmash (a : Nat) : Nat → Nat
  | 0 => 2
  | d + 1 => smash a (iterSmash a d)
/-- Bit-length lower bound `bitLen a ^ d < bitLen (iterSmash a d)` (`bitLen a ^ d + 1 ≤ bitLen`). -/
theorem pow_bitLen_le_bitLen_iterSmash (a : Nat) :
    ∀ d : Nat, bitLen a ^ d + 1 ≤ bitLen (iterSmash a d)
  | 0 => by
      change 1 + 1 ≤ bitLen 2
      have h2 : bitLen 2 = 2 := by
        rw [bitLen_pos (by decide : (2 : Nat) ≠ 0)]
        change bitLen 1 + 1 = 2
        rw [bitLen_one]
      rw [h2]
  | d + 1 => by
      have ih := pow_bitLen_le_bitLen_iterSmash a d
      dsimp only [iterSmash]
      rw [bitLen_smash, Nat.pow_succ, Nat.mul_comm (bitLen a ^ d) (bitLen a)]
      have hmul := Nat.mul_le_mul_left (bitLen a) ih
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
/-- Upper bound on `bitLen (iterSmash a d)` in terms of `(bitLen a + 2) ^ (d + 1)`. -/
theorem bitLen_iterSmash_le_pow (a : Nat) :
    ∀ d : Nat, bitLen (iterSmash a d) ≤ (bitLen a + 2) ^ (d + 1)
  | 0 => by
      have h2 : bitLen (iterSmash a 0) = 2 := by
        change bitLen 2 = 2
        rw [bitLen_pos (by decide : (2 : Nat) ≠ 0)]
        change bitLen 1 + 1 = 2
        rw [bitLen_one]
      rw [h2, Nat.pow_one]
      omega
  | d + 1 => by
      have ih := bitLen_iterSmash_le_pow a d
      dsimp only [iterSmash]
      rw [bitLen_smash, Nat.pow_succ]
      have hmul : bitLen a * bitLen (iterSmash a d) ≤
          (bitLen a + 1) * (bitLen a + 2) ^ (d + 1) :=
        Nat.mul_le_mul (Nat.le_succ _) ih
      have hpow_pos : 1 ≤ (bitLen a + 2) ^ (d + 1) :=
        Nat.one_le_pow _ _ (by omega)
      have h1 : bitLen a * bitLen (iterSmash a d) + 1 ≤
          (bitLen a + 1) * (bitLen a + 2) ^ (d + 1) + (bitLen a + 2) ^ (d + 1) :=
        Nat.add_le_add hmul hpow_pos
      have h2 : (bitLen a + 1) * (bitLen a + 2) ^ (d + 1) + (bitLen a + 2) ^ (d + 1) =
          (bitLen a + 2) ^ (d + 1) * (bitLen a + 2) := by
        rw [← Nat.succ_mul, Nat.mul_comm]
      exact h2 ▸ h1
/-- **Two-Sorted Polynomial Length Bound → Single-Sorted Buss `#` Smash Bound (`encodeStrNat_le_smash_poly`):**
1. Via `PV₁`'s `#`-smash polynomial envelope `polyBoundFunc`: whenever `n ≤ p.eval (bitLen a)`,
   `encodeStrNat n X ≤ evalPV1Pure (polyBoundFunc 1 (p.add (PolyBound.const 0))) (fun _ => a)`.
2. Direct iterated `#`-smash form: whenever `n ≤ bitLen a ^ d`,
   `encodeStrNat n X ≤ smash 2 (iterSmash a d)`. -/
theorem encodeStrNat_le_smash_poly (p : PolyBound) (a n : Nat) (X : Nat → Bool)
    (hn : n ≤ p.eval (bitLen a)) :
    encodeStrNat n X ≤
      evalPV1Pure (polyBoundFunc (b := false) 1 (p.add (PolyBound.const 0))) (fun _ => a) ∧
    (∀ d : Nat, n ≤ bitLen a ^ d → encodeStrNat n X ≤ smash 2 (iterSmash a d)) := by
  constructor
  · apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily (p.add (PolyBound.const 0))
    rw [bitLen_encodeStrNat]
    have hm : maxBitLen (fun _ : Fin 1 => a) = bitLen a := Nat.max_eq_left (Nat.zero_le _)
    rw [hm]
    have h1 : p.eval (bitLen a) + (PolyBound.const 0).eval (bitLen a) ≤
        (p.add (PolyBound.const 0)).eval (bitLen a) :=
      PolyBound.le_eval_add p (PolyBound.const 0) (bitLen a)
    simp only [PolyBound.eval_const] at h1
    omega
  · intro d hnd
    unfold smash
    have h2 : bitLen 2 = 2 := by
      rw [bitLen_pos (by decide : (2 : Nat) ≠ 0)]
      change bitLen 1 + 1 = 2
      rw [bitLen_one]
    rw [h2]
    have hiter := pow_bitLen_le_bitLen_iterSmash a d
    have hexp : n + 1 ≤ 2 * bitLen (iterSmash a d) := by omega
    exact Nat.le_trans (Nat.le_of_lt (encodeStrNat_lt_two_pow_succ n X))
      (Nat.pow_le_pow_right (Nat.le_succ 1) hexp)
/-- **Single-Sorted Buss `#` Smash Bound → Two-Sorted Polynomial Length Bound (`bitLen_le_of_le_smash`):**
1. If `x ≤ smash a b`, then `(decodeNatStr x).1 ≤ bitLen a * bitLen b` (and `bitLen x ≤ |a| · |b| + 1`).
2. If `x ≤ iterSmash a d`, then `(decodeNatStr x).1 ≤ (bitLen a + 2) ^ (d + 1)`. -/
theorem bitLen_le_of_le_smash {x a b : Nat} (hx : x ≤ smash a b) :
    (decodeNatStr x).1 ≤ bitLen a * bitLen b ∧
    bitLen x ≤ bitLen a * bitLen b + 1 ∧
    (∀ d : Nat, x ≤ iterSmash a d → (decodeNatStr x).1 ≤ (bitLen a + 2) ^ (d + 1)) := by
  have hbl : bitLen x ≤ bitLen (smash a b) := bitLen_mono hx
  rw [bitLen_smash] at hbl
  refine ⟨by dsimp only [decodeNatStr]; omega, hbl, fun d hxd => ?_⟩
  have hbld : bitLen x ≤ bitLen (iterSmash a d) := bitLen_mono hxd
  have hpow := bitLen_iterSmash_le_pow a d
  dsimp only [decodeNatStr]
  omega

/-! ## Section 2: Single-Sorted `PV₁` `BIT` Predicate & Unary-Length Carrier Algebra -/
/-- Binary bit-extraction function `BIT(x, i) = (x / 2 ^ i) % 2` in pure Cobham `PV₁`. -/
def bitTestFunc : PV1Func false 2 :=
  .comp modPow2Func (vec2 shrFunc (onePV1 2))
/-- `bitTestFunc` evaluates to `(xs 0 / 2 ^ xs 1) % 2` on every input pair. -/
theorem evalPV1Pure_bitTestFunc (xs : Fin 2 → Nat) :
    evalPV1Pure bitTestFunc xs = (xs 0 / 2 ^ xs 1) % 2 := by
  simp only [bitTestFunc, evalPV1Pure_comp, evalPV1Pure_modPow2Func, evalPV1Pure_shrFunc,
    evalPV1Pure_onePV1, vec2_zero, vec2_one, Nat.pow_one]
/-- Syntactic `PV₁` term `BIT(x, i)` extracting bit `i` (`0` or `1`) of `x`. -/
def bitTestTerm {ctx : Nat} (x i : PV1Term false ctx) : PV1Term false ctx :=
  .app bitTestFunc (vec2 x i)
/-- Evaluating `bitTestTerm x i` yields `(evalTermPure env x / 2 ^ evalTermPure env i) % 2`. -/
@[simp] theorem evalTermPure_bitTestTerm {ctx : Nat} (env : Fin ctx → Nat)
    (x i : PV1Term false ctx) :
    evalTermPure env (bitTestTerm x i) =
      (evalTermPure env x / 2 ^ evalTermPure env i) % 2 := by
  change evalPV1Pure bitTestFunc (fun j => evalTermPure env (vec2 x i j)) = _
  rw [evalPV1Pure_bitTestFunc]
  rfl
/-- `bitTestTerm x i` evaluates to `1` if and only if `(evalTermPure env x).testBit (evalTermPure env i) = true`. -/
theorem bitTestTerm_eq_one_iff_testBit {ctx : Nat} (env : Fin ctx → Nat)
    (x i : PV1Term false ctx) :
    evalTermPure env (bitTestTerm x i) = 1 ↔
      (evalTermPure env x).testBit (evalTermPure env i) = true := by
  rw [evalTermPure_bitTestTerm, Nat.testBit_eq_decide_div_mod_eq]
  simp
/-- `bitTestTerm` commutes with variable renaming. -/
@[simp] theorem bitTestTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x i : PV1Term false c₁) :
    (bitTestTerm x i).rename r = bitTestTerm (x.rename r) (i.rename r) := by
  simp only [bitTestTerm, PV1Term.rename]
  congr 1; funext j; cases j using Fin.cases <;> rfl
/-- `bitTestTerm` commutes with simultaneous substitution. -/
@[simp] theorem bitTestTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (x i : PV1Term false c₁) :
    (bitTestTerm x i).subst σ = bitTestTerm (x.subst σ) (i.subst σ) := by
  simp only [bitTestTerm, PV1Term.subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl
/-- Syntactic `PV₁` successor term `succ(t) = t + 1`. -/
def rsuvSuccTerm {ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx :=
  .app succFunc (fun _ => t)
/-- Evaluating `rsuvSuccTerm t` yields `evalTermPure env t + 1`. -/
@[simp] theorem evalTermPure_rsuvSuccTerm {ctx : Nat} (env : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure env (rsuvSuccTerm t) = evalTermPure env t + 1 :=
  evalPV1Pure_succFunc _
/-- `rsuvSuccTerm` commutes with variable renaming. -/
@[simp] theorem rsuvSuccTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t : PV1Term false c₁) :
    (rsuvSuccTerm t).rename r = rsuvSuccTerm (t.rename r) := by
  simp only [rsuvSuccTerm, PV1Term.rename]
/-- `rsuvSuccTerm` commutes with simultaneous substitution. -/
@[simp] theorem rsuvSuccTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) :
    (rsuvSuccTerm t).subst σ = rsuvSuccTerm (t.subst σ) := by
  simp only [rsuvSuccTerm, PV1Term.subst]
/-- Syntactic `PV₁` constant `2 = s0(1)`. -/
def twoPV1Term {ctx : Nat} : PV1Term false ctx :=
  s0Term oneTerm
/-- `twoPV1Term` evaluates to `2` with `bitLen 2 = 2`. -/
@[simp] theorem evalTermPure_twoPV1Term {ctx : Nat} (env : Fin ctx → Nat) :
    evalTermPure env (twoPV1Term (ctx := ctx)) = 2 := rfl
/-- Binary bit-length of `2` is `2`. -/
@[simp] theorem bitLen_two : bitLen 2 = 2 := by
  rw [bitLen_pos (by decide : (2 : Nat) ≠ 0)]
  change bitLen 1 + 1 = 2
  rw [bitLen_one]
/-- Syntactic `PV₁` smash term `t₁ # t₂`. -/
def rsuvSmashTerm {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1Term false ctx :=
  .app .smash (vec2 t₁ t₂)
/-- Evaluating `rsuvSmashTerm t₁ t₂` yields `smash (evalTermPure env t₁) (evalTermPure env t₂)`. -/
@[simp] theorem evalTermPure_rsuvSmashTerm {ctx : Nat} (env : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure env (rsuvSmashTerm t₁ t₂) =
      smash (evalTermPure env t₁) (evalTermPure env t₂) := by
  change evalPV1Pure .smash (fun j => evalTermPure env (vec2 t₁ t₂ j)) = _
  rfl
/-- `rsuvSmashTerm` commutes with variable renaming. -/
@[simp] theorem rsuvSmashTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t₁ t₂ : PV1Term false c₁) :
    (rsuvSmashTerm t₁ t₂).rename r = rsuvSmashTerm (t₁.rename r) (t₂.rename r) := by
  simp only [rsuvSmashTerm, PV1Term.rename]
  congr 1; funext j; cases j using Fin.cases <;> rfl
/-- `rsuvSmashTerm` commutes with simultaneous substitution. -/
@[simp] theorem rsuvSmashTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t₁ t₂ : PV1Term false c₁) :
    (rsuvSmashTerm t₁ t₂).subst σ = rsuvSmashTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [rsuvSmashTerm, PV1Term.subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl
/-- Pure `PV₁` function `concatOnesFunc(a, b) = onesWord(|a| + |b|) = 2 ^ (|a| + |b|) - 1`,
whose binary bit-length is identically `|a| + |b|`. -/
def concatOnesFunc : PV1Func false 2 :=
  .comp concatBitsFunc
    (vec2 (.comp onesLenFunc (fun _ => .proj 0)) (.comp onesLenFunc (fun _ => .proj 1)))
/-- `concatOnesFunc` evaluates to `onesWord (bitLen (xs 0) + bitLen (xs 1))`. -/
theorem evalPV1Pure_concatOnesFunc (xs : Fin 2 → Nat) :
    evalPV1Pure concatOnesFunc xs = onesWord (bitLen (xs 0) + bitLen (xs 1)) := by
  rw [concatOnesFunc, evalPV1Pure_comp, evalPV1Pure_concatBitsFunc]
  simp only [vec2_zero, vec2_one]
  have h0 : evalPV1Pure (.comp onesLenFunc (fun _ => .proj 0)) xs = onesWord (bitLen (xs 0)) :=
    evalPV1_onesLenFunc defaultOracleFamily (fun _ => xs 0)
  have h1 : evalPV1Pure (.comp onesLenFunc (fun _ => .proj 1)) xs = onesWord (bitLen (xs 1)) :=
    evalPV1_onesLenFunc defaultOracleFamily (fun _ => xs 1)
  rw [h0, h1, bitLen_onesWord]
  unfold onesWord
  have hp0 : 1 ≤ 2 ^ bitLen (xs 0) := Nat.one_le_two_pow
  have hmul : (2 ^ bitLen (xs 1) - 1) * 2 ^ bitLen (xs 0) =
      2 ^ (bitLen (xs 0) + bitLen (xs 1)) - 2 ^ bitLen (xs 0) := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm]
  have hle : 2 ^ bitLen (xs 0) ≤ 2 ^ (bitLen (xs 0) + bitLen (xs 1)) :=
    Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_right _ _)
  rw [hmul]
  omega
/-- Syntactic unary-addition carrier `concatOnesTerm t₁ t₂` satisfying
`bitLen (eval (concatOnesTerm t₁ t₂)) = bitLen (eval t₁) + bitLen (eval t₂)`. -/
def concatOnesTerm {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1Term false ctx :=
  .app concatOnesFunc (vec2 t₁ t₂)
/-- Exact additive bit-length law for `concatOnesTerm`. -/
@[simp] theorem bitLen_evalTermPure_concatOnesTerm {ctx : Nat} (env : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    bitLen (evalTermPure env (concatOnesTerm t₁ t₂)) =
      bitLen (evalTermPure env t₁) + bitLen (evalTermPure env t₂) := by
  have hev : evalTermPure env (concatOnesTerm t₁ t₂) =
      onesWord (bitLen (evalTermPure env t₁) + bitLen (evalTermPure env t₂)) := by
    change evalPV1Pure concatOnesFunc (fun j => evalTermPure env (vec2 t₁ t₂ j)) = _
    rw [evalPV1Pure_concatOnesFunc]
    rfl
  rw [hev, bitLen_onesWord]
/-- `concatOnesTerm` commutes with variable renaming. -/
@[simp] theorem concatOnesTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t₁ t₂ : PV1Term false c₁) :
    (concatOnesTerm t₁ t₂).rename r = concatOnesTerm (t₁.rename r) (t₂.rename r) := by
  simp only [concatOnesTerm, PV1Term.rename]
  congr 1; funext j; cases j using Fin.cases <;> rfl
/-- `concatOnesTerm` commutes with simultaneous substitution. -/
@[simp] theorem concatOnesTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t₁ t₂ : PV1Term false c₁) :
    (concatOnesTerm t₁ t₂).subst σ = concatOnesTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [concatOnesTerm, PV1Term.subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl
/-- Syntactic unary-multiplication carrier `halfSmashTerm t₁ t₂ = (t₁ # t₂) / 2` satisfying
`bitLen (eval (halfSmashTerm t₁ t₂)) = bitLen (eval t₁) * bitLen (eval t₂)`. -/
def halfSmashTerm {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1Term false ctx :=
  halfTerm (rsuvSmashTerm t₁ t₂)
/-- Exact multiplicative bit-length law for `halfSmashTerm`. -/
@[simp] theorem bitLen_evalTermPure_halfSmashTerm {ctx : Nat} (env : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    bitLen (evalTermPure env (halfSmashTerm t₁ t₂)) =
      bitLen (evalTermPure env t₁) * bitLen (evalTermPure env t₂) := by
  dsimp only [halfSmashTerm]
  have hev : evalTermPure env (halfTerm (rsuvSmashTerm t₁ t₂)) =
      smash (evalTermPure env t₁) (evalTermPure env t₂) / 2 := rfl
  rw [hev, bitLen_div_two, bitLen_smash, Nat.add_sub_cancel]
/-- `halfSmashTerm` commutes with variable renaming. -/
@[simp] theorem halfSmashTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t₁ t₂ : PV1Term false c₁) :
    (halfSmashTerm t₁ t₂).rename r = halfSmashTerm (t₁.rename r) (t₂.rename r) := by
  simp only [halfSmashTerm, PV1Term.rename, halfTerm, rsuvSmashTerm_rename]
/-- `halfSmashTerm` commutes with simultaneous substitution. -/
@[simp] theorem halfSmashTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t₁ t₂ : PV1Term false c₁) :
    (halfSmashTerm t₁ t₂).subst σ = halfSmashTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [halfSmashTerm, PV1Term.subst, halfTerm, rsuvSmashTerm_subst]
/-- Syntactic bounded-shift carrier `shlCarrierTerm u y = (1 * 2 ^ min y |u|) / 2`, whose binary
bit-length equals `min y |u|` (and equals `y` whenever `y ≤ |u|`). -/
def shlCarrierTerm {ctx : Nat} (u y : PV1Term false ctx) : PV1Term false ctx :=
  halfTerm (.app shlBoundedFunc (vec3 u oneTerm y))
/-- Exact bit-length law for `shlCarrierTerm`: `bitLen (eval (shlCarrierTerm u y)) = min y |u|`. -/
@[simp] theorem bitLen_evalTermPure_shlCarrierTerm {ctx : Nat} (env : Fin ctx → Nat)
    (u y : PV1Term false ctx) :
    bitLen (evalTermPure env (shlCarrierTerm u y)) =
      min (evalTermPure env y) (bitLen (evalTermPure env u)) := by
  have hev : evalTermPure env (shlCarrierTerm u y) =
      (1 * 2 ^ min (evalTermPure env y) (bitLen (evalTermPure env u))) / 2 := by
    dsimp only [shlCarrierTerm]
    change evalPV1Pure shlBoundedFunc (fun j => evalTermPure env (vec3 u oneTerm y j)) / 2 = _
    rw [evalPV1Pure_shlBoundedFunc]
    rfl
  rw [hev, Nat.one_mul, bitLen_div_two, bitLen_two_pow, Nat.add_sub_cancel]
private theorem oneTerm_rename_eq {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (oneTerm (b := false) (ctx := c₁)).rename r = oneTerm := by
  dsimp only [oneTerm, s1Term, zeroTerm, PV1Term.rename]
  congr 1; funext a; congr 1; funext b; exact b.elim0
private theorem oneTerm_subst_eq {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (oneTerm (b := false) (ctx := c₁)).subst σ = oneTerm := by
  dsimp only [oneTerm, s1Term, zeroTerm, PV1Term.subst]
  congr 1; funext a; congr 1; funext b; exact b.elim0
/-- `shlCarrierTerm` commutes with variable renaming. -/
@[simp] theorem shlCarrierTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (u y : PV1Term false c₁) :
    (shlCarrierTerm u y).rename r = shlCarrierTerm (u.rename r) (y.rename r) := by
  dsimp only [shlCarrierTerm, halfTerm, PV1Term.rename]
  congr 1; funext i; congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j' =>
      cases j' using Fin.cases with
      | zero => exact oneTerm_rename_eq r
      | succ j'' =>
          have hj : j'' = 0 := Subsingleton.elim j'' 0
          subst hj; rfl
/-- `shlCarrierTerm` commutes with simultaneous substitution. -/
@[simp] theorem shlCarrierTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (u y : PV1Term false c₁) :
    (shlCarrierTerm u y).subst σ = shlCarrierTerm (u.subst σ) (y.subst σ) := by
  dsimp only [shlCarrierTerm, halfTerm, PV1Term.subst]
  congr 1; funext i; congr 1; funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j' =>
      cases j' using Fin.cases with
      | zero => exact oneTerm_subst_eq σ
      | succ j'' =>
          have hj : j'' = 0 := Subsingleton.elim j'' 0
          subst hj; rfl

/-! ### Binary-Word Numeral Representation (`binWordToNat` / `natToBinWord`) & Sentinel Bridge -/
/-- Interpret any bitstring `w : Word` (LSB-first, possibly zero-padded) as the natural number
`∑_{i < |w|} (if w[i] then 2 ^ i else 0)`. -/
def binWordToNat (w : Word) : Nat :=
  sumPow2Bits w.length (OracleCircuit.lookup w)
/-- Canonical LSB-first binary bitstring of length `bitLen x` representing `x : Nat` (`[]` for `0`). -/
def natToBinWord (x : Nat) : Word :=
  tab (bitLen x) (fun i => x.testBit i)
/-- Zero-padded LSB-first binary bitstring of exact length `L` representing `x % 2 ^ L`. -/
def padBinWord (L x : Nat) : Word :=
  tab L (fun i => x.testBit i)
/-- Length of `natToBinWord x` equals `bitLen x` for all `x : Nat` (including `x = 0`). -/
@[simp] theorem length_natToBinWord (x : Nat) : (natToBinWord x).length = bitLen x :=
  tab_length _ _
/-- Length of `padBinWord L x` equals `L`. -/
@[simp] theorem length_padBinWord (L x : Nat) : (padBinWord L x).length = L :=
  tab_length _ _
/-- `binWordToNat w < 2 ^ w.length` for every `w : Word`. -/
theorem binWordToNat_lt_two_pow (w : Word) : binWordToNat w < 2 ^ w.length :=
  sumPow2Bits_lt_two_pow w.length (OracleCircuit.lookup w)
/-- `bitLen (binWordToNat w) ≤ w.length` for every `w : Word`. -/
theorem bitLen_binWordToNat_le (w : Word) : bitLen (binWordToNat w) ≤ w.length :=
  bitLen_le_iff_lt_two_pow.mpr (binWordToNat_lt_two_pow w)
/-- For **every** `w : Word` and **every** bit position `i : Nat` (in-bounds or out-of-bounds),
`(binWordToNat w).testBit i = OracleCircuit.lookup w i`. -/
@[simp] theorem testBit_binWordToNat (w : Word) (i : Nat) :
    (binWordToNat w).testBit i = OracleCircuit.lookup w i := by
  unfold binWordToNat
  rcases Nat.lt_or_ge i w.length with hi | hge
  · exact testBit_sumPow2Bits_lt (OracleCircuit.lookup w) hi
  · rw [testBit_sumPow2Bits_ge (OracleCircuit.lookup w) hge]
    unfold OracleCircuit.lookup
    rw [List.getElem?_eq_none hge]
    rfl
/-- Two bitstrings denote the same natural number under `binWordToNat` iff they agree at all bits
below `max w₁.length w₂.length` (or `w₁.length + w₂.length`). -/
theorem binWordToNat_eq_iff_bits (w₁ w₂ : Word) :
    binWordToNat w₁ = binWordToNat w₂ ↔
      ∀ i < w₁.length + w₂.length, OracleCircuit.lookup w₁ i = OracleCircuit.lookup w₂ i := by
  constructor
  · intro h i _
    rw [← testBit_binWordToNat w₁ i, ← testBit_binWordToNat w₂ i, h]
  · intro h
    let N := w₁.length + w₂.length
    have hlt1 : binWordToNat w₁ < 2 ^ N :=
      Nat.lt_of_lt_of_le (binWordToNat_lt_two_pow w₁)
        (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_right _ _))
    have hlt2 : binWordToNat w₂ < 2 ^ N :=
      Nat.lt_of_lt_of_le (binWordToNat_lt_two_pow w₂)
        (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_left _ _))
    rw [← sumPow2Bits_testBit_eq_of_lt N (binWordToNat w₁) hlt1,
      ← sumPow2Bits_testBit_eq_of_lt N (binWordToNat w₂) hlt2]
    exact sumPow2Bits_congr fun i hi => by
      rw [testBit_binWordToNat, testBit_binWordToNat]
      exact h i hi
/-- `binWordToNat (padBinWord L x) = x` whenever `bitLen x ≤ L`. -/
theorem binWordToNat_padBinWord {L x : Nat} (hL : bitLen x ≤ L) :
    binWordToNat (padBinWord L x) = x := by
  unfold binWordToNat padBinWord
  rw [tab_length]
  have hlt : x < 2 ^ L := bitLen_le_iff_lt_two_pow.mp hL
  have hcongr : sumPow2Bits L (OracleCircuit.lookup (tab L fun i => x.testBit i)) =
      sumPow2Bits L (fun i => x.testBit i) :=
    sumPow2Bits_congr fun i hi => by
      rw [lookup_tab, decide_eq_true hi, Bool.true_and]
  rw [hcongr]
  exact sumPow2Bits_testBit_eq_of_lt L x hlt
/-- `binWordToNat (natToBinWord x) = x` for every natural number `x : Nat` (including `0`). -/
@[simp] theorem binWordToNat_natToBinWord (x : Nat) :
    binWordToNat (natToBinWord x) = x :=
  binWordToNat_padBinWord (Nat.le_refl (bitLen x))
/-- Bit lookup in `natToBinWord x` equals `x.testBit i` at every index `i : Nat`. -/
@[simp] theorem lookup_natToBinWord (x i : Nat) :
    OracleCircuit.lookup (natToBinWord x) i = x.testBit i := by
  rw [← testBit_binWordToNat, binWordToNat_natToBinWord]
/-- Appending the sentinel `true` bit at the end of `w` turns `binWordToNat` into `encodeWordRSUV`. -/
theorem encodeWordRSUV_eq_binWordToNat_append (w : Word) :
    encodeWordRSUV w = binWordToNat (w ++ [true]) := by
  unfold encodeWordRSUV encodeStrNat binWordToNat
  rw [List.length_append, List.length_singleton]
  dsimp only [sumPow2Bits]
  have hlow : sumPow2Bits w.length (OracleCircuit.lookup (w ++ [true])) =
      sumPow2Bits w.length (OracleCircuit.lookup w) :=
    sumPow2Bits_congr fun i hi => by
      unfold OracleCircuit.lookup
      rw [List.getElem?_append_left hi]
  have htop : OracleCircuit.lookup (w ++ [true]) w.length = true := by
    unfold OracleCircuit.lookup
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [hlow, htop]
  simp only [↓reduceIte, Nat.add_comm]
/-- `encodeWordRSUV (natToBinWord x) = 2 ^ bitLen x + x` for every `x : Nat`. -/
theorem encodeWordRSUV_natToBinWord (x : Nat) :
    encodeWordRSUV (natToBinWord x) = 2 ^ bitLen x + x := by
  unfold encodeWordRSUV encodeStrNat
  rw [length_natToBinWord]
  have hcongr : sumPow2Bits (bitLen x) (OracleCircuit.lookup (natToBinWord x)) =
      sumPow2Bits (bitLen x) (fun i => x.testBit i) :=
    sumPow2Bits_congr fun i _ => lookup_natToBinWord x i
  rw [hcongr, sumPow2Bits_testBit_eq_of_lt (bitLen x) x (lt_two_pow_bitLen x)]
/-- Syntactic `PV₁` term `concatSentinelTerm x = 2 ^ |x| + x = encodeWordRSUV (natToBinWord x)`. -/
def concatSentinelTerm {ctx : Nat} (x : PV1Term false ctx) : PV1Term false ctx :=
  .app concatBitsFunc (vec2 x oneTerm)
/-- Evaluating `concatSentinelTerm x` yields `encodeWordRSUV (natToBinWord (evalTermPure env x))`. -/
@[simp] theorem evalTermPure_concatSentinelTerm {ctx : Nat} (env : Fin ctx → Nat)
    (x : PV1Term false ctx) :
    evalTermPure env (concatSentinelTerm x) =
      encodeWordRSUV (natToBinWord (evalTermPure env x)) := by
  change evalPV1Pure concatBitsFunc (fun j => evalTermPure env (vec2 x oneTerm j)) = _
  rw [evalPV1Pure_concatBitsFunc, encodeWordRSUV_natToBinWord]
  simp only [vec2_zero, vec2_one]
  have h1 : evalTermPure env oneTerm = 1 := rfl
  rw [h1, Nat.one_mul]
/-- Decoding `concatSentinelTerm x` via `decodeWordRSUV` recovers `natToBinWord (evalTermPure env x)`. -/
@[simp] theorem decodeWordRSUV_eval_concatSentinelTerm {ctx : Nat} (env : Fin ctx → Nat)
    (x : PV1Term false ctx) :
    decodeWordRSUV (evalTermPure env (concatSentinelTerm x)) =
      natToBinWord (evalTermPure env x) := by
  rw [evalTermPure_concatSentinelTerm, decodeWordRSUV_encodeWordRSUV]
/-- Syntactic `PV₁` term `stripSentinelTerm y = y % 2 ^ |y / 2|`, inverting `concatSentinelTerm`. -/
def stripSentinelTerm {ctx : Nat} (y : PV1Term false ctx) : PV1Term false ctx :=
  .app modPow2Func (vec2 y (bitLenTerm (halfTerm y)))
/-- Evaluating `stripSentinelTerm y` on `encodeWordRSUV w` yields `binWordToNat w`. -/
@[simp] theorem evalTermPure_stripSentinelTerm_encode {ctx : Nat} (env : Fin ctx → Nat)
    (y : PV1Term false ctx) (w : Word) (hy : evalTermPure env y = encodeWordRSUV w) :
    evalTermPure env (stripSentinelTerm y) = binWordToNat w := by
  have hev : evalTermPure env (stripSentinelTerm y) =
      evalTermPure env y % 2 ^ bitLen (evalTermPure env y / 2) := by
    change evalPV1Pure modPow2Func
      (fun j => evalTermPure env (vec2 y (bitLenTerm (halfTerm y)) j)) = _
    rw [evalPV1Pure_modPow2Func]
    simp only [vec2_zero, vec2_one, evalTermPure_bitLenTerm]
    rfl
  rw [hev, hy]
  unfold encodeWordRSUV
  rw [bitLen_half_encodeStrNat]
  unfold encodeStrNat binWordToNat
  rw [Nat.add_comm, Nat.add_mod_right,
    Nat.mod_eq_of_lt (sumPow2Bits_lt_two_pow w.length (OracleCircuit.lookup w))]

/-! ### Constructive Boolean Evaluator for Arbitrary `BussForm ctx` (`evalBussForm`) -/
/-- Computable Boolean truth evaluator for all bounded `BussForm ctx` formulas (`[propext, Quot.sound]`). -/
def evalBussForm : ∀ {ctx : Nat}, (Fin ctx → Nat) → BussForm ctx → Bool
  | _, _, .bot => false
  | _, _, .top => true
  | _, ρ, .eq t₁ t₂ => decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | _, ρ, .le t₁ t₂ => decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | _, ρ, .neg φ => !(evalBussForm ρ φ)
  | _, ρ, .conj φ ψ => evalBussForm ρ φ && evalBussForm ρ ψ
  | _, ρ, .disj φ ψ => evalBussForm ρ φ || evalBussForm ρ ψ
  | _, ρ, .impl φ ψ => !(evalBussForm ρ φ) || evalBussForm ρ ψ
  | _, ρ, .exB t φ =>
      (List.range (evalTermPure ρ t + 1)).any (fun y => evalBussForm (consEnv y ρ) φ)
  | _, ρ, .allB t φ =>
      (List.range (evalTermPure ρ t + 1)).all (fun y => evalBussForm (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).any (fun y => evalBussForm (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).all (fun y => evalBussForm (consEnv y ρ) φ)
/-- Constructive equivalence `evalBussForm ρ φ = true ↔ Sat ρ φ` across all `BussForm ctx`. -/
theorem evalBussForm_iff_sat : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
    evalBussForm ρ φ = true ↔ Sat ρ φ
  | _, _, .bot => by simp [evalBussForm, Sat]
  | _, _, .top => by simp [evalBussForm, Sat]
  | _, ρ, .eq t₁ t₂ => by simp [evalBussForm, Sat]
  | _, ρ, .le t₁ t₂ => by simp [evalBussForm, Sat]
  | _, ρ, .neg φ => by
      have ih := evalBussForm_iff_sat ρ φ
      dsimp only [evalBussForm, Sat]
      cases hb : evalBussForm ρ φ with
      | false =>
          simp only [Bool.not_false, true_iff]
          intro hs
          have ht := ih.mpr hs
          rw [hb] at ht; cases ht
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, false_iff]
          intro hns
          exact hns (ih.mp hb)
  | _, ρ, .conj φ ψ => by
      simp only [evalBussForm, Sat, Bool.and_eq_true,
        evalBussForm_iff_sat ρ φ, evalBussForm_iff_sat ρ ψ]
  | _, ρ, .disj φ ψ => by
      simp only [evalBussForm, Sat, Bool.or_eq_true,
        evalBussForm_iff_sat ρ φ, evalBussForm_iff_sat ρ ψ]
  | _, ρ, .impl φ ψ => by
      have ih1 := evalBussForm_iff_sat ρ φ
      have ih2 := evalBussForm_iff_sat ρ ψ
      dsimp only [evalBussForm, Sat]
      cases hb1 : evalBussForm ρ φ with
      | false =>
          simp only [Bool.not_false, Bool.true_or, true_iff]
          intro hs
          have ht := ih1.mpr hs
          rw [hb1] at ht; cases ht
      | true =>
          simp only [Bool.not_true, Bool.false_or, ih2]
          exact ⟨fun h _ => h, fun h => h (ih1.mp hb1)⟩
  | _, ρ, .exB t φ => by
      simp only [evalBussForm, Sat, List.any_eq_true, List.mem_range]
      exact exists_congr fun y =>
        ⟨fun ⟨hlt, h⟩ => ⟨Nat.lt_succ_iff.mp hlt, (evalBussForm_iff_sat _ φ).mp h⟩,
         fun ⟨hle, h⟩ => ⟨Nat.lt_succ_of_le hle, (evalBussForm_iff_sat _ φ).mpr h⟩⟩
  | _, ρ, .allB t φ => by
      simp only [evalBussForm, Sat, List.all_eq_true, List.mem_range]
      exact forall_congr' fun y =>
        ⟨fun h hle => (evalBussForm_iff_sat _ φ).mp (h (Nat.lt_succ_of_le hle)),
         fun h hlt => (evalBussForm_iff_sat _ φ).mpr (h (Nat.lt_succ_iff.mp hlt))⟩
  | _, ρ, .exSharp t φ => by
      simp only [evalBussForm, Sat, List.any_eq_true, List.mem_range]
      exact exists_congr fun y =>
        ⟨fun ⟨hlt, h⟩ => ⟨Nat.lt_succ_iff.mp hlt, (evalBussForm_iff_sat _ φ).mp h⟩,
         fun ⟨hle, h⟩ => ⟨Nat.lt_succ_of_le hle, (evalBussForm_iff_sat _ φ).mpr h⟩⟩
  | _, ρ, .allSharp t φ => by
      simp only [evalBussForm, Sat, List.all_eq_true, List.mem_range]
      exact forall_congr' fun y =>
        ⟨fun h hle => (evalBussForm_iff_sat _ φ).mp (h (Nat.lt_succ_of_le hle)),
         fun h hlt => (evalBussForm_iff_sat _ φ).mpr (h (Nat.lt_succ_iff.mp hlt))⟩

/-! ## Section 3: Single-Sorted RSUV Code Terms (`S11Code`) & `PV1Term` Embedding -/
/-- Code (number) terms of single-sorted `S¹₁` over `ctx` free number variables (`0`, `1`, `2`,
binary shifts `s0`/`s1`/`half`, and Buss `#` smash). -/
inductive S11Code (ctx : Nat) where
  | cvar (i : Fin ctx)
  | zero
  | one
  | two
  | s0 (c : S11Code ctx)
  | s1 (c : S11Code ctx)
  | half (c : S11Code ctx)
  | smash (c₁ c₂ : S11Code ctx)
  deriving DecidableEq, Repr
/-- Standard-model evaluation of an `S11Code ctx` term. -/
def S11Code.eval {ctx : Nat} (env : Fin ctx → Nat) : S11Code ctx → Nat
  | .cvar i => env i
  | .zero => 0
  | .one => 1
  | .two => 2
  | .s0 c => 2 * c.eval env
  | .s1 c => 2 * c.eval env + 1
  | .half c => c.eval env / 2
  | .smash c₁ c₂ => PNP.PV1BoundedArithmetic.smash (c₁.eval env) (c₂.eval env)
/-- Rename code variables in an `S11Code` term. -/
def S11Code.rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) : S11Code c₁ → S11Code c₂
  | .cvar i => .cvar (r i)
  | .zero => .zero
  | .one => .one
  | .two => .two
  | .s0 c => .s0 (c.rename r)
  | .s1 c => .s1 (c.rename r)
  | .half c => .half (c.rename r)
  | .smash a b => .smash (a.rename r) (b.rename r)
/-- Simultaneous code-term substitution on `S11Code`. -/
def S11Code.subst {c₁ c₂ : Nat} (σ : Fin c₁ → S11Code c₂) : S11Code c₁ → S11Code c₂
  | .cvar i => σ i
  | .zero => .zero
  | .one => .one
  | .two => .two
  | .s0 c => .s0 (c.subst σ)
  | .s1 c => .s1 (c.subst σ)
  | .half c => .half (c.subst σ)
  | .smash a b => .smash (a.subst σ) (b.subst σ)
/-- Embed an `S11Code ctx` term into `PV1Term false bctx` via variable map `cmap : Fin ctx → Fin bctx`. -/
def S11Code.toPV1 {ctx bctx : Nat} (cmap : Fin ctx → Fin bctx) : S11Code ctx → PV1Term false bctx
  | .cvar i => .var (cmap i)
  | .zero => zeroTerm
  | .one => oneTerm
  | .two => twoPV1Term
  | .s0 c => s0Term (c.toPV1 cmap)
  | .s1 c => s1Term (c.toPV1 cmap)
  | .half c => halfTerm (c.toPV1 cmap)
  | .smash c₁ c₂ => rsuvSmashTerm (c₁.toPV1 cmap) (c₂.toPV1 cmap)
/-- `S11Code.toPV1` preserves standard-model evaluation identically. -/
@[simp] theorem evalTermPure_s11Code_toPV1 {ctx bctx : Nat} (benv : Fin bctx → Nat)
    (cmap : Fin ctx → Fin bctx) :
    ∀ c : S11Code ctx, evalTermPure benv (c.toPV1 cmap) = c.eval (fun i => benv (cmap i))
  | .cvar _ | .zero | .one | .two => rfl
  | .s0 c => congrArg (2 * ·) (evalTermPure_s11Code_toPV1 benv cmap c)
  | .s1 c => congrArg (fun v => 2 * v + 1) (evalTermPure_s11Code_toPV1 benv cmap c)
  | .half c => congrArg (· / 2) (evalTermPure_s11Code_toPV1 benv cmap c)
  | .smash c₁ c₂ => by
      dsimp only [S11Code.toPV1, S11Code.eval]
      rw [evalTermPure_rsuvSmashTerm,
        evalTermPure_s11Code_toPV1 benv cmap c₁, evalTermPure_s11Code_toPV1 benv cmap c₂]
/-- `S11Code.rename` commutes with `eval`. -/
@[simp] theorem S11Code.eval_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (env : Fin c₂ → Nat) :
    ∀ c : S11Code c₁, (c.rename r).eval env = c.eval (fun i => env (r i))
  | .cvar _ | .zero | .one | .two => rfl
  | .s0 c => congrArg (2 * ·) (S11Code.eval_rename r env c)
  | .s1 c => congrArg (fun v => 2 * v + 1) (S11Code.eval_rename r env c)
  | .half c => congrArg (· / 2) (S11Code.eval_rename r env c)
  | .smash a b => congrArg₂ PNP.PV1BoundedArithmetic.smash
      (S11Code.eval_rename r env a) (S11Code.eval_rename r env b)
/-- `S11Code.subst` commutes with `eval`. -/
@[simp] theorem S11Code.eval_subst {c₁ c₂ : Nat} (σ : Fin c₁ → S11Code c₂) (env : Fin c₂ → Nat) :
    ∀ c : S11Code c₁, (c.subst σ).eval env = c.eval (fun i => (σ i).eval env)
  | .cvar _ | .zero | .one | .two => rfl
  | .s0 c => congrArg (2 * ·) (S11Code.eval_subst σ env c)
  | .s1 c => congrArg (fun v => 2 * v + 1) (S11Code.eval_subst σ env c)
  | .half c => congrArg (· / 2) (S11Code.eval_subst σ env c)
  | .smash a b => congrArg₂ PNP.PV1BoundedArithmetic.smash
      (S11Code.eval_subst σ env a) (S11Code.eval_subst σ env b)
/-- Evaluating `t.rename Fin.succ` under `consEnv y env` equals `evalTermPure env t`. -/
theorem evalTermPure_rename_succ {ctx : Nat} (y : Nat) (env : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure (consEnv y env) (t.rename Fin.succ) = evalTermPure env t :=
  evalTerm_rename defaultOracleFamily Fin.succ (consEnv y env) t
/-! ## Section 4: Bidirectional Syntactic RSUV Formula Translations & Semantic Preservation -/

/-! ### Section 4A: Forward RSUV Translation (`rsuvToSingle`: Two-Sorted → Single-Sorted) -/
/-- Variable-binding map from two-sorted variables `(x : Nat, X : Nat)` into single-sorted
`PV1Term false ctx` unary-length carriers (`numC`) and RSUV string codes (`strC`). -/
structure RSUVBind (ctx : Nat) where
  numC : Nat → PV1Term false ctx
  strC : Nat → PV1Term false ctx
/-- Induced two-sorted number assignment `x ↦ bitLen (eval env (B.numC x))`. -/
def RSUVBind.toNumEnv {ctx : Nat} (B : RSUVBind ctx) (env : Fin ctx → Nat) : Nat → Nat :=
  fun x => bitLen (evalTermPure env (B.numC x))
/-- Induced two-sorted string assignment `X ↦ decodeWordRSUV (eval env (B.strC X))`. -/
def RSUVBind.toStrEnv {ctx : Nat} (B : RSUVBind ctx) (env : Fin ctx → Nat) : Nat → Word :=
  fun X => decodeWordRSUV (evalTermPure env (B.strC X))
/-- Push a newly bound sharp number variable `x` at `.var 0` bounded by carrier `cb`. -/
def RSUVBind.pushNum {ctx : Nat} (B : RSUVBind ctx) (x : Nat)
    (cb : PV1Term false ctx) : RSUVBind (ctx + 1) where
  numC z := if z = x then shlCarrierTerm (cb.rename Fin.succ) (.var 0)
            else (B.numC z).rename Fin.succ
  strC X := (B.strC X).rename Fin.succ
/-- Push a newly bound string-code variable `X` at `.var 0`. -/
def RSUVBind.pushStr {ctx : Nat} (B : RSUVBind ctx) (X : Nat) : RSUVBind (ctx + 1) where
  numC z := (B.numC z).rename Fin.succ
  strC Z := if Z = X then .var 0 else (B.strC Z).rename Fin.succ
/-- Standard RSUV context binding for `m` free number variables (`0 .. m - 1`) and `k` free string
variables (`0 .. k - 1`) in `Fin (m + k)`. -/
def stdRSUVBind (m k : Nat) : RSUVBind (m + k) where
  numC x := if h : x < m then .var ⟨x, Nat.lt_add_right k h⟩ else zeroTerm
  strC X := if h : X < k then .var ⟨m + X, Nat.add_lt_add_left h m⟩ else oneTerm
/-- Canonical encoding of a two-sorted assignment `(ρ, σ)` into `Fin (m + k) → Nat`. -/
def encodeRSUVEnv (m k : Nat) (ρ : Nat → Nat) (σ : Nat → Word) : Fin (m + k) → Nat :=
  fun idx =>
    if idx.val < m then onesWord (ρ idx.val)
    else encodeWordRSUV (σ (idx.val - m))
/-- `(stdRSUVBind m k).toNumEnv (encodeRSUVEnv m k ρ σ)` agrees with `ρ` on all `x < m`. -/
theorem stdRSUVBind_toNumEnv_encode (m k : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    {x : Nat} (hx : x < m) :
    (stdRSUVBind m k).toNumEnv (encodeRSUVEnv m k ρ σ) x = ρ x := by
  simp only [RSUVBind.toNumEnv, stdRSUVBind, hx, ↓reduceDIte, evalTermPure, evalTerm,
    encodeRSUVEnv, ↓reduceIte, bitLen_onesWord]
/-- `(stdRSUVBind m k).toStrEnv (encodeRSUVEnv m k ρ σ)` agrees with `σ` on all `X < k`. -/
theorem stdRSUVBind_toStrEnv_encode (m k : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    {X : Nat} (hX : X < k) :
    (stdRSUVBind m k).toStrEnv (encodeRSUVEnv m k ρ σ) X = σ X := by
  have hge : ¬ (m + X < m) := by omega
  simp only [RSUVBind.toStrEnv, stdRSUVBind, hX, ↓reduceDIte, evalTermPure, evalTerm,
    encodeRSUVEnv, hge, ↓reduceIte, Nat.add_sub_cancel_left, decodeWordRSUV_encodeWordRSUV]
/-- Environment update law for `RSUVBind.pushNum` when `i ≤ bitLen (eval env cb)`. -/
theorem RSUVBind.pushNum_envs {ctx : Nat} (B : RSUVBind ctx) (env : Fin ctx → Nat)
    (x i : Nat) (cb : PV1Term false ctx) (hi : i ≤ bitLen (evalTermPure env cb)) :
    (B.pushNum x cb).toNumEnv (consEnv i env) = updateEnv (B.toNumEnv env) x i ∧
    (B.pushNum x cb).toStrEnv (consEnv i env) = B.toStrEnv env := by
  have hsucc : ∀ t : PV1Term false ctx, evalTermPure (consEnv i env) (t.rename Fin.succ) =
      evalTermPure env t := fun t => evalTerm_rename defaultOracleFamily Fin.succ _ t
  constructor
  · funext z
    dsimp only [RSUVBind.toNumEnv, RSUVBind.pushNum, updateEnv]
    rcases Decidable.em (z = x) with hz | hz
    · simp only [hz, ↓reduceIte, bitLen_evalTermPure_shlCarrierTerm, hsucc]
      exact Nat.min_eq_left hi
    · simp only [hz, ↓reduceIte, hsucc]
  · funext X
    dsimp only [RSUVBind.toStrEnv, RSUVBind.pushNum]
    rw [hsucc]
/-- Environment update law for `RSUVBind.pushStr`. -/
theorem RSUVBind.pushStr_envs {ctx : Nat} (B : RSUVBind ctx) (env : Fin ctx → Nat)
    (X y : Nat) :
    (B.pushStr X).toNumEnv (consEnv y env) = B.toNumEnv env ∧
    (B.pushStr X).toStrEnv (consEnv y env) =
      updateEnv (B.toStrEnv env) X (decodeWordRSUV y) := by
  have hsucc : ∀ t : PV1Term false ctx, evalTermPure (consEnv y env) (t.rename Fin.succ) =
      evalTermPure env t := fun t => evalTerm_rename defaultOracleFamily Fin.succ _ t
  constructor
  · funext z; dsimp only [RSUVBind.toNumEnv, RSUVBind.pushStr]; rw [hsucc]
  · funext Z
    dsimp only [RSUVBind.toStrEnv, RSUVBind.pushStr, updateEnv]
    rcases Decidable.em (Z = X) with hZ | hZ
    · simp only [hZ, ↓reduceIte]; rfl
    · simp only [hZ, ↓reduceIte, hsucc]
/-- Translate any two-sorted `NumTerm` `t` to a `PV1Term false ctx` unary-length carrier. -/
def rsuvCarrier {ctx : Nat} (B : RSUVBind ctx) : NumTerm → PV1Term false ctx
  | .var x => B.numC x
  | .zero => zeroTerm
  | .one => oneTerm
  | .len X => halfTerm (B.strC X)
  | .add t₁ t₂ => concatOnesTerm (rsuvCarrier B t₁) (rsuvCarrier B t₂)
  | .mul t₁ t₂ => halfSmashTerm (rsuvCarrier B t₁) (rsuvCarrier B t₂)
/-- Exact carrier evaluation law: `bitLen (eval env (rsuvCarrier B t)) = t.eval (toNumEnv) (toStrEnv)`
for **all** `env : Fin ctx → Nat`. -/
@[simp] theorem bitLen_eval_rsuvCarrier {ctx : Nat} (B : RSUVBind ctx) (env : Fin ctx → Nat) :
    ∀ t : NumTerm,
      bitLen (evalTermPure env (rsuvCarrier B t)) = t.eval (B.toNumEnv env) (B.toStrEnv env)
  | .var _ => rfl
  | .zero => bitLen_zero
  | .one => bitLen_one
  | .len X => by
      dsimp only [rsuvCarrier, NumTerm.eval, NumTerm.evalLen, RSUVBind.toStrEnv]
      rw [length_decodeWordRSUV]; rfl
  | .add t₁ t₂ => by
      dsimp only [rsuvCarrier, NumTerm.eval, NumTerm.evalLen]
      rw [bitLen_evalTermPure_concatOnesTerm,
        bitLen_eval_rsuvCarrier B env t₁, bitLen_eval_rsuvCarrier B env t₂]
      rfl
  | .mul t₁ t₂ => by
      dsimp only [rsuvCarrier, NumTerm.eval, NumTerm.evalLen]
      rw [bitLen_evalTermPure_halfSmashTerm,
        bitLen_eval_rsuvCarrier B env t₁, bitLen_eval_rsuvCarrier B env t₂]
      rfl
/-- **Forward RSUV Translation on `Σ^B_0` (`rsuvToSingle0`):**
Translates any two-sorted `SigmaB0Form` into a sharply bounded single-sorted `BussForm ctx`. -/
def rsuvToSingle0 {ctx : Nat} (B : RSUVBind ctx) : SigmaB0Form → BussForm ctx
  | .eq t₁ t₂ => .eq (bitLenTerm (rsuvCarrier B t₁)) (bitLenTerm (rsuvCarrier B t₂))
  | .le t₁ t₂ => .le (bitLenTerm (rsuvCarrier B t₁)) (bitLenTerm (rsuvCarrier B t₂))
  | .lt t₁ t₂ => .le (rsuvSuccTerm (bitLenTerm (rsuvCarrier B t₁))) (bitLenTerm (rsuvCarrier B t₂))
  | .mem t X =>
      let it := bitLenTerm (rsuvCarrier B t)
      .conj (.le (rsuvSuccTerm it) (bitLenTerm (halfTerm (B.strC X))))
        (.eq (bitTestTerm (B.strC X) it) oneTerm)
  | .const false => .bot
  | .const true => .top
  | .neg φ => .neg (rsuvToSingle0 B φ)
  | .and φ ψ => .conj (rsuvToSingle0 B φ) (rsuvToSingle0 B ψ)
  | .or φ ψ => .disj (rsuvToSingle0 B φ) (rsuvToSingle0 B ψ)
  | .bAll x b φ =>
      let cb := rsuvCarrier B b
      .allSharp cb
        (.impl (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)))
          (rsuvToSingle0 (B.pushNum x cb) φ))
  | .bEx x b φ =>
      let cb := rsuvCarrier B b
      .exSharp cb
        (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)))
          (rsuvToSingle0 (B.pushNum x cb) φ))
/-- Every `rsuvToSingle0 B φ` is sharply bounded (`IsSigma0b = true`). -/
@[simp] theorem isSigma0b_rsuvToSingle0 {ctx : Nat} :
    ∀ (B : RSUVBind ctx) (φ : SigmaB0Form), IsSigma0b (rsuvToSingle0 B φ) = true
  | _, .eq _ _ | _, .le _ _ | _, .lt _ _ | _, .mem _ _
  | _, .const false | _, .const true => rfl
  | B, .neg φ => isSigma0b_rsuvToSingle0 B φ
  | B, .and φ ψ | B, .or φ ψ => by
      dsimp only [rsuvToSingle0, IsSigma0b]
      rw [isSigma0b_rsuvToSingle0 B φ, isSigma0b_rsuvToSingle0 B ψ]; rfl
  | B, .bAll x b φ | B, .bEx x b φ => by
      dsimp only [rsuvToSingle0, IsSigma0b]
      simp only [Bool.true_and]
      exact isSigma0b_rsuvToSingle0 (B.pushNum x (rsuvCarrier B b)) φ
/-- **Exact Semantic Truth Preservation for `rsuvToSingle0` (`[propext, Quot.sound]`):**
`Sat env (rsuvToSingle0 B φ) ↔ satSigmaB0 (B.toNumEnv env) (B.toStrEnv env) φ = true`. -/
theorem rsuvToSingle0_sat_iff {ctx : Nat} (B : RSUVBind ctx) (env : Fin ctx → Nat)
    (φ : SigmaB0Form) :
    Sat env (rsuvToSingle0 B φ) ↔ satSigmaB0 (B.toNumEnv env) (B.toStrEnv env) φ = true := by
  induction φ generalizing ctx with
  | eq t₁ t₂ =>
      simp only [rsuvToSingle0, Sat, evalTermPure_bitLenTerm, bitLen_eval_rsuvCarrier,
        satSigmaB0, decide_eq_true_eq]
  | le t₁ t₂ =>
      simp only [rsuvToSingle0, Sat, evalTermPure_bitLenTerm, bitLen_eval_rsuvCarrier,
        satSigmaB0, decide_eq_true_eq]
  | lt t₁ t₂ =>
      simp only [rsuvToSingle0, Sat, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm,
        bitLen_eval_rsuvCarrier, satSigmaB0, decide_eq_true_eq]
      exact ⟨Nat.lt_of_succ_le, Nat.succ_le_of_lt⟩
  | mem t X =>
      dsimp only [rsuvToSingle0, Sat, satSigmaB0, RSUVBind.toStrEnv]
      have h1 : evalTermPure env oneTerm = 1 := rfl
      rw [h1, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_bitLenTerm,
        bitLen_eval_rsuvCarrier, bitTestTerm_eq_one_iff_testBit, evalTermPure_bitLenTerm,
        bitLen_eval_rsuvCarrier, lookup_decodeWordRSUV, Bool.and_eq_true, decide_eq_true_eq]
      have hh : evalTermPure env (halfTerm (B.strC X)) = evalTermPure env (B.strC X) / 2 := rfl
      rw [hh]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  | const b =>
      cases b
      · exact ⟨False.elim, Bool.noConfusion⟩
      · exact ⟨fun _ => rfl, fun _ => trivial⟩
  | neg φ ih =>
      dsimp only [rsuvToSingle0, Sat, satSigmaB0]
      rw [ih B env]
      cases satSigmaB0 (B.toNumEnv env) (B.toStrEnv env) φ <;> simp only [Bool.not_true,
        Bool.not_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true]
  | and φ ψ ih1 ih2 =>
      simp only [rsuvToSingle0, Sat, satSigmaB0, Bool.and_eq_true, ih1 B env, ih2 B env]
  | or φ ψ ih1 ih2 =>
      simp only [rsuvToSingle0, Sat, satSigmaB0, Bool.or_eq_true, ih1 B env, ih2 B env]
  | bAll x b φ ih =>
      dsimp only [rsuvToSingle0, Sat, satSigmaB0]
      rw [List.all_eq_true]
      have hcb : bitLen (evalTermPure env (rsuvCarrier B b)) =
          b.eval (B.toNumEnv env) (B.toStrEnv env) := bitLen_eval_rsuvCarrier B env b
      constructor
      · intro hall i hi
        have hlt : i < bitLen (evalTermPure env (rsuvCarrier B b)) := by
          rw [hcb]; exact List.mem_range.mp hi
        have hle : i ≤ bitLen (evalTermPure env (rsuvCarrier B b)) := Nat.le_of_lt hlt
        have hguard : evalTermPure (consEnv i env) (rsuvSuccTerm (.var 0)) ≤
            evalTermPure (consEnv i env) (bitLenTerm ((rsuvCarrier B b).rename Fin.succ)) := by
          rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ]
          exact hlt
        have hbody := (ih _ _).mp (hall i hle hguard)
        obtain ⟨hn, hs⟩ := B.pushNum_envs env x i (rsuvCarrier B b) hle
        rwa [hn, hs] at hbody
      · intro hall i hle hguard
        rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hguard
        rw [ih]; obtain ⟨hn, hs⟩ := B.pushNum_envs env x i (rsuvCarrier B b) hle
        rw [hn, hs]; exact hall i (List.mem_range.mpr (by rw [← hcb]; exact hguard))
  | bEx x b φ ih =>
      dsimp only [rsuvToSingle0, Sat, satSigmaB0]
      rw [List.any_eq_true]
      have hcb : bitLen (evalTermPure env (rsuvCarrier B b)) =
          b.eval (B.toNumEnv env) (B.toStrEnv env) := bitLen_eval_rsuvCarrier B env b
      constructor
      · rintro ⟨i, hle, hguard, hbody⟩
        rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hguard
        rw [ih] at hbody; obtain ⟨hn, hs⟩ := B.pushNum_envs env x i (rsuvCarrier B b) hle
        rw [hn, hs] at hbody; exact ⟨i, List.mem_range.mpr (by rw [← hcb]; exact hguard), hbody⟩
      · rintro ⟨i, hi, hbody⟩
        have hlt : i < bitLen (evalTermPure env (rsuvCarrier B b)) := by
          rw [hcb]; exact List.mem_range.mp hi
        have hle : i ≤ bitLen (evalTermPure env (rsuvCarrier B b)) := Nat.le_of_lt hlt
        refine ⟨i, hle, ?_, ?_⟩
        · rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ]; exact hlt
        · rw [ih]; obtain ⟨hn, hs⟩ := B.pushNum_envs env x i (rsuvCarrier B b) hle
          rwa [hn, hs]
/-- **Forward RSUV Translation on `SOForm` (`rsuvToSingle`):**
Translates arbitrary second-order bounded formulas (`Σ^B_0`, `Σ^B_1`, `Σ^B_i`) into single-sorted
`BussForm ctx`, mapping bounded string quantifiers `∃ X ≤ t` / `∀ X ≤ t` to Buss `#`-smash bounded
number quantifiers `∃ y ≤ 2 # s1(c_t)` / `∀ y ≤ 2 # s1(c_t)`. -/
def rsuvToSingle {ctx : Nat} (B : RSUVBind ctx) : SOForm → BussForm ctx
  | .s0 φ => rsuvToSingle0 B φ
  | .and φ ψ => .conj (rsuvToSingle B φ) (rsuvToSingle B ψ)
  | .or φ ψ => .disj (rsuvToSingle B φ) (rsuvToSingle B ψ)
  | .bAll x b φ =>
      let cb := rsuvCarrier B b
      .allSharp cb
        (.impl (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)))
          (rsuvToSingle (B.pushNum x cb) φ))
  | .bEx x b φ =>
      let cb := rsuvCarrier B b
      .exSharp cb
        (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)))
          (rsuvToSingle (B.pushNum x cb) φ))
  | .exStr X t φ =>
      let ct := rsuvCarrier B t
      .exB (rsuvSmashTerm twoPV1Term (s1Term ct))
        (.conj
          (.conj (.le oneTerm (.var 0))
            (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ))))
          (rsuvToSingle (B.pushStr X) φ))
  | .allStr X t φ =>
      let ct := rsuvCarrier B t
      .allB (rsuvSmashTerm twoPV1Term (s1Term ct))
        (.impl
          (.conj (.le oneTerm (.var 0))
            (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ))))
          (rsuvToSingle (B.pushStr X) φ))
/-- `rsuvToSingle` maps every `Σ¹_1` (`Σ^B_1`) two-sorted formula to a `Σ₁ᵇ` `BussForm`. -/
theorem isSigma1b_rsuvToSingle {ctx : Nat} :
    ∀ (B : RSUVBind ctx) (ψ : SOForm),
      IsSigma11b ψ = true → IsSigma1b (rsuvToSingle B ψ) = true
  | B, .s0 φ, _ => isSigma1b_of_isSigma0b (isSigma0b_rsuvToSingle0 B φ)
  | B, .and φ ψ, h | B, .or φ ψ, h => by
      simp only [IsSigma11b, Bool.and_eq_true] at h
      dsimp only [rsuvToSingle, IsSigma1b]
      rw [isSigma1b_rsuvToSingle B φ h.1, isSigma1b_rsuvToSingle B ψ h.2]; rfl
  | B, .bAll x b φ, h => isSigma1b_rsuvToSingle (B.pushNum x (rsuvCarrier B b)) φ h
  | B, .bEx x b φ, h => by
      dsimp only [rsuvToSingle, IsSigma1b]
      simp only [Bool.true_and]
      exact isSigma1b_rsuvToSingle (B.pushNum x (rsuvCarrier B b)) φ h
  | B, .exStr X _ φ, h => by
      dsimp only [rsuvToSingle, IsSigma1b]
      simp only [Bool.true_and]
      exact isSigma1b_rsuvToSingle (B.pushStr X) φ h
  | _, .allStr _ _ _, h => by cases h
/-- Smash upper bound `encodeWordRSUV w ≤ 2 # (2 * v + 1)` whenever `w.length = |v|`. -/
theorem encodeWordRSUV_le_smash_two_s1 (w : Word) (v : Nat)
    (hw : w.length = bitLen v) :
    encodeWordRSUV w ≤ smash 2 (2 * v + 1) := by
  unfold smash
  rw [bitLen_two, bitLen_s1, ← hw]
  have hlt : encodeWordRSUV w < 2 ^ (w.length + 1) :=
    encodeStrNat_lt_two_pow_succ w.length (OracleCircuit.lookup w)
  have hexp : w.length + 1 ≤ 2 * (w.length + 1) := by omega
  exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.pow_le_pow_right (Nat.le_succ 1) hexp)
/-- **Exact Semantic Truth Preservation for `rsuvToSingle` (`[propext, Quot.sound]`):**
For every `SOForm` `ψ` (at every quantifier-alternation level `Σ^B_i` / `Π^B_i`) and every
single-sorted environment `env : Fin ctx → Nat`:
`Sat env (rsuvToSingle B ψ) ↔ SOSat (B.toNumEnv env) (B.toStrEnv env) ψ`. -/
theorem rsuvToSingle_sat_iff {ctx : Nat} (B : RSUVBind ctx) (env : Fin ctx → Nat)
    (ψ : SOForm) :
    Sat env (rsuvToSingle B ψ) ↔ SOSat (B.toNumEnv env) (B.toStrEnv env) ψ := by
  induction ψ generalizing ctx with
  | s0 φ => exact rsuvToSingle0_sat_iff B env φ
  | and φ ψ ih1 ih2 => simp only [rsuvToSingle, Sat, SOSat, ih1 B env, ih2 B env]
  | or φ ψ ih1 ih2 => simp only [rsuvToSingle, Sat, SOSat, ih1 B env, ih2 B env]
  | bAll x b φ ih =>
      dsimp only [rsuvToSingle, Sat, SOSat]
      have hcb := bitLen_eval_rsuvCarrier B env b
      constructor
      · intro hall i hi
        have hlt : i < bitLen (evalTermPure env (rsuvCarrier B b)) := by rw [hcb]; exact hi
        have hle : i ≤ bitLen (evalTermPure env (rsuvCarrier B b)) := Nat.le_of_lt hlt
        have hg : evalTermPure (consEnv i env) (rsuvSuccTerm (.var 0)) ≤
            evalTermPure (consEnv i env) (bitLenTerm ((rsuvCarrier B b).rename Fin.succ)) := by
          rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ]; exact hlt
        have hb := (ih _ _).mp (hall i hle hg)
        obtain ⟨hn, hs⟩ := B.pushNum_envs env x i (rsuvCarrier B b) hle
        rwa [hn, hs] at hb
      · intro hall i hle hg
        rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hg
        rw [ih]; obtain ⟨hn, hs⟩ := B.pushNum_envs env x i (rsuvCarrier B b) hle
        rw [hn, hs]; exact hall i (by rw [← hcb]; exact hg)
  | bEx x b φ ih =>
      dsimp only [rsuvToSingle, Sat, SOSat]
      have hcb := bitLen_eval_rsuvCarrier B env b
      constructor
      · rintro ⟨i, hle, hg, hb⟩
        rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hg
        rw [ih] at hb; obtain ⟨hn, hs⟩ := B.pushNum_envs env x i (rsuvCarrier B b) hle
        rw [hn, hs] at hb; exact ⟨i, by rw [← hcb]; exact hg, hb⟩
      · rintro ⟨i, hi, hb⟩
        have hlt : i < bitLen (evalTermPure env (rsuvCarrier B b)) := by rw [hcb]; exact hi
        have hle : i ≤ bitLen (evalTermPure env (rsuvCarrier B b)) := Nat.le_of_lt hlt
        refine ⟨i, hle, ?_, ?_⟩
        · rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ]; exact hlt
        · rw [ih]; obtain ⟨hn, hs⟩ := B.pushNum_envs env x i (rsuvCarrier B b) hle; rwa [hn, hs]
  | exStr X t φ ih =>
      dsimp only [rsuvToSingle, Sat, SOSat]
      have hct := bitLen_eval_rsuvCarrier B env t
      constructor
      · rintro ⟨y, _, ⟨_, hlen⟩, hb⟩
        rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ, hct] at hlen
        have hy2 : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
        rw [hy2] at hlen; rw [ih] at hb
        obtain ⟨hn, hs⟩ := B.pushStr_envs env X y
        rw [hn, hs] at hb; exact ⟨decodeWordRSUV y, by rw [length_decodeWordRSUV]; exact hlen, hb⟩
      · rintro ⟨w, hw, hb⟩
        let y := encodeWordRSUV w
        have hy_le : y ≤ evalTermPure env (rsuvSmashTerm twoPV1Term (s1Term (rsuvCarrier B t))) :=
          encodeWordRSUV_le_smash_two_s1 w _ (hw.trans hct.symm)
        refine ⟨y, hy_le, ⟨encodeWordRSUV_pos w, ?_⟩, ?_⟩
        · rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ, hct]
          exact (bitLen_half_encodeStrNat w.length (OracleCircuit.lookup w)).trans hw
        · rw [ih]; obtain ⟨hn, hs⟩ := B.pushStr_envs env X y
          rw [hn, hs, decodeWordRSUV_encodeWordRSUV]; exact hb
  | allStr X t φ ih =>
      dsimp only [rsuvToSingle, Sat, SOSat]
      have hct := bitLen_eval_rsuvCarrier B env t
      constructor
      · intro hall w hw
        let y := encodeWordRSUV w
        have hy_le : y ≤ evalTermPure env (rsuvSmashTerm twoPV1Term (s1Term (rsuvCarrier B t))) :=
          encodeWordRSUV_le_smash_two_s1 w _ (hw.trans hct.symm)
        have hlen : evalTermPure (consEnv y env) (bitLenTerm (halfTerm (.var 0))) =
            evalTermPure (consEnv y env) (bitLenTerm ((rsuvCarrier B t).rename Fin.succ)) := by
          rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ, hct]
          exact (bitLen_half_encodeStrNat w.length (OracleCircuit.lookup w)).trans hw
        have hb := (ih _ _).mp (hall y hy_le ⟨encodeWordRSUV_pos w, hlen⟩)
        obtain ⟨hn, hs⟩ := B.pushStr_envs env X y
        rwa [hn, hs, decodeWordRSUV_encodeWordRSUV] at hb
      · intro hall y _ ⟨hy_pos, hlen⟩
        rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ, hct] at hlen
        have hy2 : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
        rw [hy2] at hlen; rw [ih]
        obtain ⟨hn, hs⟩ := B.pushStr_envs env X y
        rw [hn, hs]; exact hall (decodeWordRSUV y) (by rw [length_decodeWordRSUV]; exact hlen)
/-- Forward RSUV translation specialized to strict `Σ¹_1` sequent formulas (`Sig11`). -/
def rsuvSig11ToSingle {ctx : Nat} (B : RSUVBind ctx) (δ : Sig11) : BussForm ctx :=
  rsuvToSingle B δ.toSO
/-- `rsuvSig11ToSingle` always produces a `Σ₁ᵇ` formula (`IsSigma1b = true`). -/
@[simp] theorem isSigma1b_rsuvSig11ToSingle {ctx : Nat} (B : RSUVBind ctx) (δ : Sig11) :
    IsSigma1b (rsuvSig11ToSingle B δ) = true :=
  isSigma1b_rsuvToSingle B δ.toSO (Sig11.toSO_isSigma11b δ)
/-- Exact semantic preservation for `rsuvSig11ToSingle`. -/
theorem rsuvSig11ToSingle_sat_iff {ctx : Nat} (B : RSUVBind ctx) (env : Fin ctx → Nat)
    (δ : Sig11) :
    Sat env (rsuvSig11ToSingle B δ) ↔ δ.Sat (B.toNumEnv env) (B.toStrEnv env) :=
  rsuvToSingle_sat_iff B env δ.toSO

/-! ### Section 4B: Backward RSUV Translation (`rsuvToTwoSorted`: Single-Sorted → Two-Sorted) -/

/-! #### `Σ^B_0` Binary-Numeral Primitives (`binEqForm`, `binLeForm`, `isPredMaxTrueForm`) -/

/-- `Σ^B_0` formula asserting `binWordToNat (σ X) = binWordToNat (σ Y)` by pointwise bit equality. -/
def binEqForm (X Y nBase : Nat) : SigmaB0Form :=
  .bAll nBase (.add (.len X) (.len Y)) (.iff (.mem (.var nBase) X) (.mem (.var nBase) Y))

/-- `binEqForm X Y nBase` decides `binWordToNat (σ X) = binWordToNat (σ Y)` for every `(ρ, σ)`. -/
theorem sat_binEqForm (ρ : Nat → Nat) (σ : Nat → Word) (X Y nBase : Nat) :
    satSigmaB0 ρ σ (binEqForm X Y nBase) = decide (binWordToNat (σ X) = binWordToNat (σ Y)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [binEqForm, satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff,
    NumTerm.eval, NumTerm.evalLen, updateEnv_same, beq_iff_eq, decide_eq_true_eq,
    binWordToNat_eq_iff_bits]

/-- `Σ^B_0` formula asserting `binWordToNat (σ X) = 0`. -/
def binZeroForm (X nBase : Nat) : SigmaB0Form :=
  .bAll nBase (.len X) (.neg (.mem (.var nBase) X))

/-- `binZeroForm X nBase` decides `binWordToNat (σ X) = 0`. -/
theorem sat_binZeroForm (ρ : Nat → Nat) (σ : Nat → Word) (X nBase : Nat) :
    satSigmaB0 ρ σ (binZeroForm X nBase) = decide (binWordToNat (σ X) = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [binZeroForm, satSigmaB0, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    NumTerm.eval, NumTerm.evalLen, updateEnv_same, decide_eq_true_eq]
  have hzero : (0 : Nat) = binWordToNat [] := rfl
  rw [hzero, binWordToNat_eq_iff_bits]
  simp only [List.length_nil, Nat.add_zero]
  exact ⟨fun h i hi => h i hi, fun h i hi => h i hi⟩

/-- `Σ^B_0` formula asserting `binWordToNat (σ X) = 1`. -/
def binOneForm (X nBase : Nat) : SigmaB0Form :=
  .and (.and (.lt .zero (.len X)) (.mem .zero X))
    (.bAll nBase (.len X) (.imp (.lt .zero (.var nBase)) (.neg (.mem (.var nBase) X))))

/-- `binOneForm X nBase` decides `binWordToNat (σ X) = 1`. -/
theorem sat_binOneForm (ρ : Nat → Nat) (σ : Nat → Word) (X nBase : Nat) :
    satSigmaB0 ρ σ (binOneForm X nBase) = decide (binWordToNat (σ X) = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [binOneForm, satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    satSigmaB0_imp, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Nat.not_lt, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  have hone : (1 : Nat) = binWordToNat [true] := rfl
  rw [hone, binWordToNat_eq_iff_bits]
  simp only [List.length_singleton]
  constructor
  · rintro ⟨⟨_, h0⟩, hall⟩ i hi
    cases i with
    | zero => exact h0
    | succ k =>
        have h1 : OracleCircuit.lookup [true] (k + 1) = false := rfl
        rw [h1]
        rcases Nat.lt_or_ge (k + 1) (σ X).length with hlt | hge
        · rcases hall (k + 1) hlt with hk0 | hfalse
          · omega
          · exact hfalse
        · unfold OracleCircuit.lookup; rw [List.getElem?_eq_none hge]; rfl
  · intro hbits
    have h0_eq : OracleCircuit.lookup (σ X) 0 = true := hbits 0 (by omega)
    have hlen_pos : 0 < (σ X).length := by
      rcases Nat.eq_zero_or_pos (σ X).length with hz | hp
      · exfalso
        have hnone : OracleCircuit.lookup (σ X) 0 = false := by
          unfold OracleCircuit.lookup; rw [List.getElem?_eq_none (by omega)]; rfl
        rw [hnone] at h0_eq; cases h0_eq
      · exact hp
    refine ⟨⟨decide_eq_true hlen_pos, h0_eq⟩, fun i hi => ?_⟩
    cases i with
    | zero => exact Or.inl (Nat.le_refl 0)
    | succ k =>
        right
        have hk := hbits (k + 1) (by omega)
        exact hk

private theorem and_congr_r {P Q R : Prop} (h : P → (Q ↔ R)) : (P ∧ Q) ↔ (P ∧ R) :=
  ⟨fun ⟨hp, hq⟩ => ⟨hp, (h hp).mp hq⟩, fun ⟨hp, hr⟩ => ⟨hp, (h hp).mpr hr⟩⟩

private theorem imp_congr_r {P Q R : Prop} (h : P → (Q ↔ R)) : (P → Q) ↔ (P → R) :=
  ⟨fun f hp => (h hp).mp (f hp), fun f hp => (h hp).mpr (f hp)⟩
private theorem ite_bool_val {α : Type} (b : Bool) (t e : α) : (if b = true then t else e) = cond b t e := by
  cases b <;> rfl

/-- Most-significant-differing-bit characterization of `a ≤ b` for `a, b < 2 ^ N`. -/
theorem le_iff_eq_or_msb_diff (N : Nat) : ∀ (a b : Nat), a < 2 ^ N → b < 2 ^ N →
    (a ≤ b ↔ a = b ∨ ∃ k < N, a.testBit k = false ∧ b.testBit k = true ∧
      ∀ j < N, k < j → a.testBit j = b.testBit j) := by
  induction N with
  | zero =>
      intro a b ha hb
      simp only [Nat.pow_zero] at ha hb
      have ha0 : a = 0 := Nat.lt_one_iff.mp ha
      have hb0 : b = 0 := Nat.lt_one_iff.mp hb
      subst ha0; subst hb0; exact ⟨fun _ => Or.inl rfl, fun _ => Nat.le_refl 0⟩
  | succ n ihN =>
      intro a b ha hb
      have ha_rec := sumPow2Bits_testBit_eq_of_lt (n + 1) a ha
      have hb_rec := sumPow2Bits_testBit_eq_of_lt (n + 1) b hb
      dsimp only [sumPow2Bits] at ha_rec hb_rec
      let a' := sumPow2Bits n (fun i => a.testBit i)
      let b' := sumPow2Bits n (fun i => b.testBit i)
      have ha'_lt : a' < 2 ^ n := sumPow2Bits_lt_two_pow n _
      have hb'_lt : b' < 2 ^ n := sumPow2Bits_lt_two_pow n _
      cases han : a.testBit n with
      | false =>
          cases hbn : b.testBit n with
          | false =>
              have ha_eq : a = a' := by rw [← ha_rec, ite_bool_val, han]; exact Nat.add_zero a'
              have hb_eq : b = b' := by rw [← hb_rec, ite_bool_val, hbn]; exact Nat.add_zero b'
              rw [ihN a b (ha_eq ▸ ha'_lt) (hb_eq ▸ hb'_lt)]
              refine or_congr Iff.rfl ⟨fun ⟨k, hk, h0, h1, hj⟩ =>
                  ⟨k, Nat.lt_succ_of_lt hk, h0, h1, fun j hj1 hj2 => ?_⟩,
                fun ⟨k, hk, h0, h1, hj⟩ => ?_⟩
              · rcases Nat.lt_or_ge j n with hjn | hge
                · exact hj j hjn hj2
                · obtain rfl : j = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hj1) hge; rw [han, hbn]
              · have hkn : k < n := by
                  rcases Nat.lt_or_ge k n with hlt | hge; exact hlt
                  obtain rfl : k = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) hge; rw [hbn] at h1; cases h1
                exact ⟨k, hkn, h0, h1, fun j hjn hj2 => hj j (Nat.lt_succ_of_lt hjn) hj2⟩
          | true =>
              have ha_eq : a = a' := by rw [← ha_rec, ite_bool_val, han]; exact Nat.add_zero a'
              have hb_eq : b = b' + 2 ^ n := by rw [← hb_rec, ite_bool_val, hbn]; rfl
              exact ⟨fun _ => Or.inr ⟨n, Nat.lt_succ_self n, han, hbn,
                  fun j hj1 hj2 => absurd (Nat.lt_of_lt_of_le hj2 (Nat.le_of_lt_succ hj1)) (Nat.lt_irrefl _)⟩,
                fun _ => Nat.le_trans (Nat.le_of_lt (ha_eq ▸ ha'_lt)) (hb_eq ▸ Nat.le_add_left _ _)⟩
      | true =>
          cases hbn : b.testBit n with
          | false =>
              have ha_eq : a = a' + 2 ^ n := by rw [← ha_rec, ite_bool_val, han]; rfl
              have hb_eq : b = b' := by rw [← hb_rec, ite_bool_val, hbn]; exact Nat.add_zero b'
              have hba : b < a := Nat.lt_of_lt_of_le (hb_eq ▸ hb'_lt) (ha_eq ▸ Nat.le_add_left _ _)
              refine ⟨fun hle => absurd hle (Nat.not_le.mpr hba), ?_⟩
              rintro (heq | ⟨k, hk, h0, _, hj⟩)
              · exact absurd heq (Nat.ne_of_gt hba)
              · rcases Nat.lt_or_ge k n with hkn | hge
                · have hjn := hj n (Nat.lt_succ_self n) hkn; rw [han, hbn] at hjn; cases hjn
                · obtain rfl : k = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) hge; rw [han] at h0; cases h0
          | true =>
              have ha_eq : a = a' + 2 ^ n := by rw [← ha_rec, ite_bool_val, han]; rfl
              have hb_eq : b = b' + 2 ^ n := by rw [← hb_rec, ite_bool_val, hbn]; rfl
              have hbit_a : ∀ i < n, a'.testBit i = a.testBit i := fun i hi => testBit_sumPow2Bits_lt _ hi
              have hbit_b : ∀ i < n, b'.testBit i = b.testBit i := fun i hi => testBit_sumPow2Bits_lt _ hi
              have hle_iff : a ≤ b ↔ a' ≤ b' := ha_eq ▸ hb_eq ▸ Nat.add_le_add_iff_right
              have heq_iff : a = b ↔ a' = b' := ha_eq ▸ hb_eq ▸ Nat.add_right_cancel_iff
              rw [hle_iff, ihN a' b' ha'_lt hb'_lt, ← heq_iff]
              refine or_congr Iff.rfl ⟨fun ⟨k, hk, h0, h1, hj⟩ => ?_, fun ⟨k, hk, h0, h1, hj⟩ => ?_⟩
              · rw [hbit_a k hk] at h0; rw [hbit_b k hk] at h1
                refine ⟨k, Nat.lt_succ_of_lt hk, h0, h1, fun j hj1 hj2 => ?_⟩
                rcases Nat.lt_or_ge j n with hjn | hge
                · rw [← hbit_a j hjn, ← hbit_b j hjn]; exact hj j hjn hj2
                · obtain rfl : j = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hj1) hge; rw [han, hbn]
              · have hkn : k < n := by
                  rcases Nat.lt_or_ge k n with hlt | hge; exact hlt
                  obtain rfl : k = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) hge; rw [han] at h0; cases h0
                refine ⟨k, hkn, by rw [hbit_a k hkn]; exact h0, by rw [hbit_b k hkn]; exact h1,
                  fun j hjn hj2 => ?_⟩
                rw [hbit_a j hjn, hbit_b j hjn]; exact hj j (Nat.lt_succ_of_lt hjn) hj2

/-- `Σ^B_0` formula asserting `binWordToNat (σ X) ≤ binWordToNat (σ Y)` (uses `nBase, nBase + 1`). -/
def binLeForm (X Y nBase : Nat) : SigmaB0Form :=
  let N := NumTerm.add (.len X) (.len Y)
  let k := nBase
  let j := nBase + 1
  .or (binEqForm X Y nBase)
    (.bEx k N
      (.and (.and (.neg (.mem (.var k) X)) (.mem (.var k) Y))
        (.bAll j N (.imp (.lt (.var k) (.var j)) (.iff (.mem (.var j) X) (.mem (.var j) Y))))))

/-- `binLeForm X Y nBase` decides `binWordToNat (σ X) ≤ binWordToNat (σ Y)`. -/
theorem sat_binLeForm (ρ : Nat → Nat) (σ : Nat → Word) (X Y nBase : Nat) :
    satSigmaB0 ρ σ (binLeForm X Y nBase) =
      decide (binWordToNat (σ X) ≤ binWordToNat (σ Y)) := by
  apply Bool.eq_iff_iff.mpr
  let N := (σ X).length + (σ Y).length
  have ha : binWordToNat (σ X) < 2 ^ N :=
    Nat.lt_of_lt_of_le (binWordToNat_lt_two_pow (σ X))
      (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_right _ _))
  have hb : binWordToNat (σ Y) < 2 ^ N :=
    Nat.lt_of_lt_of_le (binWordToNat_lt_two_pow (σ Y))
      (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_left _ _))
  rw [decide_eq_true_eq, le_iff_eq_or_msb_diff N _ _ ha hb]
  dsimp only [binLeForm]
  rw [satSigmaB0, Bool.or_eq_true, sat_binEqForm, decide_eq_true_eq]
  refine or_congr Iff.rfl ?_
  simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, satSigmaB0_imp, satSigmaB0_iff, Bool.or_eq_true, beq_iff_eq,
    NumTerm.eval, NumTerm.evalLen]
  apply exists_congr; intro k
  have hk_ne : nBase ≠ nBase + 1 := by omega
  simp only [updateEnv_same, ← testBit_binWordToNat]
  constructor
  · rintro ⟨hk, ⟨h0, h1⟩, hj⟩
    refine ⟨hk, h0, h1, fun j hjN hkj => ?_⟩
    have h := hj j hjN
    rw [updateEnv_ne _ _ hk_ne, updateEnv_same] at h
    rcases h with hnot | heq
    · rw [decide_eq_false_iff_not] at hnot; exact absurd hkj hnot
    · exact heq
  · rintro ⟨hk, h0, h1, hj⟩
    refine ⟨hk, ⟨h0, h1⟩, fun j hjN => ?_⟩
    rw [updateEnv_ne _ _ hk_ne, updateEnv_same]
    rcases Nat.lt_or_ge k j with hkj | hge
    · exact Or.inr (hj j hjN hkj)
    · exact Or.inl (decide_eq_false (Nat.not_lt.mpr hge))

/-- `Σ^B_0` Characterization of `bitLen v` from bit tests below `B` (`bitLen v ≤ B`). -/
theorem bitLen_eq_iff_max_true_bit {v B m : Nat} (hB : bitLen v ≤ B) :
    m = bitLen v ↔
      (m = 0 ∧ ∀ k < B, v.testBit k = false) ∨
      (∃ k < B, m = k + 1 ∧ v.testBit k = true ∧ ∀ j < B, k < j → v.testBit j = false) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv_pos
  · rw [bitLen_zero]
    constructor
    · intro hm; left; refine ⟨hm, fun k _ => ?_⟩
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.zero_div, Nat.zero_mod]; rfl
    · rintro (⟨hm, _⟩ | ⟨k, _, _, htk, _⟩)
      · exact hm
      · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.zero_div, Nat.zero_mod] at htk
        exact Bool.noConfusion htk
  · have hv_ne : v ≠ 0 := by omega
    have hbl_pos : 1 ≤ bitLen v := by rw [bitLen_pos hv_ne]; omega
    let p := bitLen v - 1
    have hp_lt_B : p < B := by omega
    have hp_true : v.testBit p = true := by
      have hlow : 2 ^ p ≤ v := two_pow_bitLen_pred_le hv_ne
      have hhigh : v < 2 ^ (p + 1) := by
        rw [show p + 1 = bitLen v by omega]; exact lt_two_pow_bitLen v
      have hdiv : v / 2 ^ p = 1 := by
        have hv_eq : v = (v - 2 ^ p) + 2 ^ p := by omega
        have hr_lt : v - 2 ^ p < 2 ^ p := by omega
        rw [hv_eq]; exact div_pow_two_of_lt hr_lt
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; rfl
    have hp_above : ∀ j : Nat, p < j → v.testBit j = false := fun j hj => by
      have hlt : v < 2 ^ j :=
        Nat.lt_of_lt_of_le (lt_two_pow_bitLen v) (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
    constructor
    · intro hm; right
      exact ⟨p, hp_lt_B, by omega, hp_true, fun j _ hj => hp_above j hj⟩
    · rintro (⟨_, hall⟩ | ⟨k, _, hm, htk, hj⟩)
      · have hf := hall p hp_lt_B; rw [hp_true] at hf; cases hf
      · rcases Nat.lt_or_ge k p with hkp | hge
        · have hf := hj p hp_lt_B hkp; rw [hp_true] at hf; cases hf
        · rcases Nat.lt_or_ge p k with hpk | hle
          · have hf := hp_above k hpk; rw [htk] at hf; cases hf
          · omega

/-- Generic `Σ^B_0` formula asserting `tM` equals `0` (if `pred` is false below `tB`) or `k + 1`
for the maximum `k < tB` satisfying `pred` (uses number vars `nBase, nBase + 1`). -/
def maxBitLenPredForm (tB tM : NumTerm) (pred : NumTerm → SigmaB0Form) (nBase : Nat) :
    SigmaB0Form :=
  let k := nBase
  let j := nBase + 1
  .or
    (.and (.eq tM .zero) (.bAll k tB (.neg (pred (.var k)))))
    (.bEx k tB
      (.and (.eq tM (.add (.var k) .one))
        (.and (pred (.var k))
          (.bAll j tB (.imp (.lt (.var k) (.var j)) (.neg (pred (.var j))))))))

/-- `maxBitLenPredForm` characterizes `tM.eval ρ σ = bitLen v` whenever `pred` evaluates `v.testBit`
and `tB.maxVar < nBase`, `tM.maxVar < nBase`, `bitLen v ≤ tB.eval ρ σ`. -/
theorem sat_maxBitLenPredForm_iff {ρ : Nat → Nat} {σ : Nat → Word}
    {tB tM : NumTerm} {pred : NumTerm → SigmaB0Form} {nBase v : Nat}
    (htB : tB.maxVar < nBase) (htM : tM.maxVar < nBase)
    (hB : bitLen v ≤ tB.eval ρ σ)
    (hpred : ∀ (ρ' : Nat → Nat) (u : NumTerm), u.maxVar < nBase + 2 →
      satSigmaB0 ρ' σ (pred u) = v.testBit (u.eval ρ' σ)) :
    satSigmaB0 ρ σ (maxBitLenPredForm tB tM pred nBase) =
      decide (tM.eval ρ σ = bitLen v) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, bitLen_eq_iff_max_true_bit hB]
  dsimp only [maxBitLenPredForm]
  simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.not_eq_true', satSigmaB0_imp, decide_eq_true_eq,
    decide_eq_false_iff_not, Nat.not_lt]
  apply or_congr
  · refine and_congr_r fun _ => forall_congr' fun k => imp_congr_r fun _ => ?_
    rw [hpred _ (.var nBase) (by dsimp [NumTerm.maxVar]; omega)]
    simp [NumTerm.eval, NumTerm.evalLen]
  · apply exists_congr; intro k
    refine and_congr_r fun _ => ?_
    have hm_eq : tM.eval (updateEnv ρ nBase k) σ = tM.eval ρ σ :=
      eval_update_fresh nBase k ρ σ tM htM
    have hb_eq : tB.eval (updateEnv ρ nBase k) σ = tB.eval ρ σ :=
      eval_update_fresh nBase k ρ σ tB htB
    have hk_eval : (NumTerm.add (.var nBase) .one).eval (updateEnv ρ nBase k) σ = k + 1 := by
      simp [NumTerm.eval, NumTerm.evalLen]
    rw [hm_eq, hb_eq, hk_eval]
    refine and_congr_r fun _ => ?_
    rw [hpred _ (.var nBase) (by dsimp [NumTerm.maxVar]; omega)]
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    refine and_congr_r fun _ => forall_congr' fun j => imp_congr_r fun _ => ?_
    have hne : nBase ≠ nBase + 1 := by omega
    rw [hpred _ (.var (nBase + 1)) (by dsimp [NumTerm.maxVar]; omega)]
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hne, updateEnv_same]
    exact ⟨fun h hkj => by rcases h with hle | hf; omega; exact hf,
           fun h => by rcases Nat.lt_or_ge k j with hkj | hge; exact Or.inr (h hkj); exact Or.inl hge⟩

/-- `Σ^B_0` formula asserting `tM` equals `bitLen (binWordToNat (σ X))` (uses `nBase, nBase + 1`). -/
def isBinBitLenForm (X : Nat) (tM : NumTerm) (nBase : Nat) : SigmaB0Form :=
  maxBitLenPredForm (.len X) tM (fun u => .mem u X) nBase

/-- `isBinBitLenForm X tM nBase` decides `tM.eval ρ σ = bitLen (binWordToNat (σ X))` whenever
`tM.maxVar < nBase`. -/
theorem sat_isBinBitLenForm (ρ : Nat → Nat) (σ : Nat → Word) (X : Nat) (tM : NumTerm)
    (nBase : Nat) (htM : tM.maxVar < nBase) :
    satSigmaB0 ρ σ (isBinBitLenForm X tM nBase) =
      decide (tM.eval ρ σ = bitLen (binWordToNat (σ X))) :=
  sat_maxBitLenPredForm_iff (by dsimp [NumTerm.maxVar]; omega) htM
    (bitLen_binWordToNat_le (σ X))
    (fun ρ' u _ => by dsimp only [satSigmaB0]; rw [testBit_binWordToNat])

/-! #### `Σ^B_0` Bit-Extraction Graph for `S11Code` (`s11CodeLenBound`, `s11CodeBitForm`) -/

/-- Explicit `NumTerm` upper bound on `bitLen (c.eval env)` when `env i = binWordToNat (σ (strMap i))`. -/
def s11CodeLenBound {ctx : Nat} (strMap : Fin ctx → Nat) : S11Code ctx → NumTerm
  | .cvar i => .len (strMap i)
  | .zero => .zero
  | .one => .one
  | .two => .add .one .one
  | .s0 c => .add (s11CodeLenBound strMap c) .one
  | .s1 c => .add (s11CodeLenBound strMap c) .one
  | .half c => s11CodeLenBound strMap c
  | .smash c₁ c₂ => .add (.mul (s11CodeLenBound strMap c₁) (s11CodeLenBound strMap c₂)) .one

/-- `(s11CodeLenBound strMap c).maxVar = 0` because it contains only `.len`, `.zero`, `.one`, `+`, `*`. -/
@[simp] theorem maxVar_s11CodeLenBound {ctx : Nat} (strMap : Fin ctx → Nat) :
    ∀ c : S11Code ctx, (s11CodeLenBound strMap c).maxVar = 0
  | .cvar _ | .zero | .one => rfl
  | .two => rfl
  | .s0 c | .s1 c => by
      dsimp only [s11CodeLenBound, NumTerm.maxVar]
      rw [maxVar_s11CodeLenBound strMap c]; rfl
  | .half c => maxVar_s11CodeLenBound strMap c
  | .smash c₁ c₂ => by
      dsimp only [s11CodeLenBound, NumTerm.maxVar]
      rw [maxVar_s11CodeLenBound strMap c₁, maxVar_s11CodeLenBound strMap c₂]; rfl

/-- `(s11CodeLenBound strMap c).eval` depends only on `σ` (independent of `ρ`). -/
theorem eval_s11CodeLenBound_congr_num {ctx : Nat} (strMap : Fin ctx → Nat)
    (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word) (c : S11Code ctx) (h0 : 0 < 1) :
    (s11CodeLenBound strMap c).eval ρ₁ σ = (s11CodeLenBound strMap c).eval ρ₂ σ := by
  have _ := h0
  induction c with
  | cvar _ | zero | one | two => rfl
  | s0 c ih | s1 c ih => exact congrArg (· + 1) ih
  | half c ih => exact ih
  | smash c₁ c₂ ih1 ih2 => exact congrArg (· + 1) (congrArg₂ (· * ·) ih1 ih2)

/-- `bitLen (c.eval env) ≤ (s11CodeLenBound strMap c).eval ρ σ` when `env i = binWordToNat (σ (strMap i))`. -/
theorem bitLen_le_s11CodeLenBound {ctx : Nat} (strMap : Fin ctx → Nat)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ c : S11Code ctx,
      bitLen (c.eval (fun i => binWordToNat (σ (strMap i)))) ≤
        (s11CodeLenBound strMap c).eval ρ σ
  | .cvar i => bitLen_binWordToNat_le (σ (strMap i))
  | .zero => by rw [S11Code.eval, bitLen_zero]; exact Nat.zero_le _
  | .one => by rw [S11Code.eval, bitLen_one]; exact Nat.le_refl 1
  | .two => by rw [S11Code.eval, bitLen_two]; exact Nat.le_refl 2
  | .s0 c => Nat.le_trans (bitLen_s0_le _)
      (Nat.add_le_add_right (bitLen_le_s11CodeLenBound strMap ρ σ c) 1)
  | .s1 c => by
      dsimp only [S11Code.eval, s11CodeLenBound, NumTerm.eval, NumTerm.evalLen]
      rw [bitLen_s1]
      exact Nat.add_le_add_right (bitLen_le_s11CodeLenBound strMap ρ σ c) 1
  | .half c => by
      dsimp only [S11Code.eval, s11CodeLenBound]
      rw [bitLen_div_two]
      have h := bitLen_le_s11CodeLenBound strMap ρ σ c
      omega
  | .smash c₁ c₂ => by
      dsimp only [S11Code.eval, s11CodeLenBound, NumTerm.eval, NumTerm.evalLen]
      rw [bitLen_smash]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul (bitLen_le_s11CodeLenBound strMap ρ σ c₁)
          (bitLen_le_s11CodeLenBound strMap ρ σ c₂)) 1

/-- Pure `Σ^B_0` bit-extraction formula `(c.eval env).testBit (tIdx.eval ρ σ) = true`. -/
def s11CodeBitForm {ctx : Nat} (strMap : Fin ctx → Nat) :
    S11Code ctx → NumTerm → Nat → SigmaB0Form
  | .cvar i, tIdx, _ => .mem tIdx (strMap i)
  | .zero, _, _ => .const false
  | .one, tIdx, _ => .eq tIdx .zero
  | .two, tIdx, _ => .eq tIdx .one
  | .s0 c, tIdx, nBase =>
      .bEx nBase tIdx
        (.and (.eq (.add (.var nBase) .one) tIdx)
          (s11CodeBitForm strMap c (.var nBase) (nBase + 1)))
  | .s1 c, tIdx, nBase =>
      .or (.eq tIdx .zero)
        (.bEx nBase tIdx
          (.and (.eq (.add (.var nBase) .one) tIdx)
            (s11CodeBitForm strMap c (.var nBase) (nBase + 1))))
  | .half c, tIdx, nBase =>
      s11CodeBitForm strMap c (.add tIdx .one) nBase
  | .smash c₁ c₂, tIdx, nBase =>
      let m₁ := nBase
      let m₂ := nBase + 1
      let b₁ := s11CodeLenBound strMap c₁
      let b₂ := s11CodeLenBound strMap c₂
      .bEx m₁ (.add b₁ .one)
        (.and
          (maxBitLenPredForm b₁ (.var m₁)
            (fun u => s11CodeBitForm strMap c₁ u (nBase + 4)) (nBase + 2))
          (.bEx m₂ (.add b₂ .one)
            (.and
              (maxBitLenPredForm b₂ (.var m₂)
                (fun u => s11CodeBitForm strMap c₂ u (nBase + 4)) (nBase + 2))
              (.eq tIdx (.mul (.var m₁) (.var m₂))))))

/-- Collapse a bounded number quantifier `.bEx v (.add tB .one) (.and G body)` with unique witness `V`. -/
theorem sat_bEx_unique_val {ρ : Nat → Nat} {σ : Nat → Word} {v V : Nat}
    {tB : NumTerm} {guard body : SigmaB0Form}
    (htB : V ≤ tB.eval ρ σ)
    (hg : ∀ u, satSigmaB0 (updateEnv ρ v u) σ guard = decide (u = V)) :
    satSigmaB0 ρ σ (.bEx v (.add tB .one) (.and guard body)) =
      satSigmaB0 (updateEnv ρ v V) σ body := by
  apply Bool.eq_iff_iff.mpr
  simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, hg,
    decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen]
  dsimp only [NumTerm.eval] at htB
  exact ⟨fun ⟨_, _, rfl, hb⟩ => hb, fun hb => ⟨V, by omega, rfl, hb⟩⟩

private theorem testBit_two_pow_eq (p j : Nat) : (2 ^ p).testBit j = decide (j = p) := by
  rcases Nat.lt_or_ge j p with hlt | hge
  · have hd : 2 ^ p = (2 * 2 ^ (p - j - 1)) * 2 ^ j := by
      rw [Nat.mul_comm 2 (2 ^ (p - j - 1)), ← Nat.pow_succ,
        show (p - j - 1).succ = p - j by omega, Nat.mul_comm, ← Nat.pow_add,
        show j + (p - j) = p by omega]
    rw [Nat.testBit_eq_decide_div_mod_eq, hd, Nat.mul_div_cancel _ (Nat.two_pow_pos j), Nat.mul_mod_right]
    exact (decide_eq_false (Nat.ne_of_lt hlt)).symm
  · rcases Nat.lt_or_ge p j with hgt | hle
    · have hpow : 2 ^ p < 2 ^ j := by clear hge; induction hgt with
        | refl => rw [Nat.pow_succ]; have := Nat.two_pow_pos p; omega
        | @step m _ ih => exact Nat.lt_trans ih (by rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow, Nat.zero_mod]
      exact (decide_eq_false (Nat.ne_of_gt hgt)).symm
    · obtain rfl : j = p := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_self (Nat.two_pow_pos j)]
      exact (decide_eq_true rfl).symm

/-- Exact semantic correctness of `s11CodeBitForm` whenever `0 < nBase` and `tIdx.maxVar < nBase`. -/
theorem sat_s11CodeBitForm {ctx : Nat} (strMap : Fin ctx → Nat) (σ : Nat → Word)
    (c : S11Code ctx) : ∀ (ρ : Nat → Nat) (tIdx : NumTerm) (nBase : Nat),
      0 < nBase → tIdx.maxVar < nBase →
      satSigmaB0 ρ σ (s11CodeBitForm strMap c tIdx nBase) =
        (c.eval (fun i => binWordToNat (σ (strMap i)))).testBit (tIdx.eval ρ σ) := by
  induction c with
  | cvar i =>
      intro ρ tIdx _ _ _
      dsimp only [s11CodeBitForm, satSigmaB0, S11Code.eval]; rw [testBit_binWordToNat]
  | zero =>
      intro ρ tIdx _ _ _
      dsimp only [s11CodeBitForm, satSigmaB0, S11Code.eval]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.zero_div, Nat.zero_mod]; rfl
  | one =>
      intro ρ tIdx _ _ _
      change decide (tIdx.eval ρ σ = 0) = (2 ^ 0).testBit (tIdx.eval ρ σ)
      exact (testBit_two_pow_eq 0 (tIdx.eval ρ σ)).symm
  | two =>
      intro ρ tIdx _ _ _
      change decide (tIdx.eval ρ σ = 1) = (2 ^ 1).testBit (tIdx.eval ρ σ)
      exact (testBit_two_pow_eq 1 (tIdx.eval ρ σ)).symm
  | s0 c ih =>
      intro ρ tIdx nBase _ ht
      dsimp only [s11CodeBitForm, satSigmaB0, S11Code.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      cases hj : tIdx.eval ρ σ with
      | zero =>
          exact ⟨fun ⟨_, hx, _⟩ => absurd hx (Nat.not_lt_zero _), fun h => by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, Nat.mul_mod_right] at h; cases h⟩
      | succ k =>
          rw [Nat.testBit_succ, Nat.mul_div_right _ Nat.zero_lt_two]
          constructor
          · rintro ⟨p, _, hp_eq, hbit⟩
            rw [eval_update_fresh nBase p ρ σ tIdx ht, hj] at hp_eq
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hp_eq; rw [updateEnv_same] at hp_eq
            obtain rfl := Nat.succ.inj hp_eq
            rw [ih _ (.var nBase) (nBase + 1) (by omega) (by dsimp only [NumTerm.maxVar]; omega)] at hbit
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hbit; rw [updateEnv_same] at hbit; exact hbit
          · intro hbit; refine ⟨k, Nat.lt_succ_self k, ?_, ?_⟩
            · rw [eval_update_fresh nBase k ρ σ tIdx ht, hj]
              dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
            · rw [ih _ (.var nBase) (nBase + 1) (by omega) (by dsimp only [NumTerm.maxVar]; omega)]
              dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; exact hbit
  | s1 c ih =>
      intro ρ tIdx nBase _ ht
      dsimp only [s11CodeBitForm, satSigmaB0, S11Code.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      cases hj : tIdx.eval ρ σ with
      | zero =>
          have h0 : (2 * c.eval (fun i => binWordToNat (σ (strMap i))) + 1).testBit 0 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, Nat.mul_add_mod]; rfl
          rw [h0]; exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
      | succ k =>
          have hsucc : (2 * c.eval (fun i => binWordToNat (σ (strMap i))) + 1).testBit (k + 1) =
              (c.eval (fun i => binWordToNat (σ (strMap i)))).testBit k := by
            rw [Nat.testBit_succ, show (2 * c.eval (fun i => binWordToNat (σ (strMap i))) + 1) / 2 =
                c.eval (fun i => binWordToNat (σ (strMap i))) by omega]
          rw [hsucc, show NumTerm.zero.eval ρ σ = 0 from rfl]
          constructor
          · rintro (h0 | ⟨p, _, hp_eq, hbit⟩)
            · exact False.elim (Nat.succ_ne_zero k h0)
            · rw [eval_update_fresh nBase p ρ σ tIdx ht, hj] at hp_eq
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hp_eq; rw [updateEnv_same] at hp_eq
              obtain rfl := Nat.succ.inj hp_eq
              rw [ih _ (.var nBase) (nBase + 1) (by omega) (by dsimp only [NumTerm.maxVar]; omega)] at hbit
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hbit; rw [updateEnv_same] at hbit; exact hbit
          · intro hbit; right; refine ⟨k, Nat.lt_succ_self k, ?_, ?_⟩
            · rw [eval_update_fresh nBase k ρ σ tIdx ht, hj]
              dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
            · rw [ih _ (.var nBase) (nBase + 1) (by omega) (by dsimp only [NumTerm.maxVar]; omega)]
              dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; exact hbit
  | half c ih =>
      intro ρ tIdx nBase hpos ht
      dsimp only [s11CodeBitForm]
      rw [ih ρ (.add tIdx .one) nBase hpos (by dsimp [NumTerm.maxVar]; omega)]
      dsimp only [S11Code.eval, NumTerm.eval, NumTerm.evalLen]; rw [Nat.testBit_succ]
  | smash c₁ c₂ ih1 ih2 =>
      intro ρ tIdx nBase _ ht
      dsimp only [s11CodeBitForm, S11Code.eval]; unfold smash; rw [testBit_two_pow_eq]
      rw [sat_bEx_unique_val (V := bitLen (c₁.eval (fun i => binWordToNat (σ (strMap i)))))
        (bitLen_le_s11CodeLenBound strMap ρ σ c₁) (fun u => by
          rw [sat_maxBitLenPredForm_iff (by rw [maxVar_s11CodeLenBound]; omega)
            (by dsimp [NumTerm.maxVar]; omega) (bitLen_le_s11CodeLenBound strMap _ σ c₁)
            (fun ρ' w hw => ih1 ρ' w (nBase + 4) (by omega) hw)]
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same])]
      rw [sat_bEx_unique_val (V := bitLen (c₂.eval (fun i => binWordToNat (σ (strMap i)))))
        (bitLen_le_s11CodeLenBound strMap _ σ c₂) (fun u => by
          rw [sat_maxBitLenPredForm_iff (by rw [maxVar_s11CodeLenBound]; omega)
            (by dsimp [NumTerm.maxVar]; omega) (bitLen_le_s11CodeLenBound strMap _ σ c₂)
            (fun ρ' w hw => ih2 ρ' w (nBase + 4) (by omega) hw)]
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same])]
      apply Bool.eq_iff_iff.mpr; simp only [satSigmaB0, decide_eq_true_eq]
      rw [eval_update_fresh (nBase + 1) _ _ σ tIdx (by omega), eval_update_fresh nBase _ ρ σ tIdx ht]
      have hne : nBase ≠ nBase + 1 := by omega
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [updateEnv_ne _ _ hne, updateEnv_same, updateEnv_same]

/-! #### Full `S¹₂ → V¹` Backward Translation (`pv1FuncEval` & `rsuvToTwoSorted`) -/
/-- Encode a natural number literal `n` as a closed first-sort `NumTerm`. -/
def natConstNumTerm : Nat → NumTerm
  | 0 => .zero
  | n + 1 => .add (natConstNumTerm n) .one
private theorem evalLen_natConstNumTerm (ρ L : Nat → Nat) : ∀ n, (natConstNumTerm n).evalLen ρ L = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (evalLen_natConstNumTerm ρ L n)
private theorem maxVar_natConstNumTerm : ∀ n, (natConstNumTerm n).maxVar = 0
  | 0 => rfl
  | n + 1 => by dsimp [natConstNumTerm, NumTerm.maxVar]; rw [maxVar_natConstNumTerm n]; rfl
/-- Raise a first-sort `NumTerm` `t` to a constant natural-number power `d`. -/
def powNumTerm (t : NumTerm) : Nat → NumTerm
  | 0 => .one
  | d + 1 => .mul (powNumTerm t d) t
private theorem evalLen_powNumTerm (ρ L : Nat → Nat) (t : NumTerm) :
    ∀ d, (powNumTerm t d).evalLen ρ L = (t.evalLen ρ L) ^ d
  | 0 => rfl
  | d + 1 => by dsimp [powNumTerm, NumTerm.evalLen]; rw [evalLen_powNumTerm ρ L t d, Nat.pow_succ]
private theorem maxVar_powNumTerm (t : NumTerm) (ht : t.maxVar = 0) : ∀ d, (powNumTerm t d).maxVar = 0
  | 0 => rfl
  | d + 1 => by dsimp [powNumTerm, NumTerm.maxVar]; rw [maxVar_powNumTerm t ht d, ht]; rfl
/-- Translate a `PolyBound` `p` into a `NumTerm` computing `p.eval (tM.eval ρ σ)`. -/
def polyBoundNumTerm (p : PolyBound) (tM : NumTerm) : NumTerm :=
  .mul (natConstNumTerm p.coeff) (powNumTerm (.add tM .one) p.deg)
/-- `(polyBoundNumTerm p tM).eval ρ σ = p.eval (tM.eval ρ σ)`. -/
@[simp] theorem eval_polyBoundNumTerm (p : PolyBound) (tM : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    (polyBoundNumTerm p tM).eval ρ σ = p.eval (tM.eval ρ σ) := by
  dsimp only [polyBoundNumTerm, PolyBound.eval, NumTerm.eval, NumTerm.evalLen]
  rw [evalLen_natConstNumTerm, evalLen_powNumTerm]; rfl
/-- `maxVar` of `polyBoundNumTerm p tM` is `0` whenever `tM.maxVar = 0`. -/
theorem maxVar_polyBoundNumTerm (p : PolyBound) (tM : NumTerm) (hM : tM.maxVar = 0) :
    (polyBoundNumTerm p tM).maxVar = 0 := by
  dsimp [polyBoundNumTerm, NumTerm.maxVar]
  rw [maxVar_natConstNumTerm, maxVar_powNumTerm _ (by dsimp [NumTerm.maxVar]; rw [hM]; rfl)]; rfl
/-- Sum of string lengths `∑_{i < k} |X_{inVars i}|`, dominating `maxBitLen`. -/
def sumInputLens : ∀ {k : Nat}, (Fin k → Nat) → NumTerm
  | 0, _ => .zero
  | _ + 1, vs => .add (.len (vs 0)) (sumInputLens (fun j => vs j.succ))
/-- `sumInputLens vs` contains no number variables (`maxVar = 0`). -/
theorem maxVar_sumInputLens : ∀ {k : Nat} (vs : Fin k → Nat), (sumInputLens vs).maxVar = 0
  | 0, _ => rfl
  | _ + 1, _ => by dsimp [sumInputLens, NumTerm.maxVar]; rw [maxVar_sumInputLens]; rfl
/-- `maxBitLen` of decoded string arguments is bounded by `sumInputLens`. -/
theorem maxBitLen_le_sumInputLens : ∀ {k : Nat} (vs : Fin k → Nat) (ρ : Nat → Nat) (σ : Nat → Word),
    maxBitLen (fun i => binWordToNat (σ (vs i))) ≤ (sumInputLens vs).eval ρ σ
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, vs, ρ, σ => Nat.max_le.mpr
      ⟨Nat.le_trans (bitLen_binWordToNat_le _) (Nat.le_add_right _ _),
       Nat.le_trans (maxBitLen_le_sumInputLens (fun j => vs j.succ) ρ σ) (Nat.le_add_left _ _)⟩
/-- Any `Word` of length `L` with binary value `V` equals `padBinWord L V`. -/
theorem eq_padBinWord_of_binWordToNat {L V : Nat} {w : Word}
    (hlen : w.length = L) (hval : binWordToNat w = V) : w = padBinWord L V := by
  rw [← tab_lookup_self w, hlen]
  exact tab_congr L _ _ fun i _ => by rw [← testBit_binWordToNat, hval]

private theorem soSat_exStr_unique_bin {ρ : Nat → Nat} {σ : Nat → Word} {Z V : Nat}
    {tL : NumTerm} {graph body : SOForm} (hV : bitLen V ≤ tL.eval ρ σ)
    (hg : ∀ w : Word, w.length = tL.eval ρ σ → (SOSat ρ (updateEnv σ Z w) graph ↔ binWordToNat w = V)) :
    SOSat ρ σ (.exStr Z tL (.and graph body)) ↔
      SOSat ρ (updateEnv σ Z (padBinWord (tL.eval ρ σ) V)) body :=
  ⟨fun ⟨w, hw, hgr, hbd⟩ => by rwa [eq_padBinWord_of_binWordToNat hw ((hg w hw).mp hgr)] at hbd,
   fun hbd => ⟨_, length_padBinWord _ _,
     (hg _ (length_padBinWord _ _)).mpr (binWordToNat_padBinWord hV), hbd⟩⟩

private theorem testBit_succ_eq_xor_all : ∀ (j x : Nat),
    (x + 1).testBit j = xor (x.testBit j) ((List.range j).all (fun k => x.testBit k))
  | 0, x => by
      rw [List.range_zero, List.all_nil, Bool.xor_true, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, Nat.div_one]
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · rw [h0, show (x + 1) % 2 = 1 by omega]; rfl
      · rw [h1, show (x + 1) % 2 = 0 by omega]; rfl
  | j + 1, x => by
      rw [Nat.testBit_succ, Nat.testBit_succ, List.range_succ_eq_map, List.all_cons, List.all_map]
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · rw [show x.testBit 0 = false by rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, h0]; rfl,
          Bool.false_and, Bool.xor_false, show (x + 1) / 2 = x / 2 by omega]
      · rw [show x.testBit 0 = true by rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, h1]; rfl,
          Bool.true_and, show (x + 1) / 2 = x / 2 + 1 by omega, testBit_succ_eq_xor_all j (x / 2)]
        exact congrArg (xor _) (congrArg (List.all _) (funext fun k => (Nat.testBit_succ x k).symm))

/-- `Σ^B_0` binary counter table `C` of dimensions `(L + 1) × L` (`L = |Z| + 1`), storing
`padBinWord L r` in row `r` (`0 ≤ r ≤ L`). -/
def isCounterTableForm (C Z nBase : Nat) : SigmaB0Form :=
  let tL := NumTerm.add (.len Z) .one
  let r := nBase; let j := nBase + 1; let k := nBase + 2
  .and (.bAll j tL (.neg (.mem (.var j) C)))
    (.bAll r tL (.bAll j tL
      (.iff (.mem (.add (.mul (.add (.var r) .one) tL) (.var j)) C)
        (SigmaB0Form.xorForm (.mem (.add (.mul (.var r) tL) (.var j)) C)
          (.bAll k (.var j) (.mem (.add (.mul (.var r) tL) (.var k)) C))))))

/-- Canonical `(L + 1) × L` binary counter table word storing `padBinWord L r` in row `r`. -/
def counterTableWord (L : Nat) : Word := tab ((L + 1) * L) (fun idx => (idx / L).testBit (idx % L))
/-- Quotient and remainder of row-major index `r * L + j` when `j < L`. -/
theorem div_mod_row_col {L r j : Nat} (hj : j < L) :
    (r * L + j) / L = r ∧ (r * L + j) % L = j := by
  have hL : 0 < L := by omega
  rw [Nat.mul_comm r L]
  exact ⟨by rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hj, Nat.add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
/-- Row-major index bound `r * L + j < (L + 1) * L` when `r ≤ L` and `j < L`. -/
theorem row_col_lt {L r j : Nat} (hr : r ≤ L) (hj : j < L) : r * L + j < (L + 1) * L := by
  have h1 : (r + 1) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1; omega
/-- Existence and uniqueness of the binary counter table satisfying `isCounterTableForm`. -/
theorem counterTableWord_spec (ρ : Nat → Nat) (σ : Nat → Word) (C Z nBase : Nat) (hZC : Z ≠ C) :
    let L := (σ Z).length + 1
    (counterTableWord L).length = (L + 1) * L ∧
    satSigmaB0 ρ (updateEnv σ C (counterTableWord L)) (isCounterTableForm C Z nBase) = true ∧
    ∀ w : Word, w.length = (L + 1) * L →
      satSigmaB0 ρ (updateEnv σ C w) (isCounterTableForm C Z nBase) = true →
      ∀ r ≤ L, ∀ j < L, OracleCircuit.lookup w (r * L + j) = r.testBit j := by
  intro L
  have hne01 : nBase ≠ nBase + 1 := by omega
  have hne02 : nBase ≠ nBase + 2 := by omega
  refine ⟨tab_length _ _, ?_, ?_⟩
  · dsimp only [isCounterTableForm]
    simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      satSigmaB0_iff, satSigmaB0_xorForm, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
      updateEnv_ne _ _ hZC, updateEnv_same]
    refine ⟨fun j hj => ?_, fun r hr j hj => ?_⟩
    · have hjL : j < L := hj
      have hj_lt : j < (L + 1) * L := by simpa using row_col_lt (Nat.zero_le L) hjL
      dsimp only [counterTableWord]
      rw [lookup_tab, decide_eq_true hj_lt, Bool.true_and, Nat.div_eq_of_lt hjL, Nat.mod_eq_of_lt hjL]
      simp [Nat.testBit_eq_decide_div_mod_eq]
    · rw [updateEnv_ne _ _ hne01, updateEnv_same]
      have hrL : r < L := hr; have hjL : j < L := hj
      obtain ⟨hd1, hm1⟩ := div_mod_row_col (r := r + 1) hjL
      obtain ⟨hd0, hm0⟩ := div_mod_row_col (r := r) hjL
      dsimp only [counterTableWord]
      rw [lookup_tab, decide_eq_true (row_col_lt (by omega) hjL), Bool.true_and, hd1, hm1,
        lookup_tab, decide_eq_true (row_col_lt (by omega) hjL), Bool.true_and, hd0, hm0,
        testBit_succ_eq_xor_all j r]
      congr 1; apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      refine forall_congr' fun k => imp_congr_r fun hkj => ?_
      have hr_ev : updateEnv (updateEnv (updateEnv ρ nBase r) (nBase + 1) j)
          (nBase + 2) k nBase = r := by
        rw [updateEnv_ne _ _ hne02, updateEnv_ne _ _ hne01, updateEnv_same]
      rw [hr_ev]
      have hkL : k < L := Nat.lt_trans hkj hjL
      obtain ⟨hdk, hmk⟩ := div_mod_row_col (r := r) hkL
      change r.testBit k = true ↔
        OracleCircuit.lookup (tab ((L + 1) * L) fun idx => (idx / L).testBit (idx % L)) (r * L + k) = true
      rw [lookup_tab, decide_eq_true (row_col_lt (by omega) hkL), Bool.true_and, hdk, hmk]
  · intro w _ hsat r
    dsimp only [isCounterTableForm] at hsat
    simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      satSigmaB0_iff, satSigmaB0_xorForm, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
      updateEnv_ne _ _ hZC, updateEnv_same] at hsat
    induction r with
    | zero => intro _ j hj; simpa [Nat.testBit_eq_decide_div_mod_eq] using hsat.1 j hj
    | succ r ih =>
        intro hr1 j hj
        have hstep := hsat.2 r (by omega) j hj
        rw [updateEnv_ne _ _ hne01, updateEnv_same] at hstep
        have hstep' : OracleCircuit.lookup w ((r + 1) * L + j) =
            xor (OracleCircuit.lookup w (r * L + j))
              ((List.range j).all fun k => OracleCircuit.lookup w (r * L + k)) := by
          refine hstep.trans (congrArg (xor _) (congrArg (List.all _) (funext fun k => ?_)))
          rw [updateEnv_ne _ _ hne02, updateEnv_ne _ _ hne01, updateEnv_same]
        rw [hstep', ih (by omega) j hj, testBit_succ_eq_xor_all j r]
        congr 1; apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range]
        exact forall_congr' fun k => imp_congr_r fun hkj =>
          by rw [ih (by omega) k (Nat.lt_trans hkj hj)]

/-- Bind a bounded first-sort number variable `yVar` (`ρ yVar ≤ |Z| + 1`) to a fresh string variable
`Xnew` (`binWordToNat (σ Xnew) = ρ yVar`) using `isCounterTableForm` (`IsSigma11b = true`). -/
def bindNumToBinForm (yVar Z C Xnew nBase : Nat) (body : SOForm) : SOForm :=
  let tL := NumTerm.add (.len Z) .one
  .exStr C (.mul (.add tL .one) tL)
    (.and (.s0 (isCounterTableForm C Z nBase))
      (.exStr Xnew tL
        (.and (.s0 (.bAll nBase tL
          (.iff (.mem (.var nBase) Xnew) (.mem (.add (.mul (.var yVar) tL) (.var nBase)) C)))) body)))
/-- `bindNumToBinForm` preserves `IsSigma11b = true`. -/
theorem isSigma11b_bindNumToBinForm (yVar Z C Xnew nBase : Nat) (body : SOForm)
    (hb : IsSigma11b body = true) : IsSigma11b (bindNumToBinForm yVar Z C Xnew nBase body) = true := by
  simpa [bindNumToBinForm, IsSigma11b] using hb
/-- Semantic evaluation of `bindNumToBinForm` binds `Xnew` to `padBinWord (|Z| + 1) (ρ yVar)`. -/
theorem soSat_bindNumToBinForm {ρ : Nat → Nat} {σ : Nat → Word}
    {yVar Z C Xnew nBase : Nat} {body : SOForm}
    (hy : yVar < nBase) (hy_le : ρ yVar ≤ (σ Z).length + 1)
    (hZC : Z ≠ C) (hZX : Z ≠ Xnew) (hCX : C ≠ Xnew)
    (hbody_C : ∀ wC wX : Word,
      SOSat ρ (updateEnv (updateEnv σ C wC) Xnew wX) body ↔ SOSat ρ (updateEnv σ Xnew wX) body) :
    SOSat ρ σ (bindNumToBinForm yVar Z C Xnew nBase body) ↔
      SOSat ρ (updateEnv σ Xnew (padBinWord ((σ Z).length + 1) (ρ yVar))) body := by
  let L := (σ Z).length + 1
  obtain ⟨hc_len, hc_sat, hc_uniq⟩ := counterTableWord_spec ρ σ C Z nBase hZC
  dsimp only [bindNumToBinForm, SOSat]
  have hy_ne : yVar ≠ nBase := Nat.ne_of_lt hy
  constructor
  · rintro ⟨wC, hwC, hsatC, wX, hwX, hcopy, hbd⟩
    have hZ1 : (updateEnv σ C wC Z).length + 1 = L := by rw [updateEnv_ne _ _ hZC]
    simp only [NumTerm.eval, NumTerm.evalLen] at hwC hwX; rw [hZ1] at hwX
    have hbits := hc_uniq wC hwC hsatC (ρ yVar) hy_le
    have hwX_eq : wX = padBinWord L (ρ yVar) := by
      rw [← tab_lookup_self wX, hwX]; refine tab_congr L _ _ fun j hj => ?_
      simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hZX, updateEnv_ne _ _ hZC,
        updateEnv_ne _ _ hCX, updateEnv_ne _ _ hy_ne, updateEnv_same] at hcopy
      exact (hcopy j hj).trans (hbits j hj)
    rw [hbody_C, hwX_eq] at hbd; exact hbd
  · intro hbd
    let wC := counterTableWord L; let wX := padBinWord L (ρ yVar)
    have hZ1 : (updateEnv σ C wC Z).length + 1 = L := by rw [updateEnv_ne _ _ hZC]
    refine ⟨wC, hc_len, hc_sat, wX, by simp [wX, NumTerm.eval, NumTerm.evalLen, hZ1], ?_,
      (hbody_C wC wX).mpr hbd⟩
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
      NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hZX, updateEnv_ne _ _ hZC,
      updateEnv_ne _ _ hCX, updateEnv_ne _ _ hy_ne, updateEnv_same]
    intro j hj
    rw [show OracleCircuit.lookup wX j = (ρ yVar).testBit j by
      dsimp [wX, padBinWord]; rw [lookup_tab, decide_eq_true hj, Bool.true_and]]
    exact (hc_uniq wC hc_len hc_sat (ρ yVar) hy_le j hj).symm

/-- `Σ^B_0` formula asserting `binWordToNat (σout) = c.eval (...)`. -/
def codeEqOutForm {m : Nat} (strMap : Fin m → Nat) (c : S11Code m) (outVar nBase : Nat) : SigmaB0Form :=
  .bAll nBase (.add (.len outVar) (s11CodeLenBound strMap c))
    (.iff (.mem (.var nBase) outVar) (s11CodeBitForm strMap c (.var nBase) (nBase + 1)))
private theorem sat_codeEqOutForm {m : Nat} (strMap : Fin m → Nat) (c : S11Code m)
    (ρ : Nat → Nat) (σ : Nat → Word) (outVar nBase : Nat) (hpos : 0 < nBase) :
    satSigmaB0 ρ σ (codeEqOutForm strMap c outVar nBase) =
      decide (binWordToNat (σ outVar) = c.eval (fun i => binWordToNat (σ (strMap i)))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [codeEqOutForm, satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff,
    beq_iff_eq, decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen]
  let N := (σ outVar).length + (s11CodeLenBound strMap c).eval ρ σ
  have ha : binWordToNat (σ outVar) < 2 ^ N :=
    Nat.lt_of_lt_of_le (binWordToNat_lt_two_pow _) (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_right _ _))
  have hb : c.eval (fun i => binWordToNat (σ (strMap i))) < 2 ^ N :=
    Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp (bitLen_le_s11CodeLenBound strMap ρ σ c))
      (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_left _ _))
  constructor
  · intro hall
    rw [← sumPow2Bits_testBit_eq_of_lt N (binWordToNat (σ outVar)) ha,
      ← sumPow2Bits_testBit_eq_of_lt N (c.eval (fun i => binWordToNat (σ (strMap i)))) hb]
    refine sumPow2Bits_congr fun j hj => ?_
    have h := hall j hj
    rw [sat_s11CodeBitForm strMap σ c _ (.var nBase) (nBase + 1) (by omega)
      (by dsimp [NumTerm.maxVar]; omega)] at h
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h; rwa [testBit_binWordToNat]
  · intro heq j _
    rw [sat_s11CodeBitForm strMap σ c _ (.var nBase) (nBase + 1) (by omega)
      (by dsimp [NumTerm.maxVar]; omega)]
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, ← testBit_binWordToNat, heq]
/-- `Σ^B_0` formula asserting `binWordToNat (σ R) = min (binWordToNat (σ A)) (binWordToNat (σ B))`. -/
def binMinForm (A B R nBase : Nat) : SigmaB0Form :=
  .or (.and (binLeForm A B nBase) (binEqForm R A nBase))
      (.and (.neg (binLeForm A B nBase)) (binEqForm R B nBase))
private theorem sat_binMinForm (ρ : Nat → Nat) (σ : Nat → Word) (A B R nBase : Nat) :
    satSigmaB0 ρ σ (binMinForm A B R nBase) =
      decide (binWordToNat (σ R) = min (binWordToNat (σ A)) (binWordToNat (σ B))) := by
  dsimp only [binMinForm]; simp only [satSigmaB0, sat_binLeForm, sat_binEqForm]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  rcases Nat.lt_or_ge (binWordToNat (σ B)) (binWordToNat (σ A)) with hlt | hle
  · rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
    exact ⟨fun h => h.elim (fun h1 => False.elim (by omega)) And.right, fun h => Or.inr ⟨by omega, h⟩⟩
  · rw [Nat.min_eq_left hle]
    exact ⟨fun h => h.elim And.right (fun h2 => absurd hle h2.1), fun h => Or.inl ⟨hle, h⟩⟩

/-- Existentially bind intermediate string outputs `sBase .. sBase + m - 1` for `PV1Func.comp`. -/
def bindCompArgs (m : Nat) (evalH : Fin m → Nat → SOForm) (lenH : Fin m → NumTerm)
    (bodyG : SOForm) (sBase : Nat) : Nat → Nat → SOForm
  | 0, _ => bodyG
  | rem + 1, idx =>
      if h : idx < m then
        let Z := sBase + idx
        .exStr Z (lenH ⟨idx, h⟩) (.and (evalH ⟨idx, h⟩ Z) (bindCompArgs m evalH lenH bodyG sBase rem (idx + 1)))
      else bodyG
private theorem isSigma11b_bindCompArgs (m : Nat) (evalH : Fin m → Nat → SOForm)
    (lenH : Fin m → NumTerm) (bodyG : SOForm) (sBase : Nat)
    (hH : ∀ i Z, IsSigma11b (evalH i Z) = true) (hG : IsSigma11b bodyG = true) :
    ∀ (rem idx : Nat), IsSigma11b (bindCompArgs m evalH lenH bodyG sBase rem idx) = true
  | 0, _ => hG
  | rem + 1, idx => by
      dsimp only [bindCompArgs]
      rcases Decidable.em (idx < m) with h | h
      · simp only [h, ↓reduceDIte, IsSigma11b, hH ⟨idx, h⟩ _,
          isSigma11b_bindCompArgs m evalH lenH bodyG sBase hH hG rem (idx + 1)]; rfl
      · simp only [h, ↓reduceDIte]; exact hG
/-- `Σ^B_0` row-slice copy predicate extracting row `tRow` of width `tW` from table `T` into `R`. -/
def lrnRowCopyForm (vj R T : Nat) (tW tRow : NumTerm) : SigmaB0Form :=
  .bAll vj tW (.iff (.mem (.var vj) R) (.mem (.add (.mul tRow tW) (.var vj)) T))
/-- `Σ¹_1` step verification formula for `PV1Func.lrn` computation tables. -/
def lrnStepBodyForm (X0 T : Nat) (tM tW : NumTerm) (pBnd pSt0 pSt1 : PolyBound)
    (nBase sBase : Nat) (evalBnd evalSt0 evalSt1 : SOForm) : SOForm :=
  let vL := nBase; let vs := nBase + 1; let vd := nBase + 2; let vj := nBase + 3
  let Ccur := sBase + 3; let Pprev := sBase + 4; let Rnext := sBase + 5
  let Bval := sBase + 6; let Sraw := sBase + 7
  let tBndW := polyBoundNumTerm pBnd (.add tM .one)
  let tSt0W := polyBoundNumTerm pSt0 (.add (.add tM tW) .one)
  let tSt1W := polyBoundNumTerm pSt1 (.add (.add tM tW) .one)
  .bAll vs (.var vL)
    (.bEx vd (.len X0)
      (.and (.s0 (.eq (.add (.add (.var vd) (.var vs)) .one) (.var vL)))
        (.exStr Ccur (.len X0)
          (.and (.s0 (.bAll vj (.len X0)
              (.iff (.mem (.var vj) Ccur) (.mem (.add (.var vd) (.var vj)) X0))))
            (.exStr Pprev tW
              (.and (.s0 (lrnRowCopyForm vj Pprev T tW (.var vs)))
                (.exStr Rnext tW
                  (.and (.s0 (lrnRowCopyForm vj Rnext T tW (.add (.var vs) .one)))
                    (.exStr Bval tBndW
                      (.and evalBnd
                        (.or
                          (.and (.s0 (.neg (.mem (.var vd) X0)))
                            (.exStr Sraw tSt0W
                              (.and evalSt0 (.s0 (binMinForm Sraw Bval Rnext (nBase + 4))))))
                          (.and (.s0 (.mem (.var vd) X0))
                            (.exStr Sraw tSt1W
                              (.and evalSt1
                                (.s0 (binMinForm Sraw Bval Rnext (nBase + 4)))))))))))))))))
/-- `Σ¹_1` full table verification formula (row `0`, step rows, and final row `vL`) for `PV1Func.lrn`. -/
def lrnTableBodyForm (X0 outVar : Nat) (tM tW : NumTerm) (pBnd pSt0 pSt1 : PolyBound)
    (nBase sBase : Nat) (evalBase evalBnd evalSt0 evalSt1 : SOForm) : SOForm :=
  .and
    (.exStr (sBase + 1) tW
      (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 1) sBase tW .zero)) evalBase))
    (.and
      (lrnStepBodyForm X0 sBase tM tW pBnd pSt0 pSt1 nBase sBase evalBnd evalSt0 evalSt1)
      (.exStr (sBase + 2) tW
        (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 2) sBase tW (.var nBase)))
          (.s0 (binEqForm outVar (sBase + 2) (nBase + 4))))))

/-- Syntactic `Σ¹_1` (`IsSigma11b = true`) evaluation graph of any pure Cobham `PV₁` function
`f : PV1Func false k`, asserting
`binWordToNat (σ outVar) = evalPV1Pure f (fun i => binWordToNat (σ (inVars i)))`. -/
def pv1FuncEval : ∀ {k : Nat}, PV1Func false k → (Fin k → Nat) → Nat → Nat → Nat → SOForm
  | _, .zero _, _, outVar, nBase, _ => .s0 (binZeroForm outVar nBase)
  | _, .proj i, inVars, outVar, nBase, _ => .s0 (binEqForm outVar (inVars i) nBase)
  | _, .s0, inVars, outVar, nBase, _ => .s0 (codeEqOutForm inVars (.s0 (.cvar 0)) outVar nBase)
  | _, .s1, inVars, outVar, nBase, _ => .s0 (codeEqOutForm inVars (.s1 (.cvar 0)) outVar nBase)
  | _, .half, inVars, outVar, nBase, _ => .s0 (codeEqOutForm inVars (.half (.cvar 0)) outVar nBase)
  | _, .smash, inVars, outVar, nBase, _ =>
      .s0 (codeEqOutForm inVars (.smash (.cvar 0) (.cvar 1)) outVar nBase)
  | _, .cond, inVars, outVar, nBase, _ =>
      .s0 (.or (.and (binZeroForm (inVars 0) nBase) (binEqForm outVar (inVars 2) nBase))
               (.and (.neg (binZeroForm (inVars 0) nBase)) (binEqForm outVar (inVars 1) nBase)))
  | _, .eqB, inVars, outVar, nBase, _ =>
      .s0 (.or (.and (binEqForm (inVars 0) (inVars 1) nBase) (binOneForm outVar nBase))
               (.and (.neg (binEqForm (inVars 0) (inVars 1) nBase)) (binZeroForm outVar nBase)))
  | _, .leB, inVars, outVar, nBase, _ =>
      .s0 (.or (.and (binLeForm (inVars 0) (inVars 1) nBase) (binOneForm outVar nBase))
               (.and (.neg (binLeForm (inVars 0) (inVars 1) nBase)) (binZeroForm outVar nBase)))
  | _, .comp (m := m) g hs, inVars, outVar, nBase, sBase =>
      let tM := sumInputLens inVars
      bindCompArgs m (fun i Z => pv1FuncEval (hs i) inVars Z nBase (sBase + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) tM)
        (pv1FuncEval g (fun j => sBase + j.val) outVar nBase (sBase + m)) sBase m 0
  | _, .lrn base step0 step1 bound, inVars, outVar, nBase, sBase =>
      let X0 := inVars 0; let restVars := fun j => inVars j.succ
      let tM := sumInputLens inVars
      let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
      let nRec := nBase + 6; let sRec := sBase + 8
      .bEx nBase (.add (.len X0) .one)
        (.and (.s0 (isBinBitLenForm X0 (.var nBase) (nBase + 4)))
          (.exStr sBase (.mul (.add (.len X0) .one) tW)
            (lrnTableBodyForm X0 outVar tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1)
              nBase sBase
              (pv1FuncEval base restVars (sBase + 1) nRec sRec)
              (pv1FuncEval bound (Fin.cases (sBase + 3) restVars) (sBase + 6) nRec sRec)
              (pv1FuncEval step0 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars))
                (sBase + 7) nRec sRec)
              (pv1FuncEval step1 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars))
                (sBase + 7) nRec sRec))))
  | _, .oracleF hb, _, _, _, _ | _, .oracleG hb, _, _, _, _ => by cases hb

/-- Every `pv1FuncEval` graph formula belongs to `Σ¹_1` (`IsSigma11b = true`). -/
theorem isSigma11b_pv1FuncEval : ∀ {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase : Nat),
    IsSigma11b (pv1FuncEval f inVars outVar nBase sBase) = true
  | _, .zero _, _, _, _, _ | _, .proj _, _, _, _, _ | _, .s0, _, _, _, _
  | _, .s1, _, _, _, _ | _, .half, _, _, _, _ | _, .smash, _, _, _, _
  | _, .cond, _, _, _, _ | _, .eqB, _, _, _, _ | _, .leB, _, _, _, _ => rfl
  | _, .comp (m := m) g hs, inVars, outVar, nBase, sBase =>
      isSigma11b_bindCompArgs m _ _ _ sBase
        (fun i Z => isSigma11b_pv1FuncEval (hs i) inVars Z nBase (sBase + m))
        (isSigma11b_pv1FuncEval g _ outVar nBase (sBase + m)) m 0
  | _, .lrn base step0 step1 bound, inVars, outVar, nBase, sBase => by
      dsimp only [pv1FuncEval, lrnTableBodyForm, lrnStepBodyForm, IsSigma11b]
      rw [isSigma11b_pv1FuncEval base, isSigma11b_pv1FuncEval bound,
        isSigma11b_pv1FuncEval step0, isSigma11b_pv1FuncEval step1]; rfl
  | _, .oracleF hb, _, _, _, _ | _, .oracleG hb, _, _, _, _ => by cases hb

/-- `sumInputLens` depends only on the lengths of the referenced input strings. -/
theorem sumInputLens_congr {k : Nat} (vs : Fin k → Nat) (ρ₁ ρ₂ : Nat → Nat)
    (σ₁ σ₂ : Nat → Word) (h : ∀ i : Fin k, (σ₁ (vs i)).length = (σ₂ (vs i)).length) :
    (sumInputLens vs).eval ρ₁ σ₁ = (sumInputLens vs).eval ρ₂ σ₂ := by
  induction k with
  | zero => rfl
  | succ _ ih =>
      have hrec := ih (fun j => vs j.succ) (fun j => h j.succ)
      dsimp only [sumInputLens, NumTerm.eval, NumTerm.evalLen] at hrec ⊢
      rw [h 0, hrec]
/-- Bit `j` of `x / 2 ^ d` equals bit `d + j` of `x`. -/
theorem testBit_div_two_pow (x d j : Nat) : (x / 2 ^ d).testBit j = x.testBit (d + j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
/-- Prefix recurrence step for `evalLRN` at MSB-to-LSB prefix `s < bitLen x0`. -/
theorem lrn_prefix_step (base : Nat) (st0 st1 : Nat → Nat → Nat) (bnd : Nat → Nat)
    (x0 s : Nat) (hs : s < bitLen x0) :
    let d := bitLen x0 - 1 - s; let cur := x0 / 2 ^ d
    let prev := evalLRN base st0 st1 bnd (x0 / 2 ^ (bitLen x0 - s))
    evalLRN base st0 st1 bnd (x0 / 2 ^ (bitLen x0 - (s + 1))) =
      min (if x0.testBit d then st1 cur prev else st0 cur prev) (bnd cur) := by
  intro d cur prev
  have hx0_ne : x0 ≠ 0 := fun hz => by rw [hz, bitLen_zero] at hs; omega
  have hcur_pos : 1 ≤ cur :=
    Nat.div_pos (Nat.le_trans (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega : d ≤ bitLen x0 - 1))
      (two_pow_bitLen_pred_le hx0_ne)) (Nat.two_pow_pos d)
  have hcur_half : cur / 2 = x0 / 2 ^ (bitLen x0 - s) := by
    dsimp only [cur]; rw [show bitLen x0 - s = d + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [show bitLen x0 - (s + 1) = d by omega]; change evalLRN base st0 st1 bnd cur = _
  cases hcm : cur with
  | zero => omega
  | succ m =>
      rw [evalLRN, show (m + 1) / 2 = x0 / 2 ^ (bitLen x0 - s) by rw [← hcm, hcur_half], ← hcm]
      have htb : x0.testBit d = decide (cur % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
      rcases Nat.mod_two_eq_zero_or_one cur with h0 | h1
      · simp only [h0, show x0.testBit d = false by rw [htb, h0]; rfl, ↓reduceIte, Bool.false_eq_true]; rfl
      · simp only [show ¬ (cur % 2 = 0) by omega, show x0.testBit d = true by rw [htb, h1]; rfl, ↓reduceIte]; rfl
/-- Extract row `s` of width `W` from a packed computation table `wTab`. -/
def extractRow (wTab : Word) (W s : Nat) : Word :=
  tab W (fun j => OracleCircuit.lookup wTab (s * W + j))
/-- Semantic evaluation of an `lrnRowCopyForm`-guarded existential string quantifier. -/
theorem soSat_exStr_rowCopy {ρ : Nat → Nat} {σ : Nat → Word}
    {R T vj W : Nat} {tW tRow : NumTerm} {body : SOForm}
    (hRT : T ≠ R) (hvj : 0 < vj) (htW_mv : tW.maxVar = 0)
    (htW0 : tW.eval ρ σ = W) (htW_R : ∀ wR : Word, tW.eval ρ (updateEnv σ R wR) = W)
    (htRow : ∀ wR : Word, ∀ j : Nat, tRow.eval (updateEnv ρ vj j) (updateEnv σ R wR) = tRow.eval ρ σ) :
    SOSat ρ σ (.exStr R tW (.and (.s0 (lrnRowCopyForm vj R T tW tRow)) body)) ↔
      SOSat ρ (updateEnv σ R (extractRow (σ T) W (tRow.eval ρ σ))) body := by
  let s := tRow.eval ρ σ
  dsimp only [SOSat, lrnRowCopyForm]; rw [htW0]
  constructor
  · rintro ⟨wR, hwR, hcp, hbd⟩
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq, htW_R wR] at hcp
    have hwR_eq : wR = extractRow (σ T) W s := by
      rw [← tab_lookup_self wR, hwR]; refine tab_congr W _ _ fun j hj => ?_
      have h := hcp j hj
      have hW_j : tW.eval (updateEnv ρ vj j) (updateEnv σ R wR) = W :=
        (eval_update_fresh vj j ρ (updateEnv σ R wR) tW (by rw [htW_mv]; exact hvj)).trans (htW_R wR)
      change OracleCircuit.lookup (updateEnv σ R wR R) (updateEnv ρ vj j vj) =
        OracleCircuit.lookup (updateEnv σ R wR T)
          (tRow.eval (updateEnv ρ vj j) (updateEnv σ R wR) *
            tW.eval (updateEnv ρ vj j) (updateEnv σ R wR) + updateEnv ρ vj j vj) at h
      rwa [updateEnv_same, updateEnv_same, updateEnv_ne _ _ hRT, htRow wR j, hW_j] at h
    rwa [hwR_eq] at hbd
  · intro hbd
    let wR := extractRow (σ T) W s
    refine ⟨wR, tab_length _ _, ?_, hbd⟩
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq, htW_R wR]
    intro j hj
    have hW_j : tW.eval (updateEnv ρ vj j) (updateEnv σ R wR) = W :=
      (eval_update_fresh vj j ρ (updateEnv σ R wR) tW (by rw [htW_mv]; exact hvj)).trans (htW_R wR)
    change OracleCircuit.lookup (updateEnv σ R wR R) (updateEnv ρ vj j vj) =
      OracleCircuit.lookup (updateEnv σ R wR T)
        (tRow.eval (updateEnv ρ vj j) (updateEnv σ R wR) *
          tW.eval (updateEnv ρ vj j) (updateEnv σ R wR) + updateEnv ρ vj j vj)
    rw [updateEnv_same, updateEnv_same, updateEnv_ne _ _ hRT, htRow wR j, hW_j]
    dsimp only [wR, extractRow]; rw [lookup_tab, decide_eq_true hj, Bool.true_and]

/-- Semantic evaluation of a right-shifted input-string existential quantifier. -/
theorem soSat_exStr_shiftX0 {ρ : Nat → Nat} {σ : Nat → Word}
    {Ccur X0 vd vj : Nat} {body : SOForm} (hXC : X0 ≠ Ccur) (hdvj : vd ≠ vj) :
    SOSat ρ σ (.exStr Ccur (.len X0)
      (.and (.s0 (.bAll vj (.len X0)
        (.iff (.mem (.var vj) Ccur) (.mem (.add (.var vd) (.var vj)) X0)))) body)) ↔
      SOSat ρ (updateEnv σ Ccur (padBinWord (σ X0).length (binWordToNat (σ X0) / 2 ^ ρ vd))) body := by
  let N := (σ X0).length; let x0 := binWordToNat (σ X0); let d := ρ vd
  dsimp only [SOSat, NumTerm.eval, NumTerm.evalLen]
  have hsh : ∀ j < N, OracleCircuit.lookup (σ X0) (d + j) = (x0 / 2 ^ d).testBit j :=
    fun j _ => by rw [testBit_div_two_pow, testBit_binWordToNat]
  constructor
  · rintro ⟨wC, hwC, hcp, hbd⟩
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
      NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hXC, updateEnv_ne _ _ hdvj, updateEnv_same] at hcp
    have hwC_eq : wC = padBinWord N (x0 / 2 ^ d) := by
      rw [← tab_lookup_self wC, hwC]; exact tab_congr N _ _ fun j hj => (hcp j hj).trans (hsh j hj)
    rwa [hwC_eq] at hbd
  · intro hbd
    let wC := padBinWord N (x0 / 2 ^ d)
    refine ⟨wC, length_padBinWord _ _, ?_, hbd⟩
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
      NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hXC, updateEnv_ne _ _ hdvj, updateEnv_same]
    intro j hj; dsimp only [wC, padBinWord]
    rw [lookup_tab, decide_eq_true hj, Bool.true_and, ← hsh j hj]

private theorem lrnStepBodyForm_iff {k : Nat}
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (inVars : Fin (k + 1) → Nat) (nBase sBase W : Nat) (pLRN : PolyBound)
    (ρ₁ : Nat → Nat) (σ : Nat → Word) (wTab : Word)
    (hin : ∀ i, inVars i < sBase) (hρ₁_L : ρ₁ nBase = bitLen (binWordToNat (σ (inVars 0))))
    (hW_eq : W = pLRN.eval ((sumInputLens inVars).eval ρ₁ σ) + 1)
    (ih_bnd : ∀ (inB : Fin (k + 1) → Nat) (ρ' : Nat → Nat) (σ' : Nat → Word),
      (∀ idx, inB idx < sBase + 8) →
      (SOSat ρ' σ' (pv1FuncEval bound inB (sBase + 6) (nBase + 6) (sBase + 8)) ↔
        binWordToNat (σ' (sBase + 6)) = evalPV1Pure bound (fun idx => binWordToNat (σ' (inB idx)))))
    (ih_st : ∀ (b : Bool) (inS : Fin (k + 2) → Nat) (ρ' : Nat → Nat) (σ' : Nat → Word),
      (∀ idx, inS idx < sBase + 8) →
      (SOSat ρ' σ' (pv1FuncEval (if b then step1 else step0) inS (sBase + 7) (nBase + 6) (sBase + 8)) ↔
        binWordToNat (σ' (sBase + 7)) =
          evalPV1Pure (if b then step1 else step0) (fun idx => binWordToNat (σ' (inS idx))))) :
    let xs := fun i => binWordToNat (σ (inVars i)); let x0 := xs 0
    let rest := tailEnv xs; let L := bitLen x0; let tM := sumInputLens inVars
    let tW := NumTerm.add (polyBoundNumTerm pLRN tM) .one
    let σT := updateEnv σ sBase wTab
    let rowV := fun s => binWordToNat (extractRow wTab W s)
    SOSat ρ₁ σT (lrnStepBodyForm (inVars 0) sBase tM tW (lenPoly bound) (lenPoly step0)
      (lenPoly step1) nBase sBase
      (pv1FuncEval bound (Fin.cases (sBase + 3) (fun j => inVars j.succ))
        (sBase + 6) (nBase + 6) (sBase + 8))
      (pv1FuncEval step0 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) (fun j => inVars j.succ)))
        (sBase + 7) (nBase + 6) (sBase + 8))
      (pv1FuncEval step1 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) (fun j => inVars j.succ)))
        (sBase + 7) (nBase + 6) (sBase + 8))) ↔
      (∀ s < L,
        let d := L - 1 - s; let cur := x0 / 2 ^ d
        rowV (s + 1) =
          min (if x0.testBit d then evalPV1Pure step1 (consEnv cur (consEnv (rowV s) rest))
               else evalPV1Pure step0 (consEnv cur (consEnv (rowV s) rest)))
              (evalPV1Pure bound (consEnv cur rest))) := by
  intro xs x0 rest L tM tW σT rowV
  let N := (σ (inVars 0)).length; let M := tM.eval ρ₁ σ
  have hM_ge : maxBitLen xs ≤ M := maxBitLen_le_sumInputLens inVars ρ₁ σ
  have hL_le_N : L ≤ N := bitLen_binWordToNat_le _
  have htW_mv : tW.maxVar = 0 := by
    dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm pLRN tM (maxVar_sumInputLens inVars)]; rfl
  have htW_eval : ∀ (ρ' : Nat → Nat) (σ' : Nat → Word),
      (∀ i, σ' (inVars i) = σ (inVars i)) → tW.eval ρ' σ' = W := fun ρ' σ' hσ' => by
    change (polyBoundNumTerm pLRN tM).eval ρ' σ' + 1 = W
    rw [eval_polyBoundNumTerm, sumInputLens_congr inVars ρ' ρ₁ σ' σ (fun i => by rw [hσ' i]), hW_eq]
  have hin_T : ∀ i, σT (inVars i) = σ (inVars i) := fun i => updateEnv_ne _ _ (Nat.ne_of_lt (hin i))
  dsimp only [lrnStepBodyForm]; rw [SOSat]
  rw [show (NumTerm.var nBase).eval ρ₁ σT = L from hρ₁_L]
  refine forall_congr' fun s => imp_congr_r fun hsL => ?_
  let d := L - 1 - s; let cur := x0 / 2 ^ d; let ρ₂ := updateEnv ρ₁ (nBase + 1) s
  have hL_def : bitLen (binWordToNat (σ (inVars 0))) = L := rfl
  have hd_lt_N : d < N := by omega
  have hd_sum : d + s + 1 = L := by omega
  rw [SOSat]
  change (∃ d' < (NumTerm.len (inVars 0)).eval ρ₂ σT,
    (satSigmaB0 (updateEnv ρ₂ (nBase + 2) d') σT
      (.eq (.add (.add (.var (nBase + 2)) (.var (nBase + 1))) .one) (.var nBase)) = true ∧
      SOSat (updateEnv ρ₂ (nBase + 2) d') σT _)) ↔ _
  have hvd_iff : ∀ P : Nat → Prop,
      (∃ d' : Nat, d' < (NumTerm.len (inVars 0)).eval ρ₂ σT ∧
        (satSigmaB0 (updateEnv ρ₂ (nBase + 2) d') σT
          (.eq (.add (.add (.var (nBase + 2)) (.var (nBase + 1))) .one) (.var nBase)) = true ∧
          P d')) ↔ P d := fun P => by
    rw [show (NumTerm.len (inVars 0)).eval ρ₂ σT = N by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [hin_T 0]]
    constructor
    · rintro ⟨d', _, hdeq, hbd⟩
      simp only [satSigmaB0, decide_eq_true_eq] at hdeq
      dsimp only [NumTerm.eval, NumTerm.evalLen, ρ₂] at hdeq
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : nBase + 1 ≠ nBase + 2), updateEnv_same,
        updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2),
        updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1), hρ₁_L, hL_def] at hdeq
      have hdd : d' = d := by omega
      rwa [hdd] at hbd
    · intro hbd; refine ⟨d, hd_lt_N, ?_, hbd⟩
      simp only [satSigmaB0, decide_eq_true_eq]
      dsimp only [NumTerm.eval, NumTerm.evalLen, ρ₂]
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : nBase + 1 ≠ nBase + 2), updateEnv_same,
        updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2),
        updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1), hρ₁_L, hL_def]; exact hd_sum
  refine Iff.trans (hvd_iff _) ?_
  let ρ₃ := updateEnv ρ₂ (nBase + 2) d
  have hρ₃_d : ρ₃ (nBase + 2) = d := updateEnv_same _ _ _
  have hρ₃_s : ρ₃ (nBase + 1) = s := by
    dsimp only [ρ₃, ρ₂]; rw [updateEnv_ne _ _ (by omega : nBase + 1 ≠ nBase + 2), updateEnv_same]
  change SOSat ρ₃ σT _ ↔ _; rw [soSat_exStr_shiftX0 (by have := hin 0; omega) (by omega), hin_T 0, hρ₃_d]
  let σC := updateEnv σT (sBase + 3) (padBinWord N cur); change SOSat ρ₃ σC _ ↔ _
  have hin_C : ∀ i, σC (inVars i) = σ (inVars i) := fun i => by
    dsimp only [σC]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_T i]
  rw [soSat_exStr_rowCopy (by omega) (by omega) htW_mv (htW_eval _ σC hin_C)
    (fun _ => htW_eval _ _ fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_C i])
    (fun _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_ne _ _ (by omega))]
  rw [show σC sBase = wTab by dsimp [σC, σT]; rw [updateEnv_ne _ _ (by omega), updateEnv_same],
    show (NumTerm.var (nBase + 1)).eval ρ₃ σC = s from hρ₃_s]
  let σP := updateEnv σC (sBase + 4) (extractRow wTab W s); change SOSat ρ₃ σP _ ↔ _
  have hin_P : ∀ i, σP (inVars i) = σ (inVars i) := fun i => by
    dsimp only [σP]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_C i]
  rw [soSat_exStr_rowCopy (by omega) (by omega) htW_mv (htW_eval _ σP hin_P)
    (fun _ => htW_eval _ _ fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_P i])
    (fun _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])]
  rw [show σP sBase = wTab by
      dsimp [σP, σC, σT]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same],
    show (NumTerm.add (.var (nBase + 1)) .one).eval ρ₃ σP = s + 1 by
      dsimp [NumTerm.eval, NumTerm.evalLen]; rw [hρ₃_s]]
  let σR := updateEnv σP (sBase + 5) (extractRow wTab W (s + 1)); change SOSat ρ₃ σR _ ↔ _
  have hin_R : ∀ i, σR (inVars i) = σ (inVars i) := fun i => by
    dsimp only [σR]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_P i]
  have hC_R : binWordToNat (σR (sBase + 3)) = cur := by
    dsimp [σR, σP, σC]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
    exact binWordToNat_padBinWord (by rw [bitLen_div_two_pow]; exact Nat.le_trans (Nat.sub_le _ _) hL_le_N)
  have hP_R : binWordToNat (σR (sBase + 4)) = rowV s := by
    dsimp [σR, σP]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]
  let V_bnd := evalPV1Pure bound (consEnv cur rest)
  have hcur_bl : bitLen cur ≤ M := by
    dsimp [cur]; rw [bitLen_div_two_pow]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (bitLen_le_maxBitLen xs 0) hM_ge)
  have hrest_mbl : maxBitLen rest ≤ M := Nat.le_trans (maxBitLen_tailEnv_le xs) hM_ge
  have hVbnd_len : bitLen V_bnd ≤ (polyBoundNumTerm (lenPoly bound) (.add tM .one)).eval ρ₃ σR := by
    rw [eval_polyBoundNumTerm, show (NumTerm.add tM .one).eval ρ₃ σR = M + 1 by
      change tM.eval ρ₃ σR + 1 = M + 1; rw [sumInputLens_congr inVars ρ₃ ρ₁ σR σ (fun i => by rw [hin_R i])]]
    exact Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily bound (consEnv cur rest))
      ((lenPoly bound).eval_mono (by rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨by omega, by omega⟩))
  rw [soSat_exStr_unique_bin hVbnd_len (fun w _ => by
    rw [ih_bnd _ ρ₃ _ (fun idx => by cases idx using Fin.cases with
      | zero => simp only [Fin.cases_zero]; omega
      | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega)]
    simp only [updateEnv_same]
    have harg : (fun idx => binWordToNat (updateEnv σR (sBase + 6) w
        (Fin.cases (sBase + 3) (fun j => inVars j.succ) idx))) = consEnv cur rest := by
      funext idx; cases idx using Fin.cases with
      | zero => simp only [Fin.cases_zero, consEnv]; rw [updateEnv_ne _ _ (by omega), hC_R]
      | succ j =>
          simp only [Fin.cases_succ, consEnv]; rw [updateEnv_ne _ _ (by have := hin j.succ; omega), hin_R j.succ]; rfl
    rw [harg])]
  let σB := updateEnv σR (sBase + 6)
    (padBinWord ((polyBoundNumTerm (lenPoly bound) (.add tM .one)).eval ρ₃ σR) V_bnd)
  change SOSat ρ₃ σB _ ↔ _
  have hin_B : ∀ i, σB (inVars i) = σ (inVars i) := fun i => by
    dsimp only [σB]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_R i]
  have hB_val : binWordToNat (σB (sBase + 6)) = V_bnd := by
    dsimp [σB]; rw [updateEnv_same]; exact binWordToNat_padBinWord hVbnd_len
  have hR_B : binWordToNat (σB (sBase + 5)) = rowV (s + 1) := by
    dsimp [σB, σR]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]
  have hstep_mbl : maxBitLen (consEnv cur (consEnv (rowV s) rest)) ≤ M + W + 1 := by
    rw [maxBitLen_consEnv, maxBitLen_consEnv]
    have hp : bitLen (rowV s) ≤ W := Nat.le_trans (bitLen_binWordToNat_le _) (Nat.le_of_eq (tab_length _ _))
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  have hMW_B : (NumTerm.add (.add tM tW) .one).eval ρ₃ σB = M + W + 1 := by
    change tM.eval ρ₃ σB + tW.eval ρ₃ σB + 1 = M + W + 1
    rw [sumInputLens_congr inVars ρ₃ ρ₁ σB σ (fun i => by rw [hin_B i]), htW_eval ρ₃ σB hin_B]
  let inSt : Fin (k + 2) → Nat := Fin.cases (sBase + 3) (Fin.cases (sBase + 4) (fun j => inVars j.succ))
  have harg_step : ∀ w : Word,
      (fun idx => binWordToNat (updateEnv σB (sBase + 7) w (inSt idx))) =
        consEnv cur (consEnv (rowV s) rest) := fun w => by
    funext idx; dsimp only [inSt]; cases idx using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, consEnv]; dsimp [σB]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), hC_R]
    | succ idx' => cases idx' using Fin.cases with
      | zero =>
          simp only [Fin.cases_succ, Fin.cases_zero, consEnv]; dsimp [σB]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), hP_R]
      | succ j =>
          simp only [Fin.cases_succ, consEnv]; rw [updateEnv_ne _ _ (by have := hin j.succ; omega), hin_B j.succ]; rfl
  have hBr : ∀ b : Bool,
      SOSat ρ₃ σB (.exStr (sBase + 7) (polyBoundNumTerm (lenPoly (if b then step1 else step0)) (.add (.add tM tW) .one))
        (.and (pv1FuncEval (if b then step1 else step0) inSt (sBase + 7) (nBase + 6) (sBase + 8))
          (.s0 (binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4))))) ↔
        rowV (s + 1) = min (evalPV1Pure (if b then step1 else step0) (consEnv cur (consEnv (rowV s) rest))) V_bnd :=
    fun b => by
    let st := if b then step1 else step0
    have hV_len : bitLen (evalPV1Pure st (consEnv cur (consEnv (rowV s) rest))) ≤
        (polyBoundNumTerm (lenPoly st) (.add (.add tM tW) .one)).eval ρ₃ σB := by
      rw [eval_polyBoundNumTerm, hMW_B]
      exact Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily st (consEnv cur (consEnv (rowV s) rest)))
        ((lenPoly st).eval_mono hstep_mbl)
    change SOSat ρ₃ σB (.exStr (sBase + 7) (polyBoundNumTerm (lenPoly st) (.add (.add tM tW) .one))
      (.and (pv1FuncEval st inSt (sBase + 7) (nBase + 6) (sBase + 8)) _)) ↔ _
    rw [soSat_exStr_unique_bin hV_len (fun w _ => by
      rw [ih_st b _ ρ₃ _ (fun idx => by dsimp only [inSt]; cases idx using Fin.cases with
        | zero => simp only [Fin.cases_zero]; omega
        | succ idx' => cases idx' using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero]; omega
          | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega)]
      rw [updateEnv_same, harg_step w])]
    dsimp only [SOSat]
    rw [sat_binMinForm, decide_eq_true_eq, updateEnv_ne _ _ (by omega : sBase + 5 ≠ sBase + 7),
      updateEnv_ne _ _ (by omega : sBase + 6 ≠ sBase + 7), updateEnv_same, hR_B, hB_val, binWordToNat_padBinWord hV_len]
  have hmem_d : satSigmaB0 ρ₃ σB (.mem (.var (nBase + 2)) (inVars 0)) = x0.testBit d := by
    dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [hin_B 0, hρ₃_d, ← testBit_binWordToNat]
  have hn0 : SOSat ρ₃ σB (.s0 (.neg (.mem (.var (nBase + 2)) (inVars 0)))) ↔ (!x0.testBit d) = true := by
    change (!satSigmaB0 ρ₃ σB (.mem (.var (nBase + 2)) (inVars 0))) = true ↔ _; rw [hmem_d]
  have hp1 : SOSat ρ₃ σB (.s0 (.mem (.var (nBase + 2)) (inVars 0))) ↔ x0.testBit d = true := by
    change satSigmaB0 ρ₃ σB (.mem (.var (nBase + 2)) (inVars 0)) = true ↔ _; rw [hmem_d]
  refine (or_congr (and_congr hn0 (hBr false)) (and_congr hp1 (hBr true))).trans ?_
  change _ ↔ rowV (s + 1) = min (if x0.testBit d then _ else _) V_bnd
  cases x0.testBit d <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    false_and, true_and, false_or, or_false, ↓reduceIte] <;> exact Iff.rfl

/-- **Exact Semantic Correctness of `pv1FuncEval` (`[propext, Quot.sound]`):**
Whenever `0 < nBase`, `∀ i, inVars i < sBase`, and `outVar < sBase`:
`SOSat ρ σ (pv1FuncEval f inVars outVar nBase sBase) ↔`
`binWordToNat (σ outVar) = evalPV1Pure f (fun i => binWordToNat (σ (inVars i)))`. -/
theorem pv1FuncEval_sat_iff {k : Nat} (f : PV1Func false k) :
    ∀ (inVars : Fin k → Nat) (outVar nBase sBase : Nat) (ρ : Nat → Nat) (σ : Nat → Word),
      0 < nBase → (∀ i : Fin k, inVars i < sBase) → outVar < sBase →
      (SOSat ρ σ (pv1FuncEval f inVars outVar nBase sBase) ↔
        binWordToNat (σ outVar) = evalPV1Pure f (fun i => binWordToNat (σ (inVars i)))) := by
  induction f with
  | zero _ =>
      intro _ outVar nBase _ ρ σ _ _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]; rw [sat_binZeroForm, decide_eq_true_eq]
  | proj i =>
      intro inVars outVar nBase _ ρ σ _ _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]; rw [sat_binEqForm, decide_eq_true_eq]
  | s0 =>
      intro inVars outVar nBase _ ρ σ hpos _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]
      rw [sat_codeEqOutForm inVars (.s0 (.cvar 0)) ρ σ outVar nBase hpos, decide_eq_true_eq]; rfl
  | s1 =>
      intro inVars outVar nBase _ ρ σ hpos _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]
      rw [sat_codeEqOutForm inVars (.s1 (.cvar 0)) ρ σ outVar nBase hpos, decide_eq_true_eq]; rfl
  | half =>
      intro inVars outVar nBase _ ρ σ hpos _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]
      rw [sat_codeEqOutForm inVars (.half (.cvar 0)) ρ σ outVar nBase hpos, decide_eq_true_eq]; rfl
  | smash =>
      intro inVars outVar nBase _ ρ σ hpos _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]
      rw [sat_codeEqOutForm inVars (.smash (.cvar 0) (.cvar 1)) ρ σ outVar nBase hpos, decide_eq_true_eq]; rfl
  | cond =>
      intro inVars outVar nBase _ ρ σ _ _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]
      simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        sat_binZeroForm, sat_binEqForm, decide_eq_true_eq, decide_eq_false_iff_not]
      rcases Decidable.em (binWordToNat (σ (inVars 0)) = 0) with h0 | h0 <;>
        simp only [h0, ↓reduceIte, not_true_eq_false, not_false_eq_true,
          true_and, false_and, or_false, false_or]
  | eqB =>
      intro inVars outVar nBase _ ρ σ _ _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]
      simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        sat_binEqForm, sat_binOneForm, sat_binZeroForm, decide_eq_true_eq, decide_eq_false_iff_not]
      rcases Decidable.em (binWordToNat (σ (inVars 0)) = binWordToNat (σ (inVars 1))) with h0 | h0 <;>
        simp only [h0, ↓reduceIte, not_true_eq_false, not_false_eq_true,
          true_and, false_and, or_false, false_or]
  | leB =>
      intro inVars outVar nBase _ ρ σ _ _ _
      dsimp only [pv1FuncEval, SOSat, evalPV1Pure, evalPV1]
      simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        sat_binLeForm, sat_binOneForm, sat_binZeroForm, decide_eq_true_eq, decide_eq_false_iff_not]
      rcases Decidable.em (binWordToNat (σ (inVars 0)) ≤ binWordToNat (σ (inVars 1))) with h0 | h0 <;>
        simp only [h0, ↓reduceIte, not_true_eq_false, not_false_eq_true,
          true_and, false_and, or_false, false_or]
  | @comp m _ g hs ihg ihhs =>
      intro inVars outVar nBase sBase ρ σ hpos hin hout
      dsimp only [pv1FuncEval, evalPV1Pure, evalPV1]
      let xs := fun i => binWordToNat (σ (inVars i))
      let M := (sumInputLens inVars).eval ρ σ
      have hM_ge : maxBitLen xs ≤ M := maxBitLen_le_sumInputLens inVars ρ σ
      have hstep : ∀ (rem idx : Nat) (σ' : Nat → Word) (hsum : rem + idx = m),
          (∀ i, σ' (inVars i) = σ (inVars i)) → σ' outVar = σ outVar →
          (∀ j (hj : j < idx), binWordToNat (σ' (sBase + j)) =
            evalPV1Pure (hs ⟨j, by omega⟩) xs) →
          (SOSat ρ σ' (bindCompArgs m (fun i Z => pv1FuncEval (hs i) inVars Z nBase (sBase + m))
              (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens inVars))
              (pv1FuncEval g (fun j => sBase + j.val) outVar nBase (sBase + m)) sBase rem idx) ↔
            binWordToNat (σ outVar) =
              evalPV1 defaultOracleFamily g (fun j => evalPV1 defaultOracleFamily (hs j) xs)) := by
        intro rem
        induction rem with
        | zero =>
            intro idx σ' hsum _ hout_eq hprev
            have hidx : idx = m := by omega
            subst idx
            dsimp only [bindCompArgs]
            rw [ihg (fun j => sBase + j.val) outVar nBase (sBase + m) ρ σ' hpos
              (fun j => by omega) (by omega), hout_eq]
            dsimp only [evalPV1Pure]
            exact iff_of_eq (congrArg (binWordToNat (σ outVar) = evalPV1 defaultOracleFamily g ·)
              (funext fun j => hprev j.val j.isLt))
        | succ rem ih =>
            intro idx σ' hsum hin_eq hout_eq hprev
            have hlt : idx < m := by omega
            dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte]
            let V_idx := evalPV1Pure (hs ⟨idx, hlt⟩) xs
            have hV_len : bitLen V_idx ≤
                (polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens inVars)).eval ρ σ' := by
              rw [eval_polyBoundNumTerm, sumInputLens_congr inVars ρ ρ σ' σ (fun i => by rw [hin_eq i])]
              exact Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily (hs ⟨idx, hlt⟩) xs)
                ((lenPoly (hs ⟨idx, hlt⟩)).eval_mono hM_ge)
            rw [soSat_exStr_unique_bin hV_len (fun w _ => by
              rw [ihhs ⟨idx, hlt⟩ inVars (sBase + idx) nBase (sBase + m)
                ρ _ hpos (fun i => by have := hin i; omega) (by omega)]
              simp only [updateEnv_same]
              have hxs : (fun i => binWordToNat (updateEnv σ' (sBase + idx) w (inVars i))) = xs :=
                funext fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_eq i]
              rw [hxs])]
            let w_idx := padBinWord
              ((polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) (sumInputLens inVars)).eval ρ σ') V_idx
            exact ih (idx + 1) (updateEnv σ' (sBase + idx) w_idx) (by omega)
              (fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_eq i])
              (by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by omega)), hout_eq])
              (fun j hj => by
                rcases Nat.lt_or_ge j idx with hji | hge
                · rw [updateEnv_ne _ _ (by omega)]; exact hprev j hji
                · obtain rfl : j = idx := by omega
                  rw [updateEnv_same]; exact binWordToNat_padBinWord hV_len)
      exact hstep m 0 σ (Nat.add_zero m) (fun _ => rfl) rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  | lrn base step0 step1 bound ih_base ih_st0 ih_st1 ih_bnd =>
      intro inVars outVar nBase sBase ρ σ _ hin hout
      dsimp only [pv1FuncEval, evalPV1Pure, evalPV1]
      let xs := fun i => binWordToNat (σ (inVars i))
      let x0 := xs 0; let rest := tailEnv xs
      let N := (σ (inVars 0)).length; let L := bitLen x0
      let tM := sumInputLens inVars; let M := tM.eval ρ σ
      let pLRN := lenPoly (.lrn base step0 step1 bound); let W := pLRN.eval M + 1
      let tW := NumTerm.add (polyBoundNumTerm pLRN tM) .one
      have hM_ge : maxBitLen xs ≤ M := maxBitLen_le_sumInputLens inVars ρ σ
      have hL_le_N : L ≤ N := bitLen_binWordToNat_le _
      have htW_mv : tW.maxVar = 0 := by
        dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm pLRN tM (maxVar_sumInputLens inVars)]; rfl
      have htW_eval : ∀ (ρ' : Nat → Nat) (σ' : Nat → Word),
          (∀ i, σ' (inVars i) = σ (inVars i)) → tW.eval ρ' σ' = W := fun ρ' σ' hσ' => by
        change (polyBoundNumTerm pLRN tM).eval ρ' σ' + 1 = W
        rw [eval_polyBoundNumTerm, sumInputLens_congr inVars ρ' ρ σ' σ (fun i => by rw [hσ' i])]
      let pref (s : Nat) : Nat :=
        evalLRN (evalPV1 defaultOracleFamily base rest)
          (fun c p => evalPV1 defaultOracleFamily step0 (consEnv c (consEnv p rest)))
          (fun c p => evalPV1 defaultOracleFamily step1 (consEnv c (consEnv p rest)))
          (fun c => evalPV1 defaultOracleFamily bound (consEnv c rest))
          (x0 / 2 ^ (L - s))
      have hpref_len : ∀ s : Nat, bitLen (pref s) ≤ W := fun s => by
        have hxs_s : maxBitLen (consEnv (x0 / 2 ^ (L - s)) rest) ≤ M := by
          rw [maxBitLen_consEnv]
          refine Nat.max_le.mpr ⟨?_, Nat.le_trans (maxBitLen_tailEnv_le xs) hM_ge⟩
          rw [bitLen_div_two_pow]
          exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (bitLen_le_maxBitLen xs 0) hM_ge)
        exact Nat.le_succ_of_le (Nat.le_trans
          (pv1_rel_poly_bitLen defaultOracleFamily (.lrn base step0 step1 bound)
            (consEnv (x0 / 2 ^ (L - s)) rest))
          (pLRN.eval_mono hxs_s))
      have hpref0 : pref 0 = evalPV1Pure base rest := by
        dsimp only [pref]; rw [Nat.sub_zero, Nat.div_eq_of_lt (lt_two_pow_bitLen x0), evalLRN]; rfl
      have hprefL : pref L =
          evalLRN (evalPV1 defaultOracleFamily base rest)
            (fun c p => evalPV1 defaultOracleFamily step0 (consEnv c (consEnv p rest)))
            (fun c p => evalPV1 defaultOracleFamily step1 (consEnv c (consEnv p rest)))
            (fun c => evalPV1 defaultOracleFamily bound (consEnv c rest)) x0 := by
        dsimp only [pref]; rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]
      have hvL_iff : ∀ body : SOForm,
          SOSat ρ σ (.bEx nBase (.add (.len (inVars 0)) .one)
            (.and (.s0 (isBinBitLenForm (inVars 0) (.var nBase) (nBase + 4))) body)) ↔
            SOSat (updateEnv ρ nBase L) σ body := fun body => by
        dsimp only [SOSat, NumTerm.eval, NumTerm.evalLen]
        constructor
        · rintro ⟨v, _, hv, hbd⟩
          rw [sat_isBinBitLenForm _ σ (inVars 0) (.var nBase) (nBase + 4)
            (by dsimp [NumTerm.maxVar]; omega), decide_eq_true_eq] at hv
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hv; rwa [hv] at hbd
        · intro hbd; refine ⟨L, by omega, ?_, hbd⟩
          rw [sat_isBinBitLenForm _ σ (inVars 0) (.var nBase) (nBase + 4)
            (by dsimp [NumTerm.maxVar]; omega), decide_eq_true_eq]
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]; rfl
      rw [hvL_iff]
      let ρ₁ := updateEnv ρ nBase L
      let tabForm := lrnTableBodyForm (inVars 0) outVar tM tW (lenPoly bound) (lenPoly step0)
        (lenPoly step1) nBase sBase
        (pv1FuncEval base (fun j => inVars j.succ) (sBase + 1) (nBase + 6) (sBase + 8))
        (pv1FuncEval bound (Fin.cases (sBase + 3) (fun j => inVars j.succ))
          (sBase + 6) (nBase + 6) (sBase + 8))
        (pv1FuncEval step0 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) (fun j => inVars j.succ)))
          (sBase + 7) (nBase + 6) (sBase + 8))
        (pv1FuncEval step1 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) (fun j => inVars j.succ)))
          (sBase + 7) (nBase + 6) (sBase + 8))
      have hTab_body : ∀ wTab : Word,
          (SOSat ρ₁ (updateEnv σ sBase wTab) tabForm ↔
            (binWordToNat (extractRow wTab W 0) = evalPV1Pure base rest ∧
             (∀ s < L,
               let d := L - 1 - s; let cur := x0 / 2 ^ d
               binWordToNat (extractRow wTab W (s + 1)) =
                 min (if x0.testBit d then
                        evalPV1Pure step1 (consEnv cur (consEnv (binWordToNat (extractRow wTab W s)) rest))
                      else
                        evalPV1Pure step0 (consEnv cur (consEnv (binWordToNat (extractRow wTab W s)) rest)))
                     (evalPV1Pure bound (consEnv cur rest))) ∧
             binWordToNat (σ outVar) = binWordToNat (extractRow wTab W L))) := by
        intro wTab
        let rowV := fun s => binWordToNat (extractRow wTab W s)
        let σT := updateEnv σ sBase wTab
        have hin_T : ∀ i, σT (inVars i) = σ (inVars i) := fun i => updateEnv_ne _ _ (Nat.ne_of_lt (hin i))
        have hP1 : SOSat ρ₁ σT (.exStr (sBase + 1) tW
            (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 1) sBase tW .zero))
              (pv1FuncEval base (fun j => inVars j.succ) (sBase + 1) (nBase + 6) (sBase + 8)))) ↔
            rowV 0 = evalPV1Pure base rest := by
          rw [soSat_exStr_rowCopy (by omega) (by omega) htW_mv (htW_eval _ σT hin_T)
            (fun _ => htW_eval _ _ fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_T i])
            (fun _ _ => rfl)]
          rw [show σT sBase = wTab from updateEnv_same _ _ _, show NumTerm.zero.eval ρ₁ σT = 0 from rfl,
            ih_base (fun j => inVars j.succ) (sBase + 1) (nBase + 6) (sBase + 8)
              ρ₁ _ (by omega) (fun j => by have := hin j.succ; omega) (by omega)]
          simp only [updateEnv_same]
          have hrest : (fun j => binWordToNat
              (updateEnv σT (sBase + 1) (extractRow wTab W 0) (inVars j.succ))) = rest :=
            funext fun j => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin j.succ; omega)), hin_T j.succ]; rfl
          rw [hrest]
        have hP2 := lrnStepBodyForm_iff step0 step1 bound inVars nBase sBase W pLRN ρ₁ σ wTab hin
          (updateEnv_same _ _ _) (by rw [sumInputLens_congr inVars ρ₁ ρ σ σ (fun _ => rfl)])
          (fun inB ρ' σ' hB => ih_bnd inB (sBase + 6) (nBase + 6) (sBase + 8)
            ρ' σ' (by omega) hB (by omega))
          (fun b inS ρ' σ' hS => by
            cases b
            · exact ih_st0 inS (sBase + 7) (nBase + 6) (sBase + 8) ρ' σ' (by omega) hS (by omega)
            · exact ih_st1 inS (sBase + 7) (nBase + 6) (sBase + 8) ρ' σ' (by omega) hS (by omega))
        have hP3 : SOSat ρ₁ σT (.exStr (sBase + 2) tW
            (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 2) sBase tW (.var nBase)))
              (.s0 (binEqForm outVar (sBase + 2) (nBase + 4))))) ↔
            binWordToNat (σ outVar) = rowV L := by
          rw [soSat_exStr_rowCopy (by omega) (by omega) htW_mv (htW_eval _ σT hin_T)
            (fun _ => htW_eval _ _ fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_T i])
            (fun _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_ne _ _ (by omega))]
          rw [show σT sBase = wTab from updateEnv_same _ _ _,
            show (NumTerm.var nBase).eval ρ₁ σT = L from updateEnv_same _ _ _]
          dsimp only [SOSat, σT]
          rw [sat_binEqForm, decide_eq_true_eq, updateEnv_same,
            updateEnv_ne _ _ (Nat.ne_of_lt (by omega : outVar < sBase + 2)),
            updateEnv_ne _ _ (Nat.ne_of_lt hout)]
        dsimp only [tabForm, lrnTableBodyForm]; exact and_congr hP1 (and_congr hP2 hP3)
      dsimp only [SOSat]
      rw [show (NumTerm.mul (.add (.len (inVars 0)) .one) tW).eval ρ₁ σ = (N + 1) * W by
        change ((σ (inVars 0)).length + 1) * tW.eval ρ₁ σ = (N + 1) * W
        rw [htW_eval ρ₁ σ (fun _ => rfl)]]
      constructor
      · rintro ⟨wTab, _, hbody⟩
        obtain ⟨hr0, hstep, hout_eq⟩ := (hTab_body wTab).mp hbody
        have hind : ∀ s ≤ L, binWordToNat (extractRow wTab W s) = pref s := by
          intro s; induction s with
          | zero => intro _; exact hr0.trans hpref0.symm
          | succ s ih =>
              intro hs1; rw [hstep s (by omega), ih (by omega)]
              exact (lrn_prefix_step (evalPV1Pure base rest)
                (fun c p => evalPV1Pure step0 (consEnv c (consEnv p rest)))
                (fun c p => evalPV1Pure step1 (consEnv c (consEnv p rest)))
                (fun c => evalPV1Pure bound (consEnv c rest)) x0 s (by omega)).symm
        rw [hout_eq, hind L (Nat.le_refl L), hprefL]
      · intro hout_eq
        let wT : Word := tab ((N + 1) * W) (fun idx => (pref (idx / W)).testBit (idx % W))
        have hrow_wT : ∀ s ≤ N, binWordToNat (extractRow wT W s) = pref s := fun s hsN => by
          unfold binWordToNat; dsimp only [extractRow]
          rw [tab_length, ← sumPow2Bits_testBit_eq_of_lt W (pref s)
            (bitLen_le_iff_lt_two_pow.mp (hpref_len s))]
          refine sumPow2Bits_congr fun j hjW => ?_
          have hlt_idx : s * W + j < (N + 1) * W := by
            have h1 : (s + 1) * W ≤ (N + 1) * W := Nat.mul_le_mul_right W (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          dsimp only [wT]
          rw [lookup_tab, decide_eq_true hjW, Bool.true_and,
            lookup_tab, decide_eq_true hlt_idx, Bool.true_and]
          obtain ⟨hd, hm⟩ := div_mod_row_col (r := s) hjW; rw [hd, hm]
        refine ⟨wT, tab_length _ _, (hTab_body wT).mpr ⟨?_, ?_, ?_⟩⟩
        · rw [hrow_wT 0 (Nat.zero_le N)]; exact hpref0
        · intro s hsL; rw [hrow_wT (s + 1) (by omega), hrow_wT s (by omega)]
          exact lrn_prefix_step (evalPV1Pure base rest)
            (fun c p => evalPV1Pure step0 (consEnv c (consEnv p rest)))
            (fun c p => evalPV1Pure step1 (consEnv c (consEnv p rest)))
            (fun c => evalPV1Pure bound (consEnv c rest)) x0 s hsL
        · rw [hrow_wT L hL_le_N, hprefL]; exact hout_eq
  | oracleF hb | oracleG hb => cases hb

/-- Bind the value of a pure `PV1Term false ctx` to a fresh string variable `Z`. -/
def bindPV1Term {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Z nBase sNext : Nat) (body : SOForm) : SOForm :=
  let tL := polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)
  .exStr Z tL (.and (pv1FuncEval t.toFunc sMap Z nBase sNext) body)
/-- `bindPV1Term` preserves `IsSigma11b = true`. -/
theorem isSigma11b_bindPV1Term {ctx : Nat} (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (Z nBase sNext : Nat) (body : SOForm) (hb : IsSigma11b body = true) :
    IsSigma11b (bindPV1Term t sMap Z nBase sNext body) = true := by
  dsimp only [bindPV1Term, IsSigma11b]; rw [isSigma11b_pv1FuncEval, hb]; rfl
/-- Semantic evaluation of `bindPV1Term` binds `Z` to `padBinWord L (evalTermPure ... t)`. -/
theorem soSat_bindPV1Term {ctx : Nat} (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (Z nBase sNext : Nat) (body : SOForm)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hpos : 0 < nBase) (hsMap : ∀ i : Fin ctx, sMap i < Z) (hZ : Z < sNext) :
    let V := evalTermPure (fun i => binWordToNat (σ (sMap i))) t
    let L := (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)).eval ρ σ
    bitLen V ≤ L ∧
    (SOSat ρ σ (bindPV1Term t sMap Z nBase sNext body) ↔
      SOSat ρ (updateEnv σ Z (padBinWord L V)) body) := by
  intro V L
  have hV_len : bitLen V ≤ L := by
    dsimp only [L, V]; rw [eval_polyBoundNumTerm, ← evalPV1Pure_termToFunc]
    exact Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily t.toFunc _)
      ((lenPoly t.toFunc).eval_mono (maxBitLen_le_sumInputLens sMap ρ σ))
  refine ⟨hV_len, soSat_exStr_unique_bin hV_len fun w _ => ?_⟩
  rw [pv1FuncEval_sat_iff t.toFunc sMap Z nBase sNext ρ _ hpos
    (fun i => Nat.lt_trans (hsMap i) hZ) hZ, evalPV1Pure_termToFunc]
  simp only [updateEnv_same]
  have hs : (fun i => binWordToNat (updateEnv σ Z w (sMap i))) = (fun i => binWordToNat (σ (sMap i))) :=
    funext fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (hsMap i))]
  rw [hs]

/-- Polarity-aware two-sorted translation of an atomic `BussForm` (`eq` / `le`). -/
def rsuvAtomAux {ctx : Nat} (pol isLe : Bool) (t₁ t₂ : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat) : SOForm :=
  let atom := if isLe then binLeForm sBase (sBase + 1) nBase else binEqForm sBase (sBase + 1) nBase
  bindPV1Term t₁ sMap sBase nBase (sBase + 2)
    (bindPV1Term t₂ sMap (sBase + 1) nBase (sBase + 2) (.s0 (if pol then atom else .neg atom)))
/-- Polarity-aware two-sorted translation of bounded quantifiers `.exB` / `.allB`. -/
def rsuvQuantBAux {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat) (body : SOForm) : SOForm :=
  let Zt := sBase; let Xnew := sBase + 1; let sRec := sBase + 2
  if useEx then
    bindPV1Term t sMap Zt nBase sRec (.exStr Xnew (.len Zt) (.and (.s0 (binLeForm Xnew Zt nBase)) body))
  else
    bindPV1Term t sMap Zt nBase sRec (.allStr Xnew (.len Zt) (.or (.s0 (.neg (binLeForm Xnew Zt nBase))) body))
/-- Polarity-aware two-sorted translation of sharply bounded quantifiers `.exSharp` / `.allSharp`. -/
def rsuvQuantSharpAux {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat) (body : SOForm) : SOForm :=
  let Zt := sBase; let C := sBase + 1; let Xnew := sBase + 2; let sRec := sBase + 3
  let vK := nBase; let jy := nBase + 1; let nRec := nBase + 2
  let inner := bindNumToBinForm jy Zt C Xnew nRec body
  bindPV1Term t sMap Zt nRec sRec
    (.bEx vK (.add (.len Zt) .one)
      (.and (.s0 (isBinBitLenForm Zt (.var vK) nRec))
        (if useEx then .bEx jy (.add (.var vK) .one) inner else .bAll jy (.add (.var vK) .one) inner)))

/-- Polarity-aware syntactic translation of arbitrary `BussForm ctx` into `SOForm` (`NNF`). -/
def rsuvBussAux (pol : Bool) : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → Nat → BussForm ctx → SOForm
  | _, _, _, _, .bot => .s0 (.const (!pol))
  | _, _, _, _, .top => .s0 (.const pol)
  | _, sMap, nBase, sBase, .eq t₁ t₂ => rsuvAtomAux pol false t₁ t₂ sMap nBase sBase
  | _, sMap, nBase, sBase, .le t₁ t₂ => rsuvAtomAux pol true t₁ t₂ sMap nBase sBase
  | _, sMap, nBase, sBase, .neg φ => rsuvBussAux (!pol) sMap nBase sBase φ
  | _, sMap, nBase, sBase, .conj φ ψ =>
      if pol then .and (rsuvBussAux true sMap nBase sBase φ) (rsuvBussAux true sMap nBase sBase ψ)
      else .or (rsuvBussAux false sMap nBase sBase φ) (rsuvBussAux false sMap nBase sBase ψ)
  | _, sMap, nBase, sBase, .disj φ ψ =>
      if pol then .or (rsuvBussAux true sMap nBase sBase φ) (rsuvBussAux true sMap nBase sBase ψ)
      else .and (rsuvBussAux false sMap nBase sBase φ) (rsuvBussAux false sMap nBase sBase ψ)
  | _, sMap, nBase, sBase, .impl φ ψ =>
      if pol then .or (rsuvBussAux false sMap nBase sBase φ) (rsuvBussAux true sMap nBase sBase ψ)
      else .and (rsuvBussAux true sMap nBase sBase φ) (rsuvBussAux false sMap nBase sBase ψ)
  | _, sMap, nBase, sBase, .exB t φ =>
      rsuvQuantBAux pol t sMap nBase sBase (rsuvBussAux pol (Fin.cases (sBase + 1) sMap) nBase (sBase + 2) φ)
  | _, sMap, nBase, sBase, .allB t φ =>
      rsuvQuantBAux (!pol) t sMap nBase sBase (rsuvBussAux pol (Fin.cases (sBase + 1) sMap) nBase (sBase + 2) φ)
  | _, sMap, nBase, sBase, .exSharp t φ =>
      rsuvQuantSharpAux pol t sMap nBase sBase
        (rsuvBussAux pol (Fin.cases (sBase + 2) sMap) (nBase + 2) (sBase + 3) φ)
  | _, sMap, nBase, sBase, .allSharp t φ =>
      rsuvQuantSharpAux (!pol) t sMap nBase sBase
        (rsuvBussAux pol (Fin.cases (sBase + 2) sMap) (nBase + 2) (sBase + 3) φ)

private theorem isSigma11b_rsuvQuantSharpAux {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat) (body : SOForm) (hb : IsSigma11b body = true) :
    IsSigma11b (rsuvQuantSharpAux useEx t sMap nBase sBase body) = true := by
  dsimp only [rsuvQuantSharpAux]; refine isSigma11b_bindPV1Term t sMap _ _ _ _ ?_
  cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true, IsSigma11b, Bool.true_and] <;>
    exact isSigma11b_bindNumToBinForm _ _ _ _ _ _ hb

/-- Every sharply bounded `BussForm` (`IsSigma0b = true`) translates to `IsSigma11b = true` in both
polarities (`true` and `false`). -/
theorem isSigma0b_imp_isSigma11b_rsuvBussAux : ∀ {ctx : Nat} (φ : BussForm ctx)
    (pol : Bool) (sMap : Fin ctx → Nat) (nBase sBase : Nat),
    IsSigma0b φ = true → IsSigma11b (rsuvBussAux pol sMap nBase sBase φ) = true
  | _, .bot, _, _, _, _, _ | _, .top, _, _, _, _, _ => rfl
  | _, .eq t₁ t₂, _, sMap, _, _, _ | _, .le t₁ t₂, _, sMap, _, _, _ =>
      isSigma11b_bindPV1Term t₁ sMap _ _ _ _ (isSigma11b_bindPV1Term t₂ sMap _ _ _ _ rfl)
  | _, .neg φ, pol, sMap, nBase, sBase, h =>
      isSigma0b_imp_isSigma11b_rsuvBussAux φ (!pol) sMap nBase sBase h
  | _, .conj φ ψ, pol, _, _, _, h | _, .disj φ ψ, pol, _, _, _, h
  | _, .impl φ ψ, pol, _, _, _, h => by
      simp only [IsSigma0b, Bool.and_eq_true] at h
      cases pol <;> simp only [rsuvBussAux, ↓reduceIte, Bool.false_eq_true, IsSigma11b] <;>
        rw [isSigma0b_imp_isSigma11b_rsuvBussAux φ _ _ _ _ h.1,
          isSigma0b_imp_isSigma11b_rsuvBussAux ψ _ _ _ _ h.2] <;> rfl
  | _, .exSharp t φ, pol, sMap, nBase, sBase, h =>
      isSigma11b_rsuvQuantSharpAux pol t sMap nBase sBase _
        (isSigma0b_imp_isSigma11b_rsuvBussAux φ pol _ _ _ h)
  | _, .allSharp t φ, pol, sMap, nBase, sBase, h =>
      isSigma11b_rsuvQuantSharpAux (!pol) t sMap nBase sBase _
        (isSigma0b_imp_isSigma11b_rsuvBussAux φ pol _ _ _ h)
  | _, .exB _ _, _, _, _, _, h | _, .allB _ _, _, _, _, _, h => by cases h

/-- Every `Σ₁ᵇ` `BussForm` (`IsSigma1b = true`) translates to `IsSigma11b = true` at positive
polarity (`pol = true`). -/
theorem isSigma1b_imp_isSigma11b_rsuvBussAux : ∀ {ctx : Nat} (φ : BussForm ctx)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat),
    IsSigma1b φ = true → IsSigma11b (rsuvBussAux true sMap nBase sBase φ) = true
  | _, .bot, _, _, _, _ | _, .top, _, _, _, _ => rfl
  | _, .eq t₁ t₂, sMap, _, _, _ | _, .le t₁ t₂, sMap, _, _, _ =>
      isSigma11b_bindPV1Term t₁ sMap _ _ _ _ (isSigma11b_bindPV1Term t₂ sMap _ _ _ _ rfl)
  | _, .neg φ, sMap, nBase, sBase, h => isSigma0b_imp_isSigma11b_rsuvBussAux φ false sMap nBase sBase h
  | _, .conj φ ψ, _, _, _, h | _, .disj φ ψ, _, _, _, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [rsuvBussAux, ↓reduceIte, IsSigma11b]
      rw [isSigma1b_imp_isSigma11b_rsuvBussAux φ _ _ _ h.1, isSigma1b_imp_isSigma11b_rsuvBussAux ψ _ _ _ h.2]; rfl
  | _, .impl φ ψ, _, _, _, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [rsuvBussAux, ↓reduceIte, IsSigma11b]
      rw [isSigma0b_imp_isSigma11b_rsuvBussAux φ false _ _ _ h.1, isSigma1b_imp_isSigma11b_rsuvBussAux ψ _ _ _ h.2]; rfl
  | _, .exB t φ, sMap, _, _, h => by
      dsimp only [rsuvBussAux, rsuvQuantBAux, ↓reduceIte]
      refine isSigma11b_bindPV1Term t sMap _ _ _ _ ?_
      dsimp only [IsSigma11b]; rw [isSigma1b_imp_isSigma11b_rsuvBussAux φ _ _ _ h]; rfl
  | _, .exSharp t φ, sMap, nBase, sBase, h =>
      isSigma11b_rsuvQuantSharpAux true t sMap nBase sBase _ (isSigma1b_imp_isSigma11b_rsuvBussAux φ _ _ _ h)
  | _, .allSharp t φ, sMap, nBase, sBase, h =>
      isSigma11b_rsuvQuantSharpAux false t sMap nBase sBase _ (isSigma1b_imp_isSigma11b_rsuvBussAux φ _ _ _ h)
  | _, .allB _ _, _, _, _, h => by cases h

/-- Semantic evaluation of `rsuvAtomAux`. -/
theorem rsuvAtomAux_eval_iff {ctx : Nat} (pol isLe : Bool) (t₁ t₂ : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (hpos : 0 < nBase) (hsMap : ∀ i : Fin ctx, sMap i < sBase) :
    let env := fun i => binWordToNat (σ (sMap i))
    SOSat ρ σ (rsuvAtomAux pol isLe t₁ t₂ sMap nBase sBase) ↔
      (if isLe then decide (evalTermPure env t₁ ≤ evalTermPure env t₂)
       else decide (evalTermPure env t₁ = evalTermPure env t₂)) = pol := by
  intro env; dsimp only [rsuvAtomAux]
  let L₁ := (polyBoundNumTerm (lenPoly t₁.toFunc) (sumInputLens sMap)).eval ρ σ
  let σ₁ := updateEnv σ sBase (padBinWord L₁ (evalTermPure env t₁))
  obtain ⟨hV1, hiff1⟩ := soSat_bindPV1Term t₁ sMap sBase nBase (sBase + 2) _ ρ σ hpos hsMap (by omega)
  rw [hiff1]; change SOSat ρ σ₁ _ ↔ _
  have hs₁ : (fun i => binWordToNat (σ₁ (sMap i))) = env :=
    funext fun i => by dsimp [σ₁]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (hsMap i))]
  let L₂ := (polyBoundNumTerm (lenPoly t₂.toFunc) (sumInputLens sMap)).eval ρ σ₁
  let σ₂ := updateEnv σ₁ (sBase + 1) (padBinWord L₂ (evalTermPure (fun i => binWordToNat (σ₁ (sMap i))) t₂))
  obtain ⟨hV2, hiff2⟩ := soSat_bindPV1Term t₂ sMap (sBase + 1) nBase (sBase + 2) _ ρ σ₁ hpos
    (fun i => by have := hsMap i; omega) (by omega)
  rw [hiff2]; change SOSat ρ σ₂ _ ↔ _
  have hz1 : binWordToNat (σ₂ sBase) = evalTermPure env t₁ := by
    dsimp [σ₂, σ₁]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]; exact binWordToNat_padBinWord hV1
  have hz2 : binWordToNat (σ₂ (sBase + 1)) = evalTermPure env t₂ := by
    dsimp [σ₂]; rw [updateEnv_same, binWordToNat_padBinWord hV2, hs₁]
  cases isLe <;> cases pol <;>
    simp only [↓reduceIte, Bool.false_eq_true, SOSat, satSigmaB0, sat_binEqForm, sat_binLeForm,
      hz1, hz2, Bool.not_eq_true']

/-- Semantic evaluation of `rsuvQuantBAux`. -/
theorem rsuvQuantBAux_eval_iff {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat) (body : SOForm) (pred : Nat → Prop)
    (ρ : Nat → Nat) (σ : Nat → Word) (hpos : 0 < nBase) (hsMap : ∀ i : Fin ctx, sMap i < sBase)
    (hbody : ∀ (σ₁ : Nat → Word) (w : Word), (∀ i, σ₁ (sMap i) = σ (sMap i)) →
      (SOSat ρ (updateEnv σ₁ (sBase + 1) w) body ↔ pred (binWordToNat w))) :
    SOSat ρ σ (rsuvQuantBAux useEx t sMap nBase sBase body) ↔
      (if useEx then ∃ y ≤ evalTermPure (fun i => binWordToNat (σ (sMap i))) t, pred y
       else ∀ y ≤ evalTermPure (fun i => binWordToNat (σ (sMap i))) t, pred y) := by
  let B := evalTermPure (fun i => binWordToNat (σ (sMap i))) t
  dsimp only [rsuvQuantBAux]
  let Lt := (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)).eval ρ σ
  cases useEx with
  | true =>
      simp only [↓reduceIte]
      obtain ⟨hB_len, hiff⟩ := soSat_bindPV1Term t sMap sBase nBase (sBase + 2) _ ρ σ hpos hsMap (by omega)
      rw [hiff]
      let σ₁ := updateEnv σ sBase (padBinWord Lt B)
      have hσ₁_in : ∀ i, σ₁ (sMap i) = σ (sMap i) := fun i => updateEnv_ne _ _ (Nat.ne_of_lt (hsMap i))
      have hZt_val : binWordToNat (σ₁ sBase) = B := by
        dsimp [σ₁]; rw [updateEnv_same]; exact binWordToNat_padBinWord hB_len
      dsimp only [SOSat]
      rw [show (NumTerm.len sBase).eval ρ σ₁ = Lt by
        dsimp [NumTerm.eval, NumTerm.evalLen, σ₁]; rw [updateEnv_same, length_padBinWord]]
      constructor
      · rintro ⟨w, _, hle, hφ⟩
        rw [sat_binLeForm, decide_eq_true_eq, updateEnv_same,
          updateEnv_ne _ _ (by omega : sBase ≠ sBase + 1), hZt_val] at hle
        exact ⟨binWordToNat w, hle, (hbody σ₁ w hσ₁_in).mp hφ⟩
      · rintro ⟨y, hy_le, hpy⟩
        have hy_bl : bitLen y ≤ Lt := Nat.le_trans (bitLen_mono hy_le) hB_len
        let w := padBinWord Lt y
        refine ⟨w, length_padBinWord _ _, ?_, ?_⟩
        · rw [sat_binLeForm, decide_eq_true_eq, updateEnv_same,
            updateEnv_ne _ _ (by omega : sBase ≠ sBase + 1), binWordToNat_padBinWord hy_bl, hZt_val]; exact hy_le
        · rw [hbody σ₁ w hσ₁_in, binWordToNat_padBinWord hy_bl]; exact hpy
  | false =>
      simp only [↓reduceIte, Bool.false_eq_true]
      let σ₁ := updateEnv σ sBase (padBinWord Lt B)
      obtain ⟨hB_len, hiff⟩ := soSat_bindPV1Term t sMap sBase nBase (sBase + 2) _ ρ σ hpos hsMap (by omega)
      rw [hiff]; change SOSat ρ σ₁ _ ↔ _
      have hσ₁_in : ∀ i, σ₁ (sMap i) = σ (sMap i) := fun i => updateEnv_ne _ _ (Nat.ne_of_lt (hsMap i))
      have hZt_val : binWordToNat (σ₁ sBase) = B := by
        dsimp [σ₁]; rw [updateEnv_same]; exact binWordToNat_padBinWord hB_len
      dsimp only [SOSat]
      rw [show (NumTerm.len sBase).eval ρ σ₁ = Lt by
        dsimp [NumTerm.eval, NumTerm.evalLen, σ₁]; rw [updateEnv_same, length_padBinWord]]
      constructor
      · intro hall y hy_le
        have hy_bl : bitLen y ≤ Lt := Nat.le_trans (bitLen_mono hy_le) hB_len
        let w := padBinWord Lt y
        have hw := hall w (length_padBinWord _ _)
        simp only [satSigmaB0, sat_binLeForm, Bool.not_eq_true', decide_eq_false_iff_not,
          updateEnv_same, updateEnv_ne _ _ (by omega : sBase ≠ sBase + 1)] at hw
        rw [hZt_val, show binWordToNat w = y from binWordToNat_padBinWord hy_bl] at hw
        rcases hw with hgt | hφ
        · exact absurd hy_le hgt
        · have hpy := (hbody σ₁ w hσ₁_in).mp hφ
          rwa [show binWordToNat w = y from binWordToNat_padBinWord hy_bl] at hpy
      · intro hall w _
        simp only [satSigmaB0, sat_binLeForm, Bool.not_eq_true', decide_eq_false_iff_not,
          updateEnv_same, updateEnv_ne _ _ (by omega : sBase ≠ sBase + 1)]
        rw [hZt_val]
        rcases Nat.lt_or_ge B (binWordToNat w) with hgt | hle
        · exact Or.inl (by omega)
        · exact Or.inr ((hbody σ₁ w hσ₁_in).mpr (hall (binWordToNat w) hle))

/-- Semantic evaluation of `rsuvQuantSharpAux`. -/
theorem rsuvQuantSharpAux_eval_iff {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat) (body : SOForm) (pred : Nat → Prop)
    (ρ : Nat → Nat) (σ : Nat → Word) (hsMap : ∀ i : Fin ctx, sMap i < sBase)
    (hbody : ∀ (ρ' : Nat → Nat) (σ' : Nat → Word) (w : Word),
      (∀ i, σ' (sMap i) = σ (sMap i)) → (SOSat ρ' (updateEnv σ' (sBase + 2) w) body ↔ pred (binWordToNat w))) :
    SOSat ρ σ (rsuvQuantSharpAux useEx t sMap nBase sBase body) ↔
      (if useEx then ∃ y ≤ bitLen (evalTermPure (fun i => binWordToNat (σ (sMap i))) t), pred y
       else ∀ y ≤ bitLen (evalTermPure (fun i => binWordToNat (σ (sMap i))) t), pred y) := by
  let K := bitLen (evalTermPure (fun i => binWordToNat (σ (sMap i))) t)
  dsimp only [rsuvQuantSharpAux]
  let B := evalTermPure (fun i => binWordToNat (σ (sMap i))) t
  let Lt := (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)).eval ρ σ
  obtain ⟨hB_len, hiff⟩ := soSat_bindPV1Term t sMap sBase (nBase + 2) (sBase + 3) _ ρ σ (by omega) hsMap (by omega)
  rw [hiff]
  let σ₁ := updateEnv σ sBase (padBinWord Lt B)
  have hσ₁_in : ∀ i, σ₁ (sMap i) = σ (sMap i) := fun i => updateEnv_ne _ _ (Nat.ne_of_lt (hsMap i))
  have hZt_val : binWordToNat (σ₁ sBase) = B := by dsimp [σ₁]; rw [updateEnv_same]; exact binWordToNat_padBinWord hB_len
  have hZt_len : (σ₁ sBase).length = Lt := by dsimp [σ₁]; rw [updateEnv_same]; exact length_padBinWord _ _
  have hvK_iff : ∀ restB : SOForm,
      SOSat ρ σ₁ (.bEx nBase (.add (.len sBase) .one)
        (.and (.s0 (isBinBitLenForm sBase (.var nBase) (nBase + 2))) restB)) ↔
        SOSat (updateEnv ρ nBase K) σ₁ restB := fun restB => by
    dsimp only [SOSat, NumTerm.eval, NumTerm.evalLen]; rw [hZt_len]
    constructor
    · rintro ⟨v, _, hv, hbd⟩
      rw [sat_isBinBitLenForm _ σ₁ sBase (.var nBase) (nBase + 2)
        (by dsimp [NumTerm.maxVar]; omega), decide_eq_true_eq, hZt_val] at hv
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hv; rwa [hv] at hbd
    · intro hbd; refine ⟨K, Nat.lt_succ_of_le hB_len, ?_, hbd⟩
      rw [sat_isBinBitLenForm _ σ₁ sBase (.var nBase) (nBase + 2)
        (by dsimp [NumTerm.maxVar]; omega), decide_eq_true_eq, hZt_val]
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]; rfl
  rw [hvK_iff]
  let ρ₁ := updateEnv ρ nBase K
  have hinner : ∀ y : Nat, y ≤ K →
      (SOSat (updateEnv ρ₁ (nBase + 1) y) σ₁
        (bindNumToBinForm (nBase + 1) sBase (sBase + 1) (sBase + 2) (nBase + 2) body) ↔ pred y) := fun y hyK => by
    have hy_le : updateEnv ρ₁ (nBase + 1) y (nBase + 1) ≤ (σ₁ sBase).length + 1 := by
      rw [updateEnv_same, hZt_len]; exact Nat.le_trans hyK (Nat.le_trans hB_len (Nat.le_succ Lt))
    rw [soSat_bindNumToBinForm (by omega) hy_le (by omega) (by omega) (by omega) (fun wC wX => by
      rw [hbody _ (updateEnv σ₁ (sBase + 1) wC) wX (fun i => by
          rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)), hσ₁_in i]),
        hbody _ σ₁ wX hσ₁_in])]
    rw [updateEnv_same, hZt_len, hbody _ σ₁ _ hσ₁_in,
      binWordToNat_padBinWord (Nat.le_trans (bitLen_le_self y)
        (Nat.le_trans hyK (Nat.le_trans hB_len (Nat.le_succ Lt))))]
  have hvK_ev : (NumTerm.add (.var nBase) .one).eval ρ₁ σ₁ = K + 1 := by
    dsimp [NumTerm.eval, NumTerm.evalLen, ρ₁]; rw [updateEnv_same]
  cases useEx with
  | true =>
      simp only [↓reduceIte, SOSat]; rw [hvK_ev]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, Nat.lt_succ_iff.mp hy, (hinner y (Nat.lt_succ_iff.mp hy)).mp h⟩,
             fun ⟨y, hy, h⟩ => ⟨y, Nat.lt_succ_of_le hy, (hinner y hy).mpr h⟩⟩
  | false =>
      simp only [↓reduceIte, Bool.false_eq_true, SOSat]; rw [hvK_ev]
      exact ⟨fun hall y hy => (hinner y hy).mp (hall y (Nat.lt_succ_of_le hy)),
             fun hall y hy => (hinner y (Nat.lt_succ_iff.mp hy)).mpr (hall y (Nat.lt_succ_iff.mp hy))⟩

/-- Choice-free characterization of `l.all p = false`. -/
theorem list_all_eq_false_iff {α : Type _} (l : List α) (p : α → Bool) :
    l.all p = false ↔ ∃ x ∈ l, p x = false := by
  induction l with
  | nil => exact ⟨Bool.noConfusion, fun ⟨_, m, _⟩ => False.elim (List.not_mem_nil m)⟩
  | cons a t ih =>
      cases hpa : p a with
      | false =>
          exact ⟨fun _ => ⟨a, List.mem_cons_self, hpa⟩, fun _ => by simp only [List.all_cons, hpa, Bool.false_and]⟩
      | true =>
          simp only [List.all_cons, hpa, Bool.true_and, ih, List.mem_cons]
          exact ⟨fun ⟨x, hx, hpx⟩ => ⟨x, Or.inr hx, hpx⟩, fun ⟨x, hx, hpx⟩ =>
            hx.elim (fun e => by rw [e, hpa] at hpx; exact Bool.noConfusion hpx) (fun m => ⟨x, m, hpx⟩)⟩

/-- Constructive polarity-preserving truth theorem for `rsuvBussAux` (`[propext, Quot.sound]`). -/
theorem rsuvBussAux_eval_iff {ctx : Nat} (φ : BussForm ctx) :
    ∀ (pol : Bool) (sMap : Fin ctx → Nat) (nBase sBase : Nat) (ρ : Nat → Nat) (σ : Nat → Word),
      0 < nBase → (∀ i : Fin ctx, sMap i < sBase) →
      (SOSat ρ σ (rsuvBussAux pol sMap nBase sBase φ) ↔
        evalBussForm (fun i => binWordToNat (σ (sMap i))) φ = pol) := by
  induction φ with
  | bot =>
      intro pol _ _ _ _ _ _ _
      cases pol <;>
        exact ⟨fun h => by first | rfl | exact Bool.noConfusion h, fun h => by first | rfl | exact Bool.noConfusion h⟩
  | top =>
      intro pol _ _ _ _ _ _ _
      cases pol <;>
        exact ⟨fun h => by first | rfl | exact Bool.noConfusion h, fun h => by first | rfl | exact Bool.noConfusion h⟩
  | eq t₁ t₂ =>
      intro pol sMap nBase sBase ρ σ hpos hsMap
      exact rsuvAtomAux_eval_iff pol false t₁ t₂ sMap nBase sBase ρ σ hpos hsMap
  | le t₁ t₂ =>
      intro pol sMap nBase sBase ρ σ hpos hsMap
      exact rsuvAtomAux_eval_iff pol true t₁ t₂ sMap nBase sBase ρ σ hpos hsMap
  | neg φ ih =>
      intro pol sMap nBase sBase ρ σ hpos hsMap
      dsimp only [rsuvBussAux, evalBussForm]
      rw [ih (!pol) sMap nBase sBase ρ σ hpos hsMap]
      cases evalBussForm (fun i => binWordToNat (σ (sMap i))) φ <;> cases pol <;> decide
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 | impl φ ψ ih1 ih2 =>
      intro pol sMap nBase sBase ρ σ hpos hsMap
      cases pol <;> simp only [rsuvBussAux, ↓reduceIte, Bool.false_eq_true, SOSat, evalBussForm] <;>
        rw [ih1 _ sMap nBase sBase ρ σ hpos hsMap, ih2 _ sMap nBase sBase ρ σ hpos hsMap] <;>
        cases evalBussForm (fun i => binWordToNat (σ (sMap i))) φ <;>
        cases evalBussForm (fun i => binWordToNat (σ (sMap i))) ψ <;> decide
  | exB t φ ih =>
      intro pol sMap nBase sBase ρ σ hpos hsMap
      let env := fun i => binWordToNat (σ (sMap i))
      let sub := rsuvBussAux pol (Fin.cases (sBase + 1) sMap) nBase (sBase + 2) φ
      dsimp only [rsuvBussAux, evalBussForm]
      rw [rsuvQuantBAux_eval_iff pol t sMap nBase sBase sub
        (fun y => evalBussForm (consEnv y env) φ = pol) ρ σ hpos hsMap (fun σ₁ w hσ₁ => by
          dsimp only [sub]
          rw [ih pol _ nBase (sBase + 2) ρ _ hpos (fun k => by
            cases k using Fin.cases with | zero => dsimp; omega | succ i => dsimp; have := hsMap i; omega)]
          have hc : (fun k => binWordToNat (updateEnv σ₁ (sBase + 1) w (Fin.cases (sBase + 1) sMap k))) =
              consEnv (binWordToNat w) env := by
            funext k; cases k using Fin.cases with
            | zero => dsimp [consEnv]; rw [updateEnv_same]
            | succ i => dsimp [consEnv]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)), hσ₁ i]
          rw [hc])]
      cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, List.any_eq_true, List.any_eq_false,
        List.mem_range, Bool.not_eq_true, Nat.lt_succ_iff] <;> exact Iff.rfl
  | allB t φ ih =>
      intro pol sMap nBase sBase ρ σ hpos hsMap
      let env := fun i => binWordToNat (σ (sMap i))
      let sub := rsuvBussAux pol (Fin.cases (sBase + 1) sMap) nBase (sBase + 2) φ
      dsimp only [rsuvBussAux, evalBussForm]
      rw [rsuvQuantBAux_eval_iff (!pol) t sMap nBase sBase sub
        (fun y => evalBussForm (consEnv y env) φ = pol) ρ σ hpos hsMap (fun σ₁ w hσ₁ => by
          dsimp only [sub]
          rw [ih pol _ nBase (sBase + 2) ρ _ hpos (fun k => by
            cases k using Fin.cases with | zero => dsimp; omega | succ i => dsimp; have := hsMap i; omega)]
          have hc : (fun k => binWordToNat (updateEnv σ₁ (sBase + 1) w (Fin.cases (sBase + 1) sMap k))) =
              consEnv (binWordToNat w) env := by
            funext k; cases k using Fin.cases with
            | zero => dsimp [consEnv]; rw [updateEnv_same]
            | succ i => dsimp [consEnv]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)), hσ₁ i]
          rw [hc])]
      cases pol with
      | true =>
          simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.all_eq_true,
            List.mem_range, Nat.lt_succ_iff]; exact Iff.rfl
      | false =>
          simp only [Bool.not_false, ↓reduceIte, list_all_eq_false_iff, List.mem_range, Nat.lt_succ_iff]
          exact exists_congr fun y => and_congr_r fun _ => by cases evalBussForm (consEnv y env) φ <;> decide
  | exSharp t φ ih =>
      intro pol sMap nBase sBase ρ σ _ hsMap
      let env := fun i => binWordToNat (σ (sMap i))
      let sub := rsuvBussAux pol (Fin.cases (sBase + 2) sMap) (nBase + 2) (sBase + 3) φ
      dsimp only [rsuvBussAux, evalBussForm]
      rw [rsuvQuantSharpAux_eval_iff pol t sMap nBase sBase sub
        (fun y => evalBussForm (consEnv y env) φ = pol) ρ σ hsMap (fun ρ' σ' w hσ' => by
          dsimp only [sub]
          rw [ih pol _ (nBase + 2) (sBase + 3) ρ' _ (by omega) (fun k => by
            cases k using Fin.cases with | zero => dsimp; omega | succ i => dsimp; have := hsMap i; omega)]
          have hc : (fun k => binWordToNat (updateEnv σ' (sBase + 2) w (Fin.cases (sBase + 2) sMap k))) =
              consEnv (binWordToNat w) env := by
            funext k; cases k using Fin.cases with
            | zero => dsimp [consEnv]; rw [updateEnv_same]
            | succ i => dsimp [consEnv]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)), hσ' i]
          rw [hc])]
      cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, List.any_eq_true, List.any_eq_false,
        List.mem_range, Bool.not_eq_true, Nat.lt_succ_iff] <;> exact Iff.rfl
  | allSharp t φ ih =>
      intro pol sMap nBase sBase ρ σ _ hsMap
      let env := fun i => binWordToNat (σ (sMap i))
      let sub := rsuvBussAux pol (Fin.cases (sBase + 2) sMap) (nBase + 2) (sBase + 3) φ
      dsimp only [rsuvBussAux, evalBussForm]
      rw [rsuvQuantSharpAux_eval_iff (!pol) t sMap nBase sBase sub
        (fun y => evalBussForm (consEnv y env) φ = pol) ρ σ hsMap (fun ρ' σ' w hσ' => by
          dsimp only [sub]
          rw [ih pol _ (nBase + 2) (sBase + 3) ρ' _ (by omega) (fun k => by
            cases k using Fin.cases with | zero => dsimp; omega | succ i => dsimp; have := hsMap i; omega)]
          have hc : (fun k => binWordToNat (updateEnv σ' (sBase + 2) w (Fin.cases (sBase + 2) sMap k))) =
              consEnv (binWordToNat w) env := by
            funext k; cases k using Fin.cases with
            | zero => dsimp [consEnv]; rw [updateEnv_same]
            | succ i => dsimp [consEnv]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)), hσ' i]
          rw [hc])]
      cases pol with
      | true =>
          simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.all_eq_true,
            List.mem_range, Nat.lt_succ_iff]; exact Iff.rfl
      | false =>
          simp only [Bool.not_false, ↓reduceIte, list_all_eq_false_iff, List.mem_range, Nat.lt_succ_iff]
          exact exists_congr fun y => and_congr_r fun _ => by cases evalBussForm (consEnv y env) φ <;> decide

/-- **Backward RSUV Formula Translation (`rsuvToTwoSorted`: Single-Sorted → Two-Sorted):**
Translates any single-sorted `BussForm ctx` into a two-sorted `SOForm` over free string variables
`0 .. ctx - 1` (`Fin.val`), mapping `x_i` to `binWordToNat (σ i)` and preserving `Σ₁ᵇ → Σ¹_1`. -/
def rsuvToTwoSorted {ctx : Nat} (ψ : BussForm ctx) : SOForm :=
  rsuvBussAux true Fin.val 1 ctx ψ

/-- `rsuvToTwoSorted` maps every `Σ₁ᵇ` formula (`IsSigma1b ψ = true`) into `Σ¹_1`
(`IsSigma11b (rsuvToTwoSorted ψ) = true`). -/
@[simp] theorem isSigma11b_rsuvToTwoSorted {ctx : Nat} {ψ : BussForm ctx} (h : IsSigma1b ψ = true) :
    IsSigma11b (rsuvToTwoSorted ψ) = true :=
  isSigma1b_imp_isSigma11b_rsuvBussAux ψ Fin.val 1 ctx h

/-- **Exact Semantic Truth Preservation for `rsuvToTwoSorted` (`[propext, Quot.sound]`):**
`SOSat ρ σ (rsuvToTwoSorted ψ) ↔ Sat (fun i => binWordToNat (σ i.val)) ψ` for every `ψ : BussForm ctx`. -/
theorem rsuvToTwoSorted_sat_iff {ctx : Nat} (ρ : Nat → Nat) (σ : Nat → Word) (ψ : BussForm ctx) :
    SOSat ρ σ (rsuvToTwoSorted ψ) ↔ Sat (fun i => binWordToNat (σ i.val)) ψ := by
  dsimp only [rsuvToTwoSorted]
  rw [rsuvBussAux_eval_iff ψ true Fin.val 1 ctx ρ σ Nat.zero_lt_one (fun i => i.isLt),
    evalBussForm_iff_sat]

/-! ## Section 5: Round-Trip Syntactic & Semantic Equivalences (`φ ↔ (φ^RSUV)^{RSUV⁻¹}` & `ψ ↔ (ψ^{RSUV⁻¹})^RSUV`) -/

/-- **Single-Sorted RSUV Round-Trip (`ψ ↦ (ψ^{RSUV⁻¹})^RSUV`):**
Translates `ψ : BussForm ctx` to two-sorted `rsuvToTwoSorted ψ`, translates back to single-sorted
`rsuvToSingle (stdRSUVBind 0 ctx)`, and substitutes `concatSentinelTerm (.var i)` for each free
variable `i : Fin ctx`. -/
def rsuvRoundTripSingleSorted {ctx : Nat} (ψ : BussForm ctx) : BussForm ctx :=
  (rsuvToSingle (stdRSUVBind 0 ctx) (rsuvToTwoSorted ψ)).subst
    (fun i : Fin (0 + ctx) => concatSentinelTerm (.var ⟨i.val, by omega⟩))

/-- `rsuvRoundTripSingleSorted` preserves `Σ₁ᵇ` (`IsSigma1b = true`). -/
@[simp] theorem isSigma1b_rsuvRoundTripSingleSorted {ctx : Nat} {ψ : BussForm ctx}
    (h : IsSigma1b ψ = true) : IsSigma1b (rsuvRoundTripSingleSorted ψ) = true := by
  dsimp only [rsuvRoundTripSingleSorted]; rw [isSigma1b_subst]
  exact isSigma1b_rsuvToSingle (stdRSUVBind 0 ctx) _ (isSigma11b_rsuvToTwoSorted h)

/-- **Exact Single-Sorted Round-Trip Equivalence (`ψ ↔ (ψ^{RSUV⁻¹})^RSUV`, `[propext, Quot.sound]`):**
For every `ψ : BussForm ctx` and every `env : Fin ctx → Nat`,
`Sat env (rsuvRoundTripSingleSorted ψ) ↔ Sat env ψ`. -/
theorem rsuvRoundTripSingleSorted_sat_iff {ctx : Nat} (env : Fin ctx → Nat) (ψ : BussForm ctx) :
    Sat env (rsuvRoundTripSingleSorted ψ) ↔ Sat env ψ := by
  dsimp only [rsuvRoundTripSingleSorted]
  rw [sat_subst, rsuvToSingle_sat_iff, rsuvToTwoSorted_sat_iff]
  have henv : (fun i : Fin ctx =>
      binWordToNat ((stdRSUVBind 0 ctx).toStrEnv
        (fun j : Fin (0 + ctx) => evalTermPure env (concatSentinelTerm (.var ⟨j.val, by omega⟩))) i.val)) = env := by
    funext i; dsimp only [RSUVBind.toStrEnv, stdRSUVBind]
    simp only [i.isLt, ↓reduceDIte, Nat.zero_add]
    have hev : evalTermPure
        (fun j : Fin (0 + ctx) => evalTermPure env (concatSentinelTerm (.var ⟨j.val, by omega⟩)))
        (.var ⟨i.val, by omega⟩) =
        evalTermPure env (concatSentinelTerm (.var i)) := rfl
    rw [hev, decodeWordRSUV_eval_concatSentinelTerm]
    exact binWordToNat_natToBinWord (env i)
  rw [henv]

/-- Sum of `2 ^ i` for `i < n` equals `onesWord n = 2 ^ n - 1`. -/
theorem sumPow2Bits_all_true : ∀ n : Nat, sumPow2Bits n (fun _ => true) = onesWord n
  | 0 => rfl
  | n + 1 => by
      have hpow : ∀ k : Nat, sumPow2Bits k (fun _ => true) + 1 = 2 ^ k := by
        intro k; induction k with | zero => rfl | succ k' ih => dsimp [sumPow2Bits]; rw [Nat.pow_succ]; omega
      have h := hpow (n + 1); unfold onesWord; omega
/-- `Σ^B_0` definition `∀ j < |U|, j ∈ U` asserting that `U` is the all-`1`s word of length `|U|`. -/
def allOnesStrForm (U nBase : Nat) : SigmaB0Form := .bAll nBase (.len U) (.mem (.var nBase) U)
/-- `Σ^B_0` definition asserting `W = X ++ [true]` (`|W| = |X| + 1`, low bits `X`, top bit `1`). -/
def appendSentinelForm (X W nBase : Nat) : SigmaB0Form :=
  .and (.bAll nBase (.len X) (.iff (.mem (.var nBase) W) (.mem (.var nBase) X))) (.mem (.len X) W)
/-- Auxiliary string-binding chain for `rsuvRoundTripTwoSorted`. -/
def bindRoundTripStrs (m k nBase : Nat) (core : SOForm) : Nat → Nat → SOForm
  | 0, _ => core
  | rem + 1, j =>
      let W := k + m + j
      .exStr W (.add (.len j) .one) (.and (.s0 (appendSentinelForm j W nBase))
        (bindRoundTripStrs m k nBase core rem (j + 1)))
/-- Auxiliary unary-carrier binding chain for `rsuvRoundTripTwoSorted`. -/
def bindRoundTripNums (m k nBase : Nat) (body : SOForm) : Nat → Nat → SOForm
  | 0, _ => body
  | rem + 1, i =>
      let U := k + i
      .exStr U (.var i) (.and (.s0 (allOnesStrForm U nBase)) (bindRoundTripNums m k nBase body rem (i + 1)))

/-- **Two-Sorted RSUV Round-Trip (`φ ↦ (φ^RSUV)^{RSUV⁻¹}`):**
Translates `φ : SOForm` (with free number vars `< m` and free string vars `< k`) forward via
`rsuvToSingle (stdRSUVBind m k) φ`, translates back via `rsuvBussAux true`, and binds the `m`
unary-ones carrier strings and `k` sentinel-appended code strings via `.exStr`. -/
def rsuvRoundTripTwoSorted (m k : Nat) (φ : SOForm) : SOForm :=
  let core := rsuvBussAux true (fun idx => k + idx.val) (m + 1) (k + m + k)
    (rsuvToSingle (stdRSUVBind m k) φ)
  bindRoundTripNums m k (m + 1) (bindRoundTripStrs m k (m + 1) core k 0) m 0

/-- `rsuvRoundTripTwoSorted` preserves `Σ¹_1` (`IsSigma11b = true`). -/
theorem isSigma11b_rsuvRoundTripTwoSorted (m k : Nat) {φ : SOForm} (h : IsSigma11b φ = true) :
    IsSigma11b (rsuvRoundTripTwoSorted m k φ) = true := by
  dsimp only [rsuvRoundTripTwoSorted]
  have hcore : IsSigma11b (rsuvBussAux true (fun idx => k + idx.val) (m + 1) (k + m + k)
      (rsuvToSingle (stdRSUVBind m k) φ)) = true :=
    isSigma1b_imp_isSigma11b_rsuvBussAux _ _ _ _ (isSigma1b_rsuvToSingle (stdRSUVBind m k) φ h)
  have hS : ∀ rem j, IsSigma11b (bindRoundTripStrs m k (m + 1)
      (rsuvBussAux true (fun idx => k + idx.val) (m + 1) (k + m + k)
        (rsuvToSingle (stdRSUVBind m k) φ)) rem j) = true := by
    intro rem; induction rem with
    | zero => intro _; exact hcore
    | succ rem ih => intro j; dsimp only [bindRoundTripStrs, IsSigma11b]; rw [ih (j + 1)]; rfl
  have hN : ∀ rem i, IsSigma11b (bindRoundTripNums m k (m + 1)
      (bindRoundTripStrs m k (m + 1)
        (rsuvBussAux true (fun idx => k + idx.val) (m + 1) (k + m + k)
          (rsuvToSingle (stdRSUVBind m k) φ)) k 0) rem i) = true := by
    intro rem; induction rem with
    | zero => intro _; exact hS k 0
    | succ rem ih => intro i; dsimp only [bindRoundTripNums, IsSigma11b]; rw [ih (i + 1)]; rfl
  exact hN m 0

/-- **Exact Two-Sorted Round-Trip Equivalence (`φ ↔ (φ^RSUV)^{RSUV⁻¹}`, `[propext, Quot.sound]`):**
`SOSat ρ σ (rsuvRoundTripTwoSorted m k φ)` is equivalent to `SOSat` of `φ` on `(ρ, σ)` clamped to
the first `m` number variables and `k` string variables. -/
theorem rsuvRoundTripTwoSorted_sat_iff (m k : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (φ : SOForm) :
    SOSat ρ σ (rsuvRoundTripTwoSorted m k φ) ↔
      SOSat (fun x => if x < m then ρ x else 0) (fun X => if X < k then σ X else []) φ := by
  dsimp only [rsuvRoundTripTwoSorted]
  let core := rsuvBussAux true (fun idx : Fin (m + k) => k + idx.val) (m + 1) (k + m + k)
    (rsuvToSingle (stdRSUVBind m k) φ)
  have hS : ∀ (rem j : Nat) (σ' : Nat → Word), rem + j = k →
      (∀ X < k, σ' X = σ X) → (∀ i < m, binWordToNat (σ' (k + i)) = onesWord (ρ i)) →
      (∀ p < j, binWordToNat (σ' (k + m + p)) = encodeWordRSUV (σ p)) →
      (SOSat ρ σ' (bindRoundTripStrs m k (m + 1) core rem j) ↔
        SOSat ((stdRSUVBind m k).toNumEnv (encodeRSUVEnv m k ρ σ))
              ((stdRSUVBind m k).toStrEnv (encodeRSUVEnv m k ρ σ)) φ) := by
    intro rem; induction rem with
    | zero =>
        intro j σ' hsum _ hN hP
        have hjk : j = k := by omega
        rw [hjk] at hP
        dsimp only [bindRoundTripStrs]
        rw [rsuvBussAux_eval_iff _ true (fun idx : Fin (m + k) => k + idx.val) (m + 1) (k + m + k)
          ρ σ' (by omega) (fun idx => by omega), evalBussForm_iff_sat, rsuvToSingle_sat_iff]
        have henv : (fun idx : Fin (m + k) => binWordToNat (σ' (k + idx.val))) = encodeRSUVEnv m k ρ σ := by
          funext idx; dsimp only [encodeRSUVEnv]
          rcases Decidable.em (idx.val < m) with hlt | hlt
          · simp only [hlt, ↓reduceIte]; exact hN idx.val hlt
          · simp only [hlt, ↓reduceIte]; rw [show k + idx.val = k + m + (idx.val - m) by omega]
            exact hP (idx.val - m) (by omega)
        rw [henv]
    | succ rem ih =>
        intro j σ' hsum hX hN hP
        have hlt : j < k := by omega
        dsimp only [bindRoundTripStrs]
        let wW : Word := (σ j) ++ [true]
        have hwW_iff : SOSat ρ σ' (.exStr (k + m + j) (.add (.len j) .one)
            (.and (.s0 (appendSentinelForm j (k + m + j) (m + 1)))
              (bindRoundTripStrs m k (m + 1) core rem (j + 1)))) ↔
            SOSat ρ (updateEnv σ' (k + m + j) wW) (bindRoundTripStrs m k (m + 1) core rem (j + 1)) := by
          dsimp only [SOSat, NumTerm.eval, NumTerm.evalLen]; rw [hX j hlt]
          constructor
          · rintro ⟨w, hw, hsat, hbd⟩
            simp only [appendSentinelForm, satSigmaB0, Bool.and_eq_true, List.all_eq_true,
              List.mem_range, satSigmaB0_iff, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
              updateEnv_ne _ _ (by omega : j ≠ k + m + j), updateEnv_same, hX j hlt] at hsat
            have hw_eq : w = wW := by
              rw [← tab_lookup_self w, ← tab_lookup_self wW, hw,
                show wW.length = (σ j).length + 1 by simp [wW]]
              refine tab_congr ((σ j).length + 1) _ _ fun u hu => ?_
              rcases Nat.lt_or_ge u (σ j).length with hu_lt | hu_ge
              · rw [hsat.1 u hu_lt]; dsimp [wW, OracleCircuit.lookup]; rw [List.getElem?_append_left hu_lt]
              · obtain rfl : u = (σ j).length := by omega
                rw [hsat.2]; dsimp [wW, OracleCircuit.lookup]
                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            rwa [hw_eq] at hbd
          · intro hbd; refine ⟨wW, by simp [wW], ?_, hbd⟩
            simp only [appendSentinelForm, satSigmaB0, Bool.and_eq_true, List.all_eq_true,
              List.mem_range, satSigmaB0_iff, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
              updateEnv_ne _ _ (by omega : j ≠ k + m + j), updateEnv_same, hX j hlt]
            exact ⟨fun u hu => by dsimp [wW, OracleCircuit.lookup]; rw [List.getElem?_append_left hu],
              by dsimp [wW, OracleCircuit.lookup]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl⟩
        rw [hwW_iff]
        exact ih (j + 1) (updateEnv σ' (k + m + j) wW) (by omega)
          (fun X hXk => by rw [updateEnv_ne _ _ (by omega)]; exact hX X hXk)
          (fun i him => by rw [updateEnv_ne _ _ (by omega)]; exact hN i him)
          (fun p hp => by
            rcases Nat.lt_or_ge p j with hpj | hge
            · rw [updateEnv_ne _ _ (by omega)]; exact hP p hpj
            · obtain rfl : p = j := by omega
              rw [updateEnv_same]; exact (encodeWordRSUV_eq_binWordToNat_append (σ p)).symm)
  have hN_step : ∀ (rem i : Nat) (σ' : Nat → Word), rem + i = m →
      (∀ X < k, σ' X = σ X) → (∀ q < i, binWordToNat (σ' (k + q)) = onesWord (ρ q)) →
      (SOSat ρ σ' (bindRoundTripNums m k (m + 1) (bindRoundTripStrs m k (m + 1) core k 0) rem i) ↔
        SOSat ((stdRSUVBind m k).toNumEnv (encodeRSUVEnv m k ρ σ))
              ((stdRSUVBind m k).toStrEnv (encodeRSUVEnv m k ρ σ)) φ) := by
    intro rem; induction rem with
    | zero =>
        intro i σ' hsum hX hQ
        have him : i = m := by omega
        rw [him] at hQ
        dsimp only [bindRoundTripNums]
        exact hS k 0 σ' (Nat.add_zero k) hX hQ (fun _ h => absurd h (Nat.not_lt_zero _))
    | succ rem ih =>
        intro i σ' hsum hX hQ
        dsimp only [bindRoundTripNums]
        let wU : Word := tab (ρ i) (fun _ => true)
        have hwU_val : binWordToNat wU = onesWord (ρ i) := by
          unfold binWordToNat; dsimp only [wU]
          have hc : sumPow2Bits (ρ i) (OracleCircuit.lookup (tab (ρ i) fun _ => true)) =
              sumPow2Bits (ρ i) (fun _ => true) :=
            sumPow2Bits_congr fun u hu => by rw [lookup_tab, decide_eq_true hu, Bool.true_and]
          rw [tab_length, hc, sumPow2Bits_all_true]
        have hwU_iff : SOSat ρ σ' (.exStr (k + i) (.var i)
            (.and (.s0 (allOnesStrForm (k + i) (m + 1)))
              (bindRoundTripNums m k (m + 1) (bindRoundTripStrs m k (m + 1) core k 0) rem (i + 1)))) ↔
            SOSat ρ (updateEnv σ' (k + i) wU)
              (bindRoundTripNums m k (m + 1) (bindRoundTripStrs m k (m + 1) core k 0) rem (i + 1)) := by
          dsimp only [SOSat, NumTerm.eval, NumTerm.evalLen]; constructor
          · rintro ⟨w, hw, hsat, hbd⟩
            simp only [allOnesStrForm, satSigmaB0, List.all_eq_true, List.mem_range,
              NumTerm.eval, NumTerm.evalLen, updateEnv_same, hw] at hsat
            rwa [show w = wU by rw [← tab_lookup_self w, hw]; exact tab_congr (ρ i) _ _ hsat] at hbd
          · intro hbd; refine ⟨wU, tab_length _ _, ?_, hbd⟩
            simp only [allOnesStrForm, satSigmaB0, List.all_eq_true, List.mem_range,
              NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            intro u hu; dsimp [wU] at hu ⊢; rw [tab_length] at hu; rw [lookup_tab, decide_eq_true hu]; rfl
        rw [hwU_iff]; exact ih (i + 1) (updateEnv σ' (k + i) wU) (by omega)
          (fun X hXk => by rw [updateEnv_ne _ _ (by omega)]; exact hX X hXk)
          (fun q hq => by
            rcases Nat.lt_or_ge q i with hqi | hge
            · rw [updateEnv_ne _ _ (by omega)]; exact hQ q hqi
            · rw [show q = i by omega, updateEnv_same]; exact hwU_val)
  rw [hN_step m 0 σ (Nat.add_zero m) (fun _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _))]
  have hnum_eq : (stdRSUVBind m k).toNumEnv (encodeRSUVEnv m k ρ σ) =
      (fun x => if x < m then ρ x else 0) := by
    funext x; rcases Decidable.em (x < m) with hx | hx
    · simp only [hx, ↓reduceIte]; exact stdRSUVBind_toNumEnv_encode m k ρ σ hx
    · simp only [hx, ↓reduceIte, RSUVBind.toNumEnv, stdRSUVBind, ↓reduceDIte]; exact bitLen_zero
  have hstr_eq : (stdRSUVBind m k).toStrEnv (encodeRSUVEnv m k ρ σ) =
      (fun X => if X < k then σ X else []) := by
    funext X; rcases Decidable.em (X < k) with hX | hX
    · simp only [hX, ↓reduceIte]; exact stdRSUVBind_toStrEnv_encode m k ρ σ hX
    · simp only [hX, ↓reduceIte, RSUVBind.toStrEnv, stdRSUVBind, ↓reduceDIte]
      have h1 : evalTermPure (encodeRSUVEnv m k ρ σ) oneTerm = 1 := rfl
      rw [h1]; apply List.eq_nil_of_length_eq_zero; rw [length_decodeWordRSUV]; exact bitLen_zero
  rw [hnum_eq, hstr_eq]

/-- Closed-sentence corollary of `rsuvRoundTripTwoSorted_sat_iff` (`m = 0, k = 0`). -/
theorem rsuvRoundTripTwoSorted_closed_iff (φ : SOForm) :
    SOSat (fun _ => 0) (fun _ => []) (rsuvRoundTripTwoSorted 0 0 φ) ↔
      SOSat (fun _ => 0) (fun _ => []) φ :=
  rsuvRoundTripTwoSorted_sat_iff 0 0 (fun _ => 0) (fun _ => []) φ

end PNP.RSUVIsomorphism
