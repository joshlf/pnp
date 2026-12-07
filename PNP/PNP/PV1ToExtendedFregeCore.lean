import PNP.PV1BoundedArithmetic
import PNP.ExtendedFregeTFNPWitnessing

/-!
# Core Bit-Blasting Circuits and Extension-Free `EF` Combinators for `PV₁`

Provides the shared foundational infrastructure for Stephen Cook's (`STOC 1975`) propositional
translation from Cobham's bounded arithmetic `PV₁` (`PNP.PV1BoundedArithmetic`) into
polynomial-size Extended Frege (`EF`) derivations (`PNP.ExtendedFregeTFNPWitnessing`).

## Contents

1. **Binary Arithmetic & Polynomial Bounds:**
   Exact bit-extraction (`natBit`), LSB-first decoding (`decodeBits`, `decodeEnv`), encoding
   (`encodeNatBits`), padded bit lookup (`padBool`), MSB-first comparison (`bitsLeAux`),
   bit-length characterization (`bitLen_decodeBits_eq_iff`), binary shift identities (`s0`, `s1`,
   `half`, `2 ^ e`, `x / 2 ^ s`), and explicit polynomial composition (`poly_comp_explicit`).
2. **Semantic `MultiCircuit` Builder, Zero-Reduction `EF0` Combinators, & DAG Congruence:**
   Bundled wire/builder abstractions (`SemWire`, `CStep`, `CSub`, `mkNot`, `mkAnd`, `mkOr`,
   `mkMux`, `mkIff`, `mkSub`, `toMultiCircuit`), extension-free derivations with pure symbolic
   size bounds (`EF0`), linear-formula truth-table completeness (`ttComplete`, `EF0.schema`),
   constant-size biconditional combinators (`EF0.iffRefl` through `EF0.iffMPR`), simultaneous
   linear cut (`efCut0Uniform`), gate-hypothesis tracking (`HasGates`), and linear shared-line
   DAG congruence (`ef_circuit_congr`).
3. **Closed-Form Formulas & Primitive Circuits with Bundled `HasGates` `EF0` Specifications:**
   Nonzero detection (`nzCircuit`), padded equality (`vecEqCircuit`), padded comparison
   (`vecLeCircuit`), vector multiplexer (`muxVecCircuit`), one-hot bit-length indicator
   (`bitLenOneHotCircuit`), and quadratic-size smash (`smashCircuit`), each paired with both
   exact Boolean semantics and an `EF0` equivalence to its closed-form propositional formula
   (`vecDisjF`, `vecEqF`, `vecLeF`, `muxF`, `oneHotF`, `smashBitF`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.PV1ToExtendedFregeCore

open PNP.PV1BoundedArithmetic
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 1: Binary Arithmetic & Polynomial-Bound Helpers -/

/-- Extract the `j`-th binary digit (LSB-first, coefficient of `2 ^ j`) of a natural number `x`. -/
def natBit (x j : Nat) : Bool :=
  decide ((x / 2 ^ j) % 2 = 1)

/-- Decode a finite Boolean bit-vector `v : Fin w → Bool` (LSB-first) into a natural number `< 2 ^ w`. -/
def decodeBits : ∀ {w : Nat}, (Fin w → Bool) → Nat
  | 0, _ => 0
  | w + 1, v =>
      (if v ⟨0, Nat.succ_pos w⟩ then 1 else 0) +
        2 * decodeBits (fun i : Fin w => v i.succ)

/-- Decode `ctx` consecutive `n`-bit blocks of an `Assignment (ctx * n)` into an environment
`Fin ctx → Nat`. -/
def decodeEnv {ctx : Nat} (n : Nat) (a : Assignment (ctx * n)) : Fin ctx → Nat :=
  fun i => decodeBits (fun j : Fin n =>
    a ⟨i.val * n + j.val, by
      have hi : i.val + 1 ≤ ctx := i.isLt
      have hmul : i.val * n + n ≤ ctx * n := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right n hi
      omega⟩)

/-- Encode a natural number `x` into its `w` least-significant binary digits. -/
def encodeNatBits (w : Nat) (x : Nat) : Fin w → Bool :=
  fun j => natBit x j.val

/-- Every decoded `w`-bit vector satisfies `decodeBits v < 2 ^ w`. -/
theorem decodeBits_lt : ∀ {w : Nat} (v : Fin w → Bool), decodeBits v < 2 ^ w
  | 0, _ => Nat.one_pos
  | w + 1, v => by
      have ih := decodeBits_lt (fun i : Fin w => v i.succ)
      have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
      dsimp only [decodeBits]
      split_ifs <;> omega

/-- Every decoded `w`-bit vector has binary bit-length at most `w`. -/
theorem bitLen_decodeBits_le {w : Nat} (v : Fin w → Bool) :
    bitLen (decodeBits v) ≤ w :=
  bitLen_le_iff_lt_two_pow.mp (by rw [bitLen_le_iff_lt_two_pow]; exact decodeBits_lt v) |> fun h =>
    bitLen_le_iff_lt_two_pow.mpr h

/-- Every coordinate in `decodeEnv n a` has bit-length at most `n`. -/
theorem maxBitLen_decodeEnv_le {ctx : Nat} (n : Nat) (a : Assignment (ctx * n)) :
    maxBitLen (decodeEnv n a) ≤ n :=
  maxBitLen_le (fun _ => bitLen_le_iff_lt_two_pow.mpr (decodeBits_lt _))

/-- The `j`-th bit of `decodeBits v` is `v ⟨j, hj⟩` for `j < w`, and `false` for `j ≥ w`. -/
theorem natBit_decodeBits : ∀ {w : Nat} (v : Fin w → Bool) (j : Nat),
    natBit (decodeBits v) j = if h : j < w then v ⟨j, h⟩ else false
  | 0, _, j => by simp [decodeBits, natBit]
  | w + 1, v, 0 => by
      have h0 : 0 < w + 1 := Nat.succ_pos w
      have hdiv : decodeBits v / 2 ^ 0 = decodeBits v := by rw [Nat.pow_zero, Nat.div_one]
      simp only [natBit, hdiv, h0, ↓reduceDIte]
      dsimp only [decodeBits]
      by_cases hv : v ⟨0, h0⟩ = true
      · simp only [hv, ↓reduceIte]
        have hmod : (1 + 2 * decodeBits (fun i : Fin w => v i.succ)) % 2 = 1 := by omega
        simp [hmod]
      · have hvf : v ⟨0, h0⟩ = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte]
        have hmod : (0 + 2 * decodeBits (fun i : Fin w => v i.succ)) % 2 = 0 := by omega
        simp [hmod]
  | w + 1, v, j + 1 => by
      have hdiv : decodeBits v / 2 ^ (j + 1) =
          decodeBits (fun i : Fin w => v i.succ) / 2 ^ j := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
        have hstep : decodeBits v / 2 = decodeBits (fun i : Fin w => v i.succ) := by
          dsimp only [decodeBits]; split_ifs <;> omega
        rw [hstep]
      have hbit : natBit (decodeBits v) (j + 1) =
          natBit (decodeBits (fun i : Fin w => v i.succ)) j := by
        simp only [natBit, hdiv]
      rw [hbit, natBit_decodeBits (fun i : Fin w => v i.succ) j]
      by_cases hj : j < w
      · have hj' : j + 1 < w + 1 := Nat.succ_lt_succ hj
        simp only [hj, hj', ↓reduceDIte]; rfl
      · have hj' : ¬(j + 1 < w + 1) := by omega
        simp only [hj, hj', ↓reduceDIte]

/-- Bit `j` of `decodeBits v` matches `v j` for every in-bounds index `j : Fin w`. -/
theorem natBit_decodeBits_fin {w : Nat} (v : Fin w → Bool) (j : Fin w) :
    natBit (decodeBits v) j.val = v j := by
  rw [natBit_decodeBits]; simp only [j.isLt, ↓reduceDIte]

/-- Decoding `encodeNatBits w x` recovers `x` whenever `x < 2 ^ w`. -/
theorem decodeBits_encodeNatBits : ∀ (w x : Nat), x < 2 ^ w →
    decodeBits (encodeNatBits w x) = x
  | 0, x, hx => by
      dsimp only [decodeBits]
      have : x < 1 := hx
      omega
  | w + 1, x, hx => by
      have hx2 : x / 2 < 2 ^ w := by
        have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hsucc : (fun i : Fin w => encodeNatBits (w + 1) x i.succ) =
          encodeNatBits w (x / 2) := by
        funext i
        have hdiv : x / 2 ^ (i.val + 1) = x / 2 / 2 ^ i.val := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ i.val) 2, ← Nat.div_div_eq_div_mul]
        simp only [encodeNatBits, natBit, Fin.val_succ, hdiv]
      dsimp only [decodeBits]
      rw [hsucc, decodeBits_encodeNatBits w (x / 2) hx2]
      have hb0 : encodeNatBits (w + 1) x ⟨0, Nat.succ_pos w⟩ = decide (x % 2 = 1) := by
        simp only [encodeNatBits, natBit, Nat.pow_zero, Nat.div_one]
      rw [hb0]
      by_cases hodd : x % 2 = 1
      · simp [hodd]; omega
      · simp [hodd]; omega

/-- Extensionality for natural numbers via their binary digits (`natBit`). -/
theorem eq_of_natBit_eq {x y : Nat} (h : ∀ j : Nat, natBit x j = natBit y j) : x = y := by
  let w := Nat.max (bitLen x) (bitLen y)
  have hx : x < 2 ^ w := bitLen_le_iff_lt_two_pow.mp (Nat.le_max_left _ _)
  have hy : y < 2 ^ w := bitLen_le_iff_lt_two_pow.mp (Nat.le_max_right _ _)
  rw [← decodeBits_encodeNatBits w x hx, ← decodeBits_encodeNatBits w y hy]
  congr 1; funext j; exact h j.val

/-- Padded bit lookup on a `w`-bit vector `v`, returning `false` beyond `w`. -/
def padBool {w : Nat} (v : Fin w → Bool) (j : Nat) : Bool :=
  if h : j < w then v ⟨j, h⟩ else false

/-- Two decoded bit-vectors represent the same natural number iff all padded bits below
`max w₁ w₂` agree. -/
theorem decodeBits_eq_iff_padBool {w₁ w₂ : Nat} (u : Fin w₁ → Bool) (v : Fin w₂ → Bool) :
    decodeBits u = decodeBits v ↔
      ∀ j : Nat, j < Nat.max w₁ w₂ → padBool u j = padBool v j := by
  constructor
  · intro heq j _
    have h1 := natBit_decodeBits u j
    have h2 := natBit_decodeBits v j
    rw [heq] at h1
    simpa only [padBool] using h1.symm.trans h2
  · intro hall
    apply eq_of_natBit_eq
    intro j
    rw [natBit_decodeBits, natBit_decodeBits]
    by_cases hj : j < max w₁ w₂
    · exact hall j hj
    · have h1 : ¬(j < w₁) := by omega
      have h2 : ¬(j < w₂) := by omega
      simp [h1, h2]

/-- A `w`-bit vector decodes to `0` iff all its bits are `false`. -/
theorem decodeBits_eq_zero_iff {w : Nat} (v : Fin w → Bool) :
    decodeBits v = 0 ↔ ∀ j : Fin w, v j = false := by
  constructor
  · intro h0 j
    have h := natBit_decodeBits_fin v j
    rw [h0] at h; simpa [natBit] using h.symm
  · intro hall
    apply (decodeBits_eq_iff_padBool v (fun i : Fin 0 => Fin.elim0 i)).mpr
    intro j hj
    have hmax : Nat.max w 0 = w := Nat.max_eq_left (Nat.zero_le w)
    have hj' : j < w := hmax ▸ hj
    simp only [padBool, hj', ↓reduceDIte, hall ⟨j, hj'⟩]
    have h0 : ¬(j < 0) := Nat.not_lt_zero j
    simp [h0]

/-- Recursive MSB-first comparison of two bit-vectors on their lowest `k` bits. -/
def bitsLeAux {w₁ w₂ : Nat} (u : Fin w₁ → Bool) (v : Fin w₂ → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
      let uk := padBool u k
      let vk := padBool v k
      ((!uk) && vk) || ((uk == vk) && bitsLeAux u v k)

/-- Decoded value of the lowest `k` bits of `v`. -/
def decodeLow {w : Nat} (v : Fin w → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => decodeLow v k + (if padBool v k then 2 ^ k else 0)

private theorem decodeLow_lt {w : Nat} (v : Fin w → Bool) :
    ∀ k : Nat, decodeLow v k < 2 ^ k
  | 0 => Nat.one_pos
  | k + 1 => by
      have ih := decodeLow_lt v k
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      dsimp only [decodeLow]; split_ifs <;> omega

private theorem natBit_decodeLow {w : Nat} (v : Fin w → Bool) :
    ∀ (k j : Nat), natBit (decodeLow v k) j = if j < k then padBool v j else false
  | 0, j => by simp [decodeLow, natBit]
  | k + 1, j => by
      have hlt := decodeLow_lt v k
      by_cases hjk : j < k
      · have hjk1 : j < k + 1 := by omega
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hkj : k - j = (k - j - 1) + 1 := by omega
        have h2k : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
          have hstep : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
            conv_lhs => rw [hkj]
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, hstep]
        have hstep : (decodeLow v (k + 1)) / 2 ^ j % 2 = decodeLow v k / 2 ^ j % 2 := by
          dsimp only [decodeLow]
          split_ifs
          · rw [h2k, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]; omega
          · rw [Nat.add_zero]
        have ih := natBit_decodeLow v k j
        simp only [natBit, hjk, ↓reduceIte] at ih
        simp only [natBit, hstep, hjk1, ↓reduceIte, ih]
      · by_cases hjeq : j = k
        · subst hjeq
          have hlt1 : j < j + 1 := Nat.lt_succ_self j
          simp only [natBit, decodeLow, hlt1, ↓reduceIte]
          by_cases hv : padBool v j = true
          · simp only [hv, ↓reduceIte]
            have hdiv : (decodeLow v j + 2 ^ j) / 2 ^ j = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
            simp [hdiv]
          · have hvf : padBool v j = false := Bool.eq_false_iff.mpr hv
            simp only [hvf, Bool.false_eq_true, ↓reduceIte]
            have hdiv : decodeLow v j / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
            simp [hdiv]
        · have hjgt : k + 1 ≤ j := by omega
          have hnot : ¬(j < k + 1) := by omega
          have hlt2 : decodeLow v (k + 1) < 2 ^ j :=
            Nat.lt_of_lt_of_le (decodeLow_lt v (k + 1)) (Nat.pow_le_pow_right (by omega) hjgt)
          have hdiv : decodeLow v (k + 1) / 2 ^ j = 0 := Nat.div_eq_of_lt hlt2
          simp [natBit, hdiv, hnot]

private theorem decodeLow_eq_decodeBits {w : Nat} (v : Fin w → Bool) {k : Nat} (hk : w ≤ k) :
    decodeLow v k = decodeBits v := by
  apply eq_of_natBit_eq; intro j
  rw [natBit_decodeLow, natBit_decodeBits]
  by_cases hj : j < w
  · have hjk : j < k := Nat.lt_of_lt_of_le hj hk
    simp [hj, hjk, padBool]
  · by_cases hjk : j < k <;> simp [hj, hjk, padBool]

/-- MSB-first bit comparison `bitsLeAux u v k` decides `decodeLow u k ≤ decodeLow v k`. -/
theorem bitsLeAux_eq_decide {w₁ w₂ : Nat} (u : Fin w₁ → Bool) (v : Fin w₂ → Bool) :
    ∀ k : Nat, bitsLeAux u v k = decide (decodeLow u k ≤ decodeLow v k)
  | 0 => rfl
  | k + 1 => by
      have ih := bitsLeAux_eq_decide u v k
      have hu := decodeLow_lt u k
      have hv := decodeLow_lt v k
      dsimp only [bitsLeAux, decodeLow]; rw [ih]
      by_cases hpu : padBool u k = true <;> by_cases hpv : padBool v k = true
      · simp only [hpu, hpv, ↓reduceIte, Bool.not_true, Bool.false_and, beq_self_eq_true,
          Bool.true_and, Bool.false_or]
        congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
      · have hpvf : padBool v k = false := Bool.eq_false_iff.mpr hpv
        simp only [hpu, hpvf, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_and,
          Bool.false_or, beq_false_of_ne (by decide : true ≠ false)]
        symm; exact decide_eq_false (by omega)
      · have hpuf : padBool u k = false := Bool.eq_false_iff.mpr hpu
        simp only [hpuf, hpv, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.true_and,
          Bool.true_or]
        symm; exact decide_eq_true (by omega)
      · have hpuf : padBool u k = false := Bool.eq_false_iff.mpr hpu
        have hpvf : padBool v k = false := Bool.eq_false_iff.mpr hpv
        simp only [hpuf, hpvf, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.true_and,
          Bool.false_or, beq_self_eq_true, Nat.add_zero]

/-- `bitsLeAux u v (max w₁ w₂)` decides `decodeBits u ≤ decodeBits v`. -/
theorem bitsLeAux_max_eq_decide {w₁ w₂ : Nat} (u : Fin w₁ → Bool) (v : Fin w₂ → Bool) :
    bitsLeAux u v (Nat.max w₁ w₂) = decide (decodeBits u ≤ decodeBits v) := by
  rw [bitsLeAux_eq_decide, decodeLow_eq_decodeBits u (Nat.le_max_left _ _),
    decodeLow_eq_decodeBits v (Nat.le_max_right _ _)]

/-- Bit-length characterization via highest set bit on a `w`-bit vector `v`. -/
theorem bitLen_decodeBits_eq_iff {w : Nat} (v : Fin w → Bool) (a : Nat) (ha : a ≤ w) :
    bitLen (decodeBits v) = a ↔
      (match a with
      | 0 => ∀ j : Nat, j < w → padBool v j = false
      | m + 1 => padBool v m = true ∧ ∀ j : Nat, m + 1 ≤ j → j < w → padBool v j = false) := by
  cases a with
  | zero =>
      constructor
      · intro h0 j hj
        have hx0 : decodeBits v = 0 := by
          cases hx : decodeBits v with
          | zero => rfl
          | succ m =>
              have hp := bitLen_pos (Nat.succ_ne_zero m)
              change bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 at hp
              rw [← hx, h0] at hp; omega
        simpa [padBool, hj] using (decodeBits_eq_zero_iff v).mp hx0 ⟨j, hj⟩
      · intro hall
        have hx0 : decodeBits v = 0 :=
          (decodeBits_eq_zero_iff v).mpr (fun j => by simpa [padBool, j.isLt] using hall j.val j.isLt)
        rw [hx0, bitLen_zero]
  | succ m =>
      have hm : m < w := by omega
      constructor
      · intro hlen
        have hlt : decodeBits v < 2 ^ (m + 1) := bitLen_le_iff_lt_two_pow.mp (Nat.le_of_eq hlen)
        have hne : decodeBits v ≠ 0 := by intro h0; rw [h0, bitLen_zero] at hlen; omega
        have hge : 2 ^ m ≤ decodeBits v := by
          have := two_pow_bitLen_pred_le hne; rwa [hlen, Nat.add_sub_cancel] at this
        refine ⟨?_, ?_⟩
        · have hdiv : decodeBits v / 2 ^ m = 1 := by
            have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
            have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
            have hle1 : 1 ≤ decodeBits v / 2 ^ m :=
              (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
            have hlt2 : decodeBits v / 2 ^ m < 2 :=
              (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← hpow]; exact hlt)
            omega
          have hb := natBit_decodeBits v m
          simp only [hm, ↓reduceDIte, natBit, hdiv] at hb
          simpa [padBool, hm] using hb.symm
        · intro j hmj hjw
          have hdiv : decodeBits v / 2 ^ j = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hmj))
          have hb := natBit_decodeBits v j
          simp only [hjw, ↓reduceDIte, natBit, hdiv] at hb
          simpa [padBool, hjw] using hb.symm
      · rintro ⟨hset, hhigh⟩
        have hlt : decodeBits v < 2 ^ (m + 1) := by
          rw [← decodeLow_eq_decodeBits v (Nat.le_refl w)]
          have hstep : ∀ k : Nat, m + 1 ≤ k → k ≤ w → decodeLow v k = decodeLow v (m + 1) := by
            intro k hmk hkw
            induction k with
            | zero => omega
            | succ k' ih =>
                by_cases heq : k' + 1 = m + 1
                · rw [heq]
                · have h0 : padBool v k' = false := hhigh k' (by omega) (by omega)
                  show decodeLow v k' + (if padBool v k' = true then 2 ^ k' else 0) =
                    decodeLow v (m + 1)
                  rw [h0]
                  simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
                    ih (by omega) (by omega)
          rw [hstep w ha (Nat.le_refl w)]
          exact decodeLow_lt v (m + 1)
        have hge : 2 ^ m ≤ decodeBits v := by
          rw [← decodeLow_eq_decodeBits v (Nat.le_refl w)]
          have hmono : ∀ k : Nat, m + 1 ≤ k → decodeLow v (m + 1) ≤ decodeLow v k := by
            intro k hmk
            induction k with
            | zero => omega
            | succ k' ih =>
                by_cases heq : k' + 1 = m + 1
                · rw [heq]
                · have h1 := ih (by omega)
                  show decodeLow v (m + 1) ≤
                    decodeLow v k' + (if padBool v k' = true then 2 ^ k' else 0)
                  omega
          have hbase : 2 ^ m ≤ decodeLow v (m + 1) := by dsimp only [decodeLow]; rw [hset]; simp
          exact Nat.le_trans hbase (hmono w ha)
        have hle : bitLen (decodeBits v) ≤ m + 1 := bitLen_le_iff_lt_two_pow.mpr hlt
        have hgt : ¬(bitLen (decodeBits v) ≤ m) := fun h => by
          have := bitLen_le_iff_lt_two_pow.mp h; omega
        omega

/-- Binary digits of `2 * x` (`s0`). -/
theorem natBit_two_mul (x j : Nat) :
    natBit (2 * x) j = match j with | 0 => false | k + 1 => natBit x k := by
  cases j with
  | zero =>
      have hdiv : 2 * x / 2 ^ 0 = 2 * x := by rw [Nat.pow_zero, Nat.div_one]
      have hmod : (2 * x) % 2 = 0 := by omega
      simp [natBit, hdiv, hmod]
  | succ k =>
      have hdiv : 2 * x / 2 ^ (k + 1) = x / 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_right _ Nat.zero_lt_two]
      simp [natBit, hdiv]

/-- Binary digits of `2 * x + 1` (`s1`). -/
theorem natBit_two_mul_succ (x j : Nat) :
    natBit (2 * x + 1) j = match j with | 0 => true | k + 1 => natBit x k := by
  cases j with
  | zero =>
      have hdiv : (2 * x + 1) / 2 ^ 0 = 2 * x + 1 := by rw [Nat.pow_zero, Nat.div_one]
      have hmod : (2 * x + 1) % 2 = 1 := by omega
      simp [natBit, hdiv, hmod]
  | succ k =>
      have hdiv : (2 * x + 1) / 2 ^ (k + 1) = x / 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
        have h1 : (2 * x + 1) / 2 = x := by omega
        rw [h1]
      simp [natBit, hdiv]

/-- Binary digits of `x / 2` (`half`). -/
theorem natBit_div_two (x j : Nat) :
    natBit (x / 2) j = natBit x (j + 1) := by
  have hdiv : x / 2 ^ (j + 1) = x / 2 / 2 ^ j := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
  simp [natBit, hdiv]

/-- Binary digits of `2 ^ e` (`smash`). -/
theorem natBit_two_pow (e j : Nat) :
    natBit (2 ^ e) j = decide (j = e) := by
  by_cases hje : j = e
  · subst hje
    have hdiv : 2 ^ j / 2 ^ j = 1 := Nat.div_self (Nat.two_pow_pos j)
    simp [natBit, hdiv]
  · by_cases hlt : j < e
    · have hdiv : 2 ^ e / 2 ^ j = 2 ^ (e - j) := by
        have hpow : 2 ^ e = 2 ^ j * 2 ^ (e - j) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, Nat.mul_div_right _ (Nat.two_pow_pos j)]
      have hmod : 2 ^ (e - j) % 2 = 0 := by
        have hsub : e - j = (e - j - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]; omega
      simp [natBit, hdiv, hmod, hje]
    · have hdiv : 2 ^ e / 2 ^ j = 0 :=
        Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      simp [natBit, hdiv, hje]

/-- Binary digits of `x / 2 ^ s`. -/
theorem natBit_div_two_pow (x s j : Nat) :
    natBit (x / 2 ^ s) j = natBit x (s + j) := by
  have hdiv : x / 2 ^ s / 2 ^ j = x / 2 ^ (s + j) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  simp [natBit, hdiv]

/-- Polynomial closure: composing `c * (p.eval n + 1) ^ k` with `p : PolyBound` yields an explicit
polynomial bound `c' * (n + 1) ^ k'`. -/
theorem poly_comp_explicit (c k : Nat) (p : PolyBound) :
    ∃ c' k' : Nat, ∀ n : Nat, c * (p.eval n + 1) ^ k ≤ c' * (n + 1) ^ k' := by
  let q : PolyBound := ⟨c + 1, k, Nat.le_add_left 1 c⟩
  let r : PolyBound := q.comp (p.add (PolyBound.const 0))
  refine ⟨r.coeff, r.deg, fun n => ?_⟩
  have hp : p.eval n + 1 ≤ (p.add (PolyBound.const 0)).eval n := by
    have hdeg1 : (n + 1) ^ p.deg ≤ (n + 1) ^ Nat.max p.deg 0 :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
    have hdeg2 : 1 ≤ (n + 1) ^ Nat.max p.deg 0 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [PolyBound.add, PolyBound.eval, PolyBound.const]
    have hmul1 := Nat.mul_le_mul_left p.coeff hdeg1
    have hadd := Nat.add_le_add hmul1 (show 1 ≤ 1 * (n + 1) ^ Nat.max p.deg 0 by omega)
    rw [← Nat.add_mul] at hadd; exact hadd
  have hq : c * (p.eval n + 1) ^ k ≤ q.eval (p.eval n) :=
    Nat.mul_le_mul_right _ (Nat.le_succ c)
  exact Nat.le_trans hq (Nat.le_trans (q.eval_mono (Nat.le_trans (Nat.le_succ _) hp))
    (PolyBound.le_eval_comp q (p.add (PolyBound.const 0)) n))

/-! ## Section 2: Semantic `MultiCircuit` Builder & Zero-Reduction `EF0` Combinators -/

/-- Prefix preservation: any wire valid at `gs₁.length` evaluates identically after appending `gs₂`. -/
theorem wire_eval_append_gates {N : Nat} (a : Assignment N)
    (gs₁ gs₂ : List (InterpGate N)) {w : InterpWire N} (hw : w.valid gs₁.length = true) :
    w.eval a (evalInterpGates a (gs₁ ++ gs₂) []) = w.eval a (evalInterpGates a gs₁ []) := by
  rcases w with _ | ⟨_, _⟩ | idx
  · rfl
  · rfl
  · have hidx : idx < gs₁.length := of_decide_eq_true hw
    have hlen : idx < (evalInterpGates a gs₁ []).length := by
      rw [evalInterpGates_length, List.length_nil, Nat.zero_add]; exact hidx
    simp only [InterpWire.eval, List.getD_eq_getElem?_getD]
    rw [evalInterpGates_append, evalInterpGates_getElem?_prefix a gs₂ _ idx hlen]

/-- A wire in `b : CircuitBuilder N` bundled with its validity proof and exact Boolean semantics. -/
structure SemWire {N : Nat} (b : CircuitBuilder N) where
  wire : InterpWire N
  valid : wire.valid b.gates.length = true
  sem : Assignment N → Bool
  eval_eq : ∀ a : Assignment N, wire.eval a (evalInterpGates a b.gates []) = sem a

/-- Constant Boolean wire on `b`. -/
def SemWire.const {N : Nat} (b : CircuitBuilder N) (v : Bool) : SemWire b where
  wire := .const v
  valid := rfl
  sem := fun _ => v
  eval_eq := fun _ => rfl

/-- Input literal wire on `b`. -/
def SemWire.lit {N : Nat} (b : CircuitBuilder N) (i : Fin N) (s : Bool) : SemWire b where
  wire := .lit i s
  valid := rfl
  sem := fun a => a i == s
  eval_eq := fun _ => rfl

/-- Transport a `SemWire b` to any extension `b'` whose gate list has `b.gates` as a prefix. -/
def SemWire.lift {N : Nat} {b b' : CircuitBuilder N}
    (hpref : ∃ suf, b'.gates = b.gates ++ suf) (w : SemWire b) : SemWire b' where
  wire := w.wire
  valid := by
    obtain ⟨suf, hsuf⟩ := hpref
    exact InterpWire.valid_mono (by rw [hsuf, List.length_append]; omega) w.valid
  sem := w.sem
  eval_eq := fun a => by
    obtain ⟨suf, hsuf⟩ := hpref
    rw [hsuf, wire_eval_append_gates a b.gates suf w.valid, w.eval_eq a]

/-- Transport `SemWire b` across a chain of two prefix extensions. -/
theorem pref_trans {N : Nat} {b₁ b₂ b₃ : CircuitBuilder N}
    (h12 : ∃ suf, b₂.gates = b₁.gates ++ suf)
    (h23 : ∃ suf, b₃.gates = b₂.gates ++ suf) :
    ∃ suf, b₃.gates = b₁.gates ++ suf := by
  obtain ⟨s1, hs1⟩ := h12; obtain ⟨s2, hs2⟩ := h23
  exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

/-- Result of extending `b : CircuitBuilder N` by a bounded number of gates producing a `SemWire`. -/
structure CStep {N : Nat} (b : CircuitBuilder N) (cost : Nat) (f : Assignment N → Bool) where
  builder : CircuitBuilder N
  pref : ∃ suf, builder.gates = b.gates ++ suf
  len_le : builder.gates.length ≤ b.gates.length + cost
  out : SemWire builder
  sem_eq : out.sem = f

/-- Emit a `.not` gate on `b` with semantic specification. -/
def mkNot {N : Nat} (b : CircuitBuilder N) (w : SemWire b) :
    CStep b 1 (fun a => !w.sem a) :=
  let r := b.pushGate (.not w.wire) w.valid
  { builder := r.1
    pref := ⟨[.not w.wire], rfl⟩
    len_le := by simp [r, CircuitBuilder.pushGate]
    out :=
      { wire := r.2
        valid := decide_eq_true (by simp [r, CircuitBuilder.pushGate])
        sem := fun a => !w.sem a
        eval_eq := fun a => by
          have hp := b.pushGate_eval (.not w.wire) w.valid a
          simpa [r, InterpGate.eval, w.eval_eq a] using hp }
    sem_eq := rfl }

/-- Emit an `.and` gate on `b` with semantic specification. -/
def mkAnd {N : Nat} (b : CircuitBuilder N) (l r : SemWire b) :
    CStep b 1 (fun a => l.sem a && r.sem a) :=
  let res := b.pushGate (.and l.wire r.wire) (Bool.and_eq_true_iff.mpr ⟨l.valid, r.valid⟩)
  { builder := res.1
    pref := ⟨[.and l.wire r.wire], rfl⟩
    len_le := by simp [res, CircuitBuilder.pushGate]
    out :=
      { wire := res.2
        valid := decide_eq_true (by simp [res, CircuitBuilder.pushGate])
        sem := fun a => l.sem a && r.sem a
        eval_eq := fun a => by
          have hp := b.pushGate_eval (.and l.wire r.wire) (Bool.and_eq_true_iff.mpr ⟨l.valid, r.valid⟩) a
          simpa [res, InterpGate.eval, l.eval_eq a, r.eval_eq a] using hp }
    sem_eq := rfl }

/-- Emit an `.or` gate on `b` with semantic specification. -/
def mkOr {N : Nat} (b : CircuitBuilder N) (l r : SemWire b) :
    CStep b 1 (fun a => l.sem a || r.sem a) :=
  let res := b.pushGate (.or l.wire r.wire) (Bool.and_eq_true_iff.mpr ⟨l.valid, r.valid⟩)
  { builder := res.1
    pref := ⟨[.or l.wire r.wire], rfl⟩
    len_le := by simp [res, CircuitBuilder.pushGate]
    out :=
      { wire := res.2
        valid := decide_eq_true (by simp [res, CircuitBuilder.pushGate])
        sem := fun a => l.sem a || r.sem a
        eval_eq := fun a => by
          have hp := b.pushGate_eval (.or l.wire r.wire) (Bool.and_eq_true_iff.mpr ⟨l.valid, r.valid⟩) a
          simpa [res, InterpGate.eval, l.eval_eq a, r.eval_eq a] using hp }
    sem_eq := rfl }

/-- Emit a 1-bit multiplexer `(c ∧ t) ∨ (¬c ∧ e)` on `b` in 4 gates. -/
def mkMux {N : Nat} (b : CircuitBuilder N) (c t e : SemWire b) :
    CStep b 4 (fun a => if c.sem a then t.sem a else e.sem a) :=
  let s1 := mkNot b c
  let s2 := mkAnd s1.builder (c.lift s1.pref) (t.lift s1.pref)
  let s3 := mkAnd s2.builder (s1.out.lift s2.pref) (e.lift (pref_trans s1.pref s2.pref))
  let s4 := mkOr s3.builder (s2.out.lift s3.pref) s3.out
  { builder := s4.builder
    pref := pref_trans s1.pref (pref_trans s2.pref (pref_trans s3.pref s4.pref))
    len_le := by have := s1.len_le; have := s2.len_le; have := s3.len_le; have := s4.len_le; omega
    out :=
      { wire := s4.out.wire
        valid := s4.out.valid
        sem := fun a => if c.sem a then t.sem a else e.sem a
        eval_eq := fun a => by
          rw [s4.out.eval_eq a, s4.sem_eq]
          dsimp only [SemWire.lift]
          rw [s2.sem_eq, s3.sem_eq]
          dsimp only [SemWire.lift]
          rw [s1.sem_eq]
          dsimp only
          cases c.sem a <;> cases t.sem a <;> cases e.sem a <;> rfl }
    sem_eq := rfl }

/-- Emit a 1-bit biconditional `l ↔ r` on `b` in 5 gates. -/
def mkIff {N : Nat} (b : CircuitBuilder N) (l r : SemWire b) :
    CStep b 5 (fun a => l.sem a == r.sem a) :=
  let s1 := mkNot b r
  let s2 := mkMux s1.builder (l.lift s1.pref) (r.lift s1.pref) s1.out
  { builder := s2.builder
    pref := pref_trans s1.pref s2.pref
    len_le := by have := s1.len_le; have := s2.len_le; omega
    out :=
      { wire := s2.out.wire
        valid := s2.out.valid
        sem := fun a => l.sem a == r.sem a
        eval_eq := fun a => by
          rw [s2.out.eval_eq a, s2.sem_eq]
          dsimp only [SemWire.lift]
          rw [s1.sem_eq]
          dsimp only
          by_cases hl : l.sem a = true <;> cases r.sem a <;> simp [hl] }
    sem_eq := rfl }

/-- Embed a well-formed `MultiCircuit M K` fed by `ins : Fin M → SemWire b` onto `b` via
`substMultiCircuit`, returning the extended builder and `K` semantic output wires. -/
structure CSub {N M K : Nat} (b : CircuitBuilder N) (ins : Fin M → SemWire b)
    (C : MultiCircuit M K) where
  builder : CircuitBuilder N
  pref : ∃ suf, builder.gates = b.gates ++ suf
  len_eq : builder.gates.length = b.gates.length + M + C.gates.length
  outs : Fin K → SemWire builder
  sem_eq : ∀ (i : Fin K) (a : Assignment N),
    (outs i).sem a = C.evalAssign (fun v => (ins v).sem a) i

/-- Construct `CSub` from `substMultiCircuit`. -/
def mkSub {N M K : Nat} (b : CircuitBuilder N) (ins : Fin M → SemWire b)
    (C : MultiCircuit M K) (hC : C.WellFormed) : CSub b ins C :=
  let inWires : Fin M → InterpWire N := fun v => (ins v).wire
  have hIn : ∀ v, (inWires v).valid b.gates.length = true := fun v => (ins v).valid
  let mc := substMultiCircuit b.gates inWires C
  have hwf := substMultiCircuit_wf b.wf hIn hC
  let b' : CircuitBuilder N := ⟨mc.gates, hwf.2⟩
  { builder := b'
    pref := ⟨(List.finRange M).map (fun i => InterpGate.not (inWires i)) ++
      C.gates.map (substGate b.gates.length inWires), by
      simp [b', mc, substMultiCircuit, List.append_assoc]⟩
    len_eq := by simp [b', mc, substMultiCircuit, List.length_append]; omega
    outs := fun i =>
      { wire := mc.outputs.get (i.cast mc.outputs_len.symm)
        valid := hwf.1 _ (List.getElem_mem _)
        sem := fun a => C.evalAssign (fun v => (ins v).sem a) i
        eval_eq := fun a => by
          have hev := congrFun (substMultiCircuit_evalAssign hIn hC a) i
          have hfn : (fun v => (inWires v).eval a (evalInterpGates a b.gates [])) =
              (fun v => (ins v).sem a) := funext fun v => (ins v).eval_eq a
          simpa only [b', mc, MultiCircuit.evalAssign, hfn] using hev }
    sem_eq := fun _ _ => rfl }

/-- Package a `CircuitBuilder N` and `Fin K → SemWire b` into a well-formed `MultiCircuit N K`. -/
def toMultiCircuit {N K : Nat} (b : CircuitBuilder N) (outs : Fin K → SemWire b) :
    MultiCircuit N K where
  gates := b.gates
  outputs := (List.finRange K).map (fun i => (outs i).wire)
  outputs_len := by simp

/-- Well-formedness, gate count, and evaluation of `toMultiCircuit`. -/
theorem toMultiCircuit_spec {N K : Nat} (b : CircuitBuilder N) (outs : Fin K → SemWire b) :
    (toMultiCircuit b outs).WellFormed ∧
    (toMultiCircuit b outs).gates.length = b.gates.length ∧
    ∀ (a : Assignment N) (i : Fin K),
      (toMultiCircuit b outs).evalAssign a i = (outs i).sem a := by
  refine ⟨⟨fun u hu => ?_, b.wf⟩, rfl, fun a i => ?_⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact (outs j).valid
  · dsimp only [toMultiCircuit, MultiCircuit.evalAssign]
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.val_cast,
      Fin.val_mk, Fin.eta]
    exact (outs i).eval_eq a

/-- Output wire lookup on `toMultiCircuit b outs` recovers `(outs i).wire` identically. -/
theorem toMultiCircuit_get_output {N K : Nat} (b : CircuitBuilder N) (outs : Fin K → SemWire b)
    (i : Fin K) :
    (toMultiCircuit b outs).outputs.get (i.cast (toMultiCircuit b outs).outputs_len.symm) =
      (outs i).wire := by
  dsimp only [toMultiCircuit]
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.val_cast,
    Fin.val_mk, Fin.eta]
  rfl

/-- Padded lookup on a semantic wire vector `ws : Fin w → SemWire b`, returning `.const false`
beyond `w`. -/
def padSemWire {N w : Nat} {b : CircuitBuilder N} (ws : Fin w → SemWire b) (j : Nat) :
    SemWire b :=
  if h : j < w then ws ⟨j, h⟩ else SemWire.const b false

/-- Semantics of `padSemWire`. -/
theorem padSemWire_sem {N w : Nat} {b : CircuitBuilder N} (ws : Fin w → SemWire b)
    (j : Nat) (a : Assignment N) :
    (padSemWire ws j).sem a = padBool (fun i : Fin w => (ws i).sem a) j := by
  dsimp only [padSemWire, padBool]; split_ifs <;> rfl

/-- Input wire `j : Fin w` of argument `i : Fin k` in a `(k * w)`-input circuit. -/
def argSemWire {k w : Nat} (b : CircuitBuilder (k * w)) (i : Fin k) (j : Fin w) :
    SemWire b :=
  SemWire.lit b ⟨i.val * w + j.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hmul : i.val * w + w ≤ k * w := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi
    omega⟩ true

/-- Semantics of `argSemWire`: exact binary digit `j` of argument `i`. -/
theorem argSemWire_sem {k w : Nat} (b : CircuitBuilder (k * w)) (i : Fin k) (j : Fin w)
    (a : Assignment (k * w)) :
    (argSemWire b i j).sem a = natBit (decodeEnv w a i) j.val := by
  dsimp only [argSemWire, SemWire.lit, decodeEnv]
  rw [natBit_decodeBits_fin]
  cases a _ <;> rfl

/-- Pack `k` semantic wire vectors of width `w` into a single `Fin (k * w) → SemWire b`. -/
def packVecs {N k w : Nat} {b : CircuitBuilder N} (vs : Fin k → Fin w → SemWire b) :
    Fin (k * w) → SemWire b :=
  fun idx =>
    if hw : w = 0 then False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
    else vs ⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ idx.isLt)⟩
      ⟨idx.val % w, Nat.mod_lt _ (Nat.pos_of_ne_zero hw)⟩

/-- Decoding `packVecs vs` recovers `decodeBits (vs i)` for every argument `i : Fin k`. -/
theorem decodeEnv_packVecs {N k w : Nat} {b : CircuitBuilder N}
    (vs : Fin k → Fin w → SemWire b) (a : Assignment N) (i : Fin k) :
    decodeEnv w (fun idx => (packVecs vs idx).sem a) i =
      decodeBits (fun j : Fin w => (vs i j).sem a) := by
  dsimp only [decodeEnv]
  congr 1; funext j
  have hw : w ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
  dsimp only [packVecs]
  simp only [hw, ↓reduceDIte]
  have hdiv : (i.val * w + j.val) / w = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hw), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * w + j.val) % w = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1
  exact congrArg₂ vs (Fin.ext hdiv) (Fin.ext hmod)

/-! ### Zero-Reduction `EF0` Combinators & Linear-Formula Truth-Table Completeness -/

/-- Retype an `EFDeriv` across a formula equality without `Eq.rec`, keeping `size` and `extCount`
definitionally identical. -/
def efRetype {n : Nat} (hyps : List (FregeFormula n)) (target : FregeFormula n)
    {goal₁ : FregeFormula n} (π : EFDeriv hyps goal₁) (h : goal₁ = target) :
    EFDeriv hyps target where
  extCount := π.extCount
  extDefs := π.extDefs
  extLen := π.extLen
  extValid := π.extValid
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_eq := h ▸ π.last_eq

/-- Retype the hypothesis list of an `EFDeriv` across a list equality without `Eq.rec`. -/
def efRetypeHyps {n : Nat} {hyps₁ : List (FregeFormula n)} (hyps₂ : List (FregeFormula n))
    {goal : FregeFormula n} (π : EFDeriv hyps₁ goal) (h : hyps₁ = hyps₂) :
    EFDeriv hyps₂ goal where
  extCount := π.extCount
  extDefs := π.extDefs
  extLen := π.extLen
  extValid := π.extValid
  steps := π.steps
  valid := h ▸ π.valid
  nonempty := π.nonempty
  last_eq := π.last_eq

/-- An extension-free (`extCount = 0`) Extended Frege derivation bundled with a pure symbolic
`Nat` upper bound `bound` on `deriv.size`, avoiding kernel reduction of step lists. -/
structure EF0 {n : Nat} (hyps : List (FregeFormula n)) (goal : FregeFormula n) (bound : Nat) where
  deriv : EFDeriv hyps goal
  ext0 : deriv.extCount = 0
  size_le : deriv.size ≤ bound

/-- Relax the symbolic size upper bound of an `EF0` derivation. -/
def EF0.le {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n} {b₁ b₂ : Nat}
    (h : b₁ ≤ b₂) (d : EF0 hyps goal b₁) : EF0 hyps goal b₂ where
  deriv := d.deriv
  ext0 := d.ext0
  size_le := Nat.le_trans d.size_le h

/-- Retype the goal of an `EF0` derivation across a formula equality. -/
def EF0.retype {n : Nat} {hyps : List (FregeFormula n)} (target : FregeFormula n)
    {goal₁ : FregeFormula n} {b : Nat} (d : EF0 hyps goal₁ b) (h : goal₁ = target) :
    EF0 hyps target b where
  deriv := efRetype hyps target d.deriv h
  ext0 := d.ext0
  size_le := d.size_le

/-- Retype the hypothesis list of an `EF0` derivation across a list equality. -/
def EF0.retypeHyps {n : Nat} {hyps₁ : List (FregeFormula n)} (hyps₂ : List (FregeFormula n))
    {goal : FregeFormula n} {b : Nat} (d : EF0 hyps₁ goal b) (h : hyps₁ = hyps₂) :
    EF0 hyps₂ goal b where
  deriv := efRetypeHyps hyps₂ d.deriv h
  ext0 := d.ext0
  size_le := d.size_le

/-- Hypothesis rule in `EF0` (bound `1`). -/
def EF0.hyp {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n)
    (hmem : φ ∈ hyps) : EF0 hyps φ 1 where
  deriv := efDeriv_hyp hyps φ hmem
  ext0 := rfl
  size_le := Nat.le_refl 1

/-- Hilbert `K` axiom `φ → (ψ → φ)` in `EF0` (bound `1`). -/
def EF0.axK {n : Nat} (hyps : List (FregeFormula n)) (φ ψ : FregeFormula n) :
    EF0 hyps (.imp φ (.imp ψ φ)) 1 where
  deriv := efDeriv_axK hyps φ ψ
  ext0 := rfl
  size_le := Nat.le_refl 1

/-- Double-negation elimination axiom `¬¬φ → φ` in `EF0` (bound `1`). -/
def EF0.axDN {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (.imp φ.neg.neg φ) 1 where
  deriv := efDeriv_axDN hyps φ
  ext0 := rfl
  size_le := Nat.le_refl 1

/-- Hypothesis weakening in `EF0`, preserving the exact bound. -/
def EF0.weaken {n : Nat} {hyps₁ hyps₂ : List (FregeFormula n)} {goal : FregeFormula n} {b : Nat}
    (hsub : ∀ φ ∈ hyps₁, φ ∈ hyps₂) (d : EF0 hyps₁ goal b) : EF0 hyps₂ goal b where
  deriv := efDeriv_weaken hsub d.deriv
  ext0 := d.ext0
  size_le := d.size_le

/-- Modus ponens in `EF0`, adding bounds plus `1`. -/
def EF0.mp {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps φ b₁) (d₂ : EF0 hyps (.imp φ ψ) b₂) : EF0 hyps ψ (b₁ + b₂ + 1) where
  deriv := efDeriv_mp d₁.deriv d₂.deriv
  ext0 := by change d₁.deriv.extCount + d₂.deriv.extCount = 0; rw [d₁.ext0, d₂.ext0]
  size_le := by
    rw [efDeriv_mp_size]
    have h1 := d₁.size_le; have h2 := d₂.size_le; omega

/-- Deduction theorem in `EF0`, multiplying the bound by `5`. -/
def EF0.deduct {n : Nat} {φ : FregeFormula n} {hyps : List (FregeFormula n)}
    {goal : FregeFormula n} {b : Nat} (d : EF0 (φ :: hyps) goal b) :
    EF0 hyps (.imp φ goal) (5 * b) where
  deriv := ef_deduction d.deriv
  ext0 := d.ext0
  size_le := by
    have h1 := ef_deduction_size d.deriv
    have h0 := d.ext0
    have h2 : d.deriv.steps.length ≤ b := by
      have hs := d.size_le; dsimp only [EFDeriv.size] at hs; omega
    omega

/-- Uniform variable substitution in `EF0`, preserving the exact bound. -/
def EF0.subst {n₁ n₂ : Nat} {hyps : List (FregeFormula n₁)} {goal : FregeFormula n₁} {b : Nat}
    (σ : Fin n₁ → FregeFormula n₂) (d : EF0 hyps goal b) :
    EF0 (hyps.map (substFormula σ)) (substFormula σ goal) b where
  deriv := substEFDeriv σ d.deriv
  ext0 := d.ext0
  size_le := by rw [substEFDeriv_size]; exact d.size_le

/-- Instantiate a closed `EF0 [] φ b` under substitution `σ` into any hypothesis list `hyps`. -/
def EF0.inst {n k : Nat} (hyps : List (FregeFormula n)) (target : FregeFormula n)
    {φ : FregeFormula k} {b : Nat} (d : EF0 ([] : List (FregeFormula k)) φ b)
    (σ : Fin k → FregeFormula n) (heq : substFormula σ φ = target) : EF0 hyps target b :=
  (EF0.weaken (fun _ h => False.elim (List.not_mem_nil h)) (EF0.subst σ d)).retype target heq

/-- Identity `φ → φ` in `EF0` (bound `5`). -/
def EF0.id {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (φ.imp φ) 5 :=
  EF0.deduct (EF0.hyp (φ :: hyps) φ List.mem_cons_self)

/-- Ex falso quodlibet `⊥ → φ` in `EF0` (bound `25`). -/
def EF0.exFalso {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (.imp .falsum φ) 25 :=
  let hs := FregeFormula.falsum :: hyps
  let hbot := EF0.hyp hs .falsum List.mem_cons_self
  let hnn : EF0 hs φ.neg.neg 3 := EF0.mp hbot (EF0.axK hs .falsum φ.neg)
  EF0.deduct (EF0.mp hnn (EF0.axDN hs φ))

/-- Helper to build a `Fin 2` substitution map. -/
def sub2 {α : Type} (a b : α) : Fin 2 → α := fun i => if i.val = 0 then a else b

/-- Helper to build a `Fin 3` substitution map. -/
def sub3 {α : Type} (a b c : α) : Fin 3 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

/-- Helper to build a `Fin 4` substitution map. -/
def sub4 {α : Type} (a b c d : α) : Fin 4 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

/-- Helper to build a `Fin 5` substitution map. -/
def sub5 {α : Type} (a b c d e : α) : Fin 5 → α :=
  fun i =>
    if i.val = 0 then a
    else if i.val = 1 then b
    else if i.val = 2 then c
    else if i.val = 3 then d
    else e

private def ttSchemaImpFalseL :
    EF0 ([] : List (FregeFormula 2)) ((FregeFormula.var 0).neg.imp ((FregeFormula.var 0).imp (.var 1))) 750 :=
  let a : FregeFormula 2 := .var 0
  let b : FregeFormula 2 := .var 1
  let hs := [a, a.neg]
  let hbot := EF0.mp (EF0.hyp hs a List.mem_cons_self)
    (EF0.hyp hs a.neg (List.mem_cons_of_mem _ List.mem_cons_self))
  let hb := EF0.mp hbot (EF0.exFalso hs b)
  (EF0.deduct (EF0.deduct hb)).le (by omega)

private def ttSchemaImpFalse :
    EF0 ([] : List (FregeFormula 2))
      ((FregeFormula.var 0).imp ((FregeFormula.var 1).neg.imp ((FregeFormula.var 0).imp (.var 1)).neg)) 625 :=
  let a : FregeFormula 2 := .var 0
  let b : FregeFormula 2 := .var 1
  let hs := [a.imp b, b.neg, a]
  let ha := EF0.hyp hs a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hnb := EF0.hyp hs b.neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hab := EF0.hyp hs (a.imp b) List.mem_cons_self
  let hbot := EF0.mp (EF0.mp ha hab) hnb
  EF0.deduct (EF0.deduct (EF0.deduct hbot))

private def ttSchemaCaseSplit :
    EF0 ([] : List (FregeFormula 2))
      (((FregeFormula.var 0).imp (.var 1)).imp (((FregeFormula.var 0).neg.imp (.var 1)).imp (.var 1))) 4000 :=
  let a : FregeFormula 2 := .var 0
  let b : FregeFormula 2 := .var 1
  let h3 := [b.neg, a.neg.imp b, a.imp b]
  let h4 := a :: h3
  let ha := EF0.hyp h4 a List.mem_cons_self
  let hnb4 := EF0.hyp h4 b.neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hab4 := EF0.hyp h4 (a.imp b)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hna : EF0 h3 a.neg 25 := EF0.deduct (EF0.mp (EF0.mp ha hab4) hnb4)
  let hnab3 := EF0.hyp h3 (a.neg.imp b) (List.mem_cons_of_mem _ List.mem_cons_self)
  let hnb3 := EF0.hyp h3 b.neg List.mem_cons_self
  let hbot3 : EF0 h3 .falsum 29 := EF0.mp (EF0.mp hna hnab3) hnb3
  let hb2 : EF0 [a.neg.imp b, a.imp b] b 147 :=
    EF0.mp (EF0.deduct hbot3) (EF0.axDN [a.neg.imp b, a.imp b] b)
  (EF0.deduct (EF0.deduct hb2)).le (by omega)

attribute [irreducible] ttSchemaImpFalseL ttSchemaImpFalse ttSchemaCaseSplit

/-- Structural size of a `FregeFormula`, used to bound `ttComplete` purely arithmetically. -/
def formulaSize {n : Nat} : FregeFormula n → Nat
  | .var _ => 1
  | .falsum => 1
  | .imp α β => formulaSize α + formulaSize β + 1

/-- Pure arithmetic bound for variable elimination in `ttComplete`. -/
def ttElimBound : Nat → Nat → Nat
  | 0, B => B
  | k + 1, B => ttElimBound k (10 * B + 4002)

/-- Pure arithmetic size upper bound for `ttComplete` on a `k`-variable tautology `φ`. -/
def ttBound (k : Nat) (φ : FregeFormula k) : Nat :=
  ttElimBound k (800 * formulaSize φ)

private def ttAssignHyps (n : Nat) : Nat → Assignment n → List (FregeFormula n)
  | 0, _ => []
  | k + 1, a =>
      if h : k < n then
        (if a ⟨k, h⟩ then FregeFormula.var ⟨k, h⟩ else (FregeFormula.var ⟨k, h⟩).neg) ::
          ttAssignHyps n k a
      else ttAssignHyps n k a

private theorem mem_ttAssignHyps {n : Nat} (k : Nat) (a : Assignment n) (v : Fin n)
    (hv : v.val < k) :
    (if a v then FregeFormula.var v else (FregeFormula.var v).neg) ∈ ttAssignHyps n k a := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ hv)
  | succ k ih =>
      dsimp only [ttAssignHyps]
      by_cases hlt : k < n
      · simp only [hlt, ↓reduceDIte]
        by_cases heq : v.val = k
        · rw [show (⟨k, hlt⟩ : Fin n) = v from Fin.ext heq.symm]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (by omega))
      · simp only [hlt, ↓reduceDIte]; exact ih (by omega)

private theorem ttAssignHyps_setBit {n : Nat} (k : Nat) (a : Assignment n) (b : Bool) :
    ttAssignHyps n k (fun v => if v.val = k then b else a v) = ttAssignHyps n k a := by
  have go : ∀ m ≤ k, ttAssignHyps n m (fun v => if v.val = k then b else a v) =
      ttAssignHyps n m a := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
        dsimp only [ttAssignHyps]
        by_cases hmn : m < n
        · have hne : m ≠ k := by omega
          simp only [hmn, ↓reduceDIte, Fin.val_mk, hne, ↓reduceIte, ih (by omega)]
        · simp only [hmn, ↓reduceDIte, ih (by omega)]
  exact go k (Nat.le_refl _)

private def ttEvalAssign {n : Nat} (a : Assignment n) : (φ : FregeFormula n) →
    EF0 (ttAssignHyps n n a) (if φ.eval a then φ else φ.neg) (800 * formulaSize φ)
  | .var v =>
      (EF0.hyp (ttAssignHyps n n a)
        (if (FregeFormula.var v).eval a then FregeFormula.var v else (FregeFormula.var v).neg)
        (mem_ttAssignHyps n a v v.isLt)).le (by dsimp only [formulaSize]; omega)
  | .falsum =>
      (EF0.id (ttAssignHyps n n a) .falsum).le (by dsimp only [formulaSize]; omega)
  | .imp α β =>
      let hyps := ttAssignHyps n n a
      let ihα := ttEvalAssign a α
      let ihβ := ttEvalAssign a β
      match hα : α.eval a, hβ : β.eval a with
      | false, false =>
          let dα := ihα.retype α.neg (by simp [hα])
          let ds := EF0.inst hyps (α.neg.imp (α.imp β)) ttSchemaImpFalseL (sub2 α β) rfl
          ((EF0.mp dα ds).retype _ (by simp [FregeFormula.eval, hα, hβ])).le
            (by dsimp only [formulaSize]; omega)
      | false, true =>
          let dα := ihα.retype α.neg (by simp [hα])
          let ds := EF0.inst hyps (α.neg.imp (α.imp β)) ttSchemaImpFalseL (sub2 α β) rfl
          ((EF0.mp dα ds).retype _ (by simp [FregeFormula.eval, hα, hβ])).le
            (by dsimp only [formulaSize]; omega)
      | true, true =>
          let dβ := ihβ.retype β (by simp [hβ])
          ((EF0.mp dβ (EF0.axK hyps β α)).retype _ (by simp [FregeFormula.eval, hα, hβ])).le
            (by dsimp only [formulaSize]; omega)
      | true, false =>
          let dα := ihα.retype α (by simp [hα])
          let dβ := ihβ.retype β.neg (by simp [hβ])
          let ds := EF0.inst hyps (α.imp (β.neg.imp (α.imp β).neg)) ttSchemaImpFalse (sub2 α β) rfl
          ((EF0.mp dβ (EF0.mp dα ds)).retype _ (by simp [FregeFormula.eval, hα, hβ])).le
            (by dsimp only [formulaSize]; omega)

private def ttElimVars {n : Nat} (φ : FregeFormula n) :
    ∀ (k : Nat) (B : Nat), k ≤ n →
      (∀ a : Assignment n, EF0 (ttAssignHyps n k a) φ B) →
      EF0 [] φ (ttElimBound k B)
  | 0, B, _, h => h (fun _ => false)
  | k + 1, B, hk, h =>
      ttElimVars φ k (10 * B + 4002) (by omega) (fun a =>
        let hyps := ttAssignHyps n k a
        let vk : FregeFormula n := .var ⟨k, by omega⟩
        let aT : Assignment n := fun v => if v.val = k then true else a v
        let aF : Assignment n := fun v => if v.val = k then false else a v
        have hT0 : ttAssignHyps n (k + 1) aT = vk :: hyps := by
          dsimp only [ttAssignHyps, vk, hyps]
          simp only [show k < n by omega, ↓reduceDIte, aT, Fin.val_mk, ↓reduceIte,
            ttAssignHyps_setBit k a true]
        have hF0 : ttAssignHyps n (k + 1) aF = vk.neg :: hyps := by
          dsimp only [ttAssignHyps, vk, hyps]
          simp only [show k < n by omega, ↓reduceDIte, aF, Fin.val_mk, ↓reduceIte,
            Bool.false_eq_true, ttAssignHyps_setBit k a false]
        let dT := EF0.deduct ((h aT).retypeHyps (vk :: hyps) hT0)
        let dF := EF0.deduct ((h aF).retypeHyps (vk.neg :: hyps) hF0)
        let dcs := EF0.inst hyps ((vk.imp φ).imp ((vk.neg.imp φ).imp φ))
          ttSchemaCaseSplit (sub2 vk φ) rfl
        (EF0.mp dF (EF0.mp dT dcs)).le (by omega))

/-- Constructive extension-free truth-table completeness with pure arithmetic size bound
`ttBound k φ`, avoiding any kernel unfolding of `EFDeriv` steps. -/
def ttComplete {k : Nat} (φ : FregeFormula k) (htaut : ∀ a : Assignment k, φ.eval a = true) :
    EF0 ([] : List (FregeFormula k)) φ (ttBound k φ) :=
  ttElimVars φ k (800 * formulaSize φ) (Nat.le_refl k) (fun a =>
    (ttEvalAssign a φ).retype φ (by simp [htaut a]))

/-- Instantiate any `k`-variable propositional tautology `φ` under `σ` into `EF0 hyps target`
with pure arithmetic bound `ttBound k φ`. -/
def EF0.schema {n k : Nat} (hyps : List (FregeFormula n)) (target : FregeFormula n)
    (φ : FregeFormula k) (htaut : ∀ a : Assignment k, φ.eval a = true)
    (σ : Fin k → FregeFormula n) (heq : substFormula σ φ = target) :
    EF0 hyps target (ttBound k φ) :=
  EF0.inst hyps target (ttComplete φ htaut) σ heq

attribute [irreducible] ttComplete

/-- Standard uniform constant covering single-step `O(1)` propositional biconditional combinators. -/
def coreC : Nat := 100000000

private def schIffRefl : EF0 ([] : List (FregeFormula 1)) (fregeIff (.var 0) (.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [fregeIff_eval, FregeFormula.eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffSymm :
    EF0 ([] : List (FregeFormula 2)) ((fregeIff (.var 0) (.var 1)).imp (fregeIff (.var 1) (.var 0))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schIffTrans :
    EF0 ([] : List (FregeFormula 3))
      ((fregeIff (.var 0) (.var 1)).imp ((fregeIff (.var 1) (.var 2)).imp (fregeIff (.var 0) (.var 2))))
      coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le (by decide)

private def schIffNot :
    EF0 ([] : List (FregeFormula 2))
      ((fregeIff (.var 0) (.var 1)).imp (fregeIff (FregeFormula.var 0).neg (FregeFormula.var 1).neg))
      coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval]
    cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schIffMP :
    EF0 ([] : List (FregeFormula 2))
      ((fregeIff (.var 0) (.var 1)).imp ((FregeFormula.var 0).imp (.var 1))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schIffMPR :
    EF0 ([] : List (FregeFormula 2))
      ((fregeIff (.var 0) (.var 1)).imp ((FregeFormula.var 1).imp (.var 0))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schIffImp :
    EF0 ([] : List (FregeFormula 4))
      ((fregeIff (.var 0) (.var 1)).imp ((fregeIff (.var 2) (.var 3)).imp
        (fregeIff ((FregeFormula.var 0).imp (.var 2)) ((FregeFormula.var 1).imp (.var 3)))))
      (20 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)).le (by decide)

private def schMuxNotIff :
    EF0 ([] : List (FregeFormula 2))
      (fregeIff (fregeOr (fregeAnd (.var 0) (.var 1))
        (fregeAnd (FregeFormula.var 0).neg (FregeFormula.var 1).neg))
        (fregeIff (.var 0) (.var 1))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeOr_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

attribute [irreducible] schIffRefl schIffSymm schIffTrans schIffNot schIffMP schIffMPR
  schIffImp schMuxNotIff

/-- Reflexivity `φ ↔ φ` in `EF0`. -/
def EF0.iffRefl {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff φ φ) coreC :=
  EF0.inst hyps (fregeIff φ φ) schIffRefl (fun _ => φ) rfl

/-- Symmetry of `fregeIff` in `EF0`. -/
def EF0.iffSymm {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeIff φ ψ) b) : EF0 hyps (fregeIff ψ φ) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((fregeIff φ ψ).imp (fregeIff ψ φ)) schIffSymm (sub2 φ ψ) rfl)

/-- Transitivity of `fregeIff` in `EF0`. -/
def EF0.iffTrans {n : Nat} {hyps : List (FregeFormula n)} {φ ψ χ : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (fregeIff φ ψ) b₁) (d₂ : EF0 hyps (fregeIff ψ χ) b₂) :
    EF0 hyps (fregeIff φ χ) (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps
    ((fregeIff φ ψ).imp ((fregeIff ψ χ).imp (fregeIff φ χ)))
    schIffTrans (sub3 φ ψ χ) rfl))).le (by omega)

/-- Negation congruence for `fregeIff` in `EF0`. -/
def EF0.iffNot {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeIff φ ψ) b) : EF0 hyps (fregeIff φ.neg ψ.neg) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((fregeIff φ ψ).imp (fregeIff φ.neg ψ.neg)) schIffNot (sub2 φ ψ) rfl)

/-- Implication congruence for `fregeIff` in `EF0`. -/
def EF0.iffImp {n : Nat} {hyps : List (FregeFormula n)} {a b c d : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (fregeIff a b) b₁) (d₂ : EF0 hyps (fregeIff c d) b₂) :
    EF0 hyps (fregeIff (a.imp c) (b.imp d)) (b₁ + b₂ + 20 * coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps
    ((fregeIff a b).imp ((fregeIff c d).imp (fregeIff (a.imp c) (b.imp d))))
    schIffImp (sub4 a b c d) rfl))).le (by omega)

/-- Conjunction congruence for `fregeIff` in `EF0`. -/
def EF0.iffAnd {n : Nat} {hyps : List (FregeFormula n)} {a b c d : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (fregeIff a b) b₁) (d₂ : EF0 hyps (fregeIff c d) b₂) :
    EF0 hyps (fregeIff (fregeAnd a c) (fregeAnd b d)) (b₁ + b₂ + 22 * coreC + 4) :=
  (EF0.iffNot (EF0.iffImp d₁ (EF0.iffNot d₂))).le (by omega)

/-- Disjunction congruence for `fregeIff` in `EF0`. -/
def EF0.iffOr {n : Nat} {hyps : List (FregeFormula n)} {a b c d : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (fregeIff a b) b₁) (d₂ : EF0 hyps (fregeIff c d) b₂) :
    EF0 hyps (fregeIff (fregeOr a c) (fregeOr b d)) (b₁ + b₂ + 21 * coreC + 3) :=
  (EF0.iffImp (EF0.iffNot d₁) d₂).le (by omega)

/-- Biconditional congruence for `fregeIff` in `EF0`. -/
def EF0.iffIff {n : Nat} {hyps : List (FregeFormula n)} {a b c d : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (fregeIff a b) b₁) (d₂ : EF0 hyps (fregeIff c d) b₂) :
    EF0 hyps (fregeIff (fregeIff a c) (fregeIff b d)) (2 * b₁ + 2 * b₂ + 62 * coreC + 8) :=
  (EF0.iffAnd (EF0.iffImp d₁ d₂) (EF0.iffImp d₂ d₁)).le (by omega)

/-- Forward modus ponens across `fregeIff` in `EF0`. -/
def EF0.iffMP {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b₁ b₂ : Nat}
    (dIff : EF0 hyps (fregeIff φ ψ) b₁) (dφ : EF0 hyps φ b₂) :
    EF0 hyps ψ (b₁ + b₂ + coreC + 2) :=
  (EF0.mp dφ (EF0.mp dIff (EF0.inst hyps ((fregeIff φ ψ).imp (φ.imp ψ))
    schIffMP (sub2 φ ψ) rfl))).le (by omega)

/-- Backward modus ponens across `fregeIff` in `EF0`. -/
def EF0.iffMPR {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b₁ b₂ : Nat}
    (dIff : EF0 hyps (fregeIff φ ψ) b₁) (dψ : EF0 hyps ψ b₂) :
    EF0 hyps φ (b₁ + b₂ + coreC + 2) :=
  (EF0.mp dψ (EF0.mp dIff (EF0.inst hyps ((fregeIff φ ψ).imp (ψ.imp φ))
    schIffMPR (sub2 φ ψ) rfl))).le (by omega)

private def liftZeroFormula {n K : Nat} : FregeFormula (n + 0) → FregeFormula (n + K)
  | .var v => .var ⟨v.val, by have := v.isLt; omega⟩
  | .falsum => .falsum
  | .imp α β => .imp (liftZeroFormula α) (liftZeroFormula β)

private theorem liftZeroFormula_lift0 {n K : Nat} (φ : FregeFormula n) :
    liftZeroFormula (K := K) (liftFormula 0 φ) = liftFormula K φ := by
  induction φ with
  | var _ => rfl
  | falsum => rfl
  | imp α β ih₁ ih₂ =>
      dsimp only [liftFormula, liftZeroFormula]
      rw [ih₁, ih₂]

private def liftZeroStep {n K : Nat} (off : Nat) : EFStep n 0 → EFStep n K
  | .hyp φ => .hyp φ
  | .extFwd _ => .axK .falsum .falsum
  | .extBwd _ => .axK .falsum .falsum
  | .axK α β => .axK (liftZeroFormula α) (liftZeroFormula β)
  | .axS α β γ => .axS (liftZeroFormula α) (liftZeroFormula β) (liftZeroFormula γ)
  | .axDN α => .axDN (liftZeroFormula α)
  | .mp i j => .mp (off + i) (off + j)

private theorem efRun_getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem efRun_getD_append_right {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α) :
    (l₁ ++ l₂).getD (l₁.length + i) d = l₂.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private theorem liftZeroSteps_valid {n K : Nat} {hyps : List (FregeFormula n)}
    (extDefs : List (FregeFormula (n + K))) (base : List (FregeFormula (n + K))) :
    ∀ (prev0 : List (FregeFormula (n + 0))) (ss : List (EFStep n 0)),
      efStepsValid hyps [] prev0 ss = true →
      efStepsValid hyps extDefs (base ++ prev0.map (liftZeroFormula (K := K)))
        (ss.map (liftZeroStep base.length)) = true ∧
      efRun extDefs (base ++ prev0.map (liftZeroFormula (K := K))) (ss.map (liftZeroStep base.length)) =
        base ++ (efRun [] prev0 ss).map (liftZeroFormula (K := K))
  | _, [], _ => ⟨rfl, rfl⟩
  | prev0, s :: ss, hv => by
      simp only [efStepsValid, Bool.and_eq_true] at hv
      have hform : (liftZeroStep (K := K) base.length s).formula extDefs
          (base ++ prev0.map (liftZeroFormula (K := K))) =
          liftZeroFormula (K := K) (s.formula [] prev0) := by
        cases s with
        | hyp φ => exact (liftZeroFormula_lift0 (K := K) φ).symm
        | extFwd i => simp [EFStep.isValid] at hv
        | extBwd i => simp [EFStep.isValid] at hv
        | axK _ _ => rfl
        | axS _ _ _ => rfl
        | axDN _ => rfl
        | mp i j =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hj : j < prev0.length := hv.1.1.2
            dsimp only [liftZeroStep, EFStep.formula]
            rw [efRun_getD_append_right]
            have hget : (prev0.map (liftZeroFormula (K := K))).getD j .falsum =
                liftZeroFormula (K := K) (prev0.getD j .falsum) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
            rw [hget]
            cases hdj : prev0.getD j .falsum <;> rfl
      have hvalid : (liftZeroStep (K := K) base.length s).isValid hyps extDefs
          (base ++ prev0.map (liftZeroFormula (K := K))) = true := by
        cases s with
        | hyp φ => exact hv.1
        | extFwd i => simp [EFStep.isValid] at hv
        | extBwd i => simp [EFStep.isValid] at hv
        | axK _ _ => rfl
        | axS _ _ _ => rfl
        | axDN _ => rfl
        | mp i j =>
            dsimp only [liftZeroStep]
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
            have hi : i < prev0.length := hv.1.1.1
            have hj : j < prev0.length := hv.1.1.2
            refine ⟨⟨by simp; omega, by simp; omega⟩, ?_⟩
            rw [efRun_getD_append_right, efRun_getD_append_right]
            have hgi : (prev0.map (liftZeroFormula (K := K))).getD i .falsum =
                liftZeroFormula (K := K) (prev0.getD i .falsum) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
            have hgj : (prev0.map (liftZeroFormula (K := K))).getD j .falsum =
                liftZeroFormula (K := K) (prev0.getD j .falsum) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
            rw [hgi, hgj]
            cases hdj : prev0.getD j .falsum with
            | imp φ ψ =>
                rw [hdj] at hv
                have heq : prev0.getD i .falsum = φ := of_decide_eq_true hv.1.2
                rw [heq]; exact decide_eq_true rfl
            | var _ => rw [hdj] at hv; cases hv.1.2
            | falsum => rw [hdj] at hv; cases hv.1.2
      have hstep := liftZeroSteps_valid extDefs base (prev0 ++ [s.formula [] prev0]) ss hv.2
      have hprev : base ++ prev0.map (liftZeroFormula (K := K)) ++
          [(liftZeroStep (K := K) base.length s).formula extDefs
            (base ++ prev0.map (liftZeroFormula (K := K)))] =
          base ++ (prev0 ++ [s.formula [] prev0]).map (liftZeroFormula (K := K)) := by
        rw [hform, List.map_append, List.map_singleton, List.append_assoc]
      simp only [List.map_cons, efStepsValid, Bool.and_eq_true, efRun, hprev]
      exact ⟨⟨hvalid, hstep.1⟩, hstep.2⟩

private def appendEF0Raw {n K : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + K))} {φ : FregeFormula n} {B : Nat}
    (b : EFBuilder hyps extDefs) (d : EFDeriv hyps φ) (h0 : d.extCount = 0) (hs : d.size ≤ B) :
    Σ' (b' : EFBuilder hyps extDefs) (idx : Nat),
      b'.HasLine idx (liftFormula K φ) ∧
      b'.lines.length ≤ b.lines.length + B ∧
      ∀ i ψ, b.HasLine i ψ → b'.HasLine i ψ := by
  cases d with
  | mk ec ed el ev ss hv hne hlast =>
      dsimp only at h0
      subst h0
      have hnil : ed = [] := List.eq_nil_of_length_eq_zero el
      subst hnil
      have hlen0 : ss.length ≤ B := by dsimp only [EFDeriv.size] at hs; omega
      have hlv := liftZeroSteps_valid extDefs b.lines [] ss hv
      have hApp : efStepsValid hyps extDefs b.lines (ss.map (liftZeroStep b.lines.length)) = true := by
        simpa only [List.map_nil, List.append_nil] using hlv.1
      let b' := b.appendSteps (ss.map (liftZeroStep b.lines.length)) hApp
      have hlines' : b'.lines = b.lines ++ (efRun [] [] ss).map (liftZeroFormula (K := K)) := by
        simpa only [b', EFBuilder.appendSteps, List.map_nil, List.append_nil] using hlv.2
      have hpos : 0 < ss.length := List.length_pos_of_ne_nil hne
      have hrunLen : (efRun [] [] ss).length = ss.length := by
        rw [efRun_length, List.length_nil, Nat.zero_add]
      refine ⟨b', b.lines.length + (ss.length - 1), ⟨?_, ?_⟩, ?_, fun i ψ hi =>
        b.hasLine_appendSteps_old _ hApp hi⟩
      · rw [hlines', List.length_append, List.length_map, hrunLen]; omega
      · rw [hlines', efRun_getD_append_right]
        let run0 := efRun [] [] ss
        have hlt : ss.length - 1 < run0.length := by rw [hrunLen]; omega
        simp only [run0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
          Option.map_some, Option.getD_some]
        have hlast' : run0[ss.length - 1]'hlt = liftFormula 0 φ := by
          simpa only [run0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
            Option.getD_some] using hlast
        rw [hlast', liftZeroFormula_lift0]
      · rw [hlines', List.length_append, List.length_map, hrunLen]; omega

/-- Append an extension-free `EF0 hyps φ B` derivation into any `EFBuilder hyps extDefs`,
returning the new builder, the line index holding `liftFormula K φ`, monotonicity, and `≤ B` growth. -/
def efBuilderAppendEF0 {n K : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + K))} {φ : FregeFormula n} {B : Nat}
    (b : EFBuilder hyps extDefs) (d : EF0 hyps φ B) :
    Σ' (b' : EFBuilder hyps extDefs) (idx : Nat),
      b'.HasLine idx (liftFormula K φ) ∧
      b'.lines.length ≤ b.lines.length + B ∧
      ∀ i ψ, b.HasLine i ψ → b'.HasLine i ψ :=
  appendEF0Raw b d.deriv d.ext0 d.size_le

private def copyBuilderLine {n K : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + K))} (b : EFBuilder hyps extDefs)
    (i : Nat) (φ : FregeFormula (n + K)) (hi : b.HasLine i φ) :
    Σ' (b' : EFBuilder hyps extDefs),
      b'.HasLine (b'.lines.length - 1) φ ∧
      b'.lines.length = b.lines.length + 3 ∧
      b'.steps ≠ [] := by
  let b1 := b.push (.axK φ φ) rfl
  have hi1 : b1.HasLine i φ := b.hasLine_push_old _ rfl hi
  have hk1 : b1.HasLine b.lines.length (.imp φ (.imp φ φ)) := b.hasLine_push_self _ rfl
  have hv2 : (EFStep.mp i b.lines.length).isValid hyps extDefs b1.lines = true := by
    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hk1.2, hi1.2]
    exact ⟨⟨hi1.1, hk1.1⟩, trivial⟩
  let b2 := b1.push (.mp i b.lines.length) hv2
  have hi2 : b2.HasLine i φ := b1.hasLine_push_old _ hv2 hi1
  have h2 : b2.HasLine b1.lines.length (.imp φ φ) := by
    have h := b1.hasLine_push_self (.mp i b.lines.length) hv2
    dsimp only [EFStep.formula] at h; rwa [hk1.2] at h
  have hv3 : (EFStep.mp i b1.lines.length).isValid hyps extDefs b2.lines = true := by
    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, h2.2, hi2.2]
    exact ⟨⟨hi2.1, h2.1⟩, trivial⟩
  let b3 := b2.push (.mp i b1.lines.length) hv3
  have h3 : b3.HasLine (b3.lines.length - 1) φ := by
    have h := b2.hasLine_push_last (.mp i b1.lines.length) hv3
    dsimp only [EFStep.formula] at h; rwa [h2.2] at h
  have hl1 : b1.lines.length = b.lines.length + 1 := b.push_lines_length _ _
  have hl2 : b2.lines.length = b1.lines.length + 1 := b1.push_lines_length _ _
  have hl3 : b3.lines.length = b2.lines.length + 1 := b2.push_lines_length _ _
  refine ⟨b3, h3, by omega, b2.push_steps_nonempty _ hv3⟩

private def findHypLine {n : Nat} : List (FregeFormula n × Nat) → FregeFormula n → Option Nat
  | [], _ => none
  | (ψ, idx) :: rest, φ => if ψ == φ then some idx else findHypLine rest φ

private theorem findHypLine_sound {n K : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + K))} {b : EFBuilder hyps extDefs} :
    ∀ (tbl : List (FregeFormula n × Nat)) (φ : FregeFormula n),
      (∀ p ∈ tbl, b.HasLine p.2 (liftFormula K p.1)) →
      ∀ idx, findHypLine tbl φ = some idx → b.HasLine idx (liftFormula K φ)
  | [], _, _, _, h => by cases h
  | (ψ, j) :: rest, φ, htbl, idx, h => by
      dsimp only [findHypLine] at h
      by_cases heq : ψ == φ
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hψφ : ψ = φ := of_decide_eq_true heq
        subst hψφ; exact htbl _ List.mem_cons_self
      · simp only [heq, ↓reduceIte] at h
        exact findHypLine_sound rest φ (fun p hp => htbl p (List.mem_cons_of_mem _ hp)) idx h

private theorem findHypLine_mem {n : Nat} :
    ∀ (tbl : List (FregeFormula n × Nat)) (φ : FregeFormula n),
      (∃ idx, (φ, idx) ∈ tbl) → ∃ idx, findHypLine tbl φ = some idx
  | [], _, ⟨_, hm⟩ => False.elim (List.not_mem_nil hm)
  | (ψ, j) :: rest, φ, ⟨idx, hm⟩ => by
      dsimp only [findHypLine]
      by_cases heq : ψ == φ
      · simp only [heq, ↓reduceIte]; exact ⟨j, rfl⟩
      · simp only [heq, ↓reduceIte]
        rcases List.mem_cons.mp hm with hhead | htail
        · injection hhead with h1 _; subst h1; simp at heq
        · exact findHypLine_mem rest φ ⟨idx, htail⟩

private def spliceHypsTable {n K : Nat} {hyps₂ : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + K))} (B : Nat)
    (hyps₁ : List (FregeFormula n))
    (πs : (φ : FregeFormula n) → φ ∈ hyps₁ → EF0 hyps₂ φ B)
    (b : EFBuilder hyps₂ extDefs) :
    Σ' (b' : EFBuilder hyps₂ extDefs) (tbl : List (FregeFormula n × Nat)),
      (∀ φ ∈ hyps₁, ∃ idx, (φ, idx) ∈ tbl) ∧
      (∀ p ∈ tbl, b'.HasLine p.2 (liftFormula K p.1)) ∧
      b'.lines.length ≤ b.lines.length + hyps₁.length * B ∧
      ∀ i ψ, b.HasLine i ψ → b'.HasLine i ψ := by
  induction hyps₁ generalizing b with
  | nil =>
      exact ⟨b, [], fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h), Nat.le_add_right _ _, fun _ _ hi => hi⟩
  | cons φ rest ih =>
      obtain ⟨b1, idx1, hline1, hlen1, hmono1⟩ := efBuilderAppendEF0 b (πs φ List.mem_cons_self)
      obtain ⟨b2, tbl2, hmem2, htbl2, hlen2, hmono2⟩ :=
        ih (fun ψ hψ => πs ψ (List.mem_cons_of_mem _ hψ)) b1
      refine ⟨b2, (φ, idx1) :: tbl2, ?_, ?_, ?_, fun i ψ hi => hmono2 i ψ (hmono1 i ψ hi)⟩
      · intro ψ hψ
        rcases List.mem_cons.mp hψ with rfl | htail
        · exact ⟨idx1, List.mem_cons_self⟩
        · obtain ⟨idx, hidx⟩ := hmem2 ψ htail; exact ⟨idx, List.mem_cons_of_mem _ hidx⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · exact hmono2 _ _ hline1
        · exact htbl2 p htail
      · simp only [List.length_cons, Nat.succ_mul]; omega

private def replayCutSteps {n K : Nat} {hyps₁ hyps₂ : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + K))} (tbl : List (FregeFormula n × Nat))
    (ss : List (EFStep n K)) (origPrev : List (FregeFormula (n + K)))
    (stepMap : List Nat) (b : EFBuilder hyps₂ extDefs)
    (hmem : ∀ φ ∈ hyps₁, ∃ idx, (φ, idx) ∈ tbl)
    (htbl : ∀ p ∈ tbl, b.HasLine p.2 (liftFormula K p.1))
    (hlen : stepMap.length = origPrev.length)
    (hspec : ∀ k < origPrev.length, b.HasLine (stepMap.getD k 0) (origPrev.getD k .falsum))
    (hv : efStepsValid hyps₁ extDefs origPrev ss = true) :
    Σ' (b' : EFBuilder hyps₂ extDefs) (finalMap : List Nat),
      b'.lines.length ≤ b.lines.length + ss.length ∧
      finalMap.length = origPrev.length + ss.length ∧
      ∀ k < (efRun extDefs origPrev ss).length,
        b'.HasLine (finalMap.getD k 0) ((efRun extDefs origPrev ss).getD k .falsum) := by
  induction ss generalizing origPrev stepMap b with
  | nil => exact ⟨b, stepMap, Nat.le_refl _, hlen, hspec⟩
  | cons s ss ih =>
      simp only [efStepsValid, Bool.and_eq_true] at hv
      have hstep : Σ' (b1 : EFBuilder hyps₂ extDefs) (idx : Nat),
          b1.HasLine idx (s.formula extDefs origPrev) ∧
          b1.lines.length ≤ b.lines.length + 1 ∧
          ∀ i ψ, b.HasLine i ψ → b1.HasLine i ψ := by
        cases s with
        | hyp φ =>
            have hφ : φ ∈ hyps₁ := of_decide_eq_true hv.1
            match hfind : findHypLine tbl φ with
            | some idx =>
                exact ⟨b, idx, findHypLine_sound tbl φ htbl idx hfind, Nat.le_add_right _ _,
                  fun _ _ hi => hi⟩
            | none =>
                exact False.elim (by
                  obtain ⟨idx, hidx⟩ := findHypLine_mem tbl φ (hmem φ hφ)
                  rw [hfind] at hidx; cases hidx)
        | extFwd i =>
            have hvf : (EFStep.extFwd i).isValid hyps₂ extDefs b.lines = true := hv.1
            exact ⟨b.push (.extFwd i) hvf, b.lines.length, b.hasLine_push_self (.extFwd i) hvf,
              Nat.le_of_eq (b.push_lines_length (.extFwd i) hvf),
              fun _ _ hi => b.hasLine_push_old (.extFwd i) hvf hi⟩
        | extBwd i =>
            have hvb : (EFStep.extBwd i).isValid hyps₂ extDefs b.lines = true := hv.1
            exact ⟨b.push (.extBwd i) hvb, b.lines.length, b.hasLine_push_self (.extBwd i) hvb,
              Nat.le_of_eq (b.push_lines_length (.extBwd i) hvb),
              fun _ _ hi => b.hasLine_push_old (.extBwd i) hvb hi⟩
        | axK α β =>
            exact ⟨b.push (.axK α β) rfl, b.lines.length, b.hasLine_push_self _ rfl,
              Nat.le_of_eq (b.push_lines_length _ rfl), fun _ _ hi => b.hasLine_push_old _ rfl hi⟩
        | axS α β γ =>
            exact ⟨b.push (.axS α β γ) rfl, b.lines.length, b.hasLine_push_self _ rfl,
              Nat.le_of_eq (b.push_lines_length _ rfl), fun _ _ hi => b.hasLine_push_old _ rfl hi⟩
        | axDN α =>
            exact ⟨b.push (.axDN α) rfl, b.lines.length, b.hasLine_push_self _ rfl,
              Nat.le_of_eq (b.push_lines_length _ rfl), fun _ _ hi => b.hasLine_push_old _ rfl hi⟩
        | mp i j =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hi := hspec i hv.1.1.1
            have hj := hspec j hv.1.1.2
            have hvmp : (EFStep.mp (stepMap.getD i 0) (stepMap.getD j 0)).isValid
                hyps₂ extDefs b.lines = true := by
              simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hi.2, hj.2]
              exact ⟨⟨hi.1, hj.1⟩, hv.1.2⟩
            have hself : (b.push (.mp (stepMap.getD i 0) (stepMap.getD j 0)) hvmp).HasLine
                b.lines.length ((EFStep.mp i j).formula extDefs origPrev) := by
              have hs := b.hasLine_push_self (.mp (stepMap.getD i 0) (stepMap.getD j 0)) hvmp
              dsimp only [EFStep.formula] at hs ⊢; rwa [hj.2] at hs
            exact ⟨b.push _ hvmp, b.lines.length, hself, Nat.le_of_eq (b.push_lines_length _ hvmp),
              fun _ _ h0 => b.hasLine_push_old _ hvmp h0⟩
      obtain ⟨b1, idx, hline, hlen1, hmono1⟩ := hstep
      let nextOrig := origPrev ++ [s.formula extDefs origPrev]
      let nextMap := stepMap ++ [idx]
      have hlen' : nextMap.length = nextOrig.length := by simp [nextMap, nextOrig, hlen]
      have hspec' : ∀ k < nextOrig.length, b1.HasLine (nextMap.getD k 0) (nextOrig.getD k .falsum) := by
        intro k hk
        simp only [nextOrig, List.length_append, List.length_singleton] at hk
        by_cases hlt : k < origPrev.length
        · rw [efRun_getD_append_left stepMap [idx] k 0 (hlen ▸ hlt),
            efRun_getD_append_left origPrev _ k .falsum hlt]
          exact hmono1 _ _ (hspec k hlt)
        · have heq : k = origPrev.length := by omega
          subst heq
          have h1 : nextMap.getD origPrev.length 0 = idx := by
            dsimp only [nextMap]; rw [← hlen]
            have hget := efRun_getD_append_right stepMap [idx] 0 0
            simpa only [Nat.add_zero, List.getD_cons_zero] using hget
          have h2 : nextOrig.getD origPrev.length .falsum = s.formula extDefs origPrev := by
            have hget := efRun_getD_append_right origPrev [s.formula extDefs origPrev] 0 .falsum
            simpa only [Nat.add_zero, List.getD_cons_zero] using hget
          rw [h1, h2]; exact hline
      obtain ⟨b', finalMap, hlenR, hmapLen, hrun⟩ :=
        ih nextOrig nextMap b1 (fun p hp => hmono1 _ _ (htbl p hp)) hlen' hspec' hv.2
      have hnextLen : nextOrig.length = origPrev.length + 1 := by
        simp only [nextOrig, List.length_append, List.length_singleton]
      exact ⟨b', finalMap, by rw [List.length_cons]; omega, by rw [List.length_cons]; omega, hrun⟩

/-- Simultaneous linear cut of all hypotheses of `d : EFDeriv hyps₁ goal` using a uniformly bounded
family of `EF0` derivations over `hyps₂`, preserving `d.extCount` with linear size
`≤ hyps₁.length * B + d.size + 3`. -/
def efCut0Uniform {n : Nat} {hyps₁ hyps₂ : List (FregeFormula n)} {goal : FregeFormula n}
    (d : EFDeriv hyps₁ goal) (B : Nat)
    (πs : (φ : FregeFormula n) → φ ∈ hyps₁ → EF0 hyps₂ φ B) :
    Σ' (d' : EFDeriv hyps₂ goal),
      d'.extCount = d.extCount ∧ d'.size ≤ hyps₁.length * B + d.size + 3 := by
  let b0 : EFBuilder hyps₂ d.extDefs := EFBuilder.empty hyps₂ d.extDefs
  let sp := spliceHypsTable B hyps₁ πs b0
  let rp := replayCutSteps sp.2.1 d.steps [] [] sp.1 sp.2.2.1 sp.2.2.2.1 rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) d.valid
  have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  have hrunLen : (efRun d.extDefs [] d.steps).length = d.steps.length := by
    rw [efRun_length, List.length_nil, Nat.zero_add]
  have hlast : rp.1.HasLine (rp.2.1.getD (d.steps.length - 1) 0) (liftFormula d.extCount goal) := by
    have hl := rp.2.2.2.2 (d.steps.length - 1) (by rw [hrunLen]; omega)
    rwa [d.last_eq] at hl
  let cp := copyBuilderLine rp.1 (rp.2.1.getD (d.steps.length - 1) 0) (liftFormula d.extCount goal) hlast
  let d' := cp.1.toDeriv d.extLen d.extValid cp.2.2.2 cp.2.1
  refine ⟨d', rfl, ?_⟩
  have hstepsLen : d'.steps.length = cp.1.lines.length := (cp.1.lines_length).symm
  have hext : d'.extCount = d.extCount := rfl
  have h1 : sp.1.lines.length ≤ b0.lines.length + hyps₁.length * B := sp.2.2.2.2.1
  have h2 : rp.1.lines.length ≤ sp.1.lines.length + d.steps.length := rp.2.2.1
  have h3 : cp.1.lines.length = rp.1.lines.length + 3 := cp.2.2.1
  have hb0 : b0.lines.length = 0 := rfl
  dsimp only [EFDeriv.size]
  omega

/-- Simultaneous linear cut inside `EF0`, preserving `extCount = 0`. -/
def EF0.cutUniform {n : Nat} {hyps₁ hyps₂ : List (FregeFormula n)} {goal : FregeFormula n}
    {Bd B : Nat} (d : EF0 hyps₁ goal Bd)
    (πs : (φ : FregeFormula n) → φ ∈ hyps₁ → EF0 hyps₂ φ B) :
    EF0 hyps₂ goal (hyps₁.length * B + Bd + 3) :=
  let r := efCut0Uniform d.deriv B πs
  ⟨r.1, r.2.1.trans d.ext0, Nat.le_trans r.2.2 (by have := d.size_le; omega)⟩

/-! ### `HasGates` Circuit-Hypothesis Interface -/

/-- `HasGates hyps gs inF inNeg g` asserts that `hyps` contains every gate biconditional
`g i ↔ gateFormula inF inNeg g gs[i]` (`i < gs.length`) and either `inNeg v = (inF v).neg` or
`inNeg v ↔ (inF v).neg ∈ hyps` for every input `v : Fin N`. -/
def HasGates {N M : Nat} (hyps : List (FregeFormula M)) (gs : List (InterpGate N))
    (inF inNeg : Fin N → FregeFormula M) (g : Nat → FregeFormula M) : Prop :=
  (∀ v : Fin N, inNeg v = (inF v).neg ∨ fregeIff (inNeg v) (inF v).neg ∈ hyps) ∧
  (∀ (i : Nat) (hi : i < gs.length),
    fregeIff (g i) (gateFormula inF inNeg g gs[i]) ∈ hyps)

/-- `HasGates` restricts cleanly to any prefix gate list. -/
theorem HasGates.ofPrefix {N M : Nat} {hyps : List (FregeFormula M)}
    {gs₁ gs₂ : List (InterpGate N)} {inF inNeg : Fin N → FregeFormula M}
    {g : Nat → FregeFormula M}
    (hpref : ∃ suf, gs₂ = gs₁ ++ suf) (h : HasGates hyps gs₂ inF inNeg g) :
    HasGates hyps gs₁ inF inNeg g := by
  obtain ⟨suf, rfl⟩ := hpref
  let gs12 := gs₁ ++ suf
  refine ⟨h.1, fun i hi => ?_⟩
  have hi2 : i < gs12.length := by simp [gs12]; omega
  have hget : gs12[i]'hi2 = gs₁[i]'hi := List.getElem_append_left hi
  have hg : fregeIff (g i) (gateFormula inF inNeg g (gs12[i]'hi2)) ∈ hyps := h.2 i hi2
  rwa [hget] at hg

/-- `HasGates` is preserved under hypothesis weakening. -/
theorem HasGates.weaken {N M : Nat} {hyps₁ hyps₂ : List (FregeFormula M)}
    {gs : List (InterpGate N)} {inF inNeg : Fin N → FregeFormula M}
    {g : Nat → FregeFormula M} (hsub : ∀ φ ∈ hyps₁, φ ∈ hyps₂)
    (h : HasGates hyps₁ gs inF inNeg g) : HasGates hyps₂ gs inF inNeg g :=
  ⟨fun v => (h.1 v).elim Or.inl (fun hm => Or.inr (hsub _ hm)),
   fun i hi => hsub _ (h.2 i hi)⟩

/-- `HasGates` holds for `gateEquivHyps gs` with standard base variables and extension wires. -/
theorem HasGates.ofGateEquivHyps {N : Nat} (gs : List (InterpGate N)) :
    HasGates (gateEquivHyps gs) gs
      (fun v => .var (Fin.castAdd gs.length v))
      (fun v => (FregeFormula.var (Fin.castAdd gs.length v)).neg)
      (fun idx => if h : idx < gs.length then .var ⟨N + idx, by omega⟩ else .falsum) := by
  refine ⟨fun _ => Or.inl rfl, fun i hi => ?_⟩
  have hmem : fregeIff (.var ⟨N + i, by omega⟩) (gateToFrege gs.length gs[i]) ∈ gateEquivHyps gs :=
    List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
  have hgf := gateFormula_gateToFrege (N := N) (m := gs.length) gs[i]
  simpa only [hi, ↓reduceDIte, hgf] using hmem

/-- `mkNot` gate biconditional in `EF0` (bound `1`). -/
def HasGates.mkNot_iff {N M : Nat} {hyps : List (FregeFormula M)} {b : CircuitBuilder N}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (w : SemWire b) (h : HasGates hyps (mkNot b w).builder.gates inF inNeg g) :
    EF0 hyps (fregeIff (wireFormula inF inNeg g (mkNot b w).out.wire)
      (wireFormula inF inNeg g w.wire).neg) 1 :=
  EF0.hyp hyps _ (by
    have hlt : b.gates.length < (mkNot b w).builder.gates.length := by
      simp [mkNot, CircuitBuilder.pushGate]
    have hg := h.2 b.gates.length hlt
    have hget : (mkNot b w).builder.gates[b.gates.length]'hlt = .not w.wire := by
      simp [mkNot, CircuitBuilder.pushGate]
    rw [hget] at hg; exact hg)

/-- `mkAnd` gate biconditional in `EF0` (bound `1`). -/
def HasGates.mkAnd_iff {N M : Nat} {hyps : List (FregeFormula M)} {b : CircuitBuilder N}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (l r : SemWire b) (h : HasGates hyps (mkAnd b l r).builder.gates inF inNeg g) :
    EF0 hyps (fregeIff (wireFormula inF inNeg g (mkAnd b l r).out.wire)
      (fregeAnd (wireFormula inF inNeg g l.wire) (wireFormula inF inNeg g r.wire))) 1 :=
  EF0.hyp hyps _ (by
    have hlt : b.gates.length < (mkAnd b l r).builder.gates.length := by
      simp [mkAnd, CircuitBuilder.pushGate]
    have hg := h.2 b.gates.length hlt
    have hget : (mkAnd b l r).builder.gates[b.gates.length]'hlt = .and l.wire r.wire := by
      simp [mkAnd, CircuitBuilder.pushGate]
    rw [hget] at hg; exact hg)

/-- `mkOr` gate biconditional in `EF0` (bound `1`). -/
def HasGates.mkOr_iff {N M : Nat} {hyps : List (FregeFormula M)} {b : CircuitBuilder N}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (l r : SemWire b) (h : HasGates hyps (mkOr b l r).builder.gates inF inNeg g) :
    EF0 hyps (fregeIff (wireFormula inF inNeg g (mkOr b l r).out.wire)
      (fregeOr (wireFormula inF inNeg g l.wire) (wireFormula inF inNeg g r.wire))) 1 :=
  EF0.hyp hyps _ (by
    have hlt : b.gates.length < (mkOr b l r).builder.gates.length := by
      simp [mkOr, CircuitBuilder.pushGate]
    have hg := h.2 b.gates.length hlt
    have hget : (mkOr b l r).builder.gates[b.gates.length]'hlt = .or l.wire r.wire := by
      simp [mkOr, CircuitBuilder.pushGate]
    rw [hget] at hg; exact hg)

/-- Propositional 1-bit multiplexer formula `(c ∧ t) ∨ (¬c ∧ e)`. -/
def muxF {M : Nat} (c t e : FregeFormula M) : FregeFormula M :=
  fregeOr (fregeAnd c t) (fregeAnd c.neg e)

/-- `mkMux` biconditional in `EF0` (`bound = 50 * coreC`). -/
def HasGates.mkMux_iff {N M : Nat} {hyps : List (FregeFormula M)} {b : CircuitBuilder N}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (c t e : SemWire b) (h : HasGates hyps (mkMux b c t e).builder.gates inF inNeg g) :
    EF0 hyps (fregeIff (wireFormula inF inNeg g (mkMux b c t e).out.wire)
      (muxF (wireFormula inF inNeg g c.wire) (wireFormula inF inNeg g t.wire)
        (wireFormula inF inNeg g e.wire))) (50 * coreC) :=
  let s1 := mkNot b c
  let s2 := mkAnd s1.builder (c.lift s1.pref) (t.lift s1.pref)
  let s3 := mkAnd s2.builder (s1.out.lift s2.pref) (e.lift (pref_trans s1.pref s2.pref))
  let s4 := mkOr s3.builder (s2.out.lift s3.pref) s3.out
  have h3 : HasGates hyps s3.builder.gates inF inNeg g := h.ofPrefix s4.pref
  have h2 : HasGates hyps s2.builder.gates inF inNeg g := h3.ofPrefix s3.pref
  have h1 : HasGates hyps s1.builder.gates inF inNeg g := h2.ofPrefix s2.pref
  let d1 := h1.mkNot_iff c
  let d2 := h2.mkAnd_iff (c.lift s1.pref) (t.lift s1.pref)
  let d3 := h3.mkAnd_iff (s1.out.lift s2.pref) (e.lift (pref_trans s1.pref s2.pref))
  let d4 := h.mkOr_iff (s2.out.lift s3.pref) s3.out
  let dr := EF0.iffRefl hyps (wireFormula inF inNeg g e.wire)
  let d3' := EF0.iffTrans d3 (EF0.iffAnd d1 dr)
  let dAll := EF0.iffTrans d4 (EF0.iffOr d2 d3')
  (dAll.retype _ rfl).le (by dsimp only [coreC]; omega)

/-- `mkIff` biconditional in `EF0` (`bound = 100 * coreC`). -/
def HasGates.mkIff_iff {N M : Nat} {hyps : List (FregeFormula M)} {b : CircuitBuilder N}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (l r : SemWire b) (h : HasGates hyps (mkIff b l r).builder.gates inF inNeg g) :
    EF0 hyps (fregeIff (wireFormula inF inNeg g (mkIff b l r).out.wire)
      (fregeIff (wireFormula inF inNeg g l.wire) (wireFormula inF inNeg g r.wire)))
      (100 * coreC) :=
  let s1 := mkNot b r
  let s2 := mkMux s1.builder (l.lift s1.pref) (r.lift s1.pref) s1.out
  have h1 : HasGates hyps s1.builder.gates inF inNeg g := h.ofPrefix s2.pref
  let d1 := h1.mkNot_iff r
  let d2 := h.mkMux_iff (l.lift s1.pref) (r.lift s1.pref) s1.out
  let fl := wireFormula inF inNeg g l.wire
  let fr := wireFormula inF inNeg g r.wire
  let d3 := EF0.iffOr (EF0.iffRefl hyps (fregeAnd fl fr))
    (EF0.iffAnd (EF0.iffRefl hyps fl.neg) d1)
  let d4 := EF0.inst hyps (fregeIff (muxF fl fr fr.neg) (fregeIff fl fr))
    schMuxNotIff (sub2 fl fr) rfl
  let dAll := EF0.iffTrans d2 (EF0.iffTrans d3 d4)
  (dAll.retype _ rfl).le (by dsimp only [coreC]; omega)

/-- Wire-formula translation across `substWire`. -/
theorem wireFormula_substWire {N M K : Nat} (baseLen : Nat)
    (inWires : Fin M → InterpWire N)
    (inF inNeg : Fin N → FregeFormula K) (g : Nat → FregeFormula K) (u : InterpWire M) :
    wireFormula inF inNeg g (substWire baseLen inWires u) =
      wireFormula (fun v => wireFormula inF inNeg g (inWires v))
        (fun v => g (baseLen + v.val)) (fun idx => g (baseLen + M + idx)) u := by
  rcases u with b | ⟨v, s⟩ | idx
  · cases b <;> rfl
  · cases s <;> rfl
  · rfl

/-- Gate-formula translation across `substGate`. -/
theorem gateFormula_substGate {N M K : Nat} (baseLen : Nat)
    (inWires : Fin M → InterpWire N)
    (inF inNeg : Fin N → FregeFormula K) (g : Nat → FregeFormula K) (gt : InterpGate M) :
    gateFormula inF inNeg g (substGate baseLen inWires gt) =
      gateFormula (fun v => wireFormula inF inNeg g (inWires v))
        (fun v => g (baseLen + v.val)) (fun idx => g (baseLen + M + idx)) gt := by
  cases gt <;> simp [substGate, gateFormula, wireFormula_substWire]

/-- Subcircuit projection of `HasGates` across `mkSub`: embedding `C` via `mkSub` induces
`HasGates` for `C.gates` with exact wire agreement on every output. -/
theorem HasGates.ofMkSub {N M K P : Nat} {hyps : List (FregeFormula P)} {b : CircuitBuilder N}
    {ins : Fin M → SemWire b} {C : MultiCircuit M K} (hC : C.WellFormed)
    {inF inNeg : Fin N → FregeFormula P} {g : Nat → FregeFormula P}
    (h : HasGates hyps (mkSub b ins C hC).builder.gates inF inNeg g) :
    HasGates hyps C.gates
      (fun v => wireFormula inF inNeg g (ins v).wire)
      (fun v => g (b.gates.length + v.val))
      (fun idx => g (b.gates.length + M + idx)) ∧
    ∀ i : Fin K,
      wireFormula inF inNeg g ((mkSub b ins C hC).outs i).wire =
        wireFormula (fun v => wireFormula inF inNeg g (ins v).wire)
          (fun v => g (b.gates.length + v.val))
          (fun idx => g (b.gates.length + M + idx)) (C.outputs.get (i.cast C.outputs_len.symm)) := by
  let inWires : Fin M → InterpWire N := fun v => (ins v).wire
  let negGates := (List.finRange M).map (fun i => InterpGate.not (inWires i))
  let cGates := C.gates.map (substGate b.gates.length inWires)
  let allG := b.gates ++ negGates ++ cGates
  refine ⟨⟨fun v => Or.inr ?_, fun i hi => ?_⟩, fun i => ?_⟩
  · have hlt : b.gates.length + v.val < allG.length := by
      simp [allG, negGates, cGates]; omega
    have hg : fregeIff (g (b.gates.length + v.val))
        (gateFormula inF inNeg g allG[b.gates.length + v.val]) ∈ hyps :=
      h.2 (b.gates.length + v.val) hlt
    have hget : allG[b.gates.length + v.val]'hlt = .not (inWires v) := by
      dsimp only [allG]
      rw [List.getElem_append_left (by simp [negGates]),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp [negGates]
    rw [hget] at hg; exact hg
  · have hlt : b.gates.length + M + i < allG.length := by
      simp [allG, negGates, cGates]; omega
    have hg : fregeIff (g (b.gates.length + M + i))
        (gateFormula inF inNeg g allG[b.gates.length + M + i]) ∈ hyps :=
      h.2 (b.gates.length + M + i) hlt
    have hbn : (b.gates ++ negGates).length = b.gates.length + M := by simp [negGates]
    have hget : allG[b.gates.length + M + i]'hlt =
        substGate b.gates.length inWires C.gates[i] := by
      dsimp only [allG]
      rw [List.getElem_append_right (by rw [hbn]; omega)]
      simp [cGates, hbn]
    rw [hget, gateFormula_substGate] at hg; exact hg
  · dsimp only [mkSub, substMultiCircuit]
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    exact wireFormula_substWire b.gates.length inWires inF inNeg g _

/-! ### Linear Shared-Line DAG Congruence (`ef_circuit_congr`) -/

private def schIffAnd :
    EF0 ([] : List (FregeFormula 4))
      ((fregeIff (.var 0) (.var 1)).imp ((fregeIff (.var 2) (.var 3)).imp
        (fregeIff (fregeAnd (.var 0) (.var 2)) (fregeAnd (.var 1) (.var 3)))))
      (20 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)).le (by decide)

private def schIffOr :
    EF0 ([] : List (FregeFormula 4))
      ((fregeIff (.var 0) (.var 1)).imp ((fregeIff (.var 2) (.var 3)).imp
        (fregeIff (fregeOr (.var 0) (.var 2)) (fregeOr (.var 1) (.var 3)))))
      (20 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)).le (by decide)

attribute [irreducible] schIffAnd schIffOr

private def efBuilderMP0 {M : Nat} {hyps : List (FregeFormula M)}
    (b : EFBuilder hyps ([] : List (FregeFormula (M + 0))))
    (i j : Nat) {φ ψ : FregeFormula M}
    (hi : b.HasLine i φ) (hj : b.HasLine j (φ.imp ψ)) :
    Σ' (b' : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (idx : Nat),
      b'.HasLine idx ψ ∧
      b'.lines.length ≤ b.lines.length + 1 ∧
      ∀ k χ, b.HasLine k χ → b'.HasLine k χ := by
  have hv : (EFStep.mp i j).isValid hyps ([] : List (FregeFormula (M + 0))) b.lines = true := by
    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hi.2, hj.2]
    exact ⟨⟨hi.1, hj.1⟩, trivial⟩
  have hself : (b.push (.mp i j) hv).HasLine b.lines.length ψ := by
    have hs := b.hasLine_push_self (.mp i j) hv
    dsimp only [EFStep.formula] at hs; rwa [hj.2] at hs
  exact ⟨b.push (.mp i j) hv, b.lines.length, hself, Nat.le_of_eq (b.push_lines_length _ hv),
    fun _ _ hk => b.hasLine_push_old _ hv hk⟩

private def efBuilderAppend0 {M : Nat} {hyps : List (FregeFormula M)} {φ : FregeFormula M} {B : Nat}
    (b : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (d : EF0 hyps φ B) :
    Σ' (b' : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (idx : Nat),
      b'.HasLine idx φ ∧
      b'.lines.length ≤ b.lines.length + B ∧
      ∀ k χ, b.HasLine k χ → b'.HasLine k χ := by
  obtain ⟨b', idx, hl, hlen, hmono⟩ := efBuilderAppendEF0 b d
  rw [liftFormula_zero] at hl
  exact ⟨b', idx, hl, hlen, hmono⟩

private def efBuilderCongrSymm {M : Nat} {hyps : List (FregeFormula M)}
    (b : EFBuilder hyps ([] : List (FregeFormula (M + 0))))
    (i : Nat) {a c : FregeFormula M} (hi : b.HasLine i (fregeIff a c)) :
    Σ' (b' : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (idx : Nat),
      b'.HasLine idx (fregeIff c a) ∧
      b'.lines.length ≤ b.lines.length + (coreC + 1) ∧
      ∀ k χ, b.HasLine k χ → b'.HasLine k χ := by
  obtain ⟨b1, is, hs, hlen1, hmono1⟩ := efBuilderAppend0 b
    (EF0.inst hyps ((fregeIff a c).imp (fregeIff c a)) schIffSymm (sub2 a c) rfl)
  obtain ⟨b2, idx, hl, hlen2, hmono2⟩ := efBuilderMP0 b1 i is (hmono1 _ _ hi) hs
  exact ⟨b2, idx, hl, by omega, fun k χ hk => hmono2 k χ (hmono1 k χ hk)⟩

private def efBuilderCongrTrans {M : Nat} {hyps : List (FregeFormula M)}
    (b : EFBuilder hyps ([] : List (FregeFormula (M + 0))))
    (i j : Nat) {a c d : FregeFormula M}
    (hi : b.HasLine i (fregeIff a c)) (hj : b.HasLine j (fregeIff c d)) :
    Σ' (b' : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (idx : Nat),
      b'.HasLine idx (fregeIff a d) ∧
      b'.lines.length ≤ b.lines.length + (coreC + 2) ∧
      ∀ k χ, b.HasLine k χ → b'.HasLine k χ := by
  obtain ⟨b1, is, hs, hlen1, hmono1⟩ := efBuilderAppend0 b
    (EF0.inst hyps ((fregeIff a c).imp ((fregeIff c d).imp (fregeIff a d)))
      schIffTrans (sub3 a c d) rfl)
  obtain ⟨b2, i1, h1, hlen2, hmono2⟩ := efBuilderMP0 b1 i is (hmono1 _ _ hi) hs
  obtain ⟨b3, idx, hl, hlen3, hmono3⟩ :=
    efBuilderMP0 b2 j i1 (hmono2 _ _ (hmono1 _ _ hj)) h1
  exact ⟨b3, idx, hl, by omega, fun k χ hk => hmono3 k χ (hmono2 k χ (hmono1 k χ hk))⟩

private def efBuilderCongrNot {M : Nat} {hyps : List (FregeFormula M)}
    (b : EFBuilder hyps ([] : List (FregeFormula (M + 0))))
    (i : Nat) {a c : FregeFormula M} (hi : b.HasLine i (fregeIff a c)) :
    Σ' (b' : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (idx : Nat),
      b'.HasLine idx (fregeIff a.neg c.neg) ∧
      b'.lines.length ≤ b.lines.length + (coreC + 1) ∧
      ∀ k χ, b.HasLine k χ → b'.HasLine k χ := by
  obtain ⟨b1, is, hs, hlen1, hmono1⟩ := efBuilderAppend0 b
    (EF0.inst hyps ((fregeIff a c).imp (fregeIff a.neg c.neg)) schIffNot (sub2 a c) rfl)
  obtain ⟨b2, idx, hl, hlen2, hmono2⟩ := efBuilderMP0 b1 i is (hmono1 _ _ hi) hs
  exact ⟨b2, idx, hl, by omega, fun k χ hk => hmono2 k χ (hmono1 k χ hk)⟩

private def efBuilderCongrBin {M : Nat} {hyps : List (FregeFormula M)}
    (op : FregeFormula M → FregeFormula M → FregeFormula M)
    (b : EFBuilder hyps ([] : List (FregeFormula (M + 0))))
    (i j : Nat) {a₁ a₂ c₁ c₂ : FregeFormula M}
    (dsch : EF0 hyps ((fregeIff a₁ a₂).imp ((fregeIff c₁ c₂).imp (fregeIff (op a₁ c₁) (op a₂ c₂))))
      (20 * coreC))
    (hi : b.HasLine i (fregeIff a₁ a₂)) (hj : b.HasLine j (fregeIff c₁ c₂)) :
    Σ' (b' : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (idx : Nat),
      b'.HasLine idx (fregeIff (op a₁ c₁) (op a₂ c₂)) ∧
      b'.lines.length ≤ b.lines.length + (20 * coreC + 2) ∧
      ∀ k χ, b.HasLine k χ → b'.HasLine k χ := by
  obtain ⟨b1, is, hs, hlen1, hmono1⟩ := efBuilderAppend0 b dsch
  obtain ⟨b2, i1, h1, hlen2, hmono2⟩ := efBuilderMP0 b1 i is (hmono1 _ _ hi) hs
  obtain ⟨b3, idx, hl, hlen3, hmono3⟩ :=
    efBuilderMP0 b2 j i1 (hmono2 _ _ (hmono1 _ _ hj)) h1
  exact ⟨b3, idx, hl, by omega, fun k χ hk => hmono3 k χ (hmono2 k χ (hmono1 k χ hk))⟩

/-- Derive `inNeg v ↔ (inF v).neg` in `EF0` from `HasGates`. -/
def HasGates.inNeg_iff {N M : Nat} {hyps : List (FregeFormula M)} {gs : List (InterpGate N)}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (h : HasGates hyps gs inF inNeg g) (v : Fin N) :
    EF0 hyps (fregeIff (inNeg v) (inF v).neg) coreC :=
  if heq : inNeg v = (inF v).neg then
    (EF0.iffRefl hyps (inF v).neg).retype (fregeIff (inNeg v) (inF v).neg) (by rw [heq])
  else
    (EF0.hyp hyps (fregeIff (inNeg v) (inF v).neg) ((h.1 v).resolve_left heq)).le
      (by dsimp only [coreC]; omega)

private def efBuilderWireCongr {N M : Nat} {hyps : List (FregeFormula M)}
    (inF₁ inNeg₁ inF₂ inNeg₂ : Fin N → FregeFormula M) (g₁ g₂ : Nat → FregeFormula M)
    (posL negL : Fin N → Nat) (gateL : List Nat) (bound : Nat)
    (b : EFBuilder hyps ([] : List (FregeFormula (M + 0))))
    (hPos : ∀ v : Fin N, b.HasLine (posL v) (fregeIff (inF₁ v) (inF₂ v)))
    (hNeg : ∀ v : Fin N, b.HasLine (negL v) (fregeIff (inNeg₁ v) (inNeg₂ v)))
    (hGates : ∀ idx < bound, b.HasLine (gateL.getD idx 0) (fregeIff (g₁ idx) (g₂ idx)))
    (w : InterpWire N) (hw : w.valid bound = true) :
    Σ' (b' : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (idx : Nat),
      b'.HasLine idx (fregeIff (wireFormula inF₁ inNeg₁ g₁ w) (wireFormula inF₂ inNeg₂ g₂ w)) ∧
      b'.lines.length ≤ b.lines.length + coreC ∧
      ∀ k χ, b.HasLine k χ → b'.HasLine k χ := by
  rcases w with bit | ⟨v, s⟩ | idx
  · cases bit with
    | false => exact efBuilderAppend0 b (EF0.iffRefl hyps .falsum)
    | true => exact efBuilderAppend0 b (EF0.iffRefl hyps fregeTop)
  · cases s with
    | true => exact ⟨b, posL v, hPos v, Nat.le_add_right _ _, fun _ _ hk => hk⟩
    | false => exact ⟨b, negL v, hNeg v, Nat.le_add_right _ _, fun _ _ hk => hk⟩
  · have hlt : idx < bound := of_decide_eq_true hw
    exact ⟨b, gateL.getD idx 0, hGates idx hlt, Nat.le_add_right _ _, fun _ _ hk => hk⟩

private def efBuilderGateStep {N M : Nat} {hyps : List (FregeFormula M)}
    (gs : List (InterpGate N))
    (inF₁ inNeg₁ inF₂ inNeg₂ : Fin N → FregeFormula M) (g₁ g₂ : Nat → FregeFormula M)
    (h1 : HasGates hyps gs inF₁ inNeg₁ g₁) (h2 : HasGates hyps gs inF₂ inNeg₂ g₂)
    (posL negL : Fin N → Nat) (gateL : List Nat) (k : Nat) (hk : k < gs.length)
    (hgt : gs[k].valid k = true)
    (b : EFBuilder hyps ([] : List (FregeFormula (M + 0))))
    (hPos : ∀ v : Fin N, b.HasLine (posL v) (fregeIff (inF₁ v) (inF₂ v)))
    (hNeg : ∀ v : Fin N, b.HasLine (negL v) (fregeIff (inNeg₁ v) (inNeg₂ v)))
    (hGates : ∀ idx < k, b.HasLine (gateL.getD idx 0) (fregeIff (g₁ idx) (g₂ idx))) :
    Σ' (b' : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (idx : Nat),
      b'.HasLine idx (fregeIff (g₁ k) (g₂ k)) ∧
      b'.lines.length ≤ b.lines.length + 28 * coreC ∧
      ∀ i χ, b.HasLine i χ → b'.HasLine i χ := by
  have hop : Σ' (b1 : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (iop : Nat),
      b1.HasLine iop (fregeIff (gateFormula inF₁ inNeg₁ g₁ gs[k])
        (gateFormula inF₂ inNeg₂ g₂ gs[k])) ∧
      b1.lines.length ≤ b.lines.length + 23 * coreC ∧
      ∀ i χ, b.HasLine i χ → b1.HasLine i χ := by
    cases hgk : gs[k] with
    | not w =>
        have hw : w.valid k = true := by simpa [hgk, InterpGate.valid] using hgt
        obtain ⟨b1, iw, hwl, hl1, hm1⟩ :=
          efBuilderWireCongr inF₁ inNeg₁ inF₂ inNeg₂ g₁ g₂ posL negL gateL k b hPos hNeg hGates w hw
        obtain ⟨b2, iop, hopl, hl2, hm2⟩ := efBuilderCongrNot b1 iw hwl
        exact ⟨b2, iop, hopl, by dsimp only [coreC] at *; omega, fun i χ hi => hm2 i χ (hm1 i χ hi)⟩
    | and l r =>
        have hlr : l.valid k = true ∧ r.valid k = true := by
          simpa [hgk, InterpGate.valid, Bool.and_eq_true] using hgt
        obtain ⟨b1, il, hll, hl1, hm1⟩ :=
          efBuilderWireCongr inF₁ inNeg₁ inF₂ inNeg₂ g₁ g₂ posL negL gateL k b hPos hNeg hGates l hlr.1
        obtain ⟨b2, ir, hrl, hl2, hm2⟩ :=
          efBuilderWireCongr inF₁ inNeg₁ inF₂ inNeg₂ g₁ g₂ posL negL gateL k b1
            (fun v => hm1 _ _ (hPos v)) (fun v => hm1 _ _ (hNeg v))
            (fun idx hidx => hm1 _ _ (hGates idx hidx)) r hlr.2
        let fl1 := wireFormula inF₁ inNeg₁ g₁ l
        let fl2 := wireFormula inF₂ inNeg₂ g₂ l
        let fr1 := wireFormula inF₁ inNeg₁ g₁ r
        let fr2 := wireFormula inF₂ inNeg₂ g₂ r
        let dsch := EF0.inst hyps
          ((fregeIff fl1 fl2).imp ((fregeIff fr1 fr2).imp (fregeIff (fregeAnd fl1 fr1) (fregeAnd fl2 fr2))))
          schIffAnd (sub4 fl1 fl2 fr1 fr2) rfl
        obtain ⟨b3, iop, hopl, hl3, hm3⟩ :=
          efBuilderCongrBin fregeAnd b2 il ir dsch (hm2 _ _ hll) hrl
        exact ⟨b3, iop, hopl, by dsimp only [coreC] at *; omega,
          fun i χ hi => hm3 i χ (hm2 i χ (hm1 i χ hi))⟩
    | or l r =>
        have hlr : l.valid k = true ∧ r.valid k = true := by
          simpa [hgk, InterpGate.valid, Bool.and_eq_true] using hgt
        obtain ⟨b1, il, hll, hl1, hm1⟩ :=
          efBuilderWireCongr inF₁ inNeg₁ inF₂ inNeg₂ g₁ g₂ posL negL gateL k b hPos hNeg hGates l hlr.1
        obtain ⟨b2, ir, hrl, hl2, hm2⟩ :=
          efBuilderWireCongr inF₁ inNeg₁ inF₂ inNeg₂ g₁ g₂ posL negL gateL k b1
            (fun v => hm1 _ _ (hPos v)) (fun v => hm1 _ _ (hNeg v))
            (fun idx hidx => hm1 _ _ (hGates idx hidx)) r hlr.2
        let fl1 := wireFormula inF₁ inNeg₁ g₁ l
        let fl2 := wireFormula inF₂ inNeg₂ g₂ l
        let fr1 := wireFormula inF₁ inNeg₁ g₁ r
        let fr2 := wireFormula inF₂ inNeg₂ g₂ r
        let dsch := EF0.inst hyps
          ((fregeIff fl1 fl2).imp ((fregeIff fr1 fr2).imp (fregeIff (fregeOr fl1 fr1) (fregeOr fl2 fr2))))
          schIffOr (sub4 fl1 fl2 fr1 fr2) rfl
        obtain ⟨b3, iop, hopl, hl3, hm3⟩ :=
          efBuilderCongrBin fregeOr b2 il ir dsch (hm2 _ _ hll) hrl
        exact ⟨b3, iop, hopl, by dsimp only [coreC] at *; omega,
          fun i χ hi => hm3 i χ (hm2 i χ (hm1 i χ hi))⟩
  obtain ⟨b1, iop, hopl, hl1, hm1⟩ := hop
  have hv1 : (EFStep.hyp (fregeIff (g₁ k) (gateFormula inF₁ inNeg₁ g₁ gs[k]))).isValid
      hyps ([] : List (FregeFormula (M + 0))) b1.lines = true := decide_eq_true (h1.2 k hk)
  let b2 := b1.push (.hyp (fregeIff (g₁ k) (gateFormula inF₁ inNeg₁ g₁ gs[k]))) hv1
  have hL1 : b2.HasLine b1.lines.length (fregeIff (g₁ k) (gateFormula inF₁ inNeg₁ g₁ gs[k])) := by
    have hs := b1.hasLine_push_self _ hv1; simpa only [EFStep.formula, liftFormula_zero] using hs
  have hv2 : (EFStep.hyp (fregeIff (g₂ k) (gateFormula inF₂ inNeg₂ g₂ gs[k]))).isValid
      hyps ([] : List (FregeFormula (M + 0))) b2.lines = true := decide_eq_true (h2.2 k hk)
  let b3 := b2.push (.hyp (fregeIff (g₂ k) (gateFormula inF₂ inNeg₂ g₂ gs[k]))) hv2
  have hL2 : b3.HasLine b2.lines.length (fregeIff (g₂ k) (gateFormula inF₂ inNeg₂ g₂ gs[k])) := by
    have hs := b2.hasLine_push_self _ hv2; simpa only [EFStep.formula, liftFormula_zero] using hs
  have hm23 : ∀ i χ, b1.HasLine i χ → b3.HasLine i χ :=
    fun i χ hi => b2.hasLine_push_old _ hv2 (b1.hasLine_push_old _ hv1 hi)
  obtain ⟨b4, isym, hsym, hl4, hm4⟩ := efBuilderCongrSymm b3 b2.lines.length hL2
  obtain ⟨b5, imid, hmid, hl5, hm5⟩ :=
    efBuilderCongrTrans b4 b1.lines.length iop
      (hm4 _ _ (b2.hasLine_push_old _ hv2 hL1)) (hm4 _ _ (hm23 _ _ hopl))
  obtain ⟨b6, ifin, hfin, hl6, hm6⟩ :=
    efBuilderCongrTrans b5 imid isym hmid (hm5 _ _ hsym)
  have hlen2 : b2.lines.length = b1.lines.length + 1 := b1.push_lines_length _ hv1
  have hlen3 : b3.lines.length = b2.lines.length + 1 := b2.push_lines_length _ hv2
  exact ⟨b6, ifin, hfin, by dsimp only [coreC] at *; omega,
    fun i χ hi => hm6 i χ (hm5 i χ (hm4 i χ (hm23 i χ (hm1 i χ hi))))⟩

private def efBuilderInitInputs {N M : Nat} {hyps : List (FregeFormula M)}
    (inF₁ inNeg₁ inF₂ inNeg₂ : Fin N → FregeFormula M)
    {Bin : Nat}
    (hIn : ∀ v : Fin N, EF0 hyps (fregeIff (inF₁ v) (inF₂ v)) Bin)
    (hNegIn : ∀ v : Fin N, EF0 hyps (fregeIff (inNeg₁ v) (inNeg₂ v)) (Bin + 7 * coreC)) :
    ∀ (k : Nat) (hk : k ≤ N),
      Σ' (b : EFBuilder hyps ([] : List (FregeFormula (M + 0))))
        (posL negL : Fin k → Nat),
        (∀ v : Fin k, b.HasLine (posL v)
          (fregeIff (inF₁ ⟨v.val, by have := v.isLt; omega⟩) (inF₂ ⟨v.val, by have := v.isLt; omega⟩))) ∧
        (∀ v : Fin k, b.HasLine (negL v)
          (fregeIff (inNeg₁ ⟨v.val, by have := v.isLt; omega⟩) (inNeg₂ ⟨v.val, by have := v.isLt; omega⟩))) ∧
        b.lines.length ≤ k * (2 * Bin + 7 * coreC) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨EFBuilder.empty hyps [], Fin.elim0, Fin.elim0,
        fun v => v.elim0, fun v => v.elim0, Nat.zero_le _⟩
  | succ k ih =>
      intro hk
      obtain ⟨b, posL, negL, hP, hN, hlen⟩ := ih (by omega)
      let vk : Fin N := ⟨k, by omega⟩
      obtain ⟨b1, ip, hpl, hl1, hm1⟩ := efBuilderAppend0 b (hIn vk)
      obtain ⟨b2, ineg, hnl, hl2, hm2⟩ := efBuilderAppend0 b1 (hNegIn vk)
      refine ⟨b2, Fin.snoc posL ip, Fin.snoc negL ineg, ?_, ?_, ?_⟩
      · intro v
        refine Fin.lastCases ?_ (fun j => ?_) v
        · simpa only [Fin.snoc_last, Fin.val_last] using hm2 _ _ hpl
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hm2 _ _ (hm1 _ _ (hP j))
      · intro v
        refine Fin.lastCases ?_ (fun j => ?_) v
        · simpa only [Fin.snoc_last, Fin.val_last] using hnl
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hm2 _ _ (hm1 _ _ (hN j))
      · rw [Nat.succ_mul]; omega

/-- **Linear Shared-Line DAG Congruence (`ef_circuit_congr`):**
Given two `HasGates` instantiations of the same well-formed `MultiCircuit N K` whose inputs are
provably equivalent in `EF0` with bound `Bin`, derives `out₁[i] ↔ out₂[i]` in `EF0` with size
strictly linear in `N * (Bin + coreC) + C.gates.length * coreC`. -/
def ef_circuit_congr {N K M : Nat} {hyps : List (FregeFormula M)}
    (C : MultiCircuit N K) (hC : C.WellFormed)
    {inF₁ inNeg₁ inF₂ inNeg₂ : Fin N → FregeFormula M}
    {g₁ g₂ : Nat → FregeFormula M}
    (h1 : HasGates hyps C.gates inF₁ inNeg₁ g₁)
    (h2 : HasGates hyps C.gates inF₂ inNeg₂ g₂)
    {Bin : Nat} (hIn : ∀ v : Fin N, EF0 hyps (fregeIff (inF₁ v) (inF₂ v)) Bin)
    (i : Fin K) :
    EF0 hyps
      (fregeIff
        (wireFormula inF₁ inNeg₁ g₁ (C.outputs.get (i.cast C.outputs_len.symm)))
        (wireFormula inF₂ inNeg₂ g₂ (C.outputs.get (i.cast C.outputs_len.symm))))
      (N * (2 * Bin + 7 * coreC) + C.gates.length * (28 * coreC) + 6 * coreC + 10) := by
  have hNegIn : ∀ v : Fin N, EF0 hyps (fregeIff (inNeg₁ v) (inNeg₂ v)) (Bin + 7 * coreC) := fun v =>
    let d1 := h1.inNeg_iff v
    let d2 := EF0.iffNot (hIn v)
    let d3 := EF0.iffSymm (h2.inNeg_iff v)
    (EF0.iffTrans d1 (EF0.iffTrans d2 d3)).le (by dsimp only [coreC]; omega)
  let outW := C.outputs.get (i.cast C.outputs_len.symm)
  have houtW : outW.valid C.gates.length = true := hC.1 outW (List.getElem_mem _)
  obtain ⟨b0, posL, negL, hP0, hN0, hlen0⟩ := efBuilderInitInputs inF₁ inNeg₁ inF₂ inNeg₂ hIn hNegIn N (Nat.le_refl N)
  have hloop : ∀ (k : Nat), k ≤ C.gates.length →
      Σ' (b : EFBuilder hyps ([] : List (FregeFormula (M + 0)))) (gateL : List Nat),
        gateL.length = k ∧
        (∀ v : Fin N, b.HasLine (posL v) (fregeIff (inF₁ v) (inF₂ v))) ∧
        (∀ v : Fin N, b.HasLine (negL v) (fregeIff (inNeg₁ v) (inNeg₂ v))) ∧
        (∀ idx < k, b.HasLine (gateL.getD idx 0) (fregeIff (g₁ idx) (g₂ idx))) ∧
        b.lines.length ≤ b0.lines.length + k * (28 * coreC) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨b0, [], rfl, fun v => hP0 v, fun v => hN0 v,
          fun _ h => False.elim (Nat.not_lt_zero _ h), Nat.le_refl _⟩
    | succ k ih =>
        intro hk
        obtain ⟨b, gateL, hgl, hP, hN, hG, hlen⟩ := ih (by omega)
        obtain ⟨b', idx, hl, hlStep, hmono⟩ :=
          efBuilderGateStep C.gates inF₁ inNeg₁ inF₂ inNeg₂ g₁ g₂ h1 h2 posL negL gateL k
            (by omega) (hC.2 k (by omega)) b hP hN hG
        refine ⟨b', gateL ++ [idx], by simp [hgl],
          fun v => hmono _ _ (hP v), fun v => hmono _ _ (hN v), ?_, ?_⟩
        · intro j hj
          by_cases hjk : j < k
          · rw [efRun_getD_append_left gateL [idx] j 0 (hgl ▸ hjk)]
            exact hmono _ _ (hG j hjk)
          · have heq : j = k := by omega
            subst heq
            have hget : (gateL ++ [idx]).getD j 0 = idx := by
              rw [← hgl]
              simpa only [Nat.add_zero, List.getD_cons_zero] using efRun_getD_append_right gateL [idx] 0 0
            rw [hget]; exact hl
        · have hmul : (k + 1) * (28 * coreC) = k * (28 * coreC) + 28 * coreC := Nat.succ_mul k _
          omega
  obtain ⟨bF, gateL, _, hPF, hNF, hGF, hlenF⟩ := hloop C.gates.length (Nat.le_refl _)
  obtain ⟨bW, iw, hwl, hlW, _⟩ :=
    efBuilderWireCongr inF₁ inNeg₁ inF₂ inNeg₂ g₁ g₂ posL negL gateL C.gates.length bF hPF hNF hGF
      outW houtW
  obtain ⟨bFin, hlast, hlenFin, hneFin⟩ :=
    copyBuilderLine bW iw (fregeIff (wireFormula inF₁ inNeg₁ g₁ outW) (wireFormula inF₂ inNeg₂ g₂ outW)) hwl
  have hlastLift : bFin.HasLine (bFin.lines.length - 1)
      (liftFormula 0 (fregeIff (wireFormula inF₁ inNeg₁ g₁ outW) (wireFormula inF₂ inNeg₂ g₂ outW))) := by
    rwa [liftFormula_zero]
  let d := bFin.toDeriv rfl rfl hneFin hlastLift
  refine ⟨d, rfl, ?_⟩
  have hstepsLen : d.steps.length = bFin.lines.length := bFin.lines_length.symm
  dsimp only [EFDeriv.size]
  have h0 : d.extCount = 0 := rfl
  omega

/-! ## Section 3: Closed-Form Formulas & Primitive Circuits with `HasGates` `EF0` Specs -/

/-- Padded formula lookup on a `w`-bit formula vector `u`, returning `.falsum` beyond `w`. -/
def vecPadF {M w : Nat} (u : Fin w → FregeFormula M) (j : Nat) : FregeFormula M :=
  if h : j < w then u ⟨j, h⟩ else .falsum

/-- Closed-form `k`-bit disjunction formula matching `nzCircuit`. -/
def vecDisjF {M w : Nat} (u : Fin w → FregeFormula M) : Nat → FregeFormula M
  | 0 => .falsum
  | k + 1 => fregeOr (vecPadF u k) (vecDisjF u k)

/-- Closed-form `k`-bit equality formula matching `vecEqCircuit`. -/
def vecEqF {M w₁ w₂ : Nat} (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) :
    Nat → FregeFormula M
  | 0 => fregeTop
  | k + 1 => fregeAnd (fregeIff (vecPadF u k) (vecPadF v k)) (vecEqF u v k)

/-- Closed-form `k`-bit `≤` formula matching `vecLeCircuit`. -/
def vecLeF {M w₁ w₂ : Nat} (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) :
    Nat → FregeFormula M
  | 0 => fregeTop
  | k + 1 =>
      fregeOr (fregeAnd (vecPadF u k).neg (vecPadF v k))
        (fregeAnd (fregeIff (vecPadF u k) (vecPadF v k)) (vecLeF u v k))

/-- Closed-form suffix-OR formula matching `bitLenOneHotCircuit`. -/
def sufDisjF {M w : Nat} (u : Fin w → FregeFormula M) : Nat → FregeFormula M
  | 0 => .falsum
  | d + 1 => fregeOr (vecPadF u (w - (d + 1))) (sufDisjF u d)

/-- Closed-form one-hot bit-length formula matching `bitLenOneHotCircuit`. -/
def oneHotF {M w : Nat} (u : Fin w → FregeFormula M) : Nat → FregeFormula M
  | 0 => (sufDisjF u w).neg
  | m + 1 => fregeAnd (vecPadF u m) (sufDisjF u (w - (m + 1))).neg

/-- Closed-form `smash` bit `j` formula matching `smashCircuit`. -/
def smashBitF {M w : Nat} (x y : Fin w → FregeFormula M) : Nat → Nat → FregeFormula M
  | 0, _ => .falsum
  | cnt + 1, j =>
      let p := cnt / (w + 1)
      let q := cnt % (w + 1)
      if p * q = j then
        fregeOr (smashBitF x y cnt j) (fregeAnd (oneHotF x p) (oneHotF y q))
      else smashBitF x y cnt j

/-- Canonical padded natural-number equality formula between two formula bit-vectors `u` and `v`. -/
def vecEqFormula {M w₁ w₂ : Nat} (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M) :
    FregeFormula M :=
  vecEqF u v (max w₁ w₂)

/-- Standalone `MultiCircuit w 1` deciding `decodeBits a ≠ 0` (`≤ w` gates), bundled with its
`HasGates` `EF0` equivalence to `vecDisjF`. -/
def nzCircuit (w : Nat) :
    Σ' (C : MultiCircuit w 1),
      (C.WellFormed ∧ C.gates.length ≤ w ∧
      (∀ a : Assignment w, C.evalAssign a ⟨0, Nat.one_pos⟩ = decide (decodeBits a ≠ 0))) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin w → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        EF0 hyps
          (fregeIff (wireFormula inF inNeg g (C.outputs.get ⟨0, by rw [C.outputs_len]; omega⟩))
            (vecDisjF inF w))
          ((w + 1) * (25 * coreC))) := by
  have hgo : ∀ (k : Nat), k ≤ w →
      Σ' (s : CStep (CircuitBuilder.empty w) k
        (fun a => decide (∃ j : Fin w, j.val < k ∧ a j = true))),
        ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin w → FregeFormula M}
          {g : Nat → FregeFormula M}, HasGates hyps s.builder.gates inF inNeg g →
          EF0 hyps (fregeIff (wireFormula inF inNeg g s.out.wire) (vecDisjF inF k))
            ((k + 1) * (25 * coreC)) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨⟨CircuitBuilder.empty w, ⟨[], by simp⟩, Nat.le_refl _,
          { wire := .const false, valid := rfl,
            sem := fun a => decide (∃ j : Fin w, j.val < 0 ∧ a j = true),
            eval_eq := fun a => by
              symm; exact decide_eq_false (fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h) },
          rfl⟩, fun _ => (EF0.iffRefl _ .falsum).le (by omega)⟩
    | succ k ih =>
        intro hk
        obtain ⟨prev, hefp⟩ := ih (by omega)
        let bit := SemWire.lit prev.builder ⟨k, by omega⟩ true
        let step := mkOr prev.builder bit prev.out
        refine ⟨⟨step.builder, pref_trans prev.pref step.pref,
          by have := prev.len_le; have := step.len_le; omega,
          { wire := step.out.wire, valid := step.out.valid,
            sem := fun a => decide (∃ j : Fin w, j.val < k + 1 ∧ a j = true),
            eval_eq := fun a => by
              rw [step.out.eval_eq a, step.sem_eq, prev.sem_eq]
              dsimp only [bit, SemWire.lit]
              cases hak : a ⟨k, by omega⟩ with
              | true =>
                  simp only [beq_self_eq_true, Bool.true_or]; symm
                  exact decide_eq_true ⟨⟨k, by omega⟩, Nat.lt_succ_self k, hak⟩
              | false =>
                  simp only [Bool.false_eq_true, decide_false, Bool.false_or, beq_true]
                  congr 1; apply propext; constructor
                  · rintro ⟨j, hj, h⟩; exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
                  · rintro ⟨j, hj, h⟩
                    by_cases hjk : j.val = k
                    · have hjeq : j = ⟨k, by omega⟩ := Fin.ext hjk
                      rw [hjeq, hak] at h; cases h
                    · exact ⟨j, by omega, h⟩ },
          rfl⟩, fun {M hyps inF inNeg g} h => ?_⟩
        let dStep := h.mkOr_iff bit prev.out
        let dPrev := hefp (h.ofPrefix step.pref)
        let dBit := EF0.iffRefl hyps (wireFormula inF inNeg g bit.wire)
        let dAll := EF0.iffTrans dStep (EF0.iffOr dBit dPrev)
        refine (dAll.retype _ ?_).le (by dsimp only [coreC]; rw [Nat.succ_mul]; omega)
        dsimp only [vecDisjF, vecPadF, bit, step, SemWire.lit, wireFormula]
        simp only [show k < w by omega, ↓reduceDIte]
  obtain ⟨r, hefr⟩ := hgo w (Nat.le_refl w)
  let mc := toMultiCircuit (K := 1) r.builder (fun _ => r.out)
  have hs := toMultiCircuit_spec (K := 1) r.builder (fun _ => r.out)
  refine ⟨mc, ⟨hs.1, by rw [hs.2.1]; simpa [CircuitBuilder.empty] using r.len_le, fun a => ?_⟩, fun h => ?_⟩
  · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, r.sem_eq]; dsimp only
    congr 1; apply propext; constructor
    · rintro ⟨j, _, haj⟩ h0
      have := (decodeBits_eq_zero_iff a).mp h0 j; rw [haj] at this; cases this
    · intro hne
      by_cases hf : (List.finRange w).any (fun j => a j) = true
      · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hf; exact ⟨j, j.isLt, hj⟩
      · exfalso; apply hne; apply (decodeBits_eq_zero_iff a).mpr; intro j
        cases haj : a j with
        | false => rfl
        | true => exact absurd (List.any_eq_true.mpr ⟨j, List.mem_finRange j, haj⟩) hf
  · exact (hefr h).retype _ (by simp [mc, toMultiCircuit])

/-- Standalone `MultiCircuit (w₁ + w₂) 1` deciding `decodeBits u = decodeBits v`
(`≤ 6 * max w₁ w₂` gates), bundled with its `HasGates` `EF0` equivalence to `vecEqF`. -/
def vecEqCircuit (w₁ w₂ : Nat) :
    Σ' (C : MultiCircuit (w₁ + w₂) 1),
      (C.WellFormed ∧ C.gates.length ≤ 6 * max w₁ w₂ ∧
      (∀ a : Assignment (w₁ + w₂),
        C.evalAssign a ⟨0, Nat.one_pos⟩ =
          decide (decodeBits (fun i : Fin w₁ => a ⟨i.val, by omega⟩) =
            decodeBits (fun i : Fin w₂ => a ⟨w₁ + i.val, by omega⟩)))) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (w₁ + w₂) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        EF0 hyps
          (fregeIff (wireFormula inF inNeg g (C.outputs.get ⟨0, by rw [C.outputs_len]; omega⟩))
            (vecEqF (fun i : Fin w₁ => inF ⟨i.val, by omega⟩)
              (fun i : Fin w₂ => inF ⟨w₁ + i.val, by omega⟩) (max w₁ w₂)))
          ((max w₁ w₂ + 1) * (130 * coreC))) := by
  let uF (a : Assignment (w₁ + w₂)) : Fin w₁ → Bool := fun i => a ⟨i.val, by omega⟩
  let vF (a : Assignment (w₁ + w₂)) : Fin w₂ → Bool := fun i => a ⟨w₁ + i.val, by omega⟩
  have hgo : ∀ k : Nat,
      Σ' (s : CStep (CircuitBuilder.empty (w₁ + w₂)) (6 * k)
        (fun a => decide (∀ j : Nat, j < k → padBool (uF a) j = padBool (vF a) j))),
        ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (w₁ + w₂) → FregeFormula M}
          {g : Nat → FregeFormula M}, HasGates hyps s.builder.gates inF inNeg g →
          EF0 hyps
            (fregeIff (wireFormula inF inNeg g s.out.wire)
              (vecEqF (fun i : Fin w₁ => inF ⟨i.val, by omega⟩)
                (fun i : Fin w₂ => inF ⟨w₁ + i.val, by omega⟩) k))
            ((k + 1) * (130 * coreC)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨⟨CircuitBuilder.empty _, ⟨[], by simp⟩, Nat.le_refl _,
          { wire := .const true, valid := rfl,
            sem := fun a => decide (∀ j : Nat, j < 0 → padBool (uF a) j = padBool (vF a) j),
            eval_eq := fun _ => by
              symm; exact decide_eq_true (fun _ h => False.elim (Nat.not_lt_zero _ h)) },
          rfl⟩, fun _ => (EF0.iffRefl _ fregeTop).le (by omega)⟩
    | succ k ih =>
        obtain ⟨prev, hefp⟩ := ih
        let uw : SemWire prev.builder :=
          if h : k < w₁ then SemWire.lit prev.builder ⟨k, by omega⟩ true
          else SemWire.const prev.builder false
        let vw : SemWire prev.builder :=
          if h : k < w₂ then SemWire.lit prev.builder ⟨w₁ + k, by omega⟩ true
          else SemWire.const prev.builder false
        let s1 := mkIff prev.builder uw vw
        let s2 := mkAnd s1.builder s1.out (prev.out.lift s1.pref)
        refine ⟨⟨s2.builder, pref_trans prev.pref (pref_trans s1.pref s2.pref),
          by have := prev.len_le; have := s1.len_le; have := s2.len_le; omega,
          { wire := s2.out.wire, valid := s2.out.valid,
            sem := fun a => decide (∀ j : Nat, j < k + 1 → padBool (uF a) j = padBool (vF a) j),
            eval_eq := fun a => by
              rw [s2.out.eval_eq a, s2.sem_eq]; dsimp only [SemWire.lift]
              rw [s1.sem_eq, prev.sem_eq]; dsimp only
              have hu : uw.sem a = padBool (uF a) k := by
                dsimp only [uw, padBool, uF]; split_ifs <;> simp [SemWire.lit, SemWire.const]
              have hv : vw.sem a = padBool (vF a) k := by
                dsimp only [vw, padBool, vF]; split_ifs <;> simp [SemWire.lit, SemWire.const]
              rw [hu, hv]
              by_cases hk : padBool (uF a) k = padBool (vF a) k
              · simp only [hk, beq_self_eq_true, Bool.true_and]
                congr 1; apply propext; constructor
                · intro h j hj; by_cases hjk : j = k; · subst hjk; exact hk
                  · exact h j (by omega)
                · intro h j hj; exact h j (by omega)
              · simp only [beq_false_of_ne hk, Bool.false_and]
                symm; exact decide_eq_false (fun h => hk (h k (Nat.lt_succ_self k))) },
          rfl⟩, fun {M hyps inF inNeg g} h => ?_⟩
        have h1 := h.ofPrefix s2.pref
        let d2 := h.mkAnd_iff s1.out (prev.out.lift s1.pref)
        let d1 := h1.mkIff_iff uw vw
        let dPrev := hefp (h1.ofPrefix s1.pref)
        let dAll := EF0.iffTrans d2 (EF0.iffAnd d1 dPrev)
        refine (dAll.retype _ ?_).le (by dsimp only [coreC]; rw [Nat.succ_mul]; omega)
        have huw : wireFormula inF inNeg g uw.wire =
            vecPadF (fun i : Fin w₁ => inF ⟨i.val, by omega⟩) k := by
          dsimp only [uw, vecPadF]; split_ifs <;> rfl
        have hvw : wireFormula inF inNeg g vw.wire =
            vecPadF (fun i : Fin w₂ => inF ⟨w₁ + i.val, by omega⟩) k := by
          dsimp only [vw, vecPadF]; split_ifs <;> rfl
        dsimp only [vecEqF, SemWire.lift, s2]; rw [huw, hvw]
  obtain ⟨r, hefr⟩ := hgo (max w₁ w₂)
  let mc := toMultiCircuit (K := 1) r.builder (fun _ => r.out)
  have hs := toMultiCircuit_spec (K := 1) r.builder (fun _ => r.out)
  refine ⟨mc, ⟨hs.1, by rw [hs.2.1]; simpa [CircuitBuilder.empty] using r.len_le, fun a => ?_⟩, fun h => ?_⟩
  · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, r.sem_eq]; dsimp only
    congr 1; exact propext (decodeBits_eq_iff_padBool (uF a) (vF a)).symm
  · exact (hefr h).retype _ (by simp [mc, toMultiCircuit])

/-- Standalone `MultiCircuit (w₁ + w₂) 1` deciding `decodeBits u ≤ decodeBits v`
(`≤ 9 * max w₁ w₂` gates), bundled with its `HasGates` `EF0` equivalence to `vecLeF`. -/
def vecLeCircuit (w₁ w₂ : Nat) :
    Σ' (C : MultiCircuit (w₁ + w₂) 1),
      (C.WellFormed ∧ C.gates.length ≤ 9 * max w₁ w₂ ∧
      (∀ a : Assignment (w₁ + w₂),
        C.evalAssign a ⟨0, Nat.one_pos⟩ =
          decide (decodeBits (fun i : Fin w₁ => a ⟨i.val, by omega⟩) ≤
            decodeBits (fun i : Fin w₂ => a ⟨w₁ + i.val, by omega⟩)))) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (w₁ + w₂) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        EF0 hyps
          (fregeIff (wireFormula inF inNeg g (C.outputs.get ⟨0, by rw [C.outputs_len]; omega⟩))
            (vecLeF (fun i : Fin w₁ => inF ⟨i.val, by omega⟩)
              (fun i : Fin w₂ => inF ⟨w₁ + i.val, by omega⟩) (max w₁ w₂)))
          ((max w₁ w₂ + 1) * (200 * coreC))) := by
  let uF (a : Assignment (w₁ + w₂)) : Fin w₁ → Bool := fun i => a ⟨i.val, by omega⟩
  let vF (a : Assignment (w₁ + w₂)) : Fin w₂ → Bool := fun i => a ⟨w₁ + i.val, by omega⟩
  have hgo : ∀ k : Nat,
      Σ' (s : CStep (CircuitBuilder.empty (w₁ + w₂)) (9 * k)
        (fun a => bitsLeAux (uF a) (vF a) k)),
        ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (w₁ + w₂) → FregeFormula M}
          {g : Nat → FregeFormula M}, HasGates hyps s.builder.gates inF inNeg g →
          EF0 hyps
            (fregeIff (wireFormula inF inNeg g s.out.wire)
              (vecLeF (fun i : Fin w₁ => inF ⟨i.val, by omega⟩)
                (fun i : Fin w₂ => inF ⟨w₁ + i.val, by omega⟩) k))
            ((k + 1) * (200 * coreC)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨⟨CircuitBuilder.empty _, ⟨[], by simp⟩, Nat.le_refl _,
          SemWire.const _ true, rfl⟩, fun _ => (EF0.iffRefl _ fregeTop).le (by omega)⟩
    | succ k ih =>
        obtain ⟨prev, hefp⟩ := ih
        let uw : SemWire prev.builder :=
          if h : k < w₁ then SemWire.lit prev.builder ⟨k, by omega⟩ true
          else SemWire.const prev.builder false
        let vw : SemWire prev.builder :=
          if h : k < w₂ then SemWire.lit prev.builder ⟨w₁ + k, by omega⟩ true
          else SemWire.const prev.builder false
        let s1 := mkNot prev.builder uw
        let s2 := mkAnd s1.builder s1.out (vw.lift s1.pref)
        let s3 := mkIff s2.builder (uw.lift (pref_trans s1.pref s2.pref))
          (vw.lift (pref_trans s1.pref s2.pref))
        let s4 := mkAnd s3.builder s3.out
          (prev.out.lift (pref_trans s1.pref (pref_trans s2.pref s3.pref)))
        let s5 := mkOr s4.builder (s2.out.lift (pref_trans s3.pref s4.pref)) s4.out
        refine ⟨⟨s5.builder,
          pref_trans prev.pref (pref_trans s1.pref (pref_trans s2.pref
            (pref_trans s3.pref (pref_trans s4.pref s5.pref)))),
          by have := prev.len_le; have := s1.len_le; have := s2.len_le; have := s3.len_le
             have := s4.len_le; have := s5.len_le; omega,
          { wire := s5.out.wire, valid := s5.out.valid,
            sem := fun a => bitsLeAux (uF a) (vF a) (k + 1),
            eval_eq := fun a => by
              have hu : uw.sem a = padBool (uF a) k := by
                dsimp only [uw, padBool, uF]; split_ifs <;> simp [SemWire.lit, SemWire.const]
              have hv : vw.sem a = padBool (vF a) k := by
                dsimp only [vw, padBool, vF]; split_ifs <;> simp [SemWire.lit, SemWire.const]
              rw [s5.out.eval_eq a]
              simp only [s5.sem_eq, s4.sem_eq, s3.sem_eq, s2.sem_eq, s1.sem_eq, prev.sem_eq,
                SemWire.lift, hu, hv]; rfl },
          rfl⟩, fun {M hyps inF inNeg g} h => ?_⟩
        have h4 := h.ofPrefix s5.pref
        have h3 := h4.ofPrefix s4.pref
        have h2 := h3.ofPrefix s3.pref
        have h1 := h2.ofPrefix s2.pref
        let d1 := h1.mkNot_iff uw
        let d2 := h2.mkAnd_iff s1.out (vw.lift s1.pref)
        let d2' := EF0.iffTrans d2 (EF0.iffAnd d1 (EF0.iffRefl hyps _))
        let d3 := h3.mkIff_iff (uw.lift (pref_trans s1.pref s2.pref))
          (vw.lift (pref_trans s1.pref s2.pref))
        let d4 := h4.mkAnd_iff s3.out
          (prev.out.lift (pref_trans s1.pref (pref_trans s2.pref s3.pref)))
        let dPrev := hefp (h1.ofPrefix s1.pref)
        let d4' := EF0.iffTrans d4 (EF0.iffAnd d3 dPrev)
        let d5 := h.mkOr_iff (s2.out.lift (pref_trans s3.pref s4.pref)) s4.out
        let dAll := EF0.iffTrans d5 (EF0.iffOr d2' d4')
        refine (dAll.retype _ ?_).le (by dsimp only [coreC]; rw [Nat.succ_mul]; omega)
        have huw : wireFormula inF inNeg g uw.wire =
            vecPadF (fun i : Fin w₁ => inF ⟨i.val, by omega⟩) k := by
          dsimp only [uw, vecPadF]; split_ifs <;> rfl
        have hvw : wireFormula inF inNeg g vw.wire =
            vecPadF (fun i : Fin w₂ => inF ⟨w₁ + i.val, by omega⟩) k := by
          dsimp only [vw, vecPadF]; split_ifs <;> rfl
        dsimp only [vecLeF, SemWire.lift, s5]; rw [huw, hvw]
  obtain ⟨r, hefr⟩ := hgo (max w₁ w₂)
  let mc := toMultiCircuit (K := 1) r.builder (fun _ => r.out)
  have hs := toMultiCircuit_spec (K := 1) r.builder (fun _ => r.out)
  refine ⟨mc, ⟨hs.1, by rw [hs.2.1]; simpa [CircuitBuilder.empty] using r.len_le, fun a => ?_⟩, fun h => ?_⟩
  · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, r.sem_eq]; dsimp only
    exact bitsLeAux_max_eq_decide (uF a) (vF a)
  · exact (hefr h).retype _ (by simp [mc, toMultiCircuit])

/-- Standalone `MultiCircuit (1 + w + w) w` multiplexing two `w`-bit vectors on control bit `0`
(`≤ 4 * w` gates), bundled with its `HasGates` `EF0` equivalence to `muxF`. -/
def muxVecCircuit (w : Nat) :
    Σ' (C : MultiCircuit (1 + w + w) w),
      (C.WellFormed ∧ C.gates.length ≤ 4 * w ∧
      (∀ (a : Assignment (1 + w + w)) (i : Fin w),
        C.evalAssign a i =
          if a ⟨0, by omega⟩ then a ⟨1 + i.val, by omega⟩ else a ⟨1 + w + i.val, by omega⟩)) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (1 + w + w) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        ∀ i : Fin w,
          EF0 hyps
            (fregeIff (wireFormula inF inNeg g (C.outputs.get (i.cast C.outputs_len.symm)))
              (muxF (inF ⟨0, by omega⟩) (inF ⟨1 + i.val, by omega⟩)
                (inF ⟨1 + w + i.val, by omega⟩)))
            (50 * coreC)) := by
  have hgo : ∀ (k : Nat) (hk : k ≤ w),
      Σ' (b : CircuitBuilder (1 + w + w)) (outs : Fin k → SemWire b),
        (b.gates.length ≤ 4 * k ∧
        (∀ (a : Assignment (1 + w + w)) (i : Fin k),
          (outs i).sem a =
            if a ⟨0, by omega⟩ then a ⟨1 + i.val, by have := i.isLt; omega⟩
            else a ⟨1 + w + i.val, by have := i.isLt; omega⟩)) ×'
        (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (1 + w + w) → FregeFormula M}
          {g : Nat → FregeFormula M}, HasGates hyps b.gates inF inNeg g →
          ∀ i : Fin k,
            EF0 hyps
              (fregeIff (wireFormula inF inNeg g (outs i).wire)
                (muxF (inF ⟨0, by omega⟩) (inF ⟨1 + i.val, by have := i.isLt; omega⟩)
                  (inF ⟨1 + w + i.val, by have := i.isLt; omega⟩)))
              (50 * coreC)) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨CircuitBuilder.empty _, Fin.elim0, ⟨Nat.le_refl _, fun _ i => i.elim0⟩,
          fun _ i => Fin.elim0 i⟩
    | succ k ih =>
        intro hk
        obtain ⟨b, outs, ⟨hlen, hev⟩, hefp⟩ := ih (by omega)
        let cw := SemWire.lit b ⟨0, by omega⟩ true
        let tw := SemWire.lit b ⟨1 + k, by omega⟩ true
        let ew := SemWire.lit b ⟨1 + w + k, by omega⟩ true
        let s := mkMux b cw tw ew
        refine ⟨s.builder, Fin.snoc (fun i => (outs i).lift s.pref) s.out,
          ⟨by have := s.len_le; omega, fun a i => ?_⟩, fun h i => ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last, s.sem_eq, cw, tw, ew, SemWire.lit, beq_true]; rfl
          · simp only [Fin.snoc_castSucc, SemWire.lift]; exact hev a j
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · exact (h.mkMux_iff cw tw ew).retype _
              (by simp only [Fin.snoc_last, Fin.val_last, s, cw, tw, ew, SemWire.lit, wireFormula])
          · exact (hefp (h.ofPrefix s.pref) j).retype _
              (by simp only [Fin.snoc_castSucc, Fin.val_castSucc, SemWire.lift])
  obtain ⟨b, outs, ⟨hlen, hev⟩, hefp⟩ := hgo w (Nat.le_refl w)
  let mc := toMultiCircuit b outs
  have hs := toMultiCircuit_spec b outs
  refine ⟨mc, ⟨hs.1, by rw [hs.2.1]; exact hlen,
    fun a i => by rw [hs.2.2 a i, hev a i]⟩,
    fun h i => (hefp h i).retype _ (by rw [toMultiCircuit_get_output])⟩

/-- Standalone `MultiCircuit w (w + 1)` computing one-hot bit-length indicators: output `k` is
`true` iff `bitLen (decodeBits a) = k.val` (`≤ 3 * w + 2` gates), bundled with its `HasGates`
`EF0` equivalence to `oneHotF`. -/
def bitLenOneHotCircuit (w : Nat) :
    Σ' (C : MultiCircuit w (w + 1)),
      (C.WellFormed ∧ C.gates.length ≤ 3 * w + 2 ∧
      (∀ (a : Assignment w) (k : Fin (w + 1)),
        C.evalAssign a k = decide (bitLen (decodeBits a) = k.val))) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin w → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        ∀ k : Fin (w + 1),
          EF0 hyps
            (fregeIff (wireFormula inF inNeg g (C.outputs.get (k.cast C.outputs_len.symm)))
              (oneHotF inF k.val))
            ((w + 2) * (30 * coreC))) := by
  have hSuf : ∀ (d : Nat), d ≤ w →
      Σ' (b : CircuitBuilder w) (hasHi : Fin (d + 1) → SemWire b),
        (b.gates.length ≤ d ∧
        (∀ (a : Assignment w) (r : Fin (d + 1)),
          (hasHi r).sem a = decide (∃ m : Fin w, w - r.val ≤ m.val ∧ a m = true))) ×'
        (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin w → FregeFormula M}
          {g : Nat → FregeFormula M}, HasGates hyps b.gates inF inNeg g →
          ∀ r : Fin (d + 1),
            EF0 hyps (fregeIff (wireFormula inF inNeg g (hasHi r).wire) (sufDisjF inF r.val))
              ((r.val + 1) * (25 * coreC))) := by
    intro d
    induction d with
    | zero =>
        intro _
        refine ⟨CircuitBuilder.empty w, fun _ => SemWire.const _ false, ⟨Nat.le_refl _,
          fun a r => ?_⟩, fun _ r => ?_⟩
        · have hr0 : r.val = 0 := by omega
          dsimp only [SemWire.const]
          symm; exact decide_eq_false (fun ⟨m, h1, _⟩ => by have := m.isLt; omega)
        · have hr0 : r.val = 0 := by omega
          exact (EF0.iffRefl _ .falsum).retype _ (by simp [hr0, sufDisjF, SemWire.const, wireFormula])
            |>.le (by rw [hr0]; dsimp only [coreC]; omega)
    | succ d ih =>
        intro hd
        obtain ⟨b, hasHi, ⟨hlen, hev⟩, hefp⟩ := ih (by omega)
        let bit := SemWire.lit b ⟨w - (d + 1), by omega⟩ true
        let s := mkOr b bit (hasHi (Fin.last d))
        refine ⟨s.builder, Fin.snoc (fun r => (hasHi r).lift s.pref) s.out,
          ⟨by have := s.len_le; omega, fun a r => ?_⟩, fun h r => ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) r
          · simp only [Fin.snoc_last, s.sem_eq, bit, SemWire.lit, beq_true, hev a (Fin.last d),
              Fin.val_last]
            by_cases hbit : a ⟨w - (d + 1), by omega⟩ = true
            · simp only [hbit, Bool.true_or]; symm
              exact decide_eq_true ⟨⟨w - (d + 1), by omega⟩, Nat.le_refl _, hbit⟩
            · have hbf : a ⟨w - (d + 1), by omega⟩ = false := Bool.eq_false_iff.mpr hbit
              simp only [hbf, Bool.false_or]
              congr 1; apply propext; constructor
              · rintro ⟨m, h1, h3⟩; exact ⟨m, by omega, h3⟩
              · rintro ⟨m, h1, h3⟩
                by_cases hm : m.val = w - (d + 1)
                · have hmeq : m = ⟨w - (d + 1), by omega⟩ := Fin.ext hm
                  rw [hmeq, hbf] at h3; cases h3
                · exact ⟨m, by omega, h3⟩
          · simp only [Fin.snoc_castSucc, SemWire.lift]; exact hev a j
        · refine Fin.lastCases ?_ (fun j => ?_) r
          · let dS := h.mkOr_iff bit (hasHi (Fin.last d))
            let dP := hefp (h.ofPrefix s.pref) (Fin.last d)
            let dAll := EF0.iffTrans dS (EF0.iffOr (EF0.iffRefl _ _) dP)
            refine (dAll.retype _ ?_).le (by
              simp only [Fin.val_last] at dP ⊢; dsimp only [coreC]; rw [Nat.succ_mul]; omega)
            simp only [Fin.snoc_last, Fin.val_last, s, sufDisjF, vecPadF, bit, SemWire.lit, wireFormula,
              show w - (d + 1) < w by omega, ↓reduceDIte]
          · exact (hefp (h.ofPrefix s.pref) j).retype _
              (by simp only [Fin.snoc_castSucc, Fin.val_castSucc, SemWire.lift])
  obtain ⟨b0, hasHi, ⟨hlen0, hev0⟩, hef0⟩ := hSuf w (Nat.le_refl w)
  have hOut : ∀ (k : Nat), k ≤ w + 1 →
      Σ' (b : CircuitBuilder w) (outs : Fin k → SemWire b),
        ((∃ suf, b.gates = b0.gates ++ suf) ∧
        b.gates.length ≤ b0.gates.length + 2 * k ∧
        (∀ (a : Assignment w) (j : Fin k),
          (outs j).sem a = decide (bitLen (decodeBits a) = j.val))) ×'
        (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin w → FregeFormula M}
          {g : Nat → FregeFormula M}, HasGates hyps b.gates inF inNeg g →
          ∀ j : Fin k,
            EF0 hyps (fregeIff (wireFormula inF inNeg g (outs j).wire) (oneHotF inF j.val))
              ((w + 2) * (30 * coreC))) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨b0, Fin.elim0, ⟨⟨[], by simp⟩, Nat.le_refl _, fun _ j => j.elim0⟩,
          fun _ j => Fin.elim0 j⟩
    | succ k ih =>
        intro hk
        obtain ⟨b, outs, ⟨hpref, hlen, hev⟩, hefp⟩ := ih (by omega)
        cases k with
        | zero =>
            let s := mkNot b ((hasHi (Fin.last w)).lift hpref)
            refine ⟨s.builder, Fin.snoc (fun j => (outs j).lift s.pref) s.out,
              ⟨pref_trans hpref s.pref, by have := s.len_le; omega, fun a j => ?_⟩, fun h j => ?_⟩
            · refine Fin.lastCases ?_ (fun i => i.elim0) j
              simp only [Fin.snoc_last, s.sem_eq, SemWire.lift, hev0 a (Fin.last w), Fin.val_last,
                Nat.sub_self]
              by_cases hex : ∃ m : Fin w, 0 ≤ m.val ∧ a m = true
              · simp only [hex, decide_true, Bool.not_true]; symm; apply decide_eq_false
                intro h0
                have hall := (bitLen_decodeBits_eq_iff a 0 (Nat.zero_le w)).mp h0
                obtain ⟨m, _, ham⟩ := hex
                have hm0 := hall m.val m.isLt; simp only [padBool, m.isLt, ↓reduceDIte] at hm0
                rw [ham] at hm0; cases hm0
              · simp only [hex, decide_false, Bool.not_false]; symm; apply decide_eq_true
                apply (bitLen_decodeBits_eq_iff a 0 (Nat.zero_le w)).mpr
                intro m hmw; simp only [padBool, hmw, ↓reduceDIte]
                cases ham : a ⟨m, hmw⟩ with
                | false => rfl
                | true => exact False.elim (hex ⟨⟨m, hmw⟩, Nat.zero_le m, ham⟩)
            · refine Fin.lastCases ?_ (fun i => Fin.elim0 i) j
              let dN := h.mkNot_iff ((hasHi (Fin.last w)).lift hpref)
              let dS := hef0 ((h.ofPrefix s.pref).ofPrefix hpref) (Fin.last w)
              let dAll := EF0.iffTrans dN (EF0.iffNot dS)
              refine (dAll.retype _ (by simp only [Fin.snoc_last, Fin.val_last, s, oneHotF, SemWire.lift])).le ?_
              have hbw : (Fin.last w).val = w := Fin.val_last w
              dsimp only [coreC] at *; rw [hbw] at dS ⊢
              have hmul : (w + 1) * (25 * 100000000) ≤ (w + 1) * (30 * 100000000) :=
                Nat.mul_le_mul_left _ (by omega)
              rw [Nat.succ_mul]; omega
        | succ m =>
            let rHi : Fin (w + 1) := ⟨w - (m + 1), by omega⟩
            let s1 := mkNot b ((hasHi rHi).lift hpref)
            let xm := SemWire.lit s1.builder ⟨m, by omega⟩ true
            let s2 := mkAnd s1.builder xm s1.out
            refine ⟨s2.builder,
              Fin.snoc (fun j => (outs j).lift (pref_trans s1.pref s2.pref)) s2.out,
              ⟨pref_trans hpref (pref_trans s1.pref s2.pref),
              by have := s1.len_le; have := s2.len_le; omega, fun a j => ?_⟩, fun h j => ?_⟩
            · refine Fin.lastCases ?_ (fun i => ?_) j
              · simp only [Fin.snoc_last, Fin.val_last, s2.sem_eq, s1.sem_eq, xm, SemWire.lit,
                  SemWire.lift, beq_true, hev0 a rHi, rHi, show w - (w - (m + 1)) = m + 1 by omega]
                by_cases ham : a ⟨m, by omega⟩ = true
                · simp only [ham, Bool.true_and]
                  by_cases hex : ∃ t : Fin w, m + 1 ≤ t.val ∧ a t = true
                  · simp only [hex, decide_true, Bool.not_true]; symm; apply decide_eq_false
                    intro h0; have h2 := (bitLen_decodeBits_eq_iff a (m + 1) (by omega)).mp h0
                    obtain ⟨t, ht1, hat⟩ := hex
                    have h0' := h2.2 t.val ht1 t.isLt; simp only [padBool, t.isLt, ↓reduceDIte] at h0'
                    rw [hat] at h0'; cases h0'
                  · simp only [hex, decide_false, Bool.not_false]; symm; apply decide_eq_true
                    apply (bitLen_decodeBits_eq_iff a (m + 1) (by omega)).mpr
                    refine ⟨by simp [padBool, show m < w by omega, ham], fun t ht1 ht2 => ?_⟩
                    simp only [padBool, ht2, ↓reduceDIte]
                    cases hat : a ⟨t, ht2⟩ with
                    | false => rfl
                    | true => exact False.elim (hex ⟨⟨t, ht2⟩, ht1, hat⟩)
                · have hamf : a ⟨m, by omega⟩ = false := Bool.eq_false_iff.mpr ham
                  simp only [hamf, Bool.false_and]; symm; apply decide_eq_false
                  intro h0; have h1 := ((bitLen_decodeBits_eq_iff a (m + 1) (by omega)).mp h0).1
                  simp [padBool, show m < w by omega, hamf] at h1
              · simp only [Fin.snoc_castSucc, SemWire.lift]; exact hev a i
            · refine Fin.lastCases ?_ (fun i => ?_) j
              · have h1 := h.ofPrefix s2.pref
                let d1 := h1.mkNot_iff ((hasHi rHi).lift hpref)
                let dS := hef0 ((h1.ofPrefix s1.pref).ofPrefix hpref) rHi
                let dN := EF0.iffTrans d1 (EF0.iffNot dS)
                let d2 := h.mkAnd_iff xm s1.out
                let dAll := EF0.iffTrans d2 (EF0.iffAnd (EF0.iffRefl _ _) dN)
                refine (dAll.retype _ ?_).le ?_
                · simp only [Fin.snoc_last, Fin.val_last, s2, oneHotF, vecPadF, xm, SemWire.lit,
                    SemWire.lift, wireFormula, rHi, show m < w by omega, ↓reduceDIte]
                · have hrle : rHi.val + 1 ≤ w + 1 := by dsimp only [rHi]; omega
                  have hmul : (rHi.val + 1) * (25 * coreC) ≤ (w + 1) * (25 * coreC) :=
                    Nat.mul_le_mul_right _ hrle
                  have hmul2 : (w + 1) * (25 * coreC) ≤ (w + 1) * (30 * coreC) :=
                    Nat.mul_le_mul_left _ (by omega)
                  dsimp only [coreC] at *; rw [Nat.succ_mul]; omega
              · exact (hefp (h.ofPrefix (pref_trans s1.pref s2.pref)) i).retype _
                  (by simp only [Fin.snoc_castSucc, Fin.val_castSucc, SemWire.lift])
  obtain ⟨b1, outs, ⟨_, hlen1, hev1⟩, hef1⟩ := hOut (w + 1) (Nat.le_refl _)
  let mc := toMultiCircuit b1 outs
  have hs := toMultiCircuit_spec b1 outs
  refine ⟨mc, ⟨hs.1, by rw [hs.2.1]; omega,
    fun a k => by rw [hs.2.2 a k, hev1 a k]⟩,
    fun h k => (hef1 h k).retype _ (by rw [toMultiCircuit_get_output])⟩

/-- Standalone `MultiCircuit (2 * w) ((w + 1) ^ 2)` computing the binary digits of
`smash x y = 2 ^ (bitLen x * bitLen y)` in `O(w ^ 2)` gates, bundled with its `HasGates` `EF0`
equivalence to `smashBitF`. -/
def smashCircuit (w : Nat) :
    Σ' (C : MultiCircuit (2 * w) ((w + 1) ^ 2)),
      (C.WellFormed ∧ C.gates.length ≤ 10 * (w + 1) ^ 2 ∧
      (∀ (a : Assignment (2 * w)) (j : Fin ((w + 1) ^ 2)),
        C.evalAssign a j =
          natBit (smash (decodeEnv w a ⟨0, by omega⟩) (decodeEnv w a ⟨1, by omega⟩)) j.val)) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (2 * w) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        ∀ j : Fin ((w + 1) ^ 2),
          EF0 hyps
            (fregeIff (wireFormula inF inNeg g (C.outputs.get (j.cast C.outputs_len.symm)))
              (smashBitF (fun i : Fin w => inF ⟨i.val, by omega⟩)
                (fun i : Fin w => inF ⟨w + i.val, by omega⟩)
                ((w + 1) * (w + 1)) j.val))
            (((w + 1) * (w + 1) + 1) * ((w + 4) * (70 * coreC)))) := by
  let oh := bitLenOneHotCircuit w
  let b0 := CircuitBuilder.empty (2 * w)
  let xIn : Fin w → SemWire b0 := fun j => argSemWire (k := 2) b0 ⟨0, by omega⟩ j
  let yIn : Fin w → SemWire b0 := fun j => argSemWire (k := 2) b0 ⟨1, by omega⟩ j
  let sx := mkSub b0 xIn oh.1 oh.2.1.1
  let sy := mkSub sx.builder (fun j => (yIn j).lift sx.pref) oh.1 oh.2.1.1
  let lx : Fin (w + 1) → SemWire sy.builder := fun i => (sx.outs i).lift sy.pref
  let ly : Fin (w + 1) → SemWire sy.builder := sy.outs
  have hlx : ∀ (a : Assignment (2 * w)) (i : Fin (w + 1)),
      (lx i).sem a = decide (bitLen (decodeEnv w a ⟨0, by omega⟩) = i.val) := by
    intro a i
    dsimp only [lx, SemWire.lift]
    rw [sx.sem_eq i a, oh.2.1.2.2]
    congr 3; apply eq_of_natBit_eq; intro j
    dsimp only [decodeEnv]
    rw [natBit_decodeBits, natBit_decodeBits]
    by_cases hj : j < w
    · simp only [hj, ↓reduceDIte, xIn, argSemWire, SemWire.lit, beq_true]
    · simp only [hj, ↓reduceDIte]
  have hly : ∀ (a : Assignment (2 * w)) (i : Fin (w + 1)),
      (ly i).sem a = decide (bitLen (decodeEnv w a ⟨1, by omega⟩) = i.val) := by
    intro a i
    dsimp only [ly]
    rw [sy.sem_eq i a, oh.2.1.2.2]
    congr 3; apply eq_of_natBit_eq; intro j
    dsimp only [decodeEnv]
    rw [natBit_decodeBits, natBit_decodeBits]
    by_cases hj : j < w
    · simp only [hj, ↓reduceDIte, SemWire.lift, yIn, argSemWire, SemWire.lit, beq_true]
    · simp only [hj, ↓reduceDIte]
  have hlxEF : ∀ {M : Nat} {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (2 * w) → FregeFormula M} {g : Nat → FregeFormula M},
      HasGates hyps sy.builder.gates inF inNeg g →
      ∀ i : Fin (w + 1),
        EF0 hyps (fregeIff (wireFormula inF inNeg g (lx i).wire)
          (oneHotF (fun j : Fin w => inF ⟨j.val, by omega⟩) i.val))
          ((w + 2) * (30 * coreC)) := by
    intro M hyps inF inNeg g h i
    have ⟨hsub, hout⟩ := (h.ofPrefix sy.pref).ofMkSub oh.2.1.1
    refine (oh.2.2 hsub i).retype _ ?_
    dsimp only [lx, SemWire.lift]; rw [hout i]
    have hfun : (fun v : Fin w => wireFormula inF inNeg g (xIn v).wire) =
        (fun j : Fin w => inF ⟨j.val, by omega⟩) := by
      funext v; simp [xIn, argSemWire, SemWire.lit, wireFormula]
    rw [hfun]
  have hlyEF : ∀ {M : Nat} {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (2 * w) → FregeFormula M} {g : Nat → FregeFormula M},
      HasGates hyps sy.builder.gates inF inNeg g →
      ∀ i : Fin (w + 1),
        EF0 hyps (fregeIff (wireFormula inF inNeg g (ly i).wire)
          (oneHotF (fun j : Fin w => inF ⟨w + j.val, by omega⟩) i.val))
          ((w + 2) * (30 * coreC)) := by
    intro M hyps inF inNeg g h i
    have ⟨hsub, hout⟩ := h.ofMkSub oh.2.1.1
    refine (oh.2.2 hsub i).retype _ ?_
    dsimp only [ly]; rw [hout i]
    have hfun : (fun v : Fin w => wireFormula inF inNeg g ((yIn v).lift sx.pref).wire) =
        (fun j : Fin w => inF ⟨w + j.val, by omega⟩) := by
      funext v; simp [yIn, argSemWire, SemWire.lit, SemWire.lift, wireFormula]
    rw [hfun]
  let N := (w + 1) ^ 2
  have hfold : ∀ (cnt : Nat), cnt ≤ (w + 1) * (w + 1) →
      Σ' (b : CircuitBuilder (2 * w)) (acc : Fin N → SemWire b),
        ((∃ suf, b.gates = sy.builder.gates ++ suf) ∧
        b.gates.length ≤ sy.builder.gates.length + 2 * cnt ∧
        (∀ (a : Assignment (2 * w)) (j : Fin N),
          (acc j).sem a =
            decide (∃ t : Nat, t < cnt ∧
              (t / (w + 1)) * (t % (w + 1)) = j.val ∧
              bitLen (decodeEnv w a ⟨0, by omega⟩) = t / (w + 1) ∧
              bitLen (decodeEnv w a ⟨1, by omega⟩) = t % (w + 1)))) ×'
        (∀ {M : Nat} {hyps : List (FregeFormula M)}
          {inF inNeg : Fin (2 * w) → FregeFormula M} {g : Nat → FregeFormula M},
          HasGates hyps b.gates inF inNeg g →
          ∀ j : Fin N,
            EF0 hyps
              (fregeIff (wireFormula inF inNeg g (acc j).wire)
                (smashBitF (fun i : Fin w => inF ⟨i.val, by omega⟩)
                  (fun i : Fin w => inF ⟨w + i.val, by omega⟩) cnt j.val))
              ((cnt + 1) * ((w + 4) * (70 * coreC)))) := by
    intro cnt
    induction cnt with
    | zero =>
        intro _
        refine ⟨sy.builder, fun _ => SemWire.const sy.builder false, ⟨⟨[], by simp⟩,
          Nat.le_refl _, fun _ _ => ?_⟩, fun _ _ => ?_⟩
        · dsimp only [SemWire.const]
          symm; exact decide_eq_false (fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h)
        · exact (EF0.iffRefl _ .falsum).retype _ rfl
            |>.le (by dsimp only [coreC]; omega)
    | succ cnt ih =>
        intro hcnt
        obtain ⟨b, acc, ⟨hpref, hlen, hev⟩, hefp⟩ := ih (by omega)
        let p : Nat := cnt / (w + 1)
        let q : Nat := cnt % (w + 1)
        have hp : p < w + 1 := Nat.div_lt_of_lt_mul (by omega)
        have hq : q < w + 1 := Nat.mod_lt cnt (Nat.succ_pos w)
        have hpq : p * q < N := by
          dsimp only [N]; rw [Nat.pow_two]
          have h1 : p * q ≤ w * w := Nat.mul_le_mul (by omega) (by omega)
          have h2 : w * w < (w + 1) * (w + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
        let target : Fin N := ⟨p * q, hpq⟩
        let s1 := mkAnd b ((lx ⟨p, hp⟩).lift hpref) ((ly ⟨q, hq⟩).lift hpref)
        let s2 := mkOr s1.builder ((acc target).lift s1.pref) s1.out
        let acc' : Fin N → SemWire s2.builder := fun j =>
          if hj : j = target then s2.out
          else (acc j).lift (pref_trans s1.pref s2.pref)
        refine ⟨s2.builder, acc', ⟨pref_trans hpref (pref_trans s1.pref s2.pref),
          by have := s1.len_le; have := s2.len_le; omega, fun a j => ?_⟩, fun h j => ?_⟩
        · dsimp only [acc']
          split_ifs with hj
          · subst hj
            rw [s2.sem_eq]; dsimp only [SemWire.lift]
            rw [hev a target, s1.sem_eq]; dsimp only [SemWire.lift]
            rw [hlx a ⟨p, hp⟩, hly a ⟨q, hq⟩]
            by_cases hhit : bitLen (decodeEnv w a ⟨0, by omega⟩) = p ∧
                bitLen (decodeEnv w a ⟨1, by omega⟩) = q
            · have h1 : decide (bitLen (decodeEnv w a ⟨0, by omega⟩) = p) = true := decide_eq_true hhit.1
              have h2 : decide (bitLen (decodeEnv w a ⟨1, by omega⟩) = q) = true := decide_eq_true hhit.2
              rw [h1, h2]; simp only [Bool.and_true, Bool.or_true]
              symm; exact decide_eq_true ⟨cnt, Nat.lt_succ_self cnt, rfl, hhit.1, hhit.2⟩
            · have hand : (decide (bitLen (decodeEnv w a ⟨0, by omega⟩) = p) &&
                  decide (bitLen (decodeEnv w a ⟨1, by omega⟩) = q)) = false := by
                rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
                by_cases h1 : bitLen (decodeEnv w a ⟨0, by omega⟩) = p
                · right; intro h2; exact hhit ⟨h1, h2⟩
                · left; exact h1
              simp only [hand, Bool.or_false]
              congr 1; apply propext; constructor
              · rintro ⟨t, ht, h1, h2, h3⟩; exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2, h3⟩
              · rintro ⟨t, ht, h1, h2, h3⟩
                by_cases htc : t = cnt
                · subst htc; exact False.elim (hhit ⟨h2, h3⟩)
                · exact ⟨t, by omega, h1, h2, h3⟩
          · dsimp only [SemWire.lift]
            rw [hev a j]
            congr 1; apply propext; constructor
            · rintro ⟨t, ht, h1, h2, h3⟩; exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2, h3⟩
            · rintro ⟨t, ht, h1, h2, h3⟩
              by_cases htc : t = cnt
              · subst htc; exact False.elim (hj (Fin.ext h1.symm))
              · exact ⟨t, by omega, h1, h2, h3⟩
        · have h1 := h.ofPrefix s2.pref
          have hb := h1.ofPrefix s1.pref
          have hsy := hb.ofPrefix hpref
          by_cases hj : j = target
          · subst hj
            let d1 := h1.mkAnd_iff ((lx ⟨p, hp⟩).lift hpref) ((ly ⟨q, hq⟩).lift hpref)
            let dLx := hlxEF hsy ⟨p, hp⟩
            let dLy := hlyEF hsy ⟨q, hq⟩
            let d1' := EF0.iffTrans d1 (EF0.iffAnd dLx dLy)
            let d2 := h.mkOr_iff ((acc target).lift s1.pref) s1.out
            let dPrev := hefp hb target
            let dAll := EF0.iffTrans d2 (EF0.iffOr dPrev d1')
            refine (dAll.retype _ ?_).le ?_
            · simp only [acc', ↓reduceDIte, s2, smashBitF, p, q, target, ↓reduceIte, SemWire.lift]
            · have hstep : (w + 2) * (30 * coreC) + (w + 2) * (30 * coreC) + 50 * coreC + 20 ≤
                  (w + 4) * (70 * coreC) := by
                have h1' : (w + 2) * (30 * coreC) + (w + 2) * (30 * coreC) =
                    (w + 2) * (60 * coreC) := by
                  rw [← Nat.mul_add]; congr 1
                have h2' : (w + 2) * (60 * coreC) ≤ (w + 2) * (70 * coreC) :=
                  Nat.mul_le_mul_left _ (by omega)
                have h3' : (w + 4) * (70 * coreC) = (w + 2) * (70 * coreC) + 2 * (70 * coreC) := by
                  have h42 : w + 4 = (w + 2) + 2 := by omega
                  rw [h42, Nat.add_mul]
                have hcore : 100 ≤ coreC := by decide
                omega
              have hmul : (cnt + 1 + 1) * ((w + 4) * (70 * coreC)) =
                  (cnt + 1) * ((w + 4) * (70 * coreC)) + (w + 4) * (70 * coreC) :=
                Nat.succ_mul (cnt + 1) _
              omega
          · have hne : p * q ≠ j.val := fun heq => hj (Fin.ext heq.symm)
            refine (hefp hb j).retype _ ?_ |>.le ?_
            · simp only [acc', hj, ↓reduceDIte, SemWire.lift, smashBitF, p, q, hne, ↓reduceIte]
            · have hmul : (cnt + 1 + 1) * ((w + 4) * (70 * coreC)) =
                  (cnt + 1) * ((w + 4) * (70 * coreC)) + (w + 4) * (70 * coreC) :=
                Nat.succ_mul (cnt + 1) _
              omega
  obtain ⟨bFinal, accFinal, ⟨_, hlenFinal, hevFinal⟩, hefFinal⟩ :=
    hfold ((w + 1) * (w + 1)) (Nat.le_refl _)
  let mc := toMultiCircuit bFinal accFinal
  have hs := toMultiCircuit_spec bFinal accFinal
  refine ⟨mc, ⟨hs.1, ?_, fun a j => ?_⟩,
    fun h j => (hefFinal h j).retype _ (by rw [toMultiCircuit_get_output])⟩
  · have hoh := oh.2.1.2.1
    have hsy := sy.len_eq
    have hsx := sx.len_eq
    have hb0 : b0.gates.length = 0 := rfl
    have hsq : (w + 1) ^ 2 = (w + 1) * (w + 1) := Nat.pow_two (w + 1)
    have hlin : w + 1 ≤ (w + 1) * (w + 1) := Nat.le_mul_self (w + 1)
    rw [hs.2.1, hsq]; omega
  · rw [hs.2.2 a j, hevFinal a j]
    dsimp only [smash]; rw [natBit_two_pow]
    congr 1; apply propext; constructor
    · rintro ⟨t, _, h1, h2, h3⟩; rw [h2, h3, h1]
    · intro hjeq
      have hxle : bitLen (decodeEnv w a ⟨0, by omega⟩) ≤ w := bitLen_decodeBits_le _
      have hyle : bitLen (decodeEnv w a ⟨1, by omega⟩) ≤ w := bitLen_decodeBits_le _
      let px := bitLen (decodeEnv w a ⟨0, by omega⟩)
      let py := bitLen (decodeEnv w a ⟨1, by omega⟩)
      let t := px * (w + 1) + py
      have htlt : t < (w + 1) * (w + 1) := by
        have h1 : px * (w + 1) + (w + 1) ≤ (w + 1) * (w + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (w + 1) (by omega)
        omega
      have hdiv : t / (w + 1) = px := by
        dsimp only [t]; rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos w),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : t % (w + 1) = py := by
        dsimp only [t]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact ⟨t, htlt, by rw [hdiv, hmod]; exact hjeq.symm, hdiv.symm, hmod.symm⟩

end PNP.PV1ToExtendedFregeCore
