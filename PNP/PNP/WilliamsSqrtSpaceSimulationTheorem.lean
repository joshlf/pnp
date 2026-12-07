/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WilliamsCompGraphToTreeEvalCore
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.GCongr

/-!
# Space Accounting for Williams's Square-Root-Space Simulation

This module turns the reduction of `PNP.WilliamsCompGraphToTreeEvalCore` into explicit space
bounds for R. Ryan Williams's theorem `DTIME(t) ⊆ DSPACE(O(√(t log t)))` (*Simulating Time with
Square-Root Space*, STOC 2025; *J. ACM* 73(3), 2026), and compares the result with the
`O(t / log t)` bound of Hopcroft, Paul, and Valiant (1977).

All space quantities are closed-form natural-number expressions in an explicit accounting
model. The model charges for the candidate computation graph (`compGraphBits`), the
Cook–Mertz catalytic registers and recursion stack (`catBitDecompTotalBits`, imported from
`PNP.TreeEvalCatalyticSpace`), a workspace of two summaries for evaluating one phase
transition, and two counters. It is a bookkeeping model and not a Turing-machine
implementation of the evaluator.

1. **Summary width (Section 2).** A phase summary fits in
   `summaryBitsBound = O(k · b · log |Γ| + k log b + log |Q|)` bits (`labelBits_summary_le`),
   which is linear in `b` for a fixed machine (`summaryBitsBound_le`).
2. **Trade-off between block length and space (Section 3).** For every block length
   `1 ≤ b ≤ 2T`, the unpacked accounting (one field element per summary bit, which is what the
   published Cook–Mertz compiler uses) costs at most
   `C · (b + T / b + 1) · (log T + 1)` bits. The packed accounting (a register file of `O(L)`
   bits for `L`-bit summaries, as in the space bound stated by Cook and Mertz) costs at most
   `C' · (b + (T / b + 1) · (log T + 1))` bits (`williams_time_to_space_tradeoff`).
3. **Square-root bounds (Section 4).** Choosing `b = ⌊√T⌋ + 1` gives `O(√T · log T)` for the
   unpacked accounting (`williams_sqrt_space_unpacked`). Choosing
   `b = ⌊√(T (log T + 1))⌋ + 1` gives Williams's `O(√(T log T))` for the packed accounting
   (`williams_dtime_subset_sqrt_space`). Both theorems also certify that the evaluator
   computes the state of the machine.
4. **Comparison with Hopcroft–Paul–Valiant (Section 5).** Both bounds are eventually smaller
   than `T / (log T + 1)` by any constant factor (`williams_beats_hpv_t_over_log_t`,
   `unpacked_beats_hpv_t_over_log_t`), with the explicit threshold `T ≥ 2 ^ 140` for a strict
   gap (`williams_beats_hpv_explicit`).
5. **Connection to catalytic `TreeEval` (Section 6).** The unwound tree of height `B` needs
   only `2k + 2` catalytic registers, against `2kB + 1` for depth-first pebbling
   (`williams_treeEval_register_bridge`), and depth-first pebbling of the encoded tree
   needs at least `2T` clean bits (`pebbling_williams_tree_linear`), so the catalytic
   evaluation is what brings the space below `T`.
-/

namespace PNP.WilliamsSqrtSpaceSimulationTheorem

open PNP.WilliamsBlockRespectingTMCore
open PNP.WilliamsCompGraphToTreeEvalCore
open PNP.TreeEvalCatalyticSpace
open PNP.RangeAvoidanceAndNktAsymmetry (bitWidth)

/-! ## Section 1: Arithmetic Helpers -/

/-- `bitWidth n = ⌊log₂ n⌋ + 1`. -/
theorem bitWidth_eq (n : ℕ) : bitWidth n = Nat.log 2 n + 1 := rfl

/-- `bitWidth` is monotone. -/
theorem bitWidth_mono {m n : ℕ} (h : m ≤ n) : bitWidth m ≤ bitWidth n :=
  Nat.succ_le_succ (Nat.log_mono_right h)

/-- `bitWidth n ≤ n` for `n ≥ 1`. -/
theorem bitWidth_le_self {n : ℕ} (hn : 1 ≤ n) : bitWidth n ≤ n :=
  Nat.log_lt_self 2 (by omega)

/-- `bitWidth n ≤ n + 1` for every `n`. -/
theorem bitWidth_le_succ (n : ℕ) : bitWidth n ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    decide
  · have := bitWidth_le_self h
    omega

/-- `⌊log₂ (2n)⌋ = ⌊log₂ n⌋ + 1` for `n ≠ 0`. -/
theorem log2_two_mul {n : ℕ} (hn : n ≠ 0) : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
  rw [Nat.mul_comm]
  exact Nat.log_mul_base (by norm_num) hn

/-- `⌊log₂ (x y)⌋ ≤ ⌊log₂ x⌋ + ⌊log₂ y⌋ + 1` for nonzero `x, y`. -/
theorem log2_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Nat.log 2 (x * y) ≤ Nat.log 2 x + Nat.log 2 y + 1 := by
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) y
  have h3 : x * y < 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by
    calc x * y < 2 ^ (Nat.log 2 x).succ * 2 ^ (Nat.log 2 y).succ :=
          mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)
      _ = 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by
          rw [← pow_add]
          congr 1
          omega
  have := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero hx hy) h3
  omega

/-- Every prime is a prime modulus in the sense of `PNP.TreeEvalCatalyticSpace`. -/
theorem isPrimeModulus_of_prime {p : ℕ} (hp : p.Prime) : IsPrimeModulus p := by
  refine ⟨hp.two_le, fun a b ha hb h => ?_⟩
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1
  · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h1 ha)
  · exact Or.inr (Nat.eq_zero_of_dvd_of_lt h1 hb)

/-- **Bertrand's postulate in modulus form:** for every `n ≠ 0` there is a prime modulus `q`
with `n < q ≤ 2n`. -/
theorem exists_primeModulus (n : ℕ) (hn : n ≠ 0) :
    ∃ q, IsPrimeModulus q ∧ n < q ∧ q ≤ 2 * n := by
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  exact ⟨q, isPrimeModulus_of_prime hq, h1, h2⟩

/-- An exponential beats a fourth power: `K · (n + 1)^4 ≤ 2^n` once `n ≥ 5 (K + 12)`. -/
theorem mul_pow_four_le_two_pow (K n : ℕ) (h : 5 * (K + 12) ≤ n) : K * (n + 1) ^ 4 ≤ 2 ^ n := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 5 * m ≤ n ∧ n < 5 * m + 5 := ⟨n / 5, by omega, by omega⟩
  have hmK : K + 12 ≤ m := by omega
  have h1 : n + 1 ≤ 2 ^ (m + 3) := by
    have := Nat.lt_two_pow_self (n := m)
    rw [pow_add]
    omega
  have h2 : K ≤ 2 ^ (m - 12) :=
    le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega)))
  calc K * (n + 1) ^ 4 ≤ 2 ^ (m - 12) * (2 ^ (m + 3)) ^ 4 :=
        Nat.mul_le_mul h2 (Nat.pow_le_pow_left h1 4)
    _ = 2 ^ (5 * m) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hm1

/-! ## Section 2: Width of a Phase Summary -/

/-- Closed-form bound on the number of bits of a phase summary for `k` tapes, block length
`b`, `nQ` states, and `nΓ` tape symbols. -/
def summaryBitsBound (k b nQ nΓ : ℕ) : ℕ :=
  2 + (Nat.log 2 nQ + 1) + k * (Nat.log 2 (2 * b) + 1) + 2 * b * k * (Nat.log 2 nΓ + 1)

/-- **Summary width:** `labelBits (Summary k b Q Γ) ≤ summaryBitsBound k b |Q| |Γ|`. -/
theorem labelBits_summary_le {k : ℕ} {Q Γ : Type} [Fintype Q] [Fintype Γ] (b : ℕ) :
    labelBits (Summary k b Q Γ) ≤ summaryBitsBound k b (Fintype.card Q) (Fintype.card Γ) := by
  have hQ : Fintype.card Q ≤ 2 ^ (Nat.log 2 (Fintype.card Q) + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)
  have hB : 2 * b ≤ 2 ^ (Nat.log 2 (2 * b) + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)
  have hG : Fintype.card Γ ≤ 2 ^ (Nat.log 2 (Fintype.card Γ) + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)
  have hcard : Fintype.card (Summary k b Q Γ) ≤ 2 ^ (1 + (Nat.log 2 (Fintype.card Q) + 1) +
      k * (Nat.log 2 (2 * b) + 1) + 2 * b * k * (Nat.log 2 (Fintype.card Γ) + 1)) := by
    rw [card_summary]
    calc 2 * Fintype.card Q * (2 * b) ^ k * (Fintype.card Γ ^ (2 * b)) ^ k
        ≤ 2 * 2 ^ (Nat.log 2 (Fintype.card Q) + 1) * (2 ^ (Nat.log 2 (2 * b) + 1)) ^ k *
            ((2 ^ (Nat.log 2 (Fintype.card Γ) + 1)) ^ (2 * b)) ^ k := by gcongr
      _ = _ := by ring
  have := Nat.log_mono_right (b := 2) hcard
  rw [Nat.log_pow (by norm_num)] at this
  unfold labelBits summaryBitsBound
  omega

/-- The per-block constant in the summary width. -/
def summaryConst (k nQ nΓ : ℕ) : ℕ :=
  2 + (Nat.log 2 nQ + 1) + 2 * k + 2 * k * (Nat.log 2 nΓ + 1)

/-- **Summaries are linear in the block length:** `summaryBitsBound ≤ summaryConst · b`. -/
theorem summaryBitsBound_le (k b nQ nΓ : ℕ) (hb : 1 ≤ b) :
    summaryBitsBound k b nQ nΓ ≤ summaryConst k nQ nΓ * b := by
  unfold summaryBitsBound summaryConst
  have h1 : Nat.log 2 (2 * b) + 1 ≤ 2 * b := Nat.log_lt_self 2 (by omega)
  have h2 : k * (Nat.log 2 (2 * b) + 1) ≤ k * (2 * b) := Nat.mul_le_mul_left k h1
  nlinarith

/-- A phase summary of a machine with block length `b ≥ 1` uses at most `summaryConst · b`
bits. -/
theorem labelBits_summary_le_linear {k : ℕ} {Q Γ : Type} [Fintype Q] [Fintype Γ] {b : ℕ}
    (hb : 1 ≤ b) :
    labelBits (Summary k b Q Γ) ≤ summaryConst k (Fintype.card Q) (Fintype.card Γ) * b :=
  le_trans (labelBits_summary_le b) (summaryBitsBound_le k b _ _ hb)

/-! ## Section 3: The Space Accounting Model and the Block-Length Trade-Off -/

/-- **Unpacked space accounting** for `B` phases, `L`-bit summaries, and prime modulus `q`:
candidate graph, Cook–Mertz catalytic registers with recursion stack and clean output bit
(`catBitDecompTotalBits`, one field element per summary bit), a workspace of two summaries
for evaluating one phase transition, an output-bit counter, and a phase counter. -/
def unpackedTotalBits (k B L q : ℕ) : ℕ :=
  compGraphBits k B + catBitDecompTotalBits (2 * k + 1) B L q + 2 * L + bitWidth L + bitWidth B

/-- **Packed space accounting:** as `unpackedTotalBits`, but with the catalytic register file
charged `2 (2k + 1) L` bits, which is the register cost in the space bound stated by Cook and
Mertz. -/
def packedTotalBits (k B L : ℕ) : ℕ :=
  compGraphBits k B + 2 * (2 * k + 1) * L +
    catCleanStackBits ((2 * k + 1) * L) B ((2 * k + 1) * L) + 3 * L + bitWidth L + bitWidth B

/-- Explicit constant of the unpacked trade-off. -/
def unpackedConst (k nQ nΓ : ℕ) : ℕ :=
  (4 * k + 10) * (summaryConst k nQ nΓ + 1) *
    (Nat.log 2 ((2 * k + 1) * summaryConst k nQ nΓ) + 4)

/-- Explicit constant of the packed trade-off. -/
def packedConst (k nQ nΓ : ℕ) : ℕ :=
  (6 * k + 11) * (summaryConst k nQ nΓ + 1) *
    (Nat.log 2 ((2 * k + 1) * summaryConst k nQ nΓ) + 4)

/-- Width bounds shared by both accountings: field-element width and graph bits are
`O(log T)` per item. -/
theorem width_bounds {k b T B L CL : ℕ} (hT : 1 ≤ T) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * T)
    (hB : B ≤ T / b + 1) (hL1 : 1 ≤ L) (hL : L ≤ CL * b) :
    bitWidth (2 * ((2 * k + 1) * L)) ≤ Nat.log 2 ((2 * k + 1) * CL) + Nat.log 2 T + 4 ∧
      compGraphBits k B ≤ 2 * k * B * (Nat.log 2 ((2 * k + 1) * CL) + Nat.log 2 T + 4) := by
  have hCL : CL ≠ 0 := by
    rintro rfl
    simp at hL
    omega
  have hD : (2 * k + 1) * L ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  constructor
  · rw [bitWidth_eq, log2_two_mul hD]
    have h1 : Nat.log 2 ((2 * k + 1) * L) ≤ Nat.log 2 ((2 * k + 1) * CL * b) :=
      Nat.log_mono_right (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hL)
    have h2 := log2_mul_le (x := (2 * k + 1) * CL) (y := b) (Nat.mul_ne_zero (by omega) hCL)
      (by omega)
    have h3 : Nat.log 2 b ≤ Nat.log 2 T + 1 := by
      rw [← log2_two_mul (by omega)]
      exact Nat.log_mono_right hb2
    omega
  · refine le_trans (compGraphBits_le k B) (Nat.mul_le_mul_left _ ?_)
    have hdiv : T / b ≤ T := Nat.div_le_self T b
    have h4 : Nat.log 2 (B + 2) ≤ Nat.log 2 (2 * (2 * T)) := Nat.log_mono_right (by omega)
    rw [log2_two_mul (by omega), log2_two_mul (by omega)] at h4
    omega

/-- Summation step of the unpacked accounting: seven terms, each bounded by a multiple of `Y`,
add up to at most `(4k + 10) Y`. -/
theorem unpacked_sum_le {G F L E bL bB k Y : ℕ} (t1 : G ≤ 2 * k * Y) (t2 : F ≤ 4 * Y)
    (t3 : E ≤ (2 * k + 1) * Y) (t4 : L ≤ Y) (t5 : bL ≤ Y) (t6 : bB ≤ Y) :
    G + (F + L + E) + 2 * L + bL + bB ≤ (4 * k + 10) * Y := by
  have e1 : (4 * k + 10) * Y = 2 * k * Y + 4 * Y + (2 * k + 1) * Y + 5 * Y := by ring
  omega

/-- Summation step of the packed accounting: six terms, each bounded by a multiple of `Y`, add
up to at most `(6k + 11) Y`. -/
theorem packed_sum_le {G R F L bL bB k Y : ℕ} (t1 : G ≤ 2 * k * Y)
    (t2 : R ≤ 2 * (2 * k + 1) * Y) (t3 : F ≤ 4 * Y) (t4 : L ≤ Y) (t5 : bL ≤ Y) (t6 : bB ≤ Y) :
    G + R + F + 3 * L + bL + bB ≤ (6 * k + 11) * Y := by
  have e1 : (6 * k + 11) * Y = 2 * k * Y + 2 * (2 * k + 1) * Y + 4 * Y + 5 * Y := by ring
  omega

/-- The Cook–Mertz frame width for `D ≥ 1` is at most `3 · bitWidth (2D) + 1`. -/
theorem catFrameBits_le {D W : ℕ} (hD : 1 ≤ D) (hw : bitWidth (2 * D) ≤ W) :
    catFrameBits D D ≤ 3 * W + 1 := by
  unfold catFrameBits
  have h1 := bitWidth_mono (show D ≤ 2 * D by omega)
  have h2 := bitWidth_mono (show D + 1 ≤ 2 * D by omega)
  omega

/-- `κ + λ + 4 ≤ (κ + 4)(λ + 1)`. -/
theorem add_four_le_mul (κ lam : ℕ) : κ + lam + 4 ≤ (κ + 4) * (lam + 1) := by
  have h : lam ≤ (κ + 4) * lam := Nat.le_mul_of_pos_left lam (by omega)
  have e : (κ + 4) * (lam + 1) = (κ + 4) * lam + (κ + 4) := by ring
  omega

/-- **Unpacked accounting bound:** `unpackedTotalBits ≤ C · (b + B) · (log T + 1)` with an
explicit constant depending only on `k` and the summary constant `CL`. -/
theorem unpackedTotalBits_le {k b T B L CL q : ℕ} (hT : 1 ≤ T) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * T)
    (hB : B ≤ T / b + 1) (hL1 : 1 ≤ L) (hL : L ≤ CL * b) (hq : q ≤ 2 * ((2 * k + 1) * L)) :
    unpackedTotalBits k B L q ≤
      (4 * k + 10) * (CL + 1) * (Nat.log 2 ((2 * k + 1) * CL) + 4) *
        ((b + B) * (Nat.log 2 T + 1)) := by
  obtain ⟨hw, hg⟩ := width_bounds (k := k) hT hb1 hb2 hB hL1 hL
  generalize Nat.log 2 ((2 * k + 1) * CL) = κ at hw hg ⊢
  generalize Nat.log 2 T = lam at hw hg ⊢
  generalize hWdef : κ + lam + 4 = W at hw hg
  have hD1 : 1 ≤ (2 * k + 1) * L := Nat.mul_pos (by omega) hL1
  have hframe := catFrameBits_le hD1 hw
  have hqw : bitWidth (q - 1) ≤ W := le_trans (bitWidth_mono (by omega)) hw
  have hbwL := bitWidth_le_self hL1
  have hbwB := bitWidth_le_succ B
  have hW1 : 1 ≤ W := by omega
  generalize hXdef : (b + B) * W = X
  have hBW : B * W ≤ X := hXdef ▸ Nat.mul_le_mul_right W (by omega)
  have hbW : b * W ≤ X := hXdef ▸ Nat.mul_le_mul_right W (by omega)
  have hB1 : B ≤ B * W := Nat.le_mul_of_pos_right B hW1
  have hb1' : b ≤ b * W := Nat.le_mul_of_pos_right b hW1
  generalize hYdef : (CL + 1) * X = Y
  have hXY : X ≤ Y := hYdef ▸ Nat.le_mul_of_pos_left X (by omega)
  have hCLY : CL * b ≤ Y :=
    hYdef ▸ Nat.mul_le_mul (by omega) (le_trans hb1' hbW)
  have hCLbW : CL * (b * W) ≤ Y := hYdef ▸ Nat.mul_le_mul (by omega) hbW
  have t1 : compGraphBits k B ≤ 2 * k * Y := by
    refine le_trans hg ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans hBW hXY)
  have t2 : B * catFrameBits ((2 * k + 1) * L) ((2 * k + 1) * L) ≤ 4 * Y := by
    have e : B * (3 * W + 1) = 3 * (B * W) + B := by ring
    calc B * catFrameBits ((2 * k + 1) * L) ((2 * k + 1) * L) ≤ B * (3 * W + 1) :=
          Nat.mul_le_mul_left B hframe
      _ ≤ 4 * Y := by omega
  have t3 : (2 * k + 1) * L * bitWidth (q - 1) ≤ (2 * k + 1) * Y := by
    calc (2 * k + 1) * L * bitWidth (q - 1) ≤ (2 * k + 1) * (CL * b) * W :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hqw
      _ = (2 * k + 1) * (CL * (b * W)) := by ring
      _ ≤ (2 * k + 1) * Y := Nat.mul_le_mul_left _ hCLbW
  have t4 : L ≤ Y := le_trans hL hCLY
  have hXsum : X = b * W + B * W := by rw [← hXdef]; ring
  have t6 : bitWidth B ≤ Y := by omega
  have hsum : unpackedTotalBits k B L q ≤ (4 * k + 10) * Y := by
    unfold unpackedTotalBits catBitDecompTotalBits catCleanStackBits
    exact unpacked_sum_le t1 t2 t3 t4 (by omega) t6
  have hWle : W ≤ (κ + 4) * (lam + 1) := hWdef ▸ add_four_le_mul κ lam
  calc unpackedTotalBits k B L q ≤ (4 * k + 10) * Y := hsum
    _ = (4 * k + 10) * (CL + 1) * ((b + B) * W) := by rw [← hYdef, ← hXdef]; ring
    _ ≤ (4 * k + 10) * (CL + 1) * ((b + B) * ((κ + 4) * (lam + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWle)
    _ = (4 * k + 10) * (CL + 1) * (κ + 4) * ((b + B) * (lam + 1)) := by ring

/-- **Packed accounting bound:** `packedTotalBits ≤ C' · (b + B · (log T + 1))`. -/
theorem packedTotalBits_le {k b T B L CL : ℕ} (hT : 1 ≤ T) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * T)
    (hB : B ≤ T / b + 1) (hL1 : 1 ≤ L) (hL : L ≤ CL * b) :
    packedTotalBits k B L ≤
      (6 * k + 11) * (CL + 1) * (Nat.log 2 ((2 * k + 1) * CL) + 4) *
        (b + B * (Nat.log 2 T + 1)) := by
  obtain ⟨hw, hg⟩ := width_bounds (k := k) hT hb1 hb2 hB hL1 hL
  generalize Nat.log 2 ((2 * k + 1) * CL) = κ at hw hg ⊢
  generalize Nat.log 2 T = lam at hw hg ⊢
  generalize hWdef : κ + lam + 4 = W at hw hg
  have hD1 : 1 ≤ (2 * k + 1) * L := Nat.mul_pos (by omega) hL1
  have hframe := catFrameBits_le hD1 hw
  have hbwL := bitWidth_le_self hL1
  have hbwB := bitWidth_le_succ B
  have hW1 : 1 ≤ W := by omega
  have hB1 : B ≤ B * W := Nat.le_mul_of_pos_right B hW1
  generalize hXdef : b + B * W = X
  generalize hYdef : (CL + 1) * X = Y
  have hXY : X ≤ Y := hYdef ▸ Nat.le_mul_of_pos_left X (by omega)
  have hCLY : CL * b ≤ Y := hYdef ▸ Nat.mul_le_mul (by omega) (by omega)
  have t1 : compGraphBits k B ≤ 2 * k * Y := by
    refine le_trans hg ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (by omega) hXY)
  have t2 : 2 * (2 * k + 1) * L ≤ 2 * (2 * k + 1) * Y :=
    Nat.mul_le_mul_left _ (le_trans hL hCLY)
  have t3 : B * catFrameBits ((2 * k + 1) * L) ((2 * k + 1) * L) ≤ 4 * Y := by
    have e : B * (3 * W + 1) = 3 * (B * W) + B := by ring
    have := Nat.mul_le_mul_left B hframe
    omega
  have t4 : L ≤ Y := le_trans hL hCLY
  have t6 : bitWidth B ≤ Y := by omega
  have hsum : packedTotalBits k B L ≤ (6 * k + 11) * Y := by
    unfold packedTotalBits catCleanStackBits
    exact packed_sum_le t1 t2 t3 t4 (by omega) t6
  have hWle : W ≤ (κ + 4) * (lam + 1) := hWdef ▸ add_four_le_mul κ lam
  have hX : X ≤ (κ + 4) * (b + B * (lam + 1)) := by
    have h1 : B * W ≤ B * ((κ + 4) * (lam + 1)) := Nat.mul_le_mul_left B hWle
    have h2 : b ≤ (κ + 4) * b := Nat.le_mul_of_pos_left b (by omega)
    have e : (κ + 4) * (b + B * (lam + 1)) = (κ + 4) * b + B * ((κ + 4) * (lam + 1)) := by ring
    omega
  calc packedTotalBits k B L ≤ (6 * k + 11) * Y := hsum
    _ = (6 * k + 11) * ((CL + 1) * X) := by rw [← hYdef]
    _ ≤ (6 * k + 11) * ((CL + 1) * ((κ + 4) * (b + B * (lam + 1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)
    _ = (6 * k + 11) * (CL + 1) * (κ + 4) * (b + B * (lam + 1)) := by ring

variable {k : ℕ} {Q Γ : Type}

/-- **Theorem 1 (trade-off between block length and space).** Let `M` be a `k`-tape machine
with finite state set and alphabet, let `T ≥ 1`, and let `1 ≤ b ≤ 2T`. With `B = ⌈T / b⌉`
phases and `L`-bit summaries:

1. Williams's evaluator computes the state of `M` on input `x` after `B · b ≥ T` steps;
2. there is a prime modulus `q` with `(2k + 1) L < q ≤ 2 (2k + 1) L`, for which every output
   bit is computed catalytically by `williams_catalytic_root_bit`;
3. the unpacked accounting costs at most `unpackedConst · (b + T / b + 1) · (log T + 1)`
   bits;
4. the packed accounting costs at most `packedConst · (b + (T / b + 1) · (log T + 1))`
   bits. -/
theorem williams_time_to_space_tradeoff [Fintype Q] [Fintype Γ] (M : MultiTapeTM k Q Γ)
    (x : List Γ) {T b : ℕ} (hT : 1 ≤ T) (hb : 0 < b) (hb2 : b ≤ 2 * T) :
    williamsEval M (M.initConfig x) hb (blocksFor T b) =
        (M.run (M.initConfig x) (blocksFor T b * b)).state ∧
      ∃ q, IsPrimeModulus q ∧ (2 * k + 1) * labelBits (Summary k b Q Γ) < q ∧
        q ≤ 2 * ((2 * k + 1) * labelBits (Summary k b Q Γ)) ∧
        unpackedTotalBits k (blocksFor T b) (labelBits (Summary k b Q Γ)) q ≤
          unpackedConst k (Fintype.card Q) (Fintype.card Γ) *
            ((b + T / b + 1) * (Nat.log 2 T + 1)) ∧
        packedTotalBits k (blocksFor T b) (labelBits (Summary k b Q Γ)) ≤
          packedConst k (Fintype.card Q) (Fintype.card Γ) *
            (b + (T / b + 1) * (Nat.log 2 T + 1)) := by
  have hL1 : 1 ≤ labelBits (Summary k b Q Γ) := Nat.succ_pos _
  have hL := labelBits_summary_le_linear (k := k) (Q := Q) (Γ := Γ) hb
  have hB := blocksFor_le (T := T) hb
  obtain ⟨q, hq, hq1, hq2⟩ := exists_primeModulus ((2 * k + 1) * labelBits (Summary k b Q Γ))
    (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨williamsEval_eq M _ hb (fun _ => rfl) (one_le_blocksFor hb hT), q, hq, hq1, hq2, ?_, ?_⟩
  · refine le_trans (unpackedTotalBits_le hT hb hb2 hB hL1 hL hq2) ?_
    unfold unpackedConst
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
    omega
  · refine le_trans (packedTotalBits_le hT hb hb2 hB hL1 hL) ?_
    unfold packedConst
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _)

/-! ## Section 4: Square-Root Space Bounds -/

/-- Williams's block length `⌊√(T (log T + 1))⌋ + 1`. -/
def williamsBlock (T : ℕ) : ℕ := Nat.sqrt (T * (Nat.log 2 T + 1)) + 1

/-- Williams's space bound `⌊√(T (log T + 1))⌋ + 1`, the same quantity as the block length. -/
def williamsSqrtSpace (T : ℕ) : ℕ := Nat.sqrt (T * (Nat.log 2 T + 1)) + 1

/-- Williams's block length is positive. -/
theorem williamsBlock_pos (T : ℕ) : 0 < williamsBlock T := Nat.succ_pos _

/-- The block length `⌊√T⌋ + 1` used for the unpacked accounting. -/
def sqrtBlock (T : ℕ) : ℕ := Nat.sqrt T + 1

/-- The block length `⌊√T⌋ + 1` is positive. -/
theorem sqrtBlock_pos (T : ℕ) : 0 < sqrtBlock T := Nat.succ_pos _

/-- `⌊log₂ T⌋ + 1 ≤ T` for `T ≥ 1`. -/
theorem log2_succ_le_self {T : ℕ} (hT : 1 ≤ T) : Nat.log 2 T + 1 ≤ T :=
  Nat.log_lt_self 2 (by omega)

/-- Williams's block length is at most `T + 1`. -/
theorem williamsBlock_le {T : ℕ} (hT : 1 ≤ T) : williamsBlock T ≤ T + 1 := by
  unfold williamsBlock
  have h := log2_succ_le_self hT
  have : Nat.sqrt (T * (Nat.log 2 T + 1)) ≤ T := by
    have h2 := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left T h)
    rwa [Nat.sqrt_eq] at h2
  omega

/-- The packed space formula at Williams's block length is at most three block lengths:
`b + (T / b + 1) (log T + 1) ≤ 3 b` for `b = ⌊√(T (log T + 1))⌋ + 1`. -/
theorem packed_formula_at_williamsBlock {T : ℕ} (hT : 1 ≤ T) :
    williamsBlock T + (T / williamsBlock T + 1) * (Nat.log 2 T + 1) ≤ 3 * williamsBlock T := by
  set lam := Nat.log 2 T
  set s := Nat.sqrt (T * (lam + 1))
  have hb : williamsBlock T = s + 1 := rfl
  rw [hb]
  have hlt : T * (lam + 1) < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hdiv : T / (s + 1) * (s + 1) ≤ T := Nat.div_mul_le_self T (s + 1)
  have h1 : T / (s + 1) * (lam + 1) < s + 1 := by
    have : T / (s + 1) * (lam + 1) * (s + 1) < (s + 1) * (s + 1) := by
      calc T / (s + 1) * (lam + 1) * (s + 1) = T / (s + 1) * (s + 1) * (lam + 1) := by ring
        _ ≤ T * (lam + 1) := Nat.mul_le_mul_right _ hdiv
        _ < (s + 1) * (s + 1) := hlt
    exact Nat.lt_of_mul_lt_mul_right this
  have h2 : lam + 1 ≤ s := by
    have hle : (lam + 1) * (lam + 1) ≤ T * (lam + 1) :=
      Nat.mul_le_mul_right _ (log2_succ_le_self hT)
    have := Nat.sqrt_le_sqrt hle
    rwa [Nat.sqrt_eq] at this
  nlinarith

/-- **Theorem 2 (Williams: `DTIME(t) ⊆ DSPACE(O(√(t log t)))`, packed accounting).** For every
`k`-tape machine `M` with finite state set and alphabet and every `T ≥ 1`, at block length
`b = ⌊√(T (log T + 1))⌋ + 1` Williams's evaluator computes the state of `M` after
`⌈T / b⌉ · b ≥ T` steps, and the packed accounting costs at most
`3 · packedConst · (⌊√(T (log T + 1))⌋ + 1)` bits. -/
theorem williams_dtime_subset_sqrt_space [Fintype Q] [Fintype Γ] (M : MultiTapeTM k Q Γ)
    (x : List Γ) {T : ℕ} (hT : 1 ≤ T) :
    williamsEval M (M.initConfig x) (williamsBlock_pos T) (blocksFor T (williamsBlock T)) =
        (M.run (M.initConfig x) (blocksFor T (williamsBlock T) * williamsBlock T)).state ∧
      packedTotalBits k (blocksFor T (williamsBlock T))
          (labelBits (Summary k (williamsBlock T) Q Γ)) ≤
        3 * packedConst k (Fintype.card Q) (Fintype.card Γ) * williamsSqrtSpace T := by
  have hb2 : williamsBlock T ≤ 2 * T := by
    have := williamsBlock_le hT
    omega
  obtain ⟨heval, _, _, _, _, _, hpacked⟩ :=
    williams_time_to_space_tradeoff M x hT (williamsBlock_pos T) hb2
  refine ⟨heval, le_trans hpacked ?_⟩
  rw [Nat.mul_comm 3, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (packed_formula_at_williamsBlock hT)

/-- **Square-root bound for the unpacked accounting.** At block length `b = ⌊√T⌋ + 1`, the
evaluator computes the state of `M` after `⌈T / b⌉ · b ≥ T` steps, and for some prime modulus
`q` admissible for `williams_catalytic_root_bit` the unpacked accounting costs at most
`2 · unpackedConst · (⌊√T⌋ + 1) · (log T + 1)` bits, that is, `O(√T · log T)`. -/
theorem williams_sqrt_space_unpacked [Fintype Q] [Fintype Γ] (M : MultiTapeTM k Q Γ)
    (x : List Γ) {T : ℕ} (hT : 1 ≤ T) :
    williamsEval M (M.initConfig x) (sqrtBlock_pos T) (blocksFor T (sqrtBlock T)) =
        (M.run (M.initConfig x) (blocksFor T (sqrtBlock T) * sqrtBlock T)).state ∧
      ∃ q, IsPrimeModulus q ∧ (2 * k + 1) * labelBits (Summary k (sqrtBlock T) Q Γ) < q ∧
        unpackedTotalBits k (blocksFor T (sqrtBlock T))
            (labelBits (Summary k (sqrtBlock T) Q Γ)) q ≤
          2 * unpackedConst k (Fintype.card Q) (Fintype.card Γ) *
            (sqrtBlock T * (Nat.log 2 T + 1)) := by
  have hs : Nat.sqrt T ≤ T := Nat.sqrt_le_self T
  have hb2 : sqrtBlock T ≤ 2 * T := by
    unfold sqrtBlock
    omega
  obtain ⟨heval, q, hq, hq1, _, hunp, _⟩ :=
    williams_time_to_space_tradeoff (k := k) (Q := Q) (Γ := Γ) M x hT (sqrtBlock_pos T) hb2
  refine ⟨heval, q, hq, hq1, le_trans hunp ?_⟩
  have hdiv : T / sqrtBlock T ≤ Nat.sqrt T := by
    have hlt := Nat.lt_succ_sqrt T
    have : T / sqrtBlock T < Nat.sqrt T + 1 :=
      (Nat.div_lt_iff_lt_mul (sqrtBlock_pos T)).mpr hlt
    omega
  have hsum : sqrtBlock T + T / sqrtBlock T + 1 ≤ 2 * sqrtBlock T := by
    unfold sqrtBlock at hdiv ⊢
    omega
  calc unpackedConst k (Fintype.card Q) (Fintype.card Γ) *
        ((sqrtBlock T + T / sqrtBlock T + 1) * (Nat.log 2 T + 1))
      ≤ unpackedConst k (Fintype.card Q) (Fintype.card Γ) *
          ((2 * sqrtBlock T) * (Nat.log 2 T + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsum)
    _ = 2 * unpackedConst k (Fintype.card Q) (Fintype.card Γ) *
          (sqrtBlock T * (Nat.log 2 T + 1)) := by ring

/-- **Correctness for halting machines at Williams's block length:** if `M` halts on `x` by
time `T ≥ 1`, Williams's evaluator at block length `⌊√(T (log T + 1))⌋ + 1` accepts exactly
when `M` accepts. -/
theorem williams_decides_halting [Fintype Q] [Fintype Γ] (M : MultiTapeTM k Q Γ)
    (acc : Q → Bool) (x : List Γ) {T : ℕ} (hT : 1 ≤ T)
    (hhalt : M.Halted (M.run (M.initConfig x) T)) :
    williamsAccepts M acc x (williamsBlock_pos T) T = acc (M.run (M.initConfig x) T).state :=
  williamsAccepts_eq M acc x _ hT hhalt

/-! ## Section 5: Comparison with Hopcroft–Paul–Valiant -/

/-- The Hopcroft–Paul–Valiant space bound `T / (log T + 1)`. -/
def hpvSpace (T : ℕ) : ℕ := T / (Nat.log 2 T + 1)

/-- Eventually `4c² (log T + 1)^4 ≤ T`. -/
theorem four_c_sq_log_pow_le (c : ℕ) {T : ℕ} (hT : 2 ^ (5 * (4 * c ^ 2 + 12)) ≤ T) :
    4 * c ^ 2 * (Nat.log 2 T + 1) ^ 4 ≤ T := by
  have hlog : 5 * (4 * c ^ 2 + 12) ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by norm_num) hT
  have hT0 : T ≠ 0 := by
    have := Nat.one_le_two_pow (n := 5 * (4 * c ^ 2 + 12))
    omega
  exact le_trans (mul_pow_four_le_two_pow _ _ hlog) (Nat.pow_log_le_self 2 hT0)

/-- From `T ≥ 2 ^ (5 (4c² + 12))` on, `c · (⌊√(T (log T + 1))⌋ + 1) · (log T + 1) ≤ T`. -/
theorem williams_space_mul_log_le (c : ℕ) {T : ℕ} (hT : 2 ^ (5 * (4 * c ^ 2 + 12)) ≤ T) :
    c * williamsSqrtSpace T * (Nat.log 2 T + 1) ≤ T := by
  have hK := four_c_sq_log_pow_le c hT
  have hT1 : 1 ≤ T := le_trans Nat.one_le_two_pow hT
  have hs1 : 1 ≤ Nat.sqrt (T * (Nat.log 2 T + 1)) :=
    Nat.sqrt_pos.mpr (Nat.mul_pos hT1 (Nat.succ_pos _))
  have hss := Nat.sqrt_le (T * (Nat.log 2 T + 1))
  unfold williamsSqrtSpace
  generalize Nat.sqrt (T * (Nat.log 2 T + 1)) = s at hs1 hss ⊢
  generalize Nat.log 2 T = lam at hK hss ⊢
  have hcube : (lam + 1) ^ 3 ≤ (lam + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have hx : 2 * c * s * (lam + 1) ≤ T := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc 2 * c * s * (lam + 1) * (2 * c * s * (lam + 1))
        = 4 * c ^ 2 * (lam + 1) ^ 2 * (s * s) := by ring
      _ ≤ 4 * c ^ 2 * (lam + 1) ^ 2 * (T * (lam + 1)) := Nat.mul_le_mul_left _ hss
      _ = T * (4 * c ^ 2 * (lam + 1) ^ 3) := by ring
      _ ≤ T * T := Nat.mul_le_mul_left T (le_trans (Nat.mul_le_mul_left _ hcube) hK)
  have e : c * (2 * s) * (lam + 1) = 2 * c * s * (lam + 1) := by ring
  have h2 : c * (s + 1) * (lam + 1) ≤ c * (2 * s) * (lam + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  omega

/-- **Corollary 3 (Williams beats Hopcroft–Paul–Valiant).** For every constant `c`, from
`T₀ = 2 ^ (5 (4c² + 12))` on, `c` times Williams's space bound is at most the
Hopcroft–Paul–Valiant bound: `√(T log T) = o(T / log T)`. -/
theorem williams_beats_hpv_t_over_log_t (c : ℕ) :
    ∃ T₀, ∀ T ≥ T₀, c * williamsSqrtSpace T ≤ hpvSpace T :=
  ⟨2 ^ (5 * (4 * c ^ 2 + 12)), fun _ hT =>
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (williams_space_mul_log_le c hT)⟩

/-- **Explicit strict gap:** for every `T ≥ 2 ^ 140`, Williams's space bound is strictly smaller
than the Hopcroft–Paul–Valiant bound. -/
theorem williams_beats_hpv_explicit {T : ℕ} (hT : 2 ^ 140 ≤ T) :
    williamsSqrtSpace T < hpvSpace T := by
  have hT' : 2 ^ (5 * (4 * 2 ^ 2 + 12)) ≤ T := by norm_num; exact hT
  have h := (Nat.le_div_iff_mul_le (by omega : 0 < Nat.log 2 T + 1)).mpr
    (williams_space_mul_log_le 2 hT')
  have hpos : 1 ≤ williamsSqrtSpace T := Nat.succ_pos _
  unfold hpvSpace
  omega

/-- **The unpacked bound also beats Hopcroft–Paul–Valiant:** for every constant `c`,
eventually `c · (⌊√T⌋ + 1) · (log T + 1) ≤ T / (log T + 1)`, so `√T · log T = o(T / log T)`. -/
theorem unpacked_beats_hpv_t_over_log_t (c : ℕ) :
    ∃ T₀, ∀ T ≥ T₀, c * ((Nat.sqrt T + 1) * (Nat.log 2 T + 1)) ≤ hpvSpace T := by
  refine ⟨2 ^ (5 * (4 * c ^ 2 + 12)), fun T hT => ?_⟩
  have hK := four_c_sq_log_pow_le c hT
  set lam := Nat.log 2 T
  set u := Nat.sqrt T
  have hT1 : 1 ≤ T := le_trans Nat.one_le_two_pow hT
  have hu1 : 1 ≤ u := Nat.sqrt_pos.mpr hT1
  have huu : u * u ≤ T := Nat.sqrt_le T
  have hx : 2 * c * u * (lam + 1) ^ 2 ≤ T := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc 2 * c * u * (lam + 1) ^ 2 * (2 * c * u * (lam + 1) ^ 2)
        = 4 * c ^ 2 * (lam + 1) ^ 4 * (u * u) := by ring
      _ ≤ 4 * c ^ 2 * (lam + 1) ^ 4 * T := Nat.mul_le_mul_left _ huu
      _ ≤ T * T := by rw [Nat.mul_comm _ T]; exact Nat.mul_le_mul_left T hK
  unfold hpvSpace
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  calc c * ((u + 1) * (lam + 1)) * (lam + 1) ≤ c * ((2 * u) * (lam + 1)) * (lam + 1) := by
        gcongr
        omega
    _ = 2 * c * u * (lam + 1) ^ 2 := by ring
    _ ≤ T := hx

/-! ## Section 6: Connection to Catalytic `TreeEval` -/

/-- **Register count of the unwound tree:** for `k ≥ 1` tapes and `B ≥ 2` phases, Cook–Mertz
evaluation of the height-`B`, fan-in-`(2k + 1)` tree uses `2k + 2` registers, independent of
`B`, against `2kB + 1` registers for depth-first pebbling. -/
theorem williams_treeEval_register_bridge (k B : ℕ) (hk : 1 ≤ k) (hB : 2 ≤ B) :
    catPolyRegCount (2 * k + 1) < pebbleRegs (2 * k + 1) B :=
  catalytic_beats_pebble_regs (2 * k + 1) B (Or.inr ⟨by omega, hB⟩)

/-- For at least two tape symbols, at least one state, `k ≥ 1`, and `b ≥ 1`, a summary needs
more than `2b` bits. -/
theorem two_mul_lt_labelBits [Fintype Q] [Fintype Γ] {b : ℕ} (hk : 1 ≤ k)
    (hQ : 1 ≤ Fintype.card Q) (hΓ : 2 ≤ Fintype.card Γ) (hb : 1 ≤ b) :
    2 * b < labelBits (Summary k b Q Γ) := by
  have hcard : 2 ^ (2 * b) ≤ Fintype.card (Summary k b Q Γ) := by
    rw [card_summary]
    have h1 : 2 ^ (2 * b) ≤ (Fintype.card Γ ^ (2 * b)) ^ k :=
      le_trans (Nat.pow_le_pow_left hΓ _) (Nat.le_self_pow (by omega) _)
    have h2 : 1 ≤ 2 * Fintype.card Q * (2 * b) ^ k :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) hQ) (Nat.one_le_pow k (2 * b) (by omega))
    calc 2 ^ (2 * b) ≤ (Fintype.card Γ ^ (2 * b)) ^ k := h1
      _ = 1 * (Fintype.card Γ ^ (2 * b)) ^ k := (Nat.one_mul _).symm
      _ ≤ 2 * Fintype.card Q * (2 * b) ^ k * (Fintype.card Γ ^ (2 * b)) ^ k :=
          Nat.mul_le_mul_right _ h2
  have := Nat.le_log_of_pow_le (by norm_num) hcard
  unfold labelBits
  omega

/-- **Depth-first pebbling is linear in `T`:** for `k ≥ 1`, at least one state, at least two
tape symbols, and `1 ≤ b`, depth-first pebbling of the encoded unwound tree with
`B = ⌈T / b⌉` phases needs at least `2T` clean bits. The catalytic evaluation of
`williams_catalytic_root_bit` is therefore what brings Williams's space below `T`. -/
theorem pebbling_williams_tree_linear [Fintype Q] [Fintype Γ] {b T : ℕ} (hk : 1 ≤ k)
    (hQ : 1 ≤ Fintype.card Q) (hΓ : 2 ≤ Fintype.card Γ) (hb : 0 < b) :
    2 * T ≤ pebbleCleanBits (2 * k + 1) (blocksFor T b) (labelBits (Summary k b Q Γ)) := by
  have hL := two_mul_lt_labelBits (k := k) (Q := Q) (Γ := Γ) hk hQ hΓ hb
  have hTB := le_blocksFor_mul (T := T) hb
  unfold pebbleCleanBits pebbleRegs
  have h1 : blocksFor T b ≤ blocksFor T b * (2 * k + 1 - 1) + 1 := by
    have : 1 ≤ 2 * k + 1 - 1 := by omega
    nlinarith
  calc 2 * T ≤ blocksFor T b * (2 * b) := by nlinarith
    _ ≤ (blocksFor T b * (2 * k + 1 - 1) + 1) * labelBits (Summary k b Q Γ) :=
        Nat.mul_le_mul h1 (le_of_lt hL)

end PNP.WilliamsSqrtSpaceSimulationTheorem
