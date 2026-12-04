/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HPV77SublinearPebbleStrategyCore
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hopcroft–Paul–Valiant (1977) `DTIME(T) ⊆ DSPACE(T / log T)` Simulation Theorem

This module proves the flagship time-versus-space simulation theorem of John Hopcroft,
Wolfgang Paul, and Leslie Valiant, *On Time Versus Space*, *Journal of the ACM*
**24**(2):332–337 (1977), `doi:10.1145/322003.322015` (FOCS 1975, `doi:10.1109/sfcs.1975.23`):
every `T`-step computation of a deterministic `k`-tape Turing machine can be simulated in
space `O(T / log₂ T)` bits.

The module is organized into three sections:

1. **Exact HPV77 Parameter Balance & Bit-Space Accounting (Section 1):**
   Setting block length `b = max 1 (Nat.log 2 T)` and phase count `B = ⌈T / b⌉ ≈ T / log₂ T`:
   - The relative head-motion table (`RelativeShiftTable k B`) uses `2 * k * B = O(T / log₂ T)`
     bits (avoiding the `log B` factor of absolute block tables!).
   - Each pebbled phase summary (`PhaseSummary k b Q Γ`) uses `O(b) = O(log₂ T)` bits, and the
     M2 HPV77 black-pebbling theorem pebbles the in-degree-`(2 * k + 1)` computation DAG with at
     most `O(B / log₂ B)` pebbles, so active pebble storage uses
     `O((B / log₂ B) · b) = O(T / log₂ T)` bits!
   - Intra-block simulation workspace uses `O(b) = O(log₂ T)` bits, and the `3/4`-shrinking
     recursive pebbler stack uses `O((log₂ T)^2)` bits.
   All four components sum to `hpv77TotalSpaceBits k Q Γ T ≤ hpvSpaceConst k Q Γ * (T / log₂ T)`.
2. **Soundness & Flagship `DTIME(T) ⊆ DSPACE(T / log T)` Theorem (Section 2):**
   We construct the space-bounded simulator `simSpaceBounded`, prove exact semantic equivalence
   `simSpaceBounded M x T = M.evalTM x T` for every `k ≥ 1`, input `x`, and exact time `T ≥ 1`,
   verify that pebbled memory never stores more than `hpvPebbleBudget k B` phase summaries, and
   assemble the full unconditional `hpv77_time_vs_space_simulation` theorem.
3. **Concrete DAG Witnesses & Strict Space Savings (Section 3):**
   We exhibit explicit concrete DAG families with exact pebble upper bounds—chains (`O(1)`, peak
   `≤ 2`), complete binary trees (`O(log n)`, peak `≤ h + 2`), and pyramids (`O(√n)`, peak
   `≤ h + 1`)—together with an unconditional strict space-savings theorem
   (`hpv77_strict_space_savings`: `hpv77TotalSpaceBits < T` for all sufficiently large `T`) and
   a concrete `1`-tape binary machine witness (`idBlockTM_strict_space_savings`).
-/

namespace PNP.HPV77TimeSpaceSimulationTheorem

open PNP.HPV77ComputationDAGPebbleCore
open PNP.HPV77SublinearPebbleStrategyCore

/-! ## Section 1: Exact HPV77 Parameter Balance and Bit-Space Accounting -/

/-- Exact HPV77 block size `b(T) = max 1 (Nat.log 2 T)`. -/
def hpvBlockSize (T : ℕ) : ℕ := max 1 (Nat.log 2 T)

/-- Number of time phases `B(T) = ⌈T / b(T)⌉`. -/
def hpvPhaseCount (T : ℕ) : ℕ := (T + hpvBlockSize T - 1) / hpvBlockSize T

/-- `hpvBlockSize T ≥ 1` for every `T`. -/
theorem hpvBlockSize_pos (T : ℕ) : 0 < hpvBlockSize T := by
  unfold hpvBlockSize; omega

/-- For `T ≥ 1`, `hpvPhaseCount T ≥ 1`. -/
theorem hpvPhaseCount_pos {T : ℕ} (hT : 1 ≤ T) : 1 ≤ hpvPhaseCount T := by
  unfold hpvPhaseCount
  have hb := hpvBlockSize_pos T
  exact (Nat.le_div_iff_mul_le hb).mpr (by omega)

/-- Exact coverage: `T ≤ hpvPhaseCount T * hpvBlockSize T`. -/
theorem time_le_phaseCount_mul_blockSize (T : ℕ) :
    T ≤ hpvPhaseCount T * hpvBlockSize T := by
  unfold hpvPhaseCount
  have hb := hpvBlockSize_pos T
  have hmod := Nat.mod_lt (T + hpvBlockSize T - 1) hb
  have hdiv := Nat.div_add_mod (T + hpvBlockSize T - 1) (hpvBlockSize T)
  rw [Nat.mul_comm] at hdiv
  omega

/-- Upper bound on `hpvPhaseCount T`: `hpvPhaseCount T ≤ T / hpvBlockSize T + 1`. -/
theorem hpvPhaseCount_le (T : ℕ) : hpvPhaseCount T ≤ T / hpvBlockSize T + 1 := by
  unfold hpvPhaseCount
  have hb := hpvBlockSize_pos T
  have hle : T + hpvBlockSize T - 1 ≤ T + hpvBlockSize T := Nat.sub_le _ _
  calc (T + hpvBlockSize T - 1) / hpvBlockSize T
      ≤ (T + hpvBlockSize T) / hpvBlockSize T := Nat.div_le_div_right hle
    _ = T / hpvBlockSize T + 1 := Nat.add_div_right T hb

/-- Bit width `Nat.log 2 (max 1 n) + 1` sufficient to encode any cardinality `≤ n`. -/
def natBitWidth (n : ℕ) : ℕ := Nat.log 2 (max 1 n) + 1

/-- Every `n` satisfies `n ≤ 2 ^ natBitWidth n`. -/
theorem le_two_pow_natBitWidth (n : ℕ) : n ≤ 2 ^ natBitWidth n := by
  unfold natBitWidth
  have hlt : max 1 n < 2 ^ (Nat.log 2 (max 1 n) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (max 1 n)
  omega

/-- `natBitWidth n ≤ n + 1` for every `n`. -/
theorem natBitWidth_le_succ (n : ℕ) : natBitWidth n ≤ n + 1 := by
  unfold natBitWidth
  by_cases hn : n = 0
  · subst hn; decide
  · have hmax : max 1 n = n := by omega
    rw [hmax]
    have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    omega

/-- Bit-space cost of storing one `PhaseSummary k b Q Γ`. -/
def summaryBits (k b : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  1 + natBitWidth (Fintype.card Q) + k * natBitWidth (2 * b) +
    2 * k * b * natBitWidth (Fintype.card Γ)

/-- Cardinality of `PhaseSummary k b Q Γ` is bounded by `2 ^ summaryBits k b Q Γ`. -/
theorem card_phaseSummary_le (k b : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] :
    Fintype.card (PhaseSummary k b Q Γ) ≤ 2 ^ summaryBits k b Q Γ := by
  have heq : Fintype.card (PhaseSummary k b Q Γ) =
      2 * Fintype.card Q * (2 * b) ^ k * ((Fintype.card Γ) ^ (2 * b)) ^ k := by
    have hcard : Fintype.card (PhaseSummary k b Q Γ) =
        Fintype.card (Bool × Q × (Fin k → Fin (2 * b)) × (Fin k → Fin (2 * b) → Γ)) :=
      Fintype.card_congr
        { toFun := fun s => (s.valid, s.state, s.headOff, s.cells)
          invFun := fun ⟨v, s, h, c⟩ => ⟨v, s, h, c⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [hcard]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    ring
  rw [heq]
  have hQ : Fintype.card Q ≤ 2 ^ natBitWidth (Fintype.card Q) := le_two_pow_natBitWidth _
  have h2b : 2 * b ≤ 2 ^ natBitWidth (2 * b) := le_two_pow_natBitWidth _
  have hΓ : Fintype.card Γ ≤ 2 ^ natBitWidth (Fintype.card Γ) := le_two_pow_natBitWidth _
  have h2bp : (2 * b) ^ k ≤ 2 ^ (k * natBitWidth (2 * b)) := by
    calc (2 * b) ^ k ≤ (2 ^ natBitWidth (2 * b)) ^ k := Nat.pow_le_pow_left h2b k
      _ = 2 ^ (natBitWidth (2 * b) * k) := (Nat.pow_mul _ _ _).symm
      _ = 2 ^ (k * natBitWidth (2 * b)) := by rw [Nat.mul_comm]
  have hΓp : ((Fintype.card Γ) ^ (2 * b)) ^ k ≤ 2 ^ (2 * k * b * natBitWidth (Fintype.card Γ)) := by
    calc ((Fintype.card Γ) ^ (2 * b)) ^ k
        ≤ ((2 ^ natBitWidth (Fintype.card Γ)) ^ (2 * b)) ^ k :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hΓ (2 * b)) k
      _ = 2 ^ (2 * k * b * natBitWidth (Fintype.card Γ)) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul]
          congr 1; ring
  unfold summaryBits
  calc 2 * Fintype.card Q * (2 * b) ^ k * ((Fintype.card Γ) ^ (2 * b)) ^ k
      ≤ 2 ^ 1 * 2 ^ natBitWidth (Fintype.card Q) * 2 ^ (k * natBitWidth (2 * b)) *
          2 ^ (2 * k * b * natBitWidth (Fintype.card Γ)) := by
        have h1 : 2 * Fintype.card Q ≤ 2 ^ 1 * 2 ^ natBitWidth (Fintype.card Q) := by
          simpa using Nat.mul_le_mul_left 2 hQ
        have h2 := Nat.mul_le_mul h1 h2bp
        exact Nat.mul_le_mul h2 hΓp
    _ = 2 ^ (1 + natBitWidth (Fintype.card Q) + k * natBitWidth (2 * b) +
          2 * k * b * natBitWidth (Fintype.card Γ)) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

/-- Linear coefficient bounding `summaryBits k b Q Γ ≤ summaryLinearConst k Q Γ * b` for `b ≥ 1`. -/
def summaryLinearConst (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  1 + natBitWidth (Fintype.card Q) + 3 * k + 2 * k * natBitWidth (Fintype.card Γ)

/-- For every `b ≥ 1`, `summaryBits k b Q Γ ≤ summaryLinearConst k Q Γ * b`. -/
theorem summaryBits_le_linear (k : ℕ) {b : ℕ} (hb : 1 ≤ b) (Q Γ : Type) [Fintype Q] [Fintype Γ] :
    summaryBits k b Q Γ ≤ summaryLinearConst k Q Γ * b := by
  unfold summaryBits summaryLinearConst
  have h2b : natBitWidth (2 * b) ≤ 3 * b := by
    have := natBitWidth_le_succ (2 * b)
    omega
  have h1 : 1 + natBitWidth (Fintype.card Q) ≤ (1 + natBitWidth (Fintype.card Q)) * b :=
    Nat.le_mul_of_pos_right _ hb
  have h2 : k * natBitWidth (2 * b) ≤ 3 * k * b := by
    calc k * natBitWidth (2 * b) ≤ k * (3 * b) := Nat.mul_le_mul_left k h2b
      _ = 3 * k * b := by ring
  have h3 : 2 * k * b * natBitWidth (Fintype.card Γ) =
      2 * k * natBitWidth (Fintype.card Γ) * b := by ring
  have hdist : (1 + natBitWidth (Fintype.card Q) + 3 * k + 2 * k * natBitWidth (Fintype.card Γ)) * b =
      (1 + natBitWidth (Fintype.card Q)) * b + 3 * k * b +
        2 * k * natBitWidth (Fintype.card Γ) * b := by ring
  omega

/-- Bit-space cost of storing a `RelativeShiftTable k B`: exactly `2 * k * B` bits. -/
def shiftTableBits (k B : ℕ) : ℕ := 2 * k * B

/-- Pebble-count budget guaranteed by M2's HPV77 theorem on `compDAGOfShift` (`B` vertices,
max in-degree `2 * k + 1`). -/
def hpvPebbleBudget (k B : ℕ) : ℕ :=
  hpvVertexConst (2 * k + 1) * (B / max 1 (Nat.log 2 B) + 1)

/-- Intra-block workspace bits (one local window summary + step counter in `Fin (b + 1)`). -/
def intraBlockWorkBits (k b : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  summaryBits k b Q Γ + natBitWidth b

/-- Control-stack bits for the `3/4`-shrinking recursive pebbler on an edge-count-`≤ (2k+1)B` DAG:
at most `3 * log₂((2k+1)B + 1) + 1` stack frames, each holding `3` vertex indices and `1` tag bit. -/
def pebblerStackBits (k B : ℕ) : ℕ :=
  (3 * Nat.log 2 ((2 * k + 1) * B + 1) + 1) * (3 * natBitWidth B + 1)

/-- Total bit-space of the Hopcroft–Paul–Valiant (1977) simulation on a `k`-tape `BlockTM`
running for time `T`. -/
def hpv77TotalSpaceBits (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (T : ℕ) : ℕ :=
  let b := hpvBlockSize T
  let B := hpvPhaseCount T
  shiftTableBits k B +
  hpvPebbleBudget k B * summaryBits k b Q Γ +
  intraBlockWorkBits k b Q Γ +
  pebblerStackBits k B

/-- Explicit constant `hpvSpaceConst k Q Γ` for the `O(T / log₂ T)` space bound. -/
def hpvSpaceConst (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  2 * k +
  51 * hpvVertexConst (2 * k + 1) * summaryLinearConst k Q Γ +
  51 * (summaryLinearConst k Q Γ + 2) +
  4800 * (natBitWidth (2 * k + 2) + 2)

/-- Elementary cubic-vs-exponential bound: `L ^ 3 ≤ 2 ^ L` for all `L ≥ 10`. -/
private theorem two_pow_ge_cube : ∀ L : ℕ, 10 ≤ L → L * L * L ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have hstep : (k + 1) * (k + 1) * (k + 1) ≤ 2 * (k * k * k) := by nlinarith
    omega

/-- Key HPV77 parameter-balance inequality: for every `T ≥ 1`,
`(hpvPhaseCount T / max 1 (Nat.log 2 (hpvPhaseCount T)) + 1) * hpvBlockSize T ≤
  51 * (T / max 1 (Nat.log 2 T) + 1)`. -/
theorem hpv_pebble_times_block_le (T : ℕ) (hT : 1 ≤ T) :
    (hpvPhaseCount T / max 1 (Nat.log 2 (hpvPhaseCount T)) + 1) * hpvBlockSize T ≤
      51 * (T / max 1 (Nat.log 2 T) + 1) := by
  set b := hpvBlockSize T
  set B := hpvPhaseCount T
  by_cases hT16 : T < 16
  · have hb_le : b ≤ 3 := by
      have hlog : Nat.log 2 T < 4 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
      dsimp only [b, hpvBlockSize]; omega
    have hB_le : B ≤ 16 := by
      have h1 : B ≤ T / b + 1 := hpvPhaseCount_le T
      have hdiv : T / b ≤ T := Nat.div_le_self T b
      omega
    have hdiv_le : B / max 1 (Nat.log 2 B) ≤ 16 := le_trans (Nat.div_le_self B _) hB_le
    calc (B / max 1 (Nat.log 2 B) + 1) * b
        ≤ (16 + 1) * 3 := Nat.mul_le_mul (by omega) hb_le
      _ = 51 := by norm_num
      _ ≤ 51 * (T / max 1 (Nat.log 2 T) + 1) := Nat.le_mul_of_pos_right 51 (Nat.succ_pos _)
  · -- Main asymptotic regime `T ≥ 16`: `L = Nat.log 2 T ≥ 4`, `b = L`, `B ≥ 2^(L/2)`.
    have hTge : 16 ≤ T := by omega
    set L := Nat.log 2 T
    have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
    have hbeq : b = L := by dsimp only [b, hpvBlockSize]; omega
    have hmaxT : max 1 L = L := by omega
    have hTpow : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
    have hLsq : L * L ≤ T := le_trans (two_pow_ge_sq L hL4) hTpow
    have hL_le_div : L ≤ T / L := (Nat.le_div_iff_mul_le (by omega)).mpr hLsq
    have hB_ge_pow : 2 ^ (L / 2) ≤ B := by
      have hcov : T ≤ B * L := by rw [← hbeq]; exact time_le_phaseCount_mul_blockSize T
      have h1 : 2 ^ (L / 2) * L ≤ 2 ^ L := by
        have ha : L ≤ 2 ^ (L - L / 2) := by
          have hsq2 : L * L ≤ 2 ^ (L - L / 2) * 2 ^ (L - L / 2) := by
            rw [← Nat.pow_add]
            exact le_trans (two_pow_ge_sq L hL4) (Nat.pow_le_pow_right (by omega) (by omega))
          by_contra hlt
          push Not at hlt
          have := Nat.mul_lt_mul'' hlt hlt
          omega
        calc 2 ^ (L / 2) * L ≤ 2 ^ (L / 2) * 2 ^ (L - L / 2) := Nat.mul_le_mul_left _ ha
          _ = 2 ^ (L / 2 + (L - L / 2)) := (Nat.pow_add _ _ _).symm
          _ = 2 ^ L := by congr 1; omega
      have hmul : 2 ^ (L / 2) * L ≤ B * L := le_trans (le_trans h1 hTpow) hcov
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hlogB : L / 2 ≤ max 1 (Nat.log 2 B) := by
      have := Nat.le_log_of_pow_le (by omega) hB_ge_pow
      omega
    have hdivB : B / max 1 (Nat.log 2 B) ≤ B / (L / 2) :=
      Nat.div_le_div_left hlogB (by omega)
    have hL3 : L ≤ 3 * (L / 2) := by omega
    have hmul3 : (B / (L / 2)) * L ≤ 3 * B := by
      calc (B / (L / 2)) * L ≤ (B / (L / 2)) * (3 * (L / 2)) := Nat.mul_le_mul_left _ hL3
        _ = 3 * ((B / (L / 2)) * (L / 2)) := by ring
        _ ≤ 3 * B := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self B (L / 2))
    have hBle : B ≤ T / L + 1 := by rw [← hbeq]; exact hpvPhaseCount_le T
    rw [hbeq, hmaxT]
    have hstep1 : (B / max 1 (Nat.log 2 B) + 1) * L =
        (B / max 1 (Nat.log 2 B)) * L + L := by ring
    have hstep2 : (B / max 1 (Nat.log 2 B)) * L ≤ (B / (L / 2)) * L :=
      Nat.mul_le_mul_right L hdivB
    omega

/-- Bound on the recursive pebbler control stack: for every `T ≥ 1`,
`pebblerStackBits k (hpvPhaseCount T) ≤ 4800 * (natBitWidth (2 * k + 2) + 2) * (T / hpvBlockSize T + 1)`. -/
theorem pebblerStackBits_le (k : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    pebblerStackBits k (hpvPhaseCount T) ≤
      4800 * (natBitWidth (2 * k + 2) + 2) * (T / hpvBlockSize T + 1) := by
  set b := hpvBlockSize T
  set B := hpvPhaseCount T
  have hBle : B ≤ T := by
    have h1 : B ≤ T / b + 1 := hpvPhaseCount_le T
    by_cases hT1 : T = 1
    · subst hT1; dsimp only [B, hpvPhaseCount, hpvBlockSize]; decide
    · by_cases hb2 : 2 ≤ b
      · have hhalf : T / b ≤ T / 2 := Nat.div_le_div_left hb2 (by omega)
        omega
      · have hb1 : 0 < b := hpvBlockSize_pos T
        have hbeq1 : hpvBlockSize T = 1 := by omega
        dsimp only [B, hpvPhaseCount]
        rw [hbeq1]; simp
  set L := Nat.log 2 T
  have hlogB_le : Nat.log 2 (max 1 B) ≤ L := by
    have hmax : max 1 B ≤ T := by omega
    exact Nat.log_mono_right hmax
  have hwidB : natBitWidth B ≤ L + 1 := by
    unfold natBitWidth; omega
  have hlogProd : Nat.log 2 ((2 * k + 1) * B + 1) ≤ natBitWidth (2 * k + 2) + L + 1 := by
    have h1 : (2 * k + 1) * B + 1 ≤ (2 * k + 2) * (T + 1) := by
      have : (2 * k + 1) * B ≤ (2 * k + 1) * T := Nat.mul_le_mul_left _ hBle
      nlinarith
    have h2 : 2 * k + 2 ≤ 2 ^ natBitWidth (2 * k + 2) := le_two_pow_natBitWidth _
    have h3 : T + 1 ≤ 2 ^ (L + 1) := by
      have hlt : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) T
      omega
    have h4 : (2 * k + 1) * B + 1 < 2 ^ (natBitWidth (2 * k + 2) + (L + 1) + 1) := by
      calc (2 * k + 1) * B + 1 ≤ (2 * k + 2) * (T + 1) := h1
        _ ≤ 2 ^ natBitWidth (2 * k + 2) * 2 ^ (L + 1) := Nat.mul_le_mul h2 h3
        _ = 2 ^ (natBitWidth (2 * k + 2) + (L + 1)) := (Nat.pow_add _ _ _).symm
        _ < 2 ^ (natBitWidth (2 * k + 2) + (L + 1) + 1) := by
            rw [Nat.pow_succ]; have : 0 < 2 ^ (natBitWidth (2 * k + 2) + (L + 1)) := by positivity
            omega
    have hlt := Nat.log_lt_of_lt_pow (by omega) h4
    omega
  -- Bound `pebblerStackBits ≤ 16 * (natBitWidth (2k+2) + 2) * (L + 2)^2`.
  have hstack_sq : pebblerStackBits k B ≤
      16 * (natBitWidth (2 * k + 2) + 2) * ((L + 2) * (L + 2)) := by
    unfold pebblerStackBits
    have hA : 3 * Nat.log 2 ((2 * k + 1) * B + 1) + 1 ≤
        4 * (natBitWidth (2 * k + 2) + 2) * (L + 2) := by
      have h1 : Nat.log 2 ((2 * k + 1) * B + 1) ≤ (natBitWidth (2 * k + 2) + 2) * (L + 2) := by
        have hpos1 : 1 ≤ natBitWidth (2 * k + 2) + 2 := by omega
        have hpos2 : 1 ≤ L + 2 := by omega
        nlinarith
      nlinarith
    have hB2 : 3 * natBitWidth B + 1 ≤ 4 * (L + 2) := by omega
    calc (3 * Nat.log 2 ((2 * k + 1) * B + 1) + 1) * (3 * natBitWidth B + 1)
        ≤ (4 * (natBitWidth (2 * k + 2) + 2) * (L + 2)) * (4 * (L + 2)) :=
          Nat.mul_le_mul hA hB2
      _ = 16 * (natBitWidth (2 * k + 2) + 2) * ((L + 2) * (L + 2)) := by ring
  -- Bound `(L + 2)^2 ≤ 300 * (T / b + 1)`.
  have hsq_le : (L + 2) * (L + 2) ≤ 300 * (T / b + 1) := by
    by_cases hL10 : L < 10
    · have : (L + 2) * (L + 2) ≤ 144 := by nlinarith
      have : 300 ≤ 300 * (T / b + 1) := Nat.le_mul_of_pos_right 300 (Nat.succ_pos _)
      omega
    · have hLge : 10 ≤ L := by omega
      have hbeq : b = L := by dsimp only [b, hpvBlockSize]; omega
      have hTpow : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
      have hcube : L * L * L ≤ T := le_trans (two_pow_ge_cube L hLge) hTpow
      have h2cube : (L + 2) * (L + 2) * L ≤ 2 * T := by nlinarith
      have hdiv : (L + 2) * (L + 2) ≤ 2 * (T / L + 1) := by
        have hdm := Nat.div_add_mod T L
        have hmod := Nat.mod_lt T (by omega : 0 < L)
        have hTL : T < L * (T / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have hmul : (L + 2) * (L + 2) * L < 2 * (T / L + 1) * L := by
          have : 2 * T < 2 * (L * (T / L + 1)) := by omega
          have : 2 * (L * (T / L + 1)) = 2 * (T / L + 1) * L := by ring
          omega
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)
      rw [hbeq]; omega
  calc pebblerStackBits k B
      ≤ 16 * (natBitWidth (2 * k + 2) + 2) * ((L + 2) * (L + 2)) := hstack_sq
    _ ≤ 16 * (natBitWidth (2 * k + 2) + 2) * (300 * (T / b + 1)) :=
        Nat.mul_le_mul_left _ hsq_le
    _ = 4800 * (natBitWidth (2 * k + 2) + 2) * (T / b + 1) := by ring

/-- **Master Bit-Space Bound:** For every `k`, finite `Q, Γ`, and `T ≥ 1`,
`hpv77TotalSpaceBits k Q Γ T ≤ hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)`. -/
theorem hpv77TotalSpaceBits_le (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ]
    {T : ℕ} (hT : 1 ≤ T) :
    hpv77TotalSpaceBits k Q Γ T ≤
      hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1) := by
  set b := hpvBlockSize T
  set B := hpvPhaseCount T
  have hb1 : 1 ≤ b := hpvBlockSize_pos T
  have hB_le : B ≤ T / b + 1 := hpvPhaseCount_le T
  -- 1. Relative shift table bits: `2 * k * B ≤ 2 * k * (T / b + 1)`.
  have h1 : shiftTableBits k B ≤ 2 * k * (T / b + 1) :=
    Nat.mul_le_mul_left (2 * k) hB_le
  -- 2. Active pebble storage bits: `hpvPebbleBudget k B * summaryBits k b Q Γ`.
  have h2 : hpvPebbleBudget k B * summaryBits k b Q Γ ≤
      51 * hpvVertexConst (2 * k + 1) * summaryLinearConst k Q Γ * (T / b + 1) := by
    have hs := summaryBits_le_linear k hb1 Q Γ
    have hp := hpv_pebble_times_block_le T hT
    calc hpvPebbleBudget k B * summaryBits k b Q Γ
        ≤ (hpvVertexConst (2 * k + 1) * (B / max 1 (Nat.log 2 B) + 1)) *
            (summaryLinearConst k Q Γ * b) := Nat.mul_le_mul_left _ hs
      _ = hpvVertexConst (2 * k + 1) * summaryLinearConst k Q Γ *
            ((B / max 1 (Nat.log 2 B) + 1) * b) := by ring
      _ ≤ hpvVertexConst (2 * k + 1) * summaryLinearConst k Q Γ *
            (51 * (T / b + 1)) := Nat.mul_le_mul_left _ hp
      _ = 51 * hpvVertexConst (2 * k + 1) * summaryLinearConst k Q Γ * (T / b + 1) := by ring
  -- 3. Intra-block workspace bits: `summaryBits + natBitWidth b ≤ (summaryLinearConst + 2) * b`.
  have h3 : intraBlockWorkBits k b Q Γ ≤ 51 * (summaryLinearConst k Q Γ + 2) * (T / b + 1) := by
    have hs := summaryBits_le_linear k hb1 Q Γ
    have hnb : natBitWidth b ≤ 2 * b := by have := natBitWidth_le_succ b; omega
    have hb_le : b ≤ 51 * (T / b + 1) := by
      have hp := hpv_pebble_times_block_le T hT
      have hge1 : 1 ≤ B / max 1 (Nat.log 2 B) + 1 := Nat.succ_pos _
      calc b = 1 * b := (Nat.one_mul b).symm
        _ ≤ (B / max 1 (Nat.log 2 B) + 1) * b := Nat.mul_le_mul_right b hge1
        _ ≤ 51 * (T / b + 1) := hp
    calc intraBlockWorkBits k b Q Γ
        = summaryBits k b Q Γ + natBitWidth b := rfl
      _ ≤ summaryLinearConst k Q Γ * b + 2 * b := Nat.add_le_add hs hnb
      _ = (summaryLinearConst k Q Γ + 2) * b := by ring
      _ ≤ (summaryLinearConst k Q Γ + 2) * (51 * (T / b + 1)) := Nat.mul_le_mul_left _ hb_le
      _ = 51 * (summaryLinearConst k Q Γ + 2) * (T / b + 1) := by ring
  -- 4. Recursive pebbler control stack bits.
  have h4 : pebblerStackBits k B ≤
      4800 * (natBitWidth (2 * k + 2) + 2) * (T / b + 1) := pebblerStackBits_le k hT
  unfold hpv77TotalSpaceBits hpvSpaceConst
  have hsum : (2 * k +
      51 * hpvVertexConst (2 * k + 1) * summaryLinearConst k Q Γ +
      51 * (summaryLinearConst k Q Γ + 2) +
      4800 * (natBitWidth (2 * k + 2) + 2)) * (T / b + 1) =
      2 * k * (T / b + 1) +
      51 * hpvVertexConst (2 * k + 1) * summaryLinearConst k Q Γ * (T / b + 1) +
      51 * (summaryLinearConst k Q Γ + 2) * (T / b + 1) +
      4800 * (natBitWidth (2 * k + 2) + 2) * (T / b + 1) := by ring
  change shiftTableBits k B + hpvPebbleBudget k B * summaryBits k b Q Γ +
      intraBlockWorkBits k b Q Γ + pebblerStackBits k B ≤ _
  rw [show max 1 (Nat.log 2 T) = b from rfl, hsum]
  omega

/-- Clean rational form of `hpv77TotalSpaceBits_le`: for `T ≥ 2`,
`(hpv77TotalSpaceBits k Q Γ T : ℚ) ≤ (2 * hpvSpaceConst k Q Γ : ℚ) * (T : ℚ) / (Nat.log 2 T : ℚ)`. -/
theorem hpv77TotalSpaceBits_le_rat (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ]
    {T : ℕ} (hT : 2 ≤ T) :
    (hpv77TotalSpaceBits k Q Γ T : ℚ) ≤
      (2 * hpvSpaceConst k Q Γ : ℚ) * (T : ℚ) / (Nat.log 2 T : ℚ) := by
  have h1 := hpv77TotalSpaceBits_le k Q Γ (by omega : 1 ≤ T)
  set L := Nat.log 2 T
  have hLpos : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (show 2 ^ 1 ≤ T by simpa using hT)
  have hmax : max 1 L = L := by omega
  rw [hmax] at h1
  have hLlt : L < T := Nat.log_lt_self 2 (by omega)
  have hdiv1 : 1 ≤ T / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdiv_le : ((T / L + 1 : ℕ) : ℚ) ≤ 2 * ((T : ℚ) / (L : ℚ)) := by
    have hLposq : (0 : ℚ) < (L : ℚ) := by positivity
    have hmul : (T / L) * L ≤ T := Nat.div_mul_le_self T L
    have hq : ((T / L : ℕ) : ℚ) ≤ (T : ℚ) / (L : ℚ) := by
      rw [le_div_iff₀ hLposq]; exact_mod_cast hmul
    have h1q : (1 : ℚ) ≤ ((T / L : ℕ) : ℚ) := by exact_mod_cast hdiv1
    push_cast
    linarith
  have h1q : (hpv77TotalSpaceBits k Q Γ T : ℚ) ≤
      (hpvSpaceConst k Q Γ : ℚ) * ((T / L + 1 : ℕ) : ℚ) := by exact_mod_cast h1
  have hCnn : (0 : ℚ) ≤ (hpvSpaceConst k Q Γ : ℚ) := Nat.cast_nonneg _
  calc (hpv77TotalSpaceBits k Q Γ T : ℚ)
      ≤ (hpvSpaceConst k Q Γ : ℚ) * ((T / L + 1 : ℕ) : ℚ) := h1q
    _ ≤ (hpvSpaceConst k Q Γ : ℚ) * (2 * ((T : ℚ) / (L : ℚ))) :=
        mul_le_mul_of_nonneg_left hdiv_le hCnn
    _ = (2 * (hpvSpaceConst k Q Γ : ℚ)) * (T : ℚ) / (L : ℚ) := by ring

/-! ## Section 2: Pebbled Space-Bounded Simulator and Flagship Simulation Theorem -/

/-- Select the HPV77 sublinear-pebble trace for phase `B - 1` of `compDAGOfShift δ`
(guaranteed to have peak pebble count `≤ hpvPebbleBudget k B` for every `k ≥ 1`). -/
noncomputable def hpvShiftTrace {k B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B)
    (δ : RelativeShiftTable k B) :
    PebbleTrace (compDAGOfShift δ) ⟨B - 1, by omega⟩ :=
  Classical.choose (hpv77_vertex_pebbling_ub (by omega : 2 ≤ 2 * k + 1)
    (compDAGOfShift δ) ⟨B - 1, by omega⟩)

/-- `hpvShiftTrace` respects the `hpvPebbleBudget k B` pebble bound. -/
theorem hpvShiftTrace_maxPebbles_le {k B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B)
    (δ : RelativeShiftTable k B) :
    (hpvShiftTrace hk hB δ).maxPebbles ≤ hpvPebbleBudget k B :=
  Classical.choose_spec (hpv77_vertex_pebbling_ub (by omega : 2 ≤ 2 * k + 1)
    (compDAGOfShift δ) ⟨B - 1, by omega⟩)

/-- Evaluate a single candidate relative-shift table `δ` by running `evalAlongMoves` along
`hpvShiftTrace hk hB δ`, returning the final `PhaseSummary` of phase `B - 1`. -/
noncomputable def evalCandidateShift {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (x : List Γ) (T : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k)
    (δ : RelativeShiftTable k (hpvPhaseCount T)) :
    PhaseSummary k (hpvBlockSize T) Q Γ :=
  let b := hpvBlockSize T
  let hb := hpvBlockSize_pos T
  let B := hpvPhaseCount T
  let hB := hpvPhaseCount_pos hT
  let tr := hpvShiftTrace hk hB δ
  let mem := evalAlongMoves (dummySummary M hb) (compDAGOfShift δ)
    (phaseGate M (M.initConfig x) T hb δ) (emptyMem B _) tr.moves
  (mem ⟨B - 1, by omega⟩).getD (dummySummary M hb)

/-- `evalCandidateShift` computes the exact `dagEval` value of phase `B - 1` while storing at
most `hpvPebbleBudget k (hpvPhaseCount T)` summaries in pebble memory at any step. -/
theorem evalCandidateShift_spec {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (x : List Γ) (T : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k)
    (δ : RelativeShiftTable k (hpvPhaseCount T)) :
    evalCandidateShift M x T hT hk δ =
      dagEval (compDAGOfShift δ) (phaseGate M (M.initConfig x) T (hpvBlockSize_pos T) δ)
        ⟨hpvPhaseCount T - 1, by have := hpvPhaseCount_pos hT; omega⟩ ∧
    peakMemEntries (dummySummary M (hpvBlockSize_pos T)) (compDAGOfShift δ)
      (phaseGate M (M.initConfig x) T (hpvBlockSize_pos T) δ)
      (emptyMem (hpvPhaseCount T) _)
      (hpvShiftTrace hk (hpvPhaseCount_pos hT) δ).moves ≤
      hpvPebbleBudget k (hpvPhaseCount T) := by
  have hb := hpvBlockSize_pos T
  have hB := hpvPhaseCount_pos hT
  obtain ⟨hval, hpk⟩ := evalAlongTrace_sound (dummySummary M hb) (compDAGOfShift δ)
    (phaseGate M (M.initConfig x) T hb δ) (hpvShiftTrace hk hB δ)
  refine ⟨?_, ?_⟩
  · unfold evalCandidateShift
    dsimp only
    rw [hval]
    rfl
  · rw [hpk]
    exact hpvShiftTrace_maxPebbles_le hk hB δ

/-- Existence of a valid candidate relative-shift table (witnessed by `trueShiftTable`). -/
theorem exists_valid_shift {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (x : List Γ) (T : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k) :
    ∃ δ : RelativeShiftTable k (hpvPhaseCount T),
      (evalCandidateShift M x T hT hk δ).valid = true := by
  let b := hpvBlockSize T
  let hb := hpvBlockSize_pos T
  let B := hpvPhaseCount T
  let hB := hpvPhaseCount_pos hT
  let δ := trueShiftTable M (M.initConfig x) T b B
  refine ⟨δ, ?_⟩
  rw [(evalCandidateShift_spec M x T hT hk δ).1]
  have htrue := phaseGate_trueShift_exact M (M.initConfig x) T hb (fun _ => rfl) hB
    (time_le_phaseCount_mul_blockSize T)
  exact htrue.1

/-- **The Hopcroft–Paul–Valiant (1977) Space-Bounded Simulator (`simSpaceBounded`):**
Searches over all `RelativeShiftTable k (hpvPhaseCount T)` (`2 * k * B` bits), evaluates each
induced computation DAG via `hpvShiftTrace` (`≤ hpvPebbleBudget k B` pebbled phase summaries),
and outputs the final state of a verified (`valid = true`) candidate. -/
noncomputable def simSpaceBounded {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (x : List Γ) (T : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k) : Q :=
  let δ := Classical.choose (exists_valid_shift M x T hT hk)
  (evalCandidateShift M x T hT hk δ).state

/-- **Exact Semantic Equivalence:** `simSpaceBounded M x T` computes the exact control state
`M.evalTM x T` of `M` on input `x` after `T` steps. -/
theorem simSpaceBounded_eq_evalTM {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (x : List Γ) (T : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k) :
    simSpaceBounded M x T hT hk = M.evalTM x T := by
  unfold simSpaceBounded BlockTM.evalTM
  dsimp only
  set δ := Classical.choose (exists_valid_shift M x T hT hk)
  have hvalid : (evalCandidateShift M x T hT hk δ).valid = true :=
    Classical.choose_spec (exists_valid_shift M x T hT hk)
  have hspec := (evalCandidateShift_spec M x T hT hk δ).1
  rw [hspec] at hvalid ⊢
  exact phaseGate_valid_implies_true_run M (M.initConfig x) T (hpvBlockSize_pos T)
    (hpvPhaseCount_pos hT) (time_le_phaseCount_mul_blockSize T) δ hvalid

/-- **Flagship Hopcroft–Paul–Valiant (1977) `DTIME(T) ⊆ DSPACE(T / log T)` Theorem:**
For every deterministic `k`-tape `BlockTM` (`k ≥ 1`) with finite state set `Q` and tape
alphabet `Γ`, every input `x : List Γ`, and every exact time bound `T ≥ 1`:
1. **Exact semantic equivalence:** `simSpaceBounded M x T hT hk = M.evalTM x T`;
2. **Pebbled memory cardinality:** for every candidate shift table `δ`, the pebbled evaluation
   stores at most `hpvPebbleBudget k (hpvPhaseCount T)` phase summaries simultaneously;
3. **Table & summary encoding bounds:** candidate relative-shift tables fit in `shiftTableBits`
   bits and phase summaries fit in `summaryBits` bits;
4. **Unconditional `O(T / log₂ T)` bit-space bound:**
   `hpv77TotalSpaceBits k Q Γ T ≤ hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)`
   (and for `T ≥ 2`, `(hpv77TotalSpaceBits k Q Γ T : ℚ) ≤ (2 * hpvSpaceConst k Q Γ : ℚ) * T / log₂ T`). -/
theorem hpv77_time_vs_space_simulation {k : ℕ} {Q Γ : Type} [Fintype Q] [Fintype Γ]
    (M : BlockTM k Q Γ) (hk : 1 ≤ k) (x : List Γ) (T : ℕ) (hT : 1 ≤ T) :
    simSpaceBounded M x T hT hk = M.evalTM x T ∧
    (∀ δ : RelativeShiftTable k (hpvPhaseCount T),
      peakMemEntries (dummySummary M (hpvBlockSize_pos T)) (compDAGOfShift δ)
        (phaseGate M (M.initConfig x) T (hpvBlockSize_pos T) δ)
        (emptyMem (hpvPhaseCount T) _)
        (hpvShiftTrace hk (hpvPhaseCount_pos hT) δ).moves ≤
        hpvPebbleBudget k (hpvPhaseCount T)) ∧
    Fintype.card (RelativeShiftTable k (hpvPhaseCount T)) ≤
      2 ^ shiftTableBits k (hpvPhaseCount T) ∧
    Fintype.card (PhaseSummary k (hpvBlockSize T) Q Γ) ≤
      2 ^ summaryBits k (hpvBlockSize T) Q Γ ∧
    hpv77TotalSpaceBits k Q Γ T ≤
      hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1) :=
  ⟨simSpaceBounded_eq_evalTM M x T hT hk,
   fun δ => (evalCandidateShift_spec M x T hT hk δ).2,
   card_relativeShiftTable_le k (hpvPhaseCount T) (hpvPhaseCount_pos hT),
   card_phaseSummary_le k (hpvBlockSize T) Q Γ,
   hpv77TotalSpaceBits_le k Q Γ hT⟩

/-! ## Section 3: Concrete DAG Witnesses and Strict Space Savings -/

/-- Directed path (chain) DAG on `n` vertices (`0 → 1 → ... → n - 1`), max in-degree `2`. -/
def chainDAG (n : ℕ) : BoundedDAG n 2 where
  preds v := if h : 0 < v.val then ({Fin.mk (v.val - 1) (by omega)} : Finset (Fin n)) else ∅
  acyclic v u hu := by
    split_ifs at hu with hv
    · rw [Finset.mem_singleton] at hu
      subst hu
      exact Nat.sub_lt hv Nat.one_pos
    · simp at hu
  indeg_le v := by split_ifs <;> simp

/-- **Concrete Witness 1 (Chain DAG — `O(1)` Pebbles):** Every vertex `v` of `chainDAG n` has a
valid black pebbling trace using at most `2` pebbles. -/
theorem chainDAG_pebbling_ub (n : ℕ) :
    ∀ v : Fin n, ∃ tr : PebbleTrace (chainDAG n) v, tr.maxPebbles ≤ 2 := by
  intro ⟨iv, hiv⟩
  induction iv with
  | zero =>
    refine ⟨⟨[.place ⟨0, hiv⟩], ⟨by simp [validMove, chainDAG], trivial⟩,
      by simp [runMoves, applyMove]⟩, ?_⟩
    unfold PebbleTrace.maxPebbles
    simp only [peakPebbles, applyMove, Finset.card_empty]
    have hcard : (insert (⟨0, hiv⟩ : Fin n) (∅ : Finset (Fin n))).card ≤ 1 := by simp
    omega
  | succ i ih =>
    obtain ⟨tr, htr⟩ := ih (by omega)
    let u : Fin n := ⟨i, by omega⟩
    let w : Fin n := ⟨i + 1, hiv⟩
    have huw : u ≠ w := by intro h; have := congrArg Fin.val h; simp [u, w] at this
    let ms := tr.moves ++ [.place w, .remove u]
    have hval : validMoves (chainDAG n) ∅ ms := by
      rw [validMoves_append]
      refine ⟨tr.valid, ?_⟩
      rw [tr.final_eq]
      refine ⟨?_, trivial, trivial⟩
      intro x hx
      simp only [chainDAG, w] at hx
      split_ifs at hx with hpos
      · rw [Finset.mem_singleton] at hx
        rw [hx]
        exact Finset.mem_singleton_self u
      · exact absurd (Nat.succ_pos i) hpos
    have hfin : runMoves ∅ ms = {w} := by
      rw [runMoves_append, tr.final_eq]
      simp only [runMoves, applyMove]
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl
        exact ⟨huw.symm, Or.inl rfl⟩
    refine ⟨⟨ms, hval, hfin⟩, ?_⟩
    unfold PebbleTrace.maxPebbles
    rw [peakPebbles_append, tr.final_eq]
    have hp2 : peakPebbles ({u} : Finset (Fin n)) [.place w, .remove u] ≤ 2 := by
      simp only [peakPebbles, applyMove, Finset.card_singleton]
      have h1 : (insert w ({u} : Finset (Fin n))).card ≤ 2 := by
        calc (insert w ({u} : Finset (Fin n))).card
            ≤ ({u} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      have h2 : ((insert w ({u} : Finset (Fin n))).erase u).card ≤ 2 :=
        le_trans Finset.card_erase_le h1
      omega
    exact max_le htr hp2

/-- Complete binary tree DAG of height `h` (`2^(h+1) - 1` vertices, max in-degree `2`),
indexed in reverse-heap topological order so root is `N - 1` (`r = 1`) and node `v` with
reverse index `r = N - v` has children at reverse indices `2 * r` and `2 * r + 1` when
`2 * r + 1 ≤ N`. -/
def binaryTreeDAG (h : ℕ) : BoundedDAG (2 ^ (h + 1) - 1) 2 where
  preds v :=
    let N := 2 ^ (h + 1) - 1
    let r := N - v.val
    if hch : 2 * r + 1 ≤ N then
      ({Fin.mk (N - (2 * r + 1)) (by omega), Fin.mk (N - 2 * r) (by omega)} :
        Finset (Fin (2 ^ (h + 1) - 1)))
    else ∅
  acyclic v u hu := by
    dsimp only at hu
    split_ifs at hu with hch
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      have hv := v.isLt
      rcases hu with rfl | rfl <;> (dsimp only; omega)
    · simp at hu
  indeg_le v := by
    dsimp only
    split_ifs with hch
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
    · simp

/-- **Concrete Witness 2 (Complete Binary Tree DAG — `O(log n)` Pebbles):** Every vertex of
`binaryTreeDAG h` (which has `2^(h + 1) - 1` vertices) is black-pebblable with at most `h + 2`
pebbles (the exact Strahler / Sethi–Ullman upper bound). -/
theorem binaryTreeDAG_pebbling_ub (h : ℕ) :
    ∀ v : Fin (2 ^ (h + 1) - 1), ∃ tr : PebbleTrace (binaryTreeDAG h) v, tr.maxPebbles ≤ h + 2 := by
  set N := 2 ^ (h + 1) - 1
  -- Stronger induction on remaining height `d`: if `2^(h - d) ≤ N - v`, then `maxPebbles ≤ d + 2`.
  suffices hrec : ∀ (d : ℕ) (v : Fin N), 2 ^ (h - d) ≤ N - v.val →
      ∃ tr : PebbleTrace (binaryTreeDAG h) v, tr.maxPebbles ≤ d + 2 by
    intro v
    apply hrec h v
    have hv := v.isLt
    simp only [Nat.sub_self, Nat.pow_zero]
    omega
  intro d
  induction d with
  | zero =>
    intro v hge
    have hpow : 2 ^ h ≤ N - v.val := by simpa using hge
    have hno : ¬ (2 * (N - v.val) + 1 ≤ N) := by
      have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hpreds : (binaryTreeDAG h).preds v = ∅ := by
      simp only [binaryTreeDAG]
      exact dite_eq_right_iff.mpr fun hc => absurd hc hno
    refine ⟨⟨[.place v], ⟨by simp [validMove, hpreds], trivial⟩, by simp [runMoves, applyMove]⟩, ?_⟩
    unfold PebbleTrace.maxPebbles
    simp only [peakPebbles, applyMove, Finset.card_empty]
    have hcard : (insert v (∅ : Finset (Fin N))).card ≤ 1 := by simp
    omega
  | succ d ih =>
    intro v hge
    by_cases hch : 2 * (N - v.val) + 1 ≤ N
    · let r := N - v.val
      let u₁ : Fin N := ⟨N - (2 * r + 1), by omega⟩
      let u₂ : Fin N := ⟨N - 2 * r, by omega⟩
      have hge1 : 2 ^ (h - d) ≤ N - u₁.val := by
        have hsub : h - d ≤ (h - (d + 1)) + 1 := by omega
        have hp : 2 ^ (h - d) ≤ 2 * 2 ^ (h - (d + 1)) := by
          calc 2 ^ (h - d) ≤ 2 ^ ((h - (d + 1)) + 1) := Nat.pow_le_pow_right (by omega) hsub
            _ = 2 * 2 ^ (h - (d + 1)) := by rw [Nat.pow_succ, Nat.mul_comm]
        dsimp only [u₁, r] at *; omega
      have hge2 : 2 ^ (h - d) ≤ N - u₂.val := by
        have hsub : h - d ≤ (h - (d + 1)) + 1 := by omega
        have hp : 2 ^ (h - d) ≤ 2 * 2 ^ (h - (d + 1)) := by
          calc 2 ^ (h - d) ≤ 2 ^ ((h - (d + 1)) + 1) := Nat.pow_le_pow_right (by omega) hsub
            _ = 2 * 2 ^ (h - (d + 1)) := by rw [Nat.pow_succ, Nat.mul_comm]
        dsimp only [u₂, r] at *; omega
      obtain ⟨tr₁, htr₁⟩ := ih u₁ hge1
      obtain ⟨tr₂, htr₂⟩ := ih u₂ hge2
      -- Pebble `u₁`, keep `{u₁}` pinned while pebbling `u₂`, place `v`, then clear `{u₁, u₂}`.
      let ms := tr₁.moves ++ pinMoves {u₁} tr₂.moves ++ [.place v] ++
        clearExcept (insert v ({u₂} ∪ {u₁})) {v}
      have hpreds : (binaryTreeDAG h).preds v = {u₁, u₂} := by
        simp only [binaryTreeDAG]
        split_ifs with h
        · rfl
        · exact absurd hch h
      have hrun2 : runMoves ∅ (tr₁.moves ++ pinMoves {u₁} tr₂.moves) = {u₂} ∪ {u₁} := by
        rw [runMoves_append, tr₁.final_eq]
        have hr := runMoves_pinMoves {u₁} ∅ tr₂.moves
        rw [Finset.empty_union, tr₂.final_eq] at hr
        exact hr
      have hval : validMoves (binaryTreeDAG h) ∅ ms := by
        rw [validMoves_append, validMoves_append, validMoves_append]
        refine ⟨⟨⟨tr₁.valid, ?_⟩, ?_⟩, ?_⟩
        · rw [tr₁.final_eq]
          have hv := validMoves_pinMoves (binaryTreeDAG h) {u₁} ∅ tr₂.moves tr₂.valid
          simpa only [Finset.empty_union] using hv
        · rw [hrun2]
          refine ⟨?_, trivial⟩
          simp only [validMove]
          rw [hpreds]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
          tauto
        · rw [runMoves_append, hrun2]
          exact validMoves_clearExcept (binaryTreeDAG h) _ _
      have hfin : runMoves ∅ ms = {v} := by
        rw [runMoves_append, runMoves_append, hrun2]
        simp only [runMoves, applyMove]
        rw [runMoves_clearExcept]
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨⟨ms, hval, hfin⟩, ?_⟩
      unfold PebbleTrace.maxPebbles
      rw [peakPebbles_append, peakPebbles_append, peakPebbles_append,
        hrun2, runMoves_append, hrun2, tr₁.final_eq]
      simp only [runMoves, applyMove]
      have htr1' : peakPebbles ∅ tr₁.moves ≤ d + 2 := htr₁
      have htr2' : peakPebbles ∅ tr₂.moves ≤ d + 2 := htr₂
      have hp2 : peakPebbles {u₁} (pinMoves {u₁} tr₂.moves) ≤ 1 + peakPebbles ∅ tr₂.moves := by
        have h := peakPebbles_pinMoves_le {u₁} ∅ tr₂.moves
        simpa only [Finset.empty_union, Finset.card_singleton] using h
      have hcard3 : (insert v ({u₂} ∪ {u₁} : Finset (Fin N))).card ≤ 3 := by
        calc (insert v ({u₂} ∪ {u₁} : Finset (Fin N))).card
            ≤ ({u₂} ∪ {u₁} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({u₂} : Finset (Fin N)).card + ({u₁} : Finset (Fin N)).card + 1 :=
              Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ = 3 := by simp
      have hp3 : peakPebbles ({u₂} ∪ {u₁} : Finset (Fin N)) [.place v] ≤ d + 1 + 2 := by
        simp only [peakPebbles, applyMove]
        have hu : ({u₂} ∪ {u₁} : Finset (Fin N)).card ≤ 2 := by
          calc ({u₂} ∪ {u₁} : Finset (Fin N)).card
              ≤ ({u₂} : Finset (Fin N)).card + ({u₁} : Finset (Fin N)).card :=
                Finset.card_union_le _ _
            _ = 2 := by simp
        omega
      have hp4 : peakPebbles (insert v ({u₂} ∪ {u₁}))
          (clearExcept (insert v ({u₂} ∪ {u₁})) {v}) ≤ d + 1 + 2 := by
        have := peakPebbles_clearExcept_le (insert v ({u₂} ∪ {u₁})) {v}
        omega
      exact max_le (max_le (max_le (by omega) (by omega)) hp3) hp4
    · have hpreds : (binaryTreeDAG h).preds v = ∅ := by
        simp only [binaryTreeDAG]
        exact dite_eq_right_iff.mpr fun hc => absurd hc hch
      refine ⟨⟨[.place v], ⟨by simp [validMove, hpreds], trivial⟩, by simp [runMoves, applyMove]⟩, ?_⟩
      unfold PebbleTrace.maxPebbles
      simp only [peakPebbles, applyMove, Finset.card_empty]
      have hcard : (insert v (∅ : Finset (Fin N))).card ≤ 1 := by simp
      omega

/-- Number of vertices in a height-`h` pyramid DAG: `h * (h + 1) / 2`. -/
def pyrVerts (h : ℕ) : ℕ := h * (h + 1) / 2

/-- Vertex index of `(row, col)` (where `row < h` and `col < h - row`) in a height-`h` pyramid,
ordered bottom-up (row `0` has `h` sources, row `h - 1` has `1` apex). -/
def pyrIdx (h row col : ℕ) : ℕ :=
  (pyrVerts h - pyrVerts (h - row)) + col

/-- Inverse decoding of a vertex index `idx < pyrVerts h` into its `(row, col)` coordinates. -/
def pyrCoordsAux (h : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, idx => (h, idx)
  | rem + 1, idx =>
    let row := h - (rem + 1)
    if idx < rem + 1 then (row, idx)
    else pyrCoordsAux h rem (idx - (rem + 1))

/-- Row coordinate of vertex `v` in `pyramidDAG h`. -/
def pyrRow (h : ℕ) (v : Fin (pyrVerts h)) : ℕ := (pyrCoordsAux h h v.val).1

/-- Column coordinate of vertex `v` in `pyramidDAG h`. -/
def pyrCol (h : ℕ) (v : Fin (pyrVerts h)) : ℕ := (pyrCoordsAux h h v.val).2

/-- Arithmetic identity: `pyrVerts (r + 1) = pyrVerts r + (r + 1)`. -/
theorem pyrVerts_succ (r : ℕ) : pyrVerts (r + 1) = pyrVerts r + (r + 1) := by
  unfold pyrVerts
  have h1 : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega)]

/-- `pyrCoordsAux` preserves `row < h`, `col < h - row`, and exact index reconstruction. -/
theorem pyrCoordsAux_spec (h : ℕ) :
    ∀ (rem : ℕ), rem ≤ h → ∀ idx < pyrVerts rem,
      let p := pyrCoordsAux h rem idx
      h - rem ≤ p.1 ∧ p.1 < h ∧ p.2 < h - p.1 ∧
        pyrVerts h - pyrVerts (h - p.1) + p.2 = pyrVerts h - pyrVerts rem + idx := by
  intro rem
  induction rem with
  | zero =>
    intro _ idx hlt
    simp [pyrVerts] at hlt
  | succ rem ih =>
    intro hle idx hlt
    simp only [pyrCoordsAux]
    split_ifs with hlt1
    · have hsub : h - (h - (rem + 1)) = rem + 1 := by omega
      refine ⟨by omega, by omega, by omega, ?_⟩
      dsimp only
      rw [hsub]
    · have hstep : pyrVerts (rem + 1) = pyrVerts rem + (rem + 1) := pyrVerts_succ rem
      have hlt' : idx - (rem + 1) < pyrVerts rem := by omega
      have hih := ih (by omega) (idx - (rem + 1)) hlt'
      have hmono : pyrVerts (rem + 1) ≤ pyrVerts h := by
        unfold pyrVerts
        exact Nat.div_le_div_right (Nat.mul_le_mul hle (Nat.add_le_add_right hle 1))
      refine ⟨by omega, hih.2.1, hih.2.2.1, ?_⟩
      have := hih.2.2.2
      omega

/-- Exact specification of `pyrRow` and `pyrCol`. -/
theorem pyrCoords_spec (h : ℕ) (v : Fin (pyrVerts h)) :
    pyrRow h v < h ∧ pyrCol h v < h - pyrRow h v ∧
      pyrIdx h (pyrRow h v) (pyrCol h v) = v.val := by
  have hspec := pyrCoordsAux_spec h h le_rfl v.val v.isLt
  refine ⟨hspec.2.1, hspec.2.2.1, ?_⟩
  unfold pyrIdx pyrRow pyrCol
  simpa using hspec.2.2.2

/-- Monotonicity of `pyrVerts`. -/
private theorem pyrVerts_mono {a b : ℕ} (h : a ≤ b) : pyrVerts a ≤ pyrVerts b := by
  unfold pyrVerts
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

/-- Height-`h` pyramid DAG (`h * (h + 1) / 2` vertices, max in-degree `2`): every vertex at
`(row, col)` with `row ≥ 1` has predecessors `(row - 1, col)` and `(row - 1, col + 1)`. -/
def pyramidDAG (h : ℕ) : BoundedDAG (pyrVerts h) 2 where
  preds v :=
    let r := pyrRow h v
    let c := pyrCol h v
    if hr : 0 < r then
      have hspec := pyrCoords_spec h v
      have hm1 : pyrVerts (h - (r - 1)) ≤ pyrVerts h := pyrVerts_mono (by omega)
      have hm2 : pyrVerts (h - (r - 1)) = pyrVerts (h - r) + (h - r + 1) := by
        have : h - (r - 1) = (h - r) + 1 := by omega
        rw [this, pyrVerts_succ]
      ({ Fin.mk (pyrIdx h (r - 1) c) (by unfold pyrIdx; omega),
         Fin.mk (pyrIdx h (r - 1) (c + 1)) (by unfold pyrIdx; omega) } : Finset (Fin (pyrVerts h)))
    else ∅
  acyclic v u hu := by
    dsimp only at hu
    split_ifs at hu with hr
    · have hspec := pyrCoords_spec h v
      have hm1 : pyrVerts (h - (pyrRow h v - 1)) ≤ pyrVerts h := pyrVerts_mono (by omega)
      have hm2 : pyrVerts (h - (pyrRow h v - 1)) =
          pyrVerts (h - pyrRow h v) + (h - pyrRow h v + 1) := by
        have : h - (pyrRow h v - 1) = (h - pyrRow h v) + 1 := by omega
        rw [this, pyrVerts_succ]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> (dsimp only [pyrIdx] at hspec ⊢; omega)
    · simp at hu
  indeg_le v := by
    dsimp only
    split_ifs with hr
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
    · simp

/-- `pyrRow` of any predecessor in `pyramidDAG h` is strictly smaller than `pyrRow h v`. -/
theorem pyrRow_pred_lt (h : ℕ) {v u : Fin (pyrVerts h)} (hu : u ∈ (pyramidDAG h).preds v) :
    pyrRow h u < pyrRow h v := by
  have hvspec := pyrCoords_spec h v
  have huspec := pyrCoords_spec h u
  simp only [pyramidDAG] at hu
  split_ifs at hu with hr
  · have hm1 : pyrVerts (h - (pyrRow h v - 1)) ≤ pyrVerts h := pyrVerts_mono (by omega)
    have hm2 : pyrVerts (h - (pyrRow h v - 1)) =
        pyrVerts (h - pyrRow h v) + (h - pyrRow h v + 1) := by
      have : h - (pyrRow h v - 1) = (h - pyrRow h v) + 1 := by omega
      rw [this, pyrVerts_succ]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    -- `u.val < pyrVerts h - pyrVerts (h - pyrRow h v)` implies `pyrRow h u < pyrRow h v`.
    have hult : u.val < pyrVerts h - pyrVerts (h - pyrRow h v) := by
      rcases hu with rfl | rfl <;> (dsimp only [pyrIdx] at *; omega)
    by_contra hge
    push Not at hge
    have hm3 : pyrVerts (h - pyrRow h u) ≤ pyrVerts (h - pyrRow h v) := pyrVerts_mono (by omega)
    have hEq := huspec.2.2
    unfold pyrIdx at hEq
    omega
  · simp at hu

/-- **Concrete Witness 3 (Pyramid DAG — `O(√n)` Pebbles):** Every vertex of `pyramidDAG h`
(`h * (h + 1) / 2` vertices) is black-pebblable with at most `h + 1` pebbles (matching Cook's
classic pyramid bound). -/
theorem pyramidDAG_pebbling_ub (h : ℕ) :
    ∀ v : Fin (pyrVerts h), ∃ tr : PebbleTrace (pyramidDAG h) v, tr.maxPebbles ≤ h + 1 := by
  -- Prove by induction on `r`: every vertex with `pyrRow h v ≤ r` needs at most `r + 2` pebbles
  -- (and row `0` needs only `1` pebble, so row `r` actually needs at most `r + 1` when `r = 0`,
  -- and at most `r + 2` for `r ≥ 1`, hence `≤ h + 1` since `pyrRow h v ≤ h - 1`!).
  suffices hrec : ∀ (r : ℕ) (v : Fin (pyrVerts h)), pyrRow h v ≤ r →
      ∃ tr : PebbleTrace (pyramidDAG h) v, tr.maxPebbles ≤ r + 2 by
    intro v
    have hrow := (pyrCoords_spec h v).1
    exact hrec (h - 1) v (by omega) |> fun ⟨tr, htr⟩ => ⟨tr, by omega⟩
  intro r
  induction r with
  | zero =>
    intro v hrow
    have hpreds : (pyramidDAG h).preds v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have := pyrRow_pred_lt h hu
      omega
    refine ⟨⟨[.place v], ⟨by simp [validMove, hpreds], trivial⟩, by simp [runMoves, applyMove]⟩, ?_⟩
    unfold PebbleTrace.maxPebbles
    simp only [peakPebbles, applyMove, Finset.card_empty]
    have hcard : (insert v (∅ : Finset (Fin (pyrVerts h)))).card ≤ 1 := by simp
    omega
  | succ r ih =>
    intro v hrow
    by_cases hr0 : pyrRow h v = 0
    · obtain ⟨tr, htr⟩ := ih v (by omega)
      exact ⟨tr, by omega⟩
    · have hrpos : 0 < pyrRow h v := by omega
      have hspec := pyrCoords_spec h v
      have hm1 : pyrVerts (h - (pyrRow h v - 1)) ≤ pyrVerts h := pyrVerts_mono (by omega)
      have hm2 : pyrVerts (h - (pyrRow h v - 1)) =
          pyrVerts (h - pyrRow h v) + (h - pyrRow h v + 1) := by
        have : h - (pyrRow h v - 1) = (h - pyrRow h v) + 1 := by omega
        rw [this, pyrVerts_succ]
      let u₁ : Fin (pyrVerts h) := ⟨pyrIdx h (pyrRow h v - 1) (pyrCol h v), by unfold pyrIdx; omega⟩
      let u₂ : Fin (pyrVerts h) := ⟨pyrIdx h (pyrRow h v - 1) (pyrCol h v + 1), by unfold pyrIdx; omega⟩
      have hpreds : (pyramidDAG h).preds v = {u₁, u₂} := by
        simp only [pyramidDAG]
        split_ifs
        rfl
      have hu1_mem : u₁ ∈ (pyramidDAG h).preds v := by rw [hpreds]; simp
      have hu2_mem : u₂ ∈ (pyramidDAG h).preds v := by rw [hpreds]; simp
      have hu1_r : pyrRow h u₁ ≤ r := by have := pyrRow_pred_lt h hu1_mem; omega
      have hu2_r : pyrRow h u₂ ≤ r := by have := pyrRow_pred_lt h hu2_mem; omega
      obtain ⟨tr₁, htr₁⟩ := ih u₁ hu1_r
      obtain ⟨tr₂, htr₂⟩ := ih u₂ hu2_r
      let ms := tr₁.moves ++ pinMoves {u₁} tr₂.moves ++ [.place v] ++
        clearExcept (insert v ({u₂} ∪ {u₁})) {v}
      have hrun2 : runMoves ∅ (tr₁.moves ++ pinMoves {u₁} tr₂.moves) = {u₂} ∪ {u₁} := by
        rw [runMoves_append, tr₁.final_eq]
        have hr := runMoves_pinMoves {u₁} ∅ tr₂.moves
        rw [Finset.empty_union, tr₂.final_eq] at hr
        exact hr
      have hval : validMoves (pyramidDAG h) ∅ ms := by
        rw [validMoves_append, validMoves_append, validMoves_append]
        refine ⟨⟨⟨tr₁.valid, ?_⟩, ?_⟩, ?_⟩
        · rw [tr₁.final_eq]
          have hv := validMoves_pinMoves (pyramidDAG h) {u₁} ∅ tr₂.moves tr₂.valid
          simpa only [Finset.empty_union] using hv
        · rw [hrun2]
          refine ⟨?_, trivial⟩
          simp only [validMove]
          rw [hpreds]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
          tauto
        · rw [runMoves_append, hrun2]
          exact validMoves_clearExcept (pyramidDAG h) _ _
      have hfin : runMoves ∅ ms = {v} := by
        rw [runMoves_append, runMoves_append, hrun2]
        simp only [runMoves, applyMove]
        rw [runMoves_clearExcept]
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨⟨ms, hval, hfin⟩, ?_⟩
      unfold PebbleTrace.maxPebbles
      rw [peakPebbles_append, peakPebbles_append, peakPebbles_append,
        hrun2, runMoves_append, hrun2, tr₁.final_eq]
      simp only [runMoves, applyMove]
      have htr1' : peakPebbles ∅ tr₁.moves ≤ r + 2 := htr₁
      have htr2' : peakPebbles ∅ tr₂.moves ≤ r + 2 := htr₂
      have hp2 : peakPebbles {u₁} (pinMoves {u₁} tr₂.moves) ≤ 1 + peakPebbles ∅ tr₂.moves := by
        have h := peakPebbles_pinMoves_le {u₁} ∅ tr₂.moves
        simpa only [Finset.empty_union, Finset.card_singleton] using h
      have hcard3 : (insert v ({u₂} ∪ {u₁} : Finset (Fin (pyrVerts h)))).card ≤ 3 := by
        calc (insert v ({u₂} ∪ {u₁} : Finset (Fin (pyrVerts h)))).card
            ≤ ({u₂} ∪ {u₁} : Finset (Fin (pyrVerts h))).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({u₂} : Finset (Fin (pyrVerts h))).card +
                ({u₁} : Finset (Fin (pyrVerts h))).card + 1 :=
              Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ = 3 := by simp
      have hp3 : peakPebbles ({u₂} ∪ {u₁} : Finset (Fin (pyrVerts h))) [.place v] ≤ r + 1 + 2 := by
        simp only [peakPebbles, applyMove]
        have hu : ({u₂} ∪ {u₁} : Finset (Fin (pyrVerts h))).card ≤ 2 := by
          calc ({u₂} ∪ {u₁} : Finset (Fin (pyrVerts h))).card
              ≤ ({u₂} : Finset (Fin (pyrVerts h))).card +
                  ({u₁} : Finset (Fin (pyrVerts h))).card := Finset.card_union_le _ _
            _ = 2 := by simp
        omega
      have hp4 : peakPebbles (insert v ({u₂} ∪ {u₁}))
          (clearExcept (insert v ({u₂} ∪ {u₁})) {v}) ≤ r + 1 + 2 := by
        have := peakPebbles_clearExcept_le (insert v ({u₂} ∪ {u₁})) {v}
        omega
      exact max_le (max_le (max_le (by omega) (by omega)) hp3) hp4

/-- **Strict Sublinear Space-Savings Theorem:** For every tape count `k`, finite state set `Q`,
and tape alphabet `Γ`, for all `T ≥ 2 ^ (2 * hpvSpaceConst k Q Γ + 4)`, the HPV77 simulation
uses strictly less than `T` bits of space (`hpv77TotalSpaceBits k Q Γ T < T`). -/
theorem hpv77_strict_space_savings (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ]
    {T : ℕ} (hT : 2 ^ (2 * hpvSpaceConst k Q Γ + 4) ≤ T) :
    hpv77TotalSpaceBits k Q Γ T < T := by
  set C := hpvSpaceConst k Q Γ
  have hLge : 2 * C + 4 ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by omega) hT
  have hT2 : 2 ≤ T := le_trans (Nat.le_self_pow (by omega) 2) hT
  have hrat := hpv77TotalSpaceBits_le_rat k Q Γ hT2
  have hLpos : (0 : ℚ) < (Nat.log 2 T : ℚ) := by
    have : 0 < Nat.log 2 T := by omega
    exact_mod_cast this
  have hLbig : (2 * (C : ℚ)) < (Nat.log 2 T : ℚ) := by
    have : 2 * C < Nat.log 2 T := by omega
    exact_mod_cast this
  have hTpos : (0 : ℚ) < (T : ℚ) := by
    have : 0 < T := by omega
    exact_mod_cast this
  have hstrict : (2 * (C : ℚ)) * (T : ℚ) / (Nat.log 2 T : ℚ) < (T : ℚ) := by
    rw [div_lt_iff₀ hLpos]
    have hmul := mul_lt_mul_of_pos_right hLbig hTpos
    linarith
  have hltq : (hpv77TotalSpaceBits k Q Γ T : ℚ) < (T : ℚ) := lt_of_le_of_lt hrat hstrict
  exact_mod_cast hltq

/-- Concrete `1`-tape binary `BlockTM` (toggles state and steps right) witnessing non-vacuous
semantic equivalence and strict `space < T` savings. -/
def toggleBlockTM : BlockTM 1 Bool Bool where
  start := false
  blank := false
  δ s sym := (!s, fun _ => sym ⟨0, by decide⟩, fun _ => .right)

/-- Concrete non-vacuous witness of the HPV77 simulation: on `toggleBlockTM` at explicit time
`T₀ = 2 ^ (2 * hpvSpaceConst 1 Bool Bool + 4)`, the simulator matches `toggleBlockTM.evalTM x T₀`
verbatim while using strictly fewer than `T₀` bits of space. -/
theorem toggleBlockTM_strict_space_savings (x : List Bool) :
    let T₀ := 2 ^ (2 * hpvSpaceConst 1 Bool Bool + 4)
    have hT₀ : 1 ≤ T₀ := Nat.one_le_pow _ _ (by omega)
    simSpaceBounded toggleBlockTM x T₀ hT₀ le_rfl = toggleBlockTM.evalTM x T₀ ∧
    hpv77TotalSpaceBits 1 Bool Bool T₀ < T₀ := by
  intro T₀ hT₀
  exact ⟨simSpaceBounded_eq_evalTM toggleBlockTM x T₀ hT₀ le_rfl,
    hpv77_strict_space_savings 1 Bool Bool le_rfl⟩

end PNP.HPV77TimeSpaceSimulationTheorem
