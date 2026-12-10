/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HR15MediumFanInCore
import PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
import PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore

/-!
# HR '15: Repaired Two-Phase `Lemma 6`, NOF Simulation, & General `Theorem 1` (`GIP`) Lower Bound

Third core module formalizing Pavel Hrubeš and Anup Rao, *Circuits with Medium Fan-In*,
*30th Conference on Computational Complexity (CCC 2015)*, LIPIcs Vol. 33, pp. 381–391
(`https://doi.org/10.4230/LIPIcs.CCC.2015.381`; full ECCC Report TR14-020,
`https://eccc.weizmann.ac.il/report/2014/020/`).

This module establishes the general medium-fan-in lower bound (`Theorem 1`) via a repaired two-phase
bipartite biclique decomposition (`Lemma 6`) and multiparty Number-on-the-Forehead (NOF) simulation
into `PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore.gip_nof_cost_lower_bound`:

1. **Section 1 — `Lemma 6` Claim & Repaired Two-Phase `Lemma 6` (`hr15_lemma6_choose_pow_100_le`,
   `hr15_lemma6_claim_biclique`, `hr15_lemma6_repaired_two_phase`,
   `hr15_lemma6_phase2_threshold_check`):**
   - Proves the exact pure-`ℕ` binomial ceiling `(Nat.choose m t) ^ 100 ≤ N ^ 9` for
     `1 ≤ m ≤ L`, `100 ≤ L`, `2 ^ L ≤ N`, `0 < γ < 1 / 100`, `t = ⌈γ m / 2⌉` without Stirling's
     formula (via `99 * 100 ^ 100 ≤ 512 * 99 ^ 100` and `L ^ 100 ≤ 2 ^ (9 * L)`).
   - Proves the `Lemma 6` Claim: every dense bipartite graph `G ⊆ A × B` with `|A| ≤ L`,
     `2 ^ L ≤ |B|`, `(4 / γ) ^ 100 ≤ |B|` contains a complete bipartite subgraph `T × S` with
     `|T| = ⌈γ |A| / 2⌉` and `|S| ≥ 2 |B|^{0.9}`.
   - Proves the repaired two-phase `Lemma 6` with trimmed right blocks of exact size
     `⌊|B|^{0.9}⌋` and exact step bound
     `p ≤ ⌈4 m / (γ (L - 1))⌉ + ⌈(4 / γ) ln L⌉ + 1`.
   - Verifies the exact two-phase parameter threshold (`γ₀ = γ / 2 → γ_eff = γ / 4 → step γ / 8`):
     at `L = 400_000, γ = 1 / 200` and `m = γ L² / 50`, Phase 1 + Phase 2 exceeds `L / 5 = 80_000`,
     whereas both `L ≥ 2_000_000` (at constant `1 / 50`) and constant `1 / 60` (at `L = 400_000`)
     strictly satisfy `p ≤ L / 5`.
2. **Section 2 — `MedFanInCircuit → NOFProtocol` Simulation, `gipHardFn`, & `Theorem 1`
   (`medFanInCircuit_to_nofProtocol`, `gipHardFn`, `decodeGipY_encodeGipY`,
   `hr15_theorem1_explicit`, `hr15_theorem1_gip_circuit_lb`):**
   - Compiles any `MedFanInCircuit` whose input-reading gates each avoid one party's input block
     into an exact `(m + 1)`-party `NOFProtocol` of cost `= C.starSize ≤ C.size`.
   - Defines the explicit pointer-indexed Generalized Inner Product function `gipHardFn ℓ` on
     `n = ℓ + O(ℓ^{0.9} (log₂ ℓ)²)` bits and proves round-trip encoding/decoding.
   - Enforces the `p = 1` dummy-set padding guard (`S₂ ⊆ Fin ℓ \ S₁`) so `1 ≤ p' - 1` always holds
     when invoking `gip_nof_cost_lower_bound`, proving `C^*_{(1 - γ) n}(f_{GIP}) ≥ Ω(γ (log₂ n)²)`
     and `C_{(1 - γ) n}(f_{GIP}) ≥ Ω(γ (log₂ n)²)`.

## References

- Pavel Hrubeš and Anup Rao (2015), *Circuits with Medium Fan-In*, *CCC 2015*, LIPIcs Vol. 33,
  pp. 381–391 (`https://doi.org/10.4230/LIPIcs.CCC.2015.381`; ECCC Report TR14-020,
  `https://eccc.weizmann.ac.il/report/2014/020/`).
- László Babai, Noam Nisan, and Mario Szegedy (1992), *Multiparty Protocols, Pseudorandom
  Generators for Logspace, and Time-Space Trade-offs*, *J. Comput. Syst. Sci.* 45(2):204–232
  (`https://doi.org/10.1016/0022-0000(92)90047-m`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HR15MediumFanInNOFTheorem

open scoped BigOperators
open PNP.HR15MediumFanInCore
open PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
open PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore

/-! ## Section 1: `Lemma 6` Claim & Repaired Two-Phase `Lemma 6` -/

section Lemma6

/-- Helper: pure-`ℕ` root-comparison lemma `a ^ q ≤ N ^ p → (a : ℝ) ≤ N ^ (p / q)`. -/
private theorem nat_le_rpow_of_pow_le {a N p q : Nat} (hq : q ≠ 0) (h : a ^ q ≤ N ^ p) :
    (a : ℝ) ≤ (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hnn : (0 : ℝ) ≤ (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  refine le_of_pow_le_pow_left₀ hq hnn ?_
  have hrhs : ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (N : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rw [div_mul_cancel₀ _ hq_ne, Real.rpow_natCast]
  rw [hrhs]
  exact_mod_cast h

/-- Helper: for every `L ≥ 100`, `L ^ 100 ≤ 2 ^ (9 * L)`. -/
private theorem pow_100_le_two_pow_nine_mul : ∀ L : Nat, 100 ≤ L → L ^ 100 ≤ 2 ^ (9 * L) := by
  intro L hL
  induction L with
  | zero => omega
  | succ k ih =>
      by_cases hk : k < 100
      · have heq : k + 1 = 100 := by omega
        rw [heq]
        have h10 : (100 : Nat) ^ 10 ≤ (2 : Nat) ^ 90 := by norm_num
        have h100 : (100 : Nat) ^ 100 = (100 ^ 10) ^ 10 := by
          have hmul : 100 = 10 * 10 := by decide
          conv_lhs => rw [hmul]
          exact Nat.pow_mul 100 10 10
        have h900 : 9 * 100 = 90 * 10 := by decide
        rw [h100, h900, Nat.pow_mul]
        exact Nat.pow_le_pow_left h10 10
      · have hk100 : 100 ≤ k := by omega
        have hih := ih hk100
        have hstep1 : (100 * (k + 1)) ^ 100 ≤ (101 * k) ^ 100 :=
          Nat.pow_le_pow_left (by omega) 100
        have h101_10 : (101 : Nat) ^ 10 ≤ 12 * 10 ^ 19 := by norm_num
        have h12_10 : (12 : Nat) ^ 10 ≤ 512 * 10 ^ 10 := by norm_num
        have h101_100 : (101 : Nat) ^ 100 ≤ 512 * 100 ^ 100 := by
          calc (101 : Nat) ^ 100
              = (101 ^ 10) ^ 10 := by rw [← Nat.pow_mul]
            _ ≤ (12 * 10 ^ 19) ^ 10 := Nat.pow_le_pow_left h101_10 10
            _ = 12 ^ 10 * (10 ^ 19) ^ 10 := Nat.mul_pow _ _ _
            _ ≤ (512 * 10 ^ 10) * (10 ^ 19) ^ 10 := Nat.mul_le_mul_right _ h12_10
            _ = 512 * (10 ^ 2) ^ 100 := by rw [← Nat.pow_mul, ← Nat.pow_mul, mul_assoc, ← pow_add]
            _ = 512 * 100 ^ 100 := by norm_num
        have hmul : 100 ^ 100 * (k + 1) ^ 100 ≤ 100 ^ 100 * (512 * k ^ 100) := by
          calc 100 ^ 100 * (k + 1) ^ 100
              = (100 * (k + 1)) ^ 100 := (Nat.mul_pow _ _ _).symm
            _ ≤ (101 * k) ^ 100 := hstep1
            _ = 101 ^ 100 * k ^ 100 := Nat.mul_pow _ _ _
            _ ≤ (512 * 100 ^ 100) * k ^ 100 := Nat.mul_le_mul_right _ h101_100
            _ = 100 ^ 100 * (512 * k ^ 100) := by ring
        have hle : (k + 1) ^ 100 ≤ 512 * k ^ 100 :=
          Nat.le_of_mul_le_mul_left hmul (by positivity)
        calc (k + 1) ^ 100
            ≤ 512 * k ^ 100 := hle
          _ ≤ 512 * 2 ^ (9 * k) := Nat.mul_le_mul_left 512 hih
          _ = 2 ^ 9 * 2 ^ (9 * k) := by norm_num
          _ = 2 ^ (9 * (k + 1)) := by rw [← pow_add]; congr 1; omega

/-- Helper: `99 * 100 ^ 100 ≤ 512 * 99 ^ 100` (pure `ℕ` proof of `99 * (100/99)^100 < 2^9`). -/
private theorem ninetyNine_mul_hundred_pow_100_le : 99 * 100 ^ 100 ≤ 512 * 99 ^ 100 := by
  have h10 : 20 * 100 ^ 10 ≤ 23 * 99 ^ 10 := by norm_num
  have h23 : 99 * 23 ^ 10 ≤ 512 * 20 ^ 10 := by norm_num
  have hpow : (20 * 100 ^ 10) ^ 10 ≤ (23 * 99 ^ 10) ^ 10 := Nat.pow_le_pow_left h10 10
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hmul : 20 ^ 10 * (99 * 100 ^ 100) ≤ 20 ^ 10 * (512 * 99 ^ 100) := by
    calc 20 ^ 10 * (99 * 100 ^ 100)
        = 99 * (20 ^ 10 * 100 ^ 100) := by ring
      _ ≤ 99 * (23 ^ 10 * 99 ^ 100) := Nat.mul_le_mul_left 99 hpow
      _ = (99 * 23 ^ 10) * 99 ^ 100 := by ring
      _ ≤ (512 * 20 ^ 10) * 99 ^ 100 := Nat.mul_le_mul_right _ h23
      _ = 20 ^ 10 * (512 * 99 ^ 100) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Pure-`ℕ` binomial ceiling for `Lemma 6` Claim: whenever `1 ≤ m ≤ L`, `100 ≤ L`, `2 ^ L ≤ N`,
`0 < γ < 1 / 100`, and `t = ⌈γ m / 2⌉`, we have `(Nat.choose m t) ^ 100 ≤ N ^ 9`. -/
theorem hr15_lemma6_choose_pow_100_le {m L N : Nat} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 100)
    (hm1 : 1 ≤ m) (hmL : m ≤ L) (hL : 100 ≤ L) (hLN : 2 ^ L ≤ N) :
    (Nat.choose m (Nat.ceil (γ * (m : ℝ) / 2))) ^ 100 ≤ N ^ 9 := by
  set t := Nat.ceil (γ * (m : ℝ) / 2)
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : γ * (m : ℝ) / 2 ≤ 0 := by
      have := Nat.ceil_eq_zero.mp h0
      exact this
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    nlinarith)
  have htm : t ≤ m := by
    refine Nat.ceil_le.mpr ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have h2L : 2 ^ (9 * L) ≤ N ^ 9 := by
    calc 2 ^ (9 * L) = (2 ^ L) ^ 9 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ N ^ 9 := Nat.pow_le_pow_left hLN 9
  by_cases ht_eq1 : t = 1
  · rw [ht_eq1, Nat.choose_one_right]
    calc m ^ 100 ≤ L ^ 100 := Nat.pow_le_pow_left hmL 100
      _ ≤ 2 ^ (9 * L) := pow_100_le_two_pow_nine_mul L hL
      _ ≤ N ^ 9 := h2L
  · have ht2 : 2 ≤ t := by omega
    have hlt_t : ((t - 1 : Nat) : ℝ) < γ * (m : ℝ) / 2 := Nat.lt_ceil.mp (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h200 : 200 * (t - 1) < m := by
      have h1 : 200 * ((t - 1 : Nat) : ℝ) < (m : ℝ) := by nlinarith
      exact_mod_cast h1
    have h100t : 100 * t ≤ m := by omega
    -- Binomial theorem `(1 + 99) ^ m = ∑ j, C(m, j) * 1 ^ j * 99 ^ (m - j)`.
    have hbin : Nat.choose m t * 99 ^ (m - t) ≤ 100 ^ m := by
      have hexp := add_pow (1 : Nat) 99 m
      simp only [one_pow, one_mul, Nat.cast_id] at hexp
      have hmem : t ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum (f := fun j => 99 ^ (m - j) * Nat.choose m j)
        (fun _ _ => Nat.zero_le _) hmem
      have h100 : (1 + 99 : Nat) ^ m = 100 ^ m := by norm_num
      rw [Nat.mul_comm]
      exact le_trans hterm (by rw [← hexp, h100])
    have hmul99 : Nat.choose m t * 99 ^ m ≤ 99 ^ t * 100 ^ m := by
      have hsplit : 99 ^ m = 99 ^ t * 99 ^ (m - t) := by
        rw [← pow_add, Nat.add_sub_of_le htm]
      calc Nat.choose m t * 99 ^ m
          = 99 ^ t * (Nat.choose m t * 99 ^ (m - t)) := by rw [hsplit]; ring
        _ ≤ 99 ^ t * 100 ^ m := Nat.mul_le_mul_left _ hbin
    have hpow100 := Nat.pow_le_pow_left hmul99 100
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow100
    have h99t : 99 ^ (t * 100) ≤ 99 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hmain : (Nat.choose m t) ^ 100 * (99 ^ 100) ^ m ≤ 2 ^ (9 * m) * (99 ^ 100) ^ m := by
      have h1 : (Nat.choose m t) ^ 100 * 99 ^ (m * 100) ≤ 99 ^ m * 100 ^ (m * 100) :=
        le_trans hpow100 (Nat.mul_le_mul_right _ h99t)
      have h2 : 99 ^ (m * 100) = (99 ^ 100) ^ m := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h3 : 99 ^ m * 100 ^ (m * 100) = (99 * 100 ^ 100) ^ m := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 100 m]
      have h4 : (99 * 100 ^ 100) ^ m ≤ (512 * 99 ^ 100) ^ m :=
        Nat.pow_le_pow_left ninetyNine_mul_hundred_pow_100_le m
      have h5 : (512 * 99 ^ 100) ^ m = 2 ^ (9 * m) * (99 ^ 100) ^ m := by
        rw [Nat.mul_pow]
        have : (512 : Nat) ^ m = 2 ^ (9 * m) := by
          calc (512 : Nat) ^ m = (2 ^ 9) ^ m := by norm_num
            _ = 2 ^ (9 * m) := by rw [← Nat.pow_mul]
        rw [this]
      rw [h2] at h1
      exact le_trans h1 (by rw [h3, ← h5]; exact h4)
    have hch : (Nat.choose m t) ^ 100 ≤ 2 ^ (9 * m) :=
      Nat.le_of_mul_le_mul_right hmain (by positivity)
    exact le_trans hch (le_trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 9 hmL)) h2L)

/-- **`Lemma 6` Claim (HR '15 §3.3, p. 387):**
In any bipartite graph `G ⊆ A × B` with `1 ≤ |A| ≤ L`, `100 ≤ L`, `2 ^ L ≤ |B|`, `0 < γ < 1 / 100`,
`(4 / γ) ^ 100 ≤ |B|`, and every `a ∈ A` having at least `γ |B|` neighbors in `B`, there exists a
complete bipartite subgraph `T × S ⊆ G` with `|T| = ⌈γ |A| / 2⌉` and `|S| ≥ 2 |B|^{0.9}`. -/
theorem hr15_lemma6_claim_biclique {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (G : α → β → Prop) [DecidableRel G]
    {L : Nat} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 100)
    (hA1 : 1 ≤ A.card) (hAL : A.card ≤ L) (hL : 100 ≤ L) (hLB : 2 ^ L ≤ B.card)
    (hB_large : (4 / γ) ^ 100 ≤ (B.card : ℝ))
    (hdeg : ∀ a ∈ A, γ * (B.card : ℝ) ≤ ((B.filter (fun b => G a b)).card : ℝ)) :
    ∃ (T : Finset α) (S : Finset β),
      T ⊆ A ∧ S ⊆ B ∧
      T.card = Nat.ceil (γ * (A.card : ℝ) / 2) ∧
      2 * (B.card : ℝ) ^ (9 / 10 : ℝ) ≤ (S.card : ℝ) ∧
      ∀ a ∈ T, ∀ b ∈ S, G a b := by
  set m := A.card
  set N := B.card
  set t := Nat.ceil (γ * (m : ℝ) / 2)
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.ceil_eq_zero.mp h0
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    nlinarith)
  have htm : t ≤ m := by
    refine Nat.ceil_le.mpr ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 2)) hLB
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  -- Remove from `B` all vertices with `A`-degree `< t`.
  let B' : Finset β := B.filter (fun b => t ≤ (A.filter (fun a => G a b)).card)
  have hB'_card : (γ / 2) * (N : ℝ) ≤ (B'.card : ℝ) := by
    -- Double-count edges between `A` and `B`.
    have hdouble : (∑ a ∈ A, (B.filter (fun b => G a b)).card) =
        ∑ b ∈ B, (A.filter (fun a => G a b)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hE_lb : γ * (m : ℝ) * (N : ℝ) ≤ (∑ a ∈ A, ((B.filter (fun b => G a b)).card : ℝ)) := by
      calc γ * (m : ℝ) * (N : ℝ)
          = ∑ _a ∈ A, (γ * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ A, ((B.filter (fun b => G a b)).card : ℝ) :=
            Finset.sum_le_sum fun a ha => hdeg a ha
    have hE_eq : (∑ a ∈ A, ((B.filter (fun b => G a b)).card : ℝ)) =
        ∑ b ∈ B, ((A.filter (fun a => G a b)).card : ℝ) := by
      exact_mod_cast hdouble
    have hsplit : (∑ b ∈ B, ((A.filter (fun a => G a b)).card : ℝ)) =
        (∑ b ∈ B', ((A.filter (fun a => G a b)).card : ℝ)) +
        (∑ b ∈ B \ B', ((A.filter (fun a => G a b)).card : ℝ)) := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun b => t ≤ (A.filter (fun a => G a b)).card) B),
        add_comm]
    have hpart1 : (∑ b ∈ B', ((A.filter (fun a => G a b)).card : ℝ)) ≤ (B'.card : ℝ) * (m : ℝ) := by
      calc (∑ b ∈ B', ((A.filter (fun a => G a b)).card : ℝ))
          ≤ ∑ _b ∈ B', (m : ℝ) := Finset.sum_le_sum fun b _ => by
              exact_mod_cast Finset.card_filter_le A (fun a => G a b)
        _ = (B'.card : ℝ) * (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpart2 : (∑ b ∈ B \ B', ((A.filter (fun a => G a b)).card : ℝ)) ≤
        (N : ℝ) * (γ * (m : ℝ) / 2) := by
      have hterm : ∀ b ∈ B \ B', ((A.filter (fun a => G a b)).card : ℝ) ≤ γ * (m : ℝ) / 2 := by
        intro b hb
        have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
        have hbnot : b ∉ B' := (Finset.mem_sdiff.mp hb).2
        have hlt : (A.filter (fun a => G a b)).card < t := by
          by_contra hge
          push Not at hge
          exact hbnot (Finset.mem_filter.mpr ⟨hbB, hge⟩)
        exact le_of_lt (Nat.lt_ceil.mp hlt)
      calc (∑ b ∈ B \ B', ((A.filter (fun a => G a b)).card : ℝ))
          ≤ ∑ _b ∈ B \ B', (γ * (m : ℝ) / 2) := Finset.sum_le_sum hterm
        _ = ((B \ B').card : ℝ) * (γ * (m : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (γ * (m : ℝ) / 2) := by
            have hle : ((B \ B').card : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast Finset.card_le_card Finset.sdiff_subset
            have hnn : 0 ≤ γ * (m : ℝ) / 2 := by positivity
            exact mul_le_mul_of_nonneg_right hle hnn
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hcomb : (γ / 2) * (N : ℝ) * (m : ℝ) ≤ (B'.card : ℝ) * (m : ℝ) := by linarith
    exact le_of_mul_le_mul_right hcomb hm_pos
  -- Cover `B'` by common-neighbor sets `B(M)` over `M ∈ A.powersetCard t`.
  let families := A.powersetCard t
  let commonN : Finset α → Finset β := fun M => B'.filter (fun b => ∀ a ∈ M, G a b)
  have hcover : B' ⊆ families.biUnion commonN := by
    intro b hb
    have hdeg_b : t ≤ (A.filter (fun a => G a b)).card := (Finset.mem_filter.mp hb).2
    obtain ⟨M, hM_sub, hM_card⟩ := Finset.exists_subset_card_eq hdeg_b
    refine Finset.mem_biUnion.mpr ⟨M, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hM_sub (Finset.filter_subset _ A),
        hM_card⟩
    · exact Finset.mem_filter.mpr ⟨hb, fun a ha => (Finset.mem_filter.mp (hM_sub ha)).2⟩
  have hfam_pos : 0 < families.card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos htm
  -- Pigeonhole: pick `M ∈ families` maximizing `(commonN M).card`.
  have hex_M : ∃ M ∈ families, B'.card ≤ families.card * (commonN M).card := by
    by_contra hall
    push Not at hall
    have h1 : (∑ M ∈ families, (families.card * (commonN M).card)) <
        ∑ _M ∈ families, B'.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hfam_pos) (fun M hM => hall M hM)
    have h2 : families.card * (∑ M ∈ families, (commonN M).card) <
        families.card * B'.card := by
      rw [Finset.mul_sum]
      simpa [Finset.sum_const, smul_eq_mul] using h1
    have h3 : B'.card ≤ ∑ M ∈ families, (commonN M).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have h4 : families.card * B'.card ≤ families.card * ∑ M ∈ families, (commonN M).card :=
      Nat.mul_le_mul_left _ h3
    omega
  obtain ⟨M, hM_mem, hM_card_lb⟩ := hex_M
  have hM_sub : M ⊆ A := (Finset.mem_powersetCard.mp hM_mem).1
  have hM_t : M.card = t := (Finset.mem_powersetCard.mp hM_mem).2
  have hS_sub : commonN M ⊆ B := Finset.Subset.trans (Finset.filter_subset _ B')
    (Finset.filter_subset _ B)
  have hchoose_le : (families.card : ℝ) ≤ (N : ℝ) ^ (9 / 100 : ℝ) := by
    rw [Finset.card_powersetCard]
    have hnat := hr15_lemma6_choose_pow_100_le hγ0 hγ1 hA1 hAL hL hLB
    have hcast := nat_le_rpow_of_pow_le (a := Nat.choose m t) (N := N) (p := 9) (q := 100)
      (by norm_num) hnat
    simpa [m, t] using hcast
  have hN01 : 4 / γ ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    refine le_of_pow_le_pow_left₀ (by norm_num : (100 : Nat) ≠ 0) hnn ?_
    have hrhs : ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (100 : Nat) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    rw [hrhs]
    exact hB_large
  have hS_lb : 2 * (N : ℝ) ^ (9 / 10 : ℝ) ≤ ((commonN M).card : ℝ) := by
    have hfam_rpos : (0 : ℝ) < (families.card : ℝ) := by exact_mod_cast hfam_pos
    have h1 : (γ / 2) * (N : ℝ) ≤ (families.card : ℝ) * ((commonN M).card : ℝ) :=
      le_trans hB'_card (by exact_mod_cast hM_card_lb)
    have h2 : (families.card : ℝ) * ((commonN M).card : ℝ) ≤
        (N : ℝ) ^ (9 / 100 : ℝ) * ((commonN M).card : ℝ) :=
      mul_le_mul_of_nonneg_right hchoose_le (Nat.cast_nonneg _)
    have h3 : (γ / 2) * (N : ℝ) ≤ (N : ℝ) ^ (9 / 100 : ℝ) * ((commonN M).card : ℝ) :=
      le_trans h1 h2
    have hN_split : (N : ℝ) = (N : ℝ) ^ (9 / 100 : ℝ) * ((N : ℝ) ^ (1 / 100 : ℝ) *
        (N : ℝ) ^ (9 / 10 : ℝ)) := by
      rw [← Real.rpow_add hN_rpos, ← Real.rpow_add hN_rpos]
      norm_num
    have hcoeff : 2 ≤ (γ / 2) * (N : ℝ) ^ (1 / 100 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN01 (by positivity : (0 : ℝ) ≤ γ / 2)
      have hcancel : γ / 2 * (4 / γ) = 2 := by field_simp; ring
      linarith
    have h4 : (N : ℝ) ^ (9 / 100 : ℝ) * (2 * (N : ℝ) ^ (9 / 10 : ℝ)) ≤
        (N : ℝ) ^ (9 / 100 : ℝ) * ((commonN M).card : ℝ) := by
      have hA : 2 * (N : ℝ) ^ (9 / 10 : ℝ) ≤
          (γ / 2) * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hN_rpos.le _)
      have hB : (N : ℝ) ^ (9 / 100 : ℝ) * ((γ / 2) * (N : ℝ) ^ (1 / 100 : ℝ) *
          (N : ℝ) ^ (9 / 10 : ℝ)) = (γ / 2) * (N : ℝ) := by
        conv_rhs => rw [hN_split]
        ring
      calc (N : ℝ) ^ (9 / 100 : ℝ) * (2 * (N : ℝ) ^ (9 / 10 : ℝ))
          ≤ (N : ℝ) ^ (9 / 100 : ℝ) *
              ((γ / 2) * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hN_rpos.le _)
        _ = (γ / 2) * (N : ℝ) := hB
        _ ≤ (N : ℝ) ^ (9 / 100 : ℝ) * ((commonN M).card : ℝ) := h3
    exact le_of_mul_le_mul_left h4 (Real.rpow_pos_of_pos hN_rpos _)
  refine ⟨M, commonN M, hM_sub, hS_sub, hM_t, hS_lb, fun a ha b hb => ?_⟩
  exact (Finset.mem_filter.mp hb).2 a ha

/-- Helper: whenever `2 * Bcur ≥ N`, `N ^ (9 / 10) ≤ 2 * Bcur ^ (9 / 10)`. -/
private theorem rpow_nine_tenths_le_two_mul {Bcur N : Nat} (h : N ≤ 2 * Bcur) :
    (N : ℝ) ^ (9 / 10 : ℝ) ≤ 2 * (Bcur : ℝ) ^ (9 / 10 : ℝ) := by
  have hnn : (0 : ℝ) ≤ 2 * (Bcur : ℝ) ^ (9 / 10 : ℝ) := by positivity
  refine le_of_pow_le_pow_left₀ (by norm_num : (10 : Nat) ≠ 0) hnn ?_
  have hlhs : ((N : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : Nat) = (N : ℝ) ^ (9 : Nat) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hrhs : (2 * (Bcur : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : Nat) = 2 ^ 10 * (Bcur : ℝ) ^ (9 : Nat) := by
    rw [mul_pow, ← Real.rpow_natCast ((Bcur : ℝ) ^ (9 / 10 : ℝ)) 10,
      ← Real.rpow_mul (Nat.cast_nonneg Bcur)]
    norm_num
  rw [hlhs, hrhs]
  have hnat : N ^ 9 ≤ 2 ^ 10 * Bcur ^ 9 := by
    calc N ^ 9 ≤ (2 * Bcur) ^ 9 := Nat.pow_le_pow_left h 9
      _ = 2 ^ 9 * Bcur ^ 9 := Nat.mul_pow 2 Bcur 9
      _ ≤ 2 ^ 10 * Bcur ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
  exact_mod_cast hnat

/-- Single-step trimmed biclique extractor used in both phases of `Lemma 6`:
given `A_cur ⊆ A`, `B_cur ⊆ B` with `1 ≤ A_cur.card ≤ L - 1` and `(B \ B_cur).card ≤ (γ / 2) * B.card`,
extracts `T ⊆ A_cur` of exact size `⌈(γ / 4) * A_cur.card⌉` and `S ⊆ B_cur` of exact size
`sBlk = ⌊B.card ^ (9 / 10)⌋` with `T × S ⊆ G`. -/
private theorem lemma6_trimmed_step {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A A_cur : Finset α) (B B_cur : Finset β) (G : α → β → Prop) [DecidableRel G]
    {L : Nat} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 100)
    (hL : 101 ≤ L) (hLB : 2 ^ L ≤ B.card)
    (hB_large : (8 / γ) ^ 100 ≤ (B.card : ℝ) / 2)
    (hdeg : ∀ a ∈ A, γ * (B.card : ℝ) ≤ ((B.filter (fun b => G a b)).card : ℝ))
    (hA_sub : A_cur ⊆ A) (hB_sub : B_cur ⊆ B)
    (hA1 : 1 ≤ A_cur.card) (hAL : A_cur.card ≤ L - 1)
    (hB_rem : ((B \ B_cur).card : ℝ) ≤ (γ / 2) * (B.card : ℝ)) :
    ∃ (T : Finset α) (S : Finset β),
      T ⊆ A_cur ∧ S ⊆ B_cur ∧
      T.card = Nat.ceil ((γ / 4) * (A_cur.card : ℝ)) ∧
      S.card = Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ)) ∧
      ∀ a ∈ T, ∀ b ∈ S, G a b := by
  have hBcur_half : (B.card : ℝ) / 2 ≤ (B_cur.card : ℝ) := by
    have hsdiff : B_cur.card + (B \ B_cur).card = B.card := by
      rw [Finset.card_sdiff_of_subset hB_sub]
      have hle := Finset.card_le_card hB_sub
      omega
    have hsr : (B_cur.card : ℝ) + ((B \ B_cur).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsdiff
    nlinarith
  have h2Bcur : B.card ≤ 2 * B_cur.card := by
    have : (B.card : ℝ) ≤ 2 * (B_cur.card : ℝ) := by linarith
    exact_mod_cast this
  have hpow_Bcur : 2 ^ (L - 1) ≤ B_cur.card := by
    have h2 : 2 * 2 ^ (L - 1) = 2 ^ L := by
      have : L = (L - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ, Nat.mul_comm]
    omega
  have hdeg_cur : ∀ a ∈ A_cur, (γ / 2) * (B_cur.card : ℝ) ≤
      ((B_cur.filter (fun b => G a b)).card : ℝ) := by
    intro a ha
    have h1 := hdeg a (hA_sub ha)
    have hsub : B.filter (fun b => G a b) ⊆ (B_cur.filter (fun b => G a b)) ∪ (B \ B_cur) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      by_cases hbc : b ∈ B_cur
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbc, hb.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb.1, hbc⟩)
    have hcard : (B.filter (fun b => G a b)).card ≤
        (B_cur.filter (fun b => G a b)).card + (B \ B_cur).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard_r : ((B.filter (fun b => G a b)).card : ℝ) ≤
        ((B_cur.filter (fun b => G a b)).card : ℝ) + ((B \ B_cur).card : ℝ) := by
      exact_mod_cast hcard
    have hBcur_le : (B_cur.card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hB_sub
    have h2 : (γ / 2) * (B_cur.card : ℝ) ≤ (γ / 2) * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_left hBcur_le (by positivity)
    linarith
  have hBcur_large : (4 / (γ / 2)) ^ 100 ≤ (B_cur.card : ℝ) := by
    have heq : (4 : ℝ) / (γ / 2) = 8 / γ := by ring
    rw [heq]
    exact le_trans hB_large hBcur_half
  obtain ⟨T, S₀, hTsub, hS₀sub, hTcard, hS₀card, hG⟩ :=
    hr15_lemma6_claim_biclique A_cur B_cur G (L := L - 1) (γ := γ / 2)
      (by linarith) (by linarith) hA1 hAL (by omega) hpow_Bcur hBcur_large hdeg_cur
  have hsBlk_le : Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ)) ≤ S₀.card := by
    have h1 : (Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ)) : ℝ) ≤ (B.card : ℝ) ^ (9 / 10 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 := rpow_nine_tenths_le_two_mul h2Bcur
    have h3 : (Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ)) : ℝ) ≤ (S₀.card : ℝ) :=
      le_trans h1 (le_trans h2 hS₀card)
    exact_mod_cast h3
  obtain ⟨S, hS_sub0, hS_card⟩ := Finset.exists_subset_card_eq hsBlk_le
  have hTcard' : T.card = Nat.ceil ((γ / 4) * (A_cur.card : ℝ)) := by
    rw [hTcard]
    congr 1
    ring
  exact ⟨T, S, hTsub, Finset.Subset.trans hS_sub0 hS₀sub, hTcard', hS_card,
    fun a ha b hb => hG a ha b (hS_sub0 hb)⟩

/-- Helper for Phase 1 of `Lemma 6`: iteratively peels `(L - 1)`-sized subsets of `A_cur` while
`L - 1 ≤ A_cur.card`, using at most `k_rem` steps with exact `sBlk`-sized disjoint right blocks. -/
private theorem lemma6_phase1_aux {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (G : α → β → Prop) [DecidableRel G]
    {L : Nat} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 100)
    (hL : 101 ≤ L) (hLB : 2 ^ L ≤ B.card)
    (hB_large : (8 / γ) ^ 100 ≤ (B.card : ℝ) / 2)
    (hdeg : ∀ a ∈ A, γ * (B.card : ℝ) ≤ ((B.filter (fun b => G a b)).card : ℝ)) :
    let step₁ := Nat.ceil ((γ / 4) * ((L - 1 : Nat) : ℝ))
    let sBlk := Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ))
    ∀ (k_rem : Nat) (A_cur : Finset α) (B_cur : Finset β),
      A_cur ⊆ A → B_cur ⊆ B →
      A_cur.card / step₁ ≤ k_rem →
      (k_rem : ℝ) * (sBlk : ℝ) + ((B \ B_cur).card : ℝ) ≤ (γ / 2) * (B.card : ℝ) →
      ∃ (blocks : List (Finset α × Finset β)) (A_end : Finset α) (B_end : Finset β),
        blocks.length ≤ k_rem ∧
        A_end ⊆ A_cur ∧ B_end ⊆ B_cur ∧ A_end.card < L - 1 ∧
        (∀ x ∈ blocks, x.1 ⊆ A_cur ∧ x.2 ⊆ B_cur ∧ x.2.card = sBlk ∧
          Disjoint x.1 A_end ∧ Disjoint x.2 B_end ∧ ∀ a ∈ x.1, ∀ b ∈ x.2, G a b) ∧
        blocks.Pairwise (fun x y => Disjoint x.1 y.1 ∧ Disjoint x.2 y.2) ∧
        (∀ a ∈ A_cur, a ∈ A_end ∨ ∃ x ∈ blocks, a ∈ x.1) ∧
        ((B \ B_end).card : ℝ) = ((B \ B_cur).card : ℝ) + (blocks.length : ℝ) * (sBlk : ℝ) := by
  intro step₁ sBlk k_rem
  have hstep1_pos : 1 ≤ step₁ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.ceil_eq_zero.mp h0
    have hLm : (0 : ℝ) < ((L - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    nlinarith)
  have hstep1_le : step₁ ≤ L - 1 := by
    refine Nat.ceil_le.mpr ?_
    have hLm : (0 : ℝ) ≤ ((L - 1 : Nat) : ℝ) := Nat.cast_nonneg _
    nlinarith
  induction k_rem with
  | zero =>
      intro A_cur B_cur hA hB hdiv hrem
      have hlt_step : A_cur.card < step₁ := by
        by_contra hge
        push Not at hge
        have : 1 ≤ A_cur.card / step₁ := Nat.div_pos hge hstep1_pos
        omega
      refine ⟨[], A_cur, B_cur, le_rfl, Finset.Subset.refl _, Finset.Subset.refl _,
        by omega, by simp, List.Pairwise.nil, fun a ha => Or.inl ha, by simp⟩
  | succ r ih =>
      intro A_cur B_cur hA hB hdiv hrem
      by_cases hlt : A_cur.card < L - 1
      · refine ⟨[], A_cur, B_cur, Nat.zero_le _, Finset.Subset.refl _, Finset.Subset.refl _,
          hlt, by simp, List.Pairwise.nil, fun a ha => Or.inl ha, by simp⟩
      · push Not at hlt
        obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hlt
        have hB_rem : ((B \ B_cur).card : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ ((r + 1 : Nat) : ℝ) * (sBlk : ℝ) := by positivity
          linarith
        obtain ⟨T, S, hT_subA', hS_subB', hT_card, hS_card, hG⟩ :=
          lemma6_trimmed_step A A' B B_cur G hγ0 hγ1 hL hLB hB_large hdeg
            (Finset.Subset.trans hA'_sub hA) hB (by omega) (by omega) hB_rem
        have hT_sub : T ⊆ A_cur := Finset.Subset.trans hT_subA' hA'_sub
        have hT_eq : T.card = step₁ := by simpa [hA'_card, step₁] using hT_card
        let A_next := A_cur \ T
        let B_next := B_cur \ S
        have hAnext_card : A_next.card = A_cur.card - step₁ := by
          rw [Finset.card_sdiff_of_subset hT_sub, hT_eq]
        have hstep_le_A : step₁ ≤ A_cur.card := by omega
        have hdiv_next : A_next.card / step₁ ≤ r := by
          rw [hAnext_card]
          have hsub : (A_cur.card - step₁) / step₁ + 1 = A_cur.card / step₁ := by
            have := Nat.sub_add_cancel hstep_le_A
            conv_rhs => rw [← this, Nat.add_div_right _ hstep1_pos]
          omega
        have hBdiff_next : (B \ B_next).card = (B \ B_cur).card + sBlk := by
          have hdisj : Disjoint (B \ B_cur) S := by
            refine Finset.disjoint_left.mpr fun b hb hbS => ?_
            exact (Finset.mem_sdiff.mp hb).2 (hS_subB' hbS)
          have hunion : B \ B_next = (B \ B_cur) ∪ S := by
            ext b
            simp only [B_next, Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hbB, hnot⟩
              by_cases hbc : b ∈ B_cur
              · exact Or.inr (by tauto)
              · exact Or.inl ⟨hbB, hbc⟩
            · rintro (⟨hbB, hnotc⟩ | hbS)
              · exact ⟨hbB, fun h => hnotc h.1⟩
              · exact ⟨hB (hS_subB' hbS), fun h => h.2 hbS⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, hS_card]
        have hrem_next : (r : ℝ) * (sBlk : ℝ) + ((B \ B_next).card : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
          have hcast : ((B \ B_next).card : ℝ) = ((B \ B_cur).card : ℝ) + (sBlk : ℝ) := by
            exact_mod_cast hBdiff_next
          rw [hcast]
          have hcast_r : ((r + 1 : Nat) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          rw [hcast_r] at hrem
          linarith
        obtain ⟨blocks, A_end, B_end, hblen, hAend, hBend, hAend_lt, hball, hbpw, hbcov, hBdiff_end⟩ :=
          ih A_next B_next (Finset.Subset.trans Finset.sdiff_subset hA)
            (Finset.Subset.trans Finset.sdiff_subset hB) hdiv_next hrem_next
        refine ⟨(T, S) :: blocks, A_end, B_end, by simp; omega,
          Finset.Subset.trans hAend Finset.sdiff_subset,
          Finset.Subset.trans hBend Finset.sdiff_subset, hAend_lt, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · refine ⟨hT_sub, hS_subB', hS_card, ?_, ?_, hG⟩
            · exact Finset.disjoint_of_subset_right hAend Finset.disjoint_sdiff
            · exact Finset.disjoint_of_subset_right hBend Finset.disjoint_sdiff
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hball x hx'
            exact ⟨Finset.Subset.trans h1 Finset.sdiff_subset,
              Finset.Subset.trans h2 Finset.sdiff_subset, h3, h4, h5, h6⟩
        · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hbpw⟩
          obtain ⟨h1, h2, _, _, _, _⟩ := hball y hy
          exact ⟨Finset.disjoint_of_subset_right h1 Finset.disjoint_sdiff,
            Finset.disjoint_of_subset_right h2 Finset.disjoint_sdiff⟩
        · intro a ha
          by_cases haT : a ∈ T
          · exact Or.inr ⟨(T, S), List.mem_cons_self .., haT⟩
          · rcases hbcov a (Finset.mem_sdiff.mpr ⟨ha, haT⟩) with h1 | ⟨x, hx, hax⟩
            · exact Or.inl h1
            · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hax⟩
        · have hcast : ((B \ B_next).card : ℝ) = ((B \ B_cur).card : ℝ) + (sBlk : ℝ) := by
            exact_mod_cast hBdiff_next
          rw [hBdiff_end, hcast, List.length_cons]
          push_cast
          ring

/-- Helper for Phase 2 of `Lemma 6`: starting from `|A_cur| ≤ L - 1`, exhausts `A_cur` to `∅`
in at most `k₂ = ⌈(4 / γ) ln L⌉ + 1` steps via geometric `(1 - γ / 4)` contraction. -/
private theorem lemma6_phase2_aux {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (G : α → β → Prop) [DecidableRel G]
    {L : Nat} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 100)
    (hL : 101 ≤ L) (hLB : 2 ^ L ≤ B.card)
    (hB_large : (8 / γ) ^ 100 ≤ (B.card : ℝ) / 2)
    (hdeg : ∀ a ∈ A, γ * (B.card : ℝ) ≤ ((B.filter (fun b => G a b)).card : ℝ)) :
    let sBlk := Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ))
    let k₂ := Nat.ceil ((4 / γ) * Real.log (L : ℝ)) + 1
    ∀ (k_rem d : Nat) (A_cur : Finset α) (B_cur : Finset β),
      d + k_rem = k₂ →
      A_cur ⊆ A → B_cur ⊆ B → A_cur.card ≤ L - 1 →
      (A_cur.card : ℝ) ≤ ((L - 1 : Nat) : ℝ) * Real.exp (-(d : ℝ) * (γ / 4)) →
      (k_rem : ℝ) * (sBlk : ℝ) + ((B \ B_cur).card : ℝ) ≤ (γ / 2) * (B.card : ℝ) →
      ∃ blocks : List (Finset α × Finset β),
        blocks.length ≤ k_rem ∧
        (∀ x ∈ blocks, x.1 ⊆ A_cur ∧ x.2 ⊆ B_cur ∧ x.2.card = sBlk ∧
          ∀ a ∈ x.1, ∀ b ∈ x.2, G a b) ∧
        blocks.Pairwise (fun x y => Disjoint x.1 y.1 ∧ Disjoint x.2 y.2) ∧
        (∀ a ∈ A_cur, ∃ x ∈ blocks, a ∈ x.1) := by
  intro sBlk k₂ k_rem
  induction k_rem with
  | zero =>
      intro d A_cur B_cur hd _ _ _ hdecay _
      have hA_empty : A_cur = ∅ := by
        by_contra hne
        have hpos : 1 ≤ A_cur.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hpos_r : (1 : ℝ) ≤ (A_cur.card : ℝ) := by exact_mod_cast hpos
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
        have hLm_lt : ((L - 1 : Nat) : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : L - 1 < L)
        have hd_ge : (4 / γ) * Real.log (L : ℝ) ≤ (d : ℝ) := by
          have hd_eq : d = k₂ := by omega
          rw [hd_eq]
          have hceil := Nat.le_ceil ((4 / γ) * Real.log (L : ℝ))
          have h1 : (Nat.ceil ((4 / γ) * Real.log (L : ℝ)) : ℝ) ≤ (k₂ : ℝ) := by
            dsimp only [k₂]; push_cast; linarith
          exact le_trans hceil h1
        have hexp_le : Real.exp (-(d : ℝ) * (γ / 4)) ≤ Real.exp (-Real.log (L : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_right hd_ge (by positivity : (0 : ℝ) ≤ γ / 4)
          have hcancel : 4 / γ * Real.log (L : ℝ) * (γ / 4) = Real.log (L : ℝ) := by field_simp
          linarith
        have hlt1 : ((L - 1 : Nat) : ℝ) * Real.exp (-(d : ℝ) * (γ / 4)) < 1 := by
          calc ((L - 1 : Nat) : ℝ) * Real.exp (-(d : ℝ) * (γ / 4))
              < (L : ℝ) * Real.exp (-(d : ℝ) * (γ / 4)) :=
                mul_lt_mul_of_pos_right hLm_lt (Real.exp_pos _)
            _ ≤ (L : ℝ) * Real.exp (-Real.log (L : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le hL_pos.le
            _ = (L : ℝ) * (L : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hL_pos]
            _ = 1 := mul_inv_cancel₀ hL_pos.ne'
        linarith
      subst hA_empty
      exact ⟨[], le_rfl, by simp, List.Pairwise.nil, by simp⟩
  | succ r ih =>
      intro d A_cur B_cur hd hA hB hAL hdecay hrem
      by_cases hemp : A_cur = ∅
      · subst hemp
        exact ⟨[], Nat.zero_le _, by simp, List.Pairwise.nil, by simp⟩
      · have hA1 : 1 ≤ A_cur.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
        have hB_rem : ((B \ B_cur).card : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ ((r + 1 : Nat) : ℝ) * (sBlk : ℝ) := by positivity
          linarith
        obtain ⟨T, S, hT_sub, hS_sub, hT_card, hS_card, hG⟩ :=
          lemma6_trimmed_step A A_cur B B_cur G hγ0 hγ1 hL hLB hB_large hdeg
            hA hB hA1 hAL hB_rem
        let A_next := A_cur \ T
        let B_next := B_cur \ S
        have hAnext_le : A_next.card ≤ L - 1 :=
          le_trans (Finset.card_le_card Finset.sdiff_subset) hAL
        have hdecay_next : (A_next.card : ℝ) ≤
            ((L - 1 : Nat) : ℝ) * Real.exp (-((d + 1 : Nat) : ℝ) * (γ / 4)) := by
          have hcard : A_next.card = A_cur.card - T.card := Finset.card_sdiff_of_subset hT_sub
          have hTle : T.card ≤ A_cur.card := Finset.card_le_card hT_sub
          have hsub_r : (A_next.card : ℝ) = (A_cur.card : ℝ) - (T.card : ℝ) := by
            rw [hcard, Nat.cast_sub hTle]
          have hT_lb : (γ / 4) * (A_cur.card : ℝ) ≤ (T.card : ℝ) := by
            rw [hT_card]
            exact Nat.le_ceil _
          have h1m : 1 - γ / 4 ≤ Real.exp (-(γ / 4)) := by
            have := Real.add_one_le_exp (-(γ / 4))
            linarith
          have hexp_split : Real.exp (-((d + 1 : Nat) : ℝ) * (γ / 4)) =
              Real.exp (-(γ / 4)) * Real.exp (-(d : ℝ) * (γ / 4)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          calc (A_next.card : ℝ)
              = (A_cur.card : ℝ) - (T.card : ℝ) := hsub_r
            _ ≤ (1 - γ / 4) * (A_cur.card : ℝ) := by linarith
            _ ≤ Real.exp (-(γ / 4)) * (A_cur.card : ℝ) :=
                mul_le_mul_of_nonneg_right h1m (Nat.cast_nonneg _)
            _ ≤ Real.exp (-(γ / 4)) * (((L - 1 : Nat) : ℝ) * Real.exp (-(d : ℝ) * (γ / 4))) :=
                mul_le_mul_of_nonneg_left hdecay (Real.exp_pos _).le
            _ = ((L - 1 : Nat) : ℝ) * Real.exp (-((d + 1 : Nat) : ℝ) * (γ / 4)) := by
                rw [hexp_split]; ring
        have hBdiff_next : (B \ B_next).card = (B \ B_cur).card + sBlk := by
          have hdisj : Disjoint (B \ B_cur) S := Finset.disjoint_left.mpr fun b hb hbS =>
            (Finset.mem_sdiff.mp hb).2 (hS_sub hbS)
          have hunion : B \ B_next = (B \ B_cur) ∪ S := by
            ext b
            simp only [B_next, Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hbB, hnot⟩
              by_cases hbc : b ∈ B_cur
              · exact Or.inr (by tauto)
              · exact Or.inl ⟨hbB, hbc⟩
            · rintro (⟨hbB, hnotc⟩ | hbS)
              · exact ⟨hbB, fun h => hnotc h.1⟩
              · exact ⟨hB (hS_sub hbS), fun h => h.2 hbS⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, hS_card]
        have hrem_next : (r : ℝ) * (sBlk : ℝ) + ((B \ B_next).card : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
          have hcast : ((B \ B_next).card : ℝ) = ((B \ B_cur).card : ℝ) + (sBlk : ℝ) := by
            exact_mod_cast hBdiff_next
          rw [hcast]
          have hcast_r : ((r + 1 : Nat) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          rw [hcast_r] at hrem
          linarith
        obtain ⟨blocks, hblen, hball, hbpw, hbcov⟩ :=
          ih (d + 1) A_next B_next (by omega)
            (Finset.Subset.trans Finset.sdiff_subset hA)
            (Finset.Subset.trans Finset.sdiff_subset hB)
            hAnext_le hdecay_next hrem_next
        refine ⟨(T, S) :: blocks, by simp; omega, ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨hT_sub, hS_sub, hS_card, hG⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hball x hx'
            exact ⟨Finset.Subset.trans h1 Finset.sdiff_subset,
              Finset.Subset.trans h2 Finset.sdiff_subset, h3, h4⟩
        · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hbpw⟩
          obtain ⟨h1, h2, _, _⟩ := hball y hy
          exact ⟨Finset.disjoint_of_subset_right h1 Finset.disjoint_sdiff,
            Finset.disjoint_of_subset_right h2 Finset.disjoint_sdiff⟩
        · intro a ha
          by_cases haT : a ∈ T
          · exact ⟨(T, S), List.mem_cons_self .., haT⟩
          · obtain ⟨x, hx, hax⟩ := hbcov a (Finset.mem_sdiff.mpr ⟨ha, haT⟩)
            exact ⟨x, List.mem_cons_of_mem _ hx, hax⟩

/-- **Repaired Two-Phase `Lemma 6` (HR '15 §3.3, pp. 387–388):**
Let `G ⊆ A × B` be a bipartite graph with `|B| = n`, `L = Nat.log 2 n ≥ 101`, `0 < γ < 1 / 100`,
`(8 / γ) ^ 100 ≤ n / 2`, every `a ∈ A` having degree `≥ γ n`, and
`P_max * ⌊n^{0.9}⌋ ≤ (γ / 2) * n`, where
`P_max = ⌈4 |A| / (γ (L - 1))⌉ + ⌈(4 / γ) ln L⌉ + 1`.
Then there exists `p ≤ P_max`, pairwise disjoint `T : Fin p → Finset α` covering `A`, and
pairwise disjoint `S : Fin p → Finset β` in `B`, each of exact cardinality `⌊n^{0.9}⌋`, such that
`T i × S i ⊆ G` for every `i : Fin p`. -/
theorem hr15_lemma6_repaired_two_phase {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (G : α → β → Prop) [DecidableRel G]
    {L : Nat} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 100)
    (hL : 101 ≤ L) (hLB : 2 ^ L ≤ B.card)
    (hB_large : (8 / γ) ^ 100 ≤ (B.card : ℝ) / 2)
    (hdeg : ∀ a ∈ A, γ * (B.card : ℝ) ≤ ((B.filter (fun b => G a b)).card : ℝ))
    (hbudget :
      ((Nat.ceil (4 * (A.card : ℝ) / (γ * ((L - 1 : Nat) : ℝ))) +
        Nat.ceil ((4 / γ) * Real.log (L : ℝ)) + 1 : Nat) : ℝ) *
      ((Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ)) : Nat) : ℝ) ≤ (γ / 2) * (B.card : ℝ)) :
    ∃ (p : Nat) (T : Fin p → Finset α) (S : Fin p → Finset β),
      p ≤ Nat.ceil (4 * (A.card : ℝ) / (γ * ((L - 1 : Nat) : ℝ))) +
          Nat.ceil ((4 / γ) * Real.log (L : ℝ)) + 1 ∧
      (∀ i : Fin p, T i ⊆ A ∧ S i ⊆ B ∧ (S i).card = Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ))) ∧
      (∀ i j : Fin p, i ≠ j → Disjoint (T i) (T j) ∧ Disjoint (S i) (S j)) ∧
      (∀ a ∈ A, ∃ i : Fin p, a ∈ T i) ∧
      (∀ i : Fin p, ∀ a ∈ T i, ∀ b ∈ S i, G a b) := by
  set step₁ := Nat.ceil ((γ / 4) * ((L - 1 : Nat) : ℝ))
  set sBlk := Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ))
  set k₁ := Nat.ceil (4 * (A.card : ℝ) / (γ * ((L - 1 : Nat) : ℝ)))
  set k₂ := Nat.ceil ((4 / γ) * Real.log (L : ℝ)) + 1
  have hdiv_k1 : A.card / step₁ ≤ k₁ := by
    have hstep_lb : (γ / 4) * ((L - 1 : Nat) : ℝ) ≤ (step₁ : ℝ) := Nat.le_ceil _
    have hLm_pos : (0 : ℝ) < ((L - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    have hstep_rpos : (0 : ℝ) < (step₁ : ℝ) := lt_of_lt_of_le (by positivity) hstep_lb
    have h1 : ((A.card / step₁ : Nat) : ℝ) * (step₁ : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self A.card step₁
    have h2 : ((A.card / step₁ : Nat) : ℝ) * ((γ / 4) * ((L - 1 : Nat) : ℝ)) ≤ (A.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hstep_lb (Nat.cast_nonneg _)) h1
    have h3 : ((A.card / step₁ : Nat) : ℝ) ≤ 4 * (A.card : ℝ) / (γ * ((L - 1 : Nat) : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hγ0 hLm_pos)]
      linarith
    exact Nat.le_of_lt_succ (by
      have hceil := Nat.le_ceil (4 * (A.card : ℝ) / (γ * ((L - 1 : Nat) : ℝ)))
      have hlt : ((A.card / step₁ : Nat) : ℝ) < ((k₁ + 1 : Nat) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hlt)
  have hrem1 : (k₁ : ℝ) * (sBlk : ℝ) + ((B \ B).card : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
    simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero]
    have hk1_le : (k₁ : ℝ) ≤ ((k₁ + k₂ : Nat) : ℝ) := by push_cast; linarith
    have hbud : ((k₁ + k₂ : Nat) : ℝ) * (sBlk : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
      simpa [k₁, k₂, sBlk, Nat.add_assoc] using hbudget
    exact le_trans (mul_le_mul_of_nonneg_right hk1_le (Nat.cast_nonneg _)) hbud
  obtain ⟨blocks₁, A_end, B_end, hb1len, hAend_sub, hBend_sub, hAend_lt, hb1all, hb1pw, hb1cov,
    hBdiff_end⟩ := lemma6_phase1_aux A B G hγ0 hγ1 hL hLB hB_large hdeg k₁ A B
      (Finset.Subset.refl A) (Finset.Subset.refl B) hdiv_k1 hrem1
  have hrem2 : (k₂ : ℝ) * (sBlk : ℝ) + ((B \ B_end).card : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
    rw [hBdiff_end]
    simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_add]
    have hb1_le : (blocks₁.length : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hb1len
    have hbud : ((k₁ + k₂ : Nat) : ℝ) * (sBlk : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
      simpa [k₁, k₂, sBlk, Nat.add_assoc] using hbudget
    have hsum_le : ((k₂ : ℝ) + (blocks₁.length : ℝ)) * (sBlk : ℝ) ≤
        ((k₁ + k₂ : Nat) : ℝ) * (sBlk : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      push_cast; linarith
    linarith
  have hdecay0 : (A_end.card : ℝ) ≤ ((L - 1 : Nat) : ℝ) * Real.exp (-((0 : Nat) : ℝ) * (γ / 4)) := by
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact_mod_cast (by omega : A_end.card ≤ L - 1)
  obtain ⟨blocks₂, hb2len, hb2all, hb2pw, hb2cov⟩ :=
    lemma6_phase2_aux A B G hγ0 hγ1 hL hLB hB_large hdeg k₂ 0 A_end B_end
      (Nat.zero_add k₂) hAend_sub hBend_sub (by omega) hdecay0 hrem2
  let blocks := blocks₁ ++ blocks₂
  have hpw : blocks.Pairwise (fun x y => Disjoint x.1 y.1 ∧ Disjoint x.2 y.2) := by
    rw [List.pairwise_append]
    refine ⟨hb1pw, hb2pw, fun x hx y hy => ?_⟩
    obtain ⟨_, _, _, hdxA, hdxB, _⟩ := hb1all x hx
    obtain ⟨hyA, hyB, _, _⟩ := hb2all y hy
    exact ⟨Finset.disjoint_of_subset_right hyA hdxA, Finset.disjoint_of_subset_right hyB hdxB⟩
  refine ⟨blocks.length, fun i => (blocks[i.val]).1, fun i => (blocks[i.val]).2,
    by dsimp only [blocks]; rw [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
  · intro i
    have hmem : blocks[i.val] ∈ blocks := List.getElem_mem i.isLt
    dsimp only [blocks] at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨ha, hb, hc, _, _, _⟩ := hb1all _ h1
      exact ⟨ha, hb, hc⟩
    · obtain ⟨ha, hb, hc, _⟩ := hb2all _ h2
      exact ⟨Finset.Subset.trans ha hAend_sub, Finset.Subset.trans hb hBend_sub, hc⟩
  · intro i j hij
    have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : i.val < j.val
    · exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt
    · have hgt : j.val < i.val := by omega
      have h := List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt
      exact ⟨h.1.symm, h.2.symm⟩
  · intro a ha
    rcases hb1cov a ha with hEnd | ⟨x, hx, hax⟩
    · obtain ⟨y, hy, hay⟩ := hb2cov a hEnd
      have hmem : y ∈ blocks := List.mem_append_right blocks₁ hy
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨idx, hidx⟩, hay⟩
    · have hmem : x ∈ blocks := List.mem_append_left blocks₂ hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨idx, hidx⟩, hax⟩
  · intro i a ha b hb
    have hmem : blocks[i.val] ∈ blocks := List.getElem_mem i.isLt
    dsimp only [blocks] at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact (hb1all _ h1).2.2.2.2.2 a ha b hb
    · exact (hb2all _ h2).2.2.2 a ha b hb

/-- **Exact Two-Phase Threshold Calibration (`hr15_lemma6_phase2_threshold_check`):**
Under `Theorem 1`'s two-phase degree degradation (`γ₀ = γ / 2 → γ_eff = γ / 4 → step γ / 8`),
for `γ = 1 / 200`:
1. At `L = 400_000` and constant `1 / 50` (`m = γ L² / 50 = 16_000_000`), the Phase-1 + Phase-2
   step budget strictly exceeds `L / 5 = 80_000` (`64_000 + 20_638 > 80_000`);
2. At `L = 400_000` and constant `1 / 60` (`m = ⌊γ L² / 60⌋ = 13_333_333`), Phase 1 + Phase 2
   strictly stays `≤ 74_000 ≤ 80_000 = L / 5`;
3. At `L = 2_000_000` and constant `1 / 50` (`m = γ L² / 50 = 400_000_000`), Phase 1 + Phase 2
   strictly stays `≤ 344_000 ≤ 400_000 = L / 5`. -/
theorem hr15_lemma6_phase2_threshold_check :
    ((400000 : ℝ) / 5 <
      4 * (16000000 : ℝ) / ((1 / 400 : ℝ) * (399999 : ℝ)) +
      (4 / (1 / 400 : ℝ)) * Real.log (400000 : ℝ)) ∧
    (Nat.ceil (4 * (13333333 : ℝ) / ((1 / 400 : ℝ) * (399999 : ℝ))) +
      Nat.ceil ((4 / (1 / 400 : ℝ)) * Real.log (400000 : ℝ)) + 1 ≤ 400000 / 5) ∧
    (Nat.ceil (4 * (400000000 : ℝ) / ((1 / 400 : ℝ) * (1999999 : ℝ))) +
      Nat.ceil ((4 / (1 / 400 : ℝ)) * Real.log (2000000 : ℝ)) + 1 ≤ 2000000 / 5) := by
  have hln2_gt : (6931 / 10000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hln2_lt : Real.log 2 < (7 / 10 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog400k_gt : (12 : ℝ) < Real.log (400000 : ℝ) := by
    have hpow : (2 : ℝ) ^ (18 : Nat) < (400000 : ℝ) := by norm_num
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith
  have hlog400k_lt : Real.log (400000 : ℝ) < (14 : ℝ) := by
    have hpow : (400000 : ℝ) < (2 : ℝ) ^ (19 : Nat) := by norm_num
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith
  have hlog2m_lt : Real.log (2000000 : ℝ) < (15 : ℝ) := by
    have hpow : (2000000 : ℝ) < (2 : ℝ) ^ (21 : Nat) := by norm_num
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (64000 : ℝ) ≤ 4 * (16000000 : ℝ) / ((1 / 400 : ℝ) * (399999 : ℝ)) := by norm_num
    nlinarith
  · have hc1 : Nat.ceil (4 * (13333333 : ℝ) / ((1 / 400 : ℝ) * (399999 : ℝ))) ≤ 53334 :=
      Nat.ceil_le.mpr (by norm_num)
    have hc2 : Nat.ceil ((4 / (1 / 400 : ℝ)) * Real.log (400000 : ℝ)) ≤ 22400 :=
      Nat.ceil_le.mpr (by nlinarith)
    omega
  · have hc1 : Nat.ceil (4 * (400000000 : ℝ) / ((1 / 400 : ℝ) * (1999999 : ℝ))) ≤ 320001 :=
      Nat.ceil_le.mpr (by norm_num)
    have hc2 : Nat.ceil ((4 / (1 / 400 : ℝ)) * Real.log (2000000 : ℝ)) ≤ 24000 :=
      Nat.ceil_le.mpr (by nlinarith)
    omega

end Lemma6

/-! ## Section 2: `MedFanInCircuit → NOFProtocol`, `gipHardFn`, & `Theorem 1` -/

section NOFAndTheorem1

/-- Auxiliary recursive compiler translating gates `[k, C.size)` of a `MedFanInCircuit` into a
`p`-party `NOFProtocol` once every input-reading gate `i` is assigned a speaker `spk i` whose
input coordinate does not affect `embed` on `(C.gates i).inputVars`. -/
private def compileCircuitToNOFAux {n p blk : Nat} (C : MedFanInCircuit n)
    (embed : (Fin p → Fin blk → Bool) → (Fin n → Bool))
    (spk : Fin C.size → Fin p)
    (hmiss : ∀ i : Fin C.size, i ∈ C.inputReadingGates →
      ∀ X Y : Fin p → Fin blk → Bool, (∀ r, r ≠ spk i → X r = Y r) →
        ∀ v ∈ (C.gates i).inputVars, embed X v = embed Y v) :
    ∀ (k : Nat), k ≤ C.size → (Fin k → Bool) → NOFProtocol p (Fin blk → Bool) :=
  fun k hk vals =>
    if hlt : k < C.size then
      let i : Fin C.size := ⟨k, hlt⟩
      if hmem : i ∈ C.inputReadingGates then
        let msg : (Fin p → Fin blk → Bool) → Bool := fun X => (C.gates i).fn (embed X) vals
        have hindep : IsCylinder (spk i) msg := fun X Y hXY => by
          dsimp only [msg]
          exact (C.gates i).dependsOnly (embed X) (embed Y) vals vals
            (fun v hv => hmiss i hmem X Y hXY v hv) (fun _ _ => rfl)
        let extF : Fin (k + 1) → Bool := fun j =>
          if hj : j.val < k then vals ⟨j.val, hj⟩ else false
        let extT : Fin (k + 1) → Bool := fun j =>
          if hj : j.val < k then vals ⟨j.val, hj⟩ else true
        NOFProtocol.send (spk i) msg hindep
          (compileCircuitToNOFAux C embed spk hmiss (k + 1) hlt extF)
          (compileCircuitToNOFAux C embed spk hmiss (k + 1) hlt extT)
      else
        let bit : Bool := (C.gates i).fn (fun _ => false) vals
        let extB : Fin (k + 1) → Bool := fun j =>
          if hj : j.val < k then vals ⟨j.val, hj⟩ else bit
        compileCircuitToNOFAux C embed spk hmiss (k + 1) hlt extB
    else
      match C.out with
      | .inl b => NOFProtocol.leaf b
      | .inr g => NOFProtocol.leaf (vals ⟨g.val, by omega⟩)
termination_by k => C.size - k

/-- Correctness of `compileCircuitToNOFAux`: whenever `vals` agrees with `C.evalGate (embed X)` on
all indices `< k`, the compiled protocol evaluates to `C.eval (embed X)`. -/
private theorem compileCircuitToNOFAux_eval {n p blk : Nat} (C : MedFanInCircuit n)
    (embed : (Fin p → Fin blk → Bool) → (Fin n → Bool))
    (spk : Fin C.size → Fin p)
    (hmiss : ∀ i : Fin C.size, i ∈ C.inputReadingGates →
      ∀ X Y : Fin p → Fin blk → Bool, (∀ r, r ≠ spk i → X r = Y r) →
        ∀ v ∈ (C.gates i).inputVars, embed X v = embed Y v)
    (X : Fin p → Fin blk → Bool) :
    ∀ (k : Nat) (hk : k ≤ C.size) (vals : Fin k → Bool),
      (∀ j : Fin k, vals j = C.evalGate (embed X) ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) →
      (compileCircuitToNOFAux C embed spk hmiss k hk vals).eval X = C.eval (embed X) := by
  intro k hk vals hvals
  unfold compileCircuitToNOFAux
  by_cases hlt : k < C.size
  · rw [dite_eq_left_of_eq_true (eq_true hlt)]
    dsimp only
    have hgate_eq : C.evalGate (embed X) ⟨k, hlt⟩ = (C.gates ⟨k, hlt⟩).fn (embed X) vals := by
      rw [C.evalGate_eq]
      exact (C.gates ⟨k, hlt⟩).dependsOnly _ _ _ _ (fun _ _ => rfl) fun j _ => (hvals j).symm
    by_cases hmem : (⟨k, hlt⟩ : Fin C.size) ∈ C.inputReadingGates
    · rw [dite_eq_left_of_eq_true (eq_true hmem)]
      dsimp only [NOFProtocol.eval]
      by_cases hbit : (C.gates ⟨k, hlt⟩).fn (embed X) vals = true
      · simp only [hbit, ↓reduceIte]
        apply compileCircuitToNOFAux_eval C embed spk hmiss X (k + 1) hlt
        intro j
        by_cases hj : j.val < k
        · rw [dite_eq_left_of_eq_true (eq_true hj)]; exact hvals ⟨j.val, hj⟩
        · rw [dite_eq_right_of_eq_false (eq_false hj)]
          have heq : (⟨j.val, lt_of_lt_of_le j.isLt hlt⟩ : Fin C.size) = ⟨k, hlt⟩ :=
            Fin.ext (by dsimp only; have := j.isLt; omega)
          rw [heq, hgate_eq, hbit]
      · have hbitf : (C.gates ⟨k, hlt⟩).fn (embed X) vals = false := Bool.eq_false_iff.mpr hbit
        simp only [hbitf, Bool.false_eq_true, ↓reduceIte]
        apply compileCircuitToNOFAux_eval C embed spk hmiss X (k + 1) hlt
        intro j
        by_cases hj : j.val < k
        · rw [dite_eq_left_of_eq_true (eq_true hj)]; exact hvals ⟨j.val, hj⟩
        · rw [dite_eq_right_of_eq_false (eq_false hj)]
          have heq : (⟨j.val, lt_of_lt_of_le j.isLt hlt⟩ : Fin C.size) = ⟨k, hlt⟩ :=
            Fin.ext (by dsimp only; have := j.isLt; omega)
          rw [heq, hgate_eq, hbitf]
    · rw [dite_eq_right_of_eq_false (eq_false hmem)]
      have hempty : (C.gates ⟨k, hlt⟩).inputVars = ∅ := by
        by_contra hne
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne⟩)
      have hbit_eq : (C.gates ⟨k, hlt⟩).fn (fun _ => false) vals =
          (C.gates ⟨k, hlt⟩).fn (embed X) vals :=
        (C.gates ⟨k, hlt⟩).dependsOnly _ _ _ _
          (fun v hv => by rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v))
          (fun _ _ => rfl)
      apply compileCircuitToNOFAux_eval C embed spk hmiss X (k + 1) hlt
      intro j
      by_cases hj : j.val < k
      · rw [dite_eq_left_of_eq_true (eq_true hj)]; exact hvals ⟨j.val, hj⟩
      · rw [dite_eq_right_of_eq_false (eq_false hj)]
        have heq : (⟨j.val, lt_of_lt_of_le j.isLt hlt⟩ : Fin C.size) = ⟨k, hlt⟩ :=
          Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [heq, hgate_eq, hbit_eq]
  · rw [dite_eq_right_of_eq_false (eq_false hlt)]
    dsimp only [MedFanInCircuit.eval]
    cases hout : C.out with
    | inl b => rfl
    | inr g =>
        dsimp only [NOFProtocol.eval]
        have hg := hvals ⟨g.val, by omega⟩
        simpa using hg
termination_by k => C.size - k

/-- Cost identity for `compileCircuitToNOFAux`: communication depth equals the exact count of
input-reading gates at indices `≥ k`. -/
private theorem compileCircuitToNOFAux_cost {n p blk : Nat} (C : MedFanInCircuit n)
    (embed : (Fin p → Fin blk → Bool) → (Fin n → Bool))
    (spk : Fin C.size → Fin p)
    (hmiss : ∀ i : Fin C.size, i ∈ C.inputReadingGates →
      ∀ X Y : Fin p → Fin blk → Bool, (∀ r, r ≠ spk i → X r = Y r) →
        ∀ v ∈ (C.gates i).inputVars, embed X v = embed Y v) :
    ∀ (k : Nat) (hk : k ≤ C.size) (vals : Fin k → Bool),
      (compileCircuitToNOFAux C embed spk hmiss k hk vals).cost =
        (Finset.univ.filter fun i : Fin C.size => k ≤ i.val ∧ i ∈ C.inputReadingGates).card := by
  intro k hk vals
  unfold compileCircuitToNOFAux
  by_cases hlt : k < C.size
  · rw [dite_eq_left_of_eq_true (eq_true hlt)]
    dsimp only
    by_cases hmem : (⟨k, hlt⟩ : Fin C.size) ∈ C.inputReadingGates
    · rw [dite_eq_left_of_eq_true (eq_true hmem)]
      dsimp only [NOFProtocol.cost]
      rw [compileCircuitToNOFAux_cost C embed spk hmiss (k + 1) hlt,
        compileCircuitToNOFAux_cost C embed spk hmiss (k + 1) hlt, max_self]
      have hpart : (Finset.univ.filter fun i : Fin C.size => k ≤ i.val ∧ i ∈ C.inputReadingGates) =
          insert ⟨k, hlt⟩
            (Finset.univ.filter fun i : Fin C.size => k + 1 ≤ i.val ∧ i ∈ C.inputReadingGates) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hik, hi⟩
          by_cases heq : i.val = k
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨by omega, hi⟩
        · rintro (rfl | ⟨hik, hi⟩)
          · exact ⟨le_rfl, hmem⟩
          · exact ⟨by omega, hi⟩
      rw [hpart, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hmem)]
      rw [compileCircuitToNOFAux_cost C embed spk hmiss (k + 1) hlt]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hik, hi⟩; exact ⟨by omega, hi⟩
      · rintro ⟨hik, hi⟩
        have hne : i.val ≠ k := fun h => by
          have hfin : (⟨k, hlt⟩ : Fin C.size) = i := Fin.ext h.symm
          rw [hfin] at hmem
          exact hmem hi
        exact ⟨by omega, hi⟩
  · rw [dite_eq_right_of_eq_false (eq_false hlt)]
    have hemp : (Finset.univ.filter fun i : Fin C.size => k ≤ i.val ∧ i ∈ C.inputReadingGates) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; omega
    rw [hemp, Finset.card_empty]
    cases C.out <;> rfl
termination_by k => C.size - k

/-- **`MedFanInCircuit → NOFProtocol` Simulation (HR '15 §2.1 & §3.3, pp. 384 & 388):**
If every input-reading gate `i` of `C : MedFanInCircuit n` is assigned a speaker `spk i : Fin p`
whose block in `embed : (Fin p → Fin blk → Bool) → (Fin n → Bool)` does not affect any variable in
`(C.gates i).inputVars`, then `C.eval ∘ embed` is computed by a `p`-party `NOFProtocol` of exact
cost `C.starSize ≤ C.size`. -/
theorem medFanInCircuit_to_nofProtocol {n p blk : Nat} (C : MedFanInCircuit n)
    (embed : (Fin p → Fin blk → Bool) → (Fin n → Bool))
    (spk : Fin C.size → Fin p)
    (hmiss : ∀ i : Fin C.size, i ∈ C.inputReadingGates →
      ∀ X Y : Fin p → Fin blk → Bool, (∀ r, r ≠ spk i → X r = Y r) →
        ∀ v ∈ (C.gates i).inputVars, embed X v = embed Y v) :
    ∃ π : NOFProtocol p (Fin blk → Bool),
      π.cost = C.starSize ∧ ∀ X : Fin p → Fin blk → Bool, π.eval X = C.eval (embed X) := by
  let π := compileCircuitToNOFAux C embed spk hmiss 0 (Nat.zero_le _) Fin.elim0
  refine ⟨π, ?_, fun X => compileCircuitToNOFAux_eval C embed spk hmiss X 0 (Nat.zero_le _) Fin.elim0
    (fun j => Fin.elim0 j)⟩
  dsimp only [π]
  rw [compileCircuitToNOFAux_cost]
  unfold MedFanInCircuit.starSize
  congr 1
  ext i
  simp

/-- Bit-width of indices in `gipHardFn ℓ`: `Nat.log 2 ℓ + 1`, so `ℓ < 2 ^ gipWidth ℓ` for `ℓ ≥ 1`. -/
def gipWidth (ℓ : Nat) : Nat := Nat.log 2 ℓ + 1

/-- Block cardinality per party in `gipHardFn ℓ`: `⌊ℓ ^ (9 / 10)⌋`. -/
noncomputable def gipBlkSize (ℓ : Nat) : Nat := Nat.floor ((ℓ : ℝ) ^ (9 / 10 : ℝ))

/-- Maximum number of parties encoded by `y` in `gipHardFn ℓ`: `Nat.log 2 ℓ`. -/
def gipMaxParties (ℓ : Nat) : Nat := Nat.log 2 ℓ

/-- Auxiliary `y`-string length in `gipHardFn ℓ`:
`gipWidth ℓ + gipMaxParties ℓ * gipBlkSize ℓ * gipWidth ℓ = O(ℓ^{0.9} (log₂ ℓ)²)`. -/
noncomputable def gipYLen (ℓ : Nat) : Nat :=
  gipWidth ℓ + gipMaxParties ℓ * gipBlkSize ℓ * gipWidth ℓ

/-- Total input bit-length of `gipHardFn ℓ`: `ℓ + gipYLen ℓ = ℓ + O(ℓ^{0.9} (log₂ ℓ)²)`. -/
noncomputable def gipN (ℓ : Nat) : Nat := ℓ + gipYLen ℓ

/-- Extract the `ℓ`-bit `x`-input from a full `gipN ℓ`-bit input. -/
def gipSplitX {ℓ : Nat} (z : Fin (gipN ℓ) → Bool) : Fin ℓ → Bool :=
  fun v => z ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩

/-- Extract the `gipYLen ℓ`-bit `y`-input from a full `gipN ℓ`-bit input. -/
def gipSplitY {ℓ : Nat} (z : Fin (gipN ℓ) → Bool) : Fin (gipYLen ℓ) → Bool :=
  fun u => z ⟨ℓ + u.val, Nat.add_lt_add_left u.isLt _⟩

/-- Valid decoded family of `p` pairwise-disjoint `gipBlkSize ℓ`-element subsets of `Fin ℓ`
(`2 ≤ p ≤ gipMaxParties ℓ`), represented by an injective coordinate map `Fin p × Fin blk → Fin ℓ`. -/
structure DecodedGipSets (ℓ : Nat) where
  -- Number of parties `p`.
  p : Nat
  -- At least `2` parties (`p ≥ 2`, ensuring `1 ≤ p - 1` for BNS92).
  hp_ge2 : 2 ≤ p
  -- At most `gipMaxParties ℓ` parties.
  hp_le : p ≤ gipMaxParties ℓ
  -- Party-indexed block coordinates in `Fin ℓ`.
  idx : Fin p → Fin (gipBlkSize ℓ) → Fin ℓ
  -- All `p * gipBlkSize ℓ` coordinates are pairwise distinct (disjoint subsets of exact size `blk`).
  inj : Function.Injective (fun pair : Fin p × Fin (gipBlkSize ℓ) => idx pair.1 pair.2)

/-- Read the party count `p` from the first `gipWidth ℓ` bits of `y`. -/
noncomputable def gipReadPartyCount (ℓ : Nat) (y : Fin (gipYLen ℓ) → Bool) : Nat :=
  bitsToNat (fun s : Fin (gipWidth ℓ) =>
    y ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right _ _)⟩)

/-- Helper bound showing the bit offset of entry `(r, j, s)` lies strictly below `gipYLen ℓ`. -/
private theorem gipEntryBit_lt (ℓ : Nat) (r : Fin (gipMaxParties ℓ)) (j : Fin (gipBlkSize ℓ))
    (s : Fin (gipWidth ℓ)) :
    gipWidth ℓ + (r.val * gipBlkSize ℓ + j.val) * gipWidth ℓ + s.val < gipYLen ℓ := by
  let w := gipWidth ℓ
  let blk := gipBlkSize ℓ
  have h1 : r.val * blk + j.val + 1 ≤ gipMaxParties ℓ * blk := by
    have hr : r.val + 1 ≤ gipMaxParties ℓ := r.isLt
    have hj : j.val + 1 ≤ blk := j.isLt
    have hmul : (r.val + 1) * blk ≤ gipMaxParties ℓ * blk := Nat.mul_le_mul_right blk hr
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h2 : (r.val * blk + j.val) * w + s.val < (r.val * blk + j.val + 1) * w := by
    conv_rhs => rw [Nat.add_mul, Nat.one_mul]
    have := s.isLt
    omega
  have h3 : (r.val * blk + j.val + 1) * w ≤ gipMaxParties ℓ * blk * w :=
    Nat.mul_le_mul_right w h1
  have hlen : gipYLen ℓ = w + gipMaxParties ℓ * blk * w := rfl
  dsimp only [w, blk] at h2 h3 hlen
  omega

/-- Read the `(r, j)`-th coordinate index (`gipWidth ℓ` bits) from `y` for `r < gipMaxParties ℓ`
and `j < gipBlkSize ℓ`. -/
noncomputable def gipReadEntry (ℓ : Nat) (y : Fin (gipYLen ℓ) → Bool)
    (r : Fin (gipMaxParties ℓ)) (j : Fin (gipBlkSize ℓ)) : Nat :=
  bitsToNat (fun s : Fin (gipWidth ℓ) =>
    y ⟨gipWidth ℓ + (r.val * gipBlkSize ℓ + j.val) * gipWidth ℓ + s.val,
      gipEntryBit_lt ℓ r j s⟩)

/-- Decode `y : Fin (gipYLen ℓ) → Bool` into `Option (DecodedGipSets ℓ)`, returning `none` if `p`
is out of range, any entry exceeds `ℓ - 1`, or any coordinate repeats. -/
noncomputable def decodeGipY (ℓ : Nat) (y : Fin (gipYLen ℓ) → Bool) :
    Option (DecodedGipSets ℓ) := by
  classical
  let p := gipReadPartyCount ℓ y
  exact
    if hp : 2 ≤ p ∧ p ≤ gipMaxParties ℓ then
      if hlt : ∀ (r : Fin p) (j : Fin (gipBlkSize ℓ)),
          gipReadEntry ℓ y ⟨r.val, lt_of_lt_of_le r.isLt hp.2⟩ j < ℓ then
        let idx : Fin p → Fin (gipBlkSize ℓ) → Fin ℓ :=
          fun r j => ⟨gipReadEntry ℓ y ⟨r.val, lt_of_lt_of_le r.isLt hp.2⟩ j, hlt r j⟩
        if hinj : Function.Injective (fun pair : Fin p × Fin (gipBlkSize ℓ) => idx pair.1 pair.2) then
          some ⟨p, hp.1, hp.2, idx, hinj⟩
        else none
      else none
    else none

/-- Encode a valid `DecodedGipSets ℓ` into a `gipYLen ℓ`-bit string `y`. -/
noncomputable def encodeGipY (ℓ : Nat) (d : DecodedGipSets ℓ) : Fin (gipYLen ℓ) → Bool :=
  let w := gipWidth ℓ
  let blk := gipBlkSize ℓ
  fun u =>
    if hw : u.val < w then
      natToBits w d.p ⟨u.val, hw⟩
    else
      let off := u.val - w
      let entryIdx := off / w
      let s := off % w
      if hblk : 0 < blk then
        let r := entryIdx / blk
        let j := entryIdx % blk
        if hr : r < d.p then
          natToBits w (d.idx ⟨r, hr⟩ ⟨j, Nat.mod_lt _ hblk⟩).val
            ⟨s, Nat.mod_lt _ (by dsimp only [w, gipWidth]; omega)⟩
        else false
      else false

/-- Extensionality helper for `DecodedGipSets ℓ` across equal party counts. -/
private theorem decodedGipSets_eq_of_eq {ℓ p1 p2 : Nat}
    {h1a : 2 ≤ p1} {h1b : p1 ≤ gipMaxParties ℓ}
    {h2a : 2 ≤ p2} {h2b : p2 ≤ gipMaxParties ℓ}
    {idx1 : Fin p1 → Fin (gipBlkSize ℓ) → Fin ℓ}
    {idx2 : Fin p2 → Fin (gipBlkSize ℓ) → Fin ℓ}
    {inj1 : Function.Injective (fun pair : Fin p1 × Fin (gipBlkSize ℓ) => idx1 pair.1 pair.2)}
    {inj2 : Function.Injective (fun pair : Fin p2 × Fin (gipBlkSize ℓ) => idx2 pair.1 pair.2)}
    (hp : p1 = p2)
    (hidx : ∀ (r : Fin p1) (j : Fin (gipBlkSize ℓ)), idx1 r j = idx2 ⟨r.val, hp ▸ r.isLt⟩ j) :
    (⟨p1, h1a, h1b, idx1, inj1⟩ : DecodedGipSets ℓ) = ⟨p2, h2a, h2b, idx2, inj2⟩ := by
  subst hp
  congr 1
  funext r j
  exact hidx r j

/-- Round-trip decoding identity for `encodeGipY`: whenever `1 ≤ ℓ` and `1 ≤ gipBlkSize ℓ`,
`decodeGipY ℓ (encodeGipY ℓ d) = some d`. -/
theorem decodeGipY_encodeGipY {ℓ : Nat} (_hℓ : 1 ≤ ℓ) (hblk : 1 ≤ gipBlkSize ℓ)
    (d : DecodedGipSets ℓ) :
    decodeGipY ℓ (encodeGipY ℓ d) = some d := by
  classical
  have hw_pos : 0 < gipWidth ℓ := by dsimp only [gipWidth]; omega
  have hℓ_lt : ℓ < 2 ^ gipWidth ℓ := Nat.lt_pow_succ_log_self (by omega) ℓ
  have hp_lt : d.p < 2 ^ gipWidth ℓ := by
    have h1 : d.p ≤ Nat.log 2 ℓ := d.hp_le
    have h2 : Nat.log 2 ℓ ≤ ℓ := Nat.log_le_self 2 ℓ
    omega
  have hread_p : gipReadPartyCount ℓ (encodeGipY ℓ d) = d.p := by
    unfold gipReadPartyCount
    have hfun : (fun s : Fin (gipWidth ℓ) =>
        encodeGipY ℓ d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right _ _)⟩) =
        natToBits (gipWidth ℓ) d.p := by
      funext s
      dsimp only [encodeGipY]
      rw [dite_eq_left_of_eq_true (eq_true s.isLt)]
    rw [hfun]
    exact bitsToNat_natToBits hp_lt
  have hread_entry : ∀ (r : Fin d.p) (j : Fin (gipBlkSize ℓ)),
      gipReadEntry ℓ (encodeGipY ℓ d) ⟨r.val, lt_of_lt_of_le r.isLt d.hp_le⟩ j = (d.idx r j).val := by
    intro r j
    unfold gipReadEntry
    have hfun : (fun s : Fin (gipWidth ℓ) =>
        encodeGipY ℓ d ⟨gipWidth ℓ + (r.val * gipBlkSize ℓ + j.val) * gipWidth ℓ + s.val,
          gipEntryBit_lt ℓ ⟨r.val, lt_of_lt_of_le r.isLt d.hp_le⟩ j s⟩) =
        natToBits (gipWidth ℓ) (d.idx r j).val := by
      funext s
      dsimp only [encodeGipY]
      have hnotw : ¬ (gipWidth ℓ + (r.val * gipBlkSize ℓ + j.val) * gipWidth ℓ + s.val <
          gipWidth ℓ) := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnotw)]
      have hoff : gipWidth ℓ + (r.val * gipBlkSize ℓ + j.val) * gipWidth ℓ + s.val - gipWidth ℓ =
          (r.val * gipBlkSize ℓ + j.val) * gipWidth ℓ + s.val := by omega
      have hdiv_w : ((r.val * gipBlkSize ℓ + j.val) * gipWidth ℓ + s.val) / gipWidth ℓ =
          r.val * gipBlkSize ℓ + j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
      have hmod_w : ((r.val * gipBlkSize ℓ + j.val) * gipWidth ℓ + s.val) % gipWidth ℓ = s.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
      have hdiv_b : (r.val * gipBlkSize ℓ + j.val) / gipBlkSize ℓ = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hblk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod_b : (r.val * gipBlkSize ℓ + j.val) % gipBlkSize ℓ = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      rw [dite_eq_left_of_eq_true (eq_true (by omega : 0 < gipBlkSize ℓ))]
      simp only [hoff, hdiv_w, hmod_w, hdiv_b, hmod_b, r.isLt, ↓reduceDIte, Fin.eta]
    rw [hfun]
    exact bitsToNat_natToBits (Nat.lt_trans (d.idx r j).isLt hℓ_lt)
  unfold decodeGipY
  dsimp only
  have hp_cond : 2 ≤ gipReadPartyCount ℓ (encodeGipY ℓ d) ∧
      gipReadPartyCount ℓ (encodeGipY ℓ d) ≤ gipMaxParties ℓ := by
    rw [hread_p]; exact ⟨d.hp_ge2, d.hp_le⟩
  rw [dite_eq_left_of_eq_true (eq_true hp_cond)]
  have hlt : ∀ (r : Fin (gipReadPartyCount ℓ (encodeGipY ℓ d))) (j : Fin (gipBlkSize ℓ)),
      gipReadEntry ℓ (encodeGipY ℓ d) ⟨r.val, lt_of_lt_of_le r.isLt hp_cond.2⟩ j < ℓ := by
    intro r j
    have hr : r.val < d.p := hread_p ▸ r.isLt
    have he := hread_entry ⟨r.val, hr⟩ j
    rw [he]
    exact (d.idx ⟨r.val, hr⟩ j).isLt
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have hinj : Function.Injective (fun pair : Fin (gipReadPartyCount ℓ (encodeGipY ℓ d)) ×
      Fin (gipBlkSize ℓ) =>
      (⟨gipReadEntry ℓ (encodeGipY ℓ d) ⟨pair.1.val, lt_of_lt_of_le pair.1.isLt hp_cond.2⟩ pair.2,
        hlt pair.1 pair.2⟩ : Fin ℓ)) := by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
    have hr1 : r₁.val < d.p := hread_p ▸ r₁.isLt
    have hr2 : r₂.val < d.p := hread_p ▸ r₂.isLt
    have hv : (d.idx ⟨r₁.val, hr1⟩ j₁).val = (d.idx ⟨r₂.val, hr2⟩ j₂).val := by
      have h1 := hread_entry ⟨r₁.val, hr1⟩ j₁
      have h2 := hread_entry ⟨r₂.val, hr2⟩ j₂
      have hv0 : gipReadEntry ℓ (encodeGipY ℓ d) ⟨r₁.val, lt_of_lt_of_le r₁.isLt hp_cond.2⟩ j₁ =
          gipReadEntry ℓ (encodeGipY ℓ d) ⟨r₂.val, lt_of_lt_of_le r₂.isLt hp_cond.2⟩ j₂ :=
        congrArg Fin.val heq
      rw [h1, h2] at hv0
      exact hv0
    have hpair : ((⟨r₁.val, hr1⟩, j₁) : Fin d.p × Fin (gipBlkSize ℓ)) = (⟨r₂.val, hr2⟩, j₂) :=
      d.inj (Fin.ext hv)
    have hfst : (⟨r₁.val, hr1⟩ : Fin d.p) = ⟨r₂.val, hr2⟩ := congrArg Prod.fst hpair
    have hsnd : j₁ = j₂ := congrArg Prod.snd hpair
    have hr_val : r₁.val = r₂.val := congrArg (fun x : Fin d.p => x.val) hfst
    exact Prod.ext (Fin.ext hr_val) hsnd
  rw [dite_eq_left_of_eq_true (eq_true hinj)]
  congr 1
  rcases d with ⟨p0, hp0_ge2, hp0_le, idx0, hinj0⟩
  refine decodedGipSets_eq_of_eq hread_p fun r j => ?_
  ext
  exact hread_entry ⟨r.val, hread_p ▸ r.isLt⟩ j

/-- **HR '15 Hard Function `f_{GIP}(x, y)` (`gipHardFn ℓ`, HR '15 §3.3, p. 388):**
Given `(x, y) ∈ {0, 1}^ℓ × {0, 1}^{gipYLen ℓ}`, decodes `y` into `p` pairwise-disjoint
`⌊ℓ^{0.9}⌋`-element subsets `S₁, ..., S_p ⊆ Fin ℓ` and evaluates
`GIP_{p, ⌊ℓ^{0.9}⌋}(x|_{S₁}, ..., x|_{S_p})` (or `false` if `y` is malformed). -/
noncomputable def gipHardFn (ℓ : Nat) (z : Fin (gipN ℓ) → Bool) : Bool :=
  match decodeGipY ℓ (gipSplitY z) with
  | none => false
  | some d => gip d.p (gipBlkSize ℓ) (fun r j => gipSplitX z (d.idx r j))

/-- Whenever `2 ≤ gipMaxParties ℓ`, `1 ≤ gipBlkSize ℓ`, and `2 * gipBlkSize ℓ ≤ ℓ`, `gipHardFn ℓ` is
non-constant (hence no `0`-input-gate circuit can compute it). -/
theorem gipHardFn_nonconst {ℓ : Nat} (hℓ : 1 ≤ ℓ) (hmax : 2 ≤ gipMaxParties ℓ)
    (hblk : 1 ≤ gipBlkSize ℓ) (h2blk : 2 * gipBlkSize ℓ ≤ ℓ) :
    ∃ z₀ z₁ : Fin (gipN ℓ) → Bool, gipHardFn ℓ z₀ = false ∧ gipHardFn ℓ z₁ = true := by
  let blk := gipBlkSize ℓ
  let idx : Fin 2 → Fin blk → Fin ℓ := fun r j =>
    ⟨r.val * blk + j.val, by
      have hr : r.val ≤ 1 := by omega
      have hj : j.val < blk := j.isLt
      have : r.val * blk + j.val < 2 * blk := by
        cases hrv : r.val with
        | zero => omega
        | succ k =>
            have hk : k = 0 := by omega
            subst hk; omega
      omega⟩
  have hinj : Function.Injective (fun pair : Fin 2 × Fin blk => idx pair.1 pair.2) := by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
    have hv : r₁.val * blk + j₁.val = r₂.val * blk + j₂.val := congrArg Fin.val heq
    have hr : r₁.val = r₂.val := by
      have h1 : (r₁.val * blk + j₁.val) / blk = r₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hblk, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
      have h2 : (r₂.val * blk + j₂.val) / blk = r₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hblk, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
      rw [← h1, ← h2, hv]
    have hj : j₁.val = j₂.val := by rw [hr] at hv; omega
    exact Prod.ext (Fin.ext hr) (Fin.ext hj)
  let d : DecodedGipSets ℓ := ⟨2, le_rfl, hmax, idx, hinj⟩
  let y := encodeGipY ℓ d
  let z₀ : Fin (gipN ℓ) → Bool := fun w =>
    if hw : w.val < ℓ then false else y ⟨w.val - ℓ, by have := w.isLt; dsimp only [gipN] at this; omega⟩
  let z₁ : Fin (gipN ℓ) → Bool := fun w =>
    if hw : w.val < ℓ then decide (w.val = 0 ∨ w.val = blk)
    else y ⟨w.val - ℓ, by have := w.isLt; dsimp only [gipN] at this; omega⟩
  have hy0 : gipSplitY z₀ = y := by
    funext u; dsimp only [gipSplitY, z₀]
    have hnot : ¬ (ℓ + u.val < ℓ) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hy1 : gipSplitY z₁ = y := by
    funext u; dsimp only [gipSplitY, z₁]
    have hnot : ¬ (ℓ + u.val < ℓ) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  refine ⟨z₀, z₁, ?_, ?_⟩
  · unfold gipHardFn
    rw [hy0, decodeGipY_encodeGipY hℓ hblk d]
    dsimp only
    have hsign : boolSign (gip 2 blk (fun r j => gipSplitX z₀ (idx r j))) = 1 := by
      rw [boolSign_gip]
      refine Finset.prod_eq_one fun j _ => ?_
      have hcol : colAnd (fun r j => gipSplitX z₀ (idx r j)) j = false := by
        unfold colAnd
        simp only [decide_eq_false_iff_not, not_forall]
        refine ⟨0, ?_⟩
        dsimp only [gipSplitX, z₀]
        rw [dite_eq_left_of_eq_true (eq_true (idx 0 j).isLt)]
        decide
      rw [hcol, boolSign_false]
    cases hg : gip 2 blk (fun r j => gipSplitX z₀ (idx r j))
    · rfl
    · rw [hg, boolSign_true] at hsign; omega
  · unfold gipHardFn
    rw [hy1, decodeGipY_encodeGipY hℓ hblk d]
    dsimp only
    have hsign : boolSign (gip 2 blk (fun r j => gipSplitX z₁ (idx r j))) = -1 := by
      rw [boolSign_gip]
      have hcol : ∀ j : Fin blk,
          boolSign (colAnd (fun r j => gipSplitX z₁ (idx r j)) j) =
            if j.val = 0 then (-1 : ℤ) else 1 := by
        intro j
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte]
          have ht : colAnd (fun r j => gipSplitX z₁ (idx r j)) j = true := by
            unfold colAnd
            simp only [decide_eq_true_eq]
            intro r
            dsimp only [gipSplitX, z₁]
            rw [dite_eq_left_of_eq_true (eq_true (idx r j).isLt)]
            simp only [idx, hj0, add_zero, decide_eq_true_eq]
            have hr : r.val = 0 ∨ r.val = 1 := by omega
            rcases hr with h0 | h1
            · left; simp [h0]
            · right; simp [h1]
          rw [ht, boolSign_true]
        · simp only [hj0, ↓reduceIte]
          have hf : colAnd (fun r j => gipSplitX z₁ (idx r j)) j = false := by
            unfold colAnd
            simp only [decide_eq_false_iff_not, not_forall]
            refine ⟨0, ?_⟩
            dsimp only [gipSplitX, z₁]
            rw [dite_eq_left_of_eq_true (eq_true (idx 0 j).isLt)]
            simp only [idx, Fin.val_zero, zero_mul, zero_add, decide_eq_true_eq, not_or]
            exact ⟨hj0, by omega⟩
          rw [hf, boolSign_false]
      simp_rw [hcol]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
      have hfilt : (Finset.univ.filter fun j : Fin blk => j.val = 0) = {⟨0, hblk⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hfilt, Finset.card_singleton, pow_one]
    cases hg : gip 2 blk (fun r j => gipSplitX z₁ (idx r j))
    · rw [hg, boolSign_false] at hsign; omega
    · rfl

/-- Helper: elementary exponential dominance `(L + 1) ^ 21 ≤ 2 ^ L` for every `L ≥ 200`. -/
private theorem add_one_pow_21_le_two_pow : ∀ L : Nat, 200 ≤ L → (L + 1) ^ 21 ≤ 2 ^ L := by
  intro L hL
  induction L with
  | zero => omega
  | succ k ih =>
      by_cases hk : k < 200
      · have heq : k + 1 = 200 := by omega
        rw [heq]
        have h201 : (201 : Nat) ≤ 2 ^ 8 := by norm_num
        calc (200 + 1 : Nat) ^ 21
            ≤ (2 ^ 8) ^ 21 := Nat.pow_le_pow_left h201 21
          _ = 2 ^ 168 := by rw [← Nat.pow_mul]
          _ ≤ 2 ^ 200 := Nat.pow_le_pow_right (by omega) (by omega)
      · have hk200 : 200 ≤ k := by omega
        have hih := ih hk200
        have h101_7 : (101 : Nat) ^ 7 ≤ 11 * 10 ^ 13 := by norm_num
        have h11_3 : (11 : Nat) ^ 3 ≤ 2 * 10 ^ 3 := by norm_num
        have h101_21 : (101 : Nat) ^ 21 ≤ 2 * 100 ^ 21 := by
          calc (101 : Nat) ^ 21
              = (101 ^ 7) ^ 3 := by rw [← Nat.pow_mul]
            _ ≤ (11 * 10 ^ 13) ^ 3 := Nat.pow_le_pow_left h101_7 3
            _ = 11 ^ 3 * (10 ^ 13) ^ 3 := Nat.mul_pow _ _ _
            _ ≤ (2 * 10 ^ 3) * (10 ^ 13) ^ 3 := Nat.mul_le_mul_right _ h11_3
            _ = 2 * (10 ^ 2) ^ 21 := by rw [← Nat.pow_mul, ← Nat.pow_mul, mul_assoc, ← pow_add]
            _ = 2 * 100 ^ 21 := by norm_num
        have hstep : (100 * (k + 2)) ^ 21 ≤ (101 * (k + 1)) ^ 21 :=
          Nat.pow_le_pow_left (by omega) 21
        have hmul : 100 ^ 21 * (k + 2) ^ 21 ≤ 100 ^ 21 * (2 * (k + 1) ^ 21) := by
          calc 100 ^ 21 * (k + 2) ^ 21
              = (100 * (k + 2)) ^ 21 := (Nat.mul_pow _ _ _).symm
            _ ≤ (101 * (k + 1)) ^ 21 := hstep
            _ = 101 ^ 21 * (k + 1) ^ 21 := Nat.mul_pow _ _ _
            _ ≤ (2 * 100 ^ 21) * (k + 1) ^ 21 := Nat.mul_le_mul_right _ h101_21
            _ = 100 ^ 21 * (2 * (k + 1) ^ 21) := by ring
        have hle : (k + 2) ^ 21 ≤ 2 * (k + 1) ^ 21 :=
          Nat.le_of_mul_le_mul_left hmul (by positivity)
        calc (k + 1 + 1) ^ 21
            = (k + 2) ^ 21 := rfl
          _ ≤ 2 * (k + 1) ^ 21 := hle
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]

/-- Helper: `Real.log (L : ℝ) ≤ 2 * Real.sqrt L` for all `L ≥ 1`. -/
private theorem log_le_two_mul_sqrt {L : Nat} (hL : 1 ≤ L) :
    Real.log (L : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
  have hsq : (L : ℝ) = Real.sqrt (L : ℝ) ^ 2 := (Real.sq_sqrt hLpos.le).symm
  have hlog_sq : Real.log (L : ℝ) = 2 * Real.log (Real.sqrt (L : ℝ)) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    norm_num
  have h1 := Real.log_le_sub_one_of_pos hsq_pos
  linarith

/-- Standalone arithmetic contradiction for `Theorem 1`: for `L ≥ 200`, `2 ^ L ≤ ℓ`,
`blk = ⌊ℓ^{0.9}⌋`, `m' + 1 ≤ L / 5`, and `blk / 4^m' ≤ starSz`, we cannot have
`starSz < (L + 1) ^ 2`. -/
private theorem theorem1_final_contradiction {L ℓ blk m' starSz : Nat}
    (hL200 : 200 ≤ L) (hℓ_pos : 1 ≤ ℓ) (h2L_le : 2 ^ L ≤ ℓ)
    (hblk_eq : blk = Nat.floor ((ℓ : ℝ) ^ (9 / 10 : ℝ)))
    (hm'_le : m' + 1 ≤ L / 5) (hbns : blk / 4 ^ m' ≤ starSz)
    (hstar_lt : (starSz : ℝ) < ((L + 1 : Nat) : ℝ) ^ 2) : False := by
  have h4m_le : (4 ^ m' : ℝ) ≤ (ℓ : ℝ) ^ (2 / 5 : ℝ) := by
    have hpow : (4 ^ m') ^ 5 ≤ ℓ ^ 2 := by
      have h10 : 10 * m' ≤ 2 * L := by omega
      calc (4 ^ m') ^ 5
          = ((2 ^ 2) ^ m') ^ 5 := by norm_num
        _ = 2 ^ (10 * m') := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
        _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) h10
        _ = (2 ^ L) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ ℓ ^ 2 := Nat.pow_le_pow_left h2L_le 2
    have h := nat_le_rpow_of_pow_le (a := 4 ^ m') (N := ℓ) (p := 2) (q := 5) (by norm_num) hpow
    simpa using h
  have hblk_lb : (ℓ : ℝ) ^ (9 / 10 : ℝ) / 2 ≤ (blk : ℝ) := by
    have h1 : (ℓ : ℝ) ^ (9 / 10 : ℝ) - 1 < (blk : ℝ) := by
      rw [hblk_eq]; exact Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) ^ (9 / 10 : ℝ) := by
      have hpow : 2 ^ 10 ≤ ℓ ^ 9 := by
        have h10 : 2 ^ 10 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        have hle : 2 ^ 10 ≤ ℓ := le_trans h10 h2L_le
        calc 2 ^ 10 ≤ ℓ := hle
          _ = ℓ ^ 1 := (pow_one ℓ).symm
          _ ≤ ℓ ^ 9 := Nat.pow_le_pow_right hℓ_pos (by omega)
      have h := nat_le_rpow_of_pow_le (a := 2) (N := ℓ) (p := 9) (q := 10) (by norm_num) hpow
      simpa using h
    linarith
  have hsqrt_gt : ((L + 1 : Nat) : ℝ) ^ 2 + 1 < (ℓ : ℝ) ^ (1 / 2 : ℝ) / 2 := by
    have hpow21 := add_one_pow_21_le_two_pow L hL200
    have h6 : 4 * ((L + 1) ^ 2 + 1) ^ 2 < 2 ^ L := by
      have h1 : (L + 1) ^ 2 + 1 ≤ 2 * (L + 1) ^ 2 := by nlinarith
      have h2 : 4 * ((L + 1) ^ 2 + 1) ^ 2 ≤ 16 * (L + 1) ^ 4 := by nlinarith
      have h3 : 16 * (L + 1) ^ 4 < (L + 1) ^ 21 := by
        have hLp : 201 ≤ L + 1 := by omega
        have h16 : 16 < (L + 1) ^ 17 := by
          calc 16 < 201 := by omega
            _ ≤ L + 1 := hLp
            _ = (L + 1) ^ 1 := (pow_one _).symm
            _ ≤ (L + 1) ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
        calc 16 * (L + 1) ^ 4 < (L + 1) ^ 17 * (L + 1) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h16 (by positivity)
          _ = (L + 1) ^ 21 := by rw [← pow_add]
      omega
    have h6_ℓ : 4 * ((L + 1) ^ 2 + 1) ^ 2 < ℓ := lt_of_lt_of_le h6 h2L_le
    have h6_r : (2 * (((L + 1 : Nat) : ℝ) ^ 2 + 1)) ^ 2 < (ℓ : ℝ) := by
      have hcast : ((4 * ((L + 1) ^ 2 + 1) ^ 2 : Nat) : ℝ) < (ℓ : ℝ) := by exact_mod_cast h6_ℓ
      push_cast at hcast ⊢
      linarith
    have hsq_eq : ((ℓ : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : Nat) = (ℓ : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg ℓ)]
      norm_num
    have hlt_sq : 2 * (((L + 1 : Nat) : ℝ) ^ 2 + 1) < (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
      by_contra hge
      push Not at hge
      have hnn : (0 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h2 := pow_le_pow_left₀ hnn hge 2
      rw [hsq_eq] at h2
      linarith
    linarith
  have hdiv_lb : (ℓ : ℝ) ^ (1 / 2 : ℝ) / 2 - 1 < ((blk / 4 ^ m' : Nat) : ℝ) := by
    have h4pos : (0 : ℝ) < (4 ^ m' : ℝ) := by positivity
    have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
    have hq : (blk : ℝ) / (4 ^ m' : ℝ) - 1 < ((blk / 4 ^ m' : Nat) : ℝ) := by
      have hmod := Nat.div_add_mod blk (4 ^ m')
      have hrem : blk % 4 ^ m' < 4 ^ m' := Nat.mod_lt _ (by positivity)
      have hlt_nat : blk < 4 ^ m' * (blk / 4 ^ m' + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hlt_r : (blk : ℝ) < (4 ^ m' : ℝ) * (((blk / 4 ^ m' : Nat) : ℝ) + 1) := by
        have hc : (blk : ℝ) < ((4 ^ m' * (blk / 4 ^ m' + 1) : Nat) : ℝ) := by exact_mod_cast hlt_nat
        push_cast at hc
        exact hc
      rw [sub_lt_iff_lt_add, div_lt_iff₀ h4pos]
      linarith
    have hratio : (ℓ : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (blk : ℝ) / (4 ^ m' : ℝ) := by
      rw [le_div_iff₀ h4pos]
      have hsplit : (ℓ : ℝ) ^ (9 / 10 : ℝ) = (ℓ : ℝ) ^ (1 / 2 : ℝ) * (ℓ : ℝ) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hℓ_rpos]; norm_num
      calc (ℓ : ℝ) ^ (1 / 2 : ℝ) / 2 * (4 ^ m' : ℝ)
          ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) / 2 * (ℓ : ℝ) ^ (2 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left h4m_le (by positivity)
        _ = (ℓ : ℝ) ^ (9 / 10 : ℝ) / 2 := by rw [hsplit]; ring
        _ ≤ (blk : ℝ) := hblk_lb
    linarith
  have hbns_r : ((blk / 4 ^ m' : Nat) : ℝ) ≤ (starSz : ℝ) := by exact_mod_cast hbns
  linarith

/-- **Explicit Non-Asymptotic `Theorem 1` Engine (`hr15_theorem1_explicit`):**
Given `0 < γ < 1 / 100`, `ℓ : Nat` with `L = Nat.log 2 ℓ ≥ 200`, satisfying the explicit finite
conditions (auxiliary length `gipYLen ℓ ≤ (γ / 2) * ℓ`, `(16 / γ) ^ 100 ≤ ℓ / 2`, two-phase budget
`P_max ≤ L / 5`, `P_max * gipBlkSize ℓ ≤ (γ / 4) * ℓ`, and `(L + 1) ^ 2 < ⌊ℓ^{0.9}⌋ / 4^{L/5}`),
every `MedFanInCircuit (gipN ℓ)` of input fan-in `≤ ⌊(1 - γ) * gipN ℓ⌋` computing `gipHardFn ℓ`
satisfies `(γ / 50) * (Nat.log 2 (gipN ℓ) : ℝ) ^ 2 ≤ (C.starSize : ℝ)` (and hence `≤ C.size`).
Incorporates the `p = 1` dummy-set padding guard (`S₂ ⊆ Fin ℓ \ S₁`) for `gip_nof_cost_lower_bound`. -/
theorem hr15_theorem1_explicit {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 100)
    {ℓ : Nat} (hL1000 : 1000 ≤ Nat.log 2 ℓ)
    (hylen : (gipYLen ℓ : ℝ) ≤ (γ / 2) * (ℓ : ℝ))
    (hℓ_large : (16 / γ) ^ 100 ≤ (ℓ : ℝ) / 2)
    (hphase2 : Nat.ceil ((8 / γ) * Real.log (Nat.log 2 ℓ : ℝ)) + 1 ≤ Nat.log 2 ℓ / 30)
    (hL_bud : (Nat.log 2 ℓ : ℝ) * (gipBlkSize ℓ : ℝ) ≤ (γ / 4) * (ℓ : ℝ))
    (hC : MedFanInCircuit (gipN ℓ))
    (hfan : hC.HasInputFanIn (Nat.floor ((1 - γ) * (gipN ℓ : ℝ))))
    (heval : ∀ z : Fin (gipN ℓ) → Bool, hC.eval z = gipHardFn ℓ z) :
    (γ / 50) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤ (hC.starSize : ℝ) ∧
    (γ / 50) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤ (hC.size : ℝ) := by
  let L := Nat.log 2 ℓ
  let n := gipN ℓ
  let blk := gipBlkSize ℓ
  have hL200 : 200 ≤ L := by dsimp only [L]; omega
  have hℓ_ne0 : ℓ ≠ 0 := by
    intro h0; subst h0; simp at hL1000
  have hℓ_pos : 1 ≤ ℓ := by omega
  have h2L_le : 2 ^ L ≤ ℓ := Nat.pow_log_le_self 2 hℓ_ne0
  have hℓ_lt : ℓ < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) ℓ
  have hblk_pos : 1 ≤ blk := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (9 / 10 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hℓ_pos) (by norm_num)
    exact Nat.le_floor (by simpa using h1)
  have h2blk_le : 2 * blk ≤ ℓ := by
    have h1 : (2 : ℝ) * (blk : ℝ) ≤ (ℓ : ℝ) := by
      have hLge : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
      have hLmul : (2 : ℝ) * (blk : ℝ) ≤ (L : ℝ) * (blk : ℝ) :=
        mul_le_mul_of_nonneg_right hLge (Nat.cast_nonneg _)
      have hγ4 : (γ / 4) * (ℓ : ℝ) ≤ (ℓ : ℝ) := by nlinarith
      exact le_trans hLmul (le_trans hL_bud hγ4)
    exact_mod_cast h1
  -- First prove the `starSize` bound; `size` follows via `starSize_le_size`.
  suffices hstar : (γ / 50) * ((Nat.log 2 n : Nat) : ℝ) ^ 2 ≤ (hC.starSize : ℝ) by
    exact ⟨hstar, le_trans hstar (by exact_mod_cast hC.starSize_le_size)⟩
  by_contra hlt
  push Not at hlt
  have hn_le_2ℓ : n ≤ 2 * ℓ := by
    have h1 : (gipYLen ℓ : ℝ) ≤ (ℓ : ℝ) := by nlinarith
    have h2 : gipYLen ℓ ≤ ℓ := by exact_mod_cast h1
    dsimp only [n, gipN]; omega
  have hn_ne0 : n ≠ 0 := by dsimp only [n, gipN]; omega
  have hlogn_le : Nat.log 2 n ≤ L + 1 := by
    have hlt2 : n < 2 ^ (L + 2) := by
      have : 2 * 2 ^ (L + 1) = 2 ^ (L + 2) := by conv_rhs => rw [pow_succ, Nat.mul_comm]
      omega
    have hle := Nat.log_lt_of_lt_pow hn_ne0 hlt2
    omega
  -- Check `hC.starSize ≠ 0` (otherwise `hC.eval` is constant, contradicting `gipHardFn_nonconst`).
  have hstar_pos : 1 ≤ hC.starSize := by
    by_contra h0
    have hcard0 : hC.inputReadingGates.card = 0 := by
      unfold MedFanInCircuit.starSize at h0; omega
    have hemp : hC.inputReadingGates = ∅ := Finset.card_eq_zero.mp hcard0
    have hconst : ∀ z₁ z₂ : Fin (gipN ℓ) → Bool, hC.eval z₁ = hC.eval z₂ := by
      intro z₁ z₂
      have hall : ∀ (k : Nat) (hk : k < hC.size),
          hC.evalGate z₁ ⟨k, hk⟩ = hC.evalGate z₂ ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          rw [hC.evalGate_eq, hC.evalGate_eq]
          have hno : (hC.gates ⟨k, hk⟩).inputVars = ∅ := by
            by_contra hne
            have hmem : (⟨k, hk⟩ : Fin hC.size) ∈ hC.inputReadingGates :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty _ hmem
          exact (hC.gates ⟨k, hk⟩).dependsOnly _ _ _ _
            (fun v hv => by rw [hno] at hv; exact absurd hv (Finset.notMem_empty v))
            (fun j _ => ih j.val j.isLt (Nat.lt_trans j.isLt hk))
      unfold MedFanInCircuit.eval
      cases hout : hC.out with
      | inl b => rfl
      | inr g => exact hall g.val g.isLt
    obtain ⟨z₀, z₁, hz0, hz1⟩ := gipHardFn_nonconst hℓ_pos (by dsimp only [gipMaxParties]; omega)
      hblk_pos h2blk_le
    have h1 := hconst z₀ z₁
    rw [heval z₀, heval z₁, hz0, hz1] at h1
    exact Bool.noConfusion h1
  -- Build the bipartite non-reading graph `G` between `A = hC.inputReadingGates` and `Fin ℓ`.
  let A : Finset (Fin hC.size) := hC.inputReadingGates
  let B : Finset (Fin ℓ) := Finset.univ
  let liftX : Fin ℓ → Fin (gipN ℓ) := fun v => ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩
  let G : Fin hC.size → Fin ℓ → Prop := fun i v => liftX v ∉ (hC.gates i).inputVars
  have hdeg : ∀ i ∈ A, (γ / 2) * (B.card : ℝ) ≤ ((B.filter (fun v => G i v)).card : ℝ) := by
    intro i _
    have hBcard : B.card = ℓ := by simp [B]
    rw [hBcard]
    have hfan_i : ((hC.gates i).inputVars.card : ℝ) ≤ (1 - γ) * (n : ℝ) := by
      have h1 : ((hC.gates i).inputVars.card : ℝ) ≤ (Nat.floor ((1 - γ) * (n : ℝ)) : ℝ) := by
        exact_mod_cast hfan i
      have hnn : 0 ≤ (1 - γ) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      exact le_trans h1 (Nat.floor_le hnn)
    -- Every `v ∈ Fin ℓ` not in `B.filter (G i)` maps injectively via `liftX` into `(hC.gates i).inputVars`.
    let readX := B.filter (fun v => ¬ G i v)
    have hpart : (B.filter (fun v => G i v)).card + readX.card = ℓ := by
      simpa [B, readX] using Finset.card_filter_add_card_filter_not (s := B) (p := fun v => G i v)
    have hread_le : readX.card ≤ (hC.gates i).inputVars.card := by
      have hinj : Function.Injective liftX := fun a b h =>
        Fin.ext (by simpa [liftX] using congrArg Fin.val h)
      have hsub : readX.image liftX ⊆ (hC.gates i).inputVars := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have hnotG := (Finset.mem_filter.mp hv).2
        dsimp only [G] at hnotG
        exact not_not.mp hnotG
      rw [← Finset.card_image_of_injective readX hinj]
      exact Finset.card_le_card hsub
    have hpart_r : ((B.filter (fun v => G i v)).card : ℝ) + (readX.card : ℝ) = (ℓ : ℝ) := by
      exact_mod_cast hpart
    have hread_r : (readX.card : ℝ) ≤ (1 - γ) * (n : ℝ) :=
      le_trans (by exact_mod_cast hread_le) hfan_i
    have hn_r : (n : ℝ) = (ℓ : ℝ) + (gipYLen ℓ : ℝ) := by dsimp only [n, gipN]; push_cast; rfl
    nlinarith
  -- Bound `P_max ≤ L / 5`.
  have hPmax_le : Nat.ceil (4 * (A.card : ℝ) / ((γ / 2) * ((L - 1 : Nat) : ℝ))) +
      Nat.ceil ((4 / (γ / 2)) * Real.log (L : ℝ)) + 1 ≤ L / 5 := by
    have hA_lt : (A.card : ℝ) < (γ / 50) * ((L + 1 : Nat) : ℝ) ^ 2 := by
      have h1 : (Nat.log 2 n : ℝ) ≤ ((L + 1 : Nat) : ℝ) := by exact_mod_cast hlogn_le
      have h2 : (Nat.log 2 n : ℝ) ^ 2 ≤ ((L + 1 : Nat) : ℝ) ^ 2 := by nlinarith
      have h3 : (γ / 50) * (Nat.log 2 n : ℝ) ^ 2 ≤ (γ / 50) * ((L + 1 : Nat) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact lt_of_lt_of_le hlt h3
    have hLm_pos : (0 : ℝ) < ((L - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    have hphase1_le : 4 * (A.card : ℝ) / ((γ / 2) * ((L - 1 : Nat) : ℝ)) ≤
        (161 / 1000 : ℝ) * (L : ℝ) := by
      rw [div_le_iff₀ (mul_pos (by linarith) hLm_pos)]
      have h4A : 4 * (A.card : ℝ) ≤ (4 * γ / 50) * ((L + 1 : Nat) : ℝ) ^ 2 := by nlinarith
      have hL1000_r : (1000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1000
      have hLm_eq : ((L - 1 : Nat) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      have hLp_eq : ((L + 1 : Nat) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
      rw [hLp_eq] at h4A
      rw [hLm_eq]
      have hquad : (4 / 50 : ℝ) * ((L : ℝ) + 1) ^ 2 ≤
          (161 / 1000 : ℝ) * (L : ℝ) * ((1 / 2 : ℝ) * ((L : ℝ) - 1)) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hquad hγ0.le
      linarith
    have hc1 : Nat.ceil (4 * (A.card : ℝ) / ((γ / 2) * ((L - 1 : Nat) : ℝ))) ≤
        161 * L / 1000 + 1 := by
      refine Nat.ceil_le.mpr ?_
      have hdiv : (161 * L : ℝ) / 1000 ≤ ((161 * L / 1000 + 1 : Nat) : ℝ) := by
        have hlt_div : 161 * L < 1000 * (161 * L / 1000 + 1) := by omega
        have hlt_r : (161 * L : ℝ) < 1000 * ((161 * L / 1000 + 1 : Nat) : ℝ) := by
          exact_mod_cast hlt_div
        linarith
      have heq : (161 / 1000 : ℝ) * (L : ℝ) = (161 * L : ℝ) / 1000 := by ring
      linarith
    have hc2 : Nat.ceil ((4 / (γ / 2)) * Real.log (L : ℝ)) + 1 ≤ L / 30 := by
      have heq : (4 : ℝ) / (γ / 2) = 8 / γ := by ring
      rw [heq]
      exact hphase2
    have hL1000' : 1000 ≤ L := hL1000
    omega
  have hBcard : B.card = ℓ := by simp [B]
  have hbudget :
      ((Nat.ceil (4 * (A.card : ℝ) / ((γ / 2) * ((L - 1 : Nat) : ℝ))) +
        Nat.ceil ((4 / (γ / 2)) * Real.log (L : ℝ)) + 1 : Nat) : ℝ) *
      ((Nat.floor ((B.card : ℝ) ^ (9 / 10 : ℝ)) : Nat) : ℝ) ≤ ((γ / 2) / 2) * (B.card : ℝ) := by
    rw [hBcard]
    have h1 : ((Nat.ceil (4 * (A.card : ℝ) / ((γ / 2) * ((L - 1 : Nat) : ℝ))) +
        Nat.ceil ((4 / (γ / 2)) * Real.log (L : ℝ)) + 1 : Nat) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (4 * (A.card : ℝ) / ((γ / 2) * ((L - 1 : Nat) : ℝ))) +
        Nat.ceil ((4 / (γ / 2)) * Real.log (L : ℝ)) + 1 ≤ L)
    have h2 : ((Nat.ceil (4 * (A.card : ℝ) / ((γ / 2) * ((L - 1 : Nat) : ℝ))) +
        Nat.ceil ((4 / (γ / 2)) * Real.log (L : ℝ)) + 1 : Nat) : ℝ) * (blk : ℝ) ≤
        (L : ℝ) * (blk : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have h3 : (γ / 2) / 2 * (ℓ : ℝ) = (γ / 4) * (ℓ : ℝ) := by ring
    rw [h3]
    exact le_trans h2 hL_bud
  have hB_large' : (8 / (γ / 2)) ^ 100 ≤ (B.card : ℝ) / 2 := by
    rw [hBcard]
    have heq : (8 : ℝ) / (γ / 2) = 16 / γ := by ring
    rw [heq]; exact hℓ_large
  obtain ⟨p, T, S, hp_le, hTS_spec, hTS_disj, hT_cov, hG_comp⟩ :=
    hr15_lemma6_repaired_two_phase A B G (L := L) (γ := γ / 2) (by linarith) (by linarith)
      (by omega) (by rw [hBcard]; exact h2L_le) hB_large' hdeg hbudget
  have hp_le_L5 : p ≤ L / 5 := le_trans hp_le hPmax_le
  -- `p ≥ 1` because `A.Nonempty` (`hstar_pos`).
  have hp_pos : 1 ≤ p := by
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hstar_pos
    obtain ⟨i0, _⟩ := hT_cov a0 ha0
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i0.isLt
  -- `[P2-HR15-BNS-P2]` Pad with a dummy disjoint set `S_dummy` if `p = 1`, yielding `m' ≥ 1` (`p' = m' + 1`).
  have hpad_exists : ∃ (m' : Nat) (S' : Fin (m' + 1) → Finset (Fin ℓ)) (spk : Fin hC.size → Fin (m' + 1)),
      1 ≤ m' ∧ m' + 1 ≤ L / 5 ∧
      (∀ r : Fin (m' + 1), (S' r).card = blk) ∧
      (∀ r₁ r₂ : Fin (m' + 1), r₁ ≠ r₂ → Disjoint (S' r₁) (S' r₂)) ∧
      (∀ i : Fin hC.size, i ∈ hC.inputReadingGates → ∀ v ∈ S' (spk i), G i v) := by
    by_cases hp1 : p = 1
    · subst hp1
      have hS0_card : (S 0).card = blk := by
        simpa [hBcard, blk, gipBlkSize] using (hTS_spec 0).2.2
      have hcomp_card : blk ≤ (Finset.univ \ S 0).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hS0_card]
        omega
      obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hcomp_card
      let S' : Fin 2 → Finset (Fin ℓ) := fun r => if r.val = 0 then S 0 else S1
      refine ⟨1, S', fun _ => 0, le_rfl, by omega, ?_, ?_, ?_⟩
      · intro r
        dsimp only [S']
        by_cases hr : r.val = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]; exact hS0_card
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]; exact hS1_card
      · intro r₁ r₂ hne
        have hd01 : Disjoint (S 0) S1 :=
          Finset.disjoint_of_subset_right hS1_sub Finset.disjoint_sdiff
        have hcases : (r₁.val = 0 ∧ r₂.val = 1) ∨ (r₁.val = 1 ∧ r₂.val = 0) := by
          have : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
          omega
        dsimp only [S']
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega : r₂.val ≠ 0))]
          exact hd01
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : r₁.val ≠ 0)),
            ite_eq_left_of_eq_true _ _ (eq_true h2)]
          exact hd01.symm
      · intro i hi v hv
        dsimp only [S'] at hv
        rw [Fin.val_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hv
        obtain ⟨j0, hj0⟩ := hT_cov i hi
        have hj0_eq : j0 = 0 := Fin.ext (by omega)
        subst hj0_eq
        exact hG_comp 0 i hj0 v hv
    · have hp2 : 2 ≤ p := by omega
      classical
      let m' := p - 1
      have hp_eq : m' + 1 = p := by omega
      let castF : Fin (m' + 1) → Fin p := fun r => ⟨r.val, by omega⟩
      let S' : Fin (m' + 1) → Finset (Fin ℓ) := fun r => S (castF r)
      let spk : Fin hC.size → Fin (m' + 1) := fun i =>
        if hi : i ∈ A then ⟨(Classical.choose (hT_cov i hi)).val, by omega⟩ else ⟨0, by omega⟩
      refine ⟨m', S', spk, by omega, by omega,
        fun r => by simpa [hBcard, blk, gipBlkSize, S'] using (hTS_spec (castF r)).2.2,
        fun r₁ r₂ hne => (hTS_disj (castF r₁) (castF r₂) (fun h =>
          hne (Fin.ext (by simpa [castF] using congrArg Fin.val h)))).2, ?_⟩
      intro i hi v hv
      have hspk : i ∈ T (castF (spk i)) := by
        dsimp only [spk, castF]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        exact Classical.choose_spec (hT_cov i hi)
      exact hG_comp (castF (spk i)) i hspk v hv
  obtain ⟨m', S', spk, hm'1, hp'_le, hS'card, hS'disj, hS'G⟩ := hpad_exists
  -- Enumerate each `S' r` via `orderIsoOfFin` to build `d : DecodedGipSets ℓ`.
  let idx : Fin (m' + 1) → Fin blk → Fin ℓ := fun r j => ((S' r).orderIsoOfFin (hS'card r) j).1
  have hidx_mem : ∀ r j, idx r j ∈ S' r := fun r j => ((S' r).orderIsoOfFin (hS'card r) j).2
  have hidx_inj : Function.Injective (fun pair : Fin (m' + 1) × Fin blk => idx pair.1 pair.2) := by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
    dsimp only at heq
    have hr : r₁ = r₂ := by
      by_contra hne
      have h1 := hidx_mem r₁ j₁
      have h2 := hidx_mem r₂ j₂
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hS'disj r₁ r₂ hne) h1 h2
    subst hr
    have hj : j₁ = j₂ := ((S' r₁).orderIsoOfFin (hS'card r₁)).injective (Subtype.ext heq)
    exact Prod.ext rfl hj
  let d : DecodedGipSets ℓ := ⟨m' + 1, by omega, by dsimp only [gipMaxParties]; omega, idx, hidx_inj⟩
  let yFixed := encodeGipY ℓ d
  -- Build the NOF embedding placing `X r j` onto `idx r j` and fixing `y = yFixed`.
  classical
  let embed : (Fin (m' + 1) → Fin blk → Bool) → (Fin (gipN ℓ) → Bool) := fun X w =>
    if hw : w.val < ℓ then
      let v : Fin ℓ := ⟨w.val, hw⟩
      if hv : ∃ pair : Fin (m' + 1) × Fin blk, idx pair.1 pair.2 = v then
        let pair := Classical.choose hv
        X pair.1 pair.2
      else false
    else
      yFixed ⟨w.val - ℓ, by have := w.isLt; dsimp only [gipN] at this; omega⟩
  have hembed_idx : ∀ X r j, gipSplitX (embed X) (idx r j) = X r j := by
    intro X r j
    dsimp only [gipSplitX, embed]
    rw [dite_eq_left_of_eq_true (eq_true (idx r j).isLt)]
    have hex : ∃ pair : Fin (m' + 1) × Fin blk, idx pair.1 pair.2 = idx r j := ⟨(r, j), rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hch := Classical.choose_spec hex
    have hpeq : Classical.choose hex = (r, j) := hidx_inj hch
    rw [hpeq]
  have hembed_y : ∀ X, gipSplitY (embed X) = yFixed := by
    intro X; funext u; dsimp only [gipSplitY, embed]
    have hnot : ¬ (ℓ + u.val < ℓ) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hmiss : ∀ i : Fin hC.size, i ∈ hC.inputReadingGates →
      ∀ X Y : Fin (m' + 1) → Fin blk → Bool, (∀ r, r ≠ spk i → X r = Y r) →
        ∀ w ∈ (hC.gates i).inputVars, embed X w = embed Y w := by
    intro i hi X Y hXY w hw
    dsimp only [embed]
    split_ifs with hlt hex
    · let pair := Classical.choose hex
      have hpeq : idx pair.1 pair.2 = ⟨w.val, hlt⟩ := Classical.choose_spec hex
      have hne : pair.1 ≠ spk i := by
        intro heq
        have hmemS : (⟨w.val, hlt⟩ : Fin ℓ) ∈ S' (spk i) := by
          rw [← hpeq, ← heq]; exact hidx_mem pair.1 pair.2
        have hGiv : G i ⟨w.val, hlt⟩ := hS'G i hi ⟨w.val, hlt⟩ hmemS
        dsimp only [G] at hGiv
        have hlift : liftX ⟨w.val, hlt⟩ = w := Fin.ext rfl
        rw [hlift] at hGiv
        exact hGiv hw
      exact congrFun (hXY pair.1 hne) pair.2
    · rfl
    · rfl
  obtain ⟨π, hπ_cost, hπ_eval⟩ := medFanInCircuit_to_nofProtocol hC embed spk hmiss
  have hπ_gip : ∀ X : Fin (m' + 1) → Fin blk → Bool, π.eval X = gip (m' + 1) blk X := by
    intro X
    rw [hπ_eval X, heval (embed X)]
    unfold gipHardFn
    rw [hembed_y X, decodeGipY_encodeGipY hℓ_pos hblk_pos d]
    dsimp only [d]
    congr 1
    funext r j
    exact hembed_idx X r j
  have hbns := gip_nof_cost_lower_bound hm'1 blk π hπ_gip
  rw [hπ_cost] at hbns
  have hlogn_r : ((Nat.log 2 n : Nat) : ℝ) ≤ ((L + 1 : Nat) : ℝ) := by exact_mod_cast hlogn_le
  have hstar_lt : (hC.starSize : ℝ) < ((L + 1 : Nat) : ℝ) ^ 2 := by
    have hsq : ((Nat.log 2 n : Nat) : ℝ) ^ 2 ≤ ((L + 1 : Nat) : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact theorem1_final_contradiction hL200 hℓ_pos h2L_le rfl hp'_le hbns hstar_lt

/-- **`Theorem 1` (Unconditional General Medium Fan-In Lower Bound, HR '15 §1 & §3.3, pp. 383 & 388):**
1. For every `0 < γ < 1 / 100`, there exists `ℓ₀ : Nat` such that for all `ℓ ≥ ℓ₀`, every
   `MedFanInCircuit (gipN ℓ)` of input fan-in `≤ ⌊(1 - γ) * gipN ℓ⌋` computing `gipHardFn ℓ` obeys
   `(γ / 50) * (Nat.log 2 (gipN ℓ))² ≤ C.starSize ≤ C.size`.
2. Globally for every `0 < γ < 1`, there exists `ℓ₀ : Nat` such that for all `ℓ ≥ ℓ₀`, every
   `MedFanInCircuit (gipN ℓ)` of input fan-in `≤ ⌊(1 - γ) * gipN ℓ⌋` computing `gipHardFn ℓ` obeys
   `(γ / 10000) * (Nat.log 2 (gipN ℓ))² ≤ C.starSize ≤ C.size` (`C_{(1 - γ) n}(f_{GIP}) = Ω(γ log² n)`). -/
theorem hr15_theorem1_gip_circuit_lb :
    (∀ {γ : ℝ}, 0 < γ → γ < 1 / 100 →
      ∃ ℓ₀ : Nat, ∀ {ℓ : Nat}, ℓ₀ ≤ ℓ →
        ∀ C : MedFanInCircuit (gipN ℓ),
          C.HasInputFanIn (Nat.floor ((1 - γ) * (gipN ℓ : ℝ))) →
          (∀ z : Fin (gipN ℓ) → Bool, C.eval z = gipHardFn ℓ z) →
          (γ / 50) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤ (C.starSize : ℝ) ∧
          (γ / 50) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤ (C.size : ℝ)) ∧
    (∀ {γ : ℝ}, 0 < γ → γ < 1 →
      ∃ ℓ₀ : Nat, ∀ {ℓ : Nat}, ℓ₀ ≤ ℓ →
        ∀ C : MedFanInCircuit (gipN ℓ),
          C.HasInputFanIn (Nat.floor ((1 - γ) * (gipN ℓ : ℝ))) →
          (∀ z : Fin (gipN ℓ) → Bool, C.eval z = gipHardFn ℓ z) →
          (γ / 10000) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤ (C.starSize : ℝ) ∧
          (γ / 10000) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤ (C.size : ℝ)) := by
  have hsmall : ∀ {γ : ℝ}, 0 < γ → γ < 1 / 100 →
      ∃ ℓ₀ : Nat, ∀ {ℓ : Nat}, ℓ₀ ≤ ℓ →
        ∀ C : MedFanInCircuit (gipN ℓ),
          C.HasInputFanIn (Nat.floor ((1 - γ) * (gipN ℓ : ℝ))) →
          (∀ z : Fin (gipN ℓ) → Bool, C.eval z = gipHardFn ℓ z) →
          (γ / 50) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤ (C.starSize : ℝ) ∧
          (γ / 50) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤ (C.size : ℝ) := by
    intro γ hγ0 hγ1
    -- Choose `L₀` large enough to satisfy all five explicit finite conditions in `hr15_theorem1_explicit`.
    let K1 : Nat := Nat.ceil ((4 / γ) ^ 10)
    let K2 : Nat := Nat.ceil (2 * (16 / γ) ^ 100)
    let K3 : Nat := Nat.ceil ((600 / γ) ^ 2)
    let L₀ : Nat := max 2000000 (max (K1 + 1) (max (K2 + 1) (K3 + 1)))
    refine ⟨2 ^ L₀, fun {ℓ} hℓ C hfan heval => ?_⟩
    set L := Nat.log 2 ℓ
    have hL_ge : L₀ ≤ L := by
      have := Nat.log_mono_right (b := 2) hℓ
      rwa [Nat.log_pow (by omega)] at this
    have hL200 : 200 ≤ L := by omega
    have h2L_le : 2 ^ L ≤ ℓ := Nat.pow_log_le_self 2 (by
      have : 1 ≤ 2 ^ L₀ := Nat.one_le_two_pow; omega)
    have hℓ_pos : 1 ≤ ℓ := by
      have : 1 ≤ 2 ^ L₀ := Nat.one_le_two_pow; omega
    have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
    have hpow21 := add_one_pow_21_le_two_pow L hL200
    -- Condition 1: `gipYLen ℓ ≤ (γ / 2) * ℓ`.
    have hylen : (gipYLen ℓ : ℝ) ≤ (γ / 2) * (ℓ : ℝ) := by
      have hblk_le : (gipBlkSize ℓ : ℝ) ≤ (ℓ : ℝ) ^ (9 / 10 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hyl_ub : (gipYLen ℓ : ℝ) ≤ 2 * ((L + 1 : Nat) : ℝ) ^ 2 * (ℓ : ℝ) ^ (9 / 10 : ℝ) := by
        dsimp only [gipYLen, gipWidth, gipMaxParties]
        push_cast
        have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (9 / 10 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast hℓ_pos) (by norm_num)
        have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have hmul1 : (L : ℝ) * (gipBlkSize ℓ : ℝ) * ((L : ℝ) + 1) ≤
            (L : ℝ) * (ℓ : ℝ) ^ (9 / 10 : ℝ) * ((L : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left hblk_le hL_nn
          exact mul_le_mul_of_nonneg_right this (by linarith)
        have hmul2 : ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) * (ℓ : ℝ) ^ (9 / 10 : ℝ) := by nlinarith
        nlinarith
      have h2Lp : 2 * ((L + 1 : Nat) : ℝ) ^ 2 ≤ (γ / 2) * (ℓ : ℝ) ^ (1 / 10 : ℝ) := by
        have h10 : ((4 / γ) * ((L + 1 : Nat) : ℝ) ^ 2) ^ (10 : Nat) ≤ (ℓ : ℝ) := by
          rw [mul_pow, ← pow_mul]
          have hK1 : (4 / γ) ^ (10 : Nat) ≤ ((L + 1 : Nat) : ℝ) := by
            have hceil := Nat.le_ceil ((4 / γ) ^ 10)
            have hle : (K1 : ℝ) ≤ ((L + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : K1 ≤ L + 1)
            exact le_trans hceil hle
          calc (4 / γ) ^ 10 * ((L + 1 : Nat) : ℝ) ^ (2 * 10)
              ≤ ((L + 1 : Nat) : ℝ) * ((L + 1 : Nat) : ℝ) ^ 20 :=
                mul_le_mul_of_nonneg_right hK1 (by positivity)
            _ = ((L + 1 : Nat) : ℝ) ^ 21 := by ring
            _ ≤ (2 : ℝ) ^ L := by exact_mod_cast hpow21
            _ ≤ (ℓ : ℝ) := by exact_mod_cast h2L_le
        have hroot : (4 / γ) * ((L + 1 : Nat) : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ (1 / 10 : ℝ) := by
          refine le_of_pow_le_pow_left₀ (by norm_num : (10 : Nat) ≠ 0)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
          have hrhs : ((ℓ : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : Nat) = (ℓ : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg ℓ)]; norm_num
          rw [hrhs]; exact h10
        have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : (0 : ℝ) ≤ γ / 2)
        have hsimp : γ / 2 * (4 / γ * ((L + 1 : Nat) : ℝ) ^ 2) = 2 * ((L + 1 : Nat) : ℝ) ^ 2 := by
          field_simp; ring
        linarith
      have hsplit : (ℓ : ℝ) = (ℓ : ℝ) ^ (1 / 10 : ℝ) * (ℓ : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hℓ_rpos]; norm_num
      calc (gipYLen ℓ : ℝ)
          ≤ 2 * ((L + 1 : Nat) : ℝ) ^ 2 * (ℓ : ℝ) ^ (9 / 10 : ℝ) := hyl_ub
        _ ≤ (γ / 2) * (ℓ : ℝ) ^ (1 / 10 : ℝ) * (ℓ : ℝ) ^ (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right h2Lp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (γ / 2) * (ℓ : ℝ) := by
            conv_rhs => rw [hsplit]
            ring
    -- Condition 2: `(16 / γ) ^ 100 ≤ ℓ / 2`.
    have hℓ_large : (16 / γ) ^ 100 ≤ (ℓ : ℝ) / 2 := by
      have h1 : 2 * (16 / γ) ^ 100 ≤ (K2 : ℝ) := Nat.le_ceil _
      have h2 : K2 ≤ 2 ^ L := le_trans (by omega : K2 ≤ L) (Nat.le_of_lt Nat.lt_two_pow_self)
      have h3 : (K2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans h2 h2L_le
      linarith
    -- Condition 3: Phase-2 bound `≤ L / 30`.
    have hphase2 : Nat.ceil ((8 / γ) * Real.log (L : ℝ)) + 1 ≤ L / 30 := by
      have hlog := log_le_two_mul_sqrt (by omega : 1 ≤ L)
      have hK3 : (600 / γ) ^ 2 ≤ (L : ℝ) := by
        have h1 := Nat.le_ceil ((600 / γ) ^ 2)
        have h2 : (K3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : K3 ≤ L)
        exact le_trans h1 h2
      have hsqrt_ge : 600 / γ ≤ Real.sqrt (L : ℝ) := by
        have h := Real.sqrt_le_sqrt hK3
        rwa [Real.sqrt_sq (by positivity)] at h
      have h8log : (8 / γ) * Real.log (L : ℝ) ≤ (L : ℝ) / 35 := by
        have h1 : (8 / γ) * Real.log (L : ℝ) ≤ (16 / γ) * Real.sqrt (L : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 8 / γ)
          have hrew : (8 / γ) * (2 * Real.sqrt (L : ℝ)) = (16 / γ) * Real.sqrt (L : ℝ) := by ring
          linarith
        have h2 : (16 / γ) * Real.sqrt (L : ℝ) ≤ (16 / 600 : ℝ) * (Real.sqrt (L : ℝ) ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg (L : ℝ))
          have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 16 / 600)
          have hsimp : (16 / 600 : ℝ) * (600 / γ * Real.sqrt (L : ℝ)) =
              (16 / γ) * Real.sqrt (L : ℝ) := by ring
          linarith
        rw [Real.sq_sqrt (Nat.cast_nonneg L)] at h2
        have hLpos : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        linarith
      have hc : Nat.ceil ((8 / γ) * Real.log (L : ℝ)) ≤ L / 35 + 1 := by
        refine Nat.ceil_le.mpr ?_
        have hlt_div : L < 35 * (L / 35 + 1) := by omega
        have hlt_r : (L : ℝ) < 35 * ((L / 35 + 1 : Nat) : ℝ) := by exact_mod_cast hlt_div
        linarith
      omega
    -- Condition 4: `L * gipBlkSize ℓ ≤ (γ / 4) * ℓ`.
    have hL_bud : (L : ℝ) * (gipBlkSize ℓ : ℝ) ≤ (γ / 4) * (ℓ : ℝ) := by
      have hblk_le : (gipBlkSize ℓ : ℝ) ≤ (ℓ : ℝ) ^ (9 / 10 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h10 : ((4 / γ) * (L : ℝ)) ^ (10 : Nat) ≤ (ℓ : ℝ) := by
        rw [mul_pow]
        have hK1 : (4 / γ) ^ (10 : Nat) ≤ ((L + 1 : Nat) : ℝ) := by
          have h1 := Nat.le_ceil ((4 / γ) ^ 10)
          have h2 : (K1 : ℝ) ≤ ((L + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : K1 ≤ L + 1)
          exact le_trans h1 h2
        have hL10 : (L : ℝ) ^ (10 : Nat) ≤ ((L + 1 : Nat) : ℝ) ^ (20 : Nat) := by
          have hnat : L ^ 10 ≤ (L + 1) ^ 20 := le_trans (Nat.pow_le_pow_left (by omega) 10)
            (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast hnat
        calc (4 / γ) ^ 10 * (L : ℝ) ^ 10
            ≤ ((L + 1 : Nat) : ℝ) * ((L + 1 : Nat) : ℝ) ^ 20 :=
              mul_le_mul hK1 hL10 (by positivity) (by positivity)
          _ = ((L + 1 : Nat) : ℝ) ^ 21 := by ring
          _ ≤ (2 : ℝ) ^ L := by exact_mod_cast hpow21
          _ ≤ (ℓ : ℝ) := by exact_mod_cast h2L_le
      have hroot : (4 / γ) * (L : ℝ) ≤ (ℓ : ℝ) ^ (1 / 10 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : (10 : Nat) ≠ 0)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
        have hrhs : ((ℓ : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : Nat) = (ℓ : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg ℓ)]; norm_num
        rw [hrhs]; exact h10
      have hL_le : (L : ℝ) ≤ (γ / 4) * (ℓ : ℝ) ^ (1 / 10 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : (0 : ℝ) ≤ γ / 4)
        have hsimp : γ / 4 * (4 / γ * (L : ℝ)) = (L : ℝ) := by field_simp
        linarith
      have hsplit : (ℓ : ℝ) = (ℓ : ℝ) ^ (1 / 10 : ℝ) * (ℓ : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hℓ_rpos]; norm_num
      calc (L : ℝ) * (gipBlkSize ℓ : ℝ)
          ≤ (L : ℝ) * (ℓ : ℝ) ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left hblk_le (Nat.cast_nonneg _)
        _ ≤ (γ / 4) * (ℓ : ℝ) ^ (1 / 10 : ℝ) * (ℓ : ℝ) ^ (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right hL_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (γ / 4) * (ℓ : ℝ) := by
            conv_rhs => rw [hsplit]
            ring
    exact hr15_theorem1_explicit hγ0 hγ1 (by omega : 1000 ≤ L) hylen hℓ_large hphase2 hL_bud C hfan heval
  refine ⟨hsmall, fun {γ} hγ0 hγ1 => ?_⟩
  let γ' : ℝ := min γ (1 / 200)
  have hγ'0 : 0 < γ' := lt_min hγ0 (by norm_num)
  have hγ'1 : γ' < 1 / 100 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ℓ₀, hℓ₀⟩ := hsmall hγ'0 hγ'1
  refine ⟨ℓ₀, fun {ℓ} hℓ C hfan heval => ?_⟩
  have hfan' : C.HasInputFanIn (Nat.floor ((1 - γ') * (gipN ℓ : ℝ))) := fun i => by
    refine le_trans (hfan i) (Nat.floor_mono ?_)
    have hle : γ' ≤ γ := min_le_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (gipN ℓ)]
  obtain ⟨hs, hsz⟩ := hℓ₀ hℓ C hfan' heval
  have hratio : γ / 10000 ≤ γ' / 50 := by
    dsimp only [γ']
    rcases le_total γ (1 / 200) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hsq_nn : 0 ≤ ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 := sq_nonneg _
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hratio hsq_nn) hs,
    le_trans (mul_le_mul_of_nonneg_right hratio hsq_nn) hsz⟩

end NOFAndTheorem1

end PNP.HR15MediumFanInNOFTheorem
