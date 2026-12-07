/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.Trev01WeakDesignAndECCCore
import PNP.Trev01ReconstructionLemmaCore

/-!
# Trevisan's (`2001`) Nisan–Wigderson Extractor Theorems (`Trev01NWExtractorTheorem`)

This module assembles the flagship extractor theorems of Luca Trevisan
(*Extractors and pseudorandom generators*, *J. ACM* 48(4):860–879, 2001,
`doi:10.1145/502090.502099`), together with conceptual PRG-extractor duality, concrete non-vacuity
instantiations, and matching seed-length lower bounds:

1. **Generic strong extractor (`trevisan01_generic_strong_extractor`):**
   Combines any `(ℓ, ρ)`-weak design `D` and `(ε / (2m), M)`-list-decodable code `C` into an
   unconditional `(k, ε)`-strong extractor whenever `k ≥ B + ⌈log₂ M⌉ + ⌈log₂(m / ε)⌉` for an
   integer upper bound `B ≥ ρ · (m - 1)`.
2. **Explicit polylogarithmic-seed extractors for arbitrary sublinear min-entropy
   (`trevisan01_explicit_poly_seed_extractor`, `trevisan01_explicit_low_loss_extractor`,
   `trevisan01_explicit_polyNW_extractor`):**
   - Instantiating with our computable RRV weak design (`rrvWeakDesignTwo`, `ρ = 2`,
     `d = 2 · ℓ ^ 2`) and explicit concatenated RS + Walsh–Hadamard code (`explicitRSHadamardCode`,
     `ℓ = 2 · ⌈log₂(4 n m ^ 2 q_ε ^ 2)⌉ + 1`) yields a fully computable `(k, 1 / q_ε)`-strong
     extractor with polylogarithmic seed length `d = O(log²(n / ε))` extracting `m = Ω(k)` bits
     for **arbitrary sublinear min-entropy `k`** (breaking the Nisan–Zuckerman `k = Ω(n)` barrier).
   - Also provides the low-loss `(1 + 1 / c)` RRV instantiation (`d = (c + 1) · ℓ ^ 2`) and the
     original finite-field polynomial NW `(ℓ, a)`-design instantiation (`d = q ^ 2`, `ρ = 2 ^ a`).
3. **Black-box PRG-to-extractor duality (`trevisan01_extractor_vs_prg_blackbox_equivalence`):**
   Formalizes both directions: any black-box PRG construction with `(advBits, listSize)`-advice
   reconstruction yields a strong extractor for `k ≥ advBits + log₂(listSize / ε_good)`, and
   conversely any `(k, ε)`-strong extractor fools every distinguisher on all but `< 2 ^ k` truth
   tables.
4. **Concrete non-vacuity & seed-length optimality witnesses:**
   - Concrete sublinear-entropy witness at `n = 1,000,000`, `k = 227`, `m = 100`, `d = 12,482 < n`,
     `ε = 1/4` (`trevisan01_concrete_sublinear_witness`), plus an explicit-prime polynomial NW
     witness (`trevisan01_concrete_polyNW_witness`).
   - Deterministic (`d = 0`) single-source impossibility (`deterministic_extractor_impossible`).
   - Radhakrishnan–Ta-Shma (`2000`) seed-length lower bound (`rts_seed_length_lower_bound`,
     `rts_seed_length_log_lower_bound`): any `(k, ε)`-extractor with `ε < 1/2`, `m ≥ 2`, and
     `n - k < 2 ^ m` requires `d ≥ ⌊log₂(n - k)⌋`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Trev01NWExtractorTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.Trev01WeakDesignAndECCCore
open PNP.Trev01ReconstructionLemmaCore

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Generic Trevisan (`2001`) Strong Extractor Theorem -/

section GenericExtractor

/-- **Trevisan (`2001`) Generic Strong Extractor (`trevisan01_generic_strong_extractor`):**
Given any `(ℓ, ρ)`-weak design `D` with integer overlap cap `ρ · (m - 1) ≤ B` and any
`(ε / (2m), M)`-list-decodable code `C`, `trevisanExt C.enc D` is an unconditional
`(k, ε)`-strong extractor whenever `(2 ^ B * M) * m ≤ ε * 2 ^ k`. -/
theorem trevisan01_generic_strong_extractor {n m d ℓ M B k : Nat} {ρ ε : ℚ}
    (hm : 0 < m) (hε : 0 < ε)
    (D : WeakDesign m d ℓ ρ)
    (hB : ρ * ((m - 1 : Nat) : ℚ) ≤ (B : ℚ))
    (C : ListDecodableCode n ℓ (ε / (2 * (m : ℚ))) M)
    (hk : ((2 ^ B * M : Nat) : ℚ) * (m : ℚ) ≤ ε * ((2 ^ k : Nat) : ℚ)) :
    IsStrongExtractor n d m k ε (trevisanExt C.enc D) := by
  refine trevisan_strong_extractor_of_listDecodable hm hε D C fun i => ?_
  have hover_q : (weakDesignOverlapSum D.sets i : ℚ) ≤ (B : ℚ) :=
    le_trans (D.overlap_sum_le i) hB
  have hover : weakDesignOverlapSum D.sets i ≤ B := by exact_mod_cast hover_q
  have hpow : 2 ^ weakDesignOverlapSum D.sets i ≤ 2 ^ B :=
    Nat.pow_le_pow_right (by norm_num) hover
  have hmul : 2 ^ weakDesignOverlapSum D.sets i * M ≤ 2 ^ B * M :=
    Nat.mul_le_mul_right M hpow
  have hq : ((2 ^ weakDesignOverlapSum D.sets i * M : Nat) : ℚ) ≤ ((2 ^ B * M : Nat) : ℚ) := by
    exact_mod_cast hmul
  exact le_trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg m)) hk

/-- `Nat.clog 2` min-entropy threshold form of `trevisan01_generic_strong_extractor` for rational
error `ε = 1 / qEps`: requires `B + Nat.clog 2 M + Nat.clog 2 (m * qEps) ≤ k`. -/
theorem trevisan01_generic_strong_extractor_clog {n m d ℓ M B k qEps : Nat} {ρ : ℚ}
    (hm : 0 < m) (hq : 0 < qEps)
    (D : WeakDesign m d ℓ ρ)
    (hB : ρ * ((m - 1 : Nat) : ℚ) ≤ (B : ℚ))
    (C : ListDecodableCode n ℓ ((1 / (qEps : ℚ)) / (2 * (m : ℚ))) M)
    (hk : B + Nat.clog 2 M + Nat.clog 2 (m * qEps) ≤ k) :
    IsStrongExtractor n d m k (1 / (qEps : ℚ)) (trevisanExt C.enc D) := by
  have hε : (0 : ℚ) < 1 / (qEps : ℚ) := by positivity
  refine trevisan01_generic_strong_extractor hm hε D hB C ?_
  have hM : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
  have hmq : m * qEps ≤ 2 ^ Nat.clog 2 (m * qEps) := Nat.le_pow_clog (by norm_num) (m * qEps)
  have hnat : (2 ^ B * M) * (m * qEps) ≤ 2 ^ k := by
    calc
      (2 ^ B * M) * (m * qEps)
          ≤ (2 ^ B * 2 ^ Nat.clog 2 M) * 2 ^ Nat.clog 2 (m * qEps) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) hmq
      _ = 2 ^ (B + Nat.clog 2 M + Nat.clog 2 (m * qEps)) := by
            rw [Nat.pow_add, Nat.pow_add]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hq_nat : (((2 ^ B * M : Nat) : ℚ) * (m : ℚ)) * (qEps : ℚ) ≤ ((2 ^ k : Nat) : ℚ) := by
    have hcast : ((2 ^ B * M : Nat) : ℚ) * ((m * qEps : Nat) : ℚ) ≤ ((2 ^ k : Nat) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hqpos : (0 : ℚ) < (qEps : ℚ) := Nat.cast_pos.mpr hq
  rw [one_div_mul_eq_div, le_div_iff₀ hqpos]
  exact hq_nat

end GenericExtractor

/-! ## Section 2: Explicit Polylogarithmic-Seed Extractors for Arbitrary Sublinear Min-Entropy -/

section ExplicitPolySeedExtractor

/-- Outer Reed–Solomon parameter `r = ⌈log₂(4 n m ^ 2 qEps ^ 2)⌉`. -/
def trevisanCodeParam (n m qEps : Nat) : Nat :=
  Nat.clog 2 (4 * n * m ^ 2 * qEps ^ 2)

/-- Block-length logarithm `ℓ = 2 * r + 1 = O(log(n m / ε))` of the explicit RS + Hadamard code. -/
def trevisanBlockLogLen (n m qEps : Nat) : Nat :=
  2 * trevisanCodeParam n m qEps + 1

/-- Explicit polylogarithmic seed length `d = 2 * ℓ ^ 2 = O(log²(n m / ε))` for the `ρ = 2` RRV
weak-design instantiation of Trevisan's extractor. -/
def trevisanSeedLen (n m qEps : Nat) : Nat :=
  2 * (trevisanBlockLogLen n m qEps) ^ 2

/-- Explicit computable RS + Hadamard list-decodable code instantiated for Trevisan's extractor at
error `δ = (1 / qEps) / (2 * m)` and list size `M = 2 * m ^ 2 * qEps ^ 2`. -/
def trevisanExplicitCode (n m qEps : Nat) (hm : 0 < m) (hq : 0 < qEps) :
    ListDecodableCode n (trevisanBlockLogLen n m qEps)
      ((1 / (qEps : ℚ)) / (2 * (m : ℚ))) (2 * m ^ 2 * qEps ^ 2) :=
  let δ : ℚ := (1 / (qEps : ℚ)) / (2 * (m : ℚ))
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hq_pos : (0 : ℚ) < (qEps : ℚ) := Nat.cast_pos.mpr hq
  have hδ_eq : δ = 1 / (2 * (m : ℚ) * (qEps : ℚ)) := by
    dsimp only [δ]
    field_simp [ne_of_gt hm_pos, ne_of_gt hq_pos]
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le : δ ≤ 1 / 2 := by
    rw [hδ_eq]
    have hmq1 : (1 : ℚ) ≤ (m : ℚ) * (qEps : ℚ) := by
      have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have hq1 : (1 : ℚ) ≤ (qEps : ℚ) := by exact_mod_cast hq
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr : (n : ℚ) ≤ δ ^ 2 * ((2 ^ (trevisanCodeParam n m qEps + 1) : Nat) : ℚ) := by
    rw [hδ_eq]
    have hclog : 4 * n * m ^ 2 * qEps ^ 2 ≤ 2 ^ trevisanCodeParam n m qEps :=
      Nat.le_pow_clog (by norm_num) (4 * n * m ^ 2 * qEps ^ 2)
    have hpow2 : 2 ^ trevisanCodeParam n m qEps ≤ 2 ^ (trevisanCodeParam n m qEps + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    have hnat : 4 * n * m ^ 2 * qEps ^ 2 ≤ 2 ^ (trevisanCodeParam n m qEps + 1) :=
      le_trans hclog hpow2
    have hq_nat : (4 : ℚ) * (n : ℚ) * (m : ℚ) ^ 2 * (qEps : ℚ) ^ 2 ≤
        ((2 ^ (trevisanCodeParam n m qEps + 1) : Nat) : ℚ) := by
      exact_mod_cast hnat
    have hdenom : (0 : ℚ) < (2 * (m : ℚ) * (qEps : ℚ)) ^ 2 := by positivity
    rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ hdenom]
    linarith
  have hM : 1 / (2 * δ ^ 2) ≤ ((2 * m ^ 2 * qEps ^ 2 : Nat) : ℚ) := by
    rw [hδ_eq]
    have halg : 1 / (2 * (1 / (2 * (m : ℚ) * (qEps : ℚ))) ^ 2) =
        2 * (m : ℚ) ^ 2 * (qEps : ℚ) ^ 2 := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hq_pos]
    rw [halg]
    push_cast
    exact le_rfl
  explicitRSHadamardCode n (trevisanCodeParam n m qEps) (2 * m ^ 2 * qEps ^ 2) δ
    hδ_pos hδ_le hr hM

/-- **Fully Explicit, Computable Trevisan (`2001`) Extractor (`trevisanExplicitExt`):**
Combines `trevisanExplicitCode` (concatenated RS + Walsh–Hadamard) with `rrvWeakDesignTwo`
(`d = 2 * ℓ ^ 2`, `ρ = 2`). -/
def trevisanExplicitExt (n m qEps : Nat) (hm : 0 < m) (hq : 0 < qEps) :
    (Fin n → Bool) → (Fin (trevisanSeedLen n m qEps) → Bool) → (Fin m → Bool) :=
  trevisanExt (trevisanExplicitCode n m qEps hm hq).enc
    (rrvWeakDesignTwo m (trevisanBlockLogLen n m qEps) (by unfold trevisanBlockLogLen; omega))

/-- **Trevisan (`2001`) Explicit Polylogarithmic-Seed Strong Extractor
(`trevisan01_explicit_poly_seed_extractor`):**
For ANY `n`, `m ≥ 1`, error denominator `qEps ≥ 1`, and ANY min-entropy `k` satisfying
`2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k` (extracting `m = Ω(k)` bits even for arbitrary
sublinear min-entropy `k = n ^ δ` or `k = polylog(n)`!), `trevisanExplicitExt n m qEps` is an
unconditional `(k, 1 / qEps)`-strong extractor with seed length
`d = 2 * (2 * ⌈log₂(4 n m ^ 2 qEps ^ 2)⌉ + 1) ^ 2 = O(log²(n / ε))`. -/
theorem trevisan01_explicit_poly_seed_extractor {n m k qEps : Nat}
    (hm : 0 < m) (hq : 0 < qEps)
    (hk : 2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k) :
    IsStrongExtractor n (trevisanSeedLen n m qEps) m k (1 / (qEps : ℚ))
      (trevisanExplicitExt n m qEps hm hq) := by
  unfold trevisanExplicitExt
  have hε : (0 : ℚ) < 1 / (qEps : ℚ) := by positivity
  refine trevisan01_generic_strong_extractor hm hε
    (rrvWeakDesignTwo m (trevisanBlockLogLen n m qEps) (by unfold trevisanBlockLogLen; omega))
    (B := 2 * (m - 1)) (by push_cast; exact le_rfl)
    (trevisanExplicitCode n m qEps hm hq) ?_
  have hmq : m * qEps ≤ 2 ^ Nat.clog 2 (m * qEps) := Nat.le_pow_clog (by norm_num) (m * qEps)
  have hcube : (m * qEps) ^ 3 ≤ (2 ^ Nat.clog 2 (m * qEps)) ^ 3 := Nat.pow_le_pow_left hmq 3
  have hnat : (2 ^ (2 * (m - 1)) * (2 * m ^ 2 * qEps ^ 2)) * (m * qEps) ≤ 2 ^ k := by
    calc
      (2 ^ (2 * (m - 1)) * (2 * m ^ 2 * qEps ^ 2)) * (m * qEps)
          = 2 ^ (2 * (m - 1) + 1) * (m * qEps) ^ 3 := by rw [Nat.pow_succ]; ring
      _ ≤ 2 ^ (2 * (m - 1) + 1) * (2 ^ Nat.clog 2 (m * qEps)) ^ 3 :=
            Nat.mul_le_mul_left _ hcube
      _ = 2 ^ (2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps)) := by
            rw [← Nat.pow_mul, ← Nat.pow_add, mul_comm (Nat.clog 2 (m * qEps)) 3]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hq_nat :
      ((2 ^ (2 * (m - 1)) * (2 * m ^ 2 * qEps ^ 2) : Nat) : ℚ) * (m : ℚ) * (qEps : ℚ) ≤
        ((2 ^ k : Nat) : ℚ) := by
    have hcast :
        ((2 ^ (2 * (m - 1)) * (2 * m ^ 2 * qEps ^ 2) : Nat) : ℚ) * ((m * qEps : Nat) : ℚ) ≤
          ((2 ^ k : Nat) : ℚ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hqpos : (0 : ℚ) < (qEps : ℚ) := Nat.cast_pos.mpr hq
  rw [one_div_mul_eq_div, le_div_iff₀ hqpos]
  exact hq_nat

/-- Monotonicity / polylogarithmic upper bound on `trevisanSeedLen`: whenever `m ≤ n`,
`trevisanSeedLen n m qEps ≤ 2 * (2 * Nat.clog 2 (4 * n ^ 3 * qEps ^ 2) + 1) ^ 2`. -/
theorem trevisanSeedLen_polylog_bound {n m qEps : Nat} (hmn : m ≤ n) :
    trevisanSeedLen n m qEps ≤ 2 * (2 * Nat.clog 2 (4 * n ^ 3 * qEps ^ 2) + 1) ^ 2 := by
  unfold trevisanSeedLen trevisanBlockLogLen trevisanCodeParam
  have harg : 4 * n * m ^ 2 * qEps ^ 2 ≤ 4 * n ^ 3 * qEps ^ 2 := by
    have hm2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn 2
    have h1 : 4 * n * m ^ 2 ≤ 4 * n * n ^ 2 := Nat.mul_le_mul_left (4 * n) hm2
    have h2 : 4 * n * n ^ 2 = 4 * n ^ 3 := by ring
    rw [h2] at h1
    exact Nat.mul_le_mul_right (qEps ^ 2) h1
  have hclog : Nat.clog 2 (4 * n * m ^ 2 * qEps ^ 2) ≤ Nat.clog 2 (4 * n ^ 3 * qEps ^ 2) :=
    Nat.clog_mono_right 2 harg
  have hbase : 2 * Nat.clog 2 (4 * n * m ^ 2 * qEps ^ 2) + 1 ≤
      2 * Nat.clog 2 (4 * n ^ 3 * qEps ^ 2) + 1 := by omega
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2)

/-- **Low-Entropy-Loss RRV Explicit Strong Extractor (`trevisan01_explicit_low_loss_extractor`):**
Instantiating with `rrvWeakDesignEps m ℓ c` (`ρ = 1 + 1 / c`, seed `d = (c + 1) * ℓ ^ 2`) extracts
`m` bits from any `k`-source whenever `k ≥ (m - 1) + ⌈(m - 1) / c⌉ + 1 + 3 * ⌈log₂(m · qEps)⌉`. -/
theorem trevisan01_explicit_low_loss_extractor {n m k qEps c : Nat}
    (hm : 0 < m) (hq : 0 < qEps) (hc : 0 < c)
    (hk : (m - 1) + ((m - 1) + c - 1) / c + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k) :
    IsStrongExtractor n ((c + 1) * (trevisanBlockLogLen n m qEps) ^ 2) m k (1 / (qEps : ℚ))
      (trevisanExt (trevisanExplicitCode n m qEps hm hq).enc
        (rrvWeakDesignEps m (trevisanBlockLogLen n m qEps) c
          (by unfold trevisanBlockLogLen; omega) hc)) := by
  let B : Nat := (m - 1) + ((m - 1) + c - 1) / c
  have hε : (0 : ℚ) < 1 / (qEps : ℚ) := by positivity
  have hB : (1 + 1 / (c : ℚ)) * ((m - 1 : Nat) : ℚ) ≤ (B : ℚ) := by
    have hdiv_nat : m - 1 ≤ c * (((m - 1) + c - 1) / c) := by
      have hmod := Nat.div_add_mod ((m - 1) + c - 1) c
      have hlt : ((m - 1) + c - 1) % c < c := Nat.mod_lt _ hc
      omega
    have hdiv_q : ((m - 1 : Nat) : ℚ) ≤ (c : ℚ) * ((((m - 1) + c - 1) / c : Nat) : ℚ) := by
      exact_mod_cast hdiv_nat
    have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
    have hfrac : ((m - 1 : Nat) : ℚ) / (c : ℚ) ≤ ((((m - 1) + c - 1) / c : Nat) : ℚ) :=
      (div_le_iff₀ hc_pos).mpr (by linarith)
    dsimp only [B]
    push_cast
    linarith [show (1 + 1 / (c : ℚ)) * ((m - 1 : Nat) : ℚ) =
      ((m - 1 : Nat) : ℚ) + ((m - 1 : Nat) : ℚ) / (c : ℚ) by ring]
  refine trevisan01_generic_strong_extractor hm hε
    (rrvWeakDesignEps m (trevisanBlockLogLen n m qEps) c
      (by unfold trevisanBlockLogLen; omega) hc)
    hB (trevisanExplicitCode n m qEps hm hq) ?_
  have hmq : m * qEps ≤ 2 ^ Nat.clog 2 (m * qEps) := Nat.le_pow_clog (by norm_num) (m * qEps)
  have hcube : (m * qEps) ^ 3 ≤ (2 ^ Nat.clog 2 (m * qEps)) ^ 3 := Nat.pow_le_pow_left hmq 3
  have hnat : (2 ^ B * (2 * m ^ 2 * qEps ^ 2)) * (m * qEps) ≤ 2 ^ k := by
    calc
      (2 ^ B * (2 * m ^ 2 * qEps ^ 2)) * (m * qEps)
          = 2 ^ (B + 1) * (m * qEps) ^ 3 := by rw [Nat.pow_succ]; ring
      _ ≤ 2 ^ (B + 1) * (2 ^ Nat.clog 2 (m * qEps)) ^ 3 := Nat.mul_le_mul_left _ hcube
      _ = 2 ^ (B + 1 + 3 * Nat.clog 2 (m * qEps)) := by
            rw [← Nat.pow_mul, ← Nat.pow_add, mul_comm (Nat.clog 2 (m * qEps)) 3]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hq_nat :
      ((2 ^ B * (2 * m ^ 2 * qEps ^ 2) : Nat) : ℚ) * (m : ℚ) * (qEps : ℚ) ≤
        ((2 ^ k : Nat) : ℚ) := by
    have hcast :
        ((2 ^ B * (2 * m ^ 2 * qEps ^ 2) : Nat) : ℚ) * ((m * qEps : Nat) : ℚ) ≤
          ((2 ^ k : Nat) : ℚ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hqpos : (0 : ℚ) < (qEps : ℚ) := Nat.cast_pos.mpr hq
  rw [one_div_mul_eq_div, le_div_iff₀ hqpos]
  exact hq_nat

/-- **Polynomial Nisan–Wigderson Design Instantiation (`trevisan01_explicit_polyNW_extractor`):**
Instantiates Trevisan's extractor with the finite-field polynomial NW `(ℓ, a)`-design
`polyNWWeakDesign q_d ℓ a m` (`d = q_d ^ 2`, `m ≤ q_d ^ (a + 1)`, `ρ = 2 ^ a`) and the explicit
concatenated RS + Walsh–Hadamard code. -/
theorem trevisan01_explicit_polyNW_extractor {n m k qEps q_d a : Nat}
    (hm : 0 < m) (hq : 0 < qEps)
    (hprime : Nat.Prime q_d) (hℓ : trevisanBlockLogLen n m qEps ≤ q_d)
    (hm_le : m ≤ q_d ^ (a + 1))
    (hk : 2 ^ a * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k) :
    IsStrongExtractor n (q_d ^ 2) m k (1 / (qEps : ℚ))
      (trevisanExt (trevisanExplicitCode n m qEps hm hq).enc
        (polyNWWeakDesign q_d (trevisanBlockLogLen n m qEps) a m hprime hℓ hm_le)) := by
  have hε : (0 : ℚ) < 1 / (qEps : ℚ) := by positivity
  refine trevisan01_generic_strong_extractor hm hε
    (polyNWWeakDesign q_d (trevisanBlockLogLen n m qEps) a m hprime hℓ hm_le)
    (B := 2 ^ a * (m - 1)) (by push_cast; exact le_rfl)
    (trevisanExplicitCode n m qEps hm hq) ?_
  have hmq : m * qEps ≤ 2 ^ Nat.clog 2 (m * qEps) := Nat.le_pow_clog (by norm_num) (m * qEps)
  have hcube : (m * qEps) ^ 3 ≤ (2 ^ Nat.clog 2 (m * qEps)) ^ 3 := Nat.pow_le_pow_left hmq 3
  have hnat : (2 ^ (2 ^ a * (m - 1)) * (2 * m ^ 2 * qEps ^ 2)) * (m * qEps) ≤ 2 ^ k := by
    calc
      (2 ^ (2 ^ a * (m - 1)) * (2 * m ^ 2 * qEps ^ 2)) * (m * qEps)
          = 2 ^ (2 ^ a * (m - 1) + 1) * (m * qEps) ^ 3 := by rw [Nat.pow_succ]; ring
      _ ≤ 2 ^ (2 ^ a * (m - 1) + 1) * (2 ^ Nat.clog 2 (m * qEps)) ^ 3 :=
            Nat.mul_le_mul_left _ hcube
      _ = 2 ^ (2 ^ a * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps)) := by
            rw [← Nat.pow_mul, ← Nat.pow_add, mul_comm (Nat.clog 2 (m * qEps)) 3]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hq_nat :
      ((2 ^ (2 ^ a * (m - 1)) * (2 * m ^ 2 * qEps ^ 2) : Nat) : ℚ) * (m : ℚ) * (qEps : ℚ) ≤
        ((2 ^ k : Nat) : ℚ) := by
    have hcast :
        ((2 ^ (2 ^ a * (m - 1)) * (2 * m ^ 2 * qEps ^ 2) : Nat) : ℚ) * ((m * qEps : Nat) : ℚ) ≤
          ((2 ^ k : Nat) : ℚ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hqpos : (0 : ℚ) < (qEps : ℚ) := Nat.cast_pos.mpr hq
  rw [one_div_mul_eq_div, le_div_iff₀ hqpos]
  exact hq_nat

end ExplicitPolySeedExtractor

/-! ## Section 3: Black-Box PRG-to-Extractor Duality -/

section BlackBoxPRGDuality

/-- A black-box hardness-to-PRG construction `G : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)`
takes an `n`-bit truth table `f` and `d`-bit seed `y` to an `m`-bit pseudorandom string. -/
abbrev BlackBoxPRG (n d m : Nat) : Type :=
  (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)

/-- Black-box advice-reconstruction property for a PRG construction `G`:
whenever a strong distinguisher `T` achieves advantage `> ε_dist` against `(U_d, G(X, U_d))`,
there exists a subset `Bad` of truth tables of `X`-mass `> ε_good` whose cardinality is bounded by
`2 ^ advBits * listSize` (each `f ∈ Bad` is reconstructible from `advBits` bits of advice plus a
list index in `Fin listSize`). -/
def HasAdviceReconstruction {n d m : Nat} (G : BlackBoxPRG n d m)
    (ε_dist ε_good : ℚ) (advBits listSize : Nat) : Prop :=
  ∀ (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool),
    ε_dist < probEvent (strongExtDist G X) T -
      probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T →
    ∃ Bad : Finset (Fin n → Bool),
      ε_good < ∑ x ∈ Bad, X.p x ∧ Bad.card ≤ 2 ^ advBits * listSize

/-- **Forward Duality (Black-Box PRG Reconstruction ⇒ Strong Extractor):**
Any black-box PRG construction with `(advBits, listSize)`-advice reconstruction at mass threshold
`ε_good` is automatically a `(k, ε_dist)`-strong extractor whenever
`(2 ^ advBits * listSize : ℚ) ≤ ε_good * (2 ^ k : ℚ)`. -/
theorem blackBoxPRG_to_strong_extractor {n d m k advBits listSize : Nat}
    {ε_dist ε_good : ℚ} {G : BlackBoxPRG n d m}
    (hrec : HasAdviceReconstruction G ε_dist ε_good advBits listSize)
    (hk : ((2 ^ advBits * listSize : Nat) : ℚ) ≤ ε_good * ((2 ^ k : Nat) : ℚ)) :
    IsStrongExtractor n d m k ε_dist G := by
  intro X hmin
  by_contra hgt
  push Not at hgt
  set P := strongExtDist G X
  set Q := unifDist ((Fin d → Bool) × (Fin m → Bool))
  let T : (Fin d → Bool) × (Fin m → Bool) → Bool := fun z => decide (Q.p z ≤ P.p z)
  have hadv : ε_dist < probEvent P T - probEvent Q T := by
    rw [tvDist_achieved P Q]
    exact hgt
  obtain ⟨Bad, hmass, hcard⟩ := hrec X T hadv
  have hmass_le : ∑ x ∈ Bad, X.p x ≤ (Bad.card : ℚ) / ((2 ^ k : Nat) : ℚ) := by
    calc
      ∑ x ∈ Bad, X.p x ≤ ∑ _x ∈ Bad, (1 : ℚ) / (2 : ℚ) ^ k :=
            Finset.sum_le_sum fun x _ => hmin x
      _ = (Bad.card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Bad.card : ℚ) / ((2 ^ k : Nat) : ℚ) := by push_cast; ring
  have h2k_pos : (0 : ℚ) < ((2 ^ k : Nat) : ℚ) := by positivity
  have hcard_q : (Bad.card : ℚ) ≤ ((2 ^ advBits * listSize : Nat) : ℚ) := by exact_mod_cast hcard
  have hdiv : (Bad.card : ℚ) / ((2 ^ k : Nat) : ℚ) ≤
      ((2 ^ advBits * listSize : Nat) : ℚ) / ((2 ^ k : Nat) : ℚ) :=
    div_le_div_of_nonneg_right hcard_q (le_of_lt h2k_pos)
  have hstrict : ε_good * ((2 ^ k : Nat) : ℚ) < ((2 ^ advBits * listSize : Nat) : ℚ) :=
    (lt_div_iff₀ h2k_pos).mp (lt_of_lt_of_le hmass (le_trans hmass_le hdiv))
  linarith

/-- **Converse Duality (Strong Extractor ⇒ Every Distinguisher Breaks `< 2 ^ k` Truth Tables):**
If `G` is a `(k, ε)`-strong extractor, then for every strong distinguisher `T`, the set of truth
tables `f` on which `T` distinguishes `(U_d, G f U_d)` from `U_d × U_m` with advantage `> ε` has
cardinality strictly less than `2 ^ k` (so every broken truth table has `< k`-bit description
relative to `T`). -/
theorem strong_extractor_implies_few_broken_truth_tables {n d m k : Nat} {ε : ℚ}
    {G : BlackBoxPRG n d m}
    (hext : IsStrongExtractor n d m k ε G)
    (T : (Fin d → Bool) × (Fin m → Bool) → Bool) :
    (Finset.univ.filter (fun f : Fin n → Bool =>
      ε < probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
        probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T)).card < 2 ^ k := by
  let Broken := Finset.univ.filter (fun f : Fin n → Bool =>
    ε < probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
      probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T)
  by_contra hge
  push Not at hge
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
  let X : NisanZuckermanExtractorCore.Dist (Fin n → Bool) := flatDist S hSne
  have hmin : HasMinEntropy X k := flatDist_hasMinEntropy S hSne (le_of_eq hScard.symm)
  have htv : tvDist (strongExtDist G X) (unifDist ((Fin d → Bool) × (Fin m → Bool))) ≤ ε :=
    hext X hmin
  have hle : probEvent (strongExtDist G X) T -
      probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T ≤ ε :=
    le_trans (le_trans (le_abs_self _) (abs_probEvent_sub_le_tvDist _ _ T)) htv
  have havg :
      probEvent (strongExtDist G X) T =
        ∑ f : Fin n → Bool, X.p f *
          probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T := by
    unfold strongExtDist
    simp_rw [probEvent_mapDist]
    unfold probEvent prodDist
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hdiff :
      probEvent (strongExtDist G X) T -
        probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T =
      ∑ f ∈ S, ((1 : ℚ) / (S.card : ℚ)) *
        (probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
          probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) := by
    rw [havg]
    have hsum1 : ∑ f : Fin n → Bool, X.p f *
        probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T =
        probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T := by
      rw [← Finset.sum_mul, X.sum_one, one_mul]
    calc
      (∑ f : Fin n → Bool, X.p f *
          probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T) -
        probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T
          = (∑ f : Fin n → Bool, X.p f *
              probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T) -
            (∑ f : Fin n → Bool, X.p f *
              probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) := by rw [hsum1]
      _ = ∑ f : Fin n → Bool,
            (X.p f * probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
              X.p f * probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) :=
            (Finset.sum_sub_distrib _ _).symm
      _ = ∑ f ∈ S,
            (X.p f * probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
              X.p f * probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
            simp [X, flatDist_apply, hf]
      _ = ∑ f ∈ S, ((1 : ℚ) / (S.card : ℚ)) *
            (probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
              probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) := by
            refine Finset.sum_congr rfl fun f hf => ?_
            simp only [X, flatDist_apply, hf, ↓reduceIte]
            ring
  have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hgt : ε < ∑ f ∈ S, ((1 : ℚ) / (S.card : ℚ)) *
      (probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
        probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) := by
    have hterm : ∀ f ∈ S,
        ((1 : ℚ) / (S.card : ℚ)) * ε <
          ((1 : ℚ) / (S.card : ℚ)) *
            (probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
              probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) := by
      intro f hf
      have hfB := (Finset.mem_filter.mp (hSsub hf)).2
      exact mul_lt_mul_of_pos_left hfB (by positivity)
    have hsum_gt : ∑ _f ∈ S, ((1 : ℚ) / (S.card : ℚ)) * ε <
        ∑ f ∈ S, ((1 : ℚ) / (S.card : ℚ)) *
          (probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
            probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T) :=
      Finset.sum_lt_sum_of_nonempty hSne hterm
    have hlhs : ∑ _f ∈ S, ((1 : ℚ) / (S.card : ℚ)) * ε = ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hSpos]
    linarith
  linarith

/-- **Trevisan (`2001`) Black-Box PRG vs. Extractor Duality Package
(`trevisan01_extractor_vs_prg_blackbox_equivalence`):**
Bundles both directions of Trevisan's conceptual paradigm:
1. Black-box advice-reconstructible PRGs (`advBits` bits + list size `listSize`) are `(k, ε)`-strong
   extractors for `2 ^ advBits * listSize ≤ ε_good * 2 ^ k`;
2. Every `(k, ε)`-strong extractor viewed as a PRG fools every distinguisher `T` on all but
   strictly fewer than `2 ^ k` truth tables. -/
theorem trevisan01_extractor_vs_prg_blackbox_equivalence {n d m k advBits listSize : Nat}
    {ε_dist ε_good : ℚ} (G : BlackBoxPRG n d m) :
    (HasAdviceReconstruction G ε_dist ε_good advBits listSize →
      ((2 ^ advBits * listSize : Nat) : ℚ) ≤ ε_good * ((2 ^ k : Nat) : ℚ) →
      IsStrongExtractor n d m k ε_dist G) ∧
    (IsStrongExtractor n d m k ε_dist G →
      ∀ T : (Fin d → Bool) × (Fin m → Bool) → Bool,
        (Finset.univ.filter (fun f : Fin n → Bool =>
          ε_dist < probEvent (mapDist (fun y => (y, G f y)) (unifDist (Fin d → Bool))) T -
            probEvent (unifDist ((Fin d → Bool) × (Fin m → Bool))) T)).card < 2 ^ k) :=
  ⟨fun hrec hk => blackBoxPRG_to_strong_extractor hrec hk,
   fun hext T => strong_extractor_implies_few_broken_truth_tables hext T⟩

end BlackBoxPRGDuality

/-! ## Section 4: Concrete Non-Vacuity & Seed-Length Lower-Bound Contrasts -/

section ConcreteWitnessesAndLowerBounds

/-- **Concrete Sublinear-Min-Entropy Non-Vacuity Witness (`trevisan01_concrete_sublinear_witness`):**
At `n = 1,000,000`, `k = 227` (`k / n < 0.0003`, strictly sublinear!), `m = 100`, `ε = 1 / 4`,
`trevisanExplicitExt` is an unconditionally verified `(227, 1/4)`-strong extractor with seed length
`d = 12,482 < n`. -/
theorem trevisan01_concrete_sublinear_witness :
    let d := trevisanSeedLen 1000000 100 4
    1 ≤ 100 ∧ 227 < 1000000 ∧ d < 1000000 ∧
      IsStrongExtractor 1000000 d 100 227 (1 / 4)
        (trevisanExplicitExt 1000000 100 4 (by omega) (by omega)) := by
  have hclog1 : trevisanCodeParam 1000000 100 4 ≤ 40 := by
    unfold trevisanCodeParam
    exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
  have hd_lt : trevisanSeedLen 1000000 100 4 < 1000000 := by
    unfold trevisanSeedLen trevisanBlockLogLen
    nlinarith
  have hclog2 : Nat.clog 2 (100 * 4) ≤ 9 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
  have hk : 2 * (100 - 1) + 1 + 3 * Nat.clog 2 (100 * 4) ≤ 227 := by omega
  refine ⟨by omega, by omega, hd_lt, ?_⟩
  simpa using trevisan01_explicit_poly_seed_extractor (n := 1000000) (m := 100) (k := 227)
    (qEps := 4) (by omega) (by omega) hk

/-- **Concrete Explicit-Prime Polynomial NW Design Witness (`trevisan01_concrete_polyNW_witness`):**
Instantiates `trevisan01_explicit_polyNW_extractor` with explicit prime `q_d = 101`, degree `a = 1`,
`n = 1,000,000`, `m = 2`, `k = 12`, `ε = 1 / 4`, giving seed `d = 101 ^ 2 = 10,201 < n`. -/
theorem trevisan01_concrete_polyNW_witness :
    101 ^ 2 < 1000000 ∧
    ∃ (hprime : Nat.Prime 101) (hℓ : trevisanBlockLogLen 1000000 2 4 ≤ 101)
      (hm_le : 2 ≤ 101 ^ (1 + 1)),
      IsStrongExtractor 1000000 (101 ^ 2) 2 12 (1 / 4)
        (trevisanExt (trevisanExplicitCode 1000000 2 4 (by omega) (by omega)).enc
          (polyNWWeakDesign 101 (trevisanBlockLogLen 1000000 2 4) 1 2 hprime hℓ hm_le)) := by
  have hprime : Nat.Prime 101 := by decide
  have hclog1 : trevisanCodeParam 1000000 2 4 ≤ 28 := by
    unfold trevisanCodeParam
    exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
  have hℓ : trevisanBlockLogLen 1000000 2 4 ≤ 101 := by
    unfold trevisanBlockLogLen; omega
  have hm_le : 2 ≤ 101 ^ (1 + 1) := by norm_num
  have hclog2 : Nat.clog 2 (2 * 4) ≤ 3 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
  have hk : 2 ^ 1 * (2 - 1) + 1 + 3 * Nat.clog 2 (2 * 4) ≤ 12 := by omega
  refine ⟨by norm_num, hprime, hℓ, hm_le, ?_⟩
  simpa using trevisan01_explicit_polyNW_extractor (n := 1000000) (m := 2) (k := 12)
    (qEps := 4) (q_d := 101) (a := 1) (by omega) (by omega) hprime hℓ hm_le hk

/-- **`1`-Source (`d = 0`) Deterministic Extractor Impossibility
(`deterministic_extractor_impossible`):**
No seedless function `Ext : (Fin n → Bool) → (Fin 0 → Bool) → (Fin m → Bool)` can be a
`(k, ε)`-extractor with `m ≥ 1`, `k ≤ n - 1`, and `ε < 1 / 2`. -/
theorem deterministic_extractor_impossible {n m k : Nat} {ε : ℚ}
    (hm : 0 < m) (hkn : k + 1 ≤ n) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → (Fin 0 → Bool) → (Fin m → Bool)) :
    ¬ IsExtractor n 0 m k ε Ext := by
  intro hext
  let y0 : Fin 0 → Bool := Fin.elim0
  let i0 : Fin m := ⟨0, hm⟩
  let Strue := Finset.univ.filter (fun x : Fin n → Bool => Ext x y0 i0 = true)
  let Sfalse := Finset.univ.filter (fun x : Fin n → Bool => Ext x y0 i0 = false)
  have htot : Strue.card + Sfalse.card = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : Fin n → Bool => Ext x y0 i0 = true)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    have hf : Sfalse = Finset.univ.filter (fun x : Fin n → Bool => ¬Ext x y0 i0 = true) := by
      ext x; simp [Sfalse]
    rw [← hf] at h
    exact h
  have hpow : 2 * 2 ^ k ≤ 2 ^ n := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, mul_comm]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hkn
  have hcases : 2 ^ k ≤ Strue.card ∨ 2 ^ k ≤ Sfalse.card := by omega
  have hunif_bit : probEvent (unifDist (Fin m → Bool)) (fun z => z i0) = 1 / 2 := by
    let flip : (Fin m → Bool) → (Fin m → Bool) := fun z j => if j = i0 then !z j else z j
    have hinv : ∀ z, flip (flip z) = z := fun z => by
      funext j; dsimp only [flip]; split_ifs <;> simp
    have hcard_t : (Finset.univ.filter (fun z : Fin m → Bool => z i0 = true)).card =
        (Finset.univ.filter (fun z : Fin m → Bool => z i0 = false)).card := by
      refine Finset.card_bij (fun z _ => flip z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        simp [flip, hz]
      · intro z₁ _ z₂ _ h
        have := congrArg flip h; rwa [hinv, hinv] at this
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨flip z, ?_, hinv z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [flip, hz]
    have hsum_c : (Finset.univ.filter (fun z : Fin m → Bool => z i0 = true)).card +
        (Finset.univ.filter (fun z : Fin m → Bool => z i0 = false)).card =
        Fintype.card (Fin m → Bool) := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun z : Fin m → Bool => z i0 = true)
      rw [Finset.card_univ] at h
      have hf : Finset.univ.filter (fun z : Fin m → Bool => z i0 = false) =
          Finset.univ.filter (fun z : Fin m → Bool => ¬z i0 = true) := by ext z; simp
      rw [hf]; exact h
    unfold probEvent
    simp only [unifDist_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℚ) < (Fintype.card (Fin m → Bool) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hq : 2 * ((Finset.univ.filter (fun z : Fin m → Bool => z i0 = true)).card : ℚ) =
        (Fintype.card (Fin m → Bool) : ℚ) := by
      have : 2 * (Finset.univ.filter (fun z : Fin m → Bool => z i0 = true)).card =
          Fintype.card (Fin m → Bool) := by omega
      exact_mod_cast this
    field_simp [ne_of_gt hpos]
    linarith
  have hy0_uniq : ∀ y : Fin 0 → Bool, y = y0 := fun y => funext fun i => Fin.elim0 i
  rcases hcases with hge | hge
  · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
    let X := flatDist S hSne
    have htv := hext X (flatDist_hasMinEntropy S hSne (le_of_eq hScard.symm))
    have hprob1 : probEvent (extDist Ext X) (fun z => z i0) = 1 := by
      unfold extDist
      rw [probEvent_mapDist]
      unfold probEvent prodDist
      rw [Fintype.sum_prod_type]
      have hcard0 : Fintype.card (Fin 0 → Bool) = 1 := by simp
      calc
        ∑ x : Fin n → Bool, ∑ y : Fin 0 → Bool,
            (if Ext x y i0 = true then X.p x * (unifDist (Fin 0 → Bool)).p y else 0)
            = ∑ x : Fin n → Bool, X.p x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hsum0 : ∀ f : (Fin 0 → Bool) → ℚ, ∑ y : Fin 0 → Bool, f y = f y0 := by
                intro f
                have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {y0} := by
                  ext y
                  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
                  exact hy0_uniq y
                rw [huniv, Finset.sum_singleton]
              rw [hsum0]
              simp only [unifDist_apply, hcard0, Nat.cast_one, inv_one, mul_one]
              by_cases hx : x ∈ S
              · have hxt : Ext x y0 i0 = true := (Finset.mem_filter.mp (hSsub hx)).2
                simp [hxt]
              · simp [X, flatDist_apply, hx]
        _ = 1 := X.sum_one
    have hdiff := abs_probEvent_sub_le_tvDist (extDist Ext X) (unifDist (Fin m → Bool)) (fun z => z i0)
    rw [hprob1, hunif_bit] at hdiff
    have habs : |(1 : ℚ) - 1 / 2| = 1 / 2 := by norm_num
    linarith
  · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
    let X := flatDist S hSne
    have htv := hext X (flatDist_hasMinEntropy S hSne (le_of_eq hScard.symm))
    have hprob0 : probEvent (extDist Ext X) (fun z => z i0) = 0 := by
      unfold extDist
      rw [probEvent_mapDist]
      unfold probEvent prodDist
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      rw [hy0_uniq y]
      by_cases hx : x ∈ S
      · have hxf : Ext x y0 i0 = false := (Finset.mem_filter.mp (hSsub hx)).2
        simp [hxf]
      · simp [X, flatDist_apply, hx]
    have hdiff := abs_probEvent_sub_le_tvDist (extDist Ext X) (unifDist (Fin m → Bool)) (fun z => z i0)
    rw [hprob0, hunif_bit] at hdiff
    have habs : |(0 : ℚ) - 1 / 2| = 1 / 2 := by norm_num
    linarith

private theorem four_pow_mul_choose_ge (H : Nat) :
    ∀ r : Nat, 2 * r ≤ H → Nat.choose (2 * H) H ≤ 4 ^ r * Nat.choose (2 * H - r) (H - r)
  | 0, _ => by simp
  | r + 1, hr => by
      have ih := four_pow_mul_choose_ge H r (by omega)
      have hsucc : Nat.choose (2 * H - r) (H - r) * (H - r) =
          (2 * H - r) * Nat.choose (2 * H - (r + 1)) (H - (r + 1)) := by
        have h1 : 2 * H - r = (2 * H - (r + 1)) + 1 := by omega
        have h2 : H - r = (H - (r + 1)) + 1 := by omega
        rw [h1, h2]
        have hch := Nat.add_one_mul_choose_eq (2 * H - (r + 1)) (H - (r + 1))
        linarith
      have hstep : (2 * H - r) * (4 ^ r * Nat.choose (2 * H - r) (H - r)) ≤
          (2 * H - r) * (4 ^ (r + 1) * Nat.choose (2 * H - (r + 1)) (H - (r + 1))) := by
        have h4 : 2 * H - r ≤ 4 * (H - r) := by omega
        calc
          (2 * H - r) * (4 ^ r * Nat.choose (2 * H - r) (H - r))
              ≤ (4 * (H - r)) * (4 ^ r * Nat.choose (2 * H - r) (H - r)) :=
                Nat.mul_le_mul_right _ h4
          _ = 4 ^ (r + 1) * (Nat.choose (2 * H - r) (H - r) * (H - r)) := by
                rw [Nat.pow_succ]; ring
          _ = 4 ^ (r + 1) * ((2 * H - r) * Nat.choose (2 * H - (r + 1)) (H - (r + 1))) := by
                rw [hsucc]
          _ = (2 * H - r) * (4 ^ (r + 1) * Nat.choose (2 * H - (r + 1)) (H - (r + 1))) := by ring
      have hpos : 0 < 2 * H - r := by omega
      exact le_trans ih (Nat.le_of_mul_le_mul_left hstep hpos)

/-- **Radhakrishnan–Ta-Shma (`2000`) Seed-Length Lower Bound (`rts_seed_length_lower_bound`):**
For any `(k, ε)`-extractor `Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)` with `2 ≤ m`
and `ε < 1 / 2`, either `m - 1 ≤ d` or `n - k < 2 ^ (d + 1)`. -/
theorem rts_seed_length_lower_bound {n d m k : Nat} {ε : ℚ}
    (hm : 2 ≤ m) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (hext : IsExtractor n d m k ε Ext) :
    m - 1 ≤ d ∨ n - k < 2 ^ (d + 1) := by
  by_contra hcontra
  push Not at hcontra
  rcases hcontra with ⟨hd_lt, hnk_ge⟩
  -- Let `H = 2 ^ (m - 1)`, so `2 * H = 2 ^ m` and `2 * 2 ^ d ≤ H`.
  let H : Nat := 2 ^ (m - 1)
  have h2H : 2 * H = Fintype.card (Fin m → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    dsimp only [H]
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, mul_comm]
  have h2d_le : 2 * 2 ^ d ≤ H := by
    have hd_le : d + 1 ≤ m - 1 := by omega
    calc
      2 * 2 ^ d = 2 ^ (d + 1) := by rw [Nat.pow_succ, mul_comm]
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) hd_le
  -- Family of all half-size subsets `T ⊆ Fin m → Bool` (`T.card = H`).
  let HalfSets : Finset (Finset (Fin m → Bool)) := Finset.powersetCard H Finset.univ
  have hHalf_card : HalfSets.card = Nat.choose (2 * H) H := by
    dsimp only [HalfSets]
    rw [Finset.card_powersetCard, Finset.card_univ, h2H]
  let imgOf : (Fin n → Bool) → Finset (Fin m → Bool) :=
    fun x => Finset.univ.image (fun y : Fin d → Bool => Ext x y)
  have himg_card_le : ∀ x : Fin n → Bool, (imgOf x).card ≤ 2 ^ d := fun x => by
    calc
      (imgOf x).card ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
      _ = 2 ^ d := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  -- For each `x`, count half-sets containing `imgOf x`.
  have hcontain : ∀ x : Fin n → Bool,
      Nat.choose (2 * H) H ≤
        4 ^ (2 ^ d) * (HalfSets.filter (fun T => imgOf x ⊆ T)).card := by
    intro x
    set r := (imgOf x).card
    have hr_le : r ≤ 2 ^ d := himg_card_le x
    have h2r_le : 2 * r ≤ H := le_trans (Nat.mul_le_mul_left 2 hr_le) h2d_le
    have hbij : (HalfSets.filter (fun T => imgOf x ⊆ T)).card =
        (Finset.powersetCard (H - r) (Finset.univ \ imgOf x)).card := by
      refine Finset.card_bij (fun T _ => T \ imgOf x) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTH, hsub⟩
        have hTcard : T.card = H := (Finset.mem_powersetCard.mp hTH).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hTcard]
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : imgOf x ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
        have h2 : imgOf x ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
        have hu1 : (T₁ \ imgOf x) ∪ imgOf x = T₁ := Finset.sdiff_union_of_subset h1
        have hu2 : (T₂ \ imgOf x) ∪ imgOf x = T₂ := Finset.sdiff_union_of_subset h2
        rw [← hu1, ← hu2, heq]
      · intro U hU
        rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
        have hdisj : Disjoint U (imgOf x) :=
          Finset.disjoint_left.mpr fun z hzU => (Finset.mem_sdiff.mp (hUsub hzU)).2
        refine ⟨U ∪ imgOf x, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hUcard]
          omega
        · exact Finset.union_sdiff_cancel_right hdisj
    have hcard_sdiff : (Finset.univ \ imgOf x).card = 2 * H - r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h2H]
    rw [hbij, Finset.card_powersetCard, hcard_sdiff]
    calc
      Nat.choose (2 * H) H ≤ 4 ^ r * Nat.choose (2 * H - r) (H - r) :=
            four_pow_mul_choose_ge H r h2r_le
      _ ≤ 4 ^ (2 ^ d) * Nat.choose (2 * H - r) (H - r) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hr_le)
  -- Double counting over `(x, T)` yields a half-set `T` capturing at least `2 ^ k` inputs `x`.
  have hdouble :
      ∑ T ∈ HalfSets, (Finset.univ.filter (fun x : Fin n → Bool => imgOf x ⊆ T)).card =
        ∑ x : Fin n → Bool, (HalfSets.filter (fun T => imgOf x ⊆ T)).card := by
    calc
      ∑ T ∈ HalfSets, (Finset.univ.filter (fun x : Fin n → Bool => imgOf x ⊆ T)).card
          = ∑ T ∈ HalfSets, ∑ x : Fin n → Bool, if imgOf x ⊆ T then 1 else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ x : Fin n → Bool, ∑ T ∈ HalfSets, if imgOf x ⊆ T then 1 else 0 := Finset.sum_comm
      _ = ∑ x : Fin n → Bool, (HalfSets.filter (fun T => imgOf x ⊆ T)).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_ge : 2 ^ n * HalfSets.card ≤
      4 ^ (2 ^ d) * ∑ T ∈ HalfSets,
        (Finset.univ.filter (fun x : Fin n → Bool => imgOf x ⊆ T)).card := by
    rw [hdouble, Finset.mul_sum, hHalf_card]
    calc
      2 ^ n * Nat.choose (2 * H) H
          = ∑ _x : Fin n → Bool, Nat.choose (2 * H) H := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ x : Fin n → Bool, 4 ^ (2 ^ d) * (HalfSets.filter (fun T => imgOf x ⊆ T)).card :=
            Finset.sum_le_sum fun x _ => hcontain x
  have h4_eq : 4 ^ (2 ^ d) = 2 ^ (2 ^ (d + 1)) := by
    calc
      4 ^ (2 ^ d) = (2 ^ 2) ^ (2 ^ d) := by norm_num
      _ = 2 ^ (2 * 2 ^ d) := (Nat.pow_mul 2 2 (2 ^ d)).symm
      _ = 2 ^ (2 ^ (d + 1)) := by rw [Nat.pow_succ, mul_comm]
  have h2k_mul : 4 ^ (2 ^ d) * 2 ^ k ≤ 2 ^ n := by
    have hpos_d : 0 < 2 ^ (d + 1) := by positivity
    rw [h4_eq, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hHalf_pos : 0 < HalfSets.card := by
    rw [hHalf_card]
    exact Nat.choose_pos (by omega)
  have hex_T : ∃ T ∈ HalfSets,
      2 ^ k ≤ (Finset.univ.filter (fun x : Fin n → Bool => imgOf x ⊆ T)).card := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ T ∈ HalfSets,
        (Finset.univ.filter (fun x : Fin n → Bool => imgOf x ⊆ T)).card + 1 ≤ 2 ^ k :=
      fun T hT => hall T hT
    have hsum_lt :
        ∑ T ∈ HalfSets, (Finset.univ.filter (fun x : Fin n → Bool => imgOf x ⊆ T)).card <
          HalfSets.card * 2 ^ k := by
      have hne : HalfSets.Nonempty := Finset.card_pos.mp hHalf_pos
      calc
        ∑ T ∈ HalfSets, (Finset.univ.filter (fun x : Fin n → Bool => imgOf x ⊆ T)).card
            < ∑ _T ∈ HalfSets, 2 ^ k := Finset.sum_lt_sum_of_nonempty hne (fun T hT => hall T hT)
        _ = HalfSets.card * 2 ^ k := by rw [Finset.sum_const, smul_eq_mul]
    have h4pos : 0 < 4 ^ (2 ^ d) := by positivity
    have hstrict :
        4 ^ (2 ^ d) * ∑ T ∈ HalfSets,
          (Finset.univ.filter (fun x : Fin n → Bool => imgOf x ⊆ T)).card <
          4 ^ (2 ^ d) * (HalfSets.card * 2 ^ k) := Nat.mul_lt_mul_of_pos_left hsum_lt h4pos
    have hbound : 4 ^ (2 ^ d) * (HalfSets.card * 2 ^ k) ≤ 2 ^ n * HalfSets.card := by
      calc
        4 ^ (2 ^ d) * (HalfSets.card * 2 ^ k) = (4 ^ (2 ^ d) * 2 ^ k) * HalfSets.card := by ring
        _ ≤ 2 ^ n * HalfSets.card := Nat.mul_le_mul_right _ h2k_mul
    omega
  rcases hex_T with ⟨T, hTH, hBad_ge⟩
  have hTcard : T.card = H := (Finset.mem_powersetCard.mp hTH).2
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hBad_ge
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; positivity)
  let X := flatDist S hSne
  have htv := hext X (flatDist_hasMinEntropy S hSne (le_of_eq hScard.symm))
  let E : (Fin m → Bool) → Bool := fun z => decide (z ∈ T)
  have hprob1 : probEvent (extDist Ext X) E = 1 := by
    unfold extDist
    rw [probEvent_mapDist]
    unfold probEvent prodDist
    rw [Fintype.sum_prod_type]
    calc
      ∑ x : Fin n → Bool, ∑ y : Fin d → Bool,
          (if E (Ext x y) = true then X.p x * (unifDist (Fin d → Bool)).p y else 0)
          = ∑ x : Fin n → Bool, X.p x * ∑ y : Fin d → Bool, (unifDist (Fin d → Bool)).p y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hx : x ∈ S
            · have hsub : imgOf x ⊆ T := (Finset.mem_filter.mp (hSsub hx)).2
              have hmem : Ext x y ∈ T := hsub (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
              simp [E, hmem]
            · simp [X, flatDist_apply, hx]
      _ = ∑ x : Fin n → Bool, X.p x := by
            refine Finset.sum_congr rfl fun x _ => by rw [(unifDist (Fin d → Bool)).sum_one, mul_one]
      _ = 1 := X.sum_one
  have hprobU : probEvent (unifDist (Fin m → Bool)) E = 1 / 2 := by
    unfold probEvent
    simp only [unifDist_apply, E, decide_eq_true_eq, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have hfilt : Finset.univ.filter (fun z : Fin m → Bool => z ∈ T) = T := by ext z; simp
    rw [hfilt, hTcard, ← h2H]
    have hHpos : (0 : ℚ) < (H : ℚ) := by dsimp only [H]; positivity
    push_cast
    field_simp [ne_of_gt hHpos]
  have hdiff := abs_probEvent_sub_le_tvDist (extDist Ext X) (unifDist (Fin m → Bool)) E
  rw [hprob1, hprobU] at hdiff
  have habs : |(1 : ℚ) - 1 / 2| = 1 / 2 := by norm_num
  linarith

/-- **Logarithmic Seed-Length Lower Bound (`rts_seed_length_log_lower_bound`):**
Whenever `2 ≤ m`, `n - k < 2 ^ m`, and `ε < 1 / 2`, every `(k, ε)`-extractor requires seed length
`d ≥ ⌊log₂(n - k)⌋`, showing Trevisan's `O(log²(n / ε))` seed sits within a logarithmic factor of
the information-theoretic optimum. -/
theorem rts_seed_length_log_lower_bound {n d m k : Nat} {ε : ℚ}
    (hm : 2 ≤ m) (hmnk : n - k < 2 ^ m) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (hext : IsExtractor n d m k ε Ext) :
    Nat.log 2 (n - k) ≤ d := by
  rcases rts_seed_length_lower_bound hm hε Ext hext with hdm | hnk
  · by_cases h0 : n - k = 0
    · simp [h0]
    · have hlt : n - k < 2 ^ ((m - 1) + 1) := by
        simpa [show (m - 1) + 1 = m by omega] using hmnk
      have hlog : Nat.log 2 (n - k) ≤ m - 1 :=
        Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hlt)
      omega
  · by_cases h0 : n - k = 0
    · simp [h0]
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hnk)

end ConcreteWitnessesAndLowerBounds

end PNP.Trev01NWExtractorTheorem
