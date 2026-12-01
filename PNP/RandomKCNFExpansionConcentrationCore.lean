/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.BoundaryExpanderKCNFCore
import PNP.HrubesPudlakRandomCNFCPLB
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Random Constant-Width `k`-CNF Expansion Concentration & Unsatisfiability Threshold

Establishes the exact finite probabilistic-method foundations for constant-width random `k`-CNFs
(`k ≥ 3`) over the uniform finite space `KCNF n k m` (`Fin m → Fin k → Lit n`) from
`PNP.HrubesPudlakRandomCNFCPLB`:

1. **Explicit Unsatisfiability Threshold Above `2 ^ k · ln 2` (`Section 1`):**
   - Proves `satKCNFs_card_le` and `unsat_base_lt_of_density_ge_pow_log2`: for `1 ≤ k` and
     `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)` (covering `Δ ≥ 2 ^ k · ln 2 + 1` as well as `k = 3, Δ ≥ 6`),
     `2 * (2 ^ k - 1) ^ Δ < (2 ^ k) ^ Δ`.
   - Deduces exponential `2 ^ (- (n / (2 * (2 ^ k - 1) ^ Δ)))` satisfiability fraction decay
     (`random_kcnf_unsat_exp_decay`, `random_kcnf_unsat_exp_decay_above_threshold`, and
     `random_3cnf_unsat_exp_decay`), alongside `random_kcnf_whp_unsat` for `2 * 2 ^ k ≤ Δ`.

2. **Clause–Variable Incidence Matrix & Exact Slice Counting (`Section 2`):**
   - Defines `kcnfMatrix (F : KCNF n k m) : F2Matrix m n`, proves `HasBoundedRowWeight (kcnfMatrix F) k`,
     and identifies `kcnfSetVars F I` with `neighbors (kcnfMatrix F) l`.
   - Proves the exact slice identity `card_kcnf_setVars_subset_mul_pow`:
     `#{F | kcnfSetVars F I ⊆ W} * n ^ (k * |I|) = |W| ^ (k * |I|) * |KCNF n k m|`.

3. **First-Moment Union-Bound Expansion Concentration (`Section 3`):**
   - Formalizes the Chvátal–Szemerédi (1988) / Ben-Sasson–Wigderson (2001) first-moment union bound
     in two complementary forms:
     - `badVertexExpKCNFs_card_parametric`: for general density `m ≤ Δ * n` (`Δ` possibly growing with
       `n`), rational slack `b / d` with `2 * b < d * (k - 2)`, and any scale `r` satisfying
       `T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`, the fraction failing
       `|N(I)| > ((d * (k - 1) - b) * |I|) / d` for some `1 ≤ |I| ≤ r` is at most `(3 * d) / T`.
     - `badVertexExpKCNFs_card_linear_O_inv_n`: for linear density `m ≤ Δ * n`, setting `b = 1, d = 8`
       and `r = n / (2 * expM0 k Δ)` yields an explicit `O(1 / n)` failure fraction
       `bad.card * n ≤ expBadConst k Δ * Fintype.card (KCNF n k m)` (hence `≤ 1 / √n` for
       `n ≥ expBadConst k Δ ^ 2` and `≤ 1 / q` for `n ≥ q * expBadConst k Δ`).

4. **Fractional Boundary Expansion, Unique-Neighbor Peeling, and 1-Flip Repair (`Section 4`):**
   - Defines `IsFracBoundaryExpander A r cNum cDen`, derives
     `badVertexExpKCNFs_complement_fracBoundaryExpander` (`cNum = d * (k - 2) - 2 * b`, `cDen = d`),
     and proves simultaneous high-probability unsatisfiability and linear fractional boundary expansion
     (`goodRandomKCNF_simultaneous_whp`).
   - Establishes variable-avoiding unique-neighbor peeling satisfiability (`kcnf_subcritical_sat_avoiding`,
     `kcnf_fracBoundaryExpander_local_sat`) and 1-variable repair (`kcnf_unique_flip_repair`) for use
     in Resolution (`BSW`), Polynomial Calculus (`PC_F` / `PCR_F`), and `SoS`/`SA` lower bounds.

## References

- Vašek Chvátal and Endre Szemerédi (1988), *"Many hard examples for resolution"*, J. ACM 35(4),
  759–766 (`doi:10.1145/48014.48016`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  J. ACM 48(2), 149–169 (`doi:10.1145/375827.375835`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomKCNFExpansionConcentrationCore

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.FiniteSearch (Assignment)

/-! ## Section 1: Exact Finite `k`-CNF Space & Sharp Unsatisfiability Threshold -/

private theorem local_nat_add_one_pow_ge (a M : Nat) (hM : 1 ≤ M) :
    a ^ M + M * a ^ (M - 1) ≤ (a + 1) ^ M := by
  induction M with
  | zero => exact False.elim (Nat.not_le_of_lt hM Nat.le.refl)
  | succ M ih =>
      cases M with
      | zero => simp [Nat.add_comm]
      | succ M' =>
          have ih' := ih (Nat.succ_pos M')
          have hexp : a ^ (M' + 2) + (M' + 2) * a ^ (M' + 1) ≤
              (a ^ (M' + 1) + (M' + 1) * a ^ M') * (a + 1) := by
            have hid : (a ^ (M' + 1) + (M' + 1) * a ^ M') * (a + 1) =
                a ^ (M' + 2) + (M' + 2) * a ^ (M' + 1) + (M' + 1) * a ^ M' := by
              rw [Nat.pow_succ _ (M' + 1), Nat.pow_succ _ M']
              ring
            omega
          exact le_trans hexp (by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right (a + 1) ih')

private theorem two_mul_pow_self_le_succ_pow {a : Nat} (ha : 1 ≤ a) :
    2 * a ^ a ≤ (a + 1) ^ a := by
  have hge := local_nat_add_one_pow_ge a a ha
  have ha_pow : a * a ^ (a - 1) = a ^ a := by
    have hsplit : a ^ a = a ^ (a - 1 + 1) := by rw [Nat.sub_add_cancel ha]
    rw [hsplit, Nat.pow_succ, Nat.mul_comm]
  omega

/-- Exact upper bound on the number of satisfiable `m`-clause `k`-CNFs over `n` variables:
`|(satKCNFs n k m)| ≤ 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m`. -/
theorem satKCNFs_card_le (n k m : Nat) :
    (satKCNFs n k m).card ≤ 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m := by
  classical
  have hunion : satKCNFs n k m =
      (Finset.univ : Finset (Assignment n)).biUnion
        (fun α => (Finset.univ : Finset (KCNF n k m)).filter (fun F => F.toCNF.eval α = true)) := by
    ext F
    simp [satKCNFs]
  rw [hunion]
  refine le_trans Finset.card_biUnion_le ?_
  have hsum : (∑ α : Assignment n,
      ((Finset.univ : Finset (KCNF n k m)).filter (fun F => F.toCNF.eval α = true)).card) =
      2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m := by
    calc (∑ α : Assignment n,
          ((Finset.univ : Finset (KCNF n k m)).filter (fun F => F.toCNF.eval α = true)).card)
        = ∑ _α : Assignment n, ((2 ^ k - 1) * n ^ k) ^ m := by
          refine Finset.sum_congr rfl fun α _ => card_kCNF_eval_true n k m α
      _ = Fintype.card (Assignment n) * ((2 ^ k - 1) * n ^ k) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m := by
          have hcard : Fintype.card (Assignment n) = 2 ^ n := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          rw [hcard]
  exact le_of_eq hsum

/-- Threshold arithmetic over `ℝ`: whenever `1 ≤ k` and `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`
(in particular for `Δ ≥ 2 ^ k · ln 2 + 1`, and also for `k = 3, Δ ≥ 6`), the per-variable
exponential decay base satisfies `2 * (2 ^ k - 1) ^ Δ < (2 ^ k) ^ Δ`. -/
theorem unsat_base_lt_of_density_ge_pow_log2 {k Δ : Nat} (hk : 1 ≤ k)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) :
    2 * (2 ^ k - 1) ^ Δ < (2 ^ k) ^ Δ := by
  set M : Nat := 2 ^ k
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : 1 ≤ M := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ
  have hΔ_pos : 0 < Δ := by
    by_contra h0
    have hΔ0 : Δ = 0 := by omega
    subst hΔ0
    norm_num at hΔ_pos_R
  have hexp_lt : (1 : ℝ) - 1 / (M : ℝ) < Real.exp (- (1 / (M : ℝ))) := by
    have hne : (- (1 / (M : ℝ))) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have h := Real.add_one_lt_exp hne
    linarith
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (M : ℝ) := by
    have hle : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]
      exact_mod_cast hM1
    linarith
  have hpow_lt : (1 - 1 / (M : ℝ)) ^ Δ < (Real.exp (- (1 / (M : ℝ)))) ^ Δ :=
    pow_lt_pow_left₀ hexp_lt hbase_nn hΔ_pos.ne'
  have hexp_eq : (Real.exp (- (1 / (M : ℝ)))) ^ Δ = Real.exp (- ((Δ : ℝ) / (M : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hlog2_le : Real.log 2 ≤ (Δ : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    calc Real.log 2 * (M : ℝ) = (2 : ℝ) ^ k * Real.log 2 := by
          have hMR : (M : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast rfl
          rw [hMR, mul_comm]
      _ ≤ (Δ : ℝ) := hΔ
  have hexp_le_half : Real.exp (- ((Δ : ℝ) / (M : ℝ))) ≤ (1 : ℝ) / 2 := by
    calc Real.exp (- ((Δ : ℝ) / (M : ℝ)))
        ≤ Real.exp (- Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg (Real.log 2)
      _ = (2 : ℝ)⁻¹ := by rw [Real.exp_log (by norm_num)]
      _ = 1 / 2 := by norm_num
  have hfrac_lt : ((M - 1 : Nat) : ℝ) ^ Δ / (M : ℝ) ^ Δ < 1 / 2 := by
    have h1 : (1 - 1 / (M : ℝ)) = ((M - 1 : Nat) : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
      field_simp [hMpos.ne']
    rw [h1, div_pow] at hpow_lt
    exact lt_of_lt_of_le (by rw [← hexp_eq]; exact hpow_lt) hexp_le_half
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ Δ := pow_pos hMpos Δ
  have hR_lt : 2 * ((M - 1 : Nat) : ℝ) ^ Δ < (M : ℝ) ^ Δ := by
    rw [div_lt_div_iff₀ hMpow_pos (by norm_num : (0 : ℝ) < 2)] at hfrac_lt
    linarith
  exact_mod_cast hR_lt

/-- Explicit corollary for `Δ ≥ 2 ^ k · ln 2 + 1`. -/
theorem unsat_base_lt_of_density_ge_pow_log2_plus_one {k Δ : Nat} (hk : 1 ≤ k)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 + 1 ≤ (Δ : ℝ)) :
    2 * (2 ^ k - 1) ^ Δ < (2 ^ k) ^ Δ :=
  unsat_base_lt_of_density_ge_pow_log2 hk (by linarith)

/-- Exponential `2 ^ (-Ω(n))` satisfiability decay whenever `2 * (2 ^ k - 1) ^ Δ < (2 ^ k) ^ Δ`
and `1 ≤ k`: for ALL `n : Nat`,
`2 ^ (n / (2 * (2 ^ k - 1) ^ Δ)) * (satKCNFs n k (Δ * n)).card ≤ Fintype.card (KCNF n k (Δ * n))`. -/
theorem random_kcnf_unsat_exp_decay {n k Δ : Nat} (hk : 1 ≤ k)
    (hbase : 2 * (2 ^ k - 1) ^ Δ < (2 ^ k) ^ Δ) :
    2 ^ (n / (2 * (2 ^ k - 1) ^ Δ)) * (satKCNFs n k (Δ * n)).card ≤
      Fintype.card (KCNF n k (Δ * n)) := by
  set a : Nat := 2 * (2 ^ k - 1) ^ Δ
  set b : Nat := (2 ^ k) ^ Δ
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2k_sub_pos : 1 ≤ 2 ^ k - 1 := by omega
  have ha_ge1 : 1 ≤ a := by
    have : 1 ≤ (2 ^ k - 1) ^ Δ := Nat.one_le_pow Δ _ h2k_sub_pos
    dsimp only [a]
    omega
  have hab : a + 1 ≤ b := hbase
  have h2a : 2 * a ^ a ≤ b ^ a :=
    le_trans (two_mul_pow_self_le_succ_pow ha_ge1) (Nat.pow_le_pow_left hab a)
  set q : Nat := n / a
  set r : Nat := n % a
  have hqr : a * q + r = n := Nat.div_add_mod n a
  have har : a ^ r ≤ b ^ r := Nat.pow_le_pow_left (by omega) r
  have h2q : 2 ^ q * a ^ n ≤ b ^ n := by
    calc 2 ^ q * a ^ n
        = 2 ^ q * a ^ (a * q + r) := by rw [hqr]
      _ = 2 ^ q * ((a ^ a) ^ q * a ^ r) := by rw [Nat.pow_add, Nat.pow_mul]
      _ = (2 * a ^ a) ^ q * a ^ r := by rw [Nat.mul_pow]; ring
      _ ≤ (b ^ a) ^ q * b ^ r := Nat.mul_le_mul (Nat.pow_le_pow_left h2a q) har
      _ = b ^ (a * q + r) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = b ^ n := by rw [hqr]
  have hsat_card : (satKCNFs n k (Δ * n)).card ≤ 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n) :=
    satKCNFs_card_le n k (Δ * n)
  have hlhs_eq : 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n) = a ^ n * (n ^ (k * Δ)) ^ n := by
    calc 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n)
        = 2 ^ n * ((2 ^ k - 1) ^ (Δ * n) * (n ^ k) ^ (Δ * n)) := by rw [Nat.mul_pow]
      _ = (2 ^ n * ((2 ^ k - 1) ^ Δ) ^ n) * (n ^ (k * Δ)) ^ n := by
          rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
          ring
      _ = a ^ n * (n ^ (k * Δ)) ^ n := by
          have : a ^ n = 2 ^ n * ((2 ^ k - 1) ^ Δ) ^ n := by
            dsimp only [a]; rw [Nat.mul_pow]
          rw [this]
  have hrhs_eq : Fintype.card (KCNF n k (Δ * n)) = b ^ n * (n ^ (k * Δ)) ^ n := by
    rw [card_kCNF]
    calc ((2 * n) ^ k) ^ (Δ * n)
        = (2 ^ k * n ^ k) ^ (Δ * n) := by rw [Nat.mul_pow]
      _ = (2 ^ k) ^ (Δ * n) * (n ^ k) ^ (Δ * n) := by rw [Nat.mul_pow]
      _ = b ^ n * (n ^ (k * Δ)) ^ n := by
          dsimp only [b]; rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
  calc 2 ^ q * (satKCNFs n k (Δ * n)).card
      ≤ 2 ^ q * (2 ^ n * ((2 ^ k - 1) * n ^ k) ^ (Δ * n)) := Nat.mul_le_mul_left _ hsat_card
    _ = (2 ^ q * a ^ n) * (n ^ (k * Δ)) ^ n := by rw [hlhs_eq, Nat.mul_assoc]
    _ ≤ b ^ n * (n ^ (k * Δ)) ^ n := Nat.mul_le_mul_right _ h2q
    _ = Fintype.card (KCNF n k (Δ * n)) := hrhs_eq.symm

/-- High-probability `2 ^ (-Ω(n))` unsatisfiability for all `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`
(including `Δ ≥ 2 ^ k * Real.log 2 + 1`). -/
theorem random_kcnf_unsat_exp_decay_above_threshold {n k Δ : Nat} (hk : 1 ≤ k)
    (hΔ : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) :
    2 ^ (n / (2 * (2 ^ k - 1) ^ Δ)) * (satKCNFs n k (Δ * n)).card ≤
      Fintype.card (KCNF n k (Δ * n)) :=
  random_kcnf_unsat_exp_decay hk (unsat_base_lt_of_density_ge_pow_log2 hk hΔ)

/-- Sharp concrete random `3`-CNF unsatisfiability threshold for every integer density `Δ ≥ 6`:
since `2 * 7 ^ 6 = 235298 < 262144 = 8 ^ 6`, `satKCNFs n 3 (Δ * n)` shrinks as `2 ^ (- (n / (2 * 7 ^ Δ)))`. -/
theorem random_3cnf_unsat_exp_decay {n Δ : Nat} (hΔ : 6 ≤ Δ) :
    2 ^ (n / (2 * 7 ^ Δ)) * (satKCNFs n 3 (Δ * n)).card ≤
      Fintype.card (KCNF n 3 (Δ * n)) := by
  have hbase : 2 * (2 ^ 3 - 1) ^ Δ < (2 ^ 3) ^ Δ := by
    have h6 : 2 * 7 ^ 6 < 8 ^ 6 := by decide
    have hpow : ∀ t : Nat, 6 ≤ t → 2 * 7 ^ t < 8 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact h6
      | succ t ht ih =>
          have : 2 * 7 ^ (t + 1) = 7 * (2 * 7 ^ t) := by rw [Nat.pow_succ]; ring
          have h8 : 8 ^ (t + 1) = 8 * 8 ^ t := by rw [Nat.pow_succ]; ring
          omega
    exact hpow Δ hΔ
  simpa using random_kcnf_unsat_exp_decay (n := n) (k := 3) (Δ := Δ) (by omega) hbase

/-- Stronger `2 ^ (-n)` unsatisfiability decay at density `m ≥ 2 * n * 2 ^ k` (forwarding
`HrubesPudlakRandomCNFCPLB.random_kcnf_whp_unsat`). -/
theorem random_kcnf_strong_unsat {n k Δ : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hΔ : 2 * 2 ^ k ≤ Δ) :
    2 ^ n * (satKCNFs n k (Δ * n)).card ≤ Fintype.card (KCNF n k (Δ * n)) :=
  random_kcnf_whp_unsat hn hk (by
    calc 2 * n * 2 ^ k = (2 * 2 ^ k) * n := by ring
      _ ≤ Δ * n := Nat.mul_le_mul_right n hΔ)

/-! ## Section 2: Clause–Variable Incidence Matrix `kcnfMatrix` & Exact Slice Counting -/

/-- Clause-variable incidence matrix of a `k`-CNF formula `F : KCNF n k m`: entry `(i, v)` is
`true` iff variable `v` appears in clause `F i` (positively or negatively). -/
def kcnfMatrix {n k m : Nat} (F : KCNF n k m) : F2Matrix m n :=
  fun i v => decide (∃ r : Fin k, (F i r).var = v)

/-- Finset of variables occurring in clause `i` of `F`. -/
def kcnfRowVars {n k m : Nat} (F : KCNF n k m) (i : Fin m) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).image (fun r => (F i r).var)

/-- Finset of variables occurring in a clause subset `I : Finset (Fin m)` of `F`. -/
def kcnfSetVars {n k m : Nat} (F : KCNF n k m) (I : Finset (Fin m)) : Finset (Fin n) :=
  I.biUnion (kcnfRowVars F)

/-- Membership characterization of `kcnfSetVars F I`. -/
theorem mem_kcnfSetVars_iff {n k m : Nat} (F : KCNF n k m) (I : Finset (Fin m)) (v : Fin n) :
    v ∈ kcnfSetVars F I ↔ ∃ i ∈ I, ∃ r : Fin k, (F i r).var = v := by
  simp only [kcnfSetVars, kcnfRowVars, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]

/-- Every row of `kcnfMatrix F` has Hamming weight at most `k`. -/
theorem kcnfMatrix_rowWeight_le {n k m : Nat} (F : KCNF n k m) :
    HasBoundedRowWeight (kcnfMatrix F) k := by
  classical
  intro i
  have hsub : (rowSupport (kcnfMatrix F) i).toFinset ⊆
      ((List.finRange k).map (fun r => (F i r).var)).toFinset := by
    intro v hv
    rw [List.mem_toFinset, mem_rowSupport_iff] at hv
    dsimp only [kcnfMatrix] at hv
    rw [decide_eq_true_eq] at hv
    rcases hv with ⟨r, hr⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, List.mem_finRange r, hr⟩)
  have h1 : (rowSupport (kcnfMatrix F) i).length = (rowSupport (kcnfMatrix F) i).toFinset.card :=
    (List.toFinset_card_of_nodup (rowSupport_nodup (kcnfMatrix F) i)).symm
  have h2 : ((List.finRange k).map (fun r => (F i r).var)).toFinset.card ≤
      ((List.finRange k).map (fun r => (F i r).var)).length :=
    List.toFinset_card_le _
  rw [h1]
  exact le_trans (Finset.card_le_card hsub) (by simpa [List.length_map, List.length_finRange] using h2)

/-- `neighbors (kcnfMatrix F) I` has the same elements as `kcnfSetVars F I.toFinset`. -/
theorem mem_neighbors_kcnfMatrix_iff {n k m : Nat} (F : KCNF n k m) (I : List (Fin m))
    (v : Fin n) :
    v ∈ neighbors (kcnfMatrix F) I ↔ v ∈ kcnfSetVars F I.toFinset := by
  rw [mem_neighbors_iff, mem_kcnfSetVars_iff]
  constructor
  · rintro ⟨i, hi, hM⟩
    dsimp only [kcnfMatrix] at hM
    rw [decide_eq_true_eq] at hM
    exact ⟨i, List.mem_toFinset.mpr hi, hM⟩
  · rintro ⟨i, hi, hr⟩
    exact ⟨i, List.mem_toFinset.mp hi, by dsimp only [kcnfMatrix]; exact decide_eq_true_eq.mpr hr⟩

/-- Exact cardinality bridge `(neighbors (kcnfMatrix F) I).length = (kcnfSetVars F I.toFinset).card`. -/
theorem neighbors_kcnfMatrix_length_eq {n k m : Nat} (F : KCNF n k m) (I : List (Fin m)) :
    (neighbors (kcnfMatrix F) I).length = (kcnfSetVars F I.toFinset).card := by
  classical
  have hnd : (neighbors (kcnfMatrix F) I).Nodup := neighbors_nodup (kcnfMatrix F) I
  have h1 : (neighbors (kcnfMatrix F) I).length = (neighbors (kcnfMatrix F) I).toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  rw [h1]
  congr 1
  ext v
  simp only [List.mem_toFinset, mem_neighbors_kcnfMatrix_iff]

private theorem card_lit_var_in {n : Nat} (W : Finset (Fin n)) :
    ((Finset.univ : Finset (Lit n)).filter (fun l => l.var ∈ W)).card = 2 * W.card := by
  classical
  let e : { l : Lit n // l.var ∈ W } ≃ W × Bool :=
    { toFun := fun ⟨l, hl⟩ => ⟨⟨l.var, hl⟩, l.sign⟩
      invFun := fun ⟨⟨v, hv⟩, s⟩ => ⟨⟨v, s⟩, hv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have h1 : ((Finset.univ : Finset (Lit n)).filter (fun l => l.var ∈ W)).card =
      Fintype.card { l : Lit n // l.var ∈ W } := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
  ring

private theorem card_kClause_vars_in {n k : Nat} (W : Finset (Fin n)) :
    ((Finset.univ : Finset (KClause n k)).filter (fun c => ∀ r : Fin k, (c r).var ∈ W)).card =
      (2 * W.card) ^ k := by
  classical
  let e : { c : KClause n k // ∀ r : Fin k, (c r).var ∈ W } ≃
      (Fin k → { l : Lit n // l.var ∈ W }) :=
    { toFun := fun ⟨c, hc⟩ r => ⟨c r, hc r⟩
      invFun := fun g => ⟨fun r => (g r).1, fun r => (g r).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have h1 : ((Finset.univ : Finset (KClause n k)).filter (fun c => ∀ r : Fin k, (c r).var ∈ W)).card =
      Fintype.card { c : KClause n k // ∀ r : Fin k, (c r).var ∈ W } := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card { l : Lit n // l.var ∈ W } = 2 * W.card := by
    simpa [Fintype.card_subtype] using card_lit_var_in W
  rw [hsub]

/-- **Exact Slice Counting Identity:** for any clause index set `I : Finset (Fin m)` and variable
set `W : Finset (Fin n)`, the number of `F : KCNF n k m` with `kcnfSetVars F I ⊆ W` satisfies
`#{F | kcnfSetVars F I ⊆ W} * n ^ (k * |I|) = |W| ^ (k * |I|) * Fintype.card (KCNF n k m)`. -/
theorem card_kcnf_setVars_subset_mul_pow {n k m : Nat}
    (I : Finset (Fin m)) (W : Finset (Fin n)) :
    ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card *
        n ^ (k * I.card) =
      W.card ^ (k * I.card) * Fintype.card (KCNF n k m) := by
  classical
  let S : Fin m → Finset (KClause n k) := fun i =>
    if i ∈ I then (Finset.univ : Finset (KClause n k)).filter (fun c => ∀ r : Fin k, (c r).var ∈ W)
    else Finset.univ
  have hpi_eq : (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W) =
      Fintype.piFinset S := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro hsub i
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        intro r
        exact hsub ((mem_kcnfSetVars_iff F I (F i r).var).mpr ⟨i, hi, r, rfl⟩)
      · simp [hi]
    · intro hS v hv
      rcases (mem_kcnfSetVars_iff F I v).mp hv with ⟨i, hi, r, rfl⟩
      have hSi := hS i
      simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hSi
      exact hSi r
  rw [hpi_eq, Fintype.card_piFinset]
  have hprod : (∏ i : Fin m, (S i).card) =
      ((2 * W.card) ^ k) ^ I.card * ((2 * n) ^ k) ^ (m - I.card) := by
    have hsplit : (∏ i : Fin m, (S i).card) =
        (∏ _i ∈ I, (2 * W.card) ^ k) * (∏ _i ∈ (Finset.univ : Finset (Fin m)) \ I, (2 * n) ^ k) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ I : I ⊆ Finset.univ), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [S, hi, ↓reduceIte, card_kClause_vars_in W]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnot : i ∉ I := (Finset.mem_sdiff.mp hi).2
        simp only [S, hnot, ↓reduceIte, Finset.card_univ, card_kClause]
    rw [hsplit, Finset.prod_const, Finset.prod_const, Finset.card_sdiff]
    have hI_le : I.card ≤ m := by
      have := Finset.card_le_univ I
      simpa using this
    rw [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hI_le : I.card ≤ m := by
    have := Finset.card_le_univ I
    simpa using this
  rw [hprod, card_kCNF]
  calc (((2 * W.card) ^ k) ^ I.card * ((2 * n) ^ k) ^ (m - I.card)) * n ^ (k * I.card)
      = (W.card ^ (k * I.card) * (2 ^ (k * I.card) * n ^ (k * I.card))) *
          ((2 * n) ^ k) ^ (m - I.card) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow]
          ring
    _ = W.card ^ (k * I.card) * (((2 * n) ^ k) ^ I.card * ((2 * n) ^ k) ^ (m - I.card)) := by
          rw [Nat.pow_mul, Nat.mul_pow]
          ring
    _ = W.card ^ (k * I.card) * ((2 * n) ^ k) ^ m := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hI_le]

/-! ## Section 3: First-Moment Union Bound & Concentration Over `KCNF n k m` -/

/-- Target vertex-neighborhood ceiling `⌊((d * (k - 1) - b) * s) / d⌋` whose failure triggers
the expansion-bad event. For `2 * b < d * (k - 2)`, avoiding this threshold forces boundary
expansion `(d * (k - 2) - 2 * b) / d`. -/
def kcnfThreshold (b d k s : Nat) : Nat :=
  ((d * (k - 1) - b) * s) / d

/-- Event of `m`-clause `k`-CNFs over `n` variables failing vertex expansion at some clause
set size `1 ≤ |I| ≤ r` with rational slack `b / d`. -/
noncomputable def badVertexExpKCNFs (n k m r b d : Nat) : Finset (KCNF n k m) := by
  classical
  exact (Finset.univ : Finset (KCNF n k m)).filter (fun F =>
    ∃ I : Finset (Fin m), 1 ≤ I.card ∧ I.card ≤ r ∧
      (kcnfSetVars F I).card ≤ kcnfThreshold b d k I.card)

/-- Exponential concentration constant `3 * 3 ^ k * (k - 1) ^ k` appearing in the first-moment
union bound. -/
def expConcBase (k : Nat) : Nat :=
  3 * 3 ^ k * (k - 1) ^ k

/-- Linear-density `M₀(k, Δ) := (expConcBase k * Δ) ^ 8`, setting linear expansion radius
`r = n / (2 * expM0 k Δ)`. -/
def expM0 (k Δ : Nat) : Nat :=
  (expConcBase k * Δ) ^ 8

/-- Explicit constant `C(k, Δ)` controlling the `O(1 / n)` probability of failing linear-radius
expansion at density `m ≤ Δ * n`. -/
def expBadConst (k Δ : Nat) : Nat :=
  max (225 * (expM0 k Δ) ^ 15 + 16 * (expM0 k Δ) ^ 2 + 1) 65536

/-- Linear-regime expansion radius `n / (2 * expM0 k Δ)`. -/
def expLinRadius (k Δ n : Nat) : Nat :=
  n / (2 * expM0 k Δ)

/-- Unsatisfiability exponential base `2 * (2 ^ k - 1) ^ Δ`. -/
def unsatDecayBase (k Δ : Nat) : Nat :=
  2 * (2 ^ k - 1) ^ Δ

private theorem nat_sum_union_le {α : Type} [DecidableEq α] (s t : Finset α) (f : α → Nat) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private theorem nat_sum_biUnion_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (g : α → Finset β) (f : β → Nat) :
    (∑ x ∈ S.biUnion g, f x) ≤ ∑ a ∈ S, ∑ x ∈ g a, f x := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact le_trans (nat_sum_union_le (g a) (S.biUnion g) f) (Nat.add_le_add_left ih _)

private theorem threshold_slack_mul_le {k b d s : Nat} (hk : 3 ≤ k) (_hd : 1 ≤ d)
    (hb : 2 * b < d * (k - 2)) :
    b * s ≤ d * ((k - 1) * s - kcnfThreshold b d k s) := by
  have hk21 : k - 2 ≤ k - 1 := by omega
  have hdk : d * (k - 2) ≤ d * (k - 1) := Nat.mul_le_mul_left d hk21
  have hbd : b ≤ d * (k - 1) := by omega
  dsimp only [kcnfThreshold]
  have h1 : d * (((d * (k - 1) - b) * s) / d) ≤ (d * (k - 1) - b) * s :=
    Nat.mul_div_le _ d
  have hle_prod : ((d * (k - 1) - b) * s) ≤ d * (k - 1) * s :=
    Nat.mul_le_mul_right s (Nat.sub_le _ _)
  have hmul_sub : d * ((k - 1) * s - ((d * (k - 1) - b) * s) / d) =
      d * (k - 1) * s - d * (((d * (k - 1) - b) * s) / d) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_assoc]
  have hsub2 : d * (k - 1) * s - (d * (k - 1) - b) * s = b * s := by
    rw [← Nat.sub_mul, Nat.sub_sub_self hbd]
  omega

private theorem threshold_le_k_mul (k b d s : Nat) :
    kcnfThreshold b d k s ≤ (k - 1) * s := by
  dsimp only [kcnfThreshold]
  by_cases hd : d = 0
  · subst hd; simp
  · have hd1 : 0 < d := Nat.pos_of_ne_zero hd
    exact (Nat.div_le_iff_le_mul_add_pred hd1).mpr (by
      calc (d * (k - 1) - b) * s ≤ (d * (k - 1)) * s := Nat.mul_le_mul_right s (Nat.sub_le _ _)
        _ = d * ((k - 1) * s) := Nat.mul_assoc d (k - 1) s
        _ ≤ d * ((k - 1) * s) + (d - 1) := Nat.le_add_right _ _)

private theorem pad_subset_card {α : Type} [DecidableEq α] (U A : Finset α)
    (hA : A ⊆ U) (t : Nat) (ht1 : A.card ≤ t) (ht2 : t ≤ U.card) :
    ∃ W : Finset α, A ⊆ W ∧ W ⊆ U ∧ W.card = t := by
  classical
  have hdiff : t - A.card ≤ (U \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨A ∪ B, Finset.subset_union_left, Finset.union_subset hA
    (Finset.Subset.trans hBsub Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
  rw [Finset.card_union_of_disjoint hdisj, hBcard]
  omega

private noncomputable def badSliceKCNFs (n k m b d s : Nat) : Finset (KCNF n k m) := by
  classical
  exact (Finset.univ : Finset (KCNF n k m)).filter (fun F =>
    ∃ I : Finset (Fin m), I.card = s ∧
      (kcnfSetVars F I).card ≤ kcnfThreshold b d k s)

private theorem badSliceKCNFs_card_bound {n k m Δ b d s : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hm : m ≤ Δ * n)
    (_hd1 : 1 ≤ d) (_hb : 2 * b < d * (k - 2))
    (hs1 : 1 ≤ s) (hkr : k * s ≤ n) :
    (badSliceKCNFs n k m b d s).card * n ^ ((k - 1) * s - kcnfThreshold b d k s) ≤
      (expConcBase k * Δ) ^ s * s ^ ((k - 1) * s - kcnfThreshold b d k s) *
        Fintype.card (KCNF n k m) := by
  classical
  let w : Nat := kcnfThreshold b d k s
  let e : Nat := (k - 1) * s - w
  have hw_le_km1 : w ≤ (k - 1) * s := threshold_le_k_mul k b d s
  have hw_le_n : w ≤ n := by
    have : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hsub : badSliceKCNFs n k m b d s ⊆
      ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion (fun I =>
        ((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
          (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W))) := by
    intro F hF
    simp only [badSliceKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    rcases hF with ⟨I, hIcard, hVars⟩
    have hVars_le_w : (kcnfSetVars F I).card ≤ w := hVars
    obtain ⟨W, hsubW, _, hWcard⟩ := pad_subset_card (Finset.univ : Finset (Fin n))
      (kcnfSetVars F I) (Finset.subset_univ _) w hVars_le_w (by simpa using hw_le_n)
    refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hWcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubW⟩
  have hcard_union : (badSliceKCNFs n k m b d s).card * n ^ (k * s) ≤
      Nat.choose m s * Nat.choose n w * w ^ (k * s) * Fintype.card (KCNF n k m) := by
    have h1 := Finset.card_le_card hsub
    have h2 : (((Finset.univ : Finset (Fin m)).powersetCard s).biUnion (fun I =>
        ((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
          (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)))).card *
          n ^ (k * s) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card *
              n ^ (k * s) := by
      have hb1' : (((Finset.univ : Finset (Fin m)).powersetCard s).biUnion (fun I =>
          ((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
            (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)))).card ≤
          ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            (((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
              (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W))).card :=
        Finset.card_biUnion_le
      have hb2' : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          (((Finset.univ : Finset (Fin n)).powersetCard w).biUnion (fun W =>
            (Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W))).card ≤
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card :=
        fun I _ => Finset.card_biUnion_le
      have htot := le_trans hb1' (Finset.sum_le_sum hb2')
      have hmul := Nat.mul_le_mul_right (n ^ (k * s)) htot
      simpa only [Finset.sum_mul] using hmul
    refine le_trans (Nat.mul_le_mul_right (n ^ (k * s)) h1) (le_trans h2 ?_)
    refine le_of_eq ?_
    have hterm : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
          ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card *
            n ^ (k * s) =
          w ^ (k * s) * Fintype.card (KCNF n k m) := by
      intro I hI W hW
      have hIc : I.card = s := (Finset.mem_powersetCard.mp hI).2
      have hWc : W.card = w := (Finset.mem_powersetCard.mp hW).2
      rw [← hIc, ← hWc]
      exact card_kcnf_setVars_subset_mul_pow I W
    calc ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfSetVars F I ⊆ W)).card *
              n ^ (k * s)
        = ∑ _I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ _W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
              w ^ (k * s) * Fintype.card (KCNF n k m) := by
          refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun W hW => hterm I hI W hW
      _ = ((Finset.univ : Finset (Fin m)).powersetCard s).card *
            (((Finset.univ : Finset (Fin n)).powersetCard w).card *
              (w ^ (k * s) * Fintype.card (KCNF n k m))) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose m s * Nat.choose n w * w ^ (k * s) * Fintype.card (KCNF n k m) := by
          rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin]
          ring
  have hks_split : k * s = w + (s + e) := by
    dsimp only [e]
    have hmul : k * s = (k - 1) * s + s := by
      calc k * s = (k - 1 + 1) * s := by congr 1; omega
        _ = (k - 1) * s + s := by ring
    omega
  have hmul_ss :
      (badSliceKCNFs n k m b d s).card * (s ^ s * n ^ w) * n ^ (s + e) ≤
        ((3 * m) ^ s * (3 * n) ^ w * w ^ (s + e)) * Fintype.card (KCNF n k m) := by
    have hchoose1 := choose_mul_self_pow_le m s
    have hchoose2 := choose_mul_self_pow_le n w
    have hL : (badSliceKCNFs n k m b d s).card * (s ^ s * n ^ w) * n ^ (s + e) =
        ((badSliceKCNFs n k m b d s).card * n ^ (k * s)) * s ^ s := by
      rw [hks_split, Nat.pow_add]
      ring
    have hR : (Nat.choose m s * Nat.choose n w * w ^ (k * s) * Fintype.card (KCNF n k m)) * s ^ s ≤
        ((3 * m) ^ s * (3 * n) ^ w * w ^ (s + e)) * Fintype.card (KCNF n k m) := by
      calc (Nat.choose m s * Nat.choose n w * w ^ (k * s) * Fintype.card (KCNF n k m)) * s ^ s
          = (Nat.choose m s * s ^ s) * (Nat.choose n w * w ^ w) * w ^ (s + e) *
              Fintype.card (KCNF n k m) := by
            rw [hks_split, Nat.pow_add]
            ring
        _ ≤ (3 * m) ^ s * (3 * n) ^ w * w ^ (s + e) * Fintype.card (KCNF n k m) := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hchoose1 hchoose2))
    exact le_trans (by rw [hL]; exact Nat.mul_le_mul_right (s ^ s) hcard_union) hR
  have hw_pow : w ^ (s + e) ≤ ((k - 1) * s) ^ (s + e) := Nat.pow_le_pow_left hw_le_km1 (s + e)
  have hm_pow : (3 * m) ^ s ≤ (3 * Δ) ^ s * n ^ s := by
    calc (3 * m) ^ s ≤ (3 * (Δ * n)) ^ s := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hm) s
      _ = (3 * Δ) ^ s * n ^ s := by rw [← Nat.mul_assoc, Nat.mul_pow]
  have hrhs2 : ((3 * m) ^ s * (3 * n) ^ w * w ^ (s + e)) * Fintype.card (KCNF n k m) ≤
      (expConcBase k * Δ) ^ s * s ^ e * Fintype.card (KCNF n k m) * (s ^ s * n ^ w) * n ^ s := by
    have hse_le_ks : s + e ≤ k * s := by
      have hkm1 : k * s = (k - 1) * s + s := by
        calc k * s = (k - 1 + 1) * s := by congr 1; omega
          _ = (k - 1) * s + s := by ring
      dsimp only [e]
      omega
    have hk_pow : (k - 1) ^ (s + e) ≤ (k - 1) ^ (k * s) :=
      Nat.pow_le_pow_right (by omega) hse_le_ks
    have h3w_pow : 3 ^ w ≤ 3 ^ (k * s) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      have : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
      omega
    calc ((3 * m) ^ s * (3 * n) ^ w * w ^ (s + e)) * Fintype.card (KCNF n k m)
        ≤ ((3 * Δ) ^ s * n ^ s * (3 ^ w * n ^ w) * ((k - 1) * s) ^ (s + e)) *
            Fintype.card (KCNF n k m) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.mul_pow 3 n w]
          exact Nat.mul_le_mul (Nat.mul_le_mul hm_pow (le_refl _)) hw_pow
      _ = ((3 * Δ) ^ s * 3 ^ w * (k - 1) ^ (s + e) * s ^ e * Fintype.card (KCNF n k m)) *
            (s ^ s * n ^ w) * n ^ s := by
          rw [Nat.mul_pow (k - 1) s (s + e), Nat.pow_add s s e]
          ring
      _ ≤ ((3 * Δ) ^ s * 3 ^ (k * s) * (k - 1) ^ (k * s) * s ^ e * Fintype.card (KCNF n k m)) *
            (s ^ s * n ^ w) * n ^ s := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ ?_)))
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h3w_pow) hk_pow
      _ = (expConcBase k * Δ) ^ s * s ^ e * Fintype.card (KCNF n k m) * (s ^ s * n ^ w) * n ^ s := by
          dsimp only [expConcBase]
          have h1 : (3 * 3 ^ k * (k - 1) ^ k * Δ) ^ s =
              (3 * Δ) ^ s * 3 ^ (k * s) * (k - 1) ^ (k * s) := by
            rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow]
            ring
          rw [h1]
  have hs_pos : 0 < s := by omega
  have hn_pos : 0 < n := by omega
  have hpos_sn : 0 < s ^ s * n ^ w := Nat.mul_pos (Nat.pow_pos hs_pos) (Nat.pow_pos hn_pos)
  have hpos_ns : 0 < n ^ s := Nat.pow_pos hn_pos
  have hcombined : ((badSliceKCNFs n k m b d s).card * n ^ e) * (s ^ s * n ^ w) * n ^ s ≤
      ((expConcBase k * Δ) ^ s * s ^ e * Fintype.card (KCNF n k m)) * (s ^ s * n ^ w) * n ^ s := by
    have hL : ((badSliceKCNFs n k m b d s).card * n ^ e) * (s ^ s * n ^ w) * n ^ s =
        (badSliceKCNFs n k m b d s).card * (s ^ s * n ^ w) * n ^ (s + e) := by
      rw [Nat.pow_add]
      ring
    rw [hL]
    exact le_trans hmul_ss hrhs2
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hcombined hpos_ns) hpos_sn

private theorem card_badVertexExpKCNFs_le_sum {n k m r b d : Nat} :
    (badVertexExpKCNFs n k m r b d).card ≤
      ∑ s ∈ Finset.Icc 1 r, (badSliceKCNFs n k m b d s).card := by
  classical
  have hsub : badVertexExpKCNFs n k m r b d ⊆
      (Finset.Icc 1 r).biUnion (badSliceKCNFs n k m b d) := by
    intro F hF
    simp only [badVertexExpKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    rcases hF with ⟨I, hI1, hIr, hVars⟩
    refine Finset.mem_biUnion.mpr ⟨I.card, Finset.mem_Icc.mpr ⟨hI1, hIr⟩, ?_⟩
    simp only [badSliceKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨I, rfl, hVars⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

private theorem geom_sum_two_pow_le {B : Nat} (f : Nat → Nat) (C : Nat)
    (hf : ∀ t : Nat, t < B → f t * 2 ^ t ≤ C) :
    (∑ t ∈ Finset.range B, f t) ≤ 2 * C := by
  have hmul : (∑ t ∈ Finset.range B, f t) * 2 ^ B ≤ 2 * C * 2 ^ B := by
    calc (∑ t ∈ Finset.range B, f t) * 2 ^ B
        = ∑ t ∈ Finset.range B, f t * 2 ^ B := by rw [Finset.sum_mul]
      _ ≤ ∑ t ∈ Finset.range B, C * 2 ^ (B - t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htB : t < B := Finset.mem_range.mp ht
          have hsub : B = t + (B - t) := (Nat.add_sub_of_le htB.le).symm
          calc f t * 2 ^ B = f t * 2 ^ (t + (B - t)) := by rw [← hsub]
            _ = (f t * 2 ^ t) * 2 ^ (B - t) := by rw [Nat.pow_add]; ring
            _ ≤ C * 2 ^ (B - t) := Nat.mul_le_mul_right _ (hf t htB)
      _ = C * ∑ t ∈ Finset.range B, 2 ^ (B - t) := by rw [← Finset.mul_sum]
      _ ≤ C * (2 * 2 ^ B) := by
          refine Nat.mul_le_mul_left C ?_
          clear * -
          induction B with
          | zero => simp
          | succ B ih =>
              rw [Finset.sum_range_succ']
              have hshift : ∀ t ∈ Finset.range B, 2 ^ (B + 1 - (t + 1)) = 2 ^ (B - t) := by
                intro t _
                congr 1
                omega
              rw [Finset.sum_congr rfl hshift, Nat.sub_zero, Nat.pow_succ]
              omega
      _ = 2 * C * 2 ^ B := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 2))

/-- **Parametric First-Moment Concentration (`badVertexExpKCNFs_card_parametric`):**
for any `3 ≤ k`, `1 ≤ n`, `1 ≤ Δ`, `m ≤ Δ * n`, rational boundary slack `2 * b < d * (k - 2)`,
failure threshold denominator `2 ≤ T`, and expansion radius `r` satisfying
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b` and `k * r ≤ n`, the fraction of `KCNF n k m`
failing `(r, kcnfThreshold b d k)`-vertex expansion is at most `(3 * d) / T`. -/
theorem badVertexExpKCNFs_card_parametric {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hm : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hT : 2 ≤ T) (hkr : k * r ≤ n)
    (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (badVertexExpKCNFs n k m r b d).card * T ≤ 3 * d * Fintype.card (KCNF n k m) := by
  let N0 : Nat := Fintype.card (KCNF n k m)
  have hslice_T : ∀ s ∈ Finset.Icc 1 r,
      (badSliceKCNFs n k m b d s).card * T ^ ((k - 1) * s - kcnfThreshold b d k s) ≤ N0 := by
    intro s hs
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.mp hs
    let e : Nat := (k - 1) * s - kcnfThreshold b d k s
    have hraw := badSliceKCNFs_card_bound (n := n) (k := k) (m := m) (Δ := Δ) (b := b) (d := d)
      (s := s) hk hn hm hd1 hb hs1 (le_trans (Nat.mul_le_mul_left k hsr) hkr)
    change (badSliceKCNFs n k m b d s).card * n ^ e ≤
      (expConcBase k * Δ) ^ s * s ^ e * N0 at hraw
    have hbs_le : b * s ≤ d * e := threshold_slack_mul_le hk hd1 hb
    have hK_ge1 : 1 ≤ expConcBase k * Δ := by
      have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      have h2 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
      dsimp only [expConcBase]
      exact Nat.mul_pos (by nlinarith) hΔ
    have hpow_b : ((badSliceKCNFs n k m b d s).card * T ^ e) ^ b * n ^ (b * e) ≤
        N0 ^ b * n ^ (b * e) := by
      calc ((badSliceKCNFs n k m b d s).card * T ^ e) ^ b * n ^ (b * e)
          = T ^ (b * e) * ((badSliceKCNFs n k m b d s).card * n ^ e) ^ b := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
            ring
        _ ≤ T ^ (b * e) * ((expConcBase k * Δ) ^ s * s ^ e * N0) ^ b :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hraw b)
        _ = (T ^ b) ^ e * (expConcBase k * Δ) ^ (b * s) * (s ^ b) ^ e * N0 ^ b := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
              ← Nat.pow_mul]
            ring
        _ ≤ (T ^ b) ^ e * (expConcBase k * Δ) ^ (d * e) * (r ^ b) ^ e * N0 ^ b := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left
              (Nat.pow_le_pow_left hsr b) e))
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK_ge1 hbs_le)
        _ = (T ^ b * (expConcBase k * Δ) ^ d * r ^ b) ^ e * N0 ^ b := by
            have h1 : (expConcBase k * Δ) ^ (d * e) = ((expConcBase k * Δ) ^ d) ^ e :=
              Nat.pow_mul (expConcBase k * Δ) d e
            rw [h1, ← Nat.mul_pow, ← Nat.mul_pow]
        _ ≤ (n ^ b) ^ e * N0 ^ b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr_cond e)
        _ = N0 ^ b * n ^ (b * e) := by rw [← Nat.pow_mul]; ring
    have hn_pos : 0 < n := by omega
    have hpow_b' : ((badSliceKCNFs n k m b d s).card * T ^ e) ^ b ≤ N0 ^ b :=
      Nat.le_of_mul_le_mul_right hpow_b (Nat.pow_pos hn_pos)
    by_contra hlt
    have hgt : N0 < (badSliceKCNFs n k m b d s).card * T ^ e := Nat.lt_of_not_ge hlt
    have hb_ne : b ≠ 0 := by omega
    exact absurd (Nat.pow_lt_pow_left hgt hb_ne) (Nat.not_lt_of_ge hpow_b')
  have h1_lt_d : (∑ s ∈ Finset.Icc 1 (min r (d - 1)), (badSliceKCNFs n k m b d s).card) * T ≤
      d * N0 := by
    rw [Finset.sum_mul]
    calc ∑ s ∈ Finset.Icc 1 (min r (d - 1)), (badSliceKCNFs n k m b d s).card * T
        ≤ ∑ _s ∈ Finset.Icc 1 (min r (d - 1)), N0 := by
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hs
          have hsr : s ≤ r := le_trans hsm (min_le_left _ _)
          have hse := hslice_T s (Finset.mem_Icc.mpr ⟨hs1, hsr⟩)
          have he1 : 1 ≤ (k - 1) * s - kcnfThreshold b d k s := by
            have hbs := threshold_slack_mul_le (k := k) (b := b) (d := d) (s := s) hk hd1 hb
            have : 1 ≤ b * s := Nat.mul_pos hb1 hs1
            by_contra h0
            have h0' : (k - 1) * s - kcnfThreshold b d k s = 0 := by omega
            rw [h0', Nat.mul_zero] at hbs
            omega
          calc (badSliceKCNFs n k m b d s).card * T
              ≤ (badSliceKCNFs n k m b d s).card * T ^ ((k - 1) * s - kcnfThreshold b d k s) := by
                exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) T)
            _ ≤ N0 := hse
      _ = (Finset.Icc 1 (min r (d - 1))).card * N0 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d * N0 := by
          refine Nat.mul_le_mul_right N0 ?_
          rw [Nat.card_Icc]
          omega
  let B : Nat := r / d
  let bucket : Nat → Nat := fun u =>
    ∑ s ∈ (Finset.Icc d r).filter (fun s => s / d = u + 1), (badSliceKCNFs n k m b d s).card
  have hge_d : (∑ s ∈ Finset.Icc d r, (badSliceKCNFs n k m b d s).card) * T ≤ 2 * d * N0 := by
    have hsplit_sum : (∑ s ∈ Finset.Icc d r, (badSliceKCNFs n k m b d s).card) ≤
        ∑ u ∈ Finset.range B, bucket u := by
      have hmap : Finset.Icc d r ⊆
          (Finset.range B).biUnion (fun u => (Finset.Icc d r).filter (fun s => s / d = u + 1)) := by
        intro s hs
        obtain ⟨hsd, hsr⟩ := Finset.mem_Icc.mp hs
        have hsd1 : 1 ≤ s / d := Nat.div_pos hsd hd1
        have hdiv : s / d ≤ r / d := Nat.div_le_div_right hsr
        refine Finset.mem_biUnion.mpr ⟨s / d - 1, Finset.mem_range.mpr (by dsimp only [B]; omega),
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsd, hsr⟩, by omega⟩⟩
      exact le_trans (Finset.sum_le_sum_of_subset hmap) (nat_sum_biUnion_le _ _ _)
    have hbucket_bound : ∀ u : Nat, u < B → (bucket u * T) * 2 ^ u ≤ d * N0 := by
      intro u _
      have hterm_le : ∀ s ∈ (Finset.Icc d r).filter (fun s => s / d = u + 1),
          (badSliceKCNFs n k m b d s).card * T * 2 ^ u ≤ N0 := by
        intro s hs
        have hmem := Finset.mem_filter.mp hs
        have hsI := Finset.mem_Icc.mp hmem.1
        have hsd : s / d = u + 1 := hmem.2
        have hs1 : 1 ≤ s := le_trans hd1 hsI.1
        have hse := hslice_T s (Finset.mem_Icc.mpr ⟨hs1, hsI.2⟩)
        have he_ge_t : u + 1 ≤ (k - 1) * s - kcnfThreshold b d k s := by
          have hbs := threshold_slack_mul_le (k := k) (b := b) (d := d) (s := s) hk hd1 hb
          have hdt : d * (u + 1) ≤ s := by rw [← hsd]; exact Nat.mul_div_le s d
          have hdt_b : d * (u + 1) ≤ d * ((k - 1) * s - kcnfThreshold b d k s) :=
            le_trans hdt (le_trans (Nat.le_mul_of_pos_left s hb1) hbs)
          exact Nat.le_of_mul_le_mul_left hdt_b hd1
        have hT_pow : T * 2 ^ u ≤ T ^ ((k - 1) * s - kcnfThreshold b d k s) := by
          calc T * 2 ^ u ≤ T * T ^ u := Nat.mul_le_mul_left T (Nat.pow_le_pow_left hT u)
            _ = T ^ (u + 1) := by rw [Nat.pow_succ]; ring
            _ ≤ T ^ ((k - 1) * s - kcnfThreshold b d k s) := Nat.pow_le_pow_right (by omega) he_ge_t
        calc (badSliceKCNFs n k m b d s).card * T * 2 ^ u
            = (badSliceKCNFs n k m b d s).card * (T * 2 ^ u) := Nat.mul_assoc _ _ _
          _ ≤ (badSliceKCNFs n k m b d s).card * T ^ ((k - 1) * s - kcnfThreshold b d k s) :=
              Nat.mul_le_mul_left _ hT_pow
          _ ≤ N0 := hse
      have hcount : ((Finset.Icc d r).filter (fun s => s / d = u + 1)).card ≤ d := by
        have hsub : (Finset.Icc d r).filter (fun s => s / d = u + 1) ⊆
            Finset.Ico (d * (u + 1)) (d * (u + 2)) := by
          intro s hs
          have hsdiv := (Finset.mem_filter.mp hs).2
          rw [Finset.mem_Ico]
          refine ⟨by rw [← hsdiv]; exact Nat.mul_div_le s d, ?_⟩
          calc s < s / d * d + d := Nat.lt_div_mul_add hd1
            _ = d * (u + 1) + d := by rw [hsdiv, Nat.mul_comm]
            _ = d * (u + 2) := by ring
        have hico : (Finset.Ico (d * (u + 1)) (d * (u + 2))).card = d := by
          rw [Nat.card_Ico]
          have hadd : d * (u + 2) = d * (u + 1) + d := by ring
          rw [hadd, Nat.add_sub_cancel_left]
        exact le_trans (Finset.card_le_card hsub) hico.le
      calc bucket u * T * 2 ^ u
          = ∑ s ∈ (Finset.Icc d r).filter (fun s => s / d = u + 1),
              (badSliceKCNFs n k m b d s).card * T * 2 ^ u := by
            dsimp only [bucket]; rw [Finset.sum_mul, Finset.sum_mul]
        _ ≤ ∑ _s ∈ (Finset.Icc d r).filter (fun s => s / d = u + 1), N0 := Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc d r).filter (fun s => s / d = u + 1)).card * N0 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ d * N0 := Nat.mul_le_mul_right N0 hcount
    have hgeom : (∑ u ∈ Finset.range B, bucket u * T) ≤ 2 * (d * N0) :=
      geom_sum_two_pow_le (fun u => bucket u * T) (d * N0) hbucket_bound
    calc (∑ s ∈ Finset.Icc d r, (badSliceKCNFs n k m b d s).card) * T
        ≤ (∑ u ∈ Finset.range B, bucket u) * T := Nat.mul_le_mul_right T hsplit_sum
      _ = ∑ u ∈ Finset.range B, bucket u * T := Finset.sum_mul _ _ _
      _ ≤ 2 * (d * N0) := hgeom
      _ = 2 * d * N0 := by ring
  have hcover : Finset.Icc 1 r ⊆ Finset.Icc 1 (min r (d - 1)) ∪ Finset.Icc d r := by
    intro s hs
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.mp hs
    by_cases hlt : s ≤ d - 1
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hs1, le_min hsr hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hsr⟩)
  have hsum_split : (∑ s ∈ Finset.Icc 1 r, (badSliceKCNFs n k m b d s).card) ≤
      (∑ s ∈ Finset.Icc 1 (min r (d - 1)), (badSliceKCNFs n k m b d s).card) +
        (∑ s ∈ Finset.Icc d r, (badSliceKCNFs n k m b d s).card) :=
    le_trans (Finset.sum_le_sum_of_subset hcover) (nat_sum_union_le _ _ _)
  calc (badVertexExpKCNFs n k m r b d).card * T
      ≤ (∑ s ∈ Finset.Icc 1 r, (badSliceKCNFs n k m b d s).card) * T :=
        Nat.mul_le_mul_right T card_badVertexExpKCNFs_le_sum
    _ ≤ ((∑ s ∈ Finset.Icc 1 (min r (d - 1)), (badSliceKCNFs n k m b d s).card) +
          (∑ s ∈ Finset.Icc d r, (badSliceKCNFs n k m b d s).card)) * T :=
        Nat.mul_le_mul_right T hsum_split
    _ = (∑ s ∈ Finset.Icc 1 (min r (d - 1)), (badSliceKCNFs n k m b d s).card) * T +
          (∑ s ∈ Finset.Icc d r, (badSliceKCNFs n k m b d s).card) * T := Nat.add_mul _ _ _
    _ ≤ d * N0 + 2 * d * N0 := Nat.add_le_add h1_lt_d hge_d
    _ = 3 * d * N0 := by ring

private theorem two_pow_ge_poly_shift (x : Nat) (hx : 32 ≤ x) :
    1024 * (x + 1) ^ 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
      have hsq : (x + 2) ^ 2 ≤ 2 * (x + 1) ^ 2 := by nlinarith
      calc 1024 * (x + 1 + 1) ^ 2
          = 1024 * (x + 2) ^ 2 := by ring_nf
        _ ≤ 1024 * (2 * (x + 1) ^ 2) := Nat.mul_le_mul_left 1024 hsq
        _ = 2 * (1024 * (x + 1) ^ 2) := by ring
        _ ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (x + 1) := by rw [Nat.pow_succ]; ring

private theorem sixteen_mul_le_two_pow_sqrt_div8 (n : Nat) (hn : 65536 ≤ n) :
    16 * n ≤ 2 ^ (Nat.sqrt n / 8) := by
  set x : Nat := Nat.sqrt n / 8
  have hsqrt_ge : 256 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    norm_num
    exact hn
  have hx : 32 ≤ x := by dsimp only [x]; omega
  have hlt : n < (Nat.sqrt n + 1) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.lt_succ_sqrt n
  have hsqrt_le : Nat.sqrt n + 1 ≤ 8 * (x + 1) := by dsimp only [x]; omega
  have hn_lt : 16 * n ≤ 1024 * (x + 1) ^ 2 := by
    have hsq : (Nat.sqrt n + 1) ^ 2 ≤ (8 * (x + 1)) ^ 2 := Nat.pow_le_pow_left hsqrt_le 2
    calc 16 * n ≤ 16 * (Nat.sqrt n + 1) ^ 2 := Nat.mul_le_mul_left 16 hlt.le
      _ ≤ 16 * (8 * (x + 1)) ^ 2 := Nat.mul_le_mul_left 16 hsq
      _ = 1024 * (x + 1) ^ 2 := by ring
  exact le_trans hn_lt (two_pow_ge_poly_shift x hx)

private theorem expM0_ge_one {k Δ : Nat} (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) :
    k ≤ 2 * expM0 k Δ := by
  have hk3 : k ≤ 3 ^ k := by
    clear * - hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [Nat.pow_succ']; omega
  have hbase : k ≤ expConcBase k * Δ := by
    have hk1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    dsimp only [expConcBase]
    calc k ≤ 3 ^ k := hk3
      _ = 1 * 3 ^ k * 1 * 1 := by ring
      _ ≤ 3 * 3 ^ k * (k - 1) ^ k * Δ :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (3 ^ k) (by omega)) hk1) hΔ
  have hM0 : expConcBase k * Δ ≤ expM0 k Δ :=
    Nat.le_self_pow (by omega) (expConcBase k * Δ)
  omega

/-- **Sharp Linear-Density `O(1 / n)` Concentration (`badVertexExpKCNFs_card_linear_O_inv_n`):**
for all `3 ≤ k`, `1 ≤ n`, `1 ≤ Δ`, `m ≤ Δ * n`, at `b = 1, d = 8` and linear radius
`r = n / (2 * expM0 k Δ)`, the fraction of `KCNF n k m` failing `(r, kcnfThreshold 1 8 k)`-vertex
expansion is at most `expBadConst k Δ / n`. -/
theorem badVertexExpKCNFs_card_linear_O_inv_n {n k m Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hm : m ≤ Δ * n) :
    (badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * n ≤
      expBadConst k Δ * Fintype.card (KCNF n k m) := by
  let N0 : Nat := Fintype.card (KCNF n k m)
  let r : Nat := expLinRadius k Δ n
  by_cases hn_big : n < 65536
  · have hle : (badVertexExpKCNFs n k m r 1 8).card ≤ N0 := by
      have := Finset.card_le_univ (badVertexExpKCNFs n k m r 1 8)
      simpa [N0] using this
    calc (badVertexExpKCNFs n k m r 1 8).card * n
        ≤ N0 * 65536 := Nat.mul_le_mul hle hn_big.le
      _ ≤ expBadConst k Δ * N0 := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right N0 (le_max_right _ 65536)
  · have hn65 : 65536 ≤ n := Nat.le_of_not_lt hn_big
    let M0 : Nat := expM0 k Δ
    have hkr : k * r ≤ n := by
      have hk2m : k ≤ 2 * M0 := expM0_ge_one hk hΔ
      calc k * r ≤ (2 * M0) * (n / (2 * M0)) := Nat.mul_le_mul_right r hk2m
        _ ≤ n := Nat.mul_div_le n (2 * M0)
    have h2M0r : 2 * M0 * r ≤ n := Nat.mul_div_le n (2 * M0)
    have hM01 : 1 ≤ M0 := by
      have hk2 : k ≤ 2 * M0 := expM0_ge_one hk hΔ
      omega
    have hb18 : 2 * 1 < 8 * (k - 2) := by omega
    have hslice_base : ∀ s ∈ Finset.Icc 1 r,
        (badSliceKCNFs n k m 1 8 s).card * n ^ ((k - 1) * s - kcnfThreshold 1 8 k s) ≤
          (M0 * s) ^ ((k - 1) * s - kcnfThreshold 1 8 k s) * N0 := by
      intro s hs
      obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.mp hs
      let e : Nat := (k - 1) * s - kcnfThreshold 1 8 k s
      have hraw := badSliceKCNFs_card_bound (n := n) (k := k) (m := m) (Δ := Δ) (b := 1) (d := 8)
        (s := s) hk hn hm (by omega) hb18 hs1 (le_trans (Nat.mul_le_mul_left k hsr) hkr)
      change (badSliceKCNFs n k m 1 8 s).card * n ^ e ≤
        (expConcBase k * Δ) ^ s * s ^ e * N0 at hraw
      have h8e : s ≤ 8 * e := by
        simpa [Nat.one_mul] using threshold_slack_mul_le (k := k) (b := 1) (d := 8) (s := s)
          hk (by omega) hb18
      have hM0_pow : (expConcBase k * Δ) ^ s ≤ M0 ^ e := by
        have hK1 : 1 ≤ expConcBase k * Δ := by
          have hk2 := expM0_ge_one hk hΔ
          dsimp only [M0, expM0] at hk2
          by_contra h0
          have h0' : expConcBase k * Δ = 0 := by omega
          rw [h0', Nat.zero_pow (by omega)] at hk2
          omega
        calc (expConcBase k * Δ) ^ s ≤ (expConcBase k * Δ) ^ (8 * e) :=
              Nat.pow_le_pow_right hK1 h8e
          _ = M0 ^ e := by dsimp only [M0, expM0]; rw [Nat.pow_mul]
      calc (badSliceKCNFs n k m 1 8 s).card * n ^ e
          ≤ (expConcBase k * Δ) ^ s * s ^ e * N0 := hraw
        _ ≤ M0 ^ e * s ^ e * N0 := Nat.mul_le_mul_right N0 (Nat.mul_le_mul_right (s ^ e) hM0_pow)
        _ = (M0 * s) ^ e * N0 := by rw [Nat.mul_pow M0 s e]
    -- Range 1: 1 ≤ s ≤ min r 15
    have hR1 : (∑ s ∈ Finset.Icc 1 (min r 15), (badSliceKCNFs n k m 1 8 s).card) * n ≤
        225 * M0 ^ 15 * N0 := by
      rw [Finset.sum_mul]
      calc ∑ s ∈ Finset.Icc 1 (min r 15), (badSliceKCNFs n k m 1 8 s).card * n
          ≤ ∑ _s ∈ Finset.Icc 1 (min r 15), 15 * M0 ^ 15 * N0 := by
            refine Finset.sum_le_sum fun s hs => ?_
            obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hs
            have hsr : s ≤ r := le_trans hsm (min_le_left _ _)
            have hs15 : s ≤ 15 := le_trans hsm (min_le_right _ _)
            have hsn : s ≤ n := le_trans hsr (le_trans (Nat.le_mul_of_pos_left r (by omega)) h2M0r)
            have hsb := hslice_base s (Finset.mem_Icc.mpr ⟨hs1, hsr⟩)
            let e : Nat := (k - 1) * s - kcnfThreshold 1 8 k s
            have he1 : 1 ≤ e := by
              have h8e := threshold_slack_mul_le (k := k) (b := 1) (d := 8) (s := s) hk (by omega) hb18
              dsimp only [e]
              omega
            have he_le_s : e ≤ s := by
              dsimp only [e]
              have hk2 : ((k - 2) * s) * 8 ≤ (8 * (k - 1) - 1) * s := by
                have h8k : 8 * (k - 2) ≤ 8 * (k - 1) - 1 := by omega
                calc ((k - 2) * s) * 8 = (8 * (k - 2)) * s := by ring
                  _ ≤ (8 * (k - 1) - 1) * s := Nat.mul_le_mul_right s h8k
              have hle_w : (k - 2) * s ≤ kcnfThreshold 1 8 k s := by
                dsimp only [kcnfThreshold]
                exact (Nat.le_div_iff_mul_le (by omega)).mpr hk2
              have hsub_s : (k - 1) * s - (k - 2) * s = s := by
                rw [← Nat.sub_mul]
                have hk12 : k - 1 - (k - 2) = 1 := by omega
                rw [hk12, Nat.one_mul]
              omega
            have hsn_pow : s ^ e * n ≤ s * n ^ e := by
              have hsub : e = (e - 1) + 1 := (Nat.sub_add_cancel he1).symm
              calc s ^ e * n = (s ^ (e - 1) * s) * n := by nth_rw 1 [hsub]; rw [Nat.pow_succ]
                _ = s * (s ^ (e - 1) * n) := by ring
                _ ≤ s * (n ^ (e - 1) * n) := Nat.mul_le_mul_left s
                    (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hsn (e - 1)))
                _ = s * n ^ e := by nth_rw 2 [hsub]; rw [Nat.pow_succ]
            have hmul_ne : ((badSliceKCNFs n k m 1 8 s).card * n) * n ^ e ≤
                (15 * M0 ^ 15 * N0) * n ^ e := by
              calc ((badSliceKCNFs n k m 1 8 s).card * n) * n ^ e
                  = ((badSliceKCNFs n k m 1 8 s).card * n ^ e) * n := by ring
                _ ≤ ((M0 * s) ^ e * N0) * n := Nat.mul_le_mul_right n hsb
                _ = M0 ^ e * (s ^ e * n) * N0 := by rw [Nat.mul_pow]; ring
                _ ≤ M0 ^ 15 * (s * n ^ e) * N0 := Nat.mul_le_mul_right N0
                    (Nat.mul_le_mul (Nat.pow_le_pow_right hM01 (le_trans he_le_s hs15)) hsn_pow)
                _ ≤ (15 * M0 ^ 15 * N0) * n ^ e := by
                    calc M0 ^ 15 * (s * n ^ e) * N0
                        = (s * M0 ^ 15 * N0) * n ^ e := by ring
                      _ ≤ (15 * M0 ^ 15 * N0) * n ^ e := Nat.mul_le_mul_right _
                          (Nat.mul_le_mul_right N0 (Nat.mul_le_mul_right _ hs15))
            exact Nat.le_of_mul_le_mul_right hmul_ne (Nat.pow_pos (by omega : 0 < n))
        _ = (Finset.Icc 1 (min r 15)).card * (15 * M0 ^ 15 * N0) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 15 * (15 * M0 ^ 15 * N0) := by
            refine Nat.mul_le_mul_right _ ?_
            rw [Nat.card_Icc]
            omega
        _ = 225 * M0 ^ 15 * N0 := by ring
    -- Range 2: 16 ≤ s ≤ min r (Nat.sqrt n)
    let r2 : Nat := min r (Nat.sqrt n)
    let B2 : Nat := r2 / 8 + 1
    let buck2 : Nat → Nat := fun t =>
      ∑ s ∈ (Finset.Icc 16 r2).filter (fun s => s / 8 - 2 = t), (badSliceKCNFs n k m 1 8 s).card
    have hR2 : (∑ s ∈ Finset.Icc 16 r2, (badSliceKCNFs n k m 1 8 s).card) * n ≤
        16 * M0 ^ 2 * N0 := by
      have hsplit2 : (∑ s ∈ Finset.Icc 16 r2, (badSliceKCNFs n k m 1 8 s).card) ≤
          ∑ t ∈ Finset.range B2, buck2 t := by
        have hmap : Finset.Icc 16 r2 ⊆
            (Finset.range B2).biUnion (fun t =>
              (Finset.Icc 16 r2).filter (fun s => s / 8 - 2 = t)) := by
          intro s hs
          have hsr2 : s ≤ r2 := (Finset.mem_Icc.mp hs).2
          have hdiv : s / 8 - 2 < B2 := by
            have : s / 8 ≤ r2 / 8 := Nat.div_le_div_right hsr2
            dsimp only [B2]
            omega
          exact Finset.mem_biUnion.mpr ⟨s / 8 - 2, Finset.mem_range.mpr hdiv,
            Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
        exact le_trans (Finset.sum_le_sum_of_subset hmap) (nat_sum_biUnion_le _ _ _)
      have hbuck2 : ∀ t : Nat, t < B2 → (buck2 t * n) * 2 ^ t ≤ 8 * M0 ^ 2 * N0 := by
        intro t _
        have hterm : ∀ s ∈ (Finset.Icc 16 r2).filter (fun s => s / 8 - 2 = t),
            (badSliceKCNFs n k m 1 8 s).card * n * 2 ^ t ≤ M0 ^ 2 * N0 := by
          intro s hs
          have hmem := Finset.mem_filter.mp hs
          have hsI := Finset.mem_Icc.mp hmem.1
          have hsd : s / 8 - 2 = t := hmem.2
          have hsr : s ≤ r := le_trans hsI.2 (min_le_left _ _)
          have hssqrt : s ≤ Nat.sqrt n := le_trans hsI.2 (min_le_right _ _)
          have hs1 : 1 ≤ s := by omega
          have hsb := hslice_base s (Finset.mem_Icc.mpr ⟨hs1, hsr⟩)
          let e : Nat := (k - 1) * s - kcnfThreshold 1 8 k s
          have h8e : s ≤ 8 * e := by
            simpa [Nat.one_mul] using threshold_slack_mul_le (k := k) (b := 1) (d := 8) (s := s)
              hk (by omega) hb18
          have he_ge_2 : 2 ≤ e := by dsimp only [e]; omega
          have ht_le_e2 : t ≤ e - 2 := by
            have hs8 : s / 8 ≤ e := by omega
            omega
          have h2M0s : 2 * M0 * s ≤ n := le_trans (Nat.mul_le_mul_left (2 * M0) hsr) h2M0r
          have hs2_n : s ^ 2 ≤ n := le_trans (Nat.pow_le_pow_left hssqrt 2)
            (by rw [Nat.pow_two]; exact Nat.sqrt_le n)
          have hmul_ne : ((badSliceKCNFs n k m 1 8 s).card * n * 2 ^ t) * n ^ e ≤
              (M0 ^ 2 * N0) * n ^ e := by
            have he_split : e = 2 + (e - 2) := (Nat.add_sub_of_le he_ge_2).symm
            have hepow : n ^ e = n * n ^ (e - 2) * n := by
              nth_rw 1 [he_split]
              rw [Nat.pow_add]
              ring
            calc ((badSliceKCNFs n k m 1 8 s).card * n * 2 ^ t) * n ^ e
                = ((badSliceKCNFs n k m 1 8 s).card * n ^ e) * (n * 2 ^ t) := by ring
              _ ≤ ((M0 * s) ^ e * N0) * (n * 2 ^ (e - 2)) :=
                  Nat.mul_le_mul hsb (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) ht_le_e2))
              _ = M0 ^ 2 * s ^ 2 * (2 * M0 * s) ^ (e - 2) * n * N0 := by
                  nth_rw 1 [he_split]
                  rw [Nat.pow_add, Nat.mul_pow M0 s 2]
                  have h2m : (2 * M0 * s) ^ (e - 2) = 2 ^ (e - 2) * (M0 * s) ^ (e - 2) := by
                    calc (2 * M0 * s) ^ (e - 2) = (2 * (M0 * s)) ^ (e - 2) := by ring_nf
                      _ = 2 ^ (e - 2) * (M0 * s) ^ (e - 2) := Nat.mul_pow 2 (M0 * s) (e - 2)
                  rw [h2m]
                  ring
              _ ≤ M0 ^ 2 * n * n ^ (e - 2) * n * N0 := by
                  refine Nat.mul_le_mul_right N0 (Nat.mul_le_mul_right n
                    (Nat.mul_le_mul (Nat.mul_le_mul_left (M0 ^ 2) hs2_n)
                      (Nat.pow_le_pow_left h2M0s (e - 2))))
              _ = (M0 ^ 2 * N0) * n ^ e := by rw [hepow]; ring
          exact Nat.le_of_mul_le_mul_right hmul_ne (Nat.pow_pos (by omega : 0 < n))
        have hcount : ((Finset.Icc 16 r2).filter (fun s => s / 8 - 2 = t)).card ≤ 8 := by
          have hsub : (Finset.Icc 16 r2).filter (fun s => s / 8 - 2 = t) ⊆
              Finset.Ico (8 * (t + 2)) (8 * (t + 3)) := by
            intro s hs
            have hmem := Finset.mem_filter.mp hs
            have hs16 := (Finset.mem_Icc.mp hmem.1).1
            have hsd : s / 8 - 2 = t := hmem.2
            have hsdiv : s / 8 = t + 2 := by omega
            rw [Finset.mem_Ico]
            refine ⟨by rw [← hsdiv]; exact Nat.mul_div_le s 8, ?_⟩
            calc s < s / 8 * 8 + 8 := Nat.lt_div_mul_add (by omega)
              _ = 8 * (t + 2) + 8 := by rw [hsdiv, Nat.mul_comm]
              _ = 8 * (t + 3) := by ring
          have hico : (Finset.Ico (8 * (t + 2)) (8 * (t + 3))).card = 8 := by
            rw [Nat.card_Ico]
            have hadd : 8 * (t + 3) = 8 * (t + 2) + 8 := by ring
            rw [hadd, Nat.add_sub_cancel_left]
          exact le_trans (Finset.card_le_card hsub) hico.le
        calc (buck2 t * n) * 2 ^ t
            = ∑ s ∈ (Finset.Icc 16 r2).filter (fun s => s / 8 - 2 = t),
                (badSliceKCNFs n k m 1 8 s).card * n * 2 ^ t := by
              dsimp only [buck2]; rw [Finset.sum_mul, Finset.sum_mul]
          _ ≤ ∑ _s ∈ (Finset.Icc 16 r2).filter (fun s => s / 8 - 2 = t), M0 ^ 2 * N0 :=
              Finset.sum_le_sum hterm
          _ = ((Finset.Icc 16 r2).filter (fun s => s / 8 - 2 = t)).card * (M0 ^ 2 * N0) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 8 * (M0 ^ 2 * N0) := Nat.mul_le_mul_right _ hcount
          _ = 8 * M0 ^ 2 * N0 := by ring
      calc (∑ s ∈ Finset.Icc 16 r2, (badSliceKCNFs n k m 1 8 s).card) * n
          ≤ (∑ t ∈ Finset.range B2, buck2 t) * n := Nat.mul_le_mul_right n hsplit2
        _ = ∑ t ∈ Finset.range B2, buck2 t * n := Finset.sum_mul _ _ _
        _ ≤ 2 * (8 * M0 ^ 2 * N0) := geom_sum_two_pow_le (fun t => buck2 t * n) (8 * M0 ^ 2 * N0) hbuck2
        _ = 16 * M0 ^ 2 * N0 := by ring
    -- Range 3: Nat.sqrt n + 1 ≤ s ≤ r
    let s3_lo : Nat := Nat.sqrt n + 1
    let t0 : Nat := Nat.sqrt n / 8
    let B3 : Nat := r / 8 + 1
    let buck3 : Nat → Nat := fun u =>
      ∑ s ∈ (Finset.Icc s3_lo r).filter (fun s => s / 8 - t0 = u), (badSliceKCNFs n k m 1 8 s).card
    have hR3 : (∑ s ∈ Finset.Icc s3_lo r, (badSliceKCNFs n k m 1 8 s).card) * n ≤ N0 := by
      have hsplit3 : (∑ s ∈ Finset.Icc s3_lo r, (badSliceKCNFs n k m 1 8 s).card) ≤
          ∑ u ∈ Finset.range B3, buck3 u := by
        have hmap : Finset.Icc s3_lo r ⊆
            (Finset.range B3).biUnion (fun u =>
              (Finset.Icc s3_lo r).filter (fun s => s / 8 - t0 = u)) := by
          intro s hs
          have hsI := Finset.mem_Icc.mp hs
          have hdiv : s / 8 - t0 < B3 := by
            have : s / 8 ≤ r / 8 := Nat.div_le_div_right hsI.2
            dsimp only [B3]
            omega
          exact Finset.mem_biUnion.mpr ⟨s / 8 - t0, Finset.mem_range.mpr hdiv,
            Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
        exact le_trans (Finset.sum_le_sum_of_subset hmap) (nat_sum_biUnion_le _ _ _)
      have hbuck3 : ∀ u : Nat, u < B3 → (2 * buck3 u * n) * 2 ^ u ≤ N0 := by
        intro u _
        have hterm : ∀ s ∈ (Finset.Icc s3_lo r).filter (fun s => s / 8 - t0 = u),
            (badSliceKCNFs n k m 1 8 s).card * 2 ^ t0 * 2 ^ u ≤ N0 := by
          intro s hs
          have hmem := Finset.mem_filter.mp hs
          have hsI := Finset.mem_Icc.mp hmem.1
          have hsd : s / 8 - t0 = u := hmem.2
          have hs1 : 1 ≤ s := by dsimp only [s3_lo] at hsI; omega
          have hsb := hslice_base s (Finset.mem_Icc.mpr ⟨hs1, hsI.2⟩)
          let e : Nat := (k - 1) * s - kcnfThreshold 1 8 k s
          have h8e : s ≤ 8 * e := by
            simpa [Nat.one_mul] using threshold_slack_mul_le (k := k) (b := 1) (d := 8) (s := s)
              hk (by omega) hb18
          have ht0_le : t0 + u ≤ e := by
            have hsqrt_le_s : Nat.sqrt n ≤ s := by dsimp only [s3_lo] at hsI; omega
            have ht0_s : t0 ≤ s / 8 := Nat.div_le_div_right hsqrt_le_s
            have hs8_e : s / 8 ≤ e := by omega
            omega
          have h2M0s : 2 * M0 * s ≤ n := le_trans (Nat.mul_le_mul_left (2 * M0) hsI.2) h2M0r
          have hmul_ne : ((badSliceKCNFs n k m 1 8 s).card * 2 ^ t0 * 2 ^ u) * n ^ e ≤
              N0 * n ^ e := by
            calc ((badSliceKCNFs n k m 1 8 s).card * 2 ^ t0 * 2 ^ u) * n ^ e
                = ((badSliceKCNFs n k m 1 8 s).card * n ^ e) * 2 ^ (t0 + u) := by
                  rw [Nat.pow_add]; ring
              _ ≤ ((M0 * s) ^ e * N0) * 2 ^ e :=
                  Nat.mul_le_mul hsb (Nat.pow_le_pow_right (by omega) ht0_le)
              _ = ((2 * M0 * s) ^ e) * N0 := by
                  have h2m : (2 * M0 * s) ^ e = 2 ^ e * (M0 * s) ^ e := by
                    calc (2 * M0 * s) ^ e = (2 * (M0 * s)) ^ e := by ring_nf
                      _ = 2 ^ e * (M0 * s) ^ e := Nat.mul_pow 2 (M0 * s) e
                  rw [h2m]
                  ring
              _ ≤ n ^ e * N0 := Nat.mul_le_mul_right N0 (Nat.pow_le_pow_left h2M0s e)
              _ = N0 * n ^ e := Nat.mul_comm _ _
          exact Nat.le_of_mul_le_mul_right hmul_ne (Nat.pow_pos (by omega : 0 < n))
        have hcount : ((Finset.Icc s3_lo r).filter (fun s => s / 8 - t0 = u)).card ≤ 8 := by
          have hsub : (Finset.Icc s3_lo r).filter (fun s => s / 8 - t0 = u) ⊆
              Finset.Ico (8 * (t0 + u)) (8 * (t0 + u + 1)) := by
            intro s hs
            have hmem := Finset.mem_filter.mp hs
            have hsI := Finset.mem_Icc.mp hmem.1
            have hsqrt_le_s : Nat.sqrt n ≤ s := by dsimp only [s3_lo] at hsI; omega
            have ht0_s : t0 ≤ s / 8 := Nat.div_le_div_right hsqrt_le_s
            have hsd : s / 8 - t0 = u := hmem.2
            have hsdiv : s / 8 = t0 + u := by omega
            rw [Finset.mem_Ico]
            refine ⟨by rw [← hsdiv]; exact Nat.mul_div_le s 8, ?_⟩
            calc s < s / 8 * 8 + 8 := Nat.lt_div_mul_add (by omega)
              _ = 8 * (t0 + u) + 8 := by rw [hsdiv, Nat.mul_comm]
              _ = 8 * (t0 + u + 1) := by ring
          have hico : (Finset.Ico (8 * (t0 + u)) (8 * (t0 + u + 1))).card = 8 := by
            rw [Nat.card_Ico]
            have hadd : 8 * (t0 + u + 1) = 8 * (t0 + u) + 8 := by ring
            rw [hadd, Nat.add_sub_cancel_left]
          exact le_trans (Finset.card_le_card hsub) hico.le
        have h16n : 16 * n ≤ 2 ^ t0 := sixteen_mul_le_two_pow_sqrt_div8 n hn65
        have hbuck_2t0 : (buck3 u * 2 ^ t0) * 2 ^ u ≤ 8 * N0 := by
          calc (buck3 u * 2 ^ t0) * 2 ^ u
              = ∑ s ∈ (Finset.Icc s3_lo r).filter (fun s => s / 8 - t0 = u),
                  (badSliceKCNFs n k m 1 8 s).card * 2 ^ t0 * 2 ^ u := by
                dsimp only [buck3]; rw [Finset.sum_mul, Finset.sum_mul]
            _ ≤ ∑ _s ∈ (Finset.Icc s3_lo r).filter (fun s => s / 8 - t0 = u), N0 :=
                Finset.sum_le_sum hterm
            _ = ((Finset.Icc s3_lo r).filter (fun s => s / 8 - t0 = u)).card * N0 := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 8 * N0 := Nat.mul_le_mul_right N0 hcount
        have h8_ne : ((2 * buck3 u * n) * 2 ^ u) * 8 ≤ N0 * 8 := by
          calc ((2 * buck3 u * n) * 2 ^ u) * 8
              = (buck3 u * (16 * n)) * 2 ^ u := by ring
            _ ≤ (buck3 u * 2 ^ t0) * 2 ^ u := Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left (buck3 u) h16n)
            _ ≤ 8 * N0 := hbuck_2t0
            _ = N0 * 8 := Nat.mul_comm 8 N0
        exact Nat.le_of_mul_le_mul_right h8_ne (by omega)
      have h2sum : 2 * ((∑ u ∈ Finset.range B3, buck3 u) * n) ≤ 2 * N0 := by
        calc 2 * ((∑ u ∈ Finset.range B3, buck3 u) * n)
            = ∑ u ∈ Finset.range B3, 2 * buck3 u * n := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by ring
          _ ≤ 2 * N0 := geom_sum_two_pow_le (fun u => 2 * buck3 u * n) N0 hbuck3
      have hsum_le : (∑ u ∈ Finset.range B3, buck3 u) * n ≤ N0 :=
        Nat.le_of_mul_le_mul_left h2sum (by omega)
      exact le_trans (Nat.mul_le_mul_right n hsplit3) hsum_le
    have hcover : Finset.Icc 1 r ⊆
        Finset.Icc 1 (min r 15) ∪ (Finset.Icc 16 r2 ∪ Finset.Icc s3_lo r) := by
      intro s hs
      obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.mp hs
      by_cases hs15 : s ≤ 15
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hs1, le_min hsr hs15⟩)
      · by_cases hsq : s ≤ Nat.sqrt n
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_Icc.mpr ⟨by omega, le_min hsr hsq⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_Icc.mpr ⟨by dsimp only [s3_lo]; omega, hsr⟩))
    have hsum_split : (∑ s ∈ Finset.Icc 1 r, (badSliceKCNFs n k m 1 8 s).card) ≤
        (∑ s ∈ Finset.Icc 1 (min r 15), (badSliceKCNFs n k m 1 8 s).card) +
          ((∑ s ∈ Finset.Icc 16 r2, (badSliceKCNFs n k m 1 8 s).card) +
            (∑ s ∈ Finset.Icc s3_lo r, (badSliceKCNFs n k m 1 8 s).card)) :=
      le_trans (Finset.sum_le_sum_of_subset hcover)
        (le_trans (nat_sum_union_le _ _ _) (Nat.add_le_add_left (nat_sum_union_le _ _ _) _))
    calc (badVertexExpKCNFs n k m r 1 8).card * n
        ≤ (∑ s ∈ Finset.Icc 1 r, (badSliceKCNFs n k m 1 8 s).card) * n :=
          Nat.mul_le_mul_right n card_badVertexExpKCNFs_le_sum
      _ ≤ ((∑ s ∈ Finset.Icc 1 (min r 15), (badSliceKCNFs n k m 1 8 s).card) +
            ((∑ s ∈ Finset.Icc 16 r2, (badSliceKCNFs n k m 1 8 s).card) +
              (∑ s ∈ Finset.Icc s3_lo r, (badSliceKCNFs n k m 1 8 s).card))) * n :=
          Nat.mul_le_mul_right n hsum_split
      _ = (∑ s ∈ Finset.Icc 1 (min r 15), (badSliceKCNFs n k m 1 8 s).card) * n +
            ((∑ s ∈ Finset.Icc 16 r2, (badSliceKCNFs n k m 1 8 s).card) * n +
              (∑ s ∈ Finset.Icc s3_lo r, (badSliceKCNFs n k m 1 8 s).card) * n) := by
          rw [Nat.add_mul, Nat.add_mul]
      _ ≤ 225 * M0 ^ 15 * N0 + (16 * M0 ^ 2 * N0 + N0) :=
          Nat.add_le_add hR1 (Nat.add_le_add hR2 hR3)
      _ = (225 * M0 ^ 15 + 16 * M0 ^ 2 + 1) * N0 := by ring
      _ ≤ expBadConst k Δ * N0 :=
          Nat.mul_le_mul_right N0 (le_max_left _ 65536)

/-- Inverse square-root `O(n ^ (-1 / 2))` failure fraction for `n ≥ expBadConst k Δ ^ 2`. -/
theorem badVertexExpKCNFs_sqrt_decay {n k m Δ : Nat}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hm : m ≤ Δ * n) (hn : expBadConst k Δ ^ 2 ≤ n) :
    (badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * Nat.sqrt n ≤
      Fintype.card (KCNF n k m) := by
  have hn1 : 1 ≤ n := by
    have : 65536 ≤ expBadConst k Δ := le_max_right _ 65536
    have : 65536 ^ 2 ≤ expBadConst k Δ ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have hC1 : 1 ≤ expBadConst k Δ := le_trans (by omega) (le_max_right _ 65536)
  have hlin := badVertexExpKCNFs_card_linear_O_inv_n hk hn1 hΔ hm
  have hC_sqrt : expBadConst k Δ ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [Nat.pow_two] using hn)
  have hmul : ((badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * Nat.sqrt n) *
      expBadConst k Δ ≤ Fintype.card (KCNF n k m) * expBadConst k Δ := by
    calc ((badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * Nat.sqrt n) *
          expBadConst k Δ
        ≤ ((badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * Nat.sqrt n) *
            Nat.sqrt n := Nat.mul_le_mul_left _ hC_sqrt
      _ = (badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * (Nat.sqrt n) ^ 2 := by ring
      _ ≤ (badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * n :=
          Nat.mul_le_mul_left _ (by rw [Nat.pow_two]; exact Nat.sqrt_le n)
      _ ≤ expBadConst k Δ * Fintype.card (KCNF n k m) := hlin
      _ = Fintype.card (KCNF n k m) * expBadConst k Δ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul hC1

/-- Constant-fraction failure bound `(bad).card * q ≤ Fintype.card (KCNF n k m)` whenever
`q * expBadConst k Δ ≤ n` and `1 ≤ q`. -/
theorem badVertexExpKCNFs_const_fraction {n k m Δ q : Nat}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hm : m ≤ Δ * n) (hq : 1 ≤ q)
    (hn : q * expBadConst k Δ ≤ n) :
    (badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * q ≤
      Fintype.card (KCNF n k m) := by
  have hC1 : 1 ≤ expBadConst k Δ := le_trans (by omega) (le_max_right _ 65536)
  have hn1 : 1 ≤ n := le_trans (Nat.mul_pos hq hC1) hn
  have hlin := badVertexExpKCNFs_card_linear_O_inv_n hk hn1 hΔ hm
  have hmul : ((badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * q) * expBadConst k Δ ≤
      Fintype.card (KCNF n k m) * expBadConst k Δ := by
    calc ((badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * q) * expBadConst k Δ
        = (badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * (q * expBadConst k Δ) := by
          ring
      _ ≤ (badVertexExpKCNFs n k m (expLinRadius k Δ n) 1 8).card * n :=
          Nat.mul_le_mul_left _ hn
      _ ≤ expBadConst k Δ * Fintype.card (KCNF n k m) := hlin
      _ = Fintype.card (KCNF n k m) * expBadConst k Δ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul hC1

/-! ## Section 4: Fractional Boundary Expansion, Peeling Satisfiability, & 1-Flip Repair -/

/-- Fractional bipartite `(r, cNum / cDen)`-boundary expander: every duplicate-free row list `I`
of length `≤ r` satisfies `cNum * I.length ≤ cDen * (uniqueNeighbors A I).length`.
For `cDen = 1`, this reduces strictly to `IsBoundaryExpander A r cNum`. -/
def IsFracBoundaryExpander {m n : Nat} (A : F2Matrix m n) (r cNum cDen : Nat) : Prop :=
  ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
    cNum * I.length ≤ cDen * (uniqueNeighbors A I).length

/-- Integer `IsBoundaryExpander A r c` implies `IsFracBoundaryExpander A r c 1`. -/
theorem isBoundaryExpander_to_frac {m n r c : Nat} {A : F2Matrix m n}
    (h : IsBoundaryExpander A r c) : IsFracBoundaryExpander A r c 1 := by
  intro I hnd hlen
  simpa using h I hnd hlen

/-- Monotonicity of `IsFracBoundaryExpander` under shrinking the radius `r' ≤ r`. -/
theorem isFracBoundaryExpander_mono_r {m n r r' cNum cDen : Nat} {A : F2Matrix m n}
    (hr : r' ≤ r) (h : IsFracBoundaryExpander A r cNum cDen) :
    IsFracBoundaryExpander A r' cNum cDen :=
  fun I hnd hlen => h I hnd (le_trans hlen hr)

/-- Any formula `F ∉ badVertexExpKCNFs n k m r b d` satisfies strict vertex expansion
`(d * (k - 1) - b) * I.length + 1 ≤ d * (neighbors (kcnfMatrix F) I).length` for every
nonempty duplicate-free `I` of length `≤ r`. -/
theorem badVertexExpKCNFs_complement_vertex_expansion {n k m r b d : Nat}
    {F : KCNF n k m} (hgood : F ∉ badVertexExpKCNFs n k m r b d)
    (hd1 : 1 ≤ d) {I : List (Fin m)} (hnd : I.Nodup) (hne : 1 ≤ I.length)
    (hlen : I.length ≤ r) :
    (d * (k - 1) - b) * I.length + 1 ≤ d * (neighbors (kcnfMatrix F) I).length := by
  classical
  have hS_card : I.toFinset.card = I.length := List.toFinset_card_of_nodup hnd
  have hnot : ¬ (kcnfSetVars F I.toFinset).card ≤ kcnfThreshold b d k I.toFinset.card := by
    intro hle
    apply hgood
    simp only [badVertexExpKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨I.toFinset, by rw [hS_card]; exact hne, by rw [hS_card]; exact hlen, hle⟩
  have hgt : kcnfThreshold b d k I.length < (neighbors (kcnfMatrix F) I).length := by
    rw [neighbors_kcnfMatrix_length_eq, ← hS_card]
    exact Nat.lt_of_not_ge hnot
  dsimp only [kcnfThreshold] at hgt
  have hlt_mul : (d * (k - 1) - b) * I.length < (neighbors (kcnfMatrix F) I).length * d :=
    (Nat.div_lt_iff_lt_mul hd1).mp hgt
  rw [Nat.mul_comm (neighbors (kcnfMatrix F) I).length d] at hlt_mul
  exact Nat.succ_le_of_lt hlt_mul

/-- **Double-Counting Fractional Boundary Expansion:** every formula
`F ∉ badVertexExpKCNFs n k m r b d` (with `2 * b < d * (k - 2)`) is an
`(r, d * (k - 2) - 2 * b, d)`-fractional boundary expander! At `k = 3, b = 1, d = 8`, this
gives `6 * |I| ≤ 8 * |∂₁(I)|` (`3/4` unique-neighbor expansion); for `k ≥ 4`, it implies
integer `(r, k - 3)`-boundary expansion. -/
theorem badVertexExpKCNFs_complement_fracBoundaryExpander {n k m r b d : Nat}
    {F : KCNF n k m} (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hgood : F ∉ badVertexExpKCNFs n k m r b d) :
    IsFracBoundaryExpander (kcnfMatrix F) r (d * (k - 2) - 2 * b) d := by
  intro I hnd hlen
  cases I with
  | nil => simp
  | cons x xs =>
      have hne : 1 ≤ (x :: xs).length := by simp
      have hv := badVertexExpKCNFs_complement_vertex_expansion hgood hd1 hnd hne hlen
      have h2n := two_mul_neighbors_le_unique_add_sum_colDeg (kcnfMatrix F) (x :: xs)
      have hsum := sum_rowSupport_eq_sum_colDegIn (kcnfMatrix F) (x :: xs)
      have hwt := kcnfMatrix_rowWeight_le F
      have hrow_le : ((x :: xs).map (fun i => (rowSupport (kcnfMatrix F) i).length)).sum ≤
          k * (x :: xs).length := by
        clear * - hwt
        induction (x :: xs) with
        | nil => simp
        | cons y ys ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
            have hy := hwt y
            omega
      have hbd1 : 2 * ((d * (k - 1) - b) * (x :: xs).length + 1) ≤
          d * ((uniqueNeighbors (kcnfMatrix F) (x :: xs)).length + k * (x :: xs).length) := by
        calc 2 * ((d * (k - 1) - b) * (x :: xs).length + 1)
            ≤ 2 * (d * (neighbors (kcnfMatrix F) (x :: xs)).length) := Nat.mul_le_mul_left 2 hv
          _ = d * (2 * (neighbors (kcnfMatrix F) (x :: xs)).length) := by ring
          _ ≤ d * ((uniqueNeighbors (kcnfMatrix F) (x :: xs)).length +
                ((List.finRange n).map (colDegIn (kcnfMatrix F) (x :: xs))).sum) :=
              Nat.mul_le_mul_left d h2n
          _ = d * ((uniqueNeighbors (kcnfMatrix F) (x :: xs)).length +
                ((x :: xs).map (fun i => (rowSupport (kcnfMatrix F) i).length)).sum) := by
              rw [hsum]
          _ ≤ d * ((uniqueNeighbors (kcnfMatrix F) (x :: xs)).length + k * (x :: xs).length) :=
              Nat.mul_le_mul_left d (Nat.add_le_add_left hrow_le _)
      have hkm1 : d * (k - 1) + d = d * k := by
        calc d * (k - 1) + d = d * ((k - 1) + 1) := by ring
          _ = d * k := by congr 1; omega
      have hkm2 : d * (k - 2) + 2 * d = d * k := by
        calc d * (k - 2) + 2 * d = d * ((k - 2) + 2) := by ring
          _ = d * k := by congr 1; omega
      have hbd_le : b ≤ d * (k - 1) := by omega
      have hsub_id : (d * (k - 2) - 2 * b) + d * k = 2 * (d * (k - 1) - b) := by
        omega
      have hsum_L : (d * (k - 2) - 2 * b) * (x :: xs).length + d * (k * (x :: xs).length) ≤
          d * (uniqueNeighbors (kcnfMatrix F) (x :: xs)).length + d * (k * (x :: xs).length) := by
        calc (d * (k - 2) - 2 * b) * (x :: xs).length + d * (k * (x :: xs).length)
            = ((d * (k - 2) - 2 * b) + d * k) * (x :: xs).length := by ring
          _ = 2 * ((d * (k - 1) - b) * (x :: xs).length) := by rw [hsub_id]; ring
          _ ≤ 2 * ((d * (k - 1) - b) * (x :: xs).length + 1) := by omega
          _ ≤ d * ((uniqueNeighbors (kcnfMatrix F) (x :: xs)).length + k * (x :: xs).length) := hbd1
          _ = d * (uniqueNeighbors (kcnfMatrix F) (x :: xs)).length + d * (k * (x :: xs).length) := by ring
      exact Nat.le_of_add_le_add_right hsum_L

/-- Integer boundary expansion `(r, k - 3)` for every `k ≥ 4` outside `badVertexExpKCNFs _ _ _ r 1 8`. -/
theorem badVertexExpKCNFs_complement_boundaryExpander_ge4 {n k m r : Nat}
    {F : KCNF n k m} (hk : 4 ≤ k)
    (hgood : F ∉ badVertexExpKCNFs n k m r 1 8) :
    IsBoundaryExpander (kcnfMatrix F) r (k - 3) := by
  have hfrac := badVertexExpKCNFs_complement_fracBoundaryExpander (n := n) (k := k) (m := m)
    (r := r) (b := 1) (d := 8) (by omega) (by omega) (by omega) hgood
  intro I hnd hlen
  have h1 := hfrac I hnd hlen
  have hle : 8 * ((k - 3) * I.length) ≤ 8 * (uniqueNeighbors (kcnfMatrix F) I).length := by
    have h8 : 8 * (k - 3) ≤ 8 * (k - 2) - 2 * 1 := by omega
    calc 8 * ((k - 3) * I.length) = (8 * (k - 3)) * I.length := by ring
      _ ≤ (8 * (k - 2) - 2 * 1) * I.length := Nat.mul_le_mul_right _ h8
      _ ≤ 8 * (uniqueNeighbors (kcnfMatrix F) I).length := h1
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- Event of `KCNF n k (Δ * n)` that are simultaneously **unsatisfiable** and
`(expLinRadius k Δ n, 8 * k - 18, 8)`-fractional boundary expanders. -/
noncomputable def goodRandomKCNFs (n k Δ : Nat) : Finset (KCNF n k (Δ * n)) := by
  classical
  exact (Finset.univ : Finset (KCNF n k (Δ * n))).filter (fun F =>
    F.toCNF.Unsatisfiable ∧ IsFracBoundaryExpander (kcnfMatrix F) (expLinRadius k Δ n) (8 * k - 18) 8)

private theorem two_pow_ge_mul_succ (U q : Nat) (hU : 1 ≤ U) (hq : 64 * U ≤ q) :
    U * (q + 1) ≤ 2 ^ q := by
  have hU_le : U ≤ q := by omega
  have h64 : 64 ≤ q := le_trans (by omega) hq
  have hsq : q * (q + 1) ≤ 2 ^ q := by
    clear * - h64
    induction q, h64 using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
        have hstep : (q + 1) * (q + 2) ≤ 2 * (q * (q + 1)) := by nlinarith
        calc (q + 1) * (q + 1 + 1) = (q + 1) * (q + 2) := by ring_nf
          _ ≤ 2 * (q * (q + 1)) := hstep
          _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (q + 1) := by rw [Nat.pow_succ]; ring
  exact le_trans (Nat.mul_le_mul_right (q + 1) hU_le) hsq

/-- Total `O(1 / n)` bad-event constant for simultaneous unsatisfiability + linear boundary
expansion: `max (expBadConst k Δ + 1) (64 * (unsatDecayBase k Δ) ^ 2)`. -/
def goodRandomKCNFBadConst (k Δ : Nat) : Nat :=
  max (expBadConst k Δ + 1) (64 * (unsatDecayBase k Δ) ^ 2)

/-- **Simultaneous High-Probability Unsatisfiability & Linear Boundary Expansion
(`goodRandomKCNF_simultaneous_whp`):**
for every `k ≥ 3` and every density `Δ` satisfying `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`
(e.g., `Δ ≥ 2 ^ k · ln 2 + 1`, or `k = 3, Δ ≥ 6`), writing `C := goodRandomKCNFBadConst k Δ`,
`U := unsatDecayBase k Δ`, and `r := expLinRadius k Δ n = n / (2 * expM0 k Δ)`:
1. Every `F ∈ goodRandomKCNFs n k Δ` is unsatisfiable and an `(r, 8 * k - 18, 8)`-fractional
   boundary expander (`3/4` at `k = 3`, and `(r, k - 3)`-integer boundary expander for `k ≥ 4`);
2. The bad complement satisfies `(satKCNFs n k (Δ * n)).card * 2 ^ (n / U) ≤ N₀`,
   `(badVertexExpKCNFs n k (Δ * n) r 1 8).card * n ≤ expBadConst k Δ * N₀`, and
   `(Finset.univ \ goodRandomKCNFs n k Δ).card * n ≤ C * N₀` for ALL `n ≥ 1` (`O(1 / n)` decay)! -/
theorem goodRandomKCNF_simultaneous_whp {n k Δ : Nat} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) :
    (∀ F ∈ goodRandomKCNFs n k Δ,
      F.toCNF.Unsatisfiable ∧
      IsFracBoundaryExpander (kcnfMatrix F) (expLinRadius k Δ n) (8 * k - 18) 8) ∧
    (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤ Fintype.card (KCNF n k (Δ * n)) ∧
    (Finset.univ \ goodRandomKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) := by
  classical
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ_thresh
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hmem : ∀ F ∈ goodRandomKCNFs n k Δ,
      F.toCNF.Unsatisfiable ∧
      IsFracBoundaryExpander (kcnfMatrix F) (expLinRadius k Δ n) (8 * k - 18) 8 := by
    intro F hF
    simp only [goodRandomKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    exact hF
  have hsat : (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤
      Fintype.card (KCNF n k (Δ * n)) := by
    rw [Nat.mul_comm]
    exact random_kcnf_unsat_exp_decay_above_threshold (by omega) hΔ_thresh
  refine ⟨hmem, hsat, ?_⟩
  let N0 : Nat := Fintype.card (KCNF n k (Δ * n))
  let U : Nat := unsatDecayBase k Δ
  have hU1 : 1 ≤ U := by
    have : 2 ^ k ≥ 8 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have : 1 ≤ (2 ^ k - 1) ^ Δ := Nat.one_le_pow Δ _ (by omega)
    dsimp only [U, unsatDecayBase]
    omega
  have hcov : Finset.univ \ goodRandomKCNFs n k Δ ⊆
      satKCNFs n k (Δ * n) ∪ badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8 := by
    intro F hF
    have hnot : ¬ (F.toCNF.Unsatisfiable ∧
        IsFracBoundaryExpander (kcnfMatrix F) (expLinRadius k Δ n) (8 * k - 18) 8) := by
      simpa [goodRandomKCNFs] using (Finset.mem_sdiff.mp hF).2
    by_cases hsatF : F ∈ satKCNFs n k (Δ * n)
    · exact Finset.mem_union_left _ hsatF
    · refine Finset.mem_union_right _ ?_
      have hunsat : F.toCNF.Unsatisfiable := by
        intro α
        by_contra htf
        apply hsatF
        simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨α, Bool.eq_true_of_not_eq_false htf⟩
      by_contra hnot_bad
      have hexp := badVertexExpKCNFs_complement_fracBoundaryExpander (n := n) (k := k)
        (m := Δ * n) (r := expLinRadius k Δ n) (b := 1) (d := 8) hk (by omega) (by omega)
        hnot_bad
      have hexp' : IsFracBoundaryExpander (kcnfMatrix F) (expLinRadius k Δ n) (8 * k - 18) 8 := by
        have hkm : 8 * (k - 2) - 2 * 1 = 8 * k - 18 := by omega
        simpa [hkm] using hexp
      exact hnot ⟨hunsat, hexp'⟩
  have hcomp_card : (Finset.univ \ goodRandomKCNFs n k Δ).card ≤
      (satKCNFs n k (Δ * n)).card + (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  by_cases hn_big : n < 64 * U ^ 2
  · have hle : (Finset.univ \ goodRandomKCNFs n k Δ).card ≤ N0 := by
      have := Finset.card_le_card (Finset.sdiff_subset : Finset.univ \ goodRandomKCNFs n k Δ ⊆ Finset.univ)
      simpa [N0] using this
    calc (Finset.univ \ goodRandomKCNFs n k Δ).card * n
        ≤ N0 * (64 * U ^ 2) := Nat.mul_le_mul hle hn_big.le
      _ ≤ goodRandomKCNFBadConst k Δ * N0 := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right N0 (le_max_right _ _)
  · have hn64 : 64 * U ^ 2 ≤ n := Nat.le_of_not_lt hn_big
    have hq64 : 64 * U ≤ n / U := by
      rw [Nat.le_div_iff_mul_le hU1]
      calc 64 * U * U = 64 * U ^ 2 := by ring
        _ ≤ n := hn64
    have hn_le_2pow : n ≤ 2 ^ (n / U) := by
      have hdiv_lt : n < U * (n / U + 1) := by
        have hrem : n % U < U := Nat.mod_lt n hU1
        have hsum : U * (n / U) + n % U = n := Nat.div_add_mod n U
        rw [Nat.mul_add, Nat.mul_one]
        omega
      exact le_trans hdiv_lt.le (two_pow_ge_mul_succ U (n / U) hU1 hq64)
    have hsat_n : (satKCNFs n k (Δ * n)).card * n ≤ N0 :=
      le_trans (Nat.mul_le_mul_left _ hn_le_2pow) hsat
    have hbad_n := badVertexExpKCNFs_card_linear_O_inv_n (n := n) (k := k) (m := Δ * n) (Δ := Δ)
      hk hn hΔ1 (le_refl _)
    calc (Finset.univ \ goodRandomKCNFs n k Δ).card * n
        ≤ ((satKCNFs n k (Δ * n)).card +
            (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card) * n :=
          Nat.mul_le_mul_right n hcomp_card
      _ = (satKCNFs n k (Δ * n)).card * n +
            (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card * n := Nat.add_mul _ _ _
      _ ≤ N0 + expBadConst k Δ * N0 := Nat.add_le_add hsat_n hbad_n
      _ = (expBadConst k Δ + 1) * N0 := by ring
      _ ≤ goodRandomKCNFBadConst k Δ * N0 :=
          Nat.mul_le_mul_right N0 (le_max_left _ _)

private theorem clause_eval_update_irrel {n k : Nat} (c : KClause n k) (a : Assignment n)
    (v : Fin n) (b : Bool) (hno : ∀ r : Fin k, (c r).var ≠ v) :
    (c.toClause).eval (fun w => if w = v then b else a w) = (c.toClause).eval a := by
  have haux : ∀ (xs : List (Fin k)),
      Clause.eval (xs.map c) (fun w => if w = v then b else a w) = Clause.eval (xs.map c) a := by
    intro xs
    induction xs with
    | nil => rfl
    | cons r rest ih =>
        simp only [List.map_cons, Clause.eval_cons, ih]
        congr 1
        dsimp only [Lit.eval]
        simp [hno r]
  exact haux (List.finRange k)

/-- **Variable-Avoiding Unique-Neighbor Peeling Satisfiability:**
if every nonempty duplicate-free sublist `J` of `I` admits a unique neighbor `v ∈ uniqueNeighbors (kcnfMatrix F) J`
avoiding forbidden variable set `S : Finset (Fin n)`, then starting from any `base : Assignment n`,
there exists an assignment `a : Assignment n` agreeing with `base` on `S` (`∀ w ∈ S, a w = base w`)
that simultaneously satisfies `(F i).toClause` for all `i ∈ I`. -/
theorem kcnf_subcritical_sat_avoiding {n k m : Nat} (F : KCNF n k m)
    (S : Finset (Fin n)) (base : Assignment n) (I : List (Fin m)) (hnd : I.Nodup)
    (hpeel : ∀ J : List (Fin m), J.Nodup → J ≠ [] → (∀ i ∈ J, i ∈ I) →
      ∃ v ∈ uniqueNeighbors (kcnfMatrix F) J, v ∉ S) :
    ∃ a : Assignment n,
      (∀ w ∈ S, a w = base w) ∧
      (∀ i ∈ I, (F i).toClause.eval a = true) := by
  suffices hgen : ∀ (L : Nat) (J : List (Fin m)), J.length ≤ L → J.Nodup → (∀ i ∈ J, i ∈ I) →
      ∃ a : Assignment n, (∀ w ∈ S, a w = base w) ∧ (∀ i ∈ J, (F i).toClause.eval a = true) by
    exact hgen I.length I (le_refl _) hnd (fun _ h => h)
  intro L
  induction L with
  | zero =>
      intro J hlen _ _
      have hnil : J = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hnil
      exact ⟨base, fun _ _ => rfl, fun _ h => False.elim (by cases h)⟩
  | succ L ih =>
      intro J hlen hJnd hJsub
      cases J with
      | nil => exact ⟨base, fun _ _ => rfl, fun _ h => False.elim (by cases h)⟩
      | cons x xs =>
          obtain ⟨v, hv_uniq, hv_nin⟩ := hpeel (x :: xs) hJnd (List.cons_ne_nil x xs) hJsub
          obtain ⟨i₀, hi₀J, hMi₀, hother, _⟩ := uniqueNeighbor_unique_row (kcnfMatrix F) hv_uniq
          have hMi₀' : ∃ r₀ : Fin k, (F i₀ r₀).var = v := by
            dsimp only [kcnfMatrix] at hMi₀
            exact decide_eq_true_eq.mp hMi₀
          obtain ⟨r₀, hr₀⟩ := hMi₀'
          let J' : List (Fin m) := (x :: xs).erase i₀
          have hJ'nd : J'.Nodup := hJnd.erase i₀
          have hJ'sub : ∀ i ∈ J', i ∈ I := fun i hi => hJsub i (List.mem_of_mem_erase hi)
          have hJ'len : J'.length ≤ L := by
            have heq : J'.length = (x :: xs).length - 1 := List.length_erase_of_mem hi₀J
            rw [heq]
            omega
          obtain ⟨a, haS, haJ'⟩ := ih J' hJ'len hJ'nd hJ'sub
          let a' : Assignment n := fun w => if w = v then (F i₀ r₀).sign else a w
          refine ⟨a', fun w hwS => ?_, fun i hiJ => ?_⟩
          · have hne : w ≠ v := fun h => hv_nin (h ▸ hwS)
            simp [a', hne, haS w hwS]
          · by_cases hi : i = i₀
            · rcases hi with rfl
              rw [KClause.toClause, Clause.eval_eq_true_iff]
              refine ⟨F i r₀, List.mem_map.mpr ⟨r₀, List.mem_finRange r₀, rfl⟩, ?_⟩
              dsimp only [Lit.eval, a']
              simp [hr₀]
            · have hiJ' : i ∈ J' := (List.mem_erase_of_ne hi).mpr hiJ
              have hno : ∀ r : Fin k, (F i r).var ≠ v := by
                intro r hr
                have htrue : kcnfMatrix F i v = true := by
                  dsimp only [kcnfMatrix]
                  exact decide_eq_true_eq.mpr ⟨r, hr⟩
                have hfalse := hother i hiJ hi
                rw [htrue] at hfalse
                cases hfalse
              rw [clause_eval_update_irrel (F i) a v (F i₀ r₀).sign hno]
              exact haJ' i hiJ'

/-- **Fractional Boundary-Expander Subcritical Local Satisfiability:**
for any `(r, cNum, cDen)`-fractional boundary expander `kcnfMatrix F` (`1 ≤ cNum`, `1 ≤ cDen`),
every clause subset `I` of size `≤ r` is simultaneously satisfiable! -/
theorem kcnf_fracBoundaryExpander_local_sat {n k m r cNum cDen : Nat} (F : KCNF n k m)
    (hcNum : 1 ≤ cNum) (_hcDen : 1 ≤ cDen)
    (hexp : IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen)
    (I : List (Fin m)) (hnd : I.Nodup) (hlen : I.length ≤ r) :
    ∃ a : Assignment n, ∀ i ∈ I, (F i).toClause.eval a = true := by
  have hpeel : ∀ J : List (Fin m), J.Nodup → J ≠ [] → (∀ i ∈ J, i ∈ I) →
      ∃ v ∈ uniqueNeighbors (kcnfMatrix F) J, v ∉ (∅ : Finset (Fin n)) := by
    intro J hJnd hJne hJsub
    have hJlen : J.length ≤ r := le_trans (by
      classical
      have h1 : J.toFinset ⊆ I.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hJsub x (List.mem_toFinset.mp hx))
      have h2 := Finset.card_le_card h1
      rw [List.toFinset_card_of_nodup hJnd, List.toFinset_card_of_nodup hnd] at h2
      exact h2) hlen
    have hpos_J : 1 ≤ J.length := List.length_pos_of_ne_nil hJne
    have hub := hexp J hJnd hJlen
    have hun_pos : 1 ≤ (uniqueNeighbors (kcnfMatrix F) J).length := by
      by_contra h0
      have h0' : (uniqueNeighbors (kcnfMatrix F) J).length = 0 := by omega
      rw [h0', Nat.mul_zero] at hub
      have : 1 ≤ cNum * J.length := Nat.mul_pos hcNum hpos_J
      omega
    cases hu : uniqueNeighbors (kcnfMatrix F) J with
    | nil => rw [hu, List.length_nil] at hun_pos; cases hun_pos
    | cons v _ => exact ⟨v, List.mem_cons_self, by simp⟩
  obtain ⟨a, _, ha⟩ := kcnf_subcritical_sat_avoiding F ∅ (fun _ => false) I hnd hpeel
  exact ⟨a, ha⟩

/-- **Unique-Neighbor 1-Variable Flip Repair (`kcnf_unique_flip_repair`):**
for any `v ∈ uniqueNeighbors (kcnfMatrix F) I`, `uniqueNeighbor_unique_row` locates the unique
row `i₀ ∈ I` touching `v`, and for EVERY assignment `a : Assignment n`, there is a single-variable
override at `v` satisfying `F i₀` while leaving every other clause `i ∈ I` (`i ≠ i₀`) unchanged! -/
theorem kcnf_unique_flip_repair {n k m : Nat} (F : KCNF n k m)
    {I : List (Fin m)} {v : Fin n} (hv : v ∈ uniqueNeighbors (kcnfMatrix F) I) :
    ∃ i₀ ∈ I, kcnfMatrix F i₀ v = true ∧ (∀ i ∈ I, i ≠ i₀ → kcnfMatrix F i v = false) ∧
      ∀ a : Assignment n, ∃ b : Bool,
        (F i₀).toClause.eval (fun w => if w = v then b else a w) = true ∧
        (∀ i ∈ I, i ≠ i₀ →
          (F i).toClause.eval (fun w => if w = v then b else a w) = (F i).toClause.eval a) := by
  obtain ⟨i₀, hi₀I, hMi₀, hother, _⟩ := uniqueNeighbor_unique_row (kcnfMatrix F) hv
  have hr₀ : ∃ r₀ : Fin k, (F i₀ r₀).var = v := by
    dsimp only [kcnfMatrix] at hMi₀
    exact decide_eq_true_eq.mp hMi₀
  obtain ⟨r₀, hr₀_eq⟩ := hr₀
  refine ⟨i₀, hi₀I, hMi₀, hother, fun a => ⟨(F i₀ r₀).sign, ?_, fun i hi hne => ?_⟩⟩
  · rw [KClause.toClause, Clause.eval_eq_true_iff]
    refine ⟨F i₀ r₀, List.mem_map.mpr ⟨r₀, List.mem_finRange r₀, rfl⟩, ?_⟩
    dsimp only [Lit.eval]
    simp [hr₀_eq]
  · refine clause_eval_update_irrel (F i) a v (F i₀ r₀).sign (fun r hr => ?_)
    have htrue : kcnfMatrix F i v = true := by
      dsimp only [kcnfMatrix]
      exact decide_eq_true_eq.mpr ⟨r, hr⟩
    have hfalse := hother i hi hne
    rw [htrue] at hfalse
    cases hfalse

end PNP.RandomKCNFExpansionConcentrationCore

