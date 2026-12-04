/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Nisan91AC0DesignCore
import PNP.Nisan91ParityHardnessPRGCore

/-!
# Nisan (`1991`) Unconditional `AC⁰` PRG, Quasipolynomial Derandomization, and Sharpness

This module is the third of four modules formalizing Noam Nisan, *Pseudorandom bits for constant
depth circuits*, *Combinatorica* 11(1):63–70, 1991 (`doi:10.1007/bf01375474`). It combines the
explicit algebraic designs of `PNP.Nisan91AC0DesignCore` with the hybrid-to-predictor reduction
and unconditional `PARITY` inapproximability of `PNP.Nisan91ParityHardnessPRGCore` to establish
the flagship theorems:

1. **General Design-to-PRG Fooling Theorems (`nisan91_design_fools_ac0`,
   `nisan91_design_fools_ac0_circuit_route`):**
   - Via formula-level leaf-DT collapse: any `(ℓ, a)`-design `D` with `a ≤ r` and
     `(r + 1) * (32 * r) ^ d ≤ ℓ` yields `distAdv (nisanAC0PRG D) C.eval ≤ m * d * (2 * S + 1)^d / 2^(r+1)`.
   - Via direct depth-`(d + 2)` DAG-circuit composition: any `(ℓ, a)`-design `D` with
     `(r + 1) * (32 * r) ^ (d + 2) ≤ ℓ` yields
     `distAdv (nisanAC0PRG D) C.eval ≤ m * (d + 2) * (2 * (S + m * 2^a) + 1)^(d + 2) / 2^(r + 1)`.
2. **Nisan (`1991`) Unconditional `AC⁰` PRG Theorems (`nisan91_unconditional_ac0_prg`,
   `nisan91_unconditional_ac0_prg_rat`, `nisan91_unconditional_ac0_prg_circuit_route`):**
   - Instantiating `polyDesign` at a Bertrand prime `ℓ < q ≤ 2 * ℓ` produces an unconditional
     explicit generator stretching `t = q ^ 2 ≤ 4 * ((r + 1) * (32 * r) ^ d) ^ 2` bits
     (`O_d((log(S · m / ε)) ^ (2 * d + 2))` via formula collapse, and Nisan's textbook
     `O_d((log(S · m / ε)) ^ (2 * d + 6))` via depth-`(d + 2)` circuit composition) to `m` bits
     fooling every well-formed depth-`≤ d`, size-`≤ S` `AC0Circuit m` to error `≤ ε`.
3. **Unconditional `AC⁰`-`BPP` Quasipolynomial Derandomization
   (`nisan91_ac0_derandomization_quasipoly`, `nisan91_ac0_bpp_derandomization`):**
   - Averaging over all `2 ^ t` seeds (`2 ^ (O_d((log(S · m / ε)) ^ (2 * d + 2)))` evaluations)
     deterministically approximates `unifProb C.eval` within `± 1 / invEps` and decides every
     bounded-error (`≥ 2/3` vs `≤ 1/3`) `AC0Circuit m` with zero error.
4. **Concrete Non-Vacuity & Sharpness Witnesses:**
   - Concrete algebraic designs `concreteDesign7` (`q = 7, a = 1`: `49` sets of size `7` in `49`
     bits, overlap `≤ 1`) and `concreteDesign11` (`q = 11, a = 2`: `1,331` sets of size `11` in
     `121` bits, overlap `≤ 2`, strict seed compression `121 < 1,331`).
   - Depth-`1` `OR` sharpness (`depth1_or_fooled_by_log_seed`): `orCircuit m` is fooled to error
     `≤ 1 / invEps` with `t ≤ Nat.log 2 invEps + 1` seed bits (`O(log(1/ε))`).
   - `AC⁰[2]` barrier sharpness (`ac0_mod2_breaks_nisanAC0PRG`, `ac0_mod2_breaks_concreteDesign11`):
     for *every* stretching design (`t < m`), a single depth-`1` `PARITY` gate (`AC⁰[2]`)
     distinguishes `nisanAC0PRG D` from uniform `U_m` with exact advantage `1 / 2`.
-/

set_option autoImplicit false

namespace PNP.Nisan91AC0UnconditionalPRGTheorem

open scoped BigOperators
open PNP.Nisan91AC0DesignCore
open PNP.Nisan91ParityHardnessPRGCore

/-! ## Section 1: General Design-to-PRG Fooling Bounds -/

section DesignFooling

/-- **Design-to-PRG Fooling Theorem (Formula-Level Collapse Route):**
For any `(ℓ, a)`-design `D : NisanDesign m t ℓ a` (`1 ≤ m`) and switching parameter `r ≥ 1` with
`a ≤ r` and `(r + 1) * (32 * r) ^ d ≤ ℓ`, `nisanAC0PRG D` fools every well-formed `AC0Circuit m`
of depth `≤ d` and size `≤ S` to error at most `m * d * (2 * S + 1) ^ d / 2 ^ (r + 1)`. -/
theorem nisan91_design_fools_ac0 {m t ℓ a d S r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (ha : a ≤ r) (hℓ : (r + 1) * (32 * r) ^ d ≤ ℓ)
    (D : NisanDesign m t ℓ a) (C : AC0Circuit m) (hwf : C.WellFormed)
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ S) :
    distAdv (nisanAC0PRG D) C.eval ≤
      ((m * d * (2 * S + 1) ^ d : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) := by
  obtain ⟨F, hF_dep, hF_bw, hF_gc, hF_adv⟩ :=
    nisan91_distinguisher_to_ac0Formula_parity_approx hm D C hwf hdepth hsize
  have hhard := ac0Formula_parity_avg_hardness F hr hF_dep (le_trans hF_bw ha) hℓ
  have hle_abs : unifProb (fun x : Fin ℓ → Bool => F.eval x == parityVec x) - (1 : ℚ) / 2 ≤
      |unifProb (fun x : Fin ℓ → Bool => F.eval x == parityVec x) - (1 : ℚ) / 2| :=
    le_abs_self _
  have hstep1 : distAdv (nisanAC0PRG D) C.eval / (m : ℚ) ≤
      ((d * F.gateCount : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) :=
    le_trans hF_adv (le_trans hle_abs hhard)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hstep2 : distAdv (nisanAC0PRG D) C.eval ≤
      (m : ℚ) * (((d * F.gateCount : Nat) : ℚ) / (2 : ℚ) ^ (r + 1)) :=
    (div_le_iff₀' hm_pos).mp hstep1
  have hgc_nat : m * (d * F.gateCount) ≤ m * d * (2 * S + 1) ^ d := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left m (Nat.mul_le_mul_left d hF_gc)
  have hgc_q : ((m * (d * F.gateCount) : Nat) : ℚ) ≤ ((m * d * (2 * S + 1) ^ d : Nat) : ℚ) := by
    exact_mod_cast hgc_nat
  calc distAdv (nisanAC0PRG D) C.eval
      ≤ (m : ℚ) * (((d * F.gateCount : Nat) : ℚ) / (2 : ℚ) ^ (r + 1)) := hstep2
    _ = ((m * (d * F.gateCount) : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) := by
          rw [← mul_div_assoc]; push_cast; ring
    _ ≤ ((m * d * (2 * S + 1) ^ d : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) :=
          div_le_div_of_nonneg_right hgc_q (by positivity)

/-- **Design-to-PRG Fooling Theorem (Direct DAG-Circuit Composition Route):**
Combines `nisan91_distinguisher_to_ac0_parity_approx` (depth `d + 2`, size `S + m * 2 ^ a`) with
`nisan91_ac0_parity_avg_hardness`: whenever `(r + 1) * (32 * r) ^ (d + 2) ≤ ℓ`, `nisanAC0PRG D`
fools every well-formed depth-`≤ d`, size-`≤ S` `AC0Circuit m` to error at most
`m * (d + 2) * (2 * (S + m * 2 ^ a) + 1) ^ (d + 2) / 2 ^ (r + 1)`. -/
theorem nisan91_design_fools_ac0_circuit_route {m t ℓ a d S r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hℓ : (r + 1) * (32 * r) ^ (d + 2) ≤ ℓ)
    (D : NisanDesign m t ℓ a) (C : AC0Circuit m) (hwf : C.WellFormed)
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ S) :
    distAdv (nisanAC0PRG D) C.eval ≤
      ((m * (d + 2) * (2 * (S + m * 2 ^ a) + 1) ^ (d + 2) : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) := by
  obtain ⟨P, hP_wf, hP_dep, hP_sz, hP_adv⟩ :=
    nisan91_distinguisher_to_ac0_parity_approx hm D C hwf hdepth hsize
  have hhard := nisan91_ac0_parity_avg_hardness P hP_wf hP_dep hP_sz hr hℓ
  have hstep1 : distAdv (nisanAC0PRG D) C.eval / (m : ℚ) ≤
      (((d + 2) * (2 * (S + m * 2 ^ a) + 1) ^ (d + 2) : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) :=
    le_trans hP_adv (le_trans (le_abs_self _) hhard)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hstep2 := (div_le_iff₀' hm_pos).mp hstep1
  calc distAdv (nisanAC0PRG D) C.eval
      ≤ (m : ℚ) * ((((d + 2) * (2 * (S + m * 2 ^ a) + 1) ^ (d + 2) : Nat) : ℚ) /
          (2 : ℚ) ^ (r + 1)) := hstep2
    _ = ((m * (d + 2) * (2 * (S + m * 2 ^ a) + 1) ^ (d + 2) : Nat) : ℚ) /
          (2 : ℚ) ^ (r + 1) := by
          rw [← mul_div_assoc]; push_cast; ring

end DesignFooling

/-! ## Section 2: Unconditional Polylogarithmic-Seed `AC⁰` PRG Theorems -/

section UnconditionalPRG

/-- Explicit overlap parameter `a = ⌊log₂ m⌋` for `polyDesign`. -/
def nisanOverlapParam (m : Nat) : Nat :=
  Nat.log 2 m

/-- Explicit switching parameter `r = O(d · log S + log(m · invEps))` for the formula-collapse
route. -/
def nisanSwitchParam (d S m invEps : Nat) : Nat :=
  (d + 1) * (Nat.log 2 (2 * S + 1) + 1) + Nat.log 2 (m * invEps) + Nat.log 2 (d + 1) + 3

/-- Explicit block size `ℓ = (r + 1) * (32 * r) ^ d = O_d((log(S · m · invEps)) ^ (d + 1))`. -/
def nisanBlockSize (d S m invEps : Nat) : Nat :=
  let r := nisanSwitchParam d S m invEps
  (r + 1) * (32 * r) ^ d

/-- Explicit seed-length upper bound `4 * ℓ ^ 2 = O_d((log(S · m · invEps)) ^ (2 * d + 2))`. -/
def nisanSeedBound (d S m invEps : Nat) : Nat :=
  4 * (nisanBlockSize d S m invEps) ^ 2

/-- `n < 2 ^ (Nat.log 2 n + 1)` for every `n : Nat`. -/
theorem lt_two_pow_log_succ (n : Nat) : n < 2 ^ (Nat.log 2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact Nat.lt_pow_succ_log_self (by decide) n

/-- The switching parameter satisfies `invEps * m * d * (2 * S + 1) ^ d ≤ 2 ^ (r + 1)`. -/
theorem nisanSwitchParam_pow_bound (d S m invEps : Nat) :
    invEps * (m * d * (2 * S + 1) ^ d) ≤ 2 ^ (nisanSwitchParam d S m invEps + 1) := by
  let L := Nat.log 2 (2 * S + 1) + 1
  have hS : 2 * S + 1 ≤ 2 ^ L := le_of_lt (lt_two_pow_log_succ (2 * S + 1))
  have hSd : (2 * S + 1) ^ d ≤ 2 ^ (d * L) := by
    rw [mul_comm d L, pow_mul]
    exact Nat.pow_le_pow_left hS d
  have hme : m * invEps ≤ 2 ^ (Nat.log 2 (m * invEps) + 1) :=
    le_of_lt (lt_two_pow_log_succ (m * invEps))
  have hd : d ≤ 2 ^ (Nat.log 2 (d + 1) + 1) :=
    le_trans (Nat.le_succ d) (le_of_lt (lt_two_pow_log_succ (d + 1)))
  have hexp : d * L + (Nat.log 2 (m * invEps) + 1) + (Nat.log 2 (d + 1) + 1) ≤
      nisanSwitchParam d S m invEps + 1 := by
    dsimp only [nisanSwitchParam, L]
    have h1 : d * (Nat.log 2 (2 * S + 1) + 1) ≤ (d + 1) * (Nat.log 2 (2 * S + 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ d)
    omega
  calc invEps * (m * d * (2 * S + 1) ^ d)
      = (2 * S + 1) ^ d * (m * invEps) * d := by ring
    _ ≤ 2 ^ (d * L) * 2 ^ (Nat.log 2 (m * invEps) + 1) * 2 ^ (Nat.log 2 (d + 1) + 1) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul hSd hme) hd
    _ = 2 ^ (d * L + (Nat.log 2 (m * invEps) + 1) + (Nat.log 2 (d + 1) + 1)) := by
          rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (nisanSwitchParam d S m invEps + 1) := Nat.pow_le_pow_right (by decide) hexp

/-- **Nisan (`1991`) Unconditional `AC⁰` PRG Theorem (`nisan91_unconditional_ac0_prg`):**
For every depth `d`, size bound `S`, output length `m ≥ 1`, and inverse error `invEps ≥ 1`,
there exist a prime `q`, seed length `t = q * q ≤ nisanSeedBound d S m invEps`
(`= 4 * ((r + 1) * (32 * r) ^ d) ^ 2 = O_d((log(S · m · invEps)) ^ (2 * d + 2))`), and explicit
polynomial-graph design `D : NisanDesign m t (nisanBlockSize d S m invEps) (nisanOverlapParam m)`
such that `nisanAC0PRG D` **unconditionally fools every well-formed depth-`≤ d`, size-`≤ S`
`AC0Circuit m` to error `≤ 1 / invEps`**. -/
theorem nisan91_unconditional_ac0_prg (d S m invEps : Nat) (hm : 1 ≤ m) (heps : 1 ≤ invEps) :
    ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m invEps) (nisanOverlapParam m)),
      Nat.Prime q ∧
      q * q ≤ nisanSeedBound d S m invEps ∧
      ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
        distAdv (nisanAC0PRG D) C.eval ≤ (1 : ℚ) / (invEps : ℚ) := by
  let r := nisanSwitchParam d S m invEps
  let ℓ := nisanBlockSize d S m invEps
  let a := nisanOverlapParam m
  have hr : 1 ≤ r := by dsimp only [r, nisanSwitchParam]; omega
  have ha_le_r : a ≤ r := by
    have hlog : Nat.log 2 m ≤ Nat.log 2 (m * invEps) :=
      Nat.log_mono_right (Nat.le_mul_of_pos_right m heps)
    dsimp only [a, r, nisanOverlapParam, nisanSwitchParam]
    omega
  have hℓ_pos : 0 < ℓ := by
    dsimp only [ℓ, nisanBlockSize]
    exact Nat.mul_pos (Nat.succ_pos r) (pow_pos (by omega) d)
  have hℓ_ge2 : 2 ≤ ℓ := by
    dsimp only [ℓ, nisanBlockSize]
    have hpow : 1 ≤ (32 * r) ^ d := Nat.one_le_pow d (32 * r) (by omega)
    have h1 : 2 * 1 ≤ (r + 1) * (32 * r) ^ d := Nat.mul_le_mul (by omega) hpow
    omega
  obtain ⟨q, hq_prime, hℓ_lt_q, hq_le_2ℓ⟩ := Nat.exists_prime_lt_and_le_two_mul ℓ (by omega)
  have hℓ_le_q : ℓ ≤ q := Nat.le_of_lt hℓ_lt_q
  have hm_le_pow : m ≤ q ^ (a + 1) := by
    have h1 : m ≤ 2 ^ (a + 1) := le_of_lt (lt_two_pow_log_succ m)
    have h2 : 2 ≤ q := le_trans hℓ_ge2 hℓ_le_q
    exact le_trans h1 (Nat.pow_le_pow_left h2 (a + 1))
  let D : NisanDesign m (q * q) ℓ a := (polyDesign q ℓ a hq_prime hℓ_le_q).take hm_le_pow
  refine ⟨q, D, hq_prime, ?_, ?_⟩
  · dsimp only [nisanSeedBound]
    have hsq : q * q ≤ (2 * ℓ) * (2 * ℓ) := Nat.mul_le_mul hq_le_2ℓ hq_le_2ℓ
    have heq : (2 * ℓ) * (2 * ℓ) = 4 * ℓ ^ 2 := by ring
    exact le_trans hsq (le_of_eq heq)
  · intro C hwf hdep hsz
    have hfool := nisan91_design_fools_ac0 hm hr ha_le_r le_rfl D C hwf hdep hsz
    have hpow := nisanSwitchParam_pow_bound d S m invEps
    have hpow_q : (invEps : ℚ) * ((m * d * (2 * S + 1) ^ d : Nat) : ℚ) ≤ (2 : ℚ) ^ (r + 1) := by
      exact_mod_cast hpow
    have heps_pos : (0 : ℚ) < (invEps : ℚ) := by exact_mod_cast heps
    have h2r_pos : (0 : ℚ) < (2 : ℚ) ^ (r + 1) := by positivity
    have hfrac : ((m * d * (2 * S + 1) ^ d : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) ≤
        (1 : ℚ) / (invEps : ℚ) := by
      rw [div_le_div_iff₀ h2r_pos heps_pos]
      linarith
    exact le_trans hfool hfrac

/-- Rational-error version of `nisan91_unconditional_ac0_prg`: holds for every `ε : ℚ` with
`0 < ε`, using `invEps = ε.den` (since `0 < ε` implies `1 / ε.den ≤ ε`). -/
theorem nisan91_unconditional_ac0_prg_rat (d S m : Nat) (hm : 1 ≤ m) {ε : ℚ} (hε : 0 < ε) :
    ∃ (q : Nat) (D : NisanDesign m (q * q) (nisanBlockSize d S m ε.den) (nisanOverlapParam m)),
      Nat.Prime q ∧
      q * q ≤ nisanSeedBound d S m ε.den ∧
      ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
        distAdv (nisanAC0PRG D) C.eval ≤ ε := by
  have hden_pos : 1 ≤ ε.den := ε.pos
  obtain ⟨q, D, hq, hseed, hfool⟩ := nisan91_unconditional_ac0_prg d S m ε.den hm hden_pos
  refine ⟨q, D, hq, hseed, fun C hwf hdep hsz => le_trans (hfool C hwf hdep hsz) ?_⟩
  have hnum_pos : (0 : ℤ) < ε.num := Rat.num_pos.mpr hε
  have hnum_ge : (1 : ℚ) ≤ (ε.num : ℚ) := by exact_mod_cast hnum_pos
  have hden_q : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast hden_pos
  have hrat : (ε.num : ℚ) / (ε.den : ℚ) = ε := Rat.num_div_den ε
  conv_rhs => rw [← hrat]
  exact div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_q)

/-- Switching parameter for the direct depth-`(d + 2)` DAG-circuit composition route (yielding
Nisan's textbook `O_d((log(S · m · invEps)) ^ (2 * d + 6))` seed length). -/
def nisanCircuitSwitchParam (d S m invEps : Nat) : Nat :=
  (d + 3) * (Nat.log 2 (2 * (S + m * 2 ^ Nat.log 2 m) + 1) + 1) +
    Nat.log 2 (m * invEps) + Nat.log 2 (d + 3) + 3

/-- Block size for the direct DAG-circuit composition route:
`ℓ_circ = (r + 1) * (32 * r) ^ (d + 2) = O_d((log(S · m · invEps)) ^ (d + 3))`. -/
def nisanCircuitBlockSize (d S m invEps : Nat) : Nat :=
  let r := nisanCircuitSwitchParam d S m invEps
  (r + 1) * (32 * r) ^ (d + 2)

/-- **Nisan (`1991`) Direct DAG-Circuit Route Theorem (`nisan91_unconditional_ac0_prg_circuit_route`):**
Instantiates `nisan91_design_fools_ac0_circuit_route` directly with `polyDesign`, giving seed
length `t = q * q ≤ 4 * ((r + 1) * (32 * r) ^ (d + 2)) ^ 2 = O_d((log(S · m · invEps))^(2*d+6))`. -/
theorem nisan91_unconditional_ac0_prg_circuit_route (d S m invEps : Nat)
    (hm : 1 ≤ m) (heps : 1 ≤ invEps) :
    ∃ (q : Nat)
      (D : NisanDesign m (q * q) (nisanCircuitBlockSize d S m invEps) (nisanOverlapParam m)),
      Nat.Prime q ∧
      q * q ≤ 4 * (nisanCircuitBlockSize d S m invEps) ^ 2 ∧
      ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
        distAdv (nisanAC0PRG D) C.eval ≤ (1 : ℚ) / (invEps : ℚ) := by
  let a := nisanOverlapParam m
  let r := nisanCircuitSwitchParam d S m invEps
  let ℓ := nisanCircuitBlockSize d S m invEps
  have hr : 1 ≤ r := by dsimp only [r, nisanCircuitSwitchParam]; omega
  have hℓ_ge2 : 2 ≤ ℓ := by
    dsimp only [ℓ, nisanCircuitBlockSize]
    have hpow : 1 ≤ (32 * r) ^ (d + 2) := Nat.one_le_pow (d + 2) (32 * r) (by omega)
    have h1 : 2 * 1 ≤ (r + 1) * (32 * r) ^ (d + 2) := Nat.mul_le_mul (by omega) hpow
    omega
  obtain ⟨q, hq_prime, hℓ_lt_q, hq_le_2ℓ⟩ := Nat.exists_prime_lt_and_le_two_mul ℓ (by omega)
  have hℓ_le_q : ℓ ≤ q := Nat.le_of_lt hℓ_lt_q
  have hm_le_pow : m ≤ q ^ (a + 1) := by
    have h1 : m ≤ 2 ^ (a + 1) := le_of_lt (lt_two_pow_log_succ m)
    exact le_trans h1 (Nat.pow_le_pow_left (le_trans hℓ_ge2 hℓ_le_q) (a + 1))
  let D : NisanDesign m (q * q) ℓ a := (polyDesign q ℓ a hq_prime hℓ_le_q).take hm_le_pow
  refine ⟨q, D, hq_prime, ?_, ?_⟩
  · have hsq : q * q ≤ (2 * ℓ) * (2 * ℓ) := Nat.mul_le_mul hq_le_2ℓ hq_le_2ℓ
    have heq : (2 * ℓ) * (2 * ℓ) = 4 * ℓ ^ 2 := by ring
    exact le_trans hsq (le_of_eq heq)
  · intro C hwf hdep hsz
    have hfool := nisan91_design_fools_ac0_circuit_route hm hr le_rfl D C hwf hdep hsz
    let M := 2 * (S + m * 2 ^ a) + 1
    let L := Nat.log 2 M + 1
    have hM : M ≤ 2 ^ L := le_of_lt (lt_two_pow_log_succ M)
    have hMd : M ^ (d + 2) ≤ 2 ^ ((d + 2) * L) := by
      rw [mul_comm (d + 2) L, pow_mul]; exact Nat.pow_le_pow_left hM (d + 2)
    have hme : m * invEps ≤ 2 ^ (Nat.log 2 (m * invEps) + 1) :=
      le_of_lt (lt_two_pow_log_succ (m * invEps))
    have hd2 : d + 2 ≤ 2 ^ (Nat.log 2 (d + 3) + 1) :=
      le_trans (Nat.le_succ (d + 2)) (le_of_lt (lt_two_pow_log_succ (d + 3)))
    have hexp : (d + 2) * L + (Nat.log 2 (m * invEps) + 1) + (Nat.log 2 (d + 3) + 1) ≤ r + 1 := by
      dsimp only [r, nisanCircuitSwitchParam, L, M, a, nisanOverlapParam]
      have h1 : (d + 2) * (Nat.log 2 (2 * (S + m * 2 ^ Nat.log 2 m) + 1) + 1) ≤
          (d + 3) * (Nat.log 2 (2 * (S + m * 2 ^ Nat.log 2 m) + 1) + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ (d + 2))
      omega
    have hpow_nat : invEps * (m * (d + 2) * M ^ (d + 2)) ≤ 2 ^ (r + 1) := by
      calc invEps * (m * (d + 2) * M ^ (d + 2))
          = M ^ (d + 2) * (m * invEps) * (d + 2) := by ring
        _ ≤ 2 ^ ((d + 2) * L) * 2 ^ (Nat.log 2 (m * invEps) + 1) *
              2 ^ (Nat.log 2 (d + 3) + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hMd hme) hd2
        _ = 2 ^ ((d + 2) * L + (Nat.log 2 (m * invEps) + 1) + (Nat.log 2 (d + 3) + 1)) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) hexp
    have hpow_q : (invEps : ℚ) * ((m * (d + 2) * M ^ (d + 2) : Nat) : ℚ) ≤ (2 : ℚ) ^ (r + 1) := by
      exact_mod_cast hpow_nat
    have heps_pos : (0 : ℚ) < (invEps : ℚ) := by exact_mod_cast heps
    have h2r_pos : (0 : ℚ) < (2 : ℚ) ^ (r + 1) := by positivity
    have hfrac : ((m * (d + 2) * M ^ (d + 2) : Nat) : ℚ) / (2 : ℚ) ^ (r + 1) ≤
        (1 : ℚ) / (invEps : ℚ) := by
      rw [div_le_div_iff₀ h2r_pos heps_pos]; linarith
    exact le_trans hfool hfrac

/-- Explicit `O_d((log m) ^ (2 * d + 2))` polylogarithmic seed-length specialization of
`nisan91_unconditional_ac0_prg` for Nisan's canonical parameters `S = m`, `ε = 1 / m`:
the seed length satisfies `t ≤ 4 * (32 ^ d * (2 * d + 9) ^ (d + 1)) ^ 2 * (Nat.log 2 m + 2) ^ (2 * d + 2)`. -/
theorem nisan91_unconditional_ac0_prg_polylog_m (d m : Nat) (hm : 2 ≤ m) :
    ∃ (t : Nat) (G : (Fin t → Bool) → (Fin m → Bool)),
      t ≤ 4 * (32 ^ d * (2 * d + 9) ^ (d + 1)) ^ 2 * (Nat.log 2 m + 2) ^ (2 * d + 2) ∧
      ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ m →
        distAdv G C.eval ≤ (1 : ℚ) / (m : ℚ) := by
  obtain ⟨q, D, _, hseed, hfool⟩ := nisan91_unconditional_ac0_prg d m m m (by omega) (by omega)
  refine ⟨q * q, nisanAC0PRG D, ?_, hfool⟩
  let L := Nat.log 2 m + 2
  have hL_ge2 : 2 ≤ L := by dsimp only [L]; omega
  -- Bound `r + 1 ≤ (2 * d + 9) * L`.
  have hlog_2m1 : Nat.log 2 (2 * m + 1) + 1 ≤ L + 1 := by
    have hlt : 2 * m + 1 < 2 ^ (Nat.log 2 m + 3) := by
      have hm_lt := lt_two_pow_log_succ m
      have hpow : 2 ^ (Nat.log 2 m + 3) = 4 * 2 ^ (Nat.log 2 m + 1) := by
        rw [show Nat.log 2 m + 3 = (Nat.log 2 m + 1) + 2 from by omega, pow_add]; ring
      omega
    have hle : Nat.log 2 (2 * m + 1) < Nat.log 2 m + 3 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
    dsimp only [L]; omega
  have hlog_mm : Nat.log 2 (m * m) ≤ 2 * L := by
    have hlt : m * m < 2 ^ (2 * (Nat.log 2 m + 1)) := by
      have hm_lt := lt_two_pow_log_succ m
      have hmul : m * m < 2 ^ (Nat.log 2 m + 1) * 2 ^ (Nat.log 2 m + 1) :=
        Nat.mul_lt_mul'' hm_lt hm_lt
      rw [← pow_add, show (Nat.log 2 m + 1) + (Nat.log 2 m + 1) = 2 * (Nat.log 2 m + 1) from by omega] at hmul
      exact hmul
    have hle : Nat.log 2 (m * m) < 2 * (Nat.log 2 m + 1) :=
      (Nat.log_lt_iff_lt_pow (by decide) (by nlinarith)).mpr hlt
    dsimp only [L]; omega
  have hlog_d : Nat.log 2 (d + 1) ≤ d := by
    have hlt : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    have hle : Nat.log 2 (d + 1) < d + 1 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
    omega
  have hr1 : nisanSwitchParam d m m m + 1 ≤ (2 * d + 9) * L := by
    dsimp only [nisanSwitchParam]
    have h1 : (d + 1) * (Nat.log 2 (2 * m + 1) + 1) ≤ (d + 1) * (L + 1) :=
      Nat.mul_le_mul_left _ hlog_2m1
    have h2 : (d + 1) * (L + 1) + 2 * L + d + 4 ≤ (2 * d + 9) * L := by nlinarith
    omega
  have hr_le : nisanSwitchParam d m m m ≤ (2 * d + 9) * L := by omega
  have hblk : nisanBlockSize d m m m ≤ 32 ^ d * (2 * d + 9) ^ (d + 1) * L ^ (d + 1) := by
    dsimp only [nisanBlockSize]
    calc (nisanSwitchParam d m m m + 1) * (32 * nisanSwitchParam d m m m) ^ d
        ≤ ((2 * d + 9) * L) * (32 * ((2 * d + 9) * L)) ^ d :=
            Nat.mul_le_mul hr1 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 hr_le) d)
      _ = 32 ^ d * (2 * d + 9) ^ (d + 1) * L ^ (d + 1) := by
            rw [Nat.mul_pow, Nat.mul_pow, pow_succ, pow_succ]; ring
  calc q * q ≤ 4 * (nisanBlockSize d m m m) ^ 2 := hseed
    _ ≤ 4 * (32 ^ d * (2 * d + 9) ^ (d + 1) * L ^ (d + 1)) ^ 2 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hblk 2)
    _ = 4 * (32 ^ d * (2 * d + 9) ^ (d + 1)) ^ 2 * L ^ (2 * d + 2) := by
        rw [Nat.mul_pow, ← pow_mul, show (d + 1) * 2 = 2 * d + 2 from by ring]; ring

end UnconditionalPRG

/-! ## Section 3: Unconditional `AC⁰`-`BPP` Quasipolynomial Derandomization -/

section Derandomization

/-- Deterministic acceptance-probability estimator averaging `C.eval (G z)` over all `2 ^ t` seeds
`z : Fin t → Bool`. -/
def detAvgPRG {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (C : AC0Circuit m) : ℚ :=
  genProb G C.eval

/-- Deterministic majority decision obtained by thresholding `detAvgPRG G C` at `1 / 2`. -/
def detDecidePRG {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (C : AC0Circuit m) : Bool :=
  decide ((1 : ℚ) / 2 ≤ detAvgPRG G C)

/-- A Boolean predicate `E` on `{0, 1}^m` decides answer `ans : Bool` with two-sided bounded error
(`≥ 2 / 3` on `true`, `≤ 1 / 3` on `false`). -/
def HasBoundedError {m : Nat} (E : (Fin m → Bool) → Bool) (ans : Bool) : Prop :=
  if ans = true then (2 : ℚ) / 3 ≤ unifProb E else unifProb E ≤ (1 : ℚ) / 3

/-- **Unconditional Quasipolynomial Acceptance-Probability Approximation for `AC⁰`
(`nisan91_ac0_derandomization_quasipoly`):**
For every `d, S, m ≥ 1, invEps ≥ 1`, there exists an explicit Nisan generator `G` with seed length
`t ≤ nisanSeedBound d S m invEps = O_d((log(S · m · invEps)) ^ (2 * d + 2))` (so deterministic
seed enumeration evaluates `C` at `2 ^ t ≤ 2 ^ (nisanSeedBound d S m invEps)` seeds —
quasipolynomial in `S, m, invEps`) whose deterministic average `detAvgPRG G C` approximates
`unifProb C.eval` within `± 1 / invEps` for every well-formed depth-`≤ d`, size-`≤ S`
`AC0Circuit m`. -/
theorem nisan91_ac0_derandomization_quasipoly (d S m invEps : Nat)
    (hm : 1 ≤ m) (heps : 1 ≤ invEps) :
    ∃ (t : Nat) (G : (Fin t → Bool) → (Fin m → Bool)),
      t ≤ nisanSeedBound d S m invEps ∧
      2 ^ t ≤ 2 ^ nisanSeedBound d S m invEps ∧
      ∀ C : AC0Circuit m, C.WellFormed → C.depth ≤ d → C.size ≤ S →
        |detAvgPRG G C - unifProb C.eval| ≤ (1 : ℚ) / (invEps : ℚ) := by
  obtain ⟨q, D, _, hseed, hfool⟩ := nisan91_unconditional_ac0_prg d S m invEps hm heps
  exact ⟨q * q, nisanAC0PRG D, hseed, Nat.pow_le_pow_right (by decide) hseed, hfool⟩

/-- **Unconditional Quasipolynomial `AC⁰`-`BPP` Derandomization (`nisan91_ac0_bpp_derandomization`):**
Setting `invEps = 7` (`1 / 7 < 1 / 6`), deterministic enumeration over all `2 ^ t` seeds
(`t ≤ nisanSeedBound d S m 7 = O_d((log(S · m)) ^ (2 * d + 2))`) decides every well-formed
bounded-error depth-`≤ d`, size-`≤ S` `AC0Circuit m` with zero error. -/
theorem nisan91_ac0_bpp_derandomization (d S m : Nat) (hm : 1 ≤ m) :
    ∃ (t : Nat) (G : (Fin t → Bool) → (Fin m → Bool)),
      t ≤ nisanSeedBound d S m 7 ∧
      2 ^ t ≤ 2 ^ nisanSeedBound d S m 7 ∧
      ∀ (C : AC0Circuit m) (ans : Bool),
        C.WellFormed → C.depth ≤ d → C.size ≤ S →
        HasBoundedError C.eval ans → detDecidePRG G C = ans := by
  obtain ⟨t, G, ht, hpow, happrox⟩ := nisan91_ac0_derandomization_quasipoly d S m 7 hm (by omega)
  refine ⟨t, G, ht, hpow, fun C ans hwf hdep hsz hbe => ?_⟩
  have hdiff := happrox C hwf hdep hsz
  have habs := abs_sub_le_iff.mp hdiff
  unfold detDecidePRG
  cases ans with
  | true =>
      have hge : (2 : ℚ) / 3 ≤ unifProb C.eval := by simpa [HasBoundedError] using hbe
      have hdet : (1 : ℚ) / 2 ≤ detAvgPRG G C := by linarith
      exact decide_eq_true hdet
  | false =>
      have hle : unifProb C.eval ≤ (1 : ℚ) / 3 := by simpa [HasBoundedError] using hbe
      have hdet : ¬ ((1 : ℚ) / 2 ≤ detAvgPRG G C) := by linarith
      exact decide_eq_false hdet

end Derandomization

/-! ## Section 4: Concrete Non-Vacuity Designs and Depth / `AC⁰[2]` Sharpness Witnesses -/

section ConcreteAndSharpness

/-- Concrete algebraic design at `q = 7, a = 1`: `49` subsets of size `7` inside `Fin 49` with
pairwise overlap at most `1`. -/
def concreteDesign7 : NisanDesign 49 49 7 1 :=
  polyDesignFull 7 1 (by decide)

/-- Non-vacuity witness for `concreteDesign7`: `49` sets, exact cardinality `7`, pairwise overlap
`≤ 1`. -/
theorem concreteDesign7_spec :
    (∀ i : Fin 49, (concreteDesign7.sets i).card = 7) ∧
    (∀ i j : Fin 49, i ≠ j → (concreteDesign7.sets i ∩ concreteDesign7.sets j).card ≤ 1) :=
  ⟨concreteDesign7.card_eq, concreteDesign7.inter_le⟩

/-- Concrete algebraic design at `q = 11, a = 2`: `1,331` subsets of size `11` inside `Fin 121`
with pairwise overlap at most `2` (strict seed compression `121 → 1,331` bits). -/
def concreteDesign11 : NisanDesign 1331 121 11 2 :=
  polyDesignFull 11 2 (by decide)

/-- Non-vacuity and strict seed-compression witness for `concreteDesign11`: `1,331` sets of size
`11` inside `121` bits (`121 < 1,331`), with pairwise overlap `≤ 2`. -/
theorem concreteDesign11_spec :
    121 < 1331 ∧
    (∀ i : Fin 1331, (concreteDesign11.sets i).card = 11) ∧
    (∀ i j : Fin 1331, i ≠ j → (concreteDesign11.sets i ∩ concreteDesign11.sets j).card ≤ 2) :=
  ⟨by decide, concreteDesign11.card_eq, concreteDesign11.inter_le⟩

/-- Single unbounded fan-in `OR` gate on `m` inputs (well-formed, `size = 1`, `depth = 1`). -/
def orCircuit (m : Nat) : AC0Circuit m :=
  ⟨[.orGate ((List.finRange m).map fun i => WireRef.input i true)], .gate 0 true⟩

/-- `orCircuit m` is well-formed, has `size = 1`, `depth = 1`, and computes `OR_m`. -/
theorem orCircuit_spec (m : Nat) :
    (orCircuit m).WellFormed ∧
    (orCircuit m).size = 1 ∧
    (orCircuit m).depth = 1 ∧
    ∀ x : Fin m → Bool, (orCircuit m).eval x = decide (∃ i : Fin m, x i = true) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · constructor
    · rfl
    · intro ⟨i, hi⟩
      have hi0 : i = 0 := by simp [orCircuit] at hi; omega
      subst hi0
      simp [orCircuit, AC0Gate.valid, WireRef.valid]
  · unfold AC0Circuit.depth gateDepths gateDepthsFrom orCircuit
    simp only [List.foldl_cons, List.foldl_nil, List.nil_append, AC0Gate.depthOf]
    have h0 : ((List.finRange m).map fun i => WireRef.input i true).foldl
        (fun acc r => max acc (r.depthOf [])) 0 = 0 := by
      apply Nat.le_zero.mp
      apply foldl_max_map_le le_rfl
      intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      rfl
    rw [h0]; rfl
  · intro x
    simp only [AC0Circuit.eval, orCircuit, evalGates, List.foldl_cons, List.foldl_nil,
      List.nil_append, WireRef.eval, List.getD_cons_zero, ↓reduceIte, AC0Gate.eval]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨r, hr, hrv⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨i, by simpa [WireRef.eval] using hrv⟩
    · rintro ⟨i, hi⟩
      exact ⟨WireRef.input i true, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        by simpa [WireRef.eval] using hi⟩

/-- Exact uniform acceptance probability of `orCircuit m`: `1 - 1 / 2 ^ m`. -/
theorem unifProb_orCircuit (m : Nat) :
    unifProb (orCircuit m).eval = 1 - (1 : ℚ) / (2 : ℚ) ^ m := by
  have hneg : unifProb (fun x => !(orCircuit m).eval x) = (1 : ℚ) / (2 : ℚ) ^ m := by
    unfold unifProb
    have hfilt : Finset.univ.filter (fun x : Fin m → Bool => (!(orCircuit m).eval x) = true) =
        {fun _ : Fin m => false} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        (orCircuit_spec m).2.2.2 x, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
      constructor
      · intro hx; funext i; exact Bool.eq_false_iff.mpr (hx i)
      · intro hx i; rw [hx]; simp
    rw [hfilt, Finset.card_singleton]
    simp
  have hnot := unifProb_not (orCircuit m).eval
  linarith

/-- **Depth-`1` `OR` Sharpness Witness (`depth1_or_fooled_by_log_seed`):**
A depth-`1`, size-`1` `OR_m` circuit is fooled to error `≤ 1 / invEps` by Nisan's generator over
`NisanDesign.singletonDesign m t ht` with logarithmic seed length
`t = min m (Nat.log 2 invEps + 1) ≤ Nat.log 2 invEps + 1` (`O(log(1/ε))`). -/
theorem depth1_or_fooled_by_log_seed (m invEps : Nat) (hm : 1 ≤ m) (heps : 1 ≤ invEps) :
    let t := min m (Nat.log 2 invEps + 1)
    ∃ (ht : 0 < t),
      t ≤ Nat.log 2 invEps + 1 ∧
      distAdv (nisanAC0PRG (NisanDesign.singletonDesign m t ht)) (orCircuit m).eval ≤
        (1 : ℚ) / (invEps : ℚ) := by
  intro t
  have ht : 0 < t := Nat.lt_min.mpr ⟨hm, Nat.succ_pos _⟩
  have ht_le_m : t ≤ m := Nat.min_le_left _ _
  have ht_le_log : t ≤ Nat.log 2 invEps + 1 := Nat.min_le_right _ _
  refine ⟨ht, ht_le_log, ?_⟩
  let D := NisanDesign.singletonDesign m t ht
  -- `orCircuit m` outputs `false` on `nisanAC0PRG D z` iff `z = fun _ => false`.
  have hgen_neg : genProb (nisanAC0PRG D) (fun y => !(orCircuit m).eval y) =
      (1 : ℚ) / (2 : ℚ) ^ t := by
    unfold genProb
    have hfilt : Finset.univ.filter
        (fun z : Fin t → Bool => (!(orCircuit m).eval (nisanAC0PRG D z)) = true) =
        {fun _ : Fin t => false} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        (orCircuit_spec m).2.2.2, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
      constructor
      · intro hz
        funext j
        have hj_lt : j.val < m := lt_of_lt_of_le j.isLt ht_le_m
        have hspec := hz ⟨j.val, hj_lt⟩
        rw [nisanAC0PRG_eq_parityOnSet] at hspec
        simp only [D, NisanDesign.singletonDesign, parityOnSet_singleton] at hspec
        have hmod : (⟨j.val % t, Nat.mod_lt j.val ht⟩ : Fin t) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.isLt)
        rw [hmod] at hspec
        exact Bool.eq_false_iff.mpr hspec
      · intro hz i
        rw [nisanAC0PRG_eq_parityOnSet]
        simp only [D, NisanDesign.singletonDesign, parityOnSet_singleton, hz]
        simp
    rw [hfilt, Finset.card_singleton]
    simp
  have hgen : genProb (nisanAC0PRG D) (orCircuit m).eval = 1 - (1 : ℚ) / (2 : ℚ) ^ t := by
    have hnot := genProb_not (nisanAC0PRG D) (orCircuit m).eval
    linarith
  unfold distAdv
  rw [hgen, unifProb_orCircuit]
  have hpow_le : (2 : ℚ) ^ t ≤ (2 : ℚ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) ht_le_m
  have h2t_pos : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
  have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hfrac_le : (1 : ℚ) / (2 : ℚ) ^ m ≤ (1 : ℚ) / (2 : ℚ) ^ t :=
    one_div_le_one_div_of_le h2t_pos hpow_le
  have hdiff : |(1 - (1 : ℚ) / (2 : ℚ) ^ t) - (1 - (1 : ℚ) / (2 : ℚ) ^ m)| =
      (1 : ℚ) / (2 : ℚ) ^ t - (1 : ℚ) / (2 : ℚ) ^ m := by
    rw [show (1 - (1 : ℚ) / (2 : ℚ) ^ t) - (1 - (1 : ℚ) / (2 : ℚ) ^ m) =
        -((1 : ℚ) / (2 : ℚ) ^ t - (1 : ℚ) / (2 : ℚ) ^ m) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  rw [hdiff]
  by_cases hmk : m ≤ Nat.log 2 invEps + 1
  · have hteq : t = m := Nat.min_eq_left hmk
    rw [hteq, sub_self]
    positivity
  · have hteq : t = Nat.log 2 invEps + 1 := Nat.min_eq_right (by omega)
    rw [hteq]
    have hlog : invEps ≤ 2 ^ (Nat.log 2 invEps + 1) := le_of_lt (lt_two_pow_log_succ invEps)
    have hlog_q : (invEps : ℚ) ≤ (2 : ℚ) ^ (Nat.log 2 invEps + 1) := by exact_mod_cast hlog
    have hinv_le : (1 : ℚ) / (2 : ℚ) ^ (Nat.log 2 invEps + 1) ≤ (1 : ℚ) / (invEps : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast heps) hlog_q
    have h2m_nonneg : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ m := by positivity
    linarith

/-- Dual `GF(2)` linear map summing the indicator vectors of `D.sets i` over `i` with `c i = true`. -/
def designDualLinear {m t ℓ a : Nat} (D : NisanDesign m t ℓ a)
    (c : Fin m → Bool) : Fin t → Bool :=
  fun p => parityOnSet (Finset.univ.filter fun i : Fin m => c i = true ∧ p ∈ D.sets i) (fun _ => true)

/-- `designDualLinear D` is `GF(2)`-linear (`xor`-homomorphism). -/
theorem designDualLinear_xor {m t ℓ a : Nat} (D : NisanDesign m t ℓ a)
    (c₁ c₂ : Fin m → Bool) :
    designDualLinear D (fun i => xor (c₁ i) (c₂ i)) =
      fun p => xor (designDualLinear D c₁ p) (designDualLinear D c₂ p) := by
  funext p
  unfold designDualLinear
  rw [← parityOnSet_symmDiff]
  congr 1
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  cases c₁ i <;> cases c₂ i <;> by_cases hp : p ∈ D.sets i <;> simp [hp]

/-- Adjointness of `nisanAC0PRG D` and `designDualLinear D`: the parity over `K` of `nisanAC0PRG D z`
equals the parity of `z` on the dual support `{p | designDualLinear D (1_K) p = true}`. -/
theorem parityOnSet_nisanAC0PRG_eq_dual {m t ℓ a : Nat} (D : NisanDesign m t ℓ a)
    (c : Fin m → Bool) (z : Fin t → Bool) :
    parityOnSet (Finset.univ.filter fun i : Fin m => c i = true) (nisanAC0PRG D z) =
      parityOnSet (Finset.univ.filter fun p : Fin t => designDualLinear D c p = true) z := by
  apply boolSign_injective
  rw [boolSign_parityOnSet, boolSign_parityOnSet]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => c i = true),
      boolSign (nisanAC0PRG D z i) =
      ∏ i : Fin m, ∏ p : Fin t, if c i = true ∧ p ∈ D.sets i then boolSign (z p) else 1 := by
    rw [Finset.prod_filter]
    have hinner : ∀ i : Fin m,
        (if c i = true then boolSign (nisanAC0PRG D z i) else 1) =
          ∏ p : Fin t, if c i = true ∧ p ∈ D.sets i then boolSign (z p) else 1 := by
      intro i
      by_cases hci : c i = true
      · simp only [hci, true_and, ↓reduceIte, nisanAC0PRG_eq_parityOnSet, boolSign_parityOnSet,
          Finset.prod_ite_mem, Finset.univ_inter]
      · simp [hci]
    exact Finset.prod_congr rfl fun i _ => hinner i
  rw [h1, Finset.prod_comm]
  have h2 : ∏ p : Fin t, (∏ i : Fin m, if c i = true ∧ p ∈ D.sets i then boolSign (z p) else 1) =
      ∏ p : Fin t, if designDualLinear D c p = true then boolSign (z p) else 1 := by
    apply Finset.prod_congr rfl
    intro p _
    let S := Finset.univ.filter fun i : Fin m => c i = true ∧ p ∈ D.sets i
    have hS : (∏ i : Fin m, if c i = true ∧ p ∈ D.sets i then boolSign (z p) else 1) =
        boolSign (z p) ^ S.card := by
      rw [← Finset.prod_filter, Finset.prod_const]
    have hdual : boolSign (designDualLinear D c p) = (-1 : ℤ) ^ S.card := by
      unfold designDualLinear
      rw [boolSign_parityOnSet]
      change (∏ _i ∈ S, boolSign true) = (-1 : ℤ) ^ S.card
      simp [boolSign]
    rw [hS]
    cases hz : z p with
    | false =>
        simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_pow, ite_self]
    | true =>
        simp only [boolSign, ↓reduceIte]
        cases hd : designDualLinear D c p with
        | true =>
            simp only [hd, boolSign, ↓reduceIte] at hdual
            simp [← hdual]
        | false =>
            simp only [hd, boolSign, Bool.false_eq_true, ↓reduceIte] at hdual
            simp [← hdual]
  rw [h2, Finset.prod_filter]

/-- **`AC⁰[2]` Barrier Sharpness Witness (`ac0_mod2_breaks_nisanAC0PRG`):**
For *every* design `D : NisanDesign m t ℓ a` achieving strict seed compression (`t < m`), there
exists a nonempty subset `K ⊆ Fin m` such that the single depth-`1` `AC⁰[2]` parity gate
`y ↦ parityOnSet K y` evaluates to `false` on every generator output (`genProb = 0`), while
accepting exactly `1 / 2` of uniform `U_m` — distinguishing `nisanAC0PRG D` from uniform `U_m`
with exact advantage `1 / 2`. This shows why `PARITY ∉ AC⁰` is essential and why Nisan's
`PARITY`-based generator cannot fool `AC⁰[2]`. -/
theorem ac0_mod2_breaks_nisanAC0PRG {m t ℓ a : Nat} (D : NisanDesign m t ℓ a) (hstretch : t < m) :
    ∃ K : Finset (Fin m), K.Nonempty ∧
      (∀ z : Fin t → Bool, parityOnSet K (nisanAC0PRG D z) = false) ∧
      genProb (nisanAC0PRG D) (parityOnSet K) = 0 ∧
      unifProb (parityOnSet K) = (1 : ℚ) / 2 ∧
      distAdv (nisanAC0PRG D) (parityOnSet K) = (1 : ℚ) / 2 := by
  have hcard_lt : Fintype.card (Fin t → Bool) < Fintype.card (Fin m → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) hstretch
  obtain ⟨c₁, c₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (designDualLinear D) hcard_lt
  let c : Fin m → Bool := fun i => xor (c₁ i) (c₂ i)
  let K : Finset (Fin m) := Finset.univ.filter fun i : Fin m => c i = true
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    funext i
    have hnot : i ∉ K := by rw [hempty]; simp
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, c] at hnot
    cases h1 : c₁ i <;> cases h2 : c₂ i <;> simp [h1, h2] at hnot ⊢
  have hdual_zero : ∀ p : Fin t, designDualLinear D c p = false := by
    intro p
    have hlin := congrFun (designDualLinear_xor D c₁ c₂) p
    dsimp only [c]
    rw [hlin, heq, Bool.xor_self]
  have hall_false : ∀ z : Fin t → Bool, parityOnSet K (nisanAC0PRG D z) = false := by
    intro z
    dsimp only [K]
    rw [parityOnSet_nisanAC0PRG_eq_dual D c z]
    have hempty : Finset.univ.filter (fun p : Fin t => designDualLinear D c p = true) = ∅ := by
      ext p; simp [hdual_zero p]
    rw [hempty, parityOnSet_empty]
  have hgen0 : genProb (nisanAC0PRG D) (parityOnSet K) = 0 := by
    unfold genProb
    have hempty : Finset.univ.filter
        (fun z : Fin t → Bool => parityOnSet K (nisanAC0PRG D z) = true) = ∅ := by
      ext z; simp [hall_false z]
    rw [hempty]; simp
  have hunif : unifProb (parityOnSet K) = (1 : ℚ) / 2 := unifProb_parityOnSet_eq_half hK_ne
  refine ⟨K, hK_ne, hall_false, hgen0, hunif, ?_⟩
  unfold distAdv
  rw [hgen0, hunif]
  norm_num

/-- Concrete `AC⁰[2]` sharpness instantiation on `concreteDesign11` (`121 → 1,331` bits):
a single depth-`1` `PARITY` gate distinguishes `nisanAC0PRG concreteDesign11` from uniform `U_{1331}`
with exact advantage `1 / 2`. -/
theorem ac0_mod2_breaks_concreteDesign11 :
    ∃ K : Finset (Fin 1331), K.Nonempty ∧
      (∀ z : Fin 121 → Bool, parityOnSet K (nisanAC0PRG concreteDesign11 z) = false) ∧
      distAdv (nisanAC0PRG concreteDesign11) (parityOnSet K) = (1 : ℚ) / 2 := by
  obtain ⟨K, hne, hfalse, _, _, hadv⟩ :=
    ac0_mod2_breaks_nisanAC0PRG concreteDesign11 (by decide)
  exact ⟨K, hne, hfalse, hadv⟩

end ConcreteAndSharpness

end PNP.Nisan91AC0UnconditionalPRGTheorem
