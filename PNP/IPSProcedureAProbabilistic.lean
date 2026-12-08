/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IPSRandomRestrictionCore

/-!
# Finite Rational Procedure `A(L)` and Unconditional Proof of `IPSLayerCollapse 2 2`

This module formalizes the finite probabilistic argument of Impagliazzo, Paturi, and Saks
(*Size-depth tradeoffs for threshold circuits*, STOC 1993, `doi:10.1145/167088.167233`;
*SIAM J. Comput.* 26(3):693–715, 1997, `doi:10.1137/S0097539792282965`) over an explicit finite
sample space with exact `ℚ`-rational arithmetic (no measure theory), culminating in an
unconditional proof of `IPSLayerCollapse 2 2` for all arbitrary-weight threshold circuits.

1. **Discrete Procedure `A(R, H)` (`Section 1`).** Given a family `F : Fin g → GenMonotoneFn n`
   of generalized monotone functions and resolution parameters `R, H ≥ 1` (representing the ratio
   `L = R / H`), we form the finite uniform sample space
   `SampleSpace F R H := (Fin g → Fin R) × (∀ i : Fin n, Fin (varDeg F i * R + H))`.
   Each sample `(lam, U)` defines an initial partial restriction `initRestr F R H (lam, U)` and,
   for every gate `k`, an integer threshold vector `gateThresh F R H lam U k` independent of
   `lam k` whose monotone sweep `alphaSweep` matches `restrMin` at `lam k` and `restrMax` at
   `lam k + H` on `(F k).supp` (`alphaSweep_eq_restrMin_on_supp`,
   `alphaSweep_add_eq_restrMax_on_supp`). Deleting every free variable `i ∈ (F k).supp` other
   than the unique jump variable `j*(k)` of any non-constant gate `k` yields the altered partial
   restriction `procedureARestr F R H ω`, under which every gate `F k` deterministically collapses
   to a literal (`procedureARestr_all_literals`).
2. **Exact Finite Counting and Rational Expectation (`Section 2`).** Factoring `SampleSpace`
   along single coordinates proves:
   - `card_initFree_eq`: each variable `i` is initially free with exact probability
     `H / (varDeg F i * R + H) = 1 / (1 + L * d_i)`.
   - `card_deletedByGate_le`: each gate `k ∈ gatesOf F i` deletes variable `i` with probability
     at most `H * (H + 1) / (R * (varDeg F i * R + H)) = (1 / L + 1 / R) / (1 + L * d_i)` via
     `bad_pair_card_le_jump`.
   - `expected_freeCount_ge_per_var`: summing over `i : Fin n` yields
     `E[|F̃|] ≥ ∑ i, (1 - d_i * c) / (1 + L * d_i)` where `L = R / H` and `c = (H + 1) / R`.
3. **Rational Cauchy–Schwarz Convexity and Unconditional `IPSLayerCollapse 2 2` (`Section 3`).**
   An elementary rational sum-of-squares proof (`sum_inv_pos_ge`) gives the Jensen bound
   `E[|F̃|] ≥ n * (n - c * W) / (n + L * W)`. Setting `R = 2 * W * K` and `H = n * K` (so
   `L = 2 * W / n = 2 * δ`) achieves `E[|F̃|] ≥ (n^3 - n^2 / K) / (4 * W^2 + 2 * n^2)` for every
   `K ≥ 1` (`ips_procedureA_expected_free_ge`). Taking `K = n^2 + 1` makes `n^2 / K < 1`, so
   finite averaging extracts a concrete partial restriction satisfying the exact integer bound
   `n ^ 3 ≤ m * (4 * W ^ 2 + 2 * n ^ 2)` (`ips_genMonotone_family_collapse`). Handling the
   boundary cases `n = 0` and `W = 0` yields the unconditional theorem
   `ips_layer_collapse_2_2 : IPSLayerCollapse 2 2`.

All definitions and proofs in this module rely only on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

set_option autoImplicit false

namespace PNP.IPSProcedureAProbabilistic

open PNP.ThresholdGateRestrictionCore
open PNP.IPSWireEliminationSwitching
open PNP.IPSGeneralizedMonotoneCore
open PNP.IPSRandomRestrictionCore

/-! ## Section 1: Discrete Procedure `A(R, H)` and Deterministic Literal Collapse -/

section ProcedureADef

variable {n g : Nat}

/-- The finite set of gates in family `F` whose support contains coordinate `i`. -/
def gatesOf (F : Fin g → GenMonotoneFn n) (i : Fin n) : Finset (Fin g) :=
  Finset.univ.filter fun k => i ∈ (F k).supp

/-- Membership characterization for `gatesOf`. -/
@[simp] theorem mem_gatesOf {F : Fin g → GenMonotoneFn n} {i : Fin n} {k : Fin g} :
    k ∈ gatesOf F i ↔ i ∈ (F k).supp := by
  simp [gatesOf]

/-- Fan-out degree of variable `i` in family `F`: the number of gates depending on `i`. -/
def varDeg (F : Fin g → GenMonotoneFn n) (i : Fin n) : Nat :=
  (gatesOf F i).card

/-- Total support wire count of family `F`: the sum of support sizes across all gates. -/
def totalWires (F : Fin g → GenMonotoneFn n) : Nat :=
  ∑ k : Fin g, (F k).supp.card

/-- Double-counting identity: the sum of variable degrees equals `totalWires F`. -/
theorem sum_varDeg_eq_totalWires (F : Fin g → GenMonotoneFn n) :
    ∑ i : Fin n, varDeg F i = totalWires F := by
  unfold varDeg totalWires gatesOf
  have h1 : ∀ i : Fin n,
      (Finset.univ.filter fun k : Fin g => i ∈ (F k).supp).card =
        ∑ k : Fin g, if i ∈ (F k).supp then 1 else 0 := fun i => by
    rw [Finset.card_filter]
  have h2 : ∀ k : Fin g,
      (F k).supp.card = ∑ i : Fin n, if i ∈ (F k).supp then 1 else 0 := fun k => by
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- The discrete gate-parameter space `Fin g → Fin R`. -/
abbrev LamSpace (g R : Nat) : Type :=
  Fin g → Fin R

/-- The discrete variable-threshold space `∀ i : Fin n, Fin (varDeg F i * R + H)`. -/
abbrev USpace (F : Fin g → GenMonotoneFn n) (R H : Nat) : Type :=
  ∀ i : Fin n, Fin (varDeg F i * R + H)

/-- The finite uniform sample space for discrete Procedure `A(R, H)`. -/
abbrev SampleSpace (F : Fin g → GenMonotoneFn n) (R H : Nat) : Type :=
  LamSpace g R × USpace F R H

/-- Whenever `0 < R` and `0 < H`, the finite sample space has strictly positive cardinality. -/
theorem card_sampleSpace_pos (F : Fin g → GenMonotoneFn n) {R H : Nat} (hR : 0 < R) (hH : 0 < H) :
    0 < Fintype.card (SampleSpace F R H) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  apply Nat.mul_pos
  · apply Finset.prod_pos
    intro _ _
    simp [hR]
  · apply Finset.prod_pos
    intro i _
    simp only [Fintype.card_fin]
    omega

/-- Signed contribution of gate `k` to variable `i`'s threshold sum `S_i(lam)`. -/
def gateTerm (F : Fin g → GenMonotoneFn n) (R : Nat) (lam : LamSpace g R)
    (k : Fin g) (i : Fin n) : Nat :=
  if (F k).pol i then (lam k).val else R - 1 - (lam k).val

/-- Every gate contribution is strictly less than `R`. -/
theorem gateTerm_lt (F : Fin g → GenMonotoneFn n) {R : Nat}
    (lam : LamSpace g R) (k : Fin g) (i : Fin n) : gateTerm F R lam k i < R := by
  unfold gateTerm
  have hlt := (lam k).isLt
  split_ifs <;> omega

/-- Every gate contribution is at most `R`. -/
theorem gateTerm_le (F : Fin g → GenMonotoneFn n) {R : Nat}
    (lam : LamSpace g R) (k : Fin g) (i : Fin n) : gateTerm F R lam k i ≤ R :=
  le_of_lt (gateTerm_lt F lam k i)

/-- The threshold sum `S_i(lam)` for variable `i`. -/
def varSum (F : Fin g → GenMonotoneFn n) (R : Nat) (lam : LamSpace g R) (i : Fin n) : Nat :=
  ∑ k ∈ gatesOf F i, gateTerm F R lam k i

/-- Upper bound `varSum F R lam i ≤ varDeg F i * R`. -/
theorem varSum_le (F : Fin g → GenMonotoneFn n) {R : Nat}
    (lam : LamSpace g R) (i : Fin n) : varSum F R lam i ≤ varDeg F i * R := by
  unfold varSum varDeg
  calc ∑ k ∈ gatesOf F i, gateTerm F R lam k i
      ≤ ∑ _k ∈ gatesOf F i, R := Finset.sum_le_sum fun k _ => gateTerm_le F lam k i
    _ = (gatesOf F i).card * R := by simp

/-- Residual sum `A_{k, j}(lam)` excluding gate `k`: independent of `lam k`. -/
def resSum (F : Fin g → GenMonotoneFn n) (R : Nat) (lam : LamSpace g R)
    (k : Fin g) (j : Fin n) : Nat :=
  ∑ k' ∈ (gatesOf F j).erase k, gateTerm F R lam k' j

/-- Splitting `varSum` into gate `k`'s term plus `resSum` whenever `j ∈ (F k).supp`. -/
theorem varSum_eq_add_resSum (F : Fin g → GenMonotoneFn n) (R : Nat) (lam : LamSpace g R)
    {k : Fin g} {j : Fin n} (hj : j ∈ (F k).supp) :
    varSum F R lam j = gateTerm F R lam k j + resSum F R lam k j := by
  unfold varSum resSum
  exact (Finset.add_sum_erase (gatesOf F j) (fun k' => gateTerm F R lam k' j)
    (mem_gatesOf.mpr hj)).symm

/-- `resSum` does not depend on coordinate `k` of `lam`. -/
theorem resSum_update_eq (F : Fin g → GenMonotoneFn n) (R : Nat) (lam : LamSpace g R)
    (k : Fin g) (t : Fin R) (j : Fin n) :
    resSum F R (Function.update lam k t) k j = resSum F R lam k j := by
  unfold resSum
  apply Finset.sum_congr rfl
  intro k' hk'
  have hne : k' ≠ k := (Finset.mem_erase.mp hk').1
  unfold gateTerm
  simp [Function.update_of_ne hne]

/-- The initial random partial restriction `ρ(lam, U)` of discrete Procedure `A(R, H)`.
Variables with degree `0` stay free; variables with `d_i ≥ 1` are fixed to `true` for
`U_i < S_i`, left free for `S_i ≤ U_i < S_i + H`, and fixed to `false` for `U_i ≥ S_i + H`. -/
def initRestr (F : Fin g → GenMonotoneFn n) (R H : Nat)
    (ω : SampleSpace F R H) (i : Fin n) : Option Bool :=
  if varDeg F i = 0 then none
  else if (ω.2 i).val < varSum F R ω.1 i then some true
  else if (ω.2 i).val < varSum F R ω.1 i + H then none
  else some false

/-- The per-gate integer threshold `m_{k, j}(lam_{-k}, U_j)` coupling `initRestr` to the
monotone sweep `alphaSweep` for gate `k`. -/
def gateThresh (F : Fin g → GenMonotoneFn n) (R H : Nat) (lam : LamSpace g R)
    (U : USpace F R H) (k : Fin g) (j : Fin n) : Int :=
  if (F k).pol j then
    ((U j).val : Int) - (resSum F R lam k j : Int)
  else
    (resSum F R lam k j : Int) + (R : Int) - 2 + (H : Int) - ((U j).val : Int)

/-- `gateThresh` for gate `k` does not depend on `lam k`. -/
theorem gateThresh_update_lam (F : Fin g → GenMonotoneFn n) (R H : Nat) (lam : LamSpace g R)
    (U : USpace F R H) (k : Fin g) (t : Fin R) (j : Fin n) :
    gateThresh F R H (Function.update lam k t) U k j = gateThresh F R H lam U k j := by
  unfold gateThresh
  rw [resSum_update_eq]

/-- `gateThresh` at coordinate `j ≠ i` does not depend on `U i`. -/
theorem gateThresh_update_U_ne (F : Fin g → GenMonotoneFn n) (R H : Nat) (lam : LamSpace g R)
    (U : USpace F R H) (k : Fin g) {i j : Fin n} (hji : j ≠ i)
    (ui : Fin (varDeg F i * R + H)) :
    gateThresh F R H lam (Function.update U i ui) k j = gateThresh F R H lam U k j := by
  unfold gateThresh
  simp [Function.update_of_ne hji]

/-- For fixed `lam`, `k`, and `i`, the map `u ↦ gateThresh F R H lam (update U i u) k i` is
injective. -/
theorem gateThresh_update_U_injective (F : Fin g → GenMonotoneFn n) (R H : Nat)
    (lam : LamSpace g R) (U : USpace F R H) (k : Fin g) (i : Fin n) :
    Function.Injective fun u : Fin (varDeg F i * R + H) =>
      gateThresh F R H lam (Function.update U i u) k i := by
  intro u1 u2 heq
  unfold gateThresh at heq
  simp only [Function.update_self] at heq
  apply Fin.ext
  cases hp : (F k).pol i <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at heq <;> omega

/-- Positive degree of any coordinate lying in some gate's support. -/
theorem varDeg_ne_zero_of_mem_supp (F : Fin g → GenMonotoneFn n) {k : Fin g} {j : Fin n}
    (hj : j ∈ (F k).supp) : varDeg F j ≠ 0 := by
  unfold varDeg
  exact Finset.card_ne_zero.mpr ⟨k, mem_gatesOf.mpr hj⟩

/-- **Exact free-window coupling (`initRestr_free_iff_thresh`).** For any `j ∈ (F k).supp`,
coordinate `j` is initially free under `initRestr` iff `lam k ≤ gateThresh ... k j < lam k + H`. -/
theorem initRestr_free_iff_thresh (F : Fin g → GenMonotoneFn n) {R H : Nat}
    (lam : LamSpace g R) (U : USpace F R H) {k : Fin g} {j : Fin n} (hj : j ∈ (F k).supp) :
    initRestr F R H (lam, U) j = none ↔
      ((lam k).val : Int) ≤ gateThresh F R H lam U k j ∧
        gateThresh F R H lam U k j < ((lam k).val : Int) + H := by
  have hdeg : varDeg F j ≠ 0 := varDeg_ne_zero_of_mem_supp F hj
  have hsum : varSum F R lam j = gateTerm F R lam k j + resSum F R lam k j :=
    varSum_eq_add_resSum F R lam hj
  have hltR : (lam k).val < R := (lam k).isLt
  unfold initRestr gateThresh
  simp only [hdeg, ↓reduceIte]
  rw [hsum]
  unfold gateTerm
  cases hp : (F k).pol j with
  | true =>
    simp only [↓reduceIte]
    by_cases h1 : (U j).val < (lam k).val + resSum F R lam k j
    · simp only [h1, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (U j).val < (lam k).val + resSum F R lam k j + H
      · simp only [h2, ↓reduceIte, true_iff]
        omega
      · simp only [h2, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro h; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (U j).val < R - 1 - (lam k).val + resSum F R lam k j
    · simp only [h1, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (U j).val < R - 1 - (lam k).val + resSum F R lam k j + H
      · simp only [h2, ↓reduceIte, true_iff]
        omega
      · simp only [h2, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro h; omega

/-- **Exact lower-endpoint sweep coupling (`alphaSweep_eq_restrMin_on_supp`).** On every
`j ∈ (F k).supp`, the coarse sweep `alphaSweep` at `t = lam k` agrees with `restrMin`. -/
theorem alphaSweep_eq_restrMin_on_supp (F : Fin g → GenMonotoneFn n) {R H : Nat}
    (lam : LamSpace g R) (U : USpace F R H) {k : Fin g} {j : Fin n} (hj : j ∈ (F k).supp) :
    alphaSweep (F k).pol (gateThresh F R H lam U k) ((lam k).val : Int) j =
      restrMin (F k).pol (initRestr F R H (lam, U)) j := by
  have hdeg : varDeg F j ≠ 0 := varDeg_ne_zero_of_mem_supp F hj
  have hsum : varSum F R lam j = gateTerm F R lam k j + resSum F R lam k j :=
    varSum_eq_add_resSum F R lam hj
  have hltR : (lam k).val < R := (lam k).isLt
  unfold alphaSweep restrMin initRestr gateThresh
  simp only [hdeg, ↓reduceIte]
  rw [hsum]
  unfold gateTerm
  cases hp : (F k).pol j with
  | true =>
    simp only [↓reduceIte]
    by_cases h1 : (U j).val < (lam k).val + resSum F R lam k j
    · have hlt : ((U j).val : Int) - (resSum F R lam k j : Int) < ((lam k).val : Int) := by omega
      simp [h1, hlt]
    · have hnot : ¬ ((U j).val : Int) - (resSum F R lam k j : Int) < ((lam k).val : Int) := by omega
      by_cases h2 : (U j).val < (lam k).val + resSum F R lam k j + H <;> simp [h1, h2, hnot]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (U j).val < R - 1 - (lam k).val + resSum F R lam k j
    · have hnot : ¬ ((resSum F R lam k j : Int) + (R : Int) - 2 + (H : Int) - ((U j).val : Int) <
          ((lam k).val : Int)) := by omega
      simp [h1, hnot]
    · by_cases h2 : (U j).val < R - 1 - (lam k).val + resSum F R lam k j + H
      · have hnot : ¬ ((resSum F R lam k j : Int) + (R : Int) - 2 + (H : Int) - ((U j).val : Int) <
            ((lam k).val : Int)) := by omega
        simp [h1, h2, hnot]
      · have hlt : (resSum F R lam k j : Int) + (R : Int) - 2 + (H : Int) - ((U j).val : Int) <
            ((lam k).val : Int) := by omega
        simp [h1, h2, hlt]

/-- **Exact upper-endpoint sweep coupling (`alphaSweep_add_eq_restrMax_on_supp`).** On every
`j ∈ (F k).supp`, the coarse sweep `alphaSweep` at `t + H = lam k + H` agrees with `restrMax`. -/
theorem alphaSweep_add_eq_restrMax_on_supp (F : Fin g → GenMonotoneFn n) {R H : Nat}
    (lam : LamSpace g R) (U : USpace F R H) {k : Fin g} {j : Fin n} (hj : j ∈ (F k).supp) :
    alphaSweep (F k).pol (gateThresh F R H lam U k) (((lam k).val : Int) + (H : Int)) j =
      restrMax (F k).pol (initRestr F R H (lam, U)) j := by
  have hdeg : varDeg F j ≠ 0 := varDeg_ne_zero_of_mem_supp F hj
  have hsum : varSum F R lam j = gateTerm F R lam k j + resSum F R lam k j :=
    varSum_eq_add_resSum F R lam hj
  have hltR : (lam k).val < R := (lam k).isLt
  unfold alphaSweep restrMax initRestr gateThresh
  simp only [hdeg, ↓reduceIte]
  rw [hsum]
  unfold gateTerm
  cases hp : (F k).pol j with
  | true =>
    simp only [↓reduceIte]
    by_cases h1 : (U j).val < (lam k).val + resSum F R lam k j
    · have hlt : ((U j).val : Int) - (resSum F R lam k j : Int) <
          ((lam k).val : Int) + (H : Int) := by omega
      simp [h1, hlt]
    · by_cases h2 : (U j).val < (lam k).val + resSum F R lam k j + H
      · have hlt : ((U j).val : Int) - (resSum F R lam k j : Int) <
            ((lam k).val : Int) + (H : Int) := by omega
        simp [h1, h2, hlt]
      · have hnot : ¬ ((U j).val : Int) - (resSum F R lam k j : Int) <
            ((lam k).val : Int) + (H : Int) := by omega
        simp [h1, h2, hnot]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (U j).val < R - 1 - (lam k).val + resSum F R lam k j
    · have hnot : ¬ ((resSum F R lam k j : Int) + (R : Int) - 2 + (H : Int) - ((U j).val : Int) <
          ((lam k).val : Int) + (H : Int)) := by omega
      simp [h1, hnot]
    · have hlt : (resSum F R lam k j : Int) + (R : Int) - 2 + (H : Int) - ((U j).val : Int) <
          ((lam k).val : Int) + (H : Int) := by omega
      by_cases h2 : (U j).val < R - 1 - (lam k).val + resSum F R lam k j + H <;> simp [h1, h2, hlt]

/-- Gate `k` is non-constant under `initRestr F R H (lam, U)` iff its unique jump threshold
along `gateThresh F R H lam U k` lies inside `[lam k, lam k + H)`. -/
theorem gate_nonConst_initRestr_iff (F : Fin g → GenMonotoneFn n) {R H : Nat}
    (lam : LamSpace g R) (U : USpace F R H) (k : Fin g) :
    (¬ ∃ c : Bool, ∀ x, Extends (initRestr F R H (lam, U)) x → (F k).eval x = c) ↔
      ∃ tStar jStar, jumpPairOpt (F k) (gateThresh F R H lam U k) = some (tStar, jStar) ∧
        ((lam k).val : Int) ≤ tStar ∧ tStar < ((lam k).val : Int) + (H : Int) := by
  rw [(F k).nonConstOn_restr_iff]
  have hmin : (F k).eval (restrMin (F k).pol (initRestr F R H (lam, U))) =
      (F k).eval (alphaSweep (F k).pol (gateThresh F R H lam U k) ((lam k).val : Int)) := by
    apply (F k).eval_congr
    intro j hj
    exact (alphaSweep_eq_restrMin_on_supp F lam U hj).symm
  have hmax : (F k).eval (restrMax (F k).pol (initRestr F R H (lam, U))) =
      (F k).eval (alphaSweep (F k).pol (gateThresh F R H lam U k)
        (((lam k).val : Int) + (H : Int))) := by
    apply (F k).eval_congr
    intro j hj
    exact (alphaSweep_add_eq_restrMax_on_supp F lam U hj).symm
  rw [hmin, hmax]
  exact alphaSweep_nonConst_iff (F k) (gateThresh F R H lam U k) ((lam k).val : Int) (H : Int)

/-- The bad deletion event `E_{i, k}`: coordinate `i ∈ (F k).supp` is initially free, gate `k`
is non-constant across `[lam k, lam k + H)`, and the unique jump variable of gate `k` is not `i`. -/
def deletedByGate (F : Fin g → GenMonotoneFn n) (R H : Nat) (ω : SampleSpace F R H)
    (k : Fin g) (i : Fin n) : Prop :=
  i ∈ (F k).supp ∧ initRestr F R H ω i = none ∧
    ∃ tStar jStar, jumpPairOpt (F k) (gateThresh F R H ω.1 ω.2 k) = some (tStar, jStar) ∧
      ((ω.1 k).val : Int) ≤ tStar ∧ tStar < ((ω.1 k).val : Int) + (H : Int) ∧ jStar ≠ i

/-- The finite set of variables deleted during the alteration step of Procedure `A(R, H)`. -/
noncomputable def deletedVars (F : Fin g → GenMonotoneFn n) (R H : Nat)
    (ω : SampleSpace F R H) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter fun i => ∃ k ∈ gatesOf F i, deletedByGate F R H ω k i

/-- Membership characterization for `deletedVars`. -/
theorem mem_deletedVars {F : Fin g → GenMonotoneFn n} {R H : Nat} {ω : SampleSpace F R H}
    {i : Fin n} :
    i ∈ deletedVars F R H ω ↔ ∃ k ∈ gatesOf F i, deletedByGate F R H ω k i := by
  classical
  unfold deletedVars
  simp

/-- Every deleted variable was initially free under `initRestr`. -/
theorem deletedVars_subset_freeVars (F : Fin g → GenMonotoneFn n) (R H : Nat)
    (ω : SampleSpace F R H) :
    deletedVars F R H ω ⊆ freeVars (initRestr F R H ω) := by
  intro i hi
  obtain ⟨k, _, _, hfree, _⟩ := mem_deletedVars.mp hi
  exact mem_freeVars.mpr hfree

/-- The final partial restriction `ρ̃(ω)` produced by Procedure `A(R, H)`: start from
`initRestr F R H ω` and fix every variable in `deletedVars F R H ω` to `false`. -/
noncomputable def procedureARestr (F : Fin g → GenMonotoneFn n) (R H : Nat)
    (ω : SampleSpace F R H) : PartialRestr n :=
  fixSubset (initRestr F R H ω) (deletedVars F R H ω)

/-- **Deterministic literal collapse for Procedure `A(R, H)` (`procedureARestr_all_literals`).**
For every sample `ω ∈ SampleSpace F R H`, every generalized monotone function `F k` in the family
collapses to a literal under `restrToLit (procedureARestr F R H ω)`. -/
theorem procedureARestr_all_literals (F : Fin g → GenMonotoneFn n) (R H : Nat)
    (ω : SampleSpace F R H) (k : Fin g) :
    ∃ l : Lit (freeVars (procedureARestr F R H ω)).card,
      ∀ y, (F k).eval (Lit.subst (restrToLit (procedureARestr F R H ω)) y) = l.eval y := by
  apply (F k).literal_on_fixSubset_of_keep_one (initRestr F R H ω) (deletedVars F R H ω)
    (deletedVars_subset_freeVars F R H ω)
  by_cases hconst : ∃ c : Bool, ∀ x, Extends (initRestr F R H ω) x → (F k).eval x = c
  · exact Or.inl hconst
  · right
    obtain ⟨tStar, jStar, hjump, hle, hlt⟩ :=
      (gate_nonConst_initRestr_iff F ω.1 ω.2 k).mp hconst
    refine ⟨jStar, fun i hi hfree hne => ?_⟩
    exact mem_deletedVars.mpr
      ⟨k, mem_gatesOf.mpr hi, hi, hfree, tStar, jStar, hjump, hle, hlt, hne.symm⟩

end ProcedureADef

/-! ## Section 2: Finite Counting and Rational Expectation Bounds -/

section FiniteExpectation

variable {n g : Nat}

/-- Merge a function off coordinate `i` with a value at coordinate `i`. -/
def mergeCoord {α : Type*} [DecidableEq α] {β : α → Type*} (i : α)
    (rest : ∀ a : {a : α // a ≠ i}, β a.val) (b : β i) : ∀ a, β a :=
  fun a => if h : a = i then h ▸ b else rest ⟨a, h⟩

/-- `mergeCoord` evaluates to `b` at coordinate `i`. -/
@[simp] theorem mergeCoord_self {α : Type*} [DecidableEq α] {β : α → Type*} (i : α)
    (rest : ∀ a : {a : α // a ≠ i}, β a.val) (b : β i) :
    mergeCoord i rest b i = b := by
  simp [mergeCoord]

/-- `mergeCoord` evaluates to `rest ⟨a, ha⟩` off coordinate `i`. -/
theorem mergeCoord_ne {α : Type*} [DecidableEq α] {β : α → Type*} (i : α)
    (rest : ∀ a : {a : α // a ≠ i}, β a.val) (b : β i) {a : α} (ha : a ≠ i) :
    mergeCoord i rest b a = rest ⟨a, ha⟩ := by
  simp [mergeCoord, ha]

/-- Updating `mergeCoord` at coordinate `i` replaces `b`. -/
theorem mergeCoord_eq_update {α : Type*} [DecidableEq α] {β : α → Type*} (i : α)
    (rest : ∀ a : {a : α // a ≠ i}, β a.val) (b0 b : β i) :
    mergeCoord i rest b = Function.update (mergeCoord i rest b0) i b := by
  funext a
  by_cases h : a = i
  · subst h; simp [mergeCoord]
  · simp [mergeCoord, h]

/-- Explicit equivalence splitting a dependent function space at a single coordinate `i`. -/
def piSplitEquiv {α : Type*} [DecidableEq α] (β : α → Type*) (i : α) :
    (∀ a, β a) ≃ (∀ a : {a : α // a ≠ i}, β a.val) × β i where
  toFun f := (fun a => f a.val, f i)
  invFun p := mergeCoord i p.1 p.2
  left_inv f := by
    funext a
    by_cases h : a = i
    · subst h; simp [mergeCoord]
    · simp [mergeCoord, h]
  right_inv p := by
    rcases p with ⟨rest, b⟩
    apply Prod.ext
    · funext a; simp [mergeCoord, a.property]
    · simp [mergeCoord]

/-- Fiber-summing equality for filtered cardinality via an equivalence `Ω ≃ A × B`. -/
theorem card_filter_eq_via_equiv {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (e : Ω ≃ A × B) (P : Ω → Prop) [DecidablePred P] (C : Nat)
    (heq : ∀ a : A, ∀ [DecidablePred fun b : B => P (e.symm (a, b))],
      (Finset.univ.filter fun b : B => P (e.symm (a, b))).card = C) :
    (Finset.univ.filter P).card * Fintype.card B = C * Fintype.card Ω := by
  classical
  have hbij : (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : A × B => P (e.symm p)).card := by
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      simpa using hω
    · intro ω1 _ ω2 _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, e.apply_symm_apply p⟩
  have hsum : (Finset.univ.filter fun p : A × B => P (e.symm p)).card =
      ∑ a : A, (Finset.univ.filter fun b : B => P (e.symm (a, b))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1
    funext a
    rw [Finset.card_filter]
  rw [hbij, hsum]
  have hconst : ∑ a : A, (Finset.univ.filter fun b : B => P (e.symm (a, b))).card =
      Fintype.card A * C := by
    simp [heq]
  rw [hconst, Fintype.card_congr e, Fintype.card_prod]
  ring

/-- Fiber-summing upper bound for filtered cardinality via an equivalence `Ω ≃ A × B`. -/
theorem card_filter_le_via_equiv {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (e : Ω ≃ A × B) (P : Ω → Prop) [DecidablePred P] (C : Nat)
    (hbound : ∀ a : A, ∀ [DecidablePred fun b : B => P (e.symm (a, b))],
      (Finset.univ.filter fun b : B => P (e.symm (a, b))).card ≤ C) :
    (Finset.univ.filter P).card * Fintype.card B ≤ C * Fintype.card Ω := by
  classical
  have hbij : (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : A × B => P (e.symm p)).card := by
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      simpa using hω
    · intro ω1 _ ω2 _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, e.apply_symm_apply p⟩
  have hsum : (Finset.univ.filter fun p : A × B => P (e.symm p)).card =
      ∑ a : A, (Finset.univ.filter fun b : B => P (e.symm (a, b))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1
    funext a
    rw [Finset.card_filter]
  rw [hbij, hsum, Fintype.card_congr e, Fintype.card_prod]
  have hle : ∑ a : A, (Finset.univ.filter fun b : B => P (e.symm (a, b))).card ≤
      Fintype.card A * C := by
    calc ∑ a : A, (Finset.univ.filter fun b : B => P (e.symm (a, b))).card
        ≤ ∑ _a : A, C := Finset.sum_le_sum fun a _ => hbound a
      _ = Fintype.card A * C := by simp
  calc (∑ a : A, (Finset.univ.filter fun b : B => P (e.symm (a, b))).card) * Fintype.card B
      ≤ (Fintype.card A * C) * Fintype.card B := Nat.mul_le_mul_right _ hle
    _ = C * (Fintype.card A * Fintype.card B) := by ring

/-- **Exact initial-free count (`card_initFree_eq`).** For every variable `i : Fin n`,
`card {ω | initRestr F R H ω i = none} * (varDeg F i * R + H) = H * card (SampleSpace F R H)`. -/
theorem card_initFree_eq (F : Fin g → GenMonotoneFn n) {R H : Nat} (i : Fin n) :
    (Finset.univ.filter fun ω : SampleSpace F R H => initRestr F R H ω i = none).card *
      (varDeg F i * R + H) = H * Fintype.card (SampleSpace F R H) := by
  let eU := piSplitEquiv (fun j : Fin n => Fin (varDeg F j * R + H)) i
  let e : SampleSpace F R H ≃
      (LamSpace g R × (∀ j : {j : Fin n // j ≠ i}, Fin (varDeg F j * R + H))) ×
      Fin (varDeg F i * R + H) :=
    { toFun := fun ω => ((ω.1, (eU ω.2).1), (eU ω.2).2)
      invFun := fun p => (p.1.1, eU.symm (p.1.2, p.2))
      left_inv := fun ω => by
        rcases ω with ⟨lam, U⟩
        simp
      right_inv := fun p => by
        rcases p with ⟨⟨lam, uRest⟩, ui⟩
        simp }
  have hcardB : Fintype.card (Fin (varDeg F i * R + H)) = varDeg F i * R + H := Fintype.card_fin _
  rw [← hcardB]
  apply card_filter_eq_via_equiv e (fun ω => initRestr F R H ω i = none) H
  intro a _
  rcases a with ⟨lam, uRest⟩
  have hS_le : varSum F R lam i ≤ varDeg F i * R := varSum_le F lam i
  by_cases hdeg : varDeg F i = 0
  · have hpred : ∀ u : Fin (varDeg F i * R + H),
        initRestr F R H (e.symm ((lam, uRest), u)) i = none := by
      intro u
      simp [initRestr, hdeg]
    simp [hpred, hdeg]
  · have hpred : ∀ u : Fin (varDeg F i * R + H),
        initRestr F R H (e.symm ((lam, uRest), u)) i = none ↔
          varSum F R lam i ≤ u.val ∧ u.val < varSum F R lam i + H := by
      intro u
      change initRestr F R H (lam, mergeCoord i uRest u) i = none ↔ _
      unfold initRestr
      dsimp only
      simp only [hdeg, ↓reduceIte, mergeCoord_self]
      by_cases h1 : u.val < varSum F R lam i
      · simp only [h1, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro h; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : u.val < varSum F R lam i + H
        · simp only [h2, ↓reduceIte, true_iff]
          exact ⟨by omega, trivial⟩
        · simp only [h2, ↓reduceIte]
          constructor
          · intro h; cases h
          · intro h; exact False.elim h.2
    have hbij : (Finset.univ.filter fun u : Fin (varDeg F i * R + H) =>
        initRestr F R H (e.symm ((lam, uRest), u)) i = none).card =
        (Finset.univ : Finset (Fin H)).card := by
      refine Finset.card_bij (fun u hu =>
          ⟨u.val - varSum F R lam i, by
            have := (hpred u).mp (Finset.mem_filter.mp hu).2
            omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u1 hu1 u2 hu2 heq
        have h1 := (hpred u1).mp (Finset.mem_filter.mp hu1).2
        have h2 := (hpred u2).mp (Finset.mem_filter.mp hu2).2
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro r _
        have hr : r.val < H := r.isLt
        let u : Fin (varDeg F i * R + H) := ⟨varSum F R lam i + r.val, by omega⟩
        have huMem : u ∈ Finset.univ.filter fun u : Fin (varDeg F i * R + H) =>
            initRestr F R H (e.symm ((lam, uRest), u)) i = none :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            (hpred u).mpr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩⟩
        refine ⟨u, huMem, ?_⟩
        apply Fin.ext
        dsimp only [u]
        omega
    rw [hbij]
    simp

/-- **Exact per-gate deletion bound (`card_deletedByGate_le`).** For every variable `i : Fin n`
and gate `k ∈ gatesOf F i`, the number of samples where gate `k` deletes `i` satisfies
`card {ω | deletedByGate F R H ω k i} * (R * (varDeg F i * R + H)) ≤ H * (H + 1) * card Ω`. -/
theorem card_deletedByGate_le (F : Fin g → GenMonotoneFn n) {R H : Nat} (hR : 0 < R) (hH : 0 < H)
    {k : Fin g} {i : Fin n} (hi : i ∈ (F k).supp)
    [DecidablePred fun ω : SampleSpace F R H => deletedByGate F R H ω k i] :
    (Finset.univ.filter fun ω : SampleSpace F R H => deletedByGate F R H ω k i).card *
      (R * (varDeg F i * R + H)) ≤ H * (H + 1) * Fintype.card (SampleSpace F R H) := by
  let eL := piSplitEquiv (fun _ : Fin g => Fin R) k
  let eU := piSplitEquiv (fun j : Fin n => Fin (varDeg F j * R + H)) i
  let e : SampleSpace F R H ≃
      ((∀ k' : {k' : Fin g // k' ≠ k}, Fin R) ×
        (∀ j : {j : Fin n // j ≠ i}, Fin (varDeg F j * R + H))) ×
      (Fin R × Fin (varDeg F i * R + H)) :=
    { toFun := fun ω => (((eL ω.1).1, (eU ω.2).1), ((eL ω.1).2, (eU ω.2).2))
      invFun := fun p => (eL.symm (p.1.1, p.2.1), eU.symm (p.1.2, p.2.2))
      left_inv := fun ω => by rcases ω with ⟨lam, U⟩; simp
      right_inv := fun p => by rcases p with ⟨⟨lR, uR⟩, ⟨t, u⟩⟩; simp }
  have hcardB : Fintype.card (Fin R × Fin (varDeg F i * R + H)) = R * (varDeg F i * R + H) := by
    simp
  rw [← hcardB]
  apply card_filter_le_via_equiv e (fun ω => deletedByGate F R H ω k i) (H * (H + 1))
  intro a _
  classical
  rcases a with ⟨lRest, uRest⟩
  let lam0 : LamSpace g R := mergeCoord k lRest ⟨0, hR⟩
  let U0 : USpace F R H := mergeCoord i uRest ⟨0, by omega⟩
  let mOther : Fin n → Int := gateThresh F R H lam0 U0 k
  let mVec : Fin (varDeg F i * R + H) → Int :=
    fun u => gateThresh F R H lam0 (Function.update U0 i u) k i
  have hmInj : Function.Injective mVec := gateThresh_update_U_injective F R H lam0 U0 k i
  -- Prove that for every `(t, u)`, `gateThresh` of the reconstructed sample equals
  -- `Function.update mOther i (mVec u)`.
  have hthreshEq : ∀ (t : Fin R) (u : Fin (varDeg F i * R + H)),
      gateThresh F R H (mergeCoord k lRest t) (mergeCoord i uRest u) k =
        Function.update mOther i (mVec u) := by
    intro t u
    funext j
    have hl : mergeCoord k lRest t = Function.update lam0 k t := by
      funext k'
      by_cases h : k' = k
      · subst h; simp [lam0, mergeCoord]
      · simp [lam0, mergeCoord, h]
    have hu : mergeCoord i uRest u = Function.update U0 i u := by
      funext j'
      by_cases h : j' = i
      · subst h; simp [U0, mergeCoord]
      · simp [U0, mergeCoord, h]
    rw [hl, gateThresh_update_lam, hu]
    by_cases hji : j = i
    · subst hji
      simp [mVec]
    · simp only [Function.update_of_ne hji, mOther]
      exact gateThresh_update_U_ne F R H lam0 U0 k hji u
  have hpredEq : ∀ p : Fin R × Fin (varDeg F i * R + H),
      deletedByGate F R H (e.symm ((lRest, uRest), p)) k i ↔
        ((p.1.val : Int) ≤ mVec p.2 ∧ mVec p.2 < (p.1.val : Int) + (H : Int)) ∧
        ∃ tStar jStar, jumpPairOpt (F k) (Function.update mOther i (mVec p.2)) = some (tStar, jStar) ∧
          (p.1.val : Int) ≤ tStar ∧ tStar < (p.1.val : Int) + (H : Int) ∧ jStar ≠ i := by
    intro p
    rcases p with ⟨t, u⟩
    change deletedByGate F R H (mergeCoord k lRest t, mergeCoord i uRest u) k i ↔ _
    unfold deletedByGate
    rw [initRestr_free_iff_thresh F (mergeCoord k lRest t) (mergeCoord i uRest u) hi,
      hthreshEq t u]
    simp only [hi, true_and, mergeCoord_self, Function.update_self]
  have hfilterEq : (Finset.univ.filter fun p : Fin R × Fin (varDeg F i * R + H) =>
      deletedByGate F R H (e.symm ((lRest, uRest), p)) k i) =
      (Finset.univ.filter fun p : Fin R × Fin (varDeg F i * R + H) =>
        ((p.1.val : Int) ≤ mVec p.2 ∧ mVec p.2 < (p.1.val : Int) + (H : Int)) ∧
        ∃ tStar jStar,
          jumpPairOpt (F k) (Function.update mOther i (mVec p.2)) = some (tStar, jStar) ∧
          (p.1.val : Int) ≤ tStar ∧ tStar < (p.1.val : Int) + (H : Int) ∧ jStar ≠ i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpredEq p
  rw [hfilterEq]
  exact bad_pair_card_le_jump (F k) hi mOther mVec hmInj

/-- Per-variable survival probability lower bound in `ℚ`:
for every `i : Fin n`, the fraction of samples in which `i` remains free under
`procedureARestr F R H ω` is at least `(1 - d_i * ((H + 1) / R)) / (1 + (R / H) * d_i)`. -/
theorem prob_survives_ge (F : Fin g → GenMonotoneFn n) {R H : Nat} (hR : 0 < R) (hH : 0 < H)
    (i : Fin n) :
    let N : ℚ := (Fintype.card (SampleSpace F R H) : ℚ)
    let L : ℚ := (R : ℚ) / (H : ℚ)
    let c : ℚ := ((H : ℚ) + 1) / (R : ℚ)
    (1 - (varDeg F i : ℚ) * c) / (1 + L * (varDeg F i : ℚ)) ≤
      ((Finset.univ.filter fun ω : SampleSpace F R H =>
        i ∈ freeVars (procedureARestr F R H ω)).card : ℚ) / N := by
  classical
  intro N L c
  have hNpos : 0 < N := by
    dsimp only [N]
    exact_mod_cast card_sampleSpace_pos F hR hH
  have hRpos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast hR
  have hHpos : (0 : ℚ) < (H : ℚ) := by exact_mod_cast hH
  have hDenPos : (0 : ℚ) < (varDeg F i : ℚ) * (R : ℚ) + (H : ℚ) := by positivity
  -- Split `initRestr = none` into surviving (`procedureARestr`) and deleted (`deletedVars`).
  let SInit := Finset.univ.filter fun ω : SampleSpace F R H => initRestr F R H ω i = none
  let SFree := Finset.univ.filter fun ω : SampleSpace F R H =>
    i ∈ freeVars (procedureARestr F R H ω)
  let SDel := Finset.univ.filter fun ω : SampleSpace F R H => i ∈ deletedVars F R H ω
  have hInit_sub : SInit ⊆ SFree ∪ SDel := by
    intro ω hω
    have hfree : i ∈ freeVars (initRestr F R H ω) :=
      mem_freeVars.mpr (Finset.mem_filter.mp hω).2
    rw [Finset.mem_union]
    by_cases hdel : i ∈ deletedVars F R H ω
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hdel⟩)
    · left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ ω, ?_⟩
      unfold procedureARestr
      rw [freeVars_fixSubset]
      exact Finset.mem_sdiff.mpr ⟨hfree, hdel⟩
  have hcardInit_le : SInit.card ≤ SFree.card + SDel.card :=
    le_trans (Finset.card_le_card hInit_sub) (Finset.card_union_le SFree SDel)
  -- Union bound over `k ∈ gatesOf F i` for `SDel`.
  have hDel_sub : SDel ⊆ (gatesOf F i).biUnion (fun k =>
      Finset.univ.filter fun ω : SampleSpace F R H => deletedByGate F R H ω k i) := by
    intro ω hω
    obtain ⟨k, hk, hdel⟩ := mem_deletedVars.mp (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hdel⟩⟩
  have hcardDel_le : SDel.card ≤ ∑ k ∈ gatesOf F i,
      (Finset.univ.filter fun ω : SampleSpace F R H => deletedByGate F R H ω k i).card :=
    le_trans (Finset.card_le_card hDel_sub) Finset.card_biUnion_le
  -- Rational form of `card_initFree_eq`.
  have hInitQ : (SInit.card : ℚ) / N = (H : ℚ) / ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ)) := by
    have hEqNat := card_initFree_eq F (R := R) (H := H) i
    have hEqQ : (SInit.card : ℚ) * ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ)) = (H : ℚ) * N := by
      dsimp only [N, SInit]
      exact_mod_cast hEqNat
    rw [div_eq_div_iff (ne_of_gt hNpos) (ne_of_gt hDenPos)]
    linarith
  -- Rational form of `card_deletedByGate_le` summed over `k ∈ gatesOf F i`.
  have hDelQ : (SDel.card : ℚ) / N ≤
      (varDeg F i : ℚ) * ((H : ℚ) * ((H : ℚ) + 1) /
        ((R : ℚ) * ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ)))) := by
    have hsumQ : (SDel.card : ℚ) ≤ ∑ k ∈ gatesOf F i,
        ((Finset.univ.filter fun ω : SampleSpace F R H => deletedByGate F R H ω k i).card : ℚ) := by
      exact_mod_cast hcardDel_le
    have hterm : ∀ k ∈ gatesOf F i,
        ((Finset.univ.filter fun ω : SampleSpace F R H => deletedByGate F R H ω k i).card : ℚ) / N ≤
          (H : ℚ) * ((H : ℚ) + 1) / ((R : ℚ) * ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ))) := by
      intro k hk
      have hNat := card_deletedByGate_le F hR hH (mem_gatesOf.mp hk)
      have hQ : ((Finset.univ.filter fun ω : SampleSpace F R H =>
          deletedByGate F R H ω k i).card : ℚ) *
          ((R : ℚ) * ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ))) ≤
          (H : ℚ) * ((H : ℚ) + 1) * N := by
        dsimp only [N]
        exact_mod_cast hNat
      rw [div_le_div_iff₀ hNpos (mul_pos hRpos hDenPos)]
      linarith
    calc (SDel.card : ℚ) / N
        ≤ (∑ k ∈ gatesOf F i,
            ((Finset.univ.filter fun ω : SampleSpace F R H =>
              deletedByGate F R H ω k i).card : ℚ)) / N := by
          exact div_le_div_of_nonneg_right hsumQ (le_of_lt hNpos)
      _ = ∑ k ∈ gatesOf F i,
            ((Finset.univ.filter fun ω : SampleSpace F R H =>
              deletedByGate F R H ω k i).card : ℚ) / N := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑ _k ∈ gatesOf F i,
            (H : ℚ) * ((H : ℚ) + 1) / ((R : ℚ) * ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ))) :=
          Finset.sum_le_sum hterm
      _ = (varDeg F i : ℚ) * ((H : ℚ) * ((H : ℚ) + 1) /
            ((R : ℚ) * ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ)))) := by
          simp [varDeg]
  -- Combine `hInitQ`, `hDelQ`, and `hcardInit_le`.
  have hFreeGe : (SInit.card : ℚ) / N - (SDel.card : ℚ) / N ≤ (SFree.card : ℚ) / N := by
    have hQ : (SInit.card : ℚ) ≤ (SFree.card : ℚ) + (SDel.card : ℚ) := by
      exact_mod_cast hcardInit_le
    have hdiv := div_le_div_of_nonneg_right hQ (le_of_lt hNpos)
    rw [add_div] at hdiv
    linarith
  have hAlg : (1 - (varDeg F i : ℚ) * c) / (1 + L * (varDeg F i : ℚ)) =
      (H : ℚ) / ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ)) -
        (varDeg F i : ℚ) * ((H : ℚ) * ((H : ℚ) + 1) /
          ((R : ℚ) * ((varDeg F i : ℚ) * (R : ℚ) + (H : ℚ)))) := by
    dsimp only [L, c]
    have hRne : (R : ℚ) ≠ 0 := ne_of_gt hRpos
    have hHne : (H : ℚ) ≠ 0 := ne_of_gt hHpos
    have hDenNe : (varDeg F i : ℚ) * (R : ℚ) + (H : ℚ) ≠ 0 := ne_of_gt hDenPos
    have hDen2 : (1 : ℚ) + (R : ℚ) / (H : ℚ) * (varDeg F i : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  have hSFreeEq : (Finset.univ.filter fun ω : SampleSpace F R H =>
      i ∈ freeVars (procedureARestr F R H ω)).card = SFree.card := by
    congr 1
  rw [hSFreeEq, hAlg]
  linarith

/-- **Expected surviving free variables (per-variable sum form).**
The average size of `freeVars (procedureARestr F R H ω)` over `SampleSpace F R H` is at least
`∑ i : Fin n, (1 - varDeg F i * ((H + 1) / R)) / (1 + (R / H) * varDeg F i)`. -/
theorem expected_freeCount_ge_per_var (F : Fin g → GenMonotoneFn n) {R H : Nat}
    (hR : 0 < R) (hH : 0 < H) :
    let N : ℚ := (Fintype.card (SampleSpace F R H) : ℚ)
    let L : ℚ := (R : ℚ) / (H : ℚ)
    let c : ℚ := ((H : ℚ) + 1) / (R : ℚ)
    ∑ i : Fin n, (1 - (varDeg F i : ℚ) * c) / (1 + L * (varDeg F i : ℚ)) ≤
      (∑ ω : SampleSpace F R H, ((freeVars (procedureARestr F R H ω)).card : ℚ)) / N := by
  classical
  intro N L c
  have hswap : (∑ ω : SampleSpace F R H, ((freeVars (procedureARestr F R H ω)).card : ℚ)) =
      ∑ i : Fin n, ((Finset.univ.filter fun ω : SampleSpace F R H =>
        i ∈ freeVars (procedureARestr F R H ω)).card : ℚ) := by
    have hNat : (∑ ω : SampleSpace F R H, (freeVars (procedureARestr F R H ω)).card) =
        ∑ i : Fin n, (Finset.univ.filter fun ω : SampleSpace F R H =>
          i ∈ freeVars (procedureARestr F R H ω)).card := by
      have h1 : ∀ ω : SampleSpace F R H,
          (freeVars (procedureARestr F R H ω)).card =
            ∑ i : Fin n, if i ∈ freeVars (procedureARestr F R H ω) then 1 else 0 := fun ω => by
        rw [← Finset.card_filter]
        congr 1
        ext i
        simp
      have h2 : ∀ i : Fin n,
          (Finset.univ.filter fun ω : SampleSpace F R H =>
            i ∈ freeVars (procedureARestr F R H ω)).card =
            ∑ ω : SampleSpace F R H,
              if i ∈ freeVars (procedureARestr F R H ω) then 1 else 0 := fun i => by
        rw [Finset.card_filter]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    exact_mod_cast hNat
  rw [hswap, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← div_eq_mul_inv]
  exact prob_survives_ge F hR hH i

end FiniteExpectation

/-! ## Section 3: Rational Cauchy–Schwarz Convexity and Unconditional `IPSLayerCollapse 2 2` -/

section ConvexityAndCollapse

/-- **Purely rational Cauchy–Schwarz inequality for positive reciprocals (`sum_inv_pos_ge`).**
For any `a : Fin n → ℚ` with `∀ i, 0 < a i`,
`(n : ℚ) ^ 2 ≤ (∑ i : Fin n, a i) * (∑ i : Fin n, (a i)⁻¹)`.
Proved over `ℚ` without square roots via the nonnegative double sum
`∑ i, ∑ j, (a i - a j) ^ 2 / (a i * a j) ≥ 0`. -/
theorem sum_inv_pos_ge {n : Nat} (a : Fin n → ℚ) (ha : ∀ i : Fin n, 0 < a i) :
    (n : ℚ) ^ 2 ≤ (∑ i : Fin n, a i) * (∑ i : Fin n, (a i)⁻¹) := by
  have hnonneg : (0 : ℚ) ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 / (a i * a j) := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    have hi := ha i
    have hj := ha j
    positivity
  have hterm : ∀ i j : Fin n,
      (a i - a j) ^ 2 / (a i * a j) = a i * (a j)⁻¹ + a j * (a i)⁻¹ - 2 := by
    intro i j
    have hi : a i ≠ 0 := ne_of_gt (ha i)
    have hj : a j ≠ 0 := ne_of_gt (ha j)
    field_simp [hi, hj]
    ring
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 / (a i * a j) =
      2 * ((∑ i : Fin n, a i) * (∑ j : Fin n, (a j)⁻¹)) - 2 * (n : ℚ) ^ 2 := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ i : Fin n, ∑ j : Fin n, a i * (a j)⁻¹ =
        (∑ i : Fin n, a i) * (∑ j : Fin n, (a j)⁻¹) := by
      rw [Finset.sum_mul]
      congr 1; funext i
      rw [Finset.mul_sum]
    have hB : ∑ i : Fin n, ∑ j : Fin n, a j * (a i)⁻¹ =
        (∑ i : Fin n, a i) * (∑ j : Fin n, (a j)⁻¹) := by
      rw [Finset.sum_comm]
      exact hA
    have hC : ∑ _i : Fin n, ∑ _j : Fin n, (2 : ℚ) = 2 * (n : ℚ) ^ 2 := by
      simp [Finset.sum_const]
      ring
    rw [hA, hB, hC]
    ring
  linarith

/-- **Rational Jensen bound for linear-fractional survival (`sum_rat_frac_ge`).**
For `n ≥ 1`, `L > 0`, `c > 0`, and nonnegative integers `d : Fin n → Nat` with sum `W`,
`n * (n - c * W) / (n + L * W) ≤ ∑ i, (1 - d i * c) / (1 + L * d i)`. -/
theorem sum_rat_frac_ge {n : Nat} (hn : 0 < n) (d : Fin n → Nat) {L c : ℚ}
    (hL : 0 < L) (hc : 0 < c) :
    let W : ℚ := ∑ i : Fin n, (d i : ℚ)
    (n : ℚ) * ((n : ℚ) - c * W) / ((n : ℚ) + L * W) ≤
      ∑ i : Fin n, (1 - (d i : ℚ) * c) / (1 + L * (d i : ℚ)) := by
  intro W
  let a : Fin n → ℚ := fun i => 1 + L * (d i : ℚ)
  have ha : ∀ i : Fin n, 0 < a i := fun i => by dsimp only [a]; positivity
  have hsumA : ∑ i : Fin n, a i = (n : ℚ) + L * W := by
    dsimp only [a, W]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hsumA_pos : 0 < (n : ℚ) + L * W := by
    have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    have hWnn : (0 : ℚ) ≤ W := Finset.sum_nonneg fun i _ => by positivity
    positivity
  have hcs : (n : ℚ) ^ 2 / ((n : ℚ) + L * W) ≤ ∑ i : Fin n, (a i)⁻¹ := by
    have h := sum_inv_pos_ge a ha
    rw [hsumA] at h
    rw [div_le_iff₀ hsumA_pos]
    linarith
  have hsplit : ∀ i : Fin n,
      (1 - (d i : ℚ) * c) / (1 + L * (d i : ℚ)) = ((L + c) / L) * (a i)⁻¹ - c / L := by
    intro i
    have hai : a i ≠ 0 := ne_of_gt (ha i)
    dsimp only [a] at hai ⊢
    field_simp [ne_of_gt hL, hai]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hconst : ∑ _i : Fin n, c / L = (n : ℚ) * (c / L) := by simp
  rw [hconst]
  have hcoeff : 0 ≤ (L + c) / L := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs hcoeff
  have hEq : (n : ℚ) * ((n : ℚ) - c * W) / ((n : ℚ) + L * W) =
      (L + c) / L * ((n : ℚ) ^ 2 / ((n : ℚ) + L * W)) - (n : ℚ) * (c / L) := by
    have hLne : L ≠ 0 := ne_of_gt hL
    have hDne : (n : ℚ) + L * W ≠ 0 := ne_of_gt hsumA_pos
    have hmulL : L * ((n : ℚ) + L * W) ≠ 0 := mul_ne_zero hLne hDne
    apply mul_right_cancel₀ hmulL
    have h1 : (n : ℚ) * ((n : ℚ) - c * W) / ((n : ℚ) + L * W) * (L * ((n : ℚ) + L * W)) =
        L * ((n : ℚ) * ((n : ℚ) - c * W)) := by
      rw [mul_comm L ((n : ℚ) + L * W), ← mul_assoc, div_mul_cancel₀ _ hDne]
      ring
    have h2 : ((L + c) / L * ((n : ℚ) ^ 2 / ((n : ℚ) + L * W)) - (n : ℚ) * (c / L)) *
        (L * ((n : ℚ) + L * W)) =
        (L + c) * (n : ℚ) ^ 2 - (n : ℚ) * c * ((n : ℚ) + L * W) := by
      rw [sub_mul]
      congr 1
      · rw [mul_mul_mul_comm, div_mul_cancel₀ _ hLne, div_mul_cancel₀ _ hDne]
      · rw [← mul_assoc, mul_assoc (n : ℚ), div_mul_cancel₀ _ hLne]
    rw [h1, h2]
    ring
  rw [hEq]
  linarith

/-- Finite averaging principle over `ℚ`: if the average of `f : α → Nat` is at least `B`, some
element `x : α` satisfies `B ≤ f x`. -/
theorem exists_ge_of_avg_ge {α : Type*} [Fintype α] (hne : 0 < Fintype.card α)
    (f : α → Nat) (B : ℚ)
    (havg : B ≤ (∑ x : α, (f x : ℚ)) / (Fintype.card α : ℚ)) :
    ∃ x : α, B ≤ (f x : ℚ) := by
  by_contra hall
  push Not at hall
  have hcardPos : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast hne
  have hne' : (Finset.univ : Finset α).Nonempty := Finset.card_pos.mp hne
  have hlt : ∑ x : α, (f x : ℚ) < ∑ _x : α, B :=
    Finset.sum_lt_sum_of_nonempty hne' fun x _ => hall x
  have hconst : ∑ _x : α, B = (Fintype.card α : ℚ) * B := by simp
  rw [hconst] at hlt
  rw [le_div_iff₀ hcardPos] at havg
  linarith

/-- **Explicit Procedure `A` expectation lower bound at `L = 2 δ` (`ips_procedureA_expected_free_ge`).**
For any family `F : Fin g → GenMonotoneFn n` with `1 ≤ n`, `1 ≤ W := totalWires F`, and any
resolution multiplier `K ≥ 1`, setting `R = 2 * W * K` and `H = n * K` yields
`(n ^ 3 - n ^ 2 / K) / (4 * W ^ 2 + 2 * n ^ 2) ≤ E[|freeVars (procedureARestr F R H ω)|]`. -/
theorem ips_procedureA_expected_free_ge {n g : Nat} (F : Fin g → GenMonotoneFn n)
    (hn : 0 < n) (hW : 0 < totalWires F) {K : Nat} (hK : 0 < K) :
    let W := totalWires F
    let R := 2 * W * K
    let H := n * K
    let N : ℚ := (Fintype.card (SampleSpace F R H) : ℚ)
    ((n : ℚ) ^ 3 - (n : ℚ) ^ 2 / (K : ℚ)) / (4 * (W : ℚ) ^ 2 + 2 * (n : ℚ) ^ 2) ≤
      (∑ ω : SampleSpace F R H, ((freeVars (procedureARestr F R H ω)).card : ℚ)) / N := by
  intro W R H N
  have hR : 0 < R := by dsimp only [R]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hL : 0 < (R : ℚ) / (H : ℚ) := by positivity
  have hc : 0 < ((H : ℚ) + 1) / (R : ℚ) := by positivity
  have hexp := expected_freeCount_ge_per_var F hR hH
  have hjen := sum_rat_frac_ge hn (varDeg F) hL hc
  have hsumW : (∑ i : Fin n, (varDeg F i : ℚ)) = (W : ℚ) := by
    exact_mod_cast sum_varDeg_eq_totalWires F
  rw [hsumW] at hjen
  have hEq : ((n : ℚ) ^ 3 - (n : ℚ) ^ 2 / (K : ℚ)) / (4 * (W : ℚ) ^ 2 + 2 * (n : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) - ((H : ℚ) + 1) / (R : ℚ) * (W : ℚ)) /
        ((n : ℚ) + (R : ℚ) / (H : ℚ) * (W : ℚ)) := by
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hWQ : (W : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hW)
    have hKQ : (K : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
    have hRQ : (R : ℚ) = 2 * (W : ℚ) * (K : ℚ) := by dsimp only [R]; push_cast; ring
    have hHQ : (H : ℚ) = (n : ℚ) * (K : ℚ) := by dsimp only [H]; push_cast; ring
    rw [hRQ, hHQ]
    have hD1 : (4 : ℚ) * (W : ℚ) ^ 2 + 2 * (n : ℚ) ^ 2 ≠ 0 := by positivity
    have hD2 : (n : ℚ) + 2 * (W : ℚ) * (K : ℚ) / ((n : ℚ) * (K : ℚ)) * (W : ℚ) ≠ 0 := by
      have hnP : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
      have hWP : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
      have hKP : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
      positivity
    field_simp
    ring
  rw [hEq]
  exact le_trans hjen hexp

/-- **Exact integer collapse lemma for generalized monotone families
(`ips_genMonotone_family_collapse`).** For every family `F : Fin g → GenMonotoneFn n` with
`1 ≤ n` and `1 ≤ W := totalWires F`, there exists a partial restriction `ρ : PartialRestr n`
leaving `m := (freeVars ρ).card` free variables such that:
1. `n ^ 3 ≤ m * (4 * W ^ 2 + 2 * n ^ 2)`, and
2. every `F k` collapses to a literal under `restrToLit ρ`. -/
theorem ips_genMonotone_family_collapse {n g : Nat} (F : Fin g → GenMonotoneFn n)
    (hn : 0 < n) (hW : 0 < totalWires F) :
    ∃ ρ : PartialRestr n,
      n ^ 3 ≤ (freeVars ρ).card * (4 * totalWires F ^ 2 + 2 * n ^ 2) ∧
      ∀ k : Fin g, ∃ l : Lit (freeVars ρ).card,
        ∀ y, (F k).eval (Lit.subst (restrToLit ρ) y) = l.eval y := by
  let W := totalWires F
  let K := n ^ 2 + 1
  have hK : 0 < K := by dsimp only [K]; omega
  let R := 2 * W * K
  let H := n * K
  have hR : 0 < R := by dsimp only [R]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have havg := ips_procedureA_expected_free_ge F hn hW hK
  obtain ⟨ω, hω⟩ := exists_ge_of_avg_ge (card_sampleSpace_pos F hR hH)
    (fun ω => (freeVars (procedureARestr F R H ω)).card) _ havg
  refine ⟨procedureARestr F R H ω, ?_, procedureARestr_all_literals F R H ω⟩
  set m := (freeVars (procedureARestr F R H ω)).card
  have hDenPos : (0 : ℚ) < 4 * (W : ℚ) ^ 2 + 2 * (n : ℚ) ^ 2 := by
    have hnP : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    positivity
  rw [div_le_iff₀ hDenPos] at hω
  have hFracLt : (n : ℚ) ^ 2 / (K : ℚ) < 1 := by
    have hKP : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
    rw [div_lt_one hKP]
    have hKeq : (K : ℚ) = (n : ℚ) ^ 2 + 1 := by dsimp only [K]; push_cast; ring
    linarith
  have hStrict : (n : ℚ) ^ 3 - 1 < (m : ℚ) * (4 * (W : ℚ) ^ 2 + 2 * (n : ℚ) ^ 2) := by
    linarith
  have hStrictNat : n ^ 3 < m * (4 * W ^ 2 + 2 * n ^ 2) + 1 := by
    have hQ : ((n ^ 3 : Nat) : ℚ) < ((m * (4 * W ^ 2 + 2 * n ^ 2) + 1 : Nat) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hQ
  exact Nat.le_of_lt_succ hStrictNat

/-- **Unconditional IPS bottom-layer collapse theorem (`ips_layer_collapse_2_2`).**
Proves `IPSLayerCollapse 2 2` (`c = 2, e = 2`, giving base `θ = e + 1 = 3`) unconditionally for
all `n : Nat` and every arbitrary-weight threshold circuit `C : Circuit n` of depth at least two.
Boundary cases `n = 0` and `W_1 = 0` are handled directly; the general case `n ≥ 1, W_1 ≥ 1`
applies `ips_genMonotone_family_collapse` to `depthOneFamily C` and uses
`4 * W_1 ^ 2 + 2 * n ^ 2 ≤ (2 * (C.wires + n)) ^ 2`. -/
theorem ips_layer_collapse_2_2 : IPSLayerCollapse 2 2 := by
  intro n C _hd
  -- Boundary case 1: `n = 0`.
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, Fin.elim0, ?_, by simp, ?_⟩
    · intro j
      exact Fin.elim0 j
    · intro k _ _
      refine ⟨Lit.const (C.gateVal k (Lit.subst Fin.elim0 Fin.elim0)), fun y => ?_⟩
      have hy : y = Fin.elim0 := funext fun j => Fin.elim0 j
      rw [hy]
      rfl
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let F := depthOneFamily C
    have hWle : totalWires F ≤ C.wires := depthOneFamily_total_wires_le C
    -- Boundary case 2: `totalWires F = 0` (every depth-one gate has empty support, hence constant).
    by_cases hW0 : totalWires F = 0
    · let ρ : PartialRestr n := fun _ => none
      have hfreeCard : (freeVars ρ).card = n := by
        have hEq : freeVars ρ = Finset.univ := by ext i; simp [ρ]
        rw [hEq, Finset.card_univ, Fintype.card_fin]
      refine ⟨(freeVars ρ).card, restrToLit ρ, restrToLit_isParityRestriction ρ, ?_, ?_⟩
      · rw [hfreeCard]
        have hsq : n ^ 2 ≤ (2 * (C.wires + n)) ^ 2 := by nlinarith
        calc n ^ (2 + 1) = n * n ^ 2 := by ring
          _ ≤ n * (2 * (C.wires + n)) ^ 2 := Nat.mul_le_mul_left n hsq
      · intro k hk hd1
        obtain ⟨idx, hidx⟩ := depthOneFamily_covers C hk hd1
        have hsupp0 : (F idx).supp.card = 0 := by
          have hle : (F idx).supp.card ≤ totalWires F := by
            unfold totalWires
            exact Finset.single_le_sum (f := fun k => (F k).supp.card)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
          omega
        have hsuppEmpty : (F idx).supp = ∅ := Finset.card_eq_zero.mp hsupp0
        obtain ⟨c, hc⟩ := (F idx).isConst_of_supp_empty hsuppEmpty
        refine ⟨Lit.const c, fun y => ?_⟩
        rw [hidx, hc]
        rfl
    · -- General case: `n ≥ 1` and `totalWires F ≥ 1`.
      have hWpos : 0 < totalWires F := Nat.pos_of_ne_zero hW0
      obtain ⟨ρ, hcard, hlits⟩ := ips_genMonotone_family_collapse F hn hWpos
      refine ⟨(freeVars ρ).card, restrToLit ρ, restrToLit_isParityRestriction ρ, ?_, ?_⟩
      · have hquad : 4 * totalWires F ^ 2 + 2 * n ^ 2 ≤ (2 * (C.wires + n)) ^ 2 := by
          nlinarith
        exact le_trans hcard (Nat.mul_le_mul_left _ hquad)
      · intro k hk hd1
        obtain ⟨idx, hidx⟩ := depthOneFamily_covers C hk hd1
        obtain ⟨l, hl⟩ := hlits idx
        refine ⟨l, fun y => ?_⟩
        rw [hidx]
        exact hl y

end ConvexityAndCollapse

end PNP.IPSProcedureAProbabilistic
