/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.PolarizingRandomWalkCore

/-!
# Unordered `ROBP` Fourier Growth (`CHRT '18`) & Polarizing-Walk vs Damped PRGs (`FK '18`)

This module formalizes Fourier growth of arbitrary-order read-once branching programs (`PermROBP`)
and the pseudorandom generators of Chattopadhyay, Hatami, Reingold, and Tal (*CCC 2018*,
`doi:10.4230/LIPIcs.CCC.2018.1`) and Forbes and Kelley (*FOCS 2018*,
`doi:10.1109/FOCS.2018.00093`):

1. **Permutation-Invariance, Restrictions, and Suffix Dynamics (`Section 1`):**
   - Proves `permROBP_fourierL1Level_eq`: permuting input coordinates preserves every Fourier `L₁`
     level `L_{1, k}(B) = L_{1, k}(B.prog)`.
   - Defines `robpRestrict` and `PermROBP.restrict` with exact evaluation laws (`PermROBP.eval_restrict`),
     showing width-`W` unordered ROBPs are closed under partial restrictions.
   - Defines `robpSuffixRun` and proves the exact single-layer Fourier recurrence `robpSuffixVal_fourierCoeff`
     along with forward/backward agreement `robpSuffixRun_eq_robpRunFrom`.
2. **Unconditional Width-`≤ 2` `CHRT '18` Fourier Growth & `O(log²(n/ε))` PRG (`Section 2`):**
   - Proves unconditionally (zero `Spec` hypotheses) that every `ROBP 2 n` and `PermROBP 2 n`
     satisfies `L_{1, k}(B) ≤ 2^k` for all `k ≥ 1` (`permROBP_width_le_two_fourierL1Level_le`),
     including explicit `roClauseToPermROBP` read-once CNF clauses (`roClause_fourierL1Level_le`).
   - Combines this with `PNP.PolarizingRandomWalkCore.chhl19_polarizing_walk_prg_theorem` to yield an
     unconditional PRG for all width-`≤ 2` unordered ROBPs with seed length `O(log²(n / ε))`
     (`permROBP_width2_unconditional_prg`).
3. **General-Width `CHRT '18` Growth, `FK '18` `O(log³ n)` PRG, & Regime Comparison (`Section 3`):**
   - Formalizes `CHRT18WidthGrowthSpec C_chrt W` (`L_{1, k}(B) ≤ (C_chrt · (clog₂(n+2)+2))^(W·k)`),
     discharges `CHRT18WidthGrowthSpec 1 W` unconditionally for all `W ≤ 2`, and derives
     `chrt18_unordered_robp_prg` with seed length `Õ((log n)^{2W + 2})`.
   - Defines `fk18SeedLen n W invEps` (`O(log³(n · W / ε))`, free of `W` in the exponent of `log n`),
     formalizes `FK18DampedPRGSpec`, and proves `chrt18_vs_fk18_seed_regimes`.
4. **Concrete `decide` Witnesses (`Section 4`):**
   - Certifies concrete width-`2` `ROBP` transition, `roClauseToPermROBP` evaluation, and seed-bound
     arithmetic witnesses via `decide`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UnorderedROBPFourierGrowthCore

open scoped BigOperators
open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore
open PNP.NisanZuckermanExtractorCore (unifDist mapDist)
open PNP.NisanZuckermanBlockSourcePRG (ROBP robpRunFrom robpEval)
open PNP.GMRTV12PseudorandomRestrictCore
  (ROClause PermROBP PermROBP.eval roClauseToPermROBP roClauseToPermROBP_eval)
open PNP.PolarizingRandomWalkCore

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Permutation-Invariance, Restrictions, and Suffix Dynamics -/

section ROBPStructureAndDynamics

/-- Permuting variable order preserves every Fourier `L₁` level `L_{1, k}`. -/
theorem permROBP_fourierL1Level_eq {W n : Nat} (B : PermROBP W n) (k : Nat) :
    fourierL1Level (fun x => boolToReal (B.eval x)) k =
      fourierL1Level (fun y => boolToReal (robpEval B.prog y)) k := by
  have heq : (fun x : Fin n → Bool => boolToReal (B.eval x)) =
      fun x => boolToReal (robpEval B.prog (fun i => x (B.order.symm.symm i))) := by
    funext x; simp [PermROBP.eval]
  rw [heq]
  exact fourierL1Level_comp_equiv B.order.symm (fun y => boolToReal (robpEval B.prog y)) k

/-- Restrict a layered `ROBP W n` by partial assignment `ρ : Fin n → Option Bool`. -/
def robpRestrict {W n : Nat} (M : ROBP W n) (ρ : Fin n → Option Bool) : ROBP W n where
  start := M.start
  step := fun i s b => M.step i s ((ρ i).getD b)
  acc := M.acc

private theorem robpRunFrom_restrict {W n : Nat} (M : ROBP W n) (ρ : Fin n → Option Bool)
    (s : Fin W) (k : Nat) :
    ∀ (m : Nat) (hk : k + m ≤ n) (bits : Fin m → Bool),
      robpRunFrom (robpRestrict M ρ) s k m hk bits =
        robpRunFrom M s k m hk (fun i => (ρ ⟨k + i.1, by omega⟩).getD (bits i))
  | 0, _, _ => rfl
  | m + 1, hk, bits => by
      dsimp only [robpRunFrom]
      have hih := robpRunFrom_restrict M ρ s k m (by omega)
        (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      rw [hih]
      rfl

/-- Exact evaluation semantics of `robpRestrict`. -/
theorem robpEval_restrict {W n : Nat} (M : ROBP W n) (ρ : Fin n → Option Bool)
    (y : Fin n → Bool) :
    robpEval (robpRestrict M ρ) y = robpEval M (completeAssign ρ y) := by
  unfold robpEval
  rw [robpRunFrom_restrict]
  dsimp only [robpRestrict]
  congr 2; funext i
  change (ρ ⟨0 + i.1, by omega⟩).getD (y i) = (ρ i).getD (y i)
  congr 2; ext; simp

/-- Restrict an arbitrary-order `PermROBP W n` by partial assignment `ρ : Fin n → Option Bool`,
preserving width `W` and length `n`. -/
def permROBPRestrict {W n : Nat} (B : PermROBP W n) (ρ : Fin n → Option Bool) : PermROBP W n where
  order := B.order
  prog := robpRestrict B.prog (fun i => ρ (B.order i))

/-- Exact evaluation semantics of `permROBPRestrict`. -/
theorem permROBPRestrict_eval {W n : Nat} (B : PermROBP W n) (ρ : Fin n → Option Bool)
    (y : Fin n → Bool) :
    (permROBPRestrict B ρ).eval y = B.eval (completeAssign ρ y) := by
  dsimp only [PermROBP.eval, permROBPRestrict]
  rw [robpEval_restrict]
  rfl

/-- Run `M : ROBP W n` over the final `m` layers `[n - m, n)` starting from state `s : Fin W`. -/
def robpSuffixRun {W n : Nat} (M : ROBP W n) :
    (m : Nat) → (m ≤ n) → Fin W → (Fin n → Bool) → Fin W
  | 0, _, s, _ => s
  | m + 1, hm, s, x =>
      let i₀ : Fin n := ⟨n - (m + 1), by omega⟩
      robpSuffixRun M m (by omega) (M.step i₀ s (x i₀)) x

/-- Forward-to-suffix factorization: running `k` layers from `0` and then the final `n - k` layers
from `n - (n - k)` yields the full `robpRunFrom M M.start 0 n (by omega) x`. -/
private theorem robpSuffixRun_comp_robpRunFrom {W n : Nat} (M : ROBP W n) (x : Fin n → Bool)
    (k : Nat) (hk : k ≤ n) :
    robpSuffixRun M (n - k) (Nat.sub_le n k)
        (robpRunFrom M M.start 0 k (by omega) (fun i => x ⟨i.1, by omega⟩)) x =
      robpRunFrom M M.start 0 n (by omega) x := by
  by_cases hkn : k = n
  · subst hkn
    simp only [Nat.sub_self, robpSuffixRun]
  · have hlt : k < n := lt_of_le_of_ne hk hkn
    have hstep := robpSuffixRun_comp_robpRunFrom M x (k + 1) hlt
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hk_idx : (⟨n - ((n - (k + 1)) + 1), by omega⟩ : Fin n) = ⟨k, hlt⟩ := by
      ext; dsimp; omega
    have hrun : robpRunFrom M M.start 0 (k + 1) (by omega) (fun i => x ⟨i.1, by omega⟩) =
        M.step ⟨k, hlt⟩ (robpRunFrom M M.start 0 k (by omega) (fun i => x ⟨i.1, by omega⟩))
          (x ⟨k, hlt⟩) := by
      dsimp only [robpRunFrom]
      congr 1; ext; dsimp; omega
    rw [hrun] at hstep
    rw [← hstep]
    clear hstep
    generalize robpRunFrom M M.start 0 k (by omega) (fun i => x ⟨i.1, by omega⟩) = s0
    have hrec : ∀ (m : Nat) (hm : m ≤ n), m = (n - (k + 1)) + 1 →
        robpSuffixRun M m hm s0 x =
          robpSuffixRun M (n - (k + 1)) (Nat.sub_le n (k + 1))
            (M.step ⟨k, hlt⟩ s0 (x ⟨k, hlt⟩)) x := by
      intro m hm heq
      subst heq
      dsimp only [robpSuffixRun]
      rw [hk_idx]
    exact hrec (n - k) (Nat.sub_le n k) hsub
termination_by n - k

/-- Full-run agreement between `robpSuffixRun M n (le_refl n) M.start x` and
`robpRunFrom M M.start 0 n (by omega) x`. -/
theorem robpSuffixRun_full_eq {W n : Nat} (M : ROBP W n) (x : Fin n → Bool) :
    robpSuffixRun M n (le_refl n) M.start x = robpRunFrom M M.start 0 n (by omega) x := by
  have h0 := robpSuffixRun_comp_robpRunFrom M x 0 (Nat.zero_le n)
  simpa [Nat.sub_zero, robpRunFrom] using h0

/-- Real-valued (`±1`) acceptance function of `M : ROBP W n` on the suffix `[n - m, n)` from state `u`. -/
noncomputable def robpSuffixVal {W n : Nat} (M : ROBP W n) (m : Nat) (hm : m ≤ n) (u : Fin W)
    (x : Fin n → Bool) : ℝ :=
  boolToReal (M.acc (robpSuffixRun M m hm u x))

/-- Pointwise bound `|robpSuffixVal M m hm u x| ≤ 1`. -/
theorem abs_robpSuffixVal_le_one {W n : Nat} (M : ROBP W n) (m : Nat) (hm : m ≤ n) (u : Fin W)
    (x : Fin n → Bool) :
    |robpSuffixVal M m hm u x| ≤ 1 :=
  abs_boolToReal_le_one _

/-- Full-length identity `robpSuffixVal M n (le_refl n) M.start x = boolToReal (robpEval M x)`. -/
theorem robpSuffixVal_full_eq {W n : Nat} (M : ROBP W n) (x : Fin n → Bool) :
    robpSuffixVal M n (le_refl n) M.start x = boolToReal (robpEval M x) := by
  unfold robpSuffixVal robpEval
  rw [robpSuffixRun_full_eq]

/-- `robpSuffixRun` depends only on coordinates `≥ n - m`. -/
private theorem robpSuffixRun_indep_of_lt {W n : Nat} (M : ROBP W n) :
    ∀ (m : Nat) (hm : m ≤ n) (u : Fin W) (x : Fin n → Bool) {v : Fin n} (_hv : v.1 < n - m),
      robpSuffixRun M m hm u (Function.update x v (!x v)) = robpSuffixRun M m hm u x
  | 0, _, _, _, _, _ => rfl
  | m + 1, hm, u, x, v, hv => by
      dsimp only [robpSuffixRun]
      have hne : v ≠ ⟨n - (m + 1), by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hup : Function.update x v (!x v) ⟨n - (m + 1), by omega⟩ = x ⟨n - (m + 1), by omega⟩ :=
        Function.update_of_ne hne.symm (!x v) x
      rw [hup]
      exact robpSuffixRun_indep_of_lt M m (by omega)
        (M.step ⟨n - (m + 1), by omega⟩ u (x ⟨n - (m + 1), by omega⟩)) x (by omega)

/-- Any Fourier coefficient `fourierCoeff (robpSuffixVal M m hm u) S` vanishes whenever `S`
contains a coordinate `v` with `v.1 < n - m`. -/
theorem robpSuffixVal_fourierCoeff_eq_zero_of_lt {W n : Nat} (M : ROBP W n)
    (m : Nat) (hm : m ≤ n) (u : Fin W) {S : Finset (Fin n)} {v : Fin n}
    (hvS : v ∈ S) (hv : v.1 < n - m) :
    fourierCoeff (robpSuffixVal M m hm u) S = 0 := by
  refine fourierCoeff_eq_zero_of_indep (fun x => ?_) hvS
  unfold robpSuffixVal
  rw [robpSuffixRun_indep_of_lt M m hm u x hv]

/-- Exact one-step multilinear decomposition of `robpSuffixVal M (m + 1) hm u x` along bit `i₀`. -/
private theorem robpSuffixVal_succ_eq {W n : Nat} (M : ROBP W n) (m : Nat) (hm : m + 1 ≤ n)
    (u : Fin W) (x : Fin n → Bool) :
    let i₀ : Fin n := ⟨n - (m + 1), by omega⟩
    let u0 := M.step i₀ u false
    let u1 := M.step i₀ u true
    robpSuffixVal M (m + 1) hm u x =
      (robpSuffixVal M m (by omega) u0 x + robpSuffixVal M m (by omega) u1 x) / 2 +
        boolSign (x i₀) *
          ((robpSuffixVal M m (by omega) u0 x - robpSuffixVal M m (by omega) u1 x) / 2) := by
  intro i₀ u0 u1
  unfold robpSuffixVal
  dsimp only [robpSuffixRun]
  cases hb : x i₀ <;> simp [boolSign, hb, u0, u1, i₀] <;> ring

private theorem fourierCoeff_linear_add {n : Nat} (g h : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => g x + h x) S = fourierCoeff g S + fourierCoeff h S := by
  unfold fourierCoeff uniformExpect
  have h1 : (fun x : Fin n → Bool => (g x + h x) * fourierChar S x) =
      fun x => g x * fourierChar S x + h x * fourierChar S x := by
    funext x; ring
  rw [h1, Finset.sum_add_distrib, mul_add]

private theorem fourierCoeff_linear_sub {n : Nat} (g h : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => g x - h x) S = fourierCoeff g S - fourierCoeff h S := by
  unfold fourierCoeff uniformExpect
  have h1 : (fun x : Fin n → Bool => (g x - h x) * fourierChar S x) =
      fun x => g x * fourierChar S x - h x * fourierChar S x := by
    funext x; ring
  rw [h1, Finset.sum_sub_distrib, mul_sub]

private theorem fourierCoeff_linear_div2 {n : Nat} (g : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => g x / 2) S = fourierCoeff g S / 2 := by
  unfold fourierCoeff uniformExpect
  have h1 : (fun x : Fin n → Bool => g x / 2 * fourierChar S x) =
      fun x => (1 / 2 : ℝ) * (g x * fourierChar S x) := by
    funext x; ring
  rw [h1, ← Finset.mul_sum]
  ring

private theorem fourierCoeff_mul_boolSign_mem {n : Nat} (g : (Fin n → Bool) → ℝ)
    {i₀ : Fin n} {S : Finset (Fin n)} (hi : i₀ ∈ S) :
    fourierCoeff (fun x => boolSign (x i₀) * g x) S = fourierCoeff g (S.erase i₀) := by
  unfold fourierCoeff uniformExpect
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hchar : fourierChar S x = boolSign (x i₀) * fourierChar (S.erase i₀) x := by
    unfold fourierChar
    exact (Finset.mul_prod_erase S (fun j => boolSign (x j)) hi).symm
  have hsq : boolSign (x i₀) * boolSign (x i₀) = 1 := by
    cases x i₀ <;> norm_num [boolSign]
  calc
    boolSign (x i₀) * g x * fourierChar S x
        = g x * (boolSign (x i₀) * boolSign (x i₀)) * fourierChar (S.erase i₀) x := by
          rw [hchar]; ring
    _ = g x * fourierChar (S.erase i₀) x := by rw [hsq, mul_one]

private theorem fourierCoeff_mul_boolSign_not_mem {n : Nat} (g : (Fin n → Bool) → ℝ)
    {i₀ : Fin n} {S : Finset (Fin n)} (hi : i₀ ∉ S) :
    fourierCoeff (fun x => boolSign (x i₀) * g x) S = fourierCoeff g (insert i₀ S) := by
  unfold fourierCoeff uniformExpect
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hchar : fourierChar (insert i₀ S) x = boolSign (x i₀) * fourierChar S x := by
    unfold fourierChar
    rw [Finset.prod_insert hi]
  dsimp only
  rw [hchar]; ring

/-- **Exact Single-Layer Fourier Recurrence (`robpSuffixVal_fourierCoeff`):**
Let `i₀ = ⟨n - (m + 1), _⟩`, `u0 = M.step i₀ u false`, and `u1 = M.step i₀ u true`.
- If `i₀ ∉ S`, `ĉ_u(m+1, S) = (ĉ_{u0}(m, S) + ĉ_{u1}(m, S)) / 2`.
- If `i₀ ∈ S`, `ĉ_u(m+1, S) = (ĉ_{u0}(m, S.erase i₀) - ĉ_{u1}(m, S.erase i₀)) / 2`. -/
theorem robpSuffixVal_fourierCoeff {W n : Nat} (M : ROBP W n) (m : Nat) (hm : m + 1 ≤ n)
    (u : Fin W) (S : Finset (Fin n)) :
    let i₀ : Fin n := ⟨n - (m + 1), by omega⟩
    let u0 := M.step i₀ u false
    let u1 := M.step i₀ u true
    fourierCoeff (robpSuffixVal M (m + 1) hm u) S =
      if i₀ ∈ S then
        (fourierCoeff (robpSuffixVal M m (by omega) u0) (S.erase i₀) -
          fourierCoeff (robpSuffixVal M m (by omega) u1) (S.erase i₀)) / 2
      else
        (fourierCoeff (robpSuffixVal M m (by omega) u0) S +
          fourierCoeff (robpSuffixVal M m (by omega) u1) S) / 2 := by
  intro i₀ u0 u1
  have hfun : robpSuffixVal M (m + 1) hm u =
      fun x => (robpSuffixVal M m (by omega) u0 x + robpSuffixVal M m (by omega) u1 x) / 2 +
        boolSign (x i₀) *
          ((robpSuffixVal M m (by omega) u0 x - robpSuffixVal M m (by omega) u1 x) / 2) := by
    funext x; exact robpSuffixVal_succ_eq M m hm u x
  rw [hfun, fourierCoeff_linear_add, fourierCoeff_linear_div2, fourierCoeff_linear_add]
  have hi₀_lt : i₀.1 < n - m := by dsimp [i₀]; omega
  by_cases hi : i₀ ∈ S
  · simp only [hi, ↓reduceIte]
    have hz0 := robpSuffixVal_fourierCoeff_eq_zero_of_lt M m (by omega) u0 hi hi₀_lt
    have hz1 := robpSuffixVal_fourierCoeff_eq_zero_of_lt M m (by omega) u1 hi hi₀_lt
    rw [hz0, hz1, zero_add, zero_div, zero_add]
    rw [fourierCoeff_mul_boolSign_mem _ hi, fourierCoeff_linear_div2, fourierCoeff_linear_sub]
  · simp only [hi, ↓reduceIte]
    rw [fourierCoeff_mul_boolSign_not_mem _ hi, fourierCoeff_linear_div2, fourierCoeff_linear_sub]
    have hi_ins : i₀ ∈ insert i₀ S := Finset.mem_insert_self i₀ S
    have hz0 := robpSuffixVal_fourierCoeff_eq_zero_of_lt M m (by omega) u0 hi_ins hi₀_lt
    have hz1 := robpSuffixVal_fourierCoeff_eq_zero_of_lt M m (by omega) u1 hi_ins hi₀_lt
    rw [hz0, hz1, sub_self, zero_div, add_zero]

end ROBPStructureAndDynamics

/-! ## Section 2: Unconditional Width-`≤ 2` `CHRT '18` Fourier Growth & `O(log²(n/ε))` PRG -/

section WidthTwoUnconditionalCHRT

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Half-difference Fourier `L₁` mass between the two states of a width-`2` `ROBP`:
`S₋(m, k) = ∑_{|S| = k} |ĉ₀(m, S) - ĉ₁(m, S)| / 2`. -/
noncomputable def width2DiffHalf {n : Nat} (M : ROBP 2 n) (m : Nat) (hm : m ≤ n) (k : Nat) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
    |fourierCoeff (robpSuffixVal M m hm 0) S -
      fourierCoeff (robpSuffixVal M m hm 1) S| / 2

/-- Cumulative active-split half-difference sum over the first `m` layers from the end:
`Active(m, k) = ∑_{t < m, layer (n-(t+1)) splits} S₋(t, k)`. -/
noncomputable def width2ActiveSum {n : Nat} (M : ROBP 2 n) :
    (m : Nat) → (m ≤ n) → Nat → ℝ
  | 0, _, _ => 0
  | m + 1, hm, k =>
      let i₀ : Fin n := ⟨n - (m + 1), by omega⟩
      let split0 := M.step i₀ 0 false ≠ M.step i₀ 0 true
      let split1 := M.step i₀ 1 false ≠ M.step i₀ 1 true
      width2ActiveSum M m (by omega) k +
        if split0 ∨ split1 then width2DiffHalf M m (by omega) k else 0

/-- Maximum level-`k` Fourier `L₁` weight across the two suffix states of `M : ROBP 2 n`. -/
noncomputable def width2MaxL1 {n : Nat} (M : ROBP 2 n) (m : Nat) (hm : m ≤ n) (k : Nat) : ℝ :=
  max (fourierL1Level (robpSuffixVal M m hm 0) k)
    (fourierL1Level (robpSuffixVal M m hm 1) k)

private theorem width2DiffHalf_nonneg {n : Nat} (M : ROBP 2 n) (m : Nat) (hm : m ≤ n) (k : Nat) :
    0 ≤ width2DiffHalf M m hm k :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem ite_nonneg_of_nonneg {P : Prop} [Decidable P] {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ if P then r else 0 := by
  split_ifs <;> [exact hr; exact le_rfl]

private theorem width2ActiveSum_nonneg {n : Nat} (M : ROBP 2 n) :
    ∀ (m : Nat) (hm : m ≤ n) (k : Nat), 0 ≤ width2ActiveSum M m hm k
  | 0, _, _ => le_rfl
  | m + 1, hm, k => by
      dsimp only [width2ActiveSum]
      exact add_nonneg (width2ActiveSum_nonneg M m (by omega) k)
        (ite_nonneg_of_nonneg (width2DiffHalf_nonneg M m (by omega) k))

private theorem width2_base_diffHalf_zero_le_one {n : Nat} (M : ROBP 2 n) :
    width2DiffHalf M 0 (Nat.zero_le n) 0 ≤ 1 := by
  unfold width2DiffHalf
  have hflt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 0) = {∅} := by
    ext S; simp [Finset.card_eq_zero]
  rw [hflt, Finset.sum_singleton]
  have hb0 : |fourierCoeff (robpSuffixVal M 0 (Nat.zero_le n) 0) ∅| ≤ 1 := by
    rw [fourierCoeff_empty]
    change |uniformExpect (fun _ : Fin n → Bool => boolToReal (M.acc 0))| ≤ 1
    rw [uniformExpect_const]
    exact abs_boolToReal_le_one _
  have hb1 : |fourierCoeff (robpSuffixVal M 0 (Nat.zero_le n) 1) ∅| ≤ 1 := by
    rw [fourierCoeff_empty]
    change |uniformExpect (fun _ : Fin n → Bool => boolToReal (M.acc 1))| ≤ 1
    rw [uniformExpect_const]
    exact abs_boolToReal_le_one _
  have htri : |fourierCoeff (robpSuffixVal M 0 (Nat.zero_le n) 0) ∅ -
      fourierCoeff (robpSuffixVal M 0 (Nat.zero_le n) 1) ∅| ≤ 2 := by
    have := abs_sub_le (fourierCoeff (robpSuffixVal M 0 (Nat.zero_le n) 0) ∅) 0
      (fourierCoeff (robpSuffixVal M 0 (Nat.zero_le n) 1) ∅)
    rw [sub_zero, zero_sub, abs_neg] at this
    linarith
  linarith

private theorem width2_base_maxL1_succ_eq_zero {n : Nat} (M : ROBP 2 n) (k : Nat) :
    width2MaxL1 M 0 (Nat.zero_le n) (k + 1) = 0 := by
  have hz : ∀ (u : Fin 2) (S : Finset (Fin n)), S.card = k + 1 →
      fourierCoeff (robpSuffixVal M 0 (Nat.zero_le n) u) S = 0 := by
    intro u S hSk
    have hSne : S ≠ ∅ := by intro h0; rw [h0, Finset.card_empty] at hSk; omega
    have hfun : robpSuffixVal M 0 (Nat.zero_le n) u = fun _ => boolToReal (M.acc u) := rfl
    rw [hfun]
    unfold fourierCoeff
    rw [uniformExpect_mul_const, uniformExpect_fourierChar, ite_eq_right hSne, mul_zero]
  have hL : ∀ u : Fin 2, fourierL1Level (robpSuffixVal M 0 (Nat.zero_le n) u) (k + 1) = 0 := by
    intro u; unfold fourierL1Level
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hz u S (Finset.mem_filter.mp hS).2, abs_zero]
  unfold width2MaxL1
  rw [hL 0, hL 1, max_self]

private theorem abs_half (x : ℝ) : |x / 2| = |x| / 2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem abs_sub_avg_left (a b : ℝ) : |a - (a + b) / 2| = |a - b| / 2 := by
  rw [show a - (a + b) / 2 = (a - b) / 2 by ring, abs_half]

private theorem abs_sub_avg_right (a b : ℝ) : |(a + b) / 2 - b| = |a - b| / 2 := by
  rw [show (a + b) / 2 - b = (a - b) / 2 by ring, abs_half]

private theorem abs_sub_avg_left_swap (a b : ℝ) : |a - (b + a) / 2| = |a - b| / 2 := by
  rw [add_comm b a, abs_sub_avg_left]

private theorem abs_sub_avg_right_swap (a b : ℝ) : |(b + a) / 2 - b| = |a - b| / 2 := by
  rw [add_comm b a, abs_sub_avg_right]

/-- Pointwise 2-state transition helper on `i₀ ∉ S` and `i₀ ∈ S` for all `2^4 = 16` rules. -/
private theorem width2_pt_diff_le (a0 a1 b0 b1 : Fin 2) (f : Fin 2 → ℝ) :
    let u0 := (f a0 + f a1) / 2
    let u1 := (f b0 + f b1) / 2
    |u0 - u1| / 2 ≤
      if a0 ≠ a1 ∧ b0 ≠ b1 then (0 : ℝ)
      else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then (|f 0 - f 1| / 2) / 2
      else |f 0 - f 1| / 2 := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [abs_sub_avg_left, abs_sub_avg_right, abs_sub_avg_left_swap, abs_sub_avg_right_swap,
      abs_sub_comm (f 1) (f 0), add_comm (f 1) (f 0)] <;>
    positivity

private theorem width2_pt_mem_diff_le (a0 a1 b0 b1 : Fin 2) (g : Fin 2 → ℝ) :
    let v0 := (g a0 - g a1) / 2
    let v1 := (g b0 - g b1) / 2
    |v0 - v1| / 2 ≤
      if a0 ≠ a1 ∧ b0 ≠ b1 then |g 0 - g 1| / 2
      else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then (|g 0 - g 1| / 2) / 2
      else (0 : ℝ) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [abs_half, abs_sub_comm (g 1) (g 0),
      show ((g 0 - g 1) / 2 - (g 1 - g 0) / 2) = g 0 - g 1 by ring,
      show ((g 1 - g 0) / 2 - (g 0 - g 1) / 2) = g 1 - g 0 by ring] <;>
    positivity

private theorem width2_pt_mem_abs_le (a0 a1 b0 b1 : Fin 2) (g : Fin 2 → ℝ) (u : Fin 2) :
    let val := if u = 0 then (g a0 - g a1) / 2 else (g b0 - g b1) / 2
    |val| ≤
      if (a0 ≠ a1 ∨ b0 ≠ b1) then |g 0 - g 1| / 2 else 0 := by
  fin_cases u <;> fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [abs_half, abs_sub_comm (g 1) (g 0)] <;>
    positivity

/-- Bijection between `{S | S.card = k + 1 ∧ i₀ ∈ S}` and `{T | T.card = k ∧ i₀ ∉ T}` via `erase i₀`. -/
private theorem sum_filter_mem_erase {n : Nat} (i₀ : Fin n) (k : Nat) (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∈ S),
        F (S.erase i₀) =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k ∧ i₀ ∉ T),
        F T := by
  refine Finset.sum_bij (fun S _ => S.erase i₀) ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hcard, hi⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [Finset.card_erase_of_mem hi, hcard]; simp,
      Finset.notMem_erase i₀ S⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hi₁ : i₀ ∈ S₁ := (Finset.mem_filter.mp hS₁).2.2
    have hi₂ : i₀ ∈ S₂ := (Finset.mem_filter.mp hS₂).2.2
    have h1 : insert i₀ (S₁.erase i₀) = S₁ := Finset.insert_erase hi₁
    have h2 : insert i₀ (S₂.erase i₀) = S₂ := Finset.insert_erase hi₂
    rw [← h1, ← h2, heq]
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨_, hcard, hi⟩
    refine ⟨insert i₀ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      Finset.mem_insert_self i₀ T⟩, Finset.erase_insert hi⟩
    rw [Finset.card_insert_of_notMem hi, hcard]
  · intro _ _; rfl

/-- Splitting `∑_{|S| = k}` into `{|S| = k ∧ i₀ ∈ S}` + `{|S| = k ∧ i₀ ∉ S}`. -/
private theorem sum_filter_card_split {n : Nat} (i₀ : Fin n) (k : Nat) (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k), F S =
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ i₀ ∈ S), F S) +
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ i₀ ∉ S), F S) := by
  have hunion :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k) =
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ i₀ ∈ S) ∪
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ i₀ ∉ S) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]; tauto
  have hdisj : Disjoint
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ i₀ ∈ S))
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ i₀ ∉ S)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  rw [hunion, Finset.sum_union hdisj]

private theorem sum_filter_nonmem_le_sum_card {n : Nat} (i₀ : Fin n) (k : Nat)
    {F : Finset (Fin n) → ℝ} (hF : ∀ S, 0 ≤ F S) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ i₀ ∉ S), F S ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k), F S :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun S hS => by
      rcases Finset.mem_filter.mp hS with ⟨hu, hk, _⟩
      exact Finset.mem_filter.mpr ⟨hu, hk⟩)
    (fun S _ _ => hF S)

private theorem width2_step_diffHalf_zero {n : Nat} (M : ROBP 2 n) (m : Nat) (hm : m + 1 ≤ n) :
    let i₀ : Fin n := ⟨n - (m + 1), by omega⟩
    let split0 := M.step i₀ 0 false ≠ M.step i₀ 0 true
    let split1 := M.step i₀ 1 false ≠ M.step i₀ 1 true
    2 * width2DiffHalf M (m + 1) hm 0 +
        (if split0 ∨ split1 then width2DiffHalf M m (by omega) 0 else 0) ≤
      2 * width2DiffHalf M m (by omega) 0 := by
  intro i₀ split0 split1
  have hrew0 : width2DiffHalf M (m + 1) hm 0 =
      |fourierCoeff (robpSuffixVal M (m + 1) hm 0) ∅ -
        fourierCoeff (robpSuffixVal M (m + 1) hm 1) ∅| / 2 := by
    unfold width2DiffHalf
    have hflt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [hflt, Finset.sum_singleton]
  have hrewm : width2DiffHalf M m (by omega) 0 =
      |fourierCoeff (robpSuffixVal M m (by omega) 0) ∅ -
        fourierCoeff (robpSuffixVal M m (by omega) 1) ∅| / 2 := by
    unfold width2DiffHalf
    have hflt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [hflt, Finset.sum_singleton]
  have hc0 := robpSuffixVal_fourierCoeff M m hm 0 ∅
  have hc1 := robpSuffixVal_fourierCoeff M m hm 1 ∅
  simp only [Finset.notMem_empty, ↓reduceIte] at hc0 hc1
  rw [hrew0, hrewm, hc0, hc1]
  have hpt := width2_pt_diff_le
    (M.step i₀ 0 false) (M.step i₀ 0 true)
    (M.step i₀ 1 false) (M.step i₀ 1 true)
    (fun u => fourierCoeff (robpSuffixVal M m (by omega) u) ∅)
  by_cases h0 : M.step i₀ 0 false = M.step i₀ 0 true <;>
    by_cases h1 : M.step i₀ 1 false = M.step i₀ 1 true <;>
    simp only [h0, h1, i₀, split0, split1, ne_eq, not_true_eq_false, false_and, true_and,
      and_false, or_self, or_true, true_or, ↓reduceIte, not_false_eq_true, true_and] at hpt ⊢ <;>
    linarith [abs_nonneg (fourierCoeff (robpSuffixVal M m (by omega) 0) ∅ -
      fourierCoeff (robpSuffixVal M m (by omega) 1) ∅)]

private theorem width2_base_diffHalf_succ_eq_zero {n : Nat} (M : ROBP 2 n) (k : Nat) :
    width2DiffHalf M 0 (Nat.zero_le n) (k + 1) = 0 := by
  unfold width2DiffHalf
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSk : S.card = k + 1 := (Finset.mem_filter.mp hS).2
  have hSne : S ≠ ∅ := by intro h0; rw [h0, Finset.card_empty] at hSk; omega
  have hz : ∀ u : Fin 2, fourierCoeff (robpSuffixVal M 0 (Nat.zero_le n) u) S = 0 := by
    intro u
    have hfun : robpSuffixVal M 0 (Nat.zero_le n) u = fun _ => boolToReal (M.acc u) := rfl
    rw [hfun]
    unfold fourierCoeff
    rw [uniformExpect_mul_const, uniformExpect_fourierChar, ite_eq_right hSne, mul_zero]
  rw [hz 0, hz 1, sub_self, abs_zero, zero_div]

private theorem width2_step_diffHalf_succ {n : Nat} (M : ROBP 2 n) (m : Nat) (hm : m + 1 ≤ n)
    (k : Nat) :
    let i₀ : Fin n := ⟨n - (m + 1), by omega⟩
    let split0 := M.step i₀ 0 false ≠ M.step i₀ 0 true
    let split1 := M.step i₀ 1 false ≠ M.step i₀ 1 true
    2 * width2DiffHalf M (m + 1) hm (k + 1) +
        (if split0 ∨ split1 then width2DiffHalf M m (by omega) (k + 1) else 0) ≤
      2 * width2DiffHalf M m (by omega) (k + 1) +
        2 * (if split0 ∨ split1 then width2DiffHalf M m (by omega) k else 0) := by
  intro i₀ split0 split1
  have hsplit : width2DiffHalf M (m + 1) hm (k + 1) =
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∈ S),
          |fourierCoeff (robpSuffixVal M (m + 1) hm 0) S -
            fourierCoeff (robpSuffixVal M (m + 1) hm 1) S| / 2) +
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∉ S),
          |fourierCoeff (robpSuffixVal M (m + 1) hm 0) S -
            fourierCoeff (robpSuffixVal M (m + 1) hm 1) S| / 2) := by
    unfold width2DiffHalf
    exact sum_filter_card_split i₀ (k + 1) _
  rw [hsplit]
  let a0 := M.step i₀ 0 false
  let a1 := M.step i₀ 0 true
  let b0 := M.step i₀ 1 false
  let b1 := M.step i₀ 1 true
  let c0 := fun u S => fourierCoeff (robpSuffixVal M m (by omega) u) S
  have hmem_sum :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∈ S),
          |fourierCoeff (robpSuffixVal M (m + 1) hm 0) S -
            fourierCoeff (robpSuffixVal M (m + 1) hm 1) S| / 2 ≤
        if a0 ≠ a1 ∧ b0 ≠ b1 then width2DiffHalf M m (by omega) k
        else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then
          width2DiffHalf M m (by omega) k / 2
        else 0 := by
    have h1 :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∈ S),
            |fourierCoeff (robpSuffixVal M (m + 1) hm 0) S -
              fourierCoeff (robpSuffixVal M (m + 1) hm 1) S| / 2 ≤
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∈ S),
            (if a0 ≠ a1 ∧ b0 ≠ b1 then
               |c0 0 (S.erase i₀) - c0 1 (S.erase i₀)| / 2
             else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then
               (|c0 0 (S.erase i₀) - c0 1 (S.erase i₀)| / 2) / 2
             else 0) := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hi : (⟨n - (m + 1), by omega⟩ : Fin n) ∈ S := (Finset.mem_filter.mp hS).2.2
      rw [robpSuffixVal_fourierCoeff M m hm 0 S, robpSuffixVal_fourierCoeff M m hm 1 S]
      simp only [hi, ↓reduceIte]
      exact width2_pt_mem_diff_le a0 a1 b0 b1 (fun u => c0 u (S.erase i₀))
    refine h1.trans ?_
    rw [sum_filter_mem_erase i₀ k (fun T =>
      if a0 ≠ a1 ∧ b0 ≠ b1 then |c0 0 T - c0 1 T| / 2
      else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then
        (|c0 0 T - c0 1 T| / 2) / 2
      else 0)]
    have h2 := sum_filter_nonmem_le_sum_card i₀ k (F := fun T =>
      if a0 ≠ a1 ∧ b0 ≠ b1 then |c0 0 T - c0 1 T| / 2
      else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then
        (|c0 0 T - c0 1 T| / 2) / 2
      else 0) (fun _ => by split_ifs <;> positivity)
    refine h2.trans ?_
    unfold width2DiffHalf
    dsimp only [c0]
    by_cases ha : a0 = a1 <;> by_cases hb : b0 = b1 <;>
      simp only [ha, hb, ne_eq, not_true_eq_false, false_and, true_and, and_false, or_self,
        or_true, true_or, ↓reduceIte, not_false_eq_true, Finset.sum_const_zero]
    all_goals first | exact le_rfl | exact le_of_eq (Finset.sum_div _ _ _).symm
  have hnonmem_sum :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∉ S),
          |fourierCoeff (robpSuffixVal M (m + 1) hm 0) S -
            fourierCoeff (robpSuffixVal M (m + 1) hm 1) S| / 2 ≤
        if a0 ≠ a1 ∧ b0 ≠ b1 then (0 : ℝ)
        else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then
          width2DiffHalf M m (by omega) (k + 1) / 2
        else width2DiffHalf M m (by omega) (k + 1) := by
    have h1 :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∉ S),
            |fourierCoeff (robpSuffixVal M (m + 1) hm 0) S -
              fourierCoeff (robpSuffixVal M (m + 1) hm 1) S| / 2 ≤
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∉ S),
            (if a0 ≠ a1 ∧ b0 ≠ b1 then (0 : ℝ)
             else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then
               (|c0 0 S - c0 1 S| / 2) / 2
             else |c0 0 S - c0 1 S| / 2) := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hi : (⟨n - (m + 1), by omega⟩ : Fin n) ∉ S := (Finset.mem_filter.mp hS).2.2
      rw [robpSuffixVal_fourierCoeff M m hm 0 S, robpSuffixVal_fourierCoeff M m hm 1 S]
      simp only [hi, ↓reduceIte]
      exact width2_pt_diff_le a0 a1 b0 b1 (fun u => c0 u S)
    refine h1.trans ?_
    have h2 := sum_filter_nonmem_le_sum_card i₀ (k + 1) (F := fun S =>
      if a0 ≠ a1 ∧ b0 ≠ b1 then (0 : ℝ)
      else if (a0 ≠ a1 ∧ b0 = b1) ∨ (a0 = a1 ∧ b0 ≠ b1) then
        (|c0 0 S - c0 1 S| / 2) / 2
      else |c0 0 S - c0 1 S| / 2) (fun _ => by split_ifs <;> positivity)
    refine h2.trans ?_
    unfold width2DiffHalf
    dsimp only [c0]
    by_cases ha : a0 = a1 <;> by_cases hb : b0 = b1 <;>
      simp only [ha, hb, ne_eq, not_true_eq_false, false_and, true_and, and_false, or_self,
        or_true, true_or, ↓reduceIte, not_false_eq_true, Finset.sum_const_zero]
    all_goals first | exact le_rfl | exact le_of_eq (Finset.sum_div _ _ _).symm
  have hDk_nn : 0 ≤ width2DiffHalf M m (by omega) k := width2DiffHalf_nonneg M m (by omega) k
  have hDk1_nn : 0 ≤ width2DiffHalf M m (by omega) (k + 1) :=
    width2DiffHalf_nonneg M m (by omega) (k + 1)
  have hsp0 : split0 ↔ a0 ≠ a1 := Iff.rfl
  have hsp1 : split1 ↔ b0 ≠ b1 := Iff.rfl
  by_cases ha : a0 = a1 <;> by_cases hb : b0 = b1 <;>
    simp only [hsp0, hsp1, ha, hb, ne_eq, not_true_eq_false, false_and,
      true_and, and_false, or_self, or_true, true_or, ↓reduceIte, not_false_eq_true]
      at hmem_sum hnonmem_sum ⊢ <;>
    linarith

private theorem width2_active_pot_zero {n : Nat} (M : ROBP 2 n) :
    ∀ (m : Nat) (hm : m ≤ n),
      width2ActiveSum M m hm 0 + 2 * width2DiffHalf M m hm 0 ≤ 2
  | 0, _ => by
      dsimp only [width2ActiveSum]
      rw [zero_add]
      linarith [width2_base_diffHalf_zero_le_one M]
  | m + 1, hm => by
      have ih := width2_active_pot_zero M m (by omega)
      have hstep := width2_step_diffHalf_zero M m hm
      dsimp only [width2ActiveSum]
      linarith

private theorem width2_active_pot_succ {n : Nat} (M : ROBP 2 n) (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ n),
      width2ActiveSum M m hm (k + 1) + 2 * width2DiffHalf M m hm (k + 1) ≤
        2 * width2ActiveSum M m hm k
  | 0, _ => by
      dsimp only [width2ActiveSum]
      rw [width2_base_diffHalf_succ_eq_zero]
      linarith
  | m + 1, hm => by
      have ih := width2_active_pot_succ M k m (by omega)
      have hstep := width2_step_diffHalf_succ M m hm k
      dsimp only [width2ActiveSum]
      linarith

private theorem width2_activeSum_le_pow {n : Nat} (M : ROBP 2 n) (m : Nat) (hm : m ≤ n) :
    ∀ k : Nat, width2ActiveSum M m hm k ≤ (2 : ℝ) ^ (k + 1)
  | 0 => by
      have hpot := width2_active_pot_zero M m hm
      have hdiff := width2DiffHalf_nonneg M m hm 0
      norm_num; linarith
  | k + 1 => by
      have ih := width2_activeSum_le_pow M m hm k
      have hpot := width2_active_pot_succ M k m hm
      have hdiff := width2DiffHalf_nonneg M m hm (k + 1)
      calc
        width2ActiveSum M m hm (k + 1)
            ≤ 2 * width2ActiveSum M m hm k := by linarith
        _ ≤ 2 * (2 : ℝ) ^ (k + 1) := by linarith
        _ = (2 : ℝ) ^ (k + 2) := by ring

private theorem width2_step_maxL1_succ {n : Nat} (M : ROBP 2 n) (m : Nat) (hm : m + 1 ≤ n)
    (k : Nat) :
    let i₀ : Fin n := ⟨n - (m + 1), by omega⟩
    let split0 := M.step i₀ 0 false ≠ M.step i₀ 0 true
    let split1 := M.step i₀ 1 false ≠ M.step i₀ 1 true
    width2MaxL1 M (m + 1) hm (k + 1) ≤
      width2MaxL1 M m (by omega) (k + 1) +
        (if split0 ∨ split1 then width2DiffHalf M m (by omega) k else 0) := by
  intro i₀ split0 split1
  let a0 := M.step i₀ 0 false
  let a1 := M.step i₀ 0 true
  let b0 := M.step i₀ 1 false
  let b1 := M.step i₀ 1 true
  have hunit : ∀ u : Fin 2,
      fourierL1Level (robpSuffixVal M (m + 1) hm u) (k + 1) ≤
        width2MaxL1 M m (by omega) (k + 1) +
          (if split0 ∨ split1 then width2DiffHalf M m (by omega) k else 0) := by
    intro u
    unfold fourierL1Level
    rw [sum_filter_card_split i₀ (k + 1)]
    let u0 := M.step i₀ u false
    let u1 := M.step i₀ u true
    have hnonmem :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∉ S),
            |fourierCoeff (robpSuffixVal M (m + 1) hm u) S| ≤
          width2MaxL1 M m (by omega) (k + 1) := by
      by_cases hu : u0 = u1
      · have hpt :
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                (fun S => S.card = k + 1 ∧ i₀ ∉ S),
                |fourierCoeff (robpSuffixVal M (m + 1) hm u) S| =
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                  (fun S => S.card = k + 1 ∧ i₀ ∉ S),
                  |fourierCoeff (robpSuffixVal M m (by omega) u0) S| := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hi : (⟨n - (m + 1), by omega⟩ : Fin n) ∉ S := (Finset.mem_filter.mp hS).2.2
          rw [robpSuffixVal_fourierCoeff M m hm u S]
          simp only [hi, ↓reduceIte]
          change |(fourierCoeff (robpSuffixVal M m (by omega) u0) S +
              fourierCoeff (robpSuffixVal M m (by omega) u1) S) / 2| = _
          rw [← hu]
          congr 1; ring
        rw [hpt]
        have hsub := sum_filter_nonmem_le_sum_card i₀ (k + 1)
          (F := fun S => |fourierCoeff (robpSuffixVal M m (by omega) u0) S|)
          (fun _ => abs_nonneg _)
        refine hsub.trans ?_
        rcases fin2_eq_zero_or_one u0 with hu0 | hu0 <;> rw [hu0]
        · exact le_max_left _ _
        · exact le_max_right _ _
      · have hpt :
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                (fun S => S.card = k + 1 ∧ i₀ ∉ S),
                |fourierCoeff (robpSuffixVal M (m + 1) hm u) S| ≤
              (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1),
                  |fourierCoeff (robpSuffixVal M m (by omega) u0) S| +
               ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1),
                  |fourierCoeff (robpSuffixVal M m (by omega) u1) S|) / 2 := by
          have h1 :
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                  (fun S => S.card = k + 1 ∧ i₀ ∉ S),
                  |fourierCoeff (robpSuffixVal M (m + 1) hm u) S| ≤
                ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                    (fun S => S.card = k + 1 ∧ i₀ ∉ S),
                    (|fourierCoeff (robpSuffixVal M m (by omega) u0) S| +
                      |fourierCoeff (robpSuffixVal M m (by omega) u1) S|) / 2 := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hi : (⟨n - (m + 1), by omega⟩ : Fin n) ∉ S := (Finset.mem_filter.mp hS).2.2
            rw [robpSuffixVal_fourierCoeff M m hm u S]
            simp only [hi, ↓reduceIte]
            change |(fourierCoeff (robpSuffixVal M m (by omega) u0) S +
                fourierCoeff (robpSuffixVal M m (by omega) u1) S) / 2| ≤ _
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          refine h1.trans ?_
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have hs0 := sum_filter_nonmem_le_sum_card i₀ (k + 1)
            (F := fun S => |fourierCoeff (robpSuffixVal M m (by omega) u0) S|)
            (fun _ => abs_nonneg _)
          have hs1 := sum_filter_nonmem_le_sum_card i₀ (k + 1)
            (F := fun S => |fourierCoeff (robpSuffixVal M m (by omega) u1) S|)
            (fun _ => abs_nonneg _)
          linarith
        have hb0 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1),
            |fourierCoeff (robpSuffixVal M m (by omega) u0) S| ≤
              width2MaxL1 M m (by omega) (k + 1) := by
          rcases fin2_eq_zero_or_one u0 with hu0 | hu0 <;> rw [hu0]
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hb1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1),
            |fourierCoeff (robpSuffixVal M m (by omega) u1) S| ≤
              width2MaxL1 M m (by omega) (k + 1) := by
          rcases fin2_eq_zero_or_one u1 with hu1 | hu1 <;> rw [hu1]
          · exact le_max_left _ _
          · exact le_max_right _ _
        linarith
    have hmem :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∈ S),
            |fourierCoeff (robpSuffixVal M (m + 1) hm u) S| ≤
          if split0 ∨ split1 then width2DiffHalf M m (by omega) k else 0 := by
      have h1 :
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∈ S),
              |fourierCoeff (robpSuffixVal M (m + 1) hm u) S| ≤
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k + 1 ∧ i₀ ∈ S),
              (if a0 ≠ a1 ∨ b0 ≠ b1 then
                 |fourierCoeff (robpSuffixVal M m (by omega) 0) (S.erase i₀) -
                   fourierCoeff (robpSuffixVal M m (by omega) 1) (S.erase i₀)| / 2
               else 0) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hi : (⟨n - (m + 1), by omega⟩ : Fin n) ∈ S := (Finset.mem_filter.mp hS).2.2
        rw [robpSuffixVal_fourierCoeff M m hm u S]
        simp only [hi, ↓reduceIte]
        have hpt := width2_pt_mem_abs_le a0 a1 b0 b1
          (fun v => fourierCoeff (robpSuffixVal M m (by omega) v) (S.erase i₀)) u
        rcases fin2_eq_zero_or_one u with hu' | hu'
        · subst hu'; simpa [a0, a1, b0, b1] using hpt
        · subst hu'; simpa [a0, a1, b0, b1] using hpt
      refine h1.trans ?_
      rw [sum_filter_mem_erase i₀ k (fun T =>
        if a0 ≠ a1 ∨ b0 ≠ b1 then
          |fourierCoeff (robpSuffixVal M m (by omega) 0) T -
            fourierCoeff (robpSuffixVal M m (by omega) 1) T| / 2
        else 0)]
      have hsub := sum_filter_nonmem_le_sum_card i₀ k
        (F := fun T =>
          if a0 ≠ a1 ∨ b0 ≠ b1 then
            |fourierCoeff (robpSuffixVal M m (by omega) 0) T -
              fourierCoeff (robpSuffixVal M m (by omega) 1) T| / 2
          else 0)
        (fun _ => by split_ifs <;> positivity)
      refine hsub.trans ?_
      by_cases hor : a0 ≠ a1 ∨ b0 ≠ b1
      · simp only [hor, a0, a1, b0, b1, split0, split1, ↓reduceIte]
        rfl
      · simp only [hor, a0, a1, b0, b1, split0, split1, ↓reduceIte, Finset.sum_const_zero]
        exact le_rfl
    linarith
  exact max_le (hunit 0) (hunit 1)

private theorem width2_maxL1_le_activeSum {n : Nat} (M : ROBP 2 n) (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ n), width2MaxL1 M m hm (k + 1) ≤ width2ActiveSum M m hm k
  | 0, _ => by
      dsimp only [width2ActiveSum]
      rw [width2_base_maxL1_succ_eq_zero]
  | m + 1, hm => by
      have ih := width2_maxL1_le_activeSum M k m (by omega)
      have hstep := width2_step_maxL1_succ M m hm k
      dsimp only [width2ActiveSum]
      linarith

/-- **Unconditional Width-`2` `ROBP` Fourier Growth (`robp_width2_fourierL1Level_le`):**
Every layered width-`2` `ROBP 2 n` satisfies `L_{1, k}(M) ≤ 2 ^ k` for all `k ≥ 1`. -/
theorem robp_width2_fourierL1Level_le {n : Nat} (M : ROBP 2 n) (k : Nat) (hk : 1 ≤ k) :
    fourierL1Level (fun x => boolToReal (robpEval M x)) k ≤ (2 : ℝ) ^ k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfull : (fun x : Fin n → Bool => boolToReal (robpEval M x)) =
      robpSuffixVal M n (le_refl n) M.start := by
    funext x; exact (robpSuffixVal_full_eq M x).symm
  rw [hfull]
  have h1 : fourierL1Level (robpSuffixVal M n (le_refl n) M.start) (k' + 1) ≤
      width2MaxL1 M n (le_refl n) (k' + 1) := by
    rcases fin2_eq_zero_or_one M.start with hst | hst <;> rw [hst]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h2 := width2_maxL1_le_activeSum M k' n (le_refl n)
  have h3 := width2_activeSum_le_pow M n (le_refl n) k'
  exact h1.trans (h2.trans h3)

/-- **Unconditional Width-`≤ 2` Arbitrary-Order `ROBP` Fourier Growth
(`permROBP_width_le_two_fourierL1Level_le`):**
Every arbitrary-order `B : PermROBP W n` with `W ≤ 2` satisfies `L_{1, k}(B) ≤ 2 ^ k` for `k ≥ 1`. -/
theorem permROBP_width_le_two_fourierL1Level_le {W n : Nat} (hW : W ≤ 2)
    (B : PermROBP W n) (k : Nat) (hk : 1 ≤ k) :
    fourierL1Level (fun x => boolToReal (B.eval x)) k ≤ (2 : ℝ) ^ k := by
  rw [permROBP_fourierL1Level_eq B k]
  rcases (by omega : W = 0 ∨ W = 1 ∨ W = 2) with rfl | rfl | rfl
  · exact Fin.elim0 B.prog.start
  · have hconst : ∀ y : Fin n → Bool,
        boolToReal (robpEval B.prog y) = boolToReal (B.prog.acc ⟨0, by decide⟩) := by
      intro y
      have hst : robpRunFrom B.prog B.prog.start 0 n (by omega) y = ⟨0, by decide⟩ :=
        Subsingleton.elim _ _
      unfold robpEval
      rw [hst]
    have hfun : (fun y : Fin n → Bool => boolToReal (robpEval B.prog y)) =
        fun _ => boolToReal (B.prog.acc ⟨0, by decide⟩) := funext hconst
    rw [hfun]
    unfold fourierL1Level
    have hz : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
        |fourierCoeff (fun _ : Fin n → Bool => boolToReal (B.prog.acc ⟨0, by decide⟩)) S| = 0 := by
      intro S hS
      have hSk : S.card = k := (Finset.mem_filter.mp hS).2
      have hSne : S ≠ ∅ := by intro h0; rw [h0, Finset.card_empty] at hSk; omega
      unfold fourierCoeff
      rw [uniformExpect_mul_const, uniformExpect_fourierChar, ite_eq_right hSne, mul_zero, abs_zero]
    rw [Finset.sum_eq_zero hz]
    positivity
  · exact robp_width2_fourierL1Level_le B.prog k hk

/-- Unconditional Fourier `L₁` growth bound `L_{1, k} ≤ 2 ^ k` for every read-once clause. -/
theorem roClause_fourierL1Level_le {n : Nat} (c : ROClause n) (k : Nat) (hk : 1 ≤ k) :
    fourierL1Level (fun x => boolToReal (c.eval x)) k ≤ (2 : ℝ) ^ k := by
  have hfun : (fun x : Fin n → Bool => boolToReal (c.eval x)) =
      fun x => boolToReal ((roClauseToPermROBP c).eval x) := by
    funext x; rw [roClauseToPermROBP_eval]
  rw [hfun]
  exact permROBP_width_le_two_fourierL1Level_le (le_refl 2) (roClauseToPermROBP c) k hk

/-- **Unconditional Width-`≤ 2` Arbitrary-Order `ROBP` Polarizing-Walk PRG
(`permROBP_width2_unconditional_prg`):**
Turns our unconditional width-`≤ 2` `CHRT` Fourier growth bound directly into an explicit
`CHHL '19` polarizing-walk PRG (`chhlPRG n 1 2 invEps`) with `O(log²(n / ε))` seed length. -/
theorem permROBP_width2_unconditional_prg {n W invEps : Nat}
    (hn : 1 ≤ n) (hW : W ≤ 2) (heps : 1 ≤ invEps) (B : PermROBP W n) :
    |distExpectR (unifDist (Fin (chhlSeedLen n 1 2 invEps) → Bool))
          (fun seed => boolToReal (B.eval (chhlPRG n 1 2 invEps seed))) -
        uniformExpect (fun x => boolToReal (B.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) ∧
      chhlSeedLen n 1 2 invEps ≤
        2 * 256 * 2 ^ 2 * (Nat.clog 2 (4 * n * invEps + 2) + 2) *
          (Nat.clog 2 (8 * chhlSteps n 2 invEps * n * 1 * invEps + 512 * n * 2 ^ 2 + 2) + 8) := by
  refine chhl19_polarizing_walk_prg_theorem hn (le_refl 1) (by decide : 1 ≤ 2) heps
    (f := fun x => boolToReal (B.eval x))
    (fun z => abs_boolToReal_le_one (B.eval z)) (fun ρ k hk => ?_)
  have hfun : restrictFn (fun x => boolToReal (B.eval x)) ρ =
      fun y => boolToReal ((permROBPRestrict B ρ).eval y) := by
    funext y; unfold restrictFn; rw [permROBPRestrict_eval]
  rw [hfun]
  simpa using permROBP_width_le_two_fourierL1Level_le hW (permROBPRestrict B ρ) k hk

end WidthTwoUnconditionalCHRT

/-! ## Section 3: General-Width `CHRT '18`, `FK '18` `O(log³ n)` PRG, & Regime Comparison -/

section GeneralWidthCHRTAndFK18

/-- Base parameter `(C_chrt * (clog₂(n + 2) + 2)) ^ W` for `CHRT '18` Fourier growth. -/
def chrtStepBase (C_chrt W n : Nat) : Nat :=
  (C_chrt * (Nat.clog 2 (n + 2) + 2)) ^ W

/-- Explicit `CHRT '18` Width-`W` Unordered `ROBP` Fourier Growth Specification
(`doi:10.4230/LIPIcs.CCC.2018.1`): asserts constant `C_chrt ≥ 1` such that every `PermROBP W n`
satisfies `L_{1, k}(B) ≤ ((C_chrt · (clog₂(n + 2) + 2))^W)^k` for all `k ≥ 1`. -/
def CHRT18WidthGrowthSpec (C_chrt W : Nat) : Prop :=
  1 ≤ C_chrt ∧ ∀ (n : Nat) (B : PermROBP W n) (k : Nat), 1 ≤ k →
    fourierL1Level (fun x => boolToReal (B.eval x)) k ≤ (chrtStepBase C_chrt W n : ℝ) ^ k

/-- **Unconditional Discharge of `CHRT18WidthGrowthSpec 1 W` for `W ≤ 2`:**
The width-`≤ 2` branch of `CHRT '18` holds unconditionally with constant `C_chrt = 1`. -/
theorem chrt18_width_le_two_unconditional {W : Nat} (hW : W ≤ 2) :
    CHRT18WidthGrowthSpec 1 W := by
  refine ⟨le_refl 1, fun n B k hk => ?_⟩
  rcases (by omega : W = 0 ∨ 1 ≤ W) with rfl | hW1
  · exact Fin.elim0 B.prog.start
  · have h1 := permROBP_width_le_two_fourierL1Level_le hW B k hk
    refine h1.trans ?_
    have hbase_nat : 2 ≤ chrtStepBase 1 W n := by
      have hclog : 2 ≤ 1 * (Nat.clog 2 (n + 2) + 2) := by omega
      have hpow : 2 ≤ (1 * (Nat.clog 2 (n + 2) + 2)) ^ W :=
        hclog.trans (Nat.le_self_pow (by omega : W ≠ 0) _)
      simpa [chrtStepBase] using hpow
    have hbase : (2 : ℝ) ≤ (chrtStepBase 1 W n : ℝ) := by exact_mod_cast hbase_nat
    exact pow_le_pow_left₀ (by norm_num) hbase k

/-- **`CHRT '18` Unordered `ROBP` Fourier-Growth + Polarizing-Walk PRG (`chrt18_unordered_robp_prg`):**
Under `CHRT18WidthGrowthSpec C_chrt W`, `chhlPRG n 1 (chrtStepBase C_chrt W n) invEps` fools
every `PermROBP W n` to error `≤ 1 / invEps` with seed length `Õ((C_chrt · log n)^{2W} · polylog(n/ε))`. -/
theorem chrt18_unordered_robp_prg {C_chrt W n invEps : Nat}
    (hSpec : CHRT18WidthGrowthSpec C_chrt W) (hn : 1 ≤ n) (heps : 1 ≤ invEps)
    (B : PermROBP W n) :
    |distExpectR (unifDist (Fin (chhlSeedLen n 1 (chrtStepBase C_chrt W n) invEps) → Bool))
          (fun seed => boolToReal (B.eval (chhlPRG n 1 (chrtStepBase C_chrt W n) invEps seed))) -
        uniformExpect (fun x => boolToReal (B.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) ∧
      chhlSeedLen n 1 (chrtStepBase C_chrt W n) invEps ≤
        2 * 256 * (chrtStepBase C_chrt W n) ^ 2 *
          (Nat.clog 2 (4 * n * invEps + 2) + 2) *
          (Nat.clog 2 (8 * chhlSteps n (chrtStepBase C_chrt W n) invEps * n * 1 * invEps +
            512 * n * (chrtStepBase C_chrt W n) ^ 2 + 2) + 8) := by
  have ht : 1 ≤ chrtStepBase C_chrt W n := by
    have hbase : 1 ≤ C_chrt * (Nat.clog 2 (n + 2) + 2) :=
      Nat.mul_pos hSpec.1 (by omega)
    exact Nat.one_le_pow W _ hbase
  refine chhl19_polarizing_walk_prg_theorem hn (le_refl 1) ht heps
    (f := fun x => boolToReal (B.eval x))
    (fun z => abs_boolToReal_le_one (B.eval z)) (fun ρ k hk => ?_)
  have hfun : restrictFn (fun x => boolToReal (B.eval x)) ρ =
      fun y => boolToReal ((permROBPRestrict B ρ).eval y) := by
    funext y; unfold restrictFn; rw [permROBPRestrict_eval]
  rw [hfun]
  simpa using hSpec.2 n (permROBPRestrict B ρ) k hk

/-- Seed length `(clog₂(n + W * invEps + 2) + 4)^3` (`O(log³(n · W / ε))`) of the Forbes–Kelley
(`FOCS 2018`, `doi:10.1109/FOCS.2018.00093`) damped small-bias PRG for unordered `ROBP`s. -/
def fk18SeedLen (n W invEps : Nat) : Nat :=
  (Nat.clog 2 (n + W * invEps + 2) + 4) ^ 3

/-- Explicit Forbes–Kelley (`FOCS 2018`) Damped Small-Bias Unordered-`ROBP` PRG Specification:
asserts an explicit PRG of seed length `fk18SeedLen n W invEps` fooling every `PermROBP W n`
to error `≤ 1 / invEps` with `O(log³(n · W / ε))` seed independent of `W` in the exponent. -/
def FK18DampedPRGSpec (W invEps : Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n →
    ∃ prg : (Fin (fk18SeedLen n W invEps) → Bool) → Fin n → Bool,
      ∀ B : PermROBP W n,
        |distExpectR (unifDist (Fin (fk18SeedLen n W invEps) → Bool))
              (fun seed => boolToReal (B.eval (prg seed))) -
            uniformExpect (fun x => boolToReal (B.eval x))| ≤ (1 : ℝ) / (invEps : ℝ)

/-- **`FK '18` Unordered `ROBP` `O(log³ n)` PRG Theorem (`fk18_unordered_robp_prg_theorem`):**
Under `FK18DampedPRGSpec W invEps`, every `PermROBP W n` is `(1 / invEps)`-fooled using at most
`(clog₂(n + W * invEps + 2) + 4)^3` seed bits. -/
theorem fk18_unordered_robp_prg_theorem {W n invEps : Nat}
    (hSpec : FK18DampedPRGSpec W invEps) (hn : 1 ≤ n) :
    ∃ prg : (Fin (fk18SeedLen n W invEps) → Bool) → Fin n → Bool,
      fk18SeedLen n W invEps ≤ (Nat.clog 2 (n + W * invEps + 2) + 4) ^ 3 ∧
      ∀ B : PermROBP W n,
        |distExpectR (unifDist (Fin (fk18SeedLen n W invEps) → Bool))
              (fun seed => boolToReal (B.eval (prg seed))) -
            uniformExpect (fun x => boolToReal (B.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) := by
  obtain ⟨prg, hfool⟩ := hSpec n hn
  exact ⟨prg, le_rfl, hfool⟩

/-- **Seed-Regime Separation (`chrt18_vs_fk18_seed_regimes`):**
Contrasts the unconditional `CHHL+CHRT` `W = 2` seed `chhlSeedLen n 1 2 invEps` (`O(log²(n/ε))`),
the `CHRT` general-width seed `chhlSeedLen n 1 (chrtStepBase C W n) invEps` (`Õ((C log n)^{2W})`),
and the `FK '18` seed `fk18SeedLen n W invEps` (`O(log³(n W / ε))`). -/
theorem chrt18_vs_fk18_seed_regimes (n invEps : Nat) :
    chhlSeedLen n 1 2 invEps ≤
      2 * 256 * 4 * (Nat.clog 2 (4 * n * invEps + 2) + 2) *
        (Nat.clog 2 (8 * chhlSteps n 2 invEps * n * 1 * invEps + 512 * n * 4 + 2) + 8) ∧
    (∀ C W : Nat, 1 ≤ C → 1 ≤ W →
      (C * (Nat.clog 2 (n + 2) + 2)) ^ (2 * W) ≤
        chhlSeedLen n 1 (chrtStepBase C W n) invEps) ∧
    fk18SeedLen n 4 invEps ≤ (Nat.clog 2 (n + 4 * invEps + 2) + 4) ^ 3 := by
  refine ⟨?_, ?_, le_rfl⟩
  · unfold chhlSeedLen chhlStepD
    have hc1 : 8 * chhlSteps n 2 invEps * n * 1 * invEps + 512 * n * 2 ^ 2 + 2 =
        8 * chhlSteps n 2 invEps * n * 1 * invEps + 512 * n * 4 + 2 := by ring
    rw [hc1]
    unfold chhlSteps
    exact le_of_eq (by ring)
  · intro C W hC hW
    unfold chhlSeedLen chhlSteps chhlStepD chrtStepBase
    have hpow : (C * (Nat.clog 2 (n + 2) + 2)) ^ (2 * W) =
        ((C * (Nat.clog 2 (n + 2) + 2)) ^ W) ^ 2 := by rw [← pow_mul]; ring
    rw [hpow]
    set t := (C * (Nat.clog 2 (n + 2) + 2)) ^ W
    have hmul2 : t ^ 2 ≤ 256 * t ^ 2 * (Nat.clog 2 (4 * n * invEps + 2) + 2) := by
      have hk : 1 ≤ Nat.clog 2 (4 * n * invEps + 2) + 2 := by omega
      have h1 : t ^ 2 ≤ 256 * t ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
      exact h1.trans (Nat.le_mul_of_pos_right _ hk)
    exact le_trans hmul2 (Nat.le_mul_of_pos_right _ (by omega))

end GeneralWidthCHRTAndFK18

/-! ## Section 4: Concrete `decide` Witnesses -/

section ConcreteWitnesses

/-- Concrete 3-bit parity `ROBP 2 3` computing `x₀ ⊕ x₁ ⊕ x₂`. -/
def width2Xor3ROBP : ROBP 2 3 where
  start := ⟨0, by decide⟩
  step := fun _ s b => if b then ⟨1 - s.1, by omega⟩ else s
  acc := fun s => decide (s.1 = 1)

/-- Concrete `decide` witnesses for `width2Xor3ROBP`, `roClauseToPermROBP`, and `fk18SeedLen`. -/
theorem chrt18_fk18_concrete_decide_witness :
    (robpEval width2Xor3ROBP (fun i => decide (i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2)) = true) ∧
    (robpEval width2Xor3ROBP (fun i => decide (i.1 = 0 ∨ i.1 = 1)) = false) ∧
    (chrtStepBase 1 2 6 = 25 ∧ fk18SeedLen 6 4 4 = 9 ^ 3) := by
  decide

end ConcreteWitnesses

end PNP.UnorderedROBPFourierGrowthCore

