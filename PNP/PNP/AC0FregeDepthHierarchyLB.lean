/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.AC0FregeMultiSwitchingCore
import PNP.ModularFregeHierarchy

/-!
# Strict Infinite Depth-by-Depth Hierarchy Inside `AC⁰`-Frege

Establishes the unconditional strict infinite depth-by-depth `p`-simulation hierarchy inside
constant-depth `AC⁰`-Frege (Krajíček 1994; Impagliazzo–Krajíček 2002;
Pitassi–Rossman–Servedio–Tan *STOC* 2016 / *SIAM J. Comput.*; Håstad *JACM* 2020): for every depth
`d : Nat`, depth-`sepTargetDepth d` (`4 * 5 ^ (d + 2) + 1`) `AC⁰`-Frege strictly `p`-dominates
depth-`d` `AC⁰`-Frege (`StrictPSimulates (ac0PKFregeSystem (sepTargetDepth d)) (ac0PKFregeSystem d)`),
iterating to a strictly increasing infinite chain `∀ i, AC⁰_{d_i}-Frege ⊊_p AC⁰_{d_{i+1}}-Frege`.

Prior-art attribution:
- `cslib-frontier` (`Boolean/Hastad.lean` for circuit switching, `Logics/Propositional/Frege.lean`).
- `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`).

## Main Results

1. **Scale Inversion & Exponential-vs-Polynomial Dominance (`Section 1`):**
   - `phpScaleB_phpScaleBudget`: for every `d` and `B ≥ 4`,
     `phpScaleB d (phpScaleBudget d B) = B`.
   - `sep_exp_beats_poly`: pure `Nat` exponent comparison showing that for `B = 2 ^ (A + 10)`,
     `(B - 1) ^ 2` strictly exceeds any linear-times-`log₂(budget)` polynomial exponent.
2. **Depth-by-Depth Separation on `depthSepCNF` and Unpadded `phpCNF` (`Section 2`):**
   - `ac0Frege_depthSepCNF_superpoly_lb`: for every `d, k, C`, there exists `N` such that
     `depthSepCNF d N` has a depth-`sepTargetDepth d` refutation of size `≤ 2 ^ 66 * (N + 2)` while
     every depth-`d` refutation exceeds `C * (ubSize + cnfSize + vars + 2) ^ k`.
   - `ac0Frege_not_p_simulates_higher_depth` & `ac0Frege_php_not_p_simulates_higher_depth`:
     unconditional non-simulation witnessed both by `depthSepCNF d N` and directly by unpadded
     `phpCNF m`.
   - `ac0Frege_strict_depth_separation`: `StrictPSimulates (ac0PKFregeSystem (sepTargetDepth d))
     (ac0PKFregeSystem d)`.
3. **Strict Infinite Depth Chain (`Section 3`):**
   - `depthChain : Nat → Nat` (`depthChain 0 = 0`, `depthChain (i + 1) = sepTargetDepth (depthChain i)`),
     `ac0Frege_infinite_strict_depth_chain`, `ac0Frege_strictly_increasing_hierarchy`, and
     `no_fixed_depth_simulates_ac0Frege`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AC0FregeDepthHierarchyLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.ModularFregeHierarchy
open PNP.SipserDepthTautologies
open PNP.SipserDepthPHPUpperBound
open PNP.AC0FregeMultiSwitchingCore

/-! ## Section 1: Scale Inversion & Exponential-vs-Polynomial Dominance -/

private theorem phpScaleBudget_strictMono (d : Nat) {B₁ B₂ : Nat}
    (h1 : 4 ≤ B₁) (hlt : B₁ < B₂) :
    phpScaleBudget d B₁ < phpScaleBudget d B₂ := by
  dsimp only [phpScaleBudget]
  have hE1 : 1 ≤ 2 * sepExp d := by
    dsimp only [sepExp]
    have := Nat.one_le_pow (d + 2) 5 (by omega)
    omega
  have hbase : 4 * B₁ ^ (2 * sepExp d) < 4 * B₂ ^ (2 * sepExp d) := by
    have hp : B₁ ^ (2 * sepExp d) < B₂ ^ (2 * sepExp d) :=
      Nat.pow_lt_pow_left hlt (by omega)
    omega
  have hexp : 6 * sepExp d * B₁ + 16 < 6 * sepExp d * B₂ + 16 := by
    have hEpos : 1 ≤ 6 * sepExp d := by omega
    have := Nat.mul_lt_mul_of_pos_left hlt hEpos
    omega
  have hstep1 : (4 * B₁ ^ (2 * sepExp d)) ^ (6 * sepExp d * B₁ + 16) ≤
      (4 * B₁ ^ (2 * sepExp d)) ^ (6 * sepExp d * B₂ + 16) :=
    Nat.pow_le_pow_right (by have := Nat.one_le_pow (2 * sepExp d) B₁ (by omega); omega)
      (Nat.le_of_lt hexp)
  have hstep2 : (4 * B₁ ^ (2 * sepExp d)) ^ (6 * sepExp d * B₂ + 16) <
      (4 * B₂ ^ (2 * sepExp d)) ^ (6 * sepExp d * B₂ + 16) :=
    Nat.pow_lt_pow_left hbase (by omega)
  exact Nat.lt_of_le_of_lt hstep1 hstep2

/-- Exact right-inverse identity `phpScaleB d (phpScaleBudget d B) = B` for every `B ≥ 4`. -/
theorem phpScaleB_phpScaleBudget (d B : Nat) (hB : 4 ≤ B) :
    phpScaleB d (phpScaleBudget d B) = B := by
  obtain ⟨hsp, hmax⟩ := phpScaleB_spec d (phpScaleBudget d B)
  have hge : B ≤ phpScaleB d (phpScaleBudget d B) := hmax B hB (Nat.le_refl _)
  rcases hsp with hz | ⟨_, hbud⟩
  · omega
  · by_contra hne
    have hlt : B < phpScaleB d (phpScaleBudget d B) := by omega
    have hstr := phpScaleBudget_strictMono d hB hlt
    omega

private theorem sq_le_two_pow_of_ge_four_loc : ∀ r : Nat, 4 ≤ r → r ^ 2 ≤ 2 ^ r
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | r + 5, _ => by
      have ih := sq_le_two_pow_of_ge_four_loc (r + 4) (by omega)
      have hsq1 : (r + 5) ^ 2 = (r + 4) ^ 2 + 2 * (r + 4) + 1 := by
        have heq : r + 5 = (r + 4) + 1 := by omega
        rw [heq, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hsq2 : 2 * (r + 4) + 1 ≤ (r + 4) ^ 2 := by
        rw [Nat.pow_two]
        have hmul : 4 * (r + 4) ≤ (r + 4) * (r + 4) := Nat.mul_le_mul_right (r + 4) (by omega)
        omega
      rw [Nat.pow_succ 2 (r + 4)]
      omega

private theorem lt_two_pow_self_loc : ∀ x : Nat, x < 2 ^ x
  | 0 => by decide
  | x + 1 => by
      have ih := lt_two_pow_self_loc x
      rw [Nat.pow_succ]
      omega

private theorem budget_bound_at_pow2 (d t : Nat) :
    phpScaleBudget d (2 ^ t) + 2 ≤ 2 ^ ((2 * sepExp d * t + 2) * (6 * sepExp d * 2 ^ t + 16) + 1) := by
  let E := sepExp d
  let B := 2 ^ t
  have hbase : 4 * B ^ (2 * E) = 2 ^ (2 * E * t + 2) := by
    dsimp only [B]
    rw [← Nat.pow_mul, show 4 = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.add_comm 2 (t * (2 * E)),
      Nat.mul_comm t (2 * E)]
  have hbud : phpScaleBudget d B = 2 ^ ((2 * E * t + 2) * (6 * E * B + 16)) := by
    dsimp only [phpScaleBudget]
    rw [hbase, ← Nat.pow_mul]
  have hpos : 2 ≤ 2 ^ ((2 * E * t + 2) * (6 * E * B + 16)) := by
    have hE1 : 1 ≤ 2 * E * t + 2 := by omega
    have hB1 : 1 ≤ 6 * E * B + 16 := by omega
    have hexp : 1 ≤ (2 * E * t + 2) * (6 * E * B + 16) := Nat.mul_pos hE1 hB1
    have h2 : 2 ^ 1 ≤ 2 ^ ((2 * E * t + 2) * (6 * E * B + 16)) :=
      Nat.pow_le_pow_right (by omega) hexp
    rwa [Nat.pow_one] at h2
  dsimp only [E, B] at hbud hpos
  rw [hbud, Nat.pow_succ]
  omega

private theorem rhs_exponent_dominance (d k C A : Nat)
    (hA : A = (8 * C + 1) + 67 * k + (k + 1) * ((2 * sepExp d + 2) * (6 * sepExp d + 16) + 1) + 1) :
    let t := A + 10
    let E := sepExp d
    (8 * C + 1) + 67 * k + (k + 1) * ((2 * E * t + 2) * (6 * E * 2 ^ t + 16) + 1) <
      (2 ^ t - 1) ^ 2 := by
  intro t E
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
  have ht_pos : 1 ≤ t := by omega
  have h16 : (2 * E * t + 2) * (6 * E * 2 ^ t + 16) + 1 ≤
      ((2 * E + 2) * (6 * E + 16) + 1) * (t * 2 ^ t) := by
    have hf1 : 2 * E * t + 2 ≤ (2 * E + 2) * t := by
      rw [Nat.add_mul]
      omega
    have hf2 : 6 * E * 2 ^ t + 16 ≤ (6 * E + 16) * 2 ^ t := by
      rw [Nat.add_mul]
      omega
    have hmul := Nat.mul_le_mul hf1 hf2
    have hrearr : (2 * E + 2) * t * ((6 * E + 16) * 2 ^ t) =
        ((2 * E + 2) * (6 * E + 16)) * (t * 2 ^ t) := by ac_rfl
    have ht2 : 1 ≤ t * 2 ^ t := Nat.mul_pos ht_pos h2t_pos
    rw [Nat.add_mul ((2 * E + 2) * (6 * E + 16)) 1 (t * 2 ^ t), Nat.one_mul]
    omega
  have hconst : (8 * C + 1) + 67 * k ≤ ((8 * C + 1) + 67 * k) * (t * 2 ^ t) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos ht_pos h2t_pos)
  have hk1 : (k + 1) * ((2 * E * t + 2) * (6 * E * 2 ^ t + 16) + 1) ≤
      (k + 1) * (((2 * E + 2) * (6 * E + 16) + 1) * (t * 2 ^ t)) :=
    Nat.mul_le_mul_left _ h16
  have hrhs_le : (8 * C + 1) + 67 * k + (k + 1) * ((2 * E * t + 2) * (6 * E * 2 ^ t + 16) + 1) <
      A * (t * 2 ^ t) := by
    have hrearr2 : (k + 1) * (((2 * E + 2) * (6 * E + 16) + 1) * (t * 2 ^ t)) =
        (k + 1) * ((2 * E + 2) * (6 * E + 16) + 1) * (t * 2 ^ t) := (Nat.mul_assoc _ _ _).symm
    rw [hrearr2] at hk1
    have hpos_t2t : 0 < t * 2 ^ t := Nat.mul_pos ht_pos h2t_pos
    rw [hA, show (8 * C + 1) + 67 * k + (k + 1) * ((2 * sepExp d + 2) * (6 * sepExp d + 16) + 1) + 1 =
      ((8 * C + 1) + 67 * k + (k + 1) * ((2 * E + 2) * (6 * E + 16) + 1)) + 1 by rfl,
      Nat.add_mul _ 1 (t * 2 ^ t),
      Nat.add_mul ((8 * C + 1) + 67 * k) ((k + 1) * ((2 * E + 2) * (6 * E + 16) + 1)) (t * 2 ^ t),
      Nat.one_mul]
    omega
  have hAt : A * t < 2 ^ (t - 2) := by
    have hsq : A * t < (t - 2) ^ 2 := by
      have heq : t = A + 10 := rfl
      have htm2 : t - 2 = A + 8 := by omega
      rw [heq, htm2, Nat.pow_two, Nat.add_mul A 8 (A + 8), Nat.mul_add A A 8,
        Nat.mul_add 8 A 8, Nat.mul_add A A 10]
      omega
    exact Nat.lt_of_lt_of_le hsq (sq_le_two_pow_of_ge_four_loc (t - 2) (by omega))
  have hlhs_ge : 2 ^ (t - 2) * 2 ^ t ≤ (2 ^ t - 1) ^ 2 := by
    have hsub1 : 2 ^ (t - 1) ≤ 2 ^ t - 1 := by
      have hsplit : 2 ^ t = 2 * 2 ^ (t - 1) := by
        have ht_eq : t = (t - 1) + 1 := by omega
        calc 2 ^ t = 2 ^ ((t - 1) + 1) := by conv_lhs => rw [ht_eq]
          _ = 2 ^ (t - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (t - 1) := Nat.mul_comm _ _
      have hp1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hsq := Nat.pow_le_pow_left hsub1 2
    have hpow_eq : (2 ^ (t - 1)) ^ 2 = 2 ^ (t - 2) * 2 ^ t := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1; omega
    rwa [hpow_eq] at hsq
  have hmul_lt : A * (t * 2 ^ t) < 2 ^ (t - 2) * 2 ^ t := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hAt h2t_pos
  exact Nat.lt_of_lt_of_le (Nat.lt_trans hrhs_le hmul_lt) hlhs_ge

/-! ## Section 2: Unconditional Depth-by-Depth Separations on `depthSepCNF` and `phpCNF` -/

private theorem depthSepCNF_superpoly_lb_at (d k C A t B N : Nat) (hd1 : 1 ≤ d)
    (hA : A = (8 * C + 1) + 67 * k + (k + 1) * ((2 * sepExp d + 2) * (6 * sepExp d + 16) + 1) + 1)
    (ht : t = A + 10) (hB : B = 2 ^ t) (hN : N = phpScaleBudget d B) :
    (depthSepCNF d N).Unsatisfiable ∧
    ∃ πub : (ac0PKFregeSystem (sepTargetDepth d)).Proof (depthSepCNF d N),
      (ac0PKFregeSystem (sepTargetDepth d)).size πub ≤ 2 ^ 66 * (N + 2) ∧
      ∀ πlb : (ac0PKFregeSystem d).Proof (depthSepCNF d N),
        C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
          cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k <
          (ac0PKFregeSystem d).size πlb := by
  let E := sepExp d
  have hB4 : 4 ≤ B := by
    have h2 : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hB]; omega
  have hB8 : 8 ≤ B := by
    have h3 : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hB]; omega
  have hBinv : phpScaleB d N = B := by rw [hN]; exact phpScaleB_phpScaleBudget d B hB4
  have hm_eq : phpScaleM d N = B ^ (2 * E) - 1 := by
    dsimp only [phpScaleM]
    rw [hBinv]
    exact ite_eq_left_iff.mpr fun hn => absurd hB4 hn
  let m₀ := (B - 1) ^ 2
  have hm₀_ge4 : 4 ≤ m₀ := by
    dsimp only [m₀]
    rw [Nat.pow_two]
    have h1 : 7 ≤ B - 1 := by omega
    have h2 := Nat.mul_le_mul h1 h1
    omega
  have hpow_m : m₀ ^ (5 ^ (d + 2)) ≤ phpScaleM d N := by
    rw [hm_eq]
    have hEeq : 5 ^ (d + 2) = E := rfl
    rw [hEeq]
    have hm₀_pow : m₀ ^ E = (B - 1) ^ (2 * E) := by
      dsimp only [m₀]; rw [← Nat.pow_mul]
    have hlt_pow : (B - 1) ^ (2 * E) < B ^ (2 * E) := by
      have hE1 : 1 ≤ 2 * E := by
        dsimp only [E, sepExp]
        have := Nat.one_le_pow (d + 2) 5 (by omega)
        omega
      exact Nat.pow_lt_pow_left (by omega : B - 1 < B) (by omega)
    rw [hm₀_pow]
    omega
  obtain ⟨πub, hπub⟩ := ac0Frege_depthSepCNF_pk_ub d N
  refine ⟨depthSepCNF_unsat d N, πub, hπub, fun πlb => ?_⟩
  have hlb := ac0Frege_depthSepCNF_pullback_lb hd1 hm₀_ge4 hpow_m πlb
  have hsz := depthSepCNF_size_poly d N
  have hpad_le : 2 * phpScaleM d N + 8 ≤ 8 * (N + 2) := by
    have hmle : phpScaleM d N ≤ (phpScaleM d N + 1) * phpScaleM d N := by
      cases h0 : phpScaleM d N with
      | zero => omega
      | succ u => exact Nat.le_mul_of_pos_left _ (by omega)
    have hle1 : (phpScaleM d N + 1) * phpScaleM d N ≤ 2 * N + 2 :=
      Nat.le_trans (Nat.le_add_right _ N) hsz.2
    have hmle' : phpScaleM d N ≤ 2 * N + 2 := Nat.le_trans hmle hle1
    omega
  have hbase_le : (ac0PKFregeSystem (sepTargetDepth d)).size πub +
      cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2 ≤ 2 ^ 67 * (N + 2) := by
    have h266 : (ac0PKFregeSystem (sepTargetDepth d)).size πub ≤ 2 ^ 66 * (N + 2) := hπub
    have h1_66 : N + 2 ≤ 2 ^ 66 * (N + 2) :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow 66 2 (by omega))
    have h267 : 2 ^ 67 * (N + 2) = 2 * (2 ^ 66 * (N + 2)) := by
      rw [show (67 : Nat) = 66 + 1 by rfl, Nat.pow_succ, Nat.mul_comm (2 ^ 66) 2, Nat.mul_assoc]
    omega
  have hbud_le : N + 2 ≤ 2 ^ ((2 * E * t + 2) * (6 * E * B + 16) + 1) := by
    rw [hN, hB]
    exact budget_bound_at_pow2 d t
  have hC_lt : 8 * C + 1 < 2 ^ (8 * C + 1) := lt_two_pow_self_loc _
  have hmul_ub : C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
      cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k * (2 * phpScaleM d N + 8) <
      2 ^ ((8 * C + 1) + (67 * k + (k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1))) := by
    have hp1 : ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
        cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k ≤
        (2 ^ 67 * (N + 2)) ^ k := Nat.pow_le_pow_left hbase_le k
    have hp2 : C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
        cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k * (2 * phpScaleM d N + 8) ≤
        (8 * C + 1) * (2 ^ (67 * k) * (N + 2) ^ (k + 1)) := by
      have hmul0 := Nat.mul_le_mul (Nat.mul_le_mul_left C hp1) hpad_le
      have hrearr : C * (2 ^ 67 * (N + 2)) ^ k * (8 * (N + 2)) =
          (8 * C) * (2 ^ (67 * k) * (N + 2) ^ (k + 1)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_succ (N + 2) k]
        ac_rfl
      have h4C : 8 * C ≤ 8 * C + 1 := by omega
      exact Nat.le_trans hmul0 (hrearr ▸ Nat.mul_le_mul_right _ h4C)
    have hp3 : 2 ^ (67 * k) * (N + 2) ^ (k + 1) ≤
        2 ^ (67 * k) * 2 ^ ((k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1)) := by
      refine Nat.mul_le_mul_left _ ?_
      have := Nat.pow_le_pow_left hbud_le (k + 1)
      rwa [← Nat.pow_mul, Nat.mul_comm _ (k + 1)] at this
    have hp4 := Nat.mul_lt_mul_of_pos_right hC_lt
      (Nat.mul_pos (Nat.one_le_pow (67 * k) 2 (by omega))
        (Nat.one_le_pow ((k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1)) 2 (by omega)))
    have hcomb := Nat.lt_of_le_of_lt (Nat.le_trans hp2 (Nat.mul_le_mul_left _ hp3)) hp4
    rw [← Nat.pow_add, ← Nat.pow_add] at hcomb
    exact hcomb
  have hexp_lt :
      (8 * C + 1) + (67 * k + (k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1)) < m₀ := by
    have hdom := rhs_exponent_dominance d k C A hA
    dsimp only at hdom
    rw [← ht, ← hB] at hdom
    rw [← Nat.add_assoc (8 * C + 1)]
    exact hdom
  have hpow_lt : 2 ^ ((8 * C + 1) + (67 * k + (k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1))) <
      2 ^ m₀ := Nat.pow_lt_pow_right (by omega) hexp_lt
  have hfin : C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
      cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k * (2 * phpScaleM d N + 8) <
      (ac0PKFregeSystem d).size πlb * (2 * phpScaleM d N + 8) :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hmul_ub hpow_lt) hlb
  have hpad_pos : 0 < 2 * phpScaleM d N + 8 := by omega
  by_contra hge
  have hge' : (ac0PKFregeSystem d).size πlb ≤
      C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
        cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k := by omega
  have := Nat.mul_le_mul_right (2 * phpScaleM d N + 8) hge'
  omega

/-- **Witnessed Depth Separation Lower Bound on `depthSepCNF d N`
(`ac0Frege_depthSepCNF_superpoly_lb`):**
For every depth `d : Nat` and polynomial parameters `(k, C)`, there exists an explicit input size `N`
such that `depthSepCNF d N` is genuinely unsatisfiable, has a linear-size refutation `πub` at depth
`sepTargetDepth d` (`πub.symbolSize ≤ 2 ^ 66 * (N + 2)`), while every depth-`d` `AC⁰`-Frege
refutation `πlb` satisfies
`C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub + cnfSize (depthSepCNF d N) +`
`depthSepVarCount d N + 2) ^ k < πlb.symbolSize`. -/
theorem ac0Frege_depthSepCNF_superpoly_lb (d k C : Nat) :
    ∃ N : Nat,
      (depthSepCNF d N).Unsatisfiable ∧
      ∃ πub : (ac0PKFregeSystem (sepTargetDepth d)).Proof (depthSepCNF d N),
        (ac0PKFregeSystem (sepTargetDepth d)).size πub ≤ 2 ^ 66 * (N + 2) ∧
        ∀ πlb : (ac0PKFregeSystem d).Proof (depthSepCNF d N),
          C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
            cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k <
            (ac0PKFregeSystem d).size πlb := by
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨πub, hπub⟩ := ac0Frege_depthSepCNF_pk_ub 0 0
    refine ⟨0, depthSepCNF_unsat 0 0, πub, hπub, fun πlb => ?_⟩
    exact False.elim (ac0Frege_depth_zero_empty (depthSepCNF 0 0) πlb)
  · let A := (8 * C + 1) + 67 * k + (k + 1) * ((2 * sepExp d + 2) * (6 * sepExp d + 16) + 1) + 1
    let t := A + 10
    let B := 2 ^ t
    let N := phpScaleBudget d B
    exact ⟨N, depthSepCNF_superpoly_lb_at d k C A t B N (by omega) rfl rfl rfl rfl⟩

/-- **Unconditional Non-Simulation `AC⁰_d ⊉_p AC⁰_{d'}` (`ac0Frege_not_p_simulates_higher_depth`):**
for every depth `d : Nat`, depth-`d` `AC⁰`-Frege does NOT `p`-simulate depth-`sepTargetDepth d`
`AC⁰`-Frege, witnessed by `depthSepCNF d N`. -/
theorem ac0Frege_not_p_simulates_higher_depth (d : Nat) :
    ¬ PSimulates (ac0PKFregeSystem d) (ac0PKFregeSystem (sepTargetDepth d)) := by
  intro ⟨C, k, hsim⟩
  obtain ⟨N, _, πub, _, hlb⟩ := ac0Frege_depthSepCNF_superpoly_lb d k C
  obtain ⟨πlb, hle⟩ := hsim πub
  exact Nat.not_lt_of_ge hle (hlb πlb)

/-- **Unpadded `PHP(m + 1, m)` Non-Simulation Witness (`ac0Frege_php_not_p_simulates_higher_depth`):**
for every `d, k, C`, unpadded `phpCNF m` directly witnesses the superpolynomial gap between depth
`sepTargetDepth d` (`ac0Frege_php_depth_subexp_ub`) and depth `d` (`ac0_frege_php_exp_lower_bound_of_pow`)
without any variable padding. -/
theorem ac0Frege_php_not_p_simulates_higher_depth (d k C : Nat) :
    ∃ m : Nat, ∃ πub : (ac0PKFregeSystem (sepTargetDepth d)).Proof (phpCNF m),
      ∀ πlb : (ac0PKFregeSystem d).Proof (phpCNF m),
        C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
          cnfSize (phpCNF m) + (m + 1) * m + 2) ^ k <
          (ac0PKFregeSystem d).size πlb := by
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨πub, _⟩ := ac0Frege_php_depth_subexp_ub (2 * sepExp 0) 2 1
      (by dsimp only [sepExp]; omega) (by omega) (by dsimp only [sepExp]; decide)
    have hdep : 2 * (2 * sepExp 0) + 1 = sepTargetDepth 0 := by
      dsimp only [sepTargetDepth]; omega
    let πub' : (ac0PKFregeSystem (sepTargetDepth 0)).Proof (phpCNF 1) :=
      { steps := πub.steps
        valid := πub.valid
        nonempty := πub.nonempty
        last_eq := πub.last_eq
        depth_le := hdep ▸ πub.depth_le
        no_xor := πub.no_xor }
    refine ⟨1, πub', fun πlb => ?_⟩
    exact False.elim (ac0Frege_depth_zero_empty (phpCNF 1) πlb)
  · let E := sepExp d
    let A := (8 * C + 1) + 67 * k + (k + 1) * ((2 * E + 2) * (6 * E + 16) + 1) + 1
    let t := A + 10
    let B := 2 ^ t
    let m := B ^ (2 * E) - 1
    have hB2 : 2 ≤ B := by
      have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hE1 : 1 ≤ E := Nat.pow_pos (show 0 < 5 by omega)
    have hpow_pos : 1 ≤ B ^ (2 * E) := Nat.one_le_pow _ _ (by omega)
    obtain ⟨π₀, hπ₀⟩ := ac0Frege_php_depth_subexp_ub (2 * E) B m (by omega) hB2 (by omega)
    have hdep : 2 * (2 * E) + 1 = sepTargetDepth d := by
      dsimp only [E, sepTargetDepth]; omega
    let πub : (ac0PKFregeSystem (sepTargetDepth d)).Proof (phpCNF m) :=
      { steps := π₀.steps
        valid := π₀.valid
        nonempty := π₀.nonempty
        last_eq := π₀.last_eq
        depth_le := hdep ▸ π₀.depth_le
        no_xor := π₀.no_xor }
    refine ⟨m, πub, fun πlb => ?_⟩
    let m₀ := (B - 1) ^ 2
    have hm₀_ge4 : 4 ≤ m₀ := by
      have hB8 : 8 ≤ B := by
        have : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      dsimp only [m₀]; rw [Nat.pow_two]
      have h1 : 7 ≤ B - 1 := by omega
      have := Nat.mul_le_mul h1 h1
      omega
    have hpow_m : m₀ ^ (5 ^ (d + 2)) ≤ m := by
      have hEeq : 5 ^ (d + 2) = E := rfl
      rw [hEeq]
      have hm₀_pow : m₀ ^ E = (B - 1) ^ (2 * E) := by dsimp only [m₀]; rw [← Nat.pow_mul]
      have hlt_pow : (B - 1) ^ (2 * E) < B ^ (2 * E) :=
        Nat.pow_lt_pow_left (by omega : B - 1 < B) (by omega)
      rw [hm₀_pow]; dsimp only [m]; omega
    have hlb := ac0_frege_php_exp_lower_bound_of_pow d m m₀ hm₀_ge4 hpow_m πlb
    have hbud_pos : 1 ≤ phpScaleBudget d B := by
      dsimp only [phpScaleBudget]
      exact Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hpow_pos)
    have hcsz : cnfSize (phpCNF m) ≤ 32 * phpScaleBudget d B := by
      have h0 := cnfSize_phpCNF_le m
      have h1 : m + 2 ≤ 2 * B ^ (2 * E) := by dsimp only [m]; omega
      have h2 : 4 * (m + 2) ^ 3 ≤ 32 * (B ^ (2 * E)) ^ 3 := by
        have := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 3)
        rw [Nat.mul_pow, ← Nat.mul_assoc 4, show 4 * 2 ^ 3 = 32 from rfl] at this
        exact this
      have h32b : (B ^ (2 * E)) ^ 3 ≤ phpScaleBudget d B := by
        dsimp only [phpScaleBudget, E]
        calc (B ^ (2 * sepExp d)) ^ 3 ≤ (4 * B ^ (2 * sepExp d)) ^ 3 :=
              Nat.pow_le_pow_left (by omega) 3
          _ ≤ (4 * B ^ (2 * sepExp d)) ^ (6 * sepExp d * B + 16) :=
              Nat.pow_le_pow_right (by have := Nat.one_le_pow (2 * sepExp d) B (by omega); omega)
                (by omega)
      have := Nat.mul_le_mul_left 32 h32b
      omega
    have hvar : (m + 1) * m ≤ phpScaleBudget d B := by
      have hm1 : m + 1 = B ^ (2 * E) := by dsimp only [m]; omega
      have hmv : (m + 1) * m ≤ (B ^ (2 * E)) ^ 2 := by
        rw [hm1, Nat.pow_two]; exact Nat.mul_le_mul_left _ (by dsimp only [m]; omega)
      have hle : (B ^ (2 * E)) ^ 2 ≤ phpScaleBudget d B := by
        dsimp only [phpScaleBudget, E]
        calc (B ^ (2 * sepExp d)) ^ 2 ≤ (4 * B ^ (2 * sepExp d)) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
          _ ≤ (4 * B ^ (2 * sepExp d)) ^ (6 * sepExp d * B + 16) :=
              Nat.pow_le_pow_right (by have := Nat.one_le_pow (2 * sepExp d) B (by omega); omega)
                (by omega)
      exact Nat.le_trans hmv hle
    have hπ₀' : (ac0PKFregeSystem (sepTargetDepth d)).size πub ≤ phpScaleBudget d B := by
      change π₀.symbolSize ≤ phpScaleBudget d B
      dsimp only [phpScaleBudget, E]
      rw [show 6 * sepExp d = 3 * (2 * sepExp d) by omega]
      exact hπ₀
    have hsum_le : (ac0PKFregeSystem (sepTargetDepth d)).size πub + cnfSize (phpCNF m) +
        (m + 1) * m + 2 ≤ 2 ^ 67 * (phpScaleBudget d B + 2) := by
      have h34 : 34 ≤ 2 ^ 67 := by decide
      have hmul := Nat.mul_le_mul_right (phpScaleBudget d B + 2) h34
      omega
    have hbud_le : phpScaleBudget d B + 2 ≤ 2 ^ ((2 * E * t + 2) * (6 * E * B + 16) + 1) :=
      budget_bound_at_pow2 d t
    have hC_lt : 8 * C + 1 < 2 ^ (8 * C + 1) := lt_two_pow_self_loc _
    have hp1 : ((ac0PKFregeSystem (sepTargetDepth d)).size πub + cnfSize (phpCNF m) +
        (m + 1) * m + 2) ^ k ≤ (2 ^ 67 * (phpScaleBudget d B + 2)) ^ k :=
      Nat.pow_le_pow_left hsum_le k
    have hp2 : C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub + cnfSize (phpCNF m) +
        (m + 1) * m + 2) ^ k ≤ (8 * C + 1) * (2 ^ (67 * k) * (phpScaleBudget d B + 2) ^ (k + 1)) := by
      have hposb : 1 ≤ phpScaleBudget d B + 2 := by omega
      have hle_exp : (phpScaleBudget d B + 2) ^ k ≤ (phpScaleBudget d B + 2) ^ (k + 1) :=
        Nat.pow_le_pow_right hposb (Nat.le_succ k)
      have hrearr : C * (2 ^ 67 * (phpScaleBudget d B + 2)) ^ k =
          C * (2 ^ (67 * k) * (phpScaleBudget d B + 2) ^ k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      have h1 := Nat.mul_le_mul_left C hp1
      rw [hrearr] at h1
      have h2 : C * (2 ^ (67 * k) * (phpScaleBudget d B + 2) ^ k) ≤
          (8 * C + 1) * (2 ^ (67 * k) * (phpScaleBudget d B + 2) ^ (k + 1)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hle_exp)
      exact Nat.le_trans h1 h2
    have hp3 : 2 ^ (67 * k) * (phpScaleBudget d B + 2) ^ (k + 1) ≤
        2 ^ (67 * k) * 2 ^ ((k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1)) := by
      refine Nat.mul_le_mul_left _ ?_
      have := Nat.pow_le_pow_left hbud_le (k + 1)
      rwa [← Nat.pow_mul, Nat.mul_comm _ (k + 1)] at this
    have hp4 := Nat.mul_lt_mul_of_pos_right hC_lt
      (Nat.mul_pos (Nat.one_le_pow (67 * k) 2 (by omega))
        (Nat.one_le_pow ((k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1)) 2 (by omega)))
    have hcomb := Nat.lt_of_le_of_lt (Nat.le_trans hp2 (Nat.mul_le_mul_left _ hp3)) hp4
    rw [← Nat.pow_add, ← Nat.pow_add] at hcomb
    have hexp_lt :
        (8 * C + 1) + (67 * k + (k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1)) < m₀ := by
      rw [← Nat.add_assoc (8 * C + 1)]
      exact rhs_exponent_dominance d k C A rfl
    have hpow_lt : 2 ^ ((8 * C + 1) + (67 * k + (k + 1) * ((2 * E * t + 2) * (6 * E * B + 16) + 1))) <
        2 ^ m₀ := Nat.pow_lt_pow_right (by omega) hexp_lt
    exact Nat.lt_of_lt_of_le (Nat.lt_trans hcomb hpow_lt) hlb

/-- **Single-Step Strict Depth Separation (`ac0Frege_strict_depth_separation`):**
for every depth `d : Nat`, depth-`sepTargetDepth d` `AC⁰`-Frege strictly `p`-dominates depth-`d`
`AC⁰`-Frege (`AC⁰_d-Frege ⊊_p AC⁰_{sepTargetDepth d}-Frege`). -/
theorem ac0Frege_strict_depth_separation (d : Nat) :
    StrictPSimulates (ac0PKFregeSystem (sepTargetDepth d)) (ac0PKFregeSystem d) ∧
    d < sepTargetDepth d :=
  ⟨strict_p_separation_of_depth_tradeoff d (sepTargetDepth d)
    (Nat.le_of_lt (lt_sepTargetDepth d).1) (ac0Frege_not_p_simulates_higher_depth d),
   (lt_sepTargetDepth d).1⟩

/-! ## Section 3: Strict Infinite Depth-by-Depth Hierarchy Chain -/

/-- Strictly increasing depth sequence `depthChain 0 = 0`, `depthChain (i + 1) = sepTargetDepth (depthChain i)`
witnessing the infinite strict depth hierarchy inside `AC⁰`-Frege. -/
def depthChain : Nat → Nat
  | 0 => 0
  | i + 1 => sepTargetDepth (depthChain i)

/-- `depthChain` is strictly monotone: `i < j → depthChain i < depthChain j`. -/
theorem depthChain_strictMono : ∀ {i j : Nat}, i < j → depthChain i < depthChain j
  | i, 0, hij => by omega
  | i, j + 1, hij => by
      have hstep : depthChain j < depthChain (j + 1) := (lt_sepTargetDepth (depthChain j)).1
      by_cases heq : i = j
      · subst heq; exact hstep
      · exact Nat.lt_trans (depthChain_strictMono (by omega)) hstep

/-- **Strict Infinite Depth-by-Depth Hierarchy Inside `AC⁰`-Frege
(`ac0Frege_infinite_strict_depth_chain`):**
for every `i : Nat`, `depthChain i < depthChain (i + 1)` and
`StrictPSimulates (ac0PKFregeSystem (depthChain (i + 1))) (ac0PKFregeSystem (depthChain i))`. -/
theorem ac0Frege_infinite_strict_depth_chain (i : Nat) :
    StrictPSimulates (ac0PKFregeSystem (depthChain (i + 1))) (ac0PKFregeSystem (depthChain i)) ∧
    depthChain i < depthChain (i + 1) :=
  ac0Frege_strict_depth_separation (depthChain i)

/-- Arbitrary pair separation along `depthChain`: for all `i < j`,
`StrictPSimulates (ac0PKFregeSystem (depthChain j)) (ac0PKFregeSystem (depthChain i))`. -/
theorem ac0Frege_strictly_increasing_hierarchy {i j : Nat} (hij : i < j) :
    StrictPSimulates (ac0PKFregeSystem (depthChain j)) (ac0PKFregeSystem (depthChain i)) := by
  have hle : depthChain i ≤ depthChain j := Nat.le_of_lt (depthChain_strictMono hij)
  refine ⟨ac0PKFregeSystem_p_simulates_of_le hle, fun hrev => ?_⟩
  have hij_le : i + 1 ≤ j := hij
  have hsub : PSimulates (ac0PKFregeSystem (depthChain j)) (ac0PKFregeSystem (depthChain (i + 1))) :=
    ac0PKFregeSystem_p_simulates_of_le (by
      by_cases heq : i + 1 = j
      · rw [heq]
      · exact Nat.le_of_lt (depthChain_strictMono (by omega)))
  exact (ac0Frege_infinite_strict_depth_chain i).1.2 (psimulates_trans hrev hsub)

/-- No fixed finite depth `d₀` can `p`-simulate all constant-depth `AC⁰`-Frege systems. -/
theorem no_fixed_depth_simulates_ac0Frege :
    (∀ d : Nat, ∃ d' : Nat, d < d' ∧
      StrictPSimulates (ac0PKFregeSystem d') (ac0PKFregeSystem d)) ∧
    ¬ ∃ d₀ : Nat, ∀ d : Nat, PSimulates (ac0PKFregeSystem d₀) (ac0PKFregeSystem d) := by
  constructor
  · intro d
    exact ⟨sepTargetDepth d, (lt_sepTargetDepth d).1, (ac0Frege_strict_depth_separation d).1⟩
  · rintro ⟨d₀, hd₀⟩
    exact (ac0Frege_strict_depth_separation d₀).1.2 (hd₀ (sepTargetDepth d₀))

end PNP.AC0FregeDepthHierarchyLB
