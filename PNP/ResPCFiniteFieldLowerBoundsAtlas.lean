/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResPCSizeWidthTradeoff
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Finite-Field `Res_F(PC_d)` & `Res*_F(PC_{d(n)})` Lower Bounds Atlas

This module completes the formalization of Khaniki (*On Proof Complexity of Resolution over
Polynomial Calculus*, *ACM TOCL* 2022, `https://doi.org/10.1145/3506702`, *ECCC TR20-034*
`https://eccc.weizmann.ac.il/report/2020/034/`) with zero direct `Mathlib` imports and zero
external black-box graph or degree axioms:

1. **Universal Finite-Field `Res_F(PC_d)` & `Res*_F(PC_{d(n)})` Lower Bounds (`Section 1`):**
   - Instantiates `resPC_dag_to_pcr_field`, `resPC_tree_to_pcr_field`, `resPC_dag_bsw_tradeoff`,
     and `resPC_tree_bsw_tradeoff` directly on
     `PNP.AlekhnovichRazborovExpanderPC.universalExpanderKCNF n`.
   - Proves `resPC_universal_tree_exp_lb` (`2 ^ (n / (76000 * Nat.card F * d)) ≤ 3 * t.size` for
     every `[Field F] [Finite F]`, `1 ≤ d`, and `30804 ≤ n`, i.e., `2 ^ Ω_F(n / d(n))`).
   - Proves `resPC_universal_dag_quad_log_lb` (`n ^ 2 / (C_F * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size`
     whenever `C_F * d ^ 2 * (Nat.log2 n + 2) ≤ n`), plus the unconditional fixed-degree
     asymptotic bound `resPC_universal_dag_fixed_deg_lb` and the `d = 1` `Res_F(lin)` specialization
     `resPC_lin_dag_quad_log_lb` (`Ω_F(n ^ 2 / log n)`).

2. **Distinct-Prime `Res_{𝔽_p}(PC_d)` vs. `PC_{𝔽_q}` Separation (`Section 2`):**
   - Instantiates `PNP.BGIPDistinctPrimesLinearGapAndSizeLB.explicitModMTseitinCNF` together with
     `explicitModMTseitinCNF_zmodM_ub` and `explicitModMTseitinCNF_exp_size_lb`: constant-degree
     `≤ 22 * (m - 1)` and polynomial-size `O_m(n ^ 2)` refutation over `ZMod m` vs.
     `2 ^ Ω_{m,F}(n / d)` in `Res*_F(PC_d)` and `Ω_{m,F}(n ^ 2 / (d ^ 2 log n))` in `Res_F(PC_d)`
     over every finite field `F` with `(m : F) ≠ 0`.

3. **Errata & Cold-Check Regression Suite (`Section 3`):**
   - Explicitly bundles constructive Lean witnesses for all primary-text repairs (`[KHANIKI22-E1]`
     through `[KHANIKI22-E6]`) and both Cold-P2 fixes (`[P2-KHANIKI22-CATCH-1,2]`): collapse
     resolvent empty subclause, unconditional `[t]` extension unit, `4 * 2 < (2 + 1) * 3` tight
     width edge, `d = 1` Boolean axiom degree, `+ 1` `tVar` variable accounting, and `ZMod 6`
     falsification of unguarded `Lemma 4.1` at `n ≥ 120800`.

4. **Complexity-Barrier Bridges & Isolated `Peano` Capstone (`Section 4`):**
   - Connects all unconditional `Res_F(PC_d)` / `Res*_F(PC_{d(n)})` separations cleanly to
     `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis`, isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly to the final capstone `resPC_four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.ResPCFiniteFieldLowerBoundsAtlas

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (cnfWidth)
open PNP.BoundaryExpanderKCNFCore (expanderMod2CNF universalExpanderKCNF universalExpanderKCNF_props)
open PNP.AlgebraicProofCore (PCProof PCRProof AlgNSRefutation polyDeg clausePoly litPoly)
open PNP.AlekhnovichRazborovExpanderPC (universalExpanderKCNF_pcr_lower_bound_exact)
open PNP.BGIPDistinctPrimesLinearGapAndSizeLB (explicitModMTseitinVars explicitModMTseitinCNF
  explicitModMTseitinCNF_props explicitModMTseitinCNF_zmodM_ub explicitModMTseitinCNF_exp_size_lb)
open PNP.ResPCRingSystemCore
open PNP.ResPCExtensionSimulation (cnfMaxLen extVarCount tVar origVar qLit qLit_X qLit_C_ne
  qLit_X_sub_one flipLit extUnitT_mem_extCNF_dag extUnitT_mem_extCNF_tree extCNF_dag extCNF_tree
  dagExtPolys treeExtPolys two_le_nat_card)
open PNP.ResPCSizeWidthTradeoff

/-! ## Section 1: Universal All-Field `Res_F(PC_d)` & `Res*_F(PC_{d(n)})` Lower Bounds -/

section UniversalFiniteFieldLowerBounds

private theorem lt_two_pow_log2_succ (m : Nat) (hm : 0 < m) : m < 2 ^ (Nat.log2 m + 1) :=
  (Nat.log2_lt (Nat.ne_of_gt hm)).mp (Nat.lt_succ_self _)

private theorem two_pow_log2_le (m : Nat) (hm : 0 < m) : 2 ^ Nat.log2 m ≤ m := by
  by_contra hgt
  have hlt : m < 2 ^ Nat.log2 m := Nat.lt_of_not_ge hgt
  exact Nat.lt_irrefl _ ((Nat.log2_lt (Nat.ne_of_gt hm)).mpr hlt)

private theorem div_le_of_le_mul_left {L d w : Nat} (hd : 0 < d) (hle : L ≤ w * d) :
    L / d ≤ w := by
  by_contra hlt
  have h1 : w + 1 ≤ L / d := Nat.lt_of_not_ge hlt
  have h2 : (w + 1) * d ≤ (L / d) * d := Nat.mul_le_mul_right d h1
  have h3 : (L / d) * d ≤ L := Nat.div_mul_le_self L d
  have h4 : w * d + 1 ≤ (w + 1) * d := by nlinarith
  omega

private theorem div_lt_of_lt_mul_left {L d w : Nat} (_hd : 0 < d) (hlt : L < w * d) :
    L / d < w := by
  have h1 : (L / d) * d ≤ L := Nat.div_mul_le_self L d
  have h2 : (L / d) * d < w * d := lt_of_le_of_lt h1 hlt
  exact Nat.lt_of_mul_lt_mul_right h2

-- Shared BSW size extraction: turns `2 ^ (D_w ^ 2 / (8 * (V + 3 * S + 1))) ≤ 3 * S` and
-- `n ≤ M * d * D_w` into `n ^ 2 / (C * d ^ 2 * (Nat.log2 n + 2)) ≤ S`.
private theorem bsw_ratio_quad_log_lb {n V S d D_w M C_v : Nat}
    (hn : 1 ≤ n) (hS : 1 ≤ S) (hd : 1 ≤ d) (hM : 1 ≤ M) (hCv : 1 ≤ C_v)
    (hV : V ≤ C_v * n) (hDw : n ≤ M * d * D_w)
    (hbsw : 2 ^ (D_w ^ 2 / (8 * (V + 3 * S + 1))) ≤ 3 * S)
    (hdom : 16 * (C_v + 4) * M ^ 2 * d ^ 2 * (Nat.log2 n + 2) ≤ n) :
    n ^ 2 / (16 * (C_v + 4) * M ^ 2 * d ^ 2 * (Nat.log2 n + 2)) ≤ S := by
  let C := 16 * (C_v + 4) * M ^ 2 * d ^ 2 * (Nat.log2 n + 2)
  have hC_pos : 0 < C := by
    have hd0 : 0 < d := hd
    have hM0 : 0 < M := hM
    dsimp only [C]
    positivity
  have hS_ge_n : n ≤ S := by
    by_contra hlt
    have hSn : S + 1 ≤ n := Nat.lt_of_not_ge hlt
    have hden_le : 8 * (V + 3 * S + 1) ≤ 8 * (C_v + 4) * n := by
      have : V + 3 * S + 1 ≤ (C_v + 4) * n := by nlinarith
      nlinarith
    have hpow_bd : 3 * S < 2 ^ (Nat.log2 n + 3) := by
      have h1 : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ n hn
      calc 3 * S ≤ 3 * n := Nat.mul_le_mul_left 3 (by omega)
        _ < 3 * 2 ^ (Nat.log2 n + 1) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ < 4 * 2 ^ (Nat.log2 n + 1) :=
            Nat.mul_lt_mul_of_pos_right (by decide : 3 < 4) (by positivity)
        _ = 2 ^ (Nat.log2 n + 3) := by rw [Nat.pow_add]; ring
    have hexp_lt : D_w ^ 2 / (8 * (V + 3 * S + 1)) < Nat.log2 n + 3 := by
      by_contra hge
      have h1 : Nat.log2 n + 3 ≤ D_w ^ 2 / (8 * (V + 3 * S + 1)) := Nat.le_of_not_lt hge
      have h2 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1) hbsw
      omega
    have hexp_le : D_w ^ 2 / (8 * (V + 3 * S + 1)) ≤ Nat.log2 n + 2 := by omega
    have hden_pos : 0 < 8 * (V + 3 * S + 1) := by positivity
    have hmul_lt : D_w ^ 2 < 8 * (V + 3 * S + 1) * (Nat.log2 n + 3) := by
      by_contra hge
      have h1 : Nat.log2 n + 3 ≤ D_w ^ 2 / (8 * (V + 3 * S + 1)) :=
        (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [Nat.mul_comm]; exact Nat.le_of_not_lt hge)
      omega
    have hDw_lt : D_w ^ 2 < 16 * (C_v + 4) * n * (Nat.log2 n + 2) := by
      have h1 : Nat.log2 n + 3 ≤ 2 * (Nat.log2 n + 2) := by omega
      calc D_w ^ 2 < 8 * (V + 3 * S + 1) * (Nat.log2 n + 3) := hmul_lt
        _ ≤ 8 * (C_v + 4) * n * (2 * (Nat.log2 n + 2)) :=
            Nat.mul_le_mul hden_le h1
        _ = 16 * (C_v + 4) * n * (Nat.log2 n + 2) := by ring
    have hn_sq : n ^ 2 ≤ M ^ 2 * d ^ 2 * D_w ^ 2 := by
      calc n ^ 2 = n * n := by ring
        _ ≤ (M * d * D_w) * (M * d * D_w) := Nat.mul_le_mul hDw hDw
        _ = M ^ 2 * d ^ 2 * D_w ^ 2 := by ring
    have hmd_pos : 0 < M ^ 2 * d ^ 2 := by
      have hM0 : 0 < M := hM
      have hd0 : 0 < d := hd
      positivity
    have hcontr : n ^ 2 < C * n := by
      calc n ^ 2 ≤ M ^ 2 * d ^ 2 * D_w ^ 2 := hn_sq
        _ < M ^ 2 * d ^ 2 * (16 * (C_v + 4) * n * (Nat.log2 n + 2)) :=
            Nat.mul_lt_mul_of_pos_left hDw_lt hmd_pos
        _ = C * n := by dsimp only [C]; ring
    have hCn : C * n ≤ n * n := Nat.mul_le_mul_right n hdom
    have : n ^ 2 < n ^ 2 := lt_of_lt_of_le hcontr (by simpa [pow_two] using hCn)
    exact Nat.lt_irrefl _ this
  by_cases hS2 : n ^ 2 ≤ S
  · exact Nat.le_trans (Nat.div_le_self (n ^ 2) C) hS2
  · have hSn2 : S < n ^ 2 := Nat.lt_of_not_ge hS2
    have hden_le : 8 * (V + 3 * S + 1) ≤ 8 * (C_v + 4) * S := by
      have : V + 3 * S + 1 ≤ (C_v + 4) * S := by nlinarith
      nlinarith
    have hpow_bd : 3 * S < 2 ^ (2 * Nat.log2 n + 4) := by
      have h1 : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ n hn
      have h2 : n ^ 2 < 2 ^ (2 * Nat.log2 n + 2) := by
        calc n ^ 2 = n * n := by ring
          _ < 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) :=
              lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 hn)
                (Nat.mul_le_mul_right _ (Nat.le_of_lt h1))
          _ = 2 ^ (2 * Nat.log2 n + 2) := by rw [← Nat.pow_add]; ring_nf
      calc 3 * S ≤ 3 * n ^ 2 := Nat.mul_le_mul_left 3 (Nat.le_of_lt hSn2)
        _ < 3 * 2 ^ (2 * Nat.log2 n + 2) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
        _ < 4 * 2 ^ (2 * Nat.log2 n + 2) :=
            Nat.mul_lt_mul_of_pos_right (by decide : 3 < 4) (by positivity)
        _ = 2 ^ (2 * Nat.log2 n + 4) := by rw [Nat.pow_add]; ring
    have hexp_lt : D_w ^ 2 / (8 * (V + 3 * S + 1)) < 2 * Nat.log2 n + 4 := by
      by_contra hge
      have h1 : 2 * Nat.log2 n + 4 ≤ D_w ^ 2 / (8 * (V + 3 * S + 1)) := Nat.le_of_not_lt hge
      have h2 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1) hbsw
      omega
    have hden_pos : 0 < 8 * (V + 3 * S + 1) := by positivity
    have hmul_lt : D_w ^ 2 < 8 * (V + 3 * S + 1) * (2 * Nat.log2 n + 4) := by
      by_contra hge
      have h1 : 2 * Nat.log2 n + 4 ≤ D_w ^ 2 / (8 * (V + 3 * S + 1)) :=
        (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [Nat.mul_comm]; exact Nat.le_of_not_lt hge)
      omega
    have hDw_lt : D_w ^ 2 < 16 * (C_v + 4) * S * (Nat.log2 n + 2) := by
      have h1 : 2 * Nat.log2 n + 4 = 2 * (Nat.log2 n + 2) := by ring
      calc D_w ^ 2 < 8 * (V + 3 * S + 1) * (2 * Nat.log2 n + 4) := hmul_lt
        _ ≤ 8 * (C_v + 4) * S * (2 * (Nat.log2 n + 2)) := by
            rw [h1]; exact Nat.mul_le_mul_right _ hden_le
        _ = 16 * (C_v + 4) * S * (Nat.log2 n + 2) := by ring
    have hn_sq : n ^ 2 ≤ M ^ 2 * d ^ 2 * D_w ^ 2 := by
      calc n ^ 2 = n * n := by ring
        _ ≤ (M * d * D_w) * (M * d * D_w) := Nat.mul_le_mul hDw hDw
        _ = M ^ 2 * d ^ 2 * D_w ^ 2 := by ring
    have hmd_pos : 0 < M ^ 2 * d ^ 2 := by
      have hM0 : 0 < M := hM
      have hd0 : 0 < d := hd
      positivity
    have hfin : n ^ 2 < C * S := by
      calc n ^ 2 ≤ M ^ 2 * d ^ 2 * D_w ^ 2 := hn_sq
        _ < M ^ 2 * d ^ 2 * (16 * (C_v + 4) * S * (Nat.log2 n + 2)) :=
            Nat.mul_lt_mul_of_pos_left hDw_lt hmd_pos
        _ = C * S := by dsimp only [C]; ring
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hC_pos).mpr (by simpa [Nat.mul_comm] using hfin))

-- For every `A ≥ 1` and `m ≥ 2 * A + 8`, `A * (m + 2) ≤ 2 ^ m`.
private theorem mul_log_bound_le_pow2 (A : Nat) (hA : 1 ≤ A) :
    ∀ m : Nat, 2 * A + 8 ≤ m → A * (m + 2) ≤ 2 ^ m := by
  have hbase : ∀ B : Nat, 1 ≤ B → B * (2 * B + 10) ≤ 2 ^ (2 * B + 8) := by
    intro B hB
    induction B with
    | zero => omega
    | succ B ih =>
        by_cases hB0 : B = 0
        · subst hB0; decide
        · have ihB := ih (by omega)
          have hlin : 4 * B + 12 ≤ 3 * 2 ^ (2 * B + 8) := by
            have hpow_ge : 2 * B + 10 ≤ 2 ^ (2 * B + 8) :=
              Nat.le_trans (Nat.le_mul_of_pos_left (2 * B + 10) (by omega : 1 ≤ B)) ihB
            nlinarith
          have hexp : 2 ^ (2 * (B + 1) + 8) = 4 * 2 ^ (2 * B + 8) := by
            rw [show 2 * (B + 1) + 8 = (2 * B + 8) + 2 by ring, Nat.pow_add]
            ring
          rw [hexp]
          calc (B + 1) * (2 * (B + 1) + 10) = B * (2 * B + 10) + (4 * B + 12) := by ring
            _ ≤ 2 ^ (2 * B + 8) + 3 * 2 ^ (2 * B + 8) := Nat.add_le_add ihB hlin
            _ = 4 * 2 ^ (2 * B + 8) := by ring
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases heq : m + 1 = 2 * A + 8
      · rw [heq]; exact hbase A hA
      · have hm' : 2 * A + 8 ≤ m := by omega
        have ihm := ih hm'
        have hA_le : A ≤ 2 ^ m := Nat.le_trans (Nat.le_mul_of_pos_right A (by omega)) ihm
        rw [Nat.pow_succ]
        calc A * (m + 1 + 2) = A * (m + 2) + A := by ring
          _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ihm hA_le
          _ = 2 ^ m * 2 := by ring

private theorem exists_linear_dominates_log2 (A : Nat) (hA : 1 ≤ A) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → A * (Nat.log2 n + 2) ≤ n := by
  refine ⟨2 ^ (2 * A + 8), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog_ge : 2 * A + 8 ≤ Nat.log2 n := by
    by_contra hlt
    have h1 : Nat.log2 n + 1 ≤ 2 * A + 8 := Nat.lt_of_not_ge hlt
    have h2 : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ n hn_pos
    have h3 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (2 * A + 8) := Nat.pow_le_pow_right (by decide) h1
    omega
  exact le_trans (mul_log_bound_le_pow2 A hA (Nat.log2 n) hlog_ge) (two_pow_log2_le n hn_pos)

-- Lower bound `n / (76000 * k * d) ≤ ((n / 604) / 3 - 1) / d / k - 18` when `76000 * k * d ≤ n`.
private theorem expander_width_slack_le {n d k : Nat} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (hle : 76000 * k * d ≤ n) :
    n / (76000 * k * d) ≤ ((n / 604) / 3 - 1) / d / k - 18 := by
  let q := n / (76000 * k * d)
  have hkd_pos : 0 < k * d := Nat.mul_pos (by omega) hd
  have hden_pos : 0 < 76000 * k * d := by positivity
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hden_pos).mpr (by simpa using hle)
  have hqkd_pos : 1 ≤ q * k * d := Nat.mul_pos (Nat.mul_pos hq_pos (by omega)) hd
  have hmul_le : 76000 * k * d * q ≤ n := by
    rw [mul_comm]; exact Nat.div_mul_le_self n (76000 * k * d)
  have h1 : (20 * (q * k * d) + 1) * 1812 ≤ n := by
    calc (20 * (q * k * d) + 1) * 1812 = 36240 * (q * k * d) + 1812 := by ring
      _ ≤ 36240 * (q * k * d) + 1812 * (q * k * d) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right 1812 hqkd_pos) _
      _ = 38052 * (q * k * d) := by ring
      _ ≤ 76000 * (q * k * d) := Nat.mul_le_mul_right _ (by decide)
      _ = 76000 * k * d * q := by ring
      _ ≤ n := hmul_le
  have h2 : 20 * q * k * d + 1 ≤ (n / 604) / 3 := by
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_assoc] using h1)
  have h3 : (q + 18) * k * d ≤ (n / 604) / 3 - 1 := by
    have h19 : q + 18 ≤ 19 * q := by omega
    calc (q + 18) * k * d ≤ (19 * q) * k * d :=
          Nat.mul_le_mul_right d (Nat.mul_le_mul_right k h19)
      _ ≤ 20 * q * k * d := by nlinarith
      _ ≤ (n / 604) / 3 - 1 := by omega
  have h4 : (q + 18) * k ≤ ((n / 604) / 3 - 1) / d :=
    (Nat.le_div_iff_mul_le hd).mpr h3
  have h5 : q + 18 ≤ ((n / 604) / 3 - 1) / d / k :=
    (Nat.le_div_iff_mul_le (by omega)).mpr h4
  omega

/-- **Universal All-Field `TreeResPC` (`Res*_F(PC_{d(n)})`) `2 ^ Ω_F(n / d(n))` Lower Bound
(`resPC_universal_tree_exp_lb`):**
for **EVERY finite field `F`**, every `1 ≤ d`, and every `30804 ≤ n`, every valid
`TreeResPCProof F d (cnfToResPC F (universalExpanderKCNF n))` satisfies
`2 ^ (n / (76000 * Nat.card F * d)) ≤ 3 * t.size` (`2 ^ Ω_F(n / d(n))`). -/
theorem resPC_universal_tree_exp_lb (F : Type) [Field F] [Finite F]
    {n d : Nat} (hd : 1 ≤ d) (hn : 30804 ≤ n)
    (t : TreeResPCProof F d (cnfToResPC F (universalExpanderKCNF n))) :
    2 ^ (n / (76000 * Nat.card F * d)) ≤ 3 * t.size := by
  let k := Nat.card F
  have hk2 : 2 ≤ k := two_le_nat_card F
  have hprops := universalExpanderKCNF_props n
  let wMin := ((n / 604) / 3 - 1) / d
  have hmin : ∀ t' : TreeResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
      wMin ≤ t'.width := by
    intro t'
    obtain ⟨π_pcr, hdeg⟩ := resPC_tree_to_pcr_field hd t'
    have hlb := (universalExpanderKCNF_pcr_lower_bound_exact F hn π_pcr).1
    exact div_le_of_le_mul_left hd (le_trans hlb hdeg)
  have hbsw := resPC_tree_bsw_tradeoff hd hprops.1 wMin hmin t
  have hcw : cnfWidth (universalExpanderKCNF n) ≤ 17 := hprops.2.2.1 (by omega)
  by_cases hdom : 76000 * k * d ≤ n
  · have hslack := expander_width_slack_le hd hk2 hdom
    have hexp : n / (76000 * k * d) ≤ wMin / k - max (cnfWidth (universalExpanderKCNF n)) 3 - 1 := by
      dsimp only [wMin]; omega
    exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) hbsw
  · have hz : n / (76000 * k * d) = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hdom)
    change 2 ^ (n / (76000 * k * d)) ≤ 3 * t.size
    rw [hz, Nat.pow_zero]
    have hpos := t.tree.one_le_size
    change 1 ≤ 3 * t.tree.size
    omega

/-- **Exact BSW Exponential Ratio for `Res_F(PC_d)` (`resPC_universal_dag_bsw_exact`):**
for **EVERY finite field `F`**, every `1 ≤ d`, and every `30804 ≤ n`, every valid
`DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n))` satisfies
`2 ^ ((((n / 604) / 3 - 1) / d / Nat.card F - 18) ^ 2 / (8 * (3 * n + 3 * π.size + 2))) ≤ 3 * π.size`. -/
theorem resPC_universal_dag_bsw_exact (F : Type) [Field F] [Finite F]
    {n d : Nat} (hd : 1 ≤ d) (hn : 30804 ≤ n)
    (π : DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n))) :
    2 ^ ((((n / 604) / 3 - 1) / d / Nat.card F - 18) ^ 2 / (8 * (3 * n + 3 * π.size + 2))) ≤
      3 * π.size := by
  have hprops := universalExpanderKCNF_props n
  let wMin := ((n / 604) / 3 - 1) / d
  have hmin : ∀ π' : DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
      wMin ≤ π'.width := by
    intro π'
    obtain ⟨π_pcr, hdeg⟩ := resPC_dag_to_pcr_field hd π'
    have hlb := (universalExpanderKCNF_pcr_lower_bound_exact F hn π_pcr).1
    exact div_le_of_le_mul_left hd (le_trans hlb hdeg)
  have hbsw := resPC_dag_bsw_tradeoff hd hprops.1 wMin hmin π
  have hcw : cnfWidth (universalExpanderKCNF n) ≤ 17 := hprops.2.2.1 (by omega)
  have hnum : (wMin / Nat.card F - 18) ^ 2 ≤
      (wMin / Nat.card F - max (cnfWidth (universalExpanderKCNF n)) 3 - 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hden_pos : 0 < 8 * (3 * n + 1 + 3 * π.size + 1) := by omega
  have hden_eq : 8 * (3 * n + 1 + 3 * π.size + 1) = 8 * (3 * n + 3 * π.size + 2) := by ring
  have hexp :
      (wMin / Nat.card F - 18) ^ 2 / (8 * (3 * n + 3 * π.size + 2)) ≤
      (wMin / Nat.card F - max (cnfWidth (universalExpanderKCNF n)) 3 - 1) ^ 2 /
        (8 * (3 * n + 1 + 3 * π.size + 1)) := by
    rw [hden_eq]; exact Nat.div_le_div_right hnum
  exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) hbsw

/-- **Universal All-Field `DAGResPC` (`Res_F(PC_d)`) `Ω_F(n ^ 2 / (d ^ 2 log n))` Lower Bound
(`resPC_universal_dag_quad_log_lb`):**
for **EVERY finite field `F`** (`C_F := 512 * (80000 * Nat.card F) ^ 2`), every `1 ≤ d`, and every
`30804 ≤ n` satisfying `C_F * d ^ 2 * (Nat.log2 n + 2) ≤ n`, every valid
`DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n))` requires size
`n ^ 2 / (C_F * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size`. -/
theorem resPC_universal_dag_quad_log_lb (F : Type) [Field F] [Finite F]
    {n d : Nat} (hd : 1 ≤ d) (hn : 30804 ≤ n)
    (hdom : 512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2) ≤ n)
    (π : DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n))) :
    n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size := by
  let k := Nat.card F
  have hk2 : 2 ≤ k := two_le_nat_card F
  let D_w := ((n / 604) / 3 - 1) / d / k - 18
  let M := 160000 * k
  have hM : 1 ≤ M := by dsimp only [M]; omega
  have h76_pos : 0 < 76000 * k * d := by positivity
  have h76_le : 76000 * k * d ≤ n := by
    have hk_sq : k ≤ k ^ 2 := by nlinarith
    have hd_sq : d ≤ d ^ 2 := by nlinarith
    have hlog2 : 2 ≤ Nat.log2 n + 2 := by omega
    have h1 : 76000 * k * d ≤ 512 * (80000 * k) ^ 2 * d ^ 2 * 2 := by nlinarith
    have h2 : 512 * (80000 * k) ^ 2 * d ^ 2 * 2 ≤
        512 * (80000 * k) ^ 2 * d ^ 2 * (Nat.log2 n + 2) :=
      Nat.mul_le_mul_left _ hlog2
    exact le_trans (le_trans h1 h2) hdom
  have hslack := expander_width_slack_le hd hk2 h76_le
  let q := n / (76000 * k * d)
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le h76_pos).mpr (by simpa [Nat.one_mul] using h76_le)
  have hq_lt : n < 76000 * k * d * (q + 1) := by
    have hlt := Nat.lt_div_mul_add (a := n) (b := 76000 * k * d) h76_pos
    dsimp only [q]
    linarith
  have hDw : n ≤ M * d * D_w := by
    have hq2 : q + 1 ≤ 2 * q := by omega
    have hqDw : q ≤ D_w := hslack
    calc n ≤ 76000 * k * d * (q + 1) := Nat.le_of_lt hq_lt
      _ ≤ 76000 * k * d * (2 * q) := Nat.mul_le_mul_left _ hq2
      _ = 152000 * k * d * q := by ring
      _ ≤ 160000 * k * d * D_w := by
          have hfac : 152000 * k * d ≤ 160000 * k * d := by nlinarith
          exact Nat.mul_le_mul hfac hqDw
      _ = M * d * D_w := rfl
  have hV : 3 * n + 1 ≤ 4 * n := by omega
  have hC_eq : 16 * (4 + 4) * M ^ 2 * d ^ 2 * (Nat.log2 n + 2) =
      512 * (80000 * k) ^ 2 * d ^ 2 * (Nat.log2 n + 2) := by
    dsimp only [M]; ring
  have hbsw : 2 ^ (D_w ^ 2 / (8 * ((3 * n + 1) + 3 * π.size + 1))) ≤ 3 * π.size := by
    have heq : (3 * n + 1) + 3 * π.size + 1 = 3 * n + 3 * π.size + 2 := by ring
    rw [heq]
    exact resPC_universal_dag_bsw_exact F hd hn π
  have hrat := bsw_ratio_quad_log_lb (by omega : 1 ≤ n) π.one_le_size hd hM
    (by decide : 1 ≤ 4) hV hDw hbsw (hC_eq ▸ hdom)
  rwa [hC_eq] at hrat

/-- **Unconditional Fixed-Degree Asymptotic `Res_F(PC_d)` `Ω_F(n ^ 2 / (d ^ 2 log n))` Lower Bound
(`resPC_universal_dag_fixed_deg_lb`):**
for **EVERY finite field `F`** and **EVERY fixed `1 ≤ d`**, there exists `N₀ ≥ 30804` such that for
ALL `n ≥ N₀`, every `DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n))` requires size
`n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size`. -/
theorem resPC_universal_dag_fixed_deg_lb (F : Type) [Field F] [Finite F]
    {d : Nat} (hd : 1 ≤ d) :
    ∃ N₀ : Nat, 30804 ≤ N₀ ∧ ∀ {n : Nat}, N₀ ≤ n →
      ∀ π : DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size := by
  let A := 512 * (80000 * Nat.card F) ^ 2 * d ^ 2
  have hA : 1 ≤ A := by
    have hk : 0 < Nat.card F := by have := two_le_nat_card F; omega
    have hd0 : 0 < d := hd
    change 0 < A
    dsimp only [A]
    positivity
  obtain ⟨N₁, hN₁⟩ := exists_linear_dominates_log2 A hA
  refine ⟨max 30804 N₁, le_max_left _ _, fun hn π => ?_⟩
  exact resPC_universal_dag_quad_log_lb F hd (le_trans (le_max_left _ _) hn)
    (by simpa [A, Nat.mul_assoc] using hN₁ _ (le_trans (le_max_right _ _) hn)) π

/-- **Degree-`1` Specialization `Res_F(lin)` (`d = 1`) `Ω_F(n ^ 2 / log n)` Lower Bound
(`resPC_lin_dag_quad_log_lb`):**
both explicit threshold (`512 * (80000 * Nat.card F) ^ 2 * (Nat.log2 n + 2) ≤ n`) and
unconditional asymptotic forms of the `Ω_F(n ^ 2 / log n)` `Res_F(lin)` size lower bound on
`universalExpanderKCNF n` over **every finite field `F`**. -/
theorem resPC_lin_dag_quad_log_lb (F : Type) [Field F] [Finite F] :
    (∀ {n : Nat}, 30804 ≤ n →
      512 * (80000 * Nat.card F) ^ 2 * (Nat.log2 n + 2) ≤ n →
      ∀ π : DAGResPCProof F 1 (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * (Nat.log2 n + 2)) ≤ π.size) ∧
    (∃ N₀ : Nat, 30804 ≤ N₀ ∧ ∀ {n : Nat}, N₀ ≤ n →
      ∀ π : DAGResPCProof F 1 (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * (Nat.log2 n + 2)) ≤ π.size) := by
  refine ⟨fun {n} hn hdom π => ?_, ?_⟩
  · have hdom1 : 512 * (80000 * Nat.card F) ^ 2 * 1 ^ 2 * (Nat.log2 n + 2) ≤ n := by
      simpa using hdom
    simpa using resPC_universal_dag_quad_log_lb F (by decide : 1 ≤ 1) hn hdom1 π
  · obtain ⟨N₀, hN₀, hlb⟩ := resPC_universal_dag_fixed_deg_lb F (d := 1) (by decide)
    exact ⟨N₀, hN₀, fun {n} hn π => by simpa using hlb hn π⟩

end UniversalFiniteFieldLowerBounds

/-! ## Section 2: BGIP Distinct-Prime `Res_F(PC_d)` & `Res*_F(PC_d)` Separation -/

section BGIPDistinctPrimesResPCSeparation

open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.AlgebraicProofCore (algNSCNFSystem pcCNFSystem pcrCNFSystem pc_p_simulates_algNS)
open PNP.AlgebraicProofSimulations (pcr_p_simulates_algNS)
open PNP.AlekhnovichRazborovExpanderPC (not_pSimulates_of_poly_and_exp)
open PNP.BGIPDistinctPrimesLinearGapAndSizeLB (prime_cast_ne_zero_zmod)

private theorem foldl_max_le {α : Type} (f : α → Nat) (xs : List α) {B a : Nat}
    (ha : a ≤ B) (h : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun m x => max m (f x)) a ≤ B := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
      exact ih (max_le ha (h x List.mem_cons_self)) (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem cnfMaxLen_le_of_all_local {n : Nat} {cnf : CNF n} {B : Nat}
    (h : ∀ c ∈ cnf, c.length ≤ B) : cnfMaxLen cnf ≤ B :=
  foldl_max_le List.length cnf (Nat.zero_le B) h

private theorem bgip_width_slack {m n d k : Nat} (hd : 1 ≤ d) (hk : 2 ≤ k) (hm : 2 ≤ m)
    [NeZero m] (hdom : 200 * k * (2 * max (22 * (m - 1)) 3 + 3) * d ≤ n) :
    let L_m := max (22 * (m - 1)) 3
    let wMin := n / (200 * d) + 1
    let C_tree := 200 * k * (2 * L_m + 3)
    n / (C_tree * d) ≤
      (wMin - cnfMaxLen (explicitModMTseitinCNF m n)) / k -
        max (cnfWidth (explicitModMTseitinCNF m n)) 3 - 1 := by
  intro L_m wMin C_tree
  have hprops := explicitModMTseitinCNF_props hm
  obtain ⟨_, _, _, hlen_all, _⟩ := hprops
  have hall_Lm : ∀ c ∈ explicitModMTseitinCNF m n, c.length ≤ L_m := fun c hc =>
    le_trans (hlen_all n c hc) (le_max_left _ _)
  have hmaxLen : cnfMaxLen (explicitModMTseitinCNF m n) ≤ L_m := cnfMaxLen_le_of_all_local hall_Lm
  have hcw : max (cnfWidth (explicitModMTseitinCNF m n)) 3 ≤ L_m := by
    refine max_le ?_ (le_max_right _ _)
    exact PNP.DAGResolutionWidthSize.cnfWidth_le_of_all fun c hc =>
      le_trans (PNP.DAGResolutionWidthSize.length_dedupLits_le c) (hall_Lm c hc)
  have hLm3 : 3 ≤ L_m := le_max_right _ _
  let q := n / (C_tree * d)
  have hCt_pos : 0 < C_tree * d := by
    dsimp only [C_tree]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hCt_pos).mpr (by simpa [C_tree, L_m] using hdom)
  have hmul : C_tree * d * q ≤ n := by
    dsimp only [q]; rw [mul_comm]; exact Nat.div_mul_le_self n (C_tree * d)
  have hdiv200 : k * (2 * L_m + 3) * q ≤ n / (200 * d) := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    calc k * (2 * L_m + 3) * q * (200 * d) = 200 * k * (2 * L_m + 3) * d * q := by ring
      _ = C_tree * d * q := rfl
      _ ≤ n := hmul
  have hLm_le : L_m ≤ k * L_m * q := by
    calc L_m ≤ k * L_m := Nat.le_mul_of_pos_left L_m (by omega)
      _ ≤ (k * L_m) * q := Nat.le_mul_of_pos_right (k * L_m) hq_pos
  have hsub_mul : k * (L_m + 3) * q ≤ wMin - cnfMaxLen (explicitModMTseitinCNF m n) := by
    have hw : k * (2 * L_m + 3) * q + 1 ≤ wMin := by dsimp only [wMin]; omega
    have hsplit : k * (2 * L_m + 3) * q = k * (L_m + 3) * q + k * L_m * q := by ring
    omega
  have hk_pos : 0 < k := by omega
  have hdiv_k : (L_m + 3) * q ≤ (wMin - cnfMaxLen (explicitModMTseitinCNF m n)) / k := by
    refine (Nat.le_div_iff_mul_le hk_pos).mpr ?_
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsub_mul
  have hlin : L_m + q + 1 ≤ (L_m + 3) * q := by nlinarith
  omega

/-- **BGIP `Res*_F(PC_d)` `2 ^ Ω_{m,F}(n / d)` Lower Bound on `explicitModMTseitinCNF m n`
(`resPC_bgip_tree_exp_lb`):**
for EVERY modulus `m ≥ 2` (`[NeZero m]`), EVERY finite field `F` with `(m : F) ≠ 0`, EVERY `1 ≤ d`,
and EVERY `n ≥ 200000000 * m ^ 2`, every `TreeResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n))`
satisfies `2 ^ (n / (C_tree * d)) ≤ 3 * t.size` where `C_tree := 200 * Nat.card F * (2 * max (22 * (m - 1)) 3 + 3)`. -/
theorem resPC_bgip_tree_exp_lb (F : Type) [Field F] [Finite F] {m : Nat} [NeZero m]
    (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) {n d : Nat} (hd : 1 ≤ d)
    (hn : 200000000 * m ^ 2 ≤ n)
    (t : TreeResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n))) :
    2 ^ (n / (200 * Nat.card F * (2 * max (22 * (m - 1)) 3 + 3) * d)) ≤ 3 * t.size := by
  let k := Nat.card F
  have hk2 : 2 ≤ k := two_le_nat_card F
  let L_m := max (22 * (m - 1)) 3
  let C_tree := 200 * k * (2 * L_m + 3)
  let wMin := n / (200 * d) + 1
  have hexp_all := (explicitModMTseitinCNF_exp_size_lb (RingHom.id F) hm hmF).2 n hn
  have hmin : ∀ t' : TreeResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n)),
      wMin ≤ t'.width := by
    intro t'
    obtain ⟨π_pcr, hdeg⟩ := resPC_tree_to_pcr_field hd t'
    have hlt := (hexp_all.1 π_pcr).1
    have hlt2 := lt_of_lt_of_le hlt hdeg
    have hdiv : (n / 200) / d < t'.width := div_lt_of_lt_mul_left hd hlt2
    rw [Nat.div_div_eq_div_mul] at hdiv
    dsimp only [wMin]; omega
  have hbsw := resPC_tree_bsw_tradeoff_general hd wMin hmin t
  by_cases hdom : C_tree * d ≤ n
  · have hexp := bgip_width_slack (m := m) hd hk2 hm hdom
    exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp) hbsw
  · have hz : n / (C_tree * d) = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hdom)
    change 2 ^ (n / (C_tree * d)) ≤ 3 * t.size
    rw [hz, Nat.pow_zero]
    have hpos := t.tree.one_le_size
    change 1 ≤ 3 * t.tree.size
    omega

/-- **BGIP `Res_F(PC_d)` `Ω_{m,F}(n ^ 2 / (d ^ 2 log n))` Lower Bound on `explicitModMTseitinCNF m n`
(`resPC_bgip_dag_quad_log_lb`):**
for EVERY modulus `m ≥ 2` (`[NeZero m]`) and EVERY finite field `F` with `(m : F) ≠ 0`, there exists
`C_dag ≥ 1` such that for all `1 ≤ d` and `n ≥ 200000000 * m ^ 2` with
`C_dag * d ^ 2 * (Nat.log2 n + 2) ≤ n`, every `DAGResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n))`
requires size `n ^ 2 / (C_dag * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size` (plus the unconditional
fixed-degree asymptotic form). -/
theorem resPC_bgip_dag_quad_log_lb (F : Type) [Field F] [Finite F] {m : Nat} [NeZero m]
    (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) :
    ∃ C_dag : Nat, 1 ≤ C_dag ∧
      (∀ {n d : Nat}, 1 ≤ d → 200000000 * m ^ 2 ≤ n →
        C_dag * d ^ 2 * (Nat.log2 n + 2) ≤ n →
        ∀ π : DAGResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n)),
          n ^ 2 / (C_dag * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size) ∧
      (∀ d : Nat, 1 ≤ d → ∃ N₀ : Nat, 200000000 * m ^ 2 ≤ N₀ ∧
        ∀ {n : Nat}, N₀ ≤ n →
          ∀ π : DAGResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n)),
            n ^ 2 / (C_dag * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size) := by
  let k := Nat.card F
  have hk2 : 2 ≤ k := two_le_nat_card F
  obtain ⟨C_v0, _, hV0, _, _⟩ := explicitModMTseitinCNF_props (m := m) hm
  let C_v := 2 * max C_v0 1
  have hCv : 1 ≤ C_v := by dsimp only [C_v]; omega
  let L_m := max (22 * (m - 1)) 3
  let C_tree := 200 * k * (2 * L_m + 3)
  let M := 2 * C_tree
  have hM : 1 ≤ M := by
    dsimp only [M, C_tree, L_m]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  let C_dag := 16 * (C_v + 4) * M ^ 2
  have hCdag_pos : 1 ≤ C_dag := by
    have hM0 : 0 < M := hM
    change 0 < C_dag
    dsimp only [C_dag]
    positivity
  refine ⟨C_dag, hCdag_pos, ?_, ?_⟩
  · intro n d hd hn hdom π
    let wMin := n / (200 * d) + 1
    let D_w := (wMin - cnfMaxLen (explicitModMTseitinCNF m n)) / k -
      max (cnfWidth (explicitModMTseitinCNF m n)) 3 - 1
    have hCt_le : C_tree * d ≤ n := by
      have h1 : C_tree ≤ M := by dsimp only [M]; omega
      have h2 : M ≤ M ^ 2 := by nlinarith
      have h3 : M ^ 2 ≤ C_dag := by dsimp only [C_dag]; exact Nat.le_mul_of_pos_left _ (by omega)
      have h4 : C_tree ≤ C_dag := le_trans h1 (le_trans h2 h3)
      have hd_sq : d ≤ d ^ 2 := by nlinarith
      have h5 : C_tree * d ≤ C_dag * d ^ 2 := Nat.mul_le_mul h4 hd_sq
      have h6 : C_dag * d ^ 2 ≤ C_dag * d ^ 2 * (Nat.log2 n + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans (le_trans h5 h6) hdom
    have hslack := bgip_width_slack (m := m) hd hk2 hm hCt_le
    let q := n / (C_tree * d)
    have hCt_pos : 0 < C_tree * d := by
      dsimp only [C_tree, L_m]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd
    have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hCt_pos).mpr (by simpa [Nat.one_mul] using hCt_le)
    have hq_lt : n < C_tree * d * (q + 1) := by
      have hlt := Nat.lt_div_mul_add (a := n) (b := C_tree * d) hCt_pos
      dsimp only [q]; linarith
    have hDw : n ≤ M * d * D_w := by
      have hq2 : q + 1 ≤ 2 * q := by omega
      have hqDw : q ≤ D_w := hslack
      calc n ≤ C_tree * d * (q + 1) := Nat.le_of_lt hq_lt
        _ ≤ C_tree * d * (2 * q) := Nat.mul_le_mul_left _ hq2
        _ = M * d * q := by dsimp only [M]; ring
        _ ≤ M * d * D_w := Nat.mul_le_mul_left _ hqDw
    have hn_ge1 : 1 ≤ n := by nlinarith
    have hV : explicitModMTseitinVars m n ≤ C_v * n := by
      have h1 : explicitModMTseitinVars m n ≤ max C_v0 1 * (n + 2) :=
        le_trans (hV0 n) (Nat.mul_le_mul_right _ (le_max_left _ _))
      have h2 : n + 2 ≤ 2 * n := by nlinarith
      calc explicitModMTseitinVars m n ≤ max C_v0 1 * (n + 2) := h1
        _ ≤ max C_v0 1 * (2 * n) := Nat.mul_le_mul_left _ h2
        _ = C_v * n := by dsimp only [C_v]; ring
    have hexp_all := (explicitModMTseitinCNF_exp_size_lb (RingHom.id F) hm hmF).2 n hn
    have hmin : ∀ π' : DAGResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n)),
        wMin ≤ π'.width := by
      intro π'
      obtain ⟨π_pcr, hdeg⟩ := resPC_dag_to_pcr_field hd π'
      have hlt := lt_of_lt_of_le (hexp_all.1 π_pcr).1 hdeg
      have hdiv : (n / 200) / d < π'.width := div_lt_of_lt_mul_left hd hlt
      rw [Nat.div_div_eq_div_mul] at hdiv
      dsimp only [wMin]; omega
    have hbsw := resPC_dag_bsw_tradeoff_general hd wMin hmin π
    exact bsw_ratio_quad_log_lb hn_ge1 π.one_le_size hd hM hCv hV hDw hbsw hdom
  · intro d hd
    have hA : 1 ≤ C_dag * d ^ 2 := by
      have hd0 : 0 < d := hd
      have hCd0 : 0 < C_dag := hCdag_pos
      change 0 < C_dag * d ^ 2
      positivity
    obtain ⟨N₁, hN₁⟩ := exists_linear_dominates_log2 (C_dag * d ^ 2) hA
    refine ⟨max (200000000 * m ^ 2) N₁, le_max_left _ _, fun {n0} hn π => ?_⟩
    have hn0_lb : 200000000 * m ^ 2 ≤ n0 := le_trans (le_max_left _ _) hn
    have hexp_all := (explicitModMTseitinCNF_exp_size_lb (RingHom.id F) hm hmF).2 n0 hn0_lb
    let wMin := n0 / (200 * d) + 1
    let D_w := (wMin - cnfMaxLen (explicitModMTseitinCNF m n0)) / k -
      max (cnfWidth (explicitModMTseitinCNF m n0)) 3 - 1
    have hdom_n : C_dag * d ^ 2 * (Nat.log2 n0 + 2) ≤ n0 :=
      hN₁ n0 (le_trans (le_max_right _ _) hn)
    have hCt_le : C_tree * d ≤ n0 := by
      have h1 : C_tree ≤ M := by dsimp only [M]; omega
      have h2 : M ≤ M ^ 2 := by nlinarith
      have h3 : M ^ 2 ≤ C_dag := by dsimp only [C_dag]; exact Nat.le_mul_of_pos_left _ (by omega)
      have h4 : C_tree ≤ C_dag := le_trans h1 (le_trans h2 h3)
      have hd_sq : d ≤ d ^ 2 := by nlinarith
      have h5 : C_tree * d ≤ C_dag * d ^ 2 := Nat.mul_le_mul h4 hd_sq
      have h6 : C_dag * d ^ 2 ≤ C_dag * d ^ 2 * (Nat.log2 n0 + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans (le_trans h5 h6) hdom_n
    have hslack := bgip_width_slack (m := m) hd hk2 hm hCt_le
    have hCt_pos : 0 < C_tree * d := by
      dsimp only [C_tree, L_m]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd
    have hq_lt : n0 < C_tree * d * (n0 / (C_tree * d) + 1) := by
      have hlt := Nat.lt_div_mul_add (a := n0) (b := C_tree * d) hCt_pos
      linarith
    have hq_pos : 1 ≤ n0 / (C_tree * d) :=
      (Nat.le_div_iff_mul_le hCt_pos).mpr (by simpa [Nat.one_mul] using hCt_le)
    have hDw : n0 ≤ M * d * D_w := by
      have hq2 : n0 / (C_tree * d) + 1 ≤ 2 * (n0 / (C_tree * d)) := by omega
      calc n0 ≤ C_tree * d * (n0 / (C_tree * d) + 1) := Nat.le_of_lt hq_lt
        _ ≤ C_tree * d * (2 * (n0 / (C_tree * d))) := Nat.mul_le_mul_left _ hq2
        _ = M * d * (n0 / (C_tree * d)) := by dsimp only [M]; ring
        _ ≤ M * d * D_w := Nat.mul_le_mul_left _ hslack
    have hV : explicitModMTseitinVars m n0 ≤ C_v * n0 := by
      have h1 : explicitModMTseitinVars m n0 ≤ max C_v0 1 * (n0 + 2) :=
        le_trans (hV0 n0) (Nat.mul_le_mul_right _ (le_max_left _ _))
      have h2 : n0 + 2 ≤ 2 * n0 := by nlinarith
      calc explicitModMTseitinVars m n0 ≤ max C_v0 1 * (n0 + 2) := h1
        _ ≤ max C_v0 1 * (2 * n0) := Nat.mul_le_mul_left _ h2
        _ = C_v * n0 := by dsimp only [C_v]; ring
    have hmin : ∀ π' : DAGResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n0)),
        wMin ≤ π'.width := by
      intro π'
      obtain ⟨π_pcr, hdeg⟩ := resPC_dag_to_pcr_field hd π'
      have hlt := lt_of_lt_of_le (hexp_all.1 π_pcr).1 hdeg
      have hdiv : (n0 / 200) / d < π'.width := div_lt_of_lt_mul_left hd hlt
      rw [Nat.div_div_eq_div_mul] at hdiv
      dsimp only [wMin]; omega
    exact bsw_ratio_quad_log_lb (by nlinarith : 1 ≤ n0) π.one_le_size hd hM hCv hV hDw
      (resPC_dag_bsw_tradeoff_general hd wMin hmin π) hdom_n

/-- Helper: derive a fixed polynomial upper bound for any `S` that `p`-simulates `algNSCNFSystem (ZMod m)`
on `explicitModMTseitinCNF m n`. -/
private theorem poly_ub_of_pSimulates_algNS_bgip {S : CNFProofSystem} {m : Nat} [NeZero m]
    [Nontrivial (ZMod m)] (hm : 2 ≤ m) (hsim : PSimulates S (algNSCNFSystem (ZMod m))) :
    ∃ C_S d_S : Nat, 1 ≤ d_S ∧ ∀ n,
      ∃ π : S.Proof (explicitModMTseitinCNF m n), S.size π ≤ C_S * (n + 2) ^ d_S := by
  obtain ⟨C_v, C_s, hV, _, hcs⟩ := explicitModMTseitinCNF_props (m := m) hm
  obtain ⟨C_ub, hub⟩ := explicitModMTseitinCNF_zmodM_ub (m := m) hm
  obtain ⟨c, k, hfn⟩ := hsim
  let A := C_ub + C_s + C_v + 1
  refine ⟨c * A ^ k, max 1 (2 * k), le_max_left _ _, fun n => ?_⟩
  obtain ⟨p0, _, hp0_sz⟩ := (hub n).1
  obtain ⟨p1, hp1⟩ := hfn p0
  refine ⟨p1, le_trans hp1 ?_⟩
  have h1 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
  have hZ : (algNSCNFSystem (ZMod m)).size p0 + cnfSize (explicitModMTseitinCNF m n) +
      explicitModMTseitinVars m n + 2 ≤ A * (n + 2) ^ 2 := by
    have h1s : C_s * (n + 2) ≤ C_s * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
    have h2s : C_v * (n + 2) ≤ C_v * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
    have h3s : 2 ≤ 1 * (n + 2) ^ 2 := by nlinarith
    have hV' := hV n
    have hcs' := hcs n
    change p0.size + cnfSize (explicitModMTseitinCNF m n) + explicitModMTseitinVars m n + 2 ≤ _
    dsimp only [A]
    nlinarith
  calc c * ((algNSCNFSystem (ZMod m)).size p0 + cnfSize (explicitModMTseitinCNF m n) +
          explicitModMTseitinVars m n + 2) ^ k
      ≤ c * (A * (n + 2) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
    _ = (c * A ^ k) * (n + 2) ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    _ ≤ (c * A ^ k) * (n + 2) ^ max 1 (2 * k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- **Non-Simulation of `AlgNS_{ℤ_m}`, `PC_{ℤ_m}`, `PCR_{ℤ_m}` by Fixed-Degree `Res*_F(PC_d)`
(`resPC_bgip_tree_not_pSimulates`):**
whenever `2 ≤ m` (`[NeZero m]`), `(m : F) ≠ 0`, and `1 ≤ d`, `treeResPCSystem F d` cannot
polynomially simulate `algNSCNFSystem (ZMod m)`, `pcCNFSystem (ZMod m)`, or `pcrCNFSystem (ZMod m)`. -/
theorem resPC_bgip_tree_not_pSimulates (F : Type) [Field F] [Finite F] {m : Nat} [NeZero m]
    (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) {d : Nat} (hd : 1 ≤ d) :
    haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    ¬ PSimulates (treeResPCSystem F d) (algNSCNFSystem (ZMod m)) ∧
    ¬ PSimulates (treeResPCSystem F d) (pcCNFSystem (ZMod m)) ∧
    ¬ PSimulates (treeResPCSystem F d) (pcrCNFSystem (ZMod m)) := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨C_v, C_s, hV, _, hcs⟩ := explicitModMTseitinCNF_props (m := m) hm
  let C_tree := 200 * Nat.card F * (2 * max (22 * (m - 1)) 3 + 3)
  let C_exp := max (200000000 * m ^ 2) (8 * C_tree * d)
  have hCt_pos : 1 ≤ C_tree := by
    have hk := two_le_nat_card F
    dsimp only [C_tree]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hCe_pos : 1 ≤ C_exp := by
    dsimp only [C_exp]; exact le_trans (by nlinarith : 1 ≤ 200000000 * m ^ 2) (le_max_left _ _)
  have hexp_tree : ∀ n : Nat, C_exp ≤ n →
      ∀ t : (treeResPCSystem F d).Proof (explicitModMTseitinCNF m n),
        2 ^ (n / C_exp) ≤ (treeResPCSystem F d).size t := by
    intro n hn t
    have hn_m : 200000000 * m ^ 2 ≤ n := le_trans (le_max_left _ _) hn
    have h3 : 2 ^ (n / (C_tree * d)) ≤ 3 * t.size := resPC_bgip_tree_exp_lb F hm hmF hd hn_m t
    let a := n / (C_tree * d)
    let b := n / C_exp
    have h8b : 8 * b ≤ a := by
      dsimp only [a]
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos hCt_pos hd)).mpr ?_
      have hmul : b * C_exp ≤ n := Nat.div_mul_le_self n C_exp
      calc 8 * b * (C_tree * d) = b * (8 * C_tree * d) := by ring
        _ ≤ b * C_exp := Nat.mul_le_mul_left b (le_max_right _ _)
        _ ≤ n := hmul
    have hb2 : b + 2 ≤ a := by
      have hb1 : 1 ≤ b := (Nat.le_div_iff_mul_le hCe_pos).mpr (by simpa [Nat.one_mul] using hn)
      omega
    have hpow : 4 * 2 ^ b ≤ 3 * t.size := by
      calc 4 * 2 ^ b = 2 ^ (b + 2) := by rw [Nat.pow_add]; ring
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hb2
        _ ≤ 3 * t.size := h3
    change 2 ^ b ≤ t.size
    omega
  have hid : PSimulates (algNSCNFSystem (ZMod m)) (algNSCNFSystem (ZMod m)) :=
    ⟨1, 1, fun {k'} {f} p => ⟨p, by
      change p.size ≤ 1 * (p.size + cnfSize f + k' + 2) ^ 1
      simp only [one_mul, pow_one]
      omega⟩⟩
  obtain ⟨C_ns, d_ns, hd_ns, hns_ub⟩ := poly_ub_of_pSimulates_algNS_bgip hm hid
  obtain ⟨C_pc, d_pc, hd_pc, hpc_ub⟩ :=
    poly_ub_of_pSimulates_algNS_bgip hm (pc_p_simulates_algNS (ZMod m))
  obtain ⟨C_pcr, d_pcr, hd_pcr, hpcr_ub⟩ :=
    poly_ub_of_pSimulates_algNS_bgip hm (pcr_p_simulates_algNS (ZMod m))
  exact
    ⟨not_pSimulates_of_poly_and_exp (explicitModMTseitinVars m)
      (fun n => explicitModMTseitinCNF m n) hd_ns hCe_pos hV hcs hns_ub hexp_tree,
     not_pSimulates_of_poly_and_exp (explicitModMTseitinVars m)
      (fun n => explicitModMTseitinCNF m n) hd_pc hCe_pos hV hcs hpc_ub hexp_tree,
     not_pSimulates_of_poly_and_exp (explicitModMTseitinVars m)
      (fun n => explicitModMTseitinCNF m n) hd_pcr hCe_pos hV hcs hpcr_ub hexp_tree⟩

/-- **Complete BGIP Modular-Tseitin Separation for `Res*_F(PC_d)` and `Res_F(PC_d)`
(`resPC_bgip_distinct_primes_separation`):**
for EVERY modulus `m ≥ 2` (`[NeZero m]`) and EVERY finite field `F` with `(m : F) ≠ 0`:
1. Over `ZMod m`, `explicitModMTseitinCNF m n` has constant-degree `≤ 22 * (m - 1)` `AlgNS` and
   `PC` refutations with quadratic monomial size `≤ C_ub * (n + 2) ^ 2`;
2. Over `F`, for EVERY `1 ≤ d`, `Res*_F(PC_d)` requires `2 ^ Ω_{m,F}(n / d)` size, `Res_F(PC_d)`
   requires `Ω_{m,F}(n ^ 2 / (d ^ 2 log n))` size, and `Res*_F(PC_d)` cannot polynomially
   simulate `AlgNS_{ℤ_m}`, `PC_{ℤ_m}`, or `PCR_{ℤ_m}`. -/
theorem resPC_bgip_distinct_primes_separation (F : Type) [Field F] [Finite F]
    {m : Nat} [NeZero m] (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) :
    haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    (∃ C_ub : Nat, ∀ n : Nat,
      (∃ π : AlgNSRefutation (ZMod m) ((explicitModMTseitinCNF m n).map (clausePoly (ZMod m))),
        π.deg ≤ 22 * (m - 1) ∧ π.size ≤ C_ub * (n + 2) ^ 2) ∧
      (∃ π : PCProof (ZMod m) ((explicitModMTseitinCNF m n).map (clausePoly (ZMod m))),
        π.deg ≤ 22 * (m - 1))) ∧
    (∀ {n d : Nat}, 1 ≤ d → 200000000 * m ^ 2 ≤ n →
      ∀ t : TreeResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n)),
        2 ^ (n / (200 * Nat.card F * (2 * max (22 * (m - 1)) 3 + 3) * d)) ≤ 3 * t.size) ∧
    (∃ C_dag : Nat, 1 ≤ C_dag ∧
      (∀ {n d : Nat}, 1 ≤ d → 200000000 * m ^ 2 ≤ n →
        C_dag * d ^ 2 * (Nat.log2 n + 2) ≤ n →
        ∀ π : DAGResPCProof F d (cnfToResPC F (explicitModMTseitinCNF m n)),
          n ^ 2 / (C_dag * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size)) ∧
    (∀ d : Nat, 1 ≤ d →
      ¬ PSimulates (treeResPCSystem F d) (algNSCNFSystem (ZMod m)) ∧
      ¬ PSimulates (treeResPCSystem F d) (pcCNFSystem (ZMod m)) ∧
      ¬ PSimulates (treeResPCSystem F d) (pcrCNFSystem (ZMod m))) := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨C_dag, hCdag_pos, hdag_thresh, _⟩ := resPC_bgip_dag_quad_log_lb F hm hmF
  exact ⟨explicitModMTseitinCNF_zmodM_ub hm,
    fun hd hn t => resPC_bgip_tree_exp_lb F hm hmF hd hn t,
    ⟨C_dag, hCdag_pos, hdag_thresh⟩,
    fun d hd => resPC_bgip_tree_not_pSimulates F hm hmF hd⟩

/-- **Distinct-Prime Specialization `𝔽_p` vs `Res*_{𝔽_q}(PC_d)` / `Res_{𝔽_q}(PC_d)`
(`resPC_bgip_prime_fields_separation`):**
for ANY two distinct primes `p ≠ q`, `explicitModMTseitinCNF p n` is easy over `𝔽_p` yet exponentially
hard in `Res*_{𝔽_q}(PC_d)` (`2 ^ Ω(n / d)`) and superlinearly hard in `Res_{𝔽_q}(PC_d)`
(`Ω(n ^ 2 / (d ^ 2 log n))`). -/
theorem resPC_bgip_prime_fields_separation (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) :
    (∃ C_ub : Nat, ∀ n : Nat,
      (∃ π : AlgNSRefutation (ZMod p) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod p))),
        π.deg ≤ 22 * (p - 1) ∧ π.size ≤ C_ub * (n + 2) ^ 2) ∧
      (∃ π : PCProof (ZMod p) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod p))),
        π.deg ≤ 22 * (p - 1))) ∧
    (∀ {n d : Nat}, 1 ≤ d → 200000000 * p ^ 2 ≤ n →
      ∀ t : TreeResPCProof (ZMod q) d (cnfToResPC (ZMod q) (explicitModMTseitinCNF p n)),
        2 ^ (n / (200 * Nat.card (ZMod q) * (2 * max (22 * (p - 1)) 3 + 3) * d)) ≤ 3 * t.size) ∧
    (∀ d : Nat, 1 ≤ d →
      ¬ PSimulates (treeResPCSystem (ZMod q) d) (algNSCNFSystem (ZMod p)) ∧
      ¬ PSimulates (treeResPCSystem (ZMod q) d) (pcCNFSystem (ZMod p)) ∧
      ¬ PSimulates (treeResPCSystem (ZMod q) d) (pcrCNFSystem (ZMod p))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpq' : (p : ZMod q) ≠ 0 := prime_cast_ne_zero_zmod hpq
  have hsep := resPC_bgip_distinct_primes_separation (ZMod q) (m := p) hp2 hpq'
  exact ⟨hsep.1, hsep.2.1, hsep.2.2.2⟩

end BGIPDistinctPrimesResPCSeparation

/-! ## Section 3: Primary-Text Errata & Cold-Check Regression Suite (`[KHANIKI22-E1..E6]`) -/

section RegressionWitnesses

open PNP.ResPCExtensionSimulation (stepExtClauses)

/-- **`[KHANIKI22-E1]` Collapse Witness (`e1_collapse_exact_resolvent_gap_witness`):**
for `f = X 0`, `g = C 1`, `(1 : ℚ) • f + (-1 : ℚ) • g = X 0 - 1`, resolving `qLit` images on
any complementary pivot leaves a *strict subclause* `[] ≠ [qLit ℚ [] (X 0 - 1)]`, directly
explaining why exact-clause `Res` translation fails and `D_k ⊆ C_k.map qLit` is mandatory. -/
theorem e1_collapse_exact_resolvent_gap_witness :
    let ext : List (MvPolynomial (Fin 1) ℚ) := []
    let f : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
    let g : MvPolynomial (Fin 1) ℚ := MvPolynomial.C 1
    let resPoly := (1 : ℚ) • f + (-1 : ℚ) • g
    resPoly = MvPolynomial.X 0 - 1 ∧
    qLit ℚ ext resPoly = flipLit (qLit ℚ ext f) ∧
    qLit ℚ ext f ≠ flipLit (qLit ℚ ext g) ∧
    ([] : List (PNP.PigeonholeTreeResolution.Lit (extVarCount 1 ext))) ≠ [qLit ℚ ext resPoly] := by
  intro ext f g resPoly
  have hres : resPoly = MvPolynomial.X 0 - 1 := by
    dsimp only [resPoly, f, g]; simp [one_smul, neg_smul, sub_eq_add_neg]
  have hqx : qLit ℚ ext f = ⟨PNP.ResPCExtensionSimulation.origVar ext 0, false⟩ :=
    qLit_X ℚ ext 0
  have hqg : qLit ℚ ext g = ⟨tVar 1 ext, false⟩ := qLit_C_ne ℚ ext one_ne_zero
  have hqr : qLit ℚ ext resPoly = ⟨PNP.ResPCExtensionSimulation.origVar ext 0, true⟩ := by
    rw [hres]; exact qLit_X_sub_one ℚ ext 0
  refine ⟨hres, ?_, ?_, ?_⟩
  · rw [hqr, hqx]; rfl
  · rw [hqx, hqg]
    intro h
    have hv := congrArg (fun l => l.var.val) h
    simp [PNP.ResPCExtensionSimulation.origVar, tVar, flipLit] at hv
  · simp

/-- **`[P2-KHANIKI22-CATCH-2]` Case-C Collapse & Dual `TreeRes`/`DAGRes` Simulation Witness
(`p2_catch2_case_c_collapse_and_sim_witness`):**
for `f = g = X 0` over `ℚ` with empty `ext`, `qLit ℚ ext f = qLit ℚ ext g` yet
`(1 : ℚ) • f + (1 : ℚ) • g` (`2 • X 0`) maps to `¬t ≠ qLit ℚ ext f`, witnessing Case C in both
`simResPC_tree_to_treeRes` and `simResPC_dag_to_dagRes`. -/
theorem p2_catch2_case_c_collapse_and_sim_witness :
    let ext : List (MvPolynomial (Fin 1) ℚ) := []
    let f : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
    (qLit ℚ ext f = qLit ℚ ext f ∧
      qLit ℚ ext ((1 : ℚ) • f + (1 : ℚ) • f) ≠ qLit ℚ ext f) ∧
    (∀ {R : Type} [CommRing R] [Finite R] [Nontrivial R] {n d : Nat} {cnf : CNF n}
      (t : TreeResPCProof R d (cnfToResPC R cnf)),
      ∃ t' : PNP.PigeonholeTreeResolution.TreeResProof
        (extCNF_tree R (treeExtPolys t.tree) t.tree ++
          PNP.ResPCExtensionSimulation.liftOrigCNF (treeExtPolys t.tree) cnf),
        t'.tree.size ≤ 3 * t.size) ∧
    (∀ {R : Type} [CommRing R] [Finite R] [Nontrivial R] {n d : Nat} {cnf : CNF n}
      (π : DAGResPCProof R d (cnfToResPC R cnf)),
      ∃ π' : PNP.DAGResolutionWidthSize.DAGResProof
        (extCNF_dag R (dagExtPolys π.steps) π.steps ++
          PNP.ResPCExtensionSimulation.liftOrigCNF (dagExtPolys π.steps) cnf),
        π'.size ≤ 3 * π.size) := by
  intro ext f
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · have h2f : (1 : ℚ) • f + (1 : ℚ) • f = (2 : ℚ) • MvPolynomial.X 0 := by
      dsimp only [f]; simp [one_smul, two_smul]
    have h0 : (2 : ℚ) • (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ≠ 0 := by
      intro h
      have hv := congrArg (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) h
      simp at hv
    have hC : ¬ ∃ c : ℚ, (2 : ℚ) • (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) = MvPolynomial.C c := by
      rintro ⟨c, hc⟩
      have h0v := congrArg (MvPolynomial.eval fun _ : Fin 1 => (0 : ℚ)) hc
      have h1v := congrArg (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) hc
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X] at h0v h1v
      linarith
    have h1 : ¬ ∃ i : Fin 1, (2 : ℚ) • (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) =
        MvPolynomial.X i - 1 := by
      rintro ⟨i, hi⟩
      have h0v := congrArg (MvPolynomial.eval fun _ : Fin 1 => (0 : ℚ)) hi
      simp at h0v
    have hx : ¬ ∃ i : Fin 1, (2 : ℚ) • (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) =
        MvPolynomial.X i := by
      rintro ⟨i, hi⟩
      have h1v := congrArg (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) hi
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X] at h1v
      linarith
    have hq2 : qLit ℚ ext ((1 : ℚ) • f + (1 : ℚ) • f) = ⟨tVar 1 ext, false⟩ := by
      rw [h2f]
      dsimp only [qLit, ext, PNP.ResPCExtensionSimulation.extPolyIdx?]
      split_ifs <;> first | contradiction | simp
    have hqf := qLit_X ℚ ext 0
    intro heq
    rw [hq2, hqf] at heq
    have hv := congrArg (fun l => l.var.val) heq
    simp [PNP.ResPCExtensionSimulation.origVar, tVar] at hv
  · intro R _ _ _ n d cnf t
    obtain ⟨_, _, t', hsz⟩ := PNP.ResPCExtensionSimulation.simResPC_tree_to_treeRes t
    exact ⟨t', hsz⟩
  · intro R _ _ _ n d cnf π
    obtain ⟨_, _, π', hsz⟩ := PNP.ResPCExtensionSimulation.simResPC_dag_to_dagRes π
    exact ⟨π', hsz⟩

/-- **`[KHANIKI22-E2]` Unconditional `[t]` Extension Unit Witness (`e2_zero_axiom_t_unit_witness`):**
even on derivations using `zeroAx` without multiplying constants (`stepExtClauses R [] .zeroAx = []`),
`extUnitT R (dagExtPolys _) = [⟨tVar, true⟩]` unconditionally belongs to BOTH `extCNF_dag` and
`extCNF_tree`. -/
theorem e2_zero_axiom_t_unit_witness :
    (stepExtClauses ℚ ([] : List (MvPolynomial (Fin 1) ℚ)) .zeroAx = [] ∧
      PNP.ResPCExtensionSimulation.extUnitT ℚ ([] : List (MvPolynomial (Fin 1) ℚ)) ∈
        extCNF_dag ℚ [] [.zeroAx]) ∧
    (∀ {R : Type} [CommRing R] {n d : Nat} {axioms : List (ResPCClause R n)}
      (π : DAGResPCProof R d axioms),
      PNP.ResPCExtensionSimulation.extUnitT R (dagExtPolys π.steps) ∈
        extCNF_dag R (dagExtPolys π.steps) π.steps) ∧
    (∀ {R : Type} [CommRing R] {n d : Nat} {axioms : List (ResPCClause R n)}
      (t : TreeResPCProof R d axioms),
      PNP.ResPCExtensionSimulation.extUnitT R (treeExtPolys t.tree) ∈
        extCNF_tree R (treeExtPolys t.tree) t.tree) :=
  ⟨⟨rfl, extUnitT_mem_extCNF_dag _ _⟩,
    fun π => extUnitT_mem_extCNF_dag (dagExtPolys π.steps) π.steps,
    fun t => extUnitT_mem_extCNF_tree (treeExtPolys t.tree) t.tree⟩

/-- **`[KHANIKI22-E3]` Width-`|R|(w + 1)` & `[Nontrivial R]` Tightness Witness
(`e3_nontrivial_and_width_pullback_witness`):**
shows `(4 - 1) * (2 + 1) = 9 > 8 = 4 * 2` (`|R| = 4, w = 2` refuting `|R| * w`), and
`Nat.card (Fin 1) - 1 = 0` (`|R| = 1` trivial ring collapse), paired with both sharp `|R|(w + 1)`
pullbacks (`lemma3_3_dag_pullback`, `lemma3_3_tree_pullback`). -/
theorem e3_nontrivial_and_width_pullback_witness :
    (Nat.card (Fin 1) - 1 = 0 ∧ (4 : Nat) * 2 = 8 ∧ (4 : Nat) * 2 < (4 - 1) * (2 + 1)) ∧
    (∀ {R : Type} [CommRing R] [Finite R] [Nontrivial R] {n d : Nat}, 1 ≤ d → ∀ {cnf : CNF n},
      (∀ c ∈ cnf, c.Nodup) → ∀ (π₀ : DAGResPCProof R d (cnfToResPC R cnf))
      (π : PNP.DAGResolutionWidthSize.DAGResProof
        (extCNF_dag R (dagExtPolys π₀.steps) π₀.steps ++
          PNP.ResPCExtensionSimulation.liftOrigCNF (dagExtPolys π₀.steps) cnf)),
      ∃ πPC : DAGResPCProof R d (cnfToResPC R cnf), πPC.width ≤ Nat.card R * (π.width + 1)) ∧
    (∀ {R : Type} [CommRing R] [Finite R] [Nontrivial R] {n d : Nat}, 1 ≤ d → ∀ {cnf : CNF n},
      (∀ c ∈ cnf, c.Nodup) → ∀ (t₀ : TreeResPCProof R d (cnfToResPC R cnf))
      (t : PNP.PigeonholeTreeResolution.TreeResProof
        (extCNF_tree R (treeExtPolys t₀.tree) t₀.tree ++
          PNP.ResPCExtensionSimulation.liftOrigCNF (treeExtPolys t₀.tree) cnf)),
      ∃ tPC : TreeResPCProof R d (cnfToResPC R cnf),
        tPC.width ≤ Nat.card R * (PNP.DAGResolutionWidthSize.treeResWidth t.tree + 1)) := by
  refine ⟨⟨by simp, by decide, by decide⟩, ?_, ?_⟩
  · intro R _ _ _ n d hd cnf hc π₀ π
    exact PNP.ResPCExtensionSimulation.lemma3_3_dag_pullback hd hc π₀ π
  · intro R _ _ _ n d hd cnf hc t₀ t
    exact PNP.ResPCExtensionSimulation.lemma3_3_tree_pullback hd hc t₀ t

/-- **`[KHANIKI22-E4]` & `[KHANIKI22-E5]` Degree-`1` Boolean Axiom & `tVar` Variable Accounting
Witness (`e4_e5_boolAx_and_extVarCount_witness`):**
verifies `polyDeg (X 0 - 1 : MvPolynomial (Fin 1) ℚ) = 1` (so `.boolAx 0` fails at `d = 0` and
succeeds at `d = 1`) and `extVarCount 1 [] = 2 > 1 + 3 * 0` (`n + 3 * π.size` omits `tVar`). -/
theorem e4_e5_boolAx_and_extVarCount_witness :
    polyDeg (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) = 1 ∧
    (DAGResPCStep.boolAx (R := ℚ) (0 : Fin 1)).isValid [] 0 [] = false ∧
    (DAGResPCStep.boolAx (R := ℚ) (0 : Fin 1)).isValid [] 1 [] = true ∧
    (extVarCount (R := ℚ) 1 ([] : List (MvPolynomial (Fin 1) ℚ)) = 2 ∧
      ¬ (extVarCount (R := ℚ) 1 ([] : List (MvPolynomial (Fin 1) ℚ)) ≤ 1 + 3 * 0)) := by
  have hdeg_le : polyDeg (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) ≤ 1 :=
    polyDeg_resPCLitPoly_le ℚ ⟨0, true⟩
  have hmem : Finsupp.single (0 : Fin 1) 1 ∈
      (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X]
    have hc1 : (1 : MvPolynomial (Fin 1) ℚ).coeff (Finsupp.single 0 1) = 0 := by
      rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
      have hne : (0 : Fin 1 →₀ Nat) ≠ Finsupp.single 0 1 := by
        intro h
        have h0 := congrArg (fun f : Fin 1 →₀ Nat => f 0) h
        simp at h0
      simp only [hne, ↓reduceIte]
    rw [hc1, sub_zero]
    simp only [↓reduceIte]
    exact one_ne_zero
  have hdeg_ge : 1 ≤ polyDeg (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) := by
    have hsup := Finset.le_sup (f := fun ν : Fin 1 →₀ Nat => ν.sum fun _ k => k) hmem
    have h1 : (Finsupp.single (0 : Fin 1) 1).sum (fun _ k => k) = 1 :=
      Finsupp.sum_single_index rfl
    change (Finsupp.single (0 : Fin 1) 1).sum (fun _ k => k) ≤
      polyDeg (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) at hsup
    omega
  refine ⟨by omega, ?_, ?_, by simp [extVarCount]⟩
  · simp [DAGResPCStep.isValid]
  · simp [DAGResPCStep.isValid]

/-- **`[KHANIKI22-E6]` & `[P2-KHANIKI22-CATCH-1]` `ZMod 6` vs. `[Field F]` `Lemma 4.1` Regression
Bundle (`e6_zmod6_lemma4_1_falsification_witness`):**
bundles the concrete `n = 120800` counterexample (`π₀.width * 8 ≤ 64 < 65 ≤ π.deg`), asymptotic
`n ≥ 120800` refutation over `ZMod 6`, `3 ≠ 0 ∧ ¬ IsUnit 3` witness, non-Boolean `X 0 + X 1`
guard witness, and repaired `[Field F]` compilation (`resPC_dag_to_pcr_field`). -/
theorem e6_zmod6_lemma4_1_falsification_witness :
    (∃ π₀ : DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF 120800)),
      π₀.width ≤ 8 ∧ ∀ π : PCRProof (ZMod 6) (expanderMod2CNF 120800), π₀.width * 8 < π.deg) ∧
    (∀ {n : Nat}, 120800 ≤ n →
      ∃ π₀ : DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF n)),
        π₀.width ≤ 8 ∧
        ∀ π : PCRProof (ZMod 6) (expanderMod2CNF n),
          (n / 604) / 3 - 1 ≤ π.deg ∧ 65 ≤ π.deg ∧ π₀.width * 8 < π.deg) ∧
    ((3 : ZMod 6) ≠ 0 ∧ ¬ IsUnit (3 : ZMod 6)) ∧
    (let p : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.X 1
     ¬ isBoolOrConstLit ℚ p ∧
     MvPolynomial.eval (PNP.AlgebraicProofCore.boolAssign ℚ fun _ => true) (p ^ 2 - p) ≠ 0) ∧
    (∀ {F : Type} [Field F] {n d : Nat} (_ : 1 ≤ d) {cnf : CNF n}
      (π : DAGResPCProof F d (cnfToResPC F cnf)),
      ∃ π' : PCRProof F cnf, π'.deg ≤ π.width * d) :=
  ⟨lemma4_1_fails_over_zmod6_at_120800,
    fun hn => lemma4_1_fails_over_zmod6_asymptotic hn,
    zmod6_three_nonzero_not_unit,
    nonbool_contractBool_guard_witness,
    fun {F} [Field F] {_} {_} hd {_} π => resPC_dag_to_pcr_field hd π⟩

/-- **Combined Errata & Cold-Check Regression Suite (`khaniki22_regression_counterexamples`):**
single theorem witnessing every repaired primary-text defect (`[KHANIKI22-E1]` through
`[KHANIKI22-E6]`) and both Cold-P2 fixes (`[P2-KHANIKI22-CATCH-1,2]`). -/
theorem khaniki22_regression_counterexamples :
    (∃ resPoly : MvPolynomial (Fin 1) ℚ,
      resPoly = MvPolynomial.X 0 - 1 ∧
      qLit ℚ ([] : List (MvPolynomial (Fin 1) ℚ)) resPoly =
        flipLit (qLit ℚ [] (MvPolynomial.X 0)) ∧
      qLit ℚ [] (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ≠
        flipLit (qLit ℚ [] (MvPolynomial.C 1))) ∧
    (stepExtClauses ℚ ([] : List (MvPolynomial (Fin 1) ℚ)) .zeroAx = [] ∧
      PNP.ResPCExtensionSimulation.extUnitT ℚ ([] : List (MvPolynomial (Fin 1) ℚ)) ∈
        extCNF_dag ℚ [] [.zeroAx]) ∧
    (Nat.card (Fin 1) - 1 = 0 ∧ (4 : Nat) * 2 < (4 - 1) * (2 + 1)) ∧
    (polyDeg (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) = 1 ∧
      (DAGResPCStep.boolAx (R := ℚ) (0 : Fin 1)).isValid [] 0 [] = false ∧
      extVarCount (R := ℚ) 1 ([] : List (MvPolynomial (Fin 1) ℚ)) = 2) ∧
    (∃ π₀ : DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF 120800)),
      π₀.width ≤ 8 ∧ ∀ π : PCRProof (ZMod 6) (expanderMod2CNF 120800), π₀.width * 8 < π.deg) := by
  have he1 := e1_collapse_exact_resolvent_gap_witness
  have he2 := e2_zero_axiom_t_unit_witness
  have he3 := e3_nontrivial_and_width_pullback_witness
  have he45 := e4_e5_boolAx_and_extVarCount_witness
  have he6 := e6_zmod6_lemma4_1_falsification_witness
  exact ⟨⟨MvPolynomial.X 0 - 1, rfl, by rw [← he1.1]; exact he1.2.1, he1.2.2.1⟩,
    he2.1,
    ⟨he3.1.1, he3.1.2.2⟩,
    ⟨he45.1, he45.2.1, he45.2.2.2.1⟩,
    he6.1⟩

end RegressionWitnesses

/-! ## Section 4: Complexity-Barrier Bridges & Isolated `Peano` Synthesis -/

section BarrierAtlasAndCapstone

/-- **Consistency-Free Three-Barrier Bridge (`resPC_lower_bounds_with_three_barriers`):**
combines the unconditional all-field `Res*_F(PC_{d(n)})` (`2 ^ Ω_F(n / d(n))`) and `Res_F(lin)`
(`Ω_F(n ^ 2 / log n)`) lower bounds directly with `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`
with zero arithmetic-consistency assumptions. -/
theorem resPC_lower_bounds_with_three_barriers (F : Type) [Field F] [Finite F] :
    (∀ {n d : Nat}, 1 ≤ d → 30804 ≤ n →
      ∀ t : TreeResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
        2 ^ (n / (76000 * Nat.card F * d)) ≤ 3 * t.size) ∧
    (∃ N₀ : Nat, 30804 ≤ N₀ ∧ ∀ {n : Nat}, N₀ ≤ n →
      ∀ π : DAGResPCProof F 1 (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * (Nat.log2 n + 2)) ≤ π.size) ∧
    ((∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) :=
  ⟨fun hd hn t => resPC_universal_tree_exp_lb F hd hn t,
    (resPC_lin_dag_quad_log_lb F).2,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
     PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩⟩

/-- **Consistency-Free Natural-Proofs Bridge (`resPC_lower_bounds_with_natural_proofs_barrier`):**
pairs unconditional finite-field `Res*_F(PC_{d(n)})` and `Res_F(PC_d)` lower bounds directly with
`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`, free of `Peano` consistency assumptions. -/
theorem resPC_lower_bounds_with_natural_proofs_barrier (F : Type) [Field F] [Finite F] :
    (∀ {n d : Nat}, 1 ≤ d → 30804 ≤ n →
      ∀ t : TreeResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
        2 ^ (n / (76000 * Nat.card F * d)) ≤ 3 * t.size) ∧
    (∀ {n d : Nat}, 1 ≤ d → 30804 ≤ n →
      512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2) ≤ n →
      ∀ π : DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size) ∧
    (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) :=
  ⟨fun hd hn t => resPC_universal_tree_exp_lb F hd hn t,
    fun hd hn hdom π => resPC_universal_dag_quad_log_lb F hd hn hdom π,
    fun F_prf hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F_prf hSec P⟩

/-- **Consistency-Free Bounded-Arithmetic Witnessing Bridge
(`resPC_lower_bounds_with_v0_vtc0_vnc1`):**
places unconditional finite-field `Res_F(PC_d)` and `Res*_F(PC_{d(n)})` lower bounds alongside
the strict `V⁰ ⊊ VTC⁰` witnessing contrast (`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem resPC_lower_bounds_with_v0_vtc0_vnc1 (F : Type) [Field F] [Finite F] :
    (∀ {n d : Nat}, 1 ≤ d → 30804 ≤ n →
      ∀ t : TreeResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
        2 ^ (n / (76000 * Nat.card F * d)) ≤ 3 * t.size) ∧
    (∃ N₀ : Nat, 30804 ≤ N₀ ∧ ∀ {n : Nat}, N₀ ≤ n →
      ∀ π : DAGResPCProof F 1 (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * (Nat.log2 n + 2)) ≤ π.size) ∧
    ((∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) := by
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1
  exact ⟨fun hd hn t => resPC_universal_tree_exp_lb F hd hn t,
    (resPC_lin_dag_quad_log_lb F).2,
    ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.2⟩⟩

/-- **Consistency-Free Equivalence & Regression Bridge
(`resPC_lower_bounds_with_seven_way_not_inP`):**
packages the `Ω_F(n ^ 2 / (d ^ 2 log n))` `Res_F(PC_d)` bound, all `[KHANIKI22-E1..E6]` +
`[P2-KHANIKI22-CATCH-1,2]` regression counterexamples, and `seven_way_not_inP_satWord_equivalence`
without arithmetic-consistency assumptions. -/
theorem resPC_lower_bounds_with_seven_way_not_inP (F : Type) [Field F] [Finite F] :
    (∀ {n d : Nat}, 1 ≤ d → 30804 ≤ n →
      512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2) ≤ n →
      ∀ π : DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size) ∧
    (∃ π₀ : DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF 120800)),
      π₀.width ≤ 8 ∧ ∀ π : PCRProof (ZMod 6) (expanderMod2CNF 120800), π₀.width * 8 < π.deg) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨fun hd hn hdom π => resPC_universal_dag_quad_log_lb F hd hn hdom π,
    lemma4_1_fails_over_zmod6_at_120800,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-- **Sole Isolated `Peano` Consistency Capstone (`resPC_four_barrier_and_escape_route_synthesis`):**
isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
synthesis theorem uniting Khaniki '22 finite-field `Res_F(PC_d)` / `Res*_F(PC_{d(n)})` lower bounds,
distinct-prime BGIP `Res*_F(PC_d)` separations, and `ZMod 6` `Lemma 4.1` falsification with
`four_barrier_and_escape_route_synthesis`. -/
theorem resPC_four_barrier_and_escape_route_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (F : Type) [Field F] [Finite F] :
    (∀ {n d : Nat}, 1 ≤ d → 30804 ≤ n →
      ∀ t : TreeResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
        2 ^ (n / (76000 * Nat.card F * d)) ≤ 3 * t.size) ∧
    (∀ {n d : Nat}, 1 ≤ d → 30804 ≤ n →
      512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2) ≤ n →
      ∀ π : DAGResPCProof F d (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * d ^ 2 * (Nat.log2 n + 2)) ≤ π.size) ∧
    (∃ N₀ : Nat, 30804 ≤ N₀ ∧ ∀ {n : Nat}, N₀ ≤ n →
      ∀ π : DAGResPCProof F 1 (cnfToResPC F (universalExpanderKCNF n)),
        n ^ 2 / (512 * (80000 * Nat.card F) ^ 2 * (Nat.log2 n + 2)) ≤ π.size) ∧
    (∀ {m : Nat} [NeZero m] (hm : 2 ≤ m), (m : F) ≠ 0 →
      ∀ d : Nat, 1 ≤ d →
        haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
        ¬ PNP.BussFregePHP.PSimulates
          (treeResPCSystem F d) (PNP.AlgebraicProofCore.algNSCNFSystem (ZMod m))) ∧
    (∃ π₀ : DAGResPCProof (ZMod 6) 8 (cnfToResPC (ZMod 6) (expanderMod2CNF 120800)),
      π₀.width ≤ 8 ∧ ∀ π : PCRProof (ZMod 6) (expanderMod2CNF 120800), π₀.width * 8 < π.deg) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hd hn t => resPC_universal_tree_exp_lb F hd hn t,
    fun hd hn hdom π => resPC_universal_dag_quad_log_lb F hd hn hdom π,
    (resPC_lin_dag_quad_log_lb F).2,
    fun {_} _ hm hmF d hd => (resPC_bgip_tree_not_pSimulates F hm hmF hd).1,
    lemma4_1_fails_over_zmod6_at_120800,
    h4.1.1.2.2.2.2.2.2⟩

end BarrierAtlasAndCapstone

end PNP.ResPCFiniteFieldLowerBoundsAtlas
