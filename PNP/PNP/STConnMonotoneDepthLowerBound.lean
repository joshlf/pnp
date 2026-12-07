/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.STConnMonotoneKWGameCore
import PNP.KWPathCutRoundElimination
import PNP.SemiMonotoneKRWComposition

/-!
# Unconditional `Ω(log² N)` Monotone Depth & `N^{Ω(log N)}` Size Bounds for `STCONN`

This module combines the monotone Karchmer–Wigderson Path–Cut duality
(`PNP.STConnMonotoneKWGameCore`), the Karchmer–Wigderson (*STOC 1988* / *SIAM J. Discrete
Math.* 3(2):255–265, 1990) round-elimination lower bound (`PNP.KWPathCutRoundElimination`),
and monotone Spira balancing (`PNP.SemiMonotoneKRWComposition`) to establish:

1. **Layered `s-t` Connectivity Lower Bounds (`layeredSTConn_monotone_formula_depth_lb`,
   `layeredSTConn_monotone_leafSize_lb`, `layeredSTConn_monotone_circuit_depth_lb`):**
   - For every `k ≥ 1` with `L = 2 ^ k` and `W = (2 ^ (k + 8)) ^ 5`, every monotone formula
     `φ` (and well-formed `MonotoneCircuit`) computing `layeredSTConn L W` requires depth
     `k * (k + 8) ≤ 2 * φ.depth` — i.e., `(Nat.log 2 (layeredNumVars L W)) ^ 2 ≤ 16562 * φ.depth` —
     and for `k ≥ 2`, monotone formula leaf size
     `(layeredNumVars L W) ^ (Nat.log 2 (layeredNumVars L W) / 215306) ≤ monoLeafSize φ`.

2. **General `N`-Vertex Directed & Undirected `s-t` Connectivity Lower Bounds (`Ω(log² N)` Depth
   and `N^{Ω(log N)}` Leaf Size for ALL `N ≥ 2 ^ 47` / `N ≥ 2 ^ 52`):**
   - Embedding `layeredSTConn (2 ^ k) ((2 ^ (k + 8)) ^ 5)` with `k = (Nat.log 2 N - 40) / 6`
     into `N`-vertex graphs yields unconditional lower bounds for **every** sufficiently large
     graph size `N`:
     - `stConn_monotone_formula_depth_lb`: `(Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth` for every
       `MonoFormula` computing `stConnFn N` (`2 ^ 47 ≤ N`), and analogously for `circuitDepth C`.
     - `undirSTConn_monotone_formula_depth_lb`: `(Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth` for every
       `MonoFormula` computing `undirSTConnFn N` (`2 ^ 47 ≤ N`), and analogously for `circuitDepth C`.
     - `stConn_monotone_leafSize_lb` & `undirSTConn_monotone_leafSize_lb`:
       `N ^ (Nat.log 2 N / 67626) ≤ monoLeafSize φ` for all `2 ^ 52 ≤ N`.

3. **Unconditional `mNC¹ ⊊ mNL ⊆ mNC²` Witnessed by Explicit `s-t` Connectivity:**
   - `stConn_not_in_mNC1`: `¬ InMonotoneNCLevel 1 stConnFamily`.
   - `undirSTConn_not_in_mNC1`: `¬ InMonotoneNCLevel 1 undirSTConnFamily`.
   - `stConn_separates_mNC1_from_mNL` and `undirSTConn_separates_mNC1_from_mNL`: explicit
     unconditional separation `mNC¹ ⊊ mNL ⊆ mNC²` witnessed by both directed and undirected
     `s-t` connectivity, matching Savitch's `O(log² N)` upper bound up to a constant factor.

## Related Mechanizations

- `cslib-community/cslib-frontier` (`Computability/Circuit/Monotone/KarchmerWigderson.lean`,
  `Computability/Circuit/Monotone/Formula.lean`) independently formalizes general monotone
  Karchmer–Wigderson duality definitions.
- Built on `PNP.STConnMonotoneKWGameCore`, `PNP.KWPathCutRoundElimination`,
  `PNP.SemiMonotoneKRWComposition`, and `PNP.MonotoneNCHierarchyCore`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.STConnMonotoneDepthLowerBound

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.MonotoneNCHierarchyCore
  (BoolFamily IsMonotoneFamily ComputesMonoFn circuitDepth InMonotoneNCLevel InMonotoneNL
    inMonotoneNL_subset_mNC2)
open PNP.SemiMonotoneKRWComposition (monoLeafSize monoLeafSize_pos mono_spira_balance)
open PNP.STConnMonotoneKWGameCore
  (stConnFn undirSTConnFn stConnFamily undirSTConnFamily
    stConnFamily_at_sq undirSTConnFamily_at_sq
    isMonotone_stConnFamily isMonotone_undirSTConnFamily
    stConnFamily_in_mNL undirSTConnFamily_in_mNL
    stConnFamily_in_mNC2 undirSTConnFamily_in_mNC2
    layeredNumVerts layeredNumVerts_ge_two layeredNumVars layeredSTConn
    mapProtocolOut mapProtocolOut_depth
    monotone_formula_depth_ge_pathCut_cc monotone_circuit_depth_ge_pathCut_cc
    stConn_monoFormula_to_dirPathCut undirSTConn_monoFormula_to_undirPathCut
    stConn_monotoneCircuit_to_dirPathCut undirSTConn_monotoneCircuit_to_undirPathCut)
open PNP.KWPathCutRoundElimination
  (kw_pathCut_omega_log_sq)
open PNP.PyramidPebblingAndDARTCore (BinCommProtocol)
open PNP.TreeCPDensityCore (XDom YDom)

/-! ## Section 1: Logarithmic Scaling & Leaf-Size Extraction Helpers -/

/-- Canonical width `W(k) = (2 ^ (k + 8)) ^ 5` used in the `Ω(log² N)` Path–Cut embedding. -/
def kwWidth (k : Nat) : Nat :=
  (2 ^ (k + 8)) ^ 5

/-- Canonical layered vertex count `N(k) = layeredNumVerts (2 ^ k) (kwWidth k)`. -/
def kwLayeredVerts (k : Nat) : Nat :=
  layeredNumVerts (2 ^ k) (kwWidth k)

private theorem kwWidth_eq_pow (k : Nat) : kwWidth k = 2 ^ (40 + 5 * k) := by
  dsimp only [kwWidth]
  rw [← Nat.pow_mul]
  exact congrArg (2 ^ ·) (by omega)

/-- Positivity `1 ≤ kwWidth k`. -/
theorem kwWidth_pos (k : Nat) : 1 ≤ kwWidth k := by
  rw [kwWidth_eq_pow]; exact Nat.pow_pos (by decide)

/-- Upper bound `kwLayeredVerts k ≤ 2 ^ (40 + 6 * k)`. -/
theorem kwLayeredVerts_le_pow (k : Nat) : kwLayeredVerts k ≤ 2 ^ (40 + 6 * k) := by
  dsimp only [kwLayeredVerts, layeredNumVerts]
  rw [kwWidth_eq_pow]
  have hpow2 : 2 ≤ 2 ^ (40 + 5 * k) := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ (40 + 5 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
  have hmul : (2 ^ k - 1) * 2 ^ (40 + 5 * k) + 2 ^ (40 + 5 * k) = 2 ^ k * 2 ^ (40 + 5 * k) := by
    calc (2 ^ k - 1) * 2 ^ (40 + 5 * k) + 2 ^ (40 + 5 * k)
        = (2 ^ k - 1) * 2 ^ (40 + 5 * k) + 1 * 2 ^ (40 + 5 * k) := by rw [Nat.one_mul]
      _ = ((2 ^ k - 1) + 1) * 2 ^ (40 + 5 * k) := (Nat.add_mul _ _ _).symm
      _ = 2 ^ k * 2 ^ (40 + 5 * k) := by rw [Nat.sub_add_cancel h1]
  have hsum : 2 ^ k * 2 ^ (40 + 5 * k) = 2 ^ (40 + 6 * k) := by
    rw [← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  omega

/-- Upper bound `layeredNumVars (2 ^ k) (kwWidth k) ≤ 2 ^ (80 + 11 * k)` for `1 ≤ k`. -/
theorem kwLayeredVars_le_pow (k : Nat) (hk : 1 ≤ k) :
    layeredNumVars (2 ^ k) (kwWidth k) ≤ 2 ^ (80 + 11 * k) := by
  dsimp only [layeredNumVars]
  rw [kwWidth_eq_pow]
  have hWsq : 2 ^ (40 + 5 * k) * 2 ^ (40 + 5 * k) = 2 ^ (80 + 10 * k) := by
    rw [← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  rw [hWsq]
  have h2pow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h1 : (2 ^ k - 2) * 2 ^ (80 + 10 * k) ≤ 2 ^ (80 + 11 * k) - 2 * 2 ^ (80 + 10 * k) := by
    have hmul : (2 ^ k - 2) * 2 ^ (80 + 10 * k) + 2 * 2 ^ (80 + 10 * k) =
        2 ^ k * 2 ^ (80 + 10 * k) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h2pow]
    have hsum : 2 ^ k * 2 ^ (80 + 10 * k) = 2 ^ (80 + 11 * k) := by
      rw [← Nat.pow_add]
      exact congrArg (2 ^ ·) (by omega)
    omega
  have h2 : 2 ^ (40 + 5 * k) ≤ 2 ^ (80 + 10 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 * 2 ^ (80 + 10 * k) ≤ 2 ^ (80 + 11 * k) := by
    have hmul : 2 * 2 ^ (80 + 10 * k) = 2 ^ (80 + 10 * k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hmul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Upper bound `Nat.log 2 n ≤ e` from `n ≤ 2 ^ e`. -/
theorem nat_log_le_of_le_pow {n e : Nat} (hn : n ≤ 2 ^ e) : Nat.log 2 n ≤ e := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le e
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    by_contra hgt
    have h1 : e + 1 ≤ Nat.log 2 n := by omega
    have h2 : 2 ^ (e + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) h1
    have h3 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
    have h4 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ e := Nat.pow_pos (by decide)
    omega

/-- From `k * (k + 8) ≤ 2 * ψ.depth` and `Nat.log 2 n ≤ C * k`, derive `n ^ (Nat.log 2 n / D) ≤ monoLeafSize φ`
via monotone Spira balancing (`mono_spira_balance`). -/
private theorem leafSize_lb_of_depth_lb {m n k C D : Nat}
    (hk2 : 2 ≤ k) (hn1 : 1 ≤ n) (hC1 : 1 ≤ C) (hlog_le : Nat.log 2 n ≤ C * k) (hD : 26 * C * C ≤ D)
    (φ : MonoFormula m)
    (hlb : ∀ ψ : MonoFormula m, (∀ z, ψ.eval z = φ.eval z) → k * (k + 8) ≤ 2 * ψ.depth) :
    n ^ (Nat.log 2 n / D) ≤ monoLeafSize φ := by
  obtain ⟨ψ, hev, hspira⟩ := mono_spira_balance φ
  have hψ := hlb ψ hev
  rw [Nat.log2_eq_log_two] at hspira
  have hsp2 : k * (k + 8) ≤ 8 * Nat.log 2 (monoLeafSize φ) + 10 := by omega
  have hk20 : 20 ≤ k * (k + 8) := by
    have : 2 * (2 + 8) ≤ k * (k + 8) := Nat.mul_le_mul hk2 (by omega)
    omega
  have hlog_ge2 : 2 ≤ Nat.log 2 (monoLeafSize φ) := by omega
  have hlog_leaf : k * (k + 8) ≤ 13 * Nat.log 2 (monoLeafSize φ) := by omega
  have hlog_sq : (Nat.log 2 n) ^ 2 ≤ (C * k) ^ 2 := Nat.pow_le_pow_left hlog_le 2
  have hCkk : (C * k) ^ 2 ≤ C * C * (k * (k + 8)) := by
    have hk_le : k * k ≤ k * (k + 8) := Nat.mul_le_mul_left k (by omega)
    calc (C * k) ^ 2 = C * C * (k * k) := by simp only [Nat.pow_two]; ring
      _ ≤ C * C * (k * (k + 8)) := Nat.mul_le_mul_left _ hk_le
  have h2log : 2 * (Nat.log 2 n) ^ 2 ≤ D * Nat.log 2 (monoLeafSize φ) := by
    calc 2 * (Nat.log 2 n) ^ 2 ≤ 2 * (C * k) ^ 2 := Nat.mul_le_mul_left 2 hlog_sq
      _ ≤ 2 * (C * C * (k * (k + 8))) := Nat.mul_le_mul_left 2 hCkk
      _ ≤ 2 * (C * C * (13 * Nat.log 2 (monoLeafSize φ))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hlog_leaf)
      _ = (26 * C * C) * Nat.log 2 (monoLeafSize φ) := by ring
      _ ≤ D * Nat.log 2 (monoLeafSize φ) := Nat.mul_le_mul_right _ hD
  let q := Nat.log 2 n / D
  have hDq : D * q ≤ Nat.log 2 n := Nat.mul_div_le (Nat.log 2 n) D
  have hn_lt : n < 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlog_n_le_sq : Nat.log 2 n ≤ (Nat.log 2 n) ^ 2 := by
    have : 1 ≤ Nat.log 2 n ∨ Nat.log 2 n = 0 := by omega
    rcases this with h1 | h0
    · rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ h1
    · simp [h0]
  have hpow_n_le : n ^ (Nat.log 2 n) ≤ 2 ^ (2 * (Nat.log 2 n) ^ 2) := by
    calc n ^ (Nat.log 2 n)
        ≤ (2 ^ (Nat.log 2 n + 1)) ^ (Nat.log 2 n) := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) _
      _ = 2 ^ ((Nat.log 2 n + 1) * Nat.log 2 n) := (Nat.pow_mul 2 _ _).symm
      _ ≤ 2 ^ (2 * (Nat.log 2 n) ^ 2) := by
          apply Nat.pow_le_pow_right (by decide)
          have hsq : (Nat.log 2 n + 1) * Nat.log 2 n = (Nat.log 2 n) ^ 2 + Nat.log 2 n := by
            simp only [Nat.pow_two]; ring
          omega
  have hpow_Dq : (n ^ q) ^ D ≤ (monoLeafSize φ) ^ D := by
    have hleaf_pow : 2 ^ Nat.log 2 (monoLeafSize φ) ≤ monoLeafSize φ :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt (monoLeafSize_pos φ))
    calc (n ^ q) ^ D = n ^ (D * q) := by rw [← Nat.pow_mul, Nat.mul_comm q D]
      _ ≤ n ^ (Nat.log 2 n) := Nat.pow_le_pow_right hn1 hDq
      _ ≤ 2 ^ (2 * (Nat.log 2 n) ^ 2) := hpow_n_le
      _ ≤ 2 ^ (D * Nat.log 2 (monoLeafSize φ)) := Nat.pow_le_pow_right (by decide) h2log
      _ = (2 ^ Nat.log 2 (monoLeafSize φ)) ^ D := by rw [← Nat.pow_mul, Nat.mul_comm D _]
      _ ≤ (monoLeafSize φ) ^ D := Nat.pow_le_pow_left hleaf_pow D
  have hDpos : 0 < D := by
    have h26 : 26 ≤ 26 * C * C := by nlinarith
    omega
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hDpos)).mp hpow_Dq

/-! ## Section 2: Layered `s-t` Connectivity `Ω(log² N)` & `N^{Ω(log N)}` Lower Bounds -/

/-- **Layered `s-t` Connectivity Depth Lower Bound (Explicit Parameter Form):**
For `k ≥ 1`, every `MonoFormula` computing `layeredSTConn (2 ^ k) (kwWidth k)` requires depth
`k * (k + 8) ≤ 2 * φ.depth`, and therefore `(Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k))) ^ 2 ≤ 16562 * φ.depth`. -/
theorem layeredSTConn_monotone_formula_depth_lb (k : Nat) (hk : 1 ≤ k)
    (φ : MonoFormula (layeredNumVars (2 ^ k) (kwWidth k)))
    (hcomp : ∀ z, φ.eval z = layeredSTConn (2 ^ k) (kwWidth k)
      (by have : 2 ≤ 2 ^ k := by calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
                                      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          exact this) (kwWidth_pos k) z) :
    k * (k + 8) ≤ 2 * φ.depth ∧
    (Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k))) ^ 2 ≤ 16562 * φ.depth := by
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨P, hPdep, hPsol⟩ :=
    monotone_formula_depth_ge_pathCut_cc hL (kwWidth_pos k) φ hcomp
  have hkw : k * (k + 8) ≤ 2 * P.depth :=
    kw_pathCut_omega_log_sq k hk P (PNP.STConnMonotoneKWGameCore.solvesDirPathCut_to_undir hPsol)
  have hdep_lb : k * (k + 8) ≤ 2 * φ.depth := by omega
  have hvars_le : layeredNumVars (2 ^ k) (kwWidth k) ≤ 2 ^ (80 + 11 * k) :=
    kwLayeredVars_le_pow k hk
  have hlog_le : Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k)) ≤ 91 * k := by
    have h1 := nat_log_le_of_le_pow hvars_le
    omega
  have hsq : (Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k))) ^ 2 ≤ 16562 * φ.depth := by
    have h1 : (Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k))) ^ 2 ≤ (91 * k) ^ 2 :=
      Nat.pow_le_pow_left hlog_le 2
    have h2 : (91 * k) ^ 2 ≤ 8281 * (k * (k + 8)) := by
      have : k * k ≤ k * (k + 8) := Nat.mul_le_mul_left k (by omega)
      calc (91 * k) ^ 2 = 8281 * (k * k) := by simp only [Nat.pow_two]; ring
        _ ≤ 8281 * (k * (k + 8)) := Nat.mul_le_mul_left 8281 this
    omega
  exact ⟨hdep_lb, hsq⟩

/-- **Layered `s-t` Connectivity Circuit DAG-Depth Lower Bound:**
Every well-formed `MonotoneCircuit` computing `layeredSTConn (2 ^ k) (kwWidth k)` satisfies
`k * (k + 8) ≤ 2 * circuitDepth C` and
`(Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k))) ^ 2 ≤ 16562 * circuitDepth C`. -/
theorem layeredSTConn_monotone_circuit_depth_lb (k : Nat) (hk : 1 ≤ k)
    (C : MonotoneCircuit (layeredNumVars (2 ^ k) (kwWidth k)))
    (hcomp : ComputesMonoFn C (layeredSTConn (2 ^ k) (kwWidth k)
      (by have : 2 ≤ 2 ^ k := by calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
                                      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          exact this) (kwWidth_pos k))) :
    k * (k + 8) ≤ 2 * circuitDepth C ∧
    (Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k))) ^ 2 ≤ 16562 * circuitDepth C := by
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨P, hPdep, hPsol⟩ :=
    monotone_circuit_depth_ge_pathCut_cc hL (kwWidth_pos k) C hcomp
  have hkw : k * (k + 8) ≤ 2 * P.depth :=
    kw_pathCut_omega_log_sq k hk P (PNP.STConnMonotoneKWGameCore.solvesDirPathCut_to_undir hPsol)
  have hdep_lb : k * (k + 8) ≤ 2 * circuitDepth C := by omega
  have hvars_le : layeredNumVars (2 ^ k) (kwWidth k) ≤ 2 ^ (80 + 11 * k) :=
    kwLayeredVars_le_pow k hk
  have hlog_le : Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k)) ≤ 91 * k := by
    have h1 := nat_log_le_of_le_pow hvars_le
    omega
  have hsq : (Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k))) ^ 2 ≤ 16562 * circuitDepth C := by
    have h1 : (Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k))) ^ 2 ≤ (91 * k) ^ 2 :=
      Nat.pow_le_pow_left hlog_le 2
    have h2 : (91 * k) ^ 2 ≤ 8281 * (k * (k + 8)) := by
      have : k * k ≤ k * (k + 8) := Nat.mul_le_mul_left k (by omega)
      calc (91 * k) ^ 2 = 8281 * (k * k) := by simp only [Nat.pow_two]; ring
        _ ≤ 8281 * (k * (k + 8)) := Nat.mul_le_mul_left 8281 this
    omega
  exact ⟨hdep_lb, hsq⟩

/-- **Layered `s-t` Connectivity `N^{Ω(log N)}` Monotone Formula Size Lower Bound:**
For every `k ≥ 2`, any `MonoFormula` computing `layeredSTConn (2 ^ k) (kwWidth k)` has leaf size
at least `n ^ (Nat.log 2 n / 215306)` where `n = layeredNumVars (2 ^ k) (kwWidth k)`. -/
theorem layeredSTConn_monotone_leafSize_lb (k : Nat) (hk : 2 ≤ k)
    (φ : MonoFormula (layeredNumVars (2 ^ k) (kwWidth k)))
    (hcomp : ∀ z, φ.eval z = layeredSTConn (2 ^ k) (kwWidth k)
      (by have : 2 ≤ 2 ^ k := by calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
                                      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          exact this) (kwWidth_pos k) z) :
    let n := layeredNumVars (2 ^ k) (kwWidth k)
    n ^ (Nat.log 2 n / 215306) ≤ monoLeafSize φ := by
  have hvars_pos : 1 ≤ layeredNumVars (2 ^ k) (kwWidth k) := by
    have := PNP.STConnMonotoneKWGameCore.layeredNumVars_pos (2 ^ k) (kwWidth k) (kwWidth_pos k)
    omega
  have hlog_le : Nat.log 2 (layeredNumVars (2 ^ k) (kwWidth k)) ≤ 91 * k := by
    have h1 := nat_log_le_of_le_pow (kwLayeredVars_le_pow k (by omega))
    omega
  refine leafSize_lb_of_depth_lb hk hvars_pos (by decide) hlog_le (by decide : 26 * 91 * 91 ≤ 215306) φ ?_
  intro ψ hψ
  exact (layeredSTConn_monotone_formula_depth_lb k (by omega) ψ
    (fun z => (hψ z).trans (hcomp z))).1

/-! ## Section 3: General `N`-Vertex Directed & Undirected `s-t` Connectivity Lower Bounds -/

/-- Given any `N ≥ 2 ^ 47`, choose scale `k = (Nat.log 2 N - 40) / 6 ≥ 1` so that
`kwLayeredVerts k ≤ N` and `Nat.log 2 N ≤ 51 * k`. -/
private theorem general_scale_of_ge_pow47 {N : Nat} (hN : 2 ^ 47 ≤ N) :
    let k := (Nat.log 2 N - 40) / 6
    1 ≤ k ∧ kwLayeredVerts k ≤ N ∧ Nat.log 2 N ≤ 51 * k := by
  have hlog47 : 47 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hN
  let k := (Nat.log 2 N - 40) / 6
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have h6k : 6 * k + 40 ≤ Nat.log 2 N := by dsimp only [k]; omega
  have hN_vert : kwLayeredVerts k ≤ N := by
    calc kwLayeredVerts k ≤ 2 ^ (40 + 6 * k) := kwLayeredVerts_le_pow k
      _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlog_ub : Nat.log 2 N ≤ 51 * k := by dsimp only [k]; omega
  exact ⟨hk1, hN_vert, hlog_ub⟩

/-- **Unconditional `Ω(log² N)` Monotone Formula Depth Lower Bound (Directed `s-t` Connectivity):**
For EVERY graph size `N ≥ 2 ^ 47`, every `MonoFormula` computing `stConnFn N` requires depth
satisfying **`(Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth`**. -/
theorem stConn_monotone_formula_depth_lb (N : Nat) (hN : 2 ^ 47 ≤ N)
    (φ : MonoFormula (N * N))
    (hcomp : ∀ z, φ.eval z = stConnFn N (by
      have : 2 ≤ 2 ^ 47 := by decide
      omega) z) :
    (Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth := by
  obtain ⟨hk1, hNvert, hlog_ub⟩ := general_scale_of_ge_pow47 hN
  let k := (Nat.log 2 N - 40) / 6
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
  obtain ⟨P, hPdep, _, hPsol⟩ :=
    stConn_monoFormula_to_dirPathCut hL (kwWidth_pos k) hNvert φ hcomp
  have hkw : k * (k + 8) ≤ 2 * (mapProtocolOut Prod.fst P).depth :=
    kw_pathCut_omega_log_sq k hk1 (mapProtocolOut Prod.fst P)
      (PNP.STConnMonotoneKWGameCore.solvesDirPathCut_to_undir hPsol)
  rw [mapProtocolOut_depth] at hkw
  have hsq : (Nat.log 2 N) ^ 2 ≤ (51 * k) ^ 2 := Nat.pow_le_pow_left hlog_ub 2
  have hkk : (51 * k) ^ 2 ≤ 2601 * (k * (k + 8)) := by
    have : k * k ≤ k * (k + 8) := Nat.mul_le_mul_left k (by omega)
    calc (51 * k) ^ 2 = 2601 * (k * k) := by simp only [Nat.pow_two]; ring
      _ ≤ 2601 * (k * (k + 8)) := Nat.mul_le_mul_left 2601 this
  have h1 := Nat.le_trans hkk
    (Nat.mul_le_mul_left 2601 (Nat.le_trans hkw (Nat.mul_le_mul_left 2 hPdep)))
  rw [← Nat.mul_assoc] at h1
  exact Nat.le_trans hsq h1

/-- **Unconditional `Ω(log² N)` Monotone Formula Depth Lower Bound (Undirected `s-t` Connectivity):**
For EVERY graph size `N ≥ 2 ^ 47`, every `MonoFormula` computing `undirSTConnFn N` requires depth
satisfying **`(Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth`**. -/
theorem undirSTConn_monotone_formula_depth_lb (N : Nat) (hN : 2 ^ 47 ≤ N)
    (φ : MonoFormula (N * N))
    (hcomp : ∀ z, φ.eval z = undirSTConnFn N (by
      have : 2 ≤ 2 ^ 47 := by decide
      omega) z) :
    (Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth := by
  obtain ⟨hk1, hNvert, hlog_ub⟩ := general_scale_of_ge_pow47 hN
  let k := (Nat.log 2 N - 40) / 6
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
  obtain ⟨P, hPdep, hPsol⟩ :=
    undirSTConn_monoFormula_to_undirPathCut hL (kwWidth_pos k) hNvert φ hcomp
  have hkw : k * (k + 8) ≤ 2 * P.depth := kw_pathCut_omega_log_sq k hk1 P hPsol
  have hsq : (Nat.log 2 N) ^ 2 ≤ (51 * k) ^ 2 := Nat.pow_le_pow_left hlog_ub 2
  have hkk : (51 * k) ^ 2 ≤ 2601 * (k * (k + 8)) := by
    have : k * k ≤ k * (k + 8) := Nat.mul_le_mul_left k (by omega)
    calc (51 * k) ^ 2 = 2601 * (k * k) := by simp only [Nat.pow_two]; ring
      _ ≤ 2601 * (k * (k + 8)) := Nat.mul_le_mul_left 2601 this
  omega

/-- **Unconditional `Ω(log² N)` Monotone Circuit DAG-Depth Lower Bound (Directed `s-t` Connectivity):**
For every `N ≥ 2 ^ 47`, every well-formed `MonotoneCircuit` computing `stConnFn N` satisfies
`(Nat.log 2 N) ^ 2 ≤ 5202 * circuitDepth C`. -/
theorem stConn_monotone_circuit_depth_lb (N : Nat) (hN : 2 ^ 47 ≤ N)
    (C : MonotoneCircuit (N * N))
    (hcomp : ComputesMonoFn C (stConnFn N (by
      have : 2 ≤ 2 ^ 47 := by decide
      omega))) :
    (Nat.log 2 N) ^ 2 ≤ 5202 * circuitDepth C := by
  obtain ⟨hk1, hNvert, hlog_ub⟩ := general_scale_of_ge_pow47 hN
  let k := (Nat.log 2 N - 40) / 6
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
  obtain ⟨P, hPdep, hPsol⟩ :=
    stConn_monotoneCircuit_to_dirPathCut hL (kwWidth_pos k) hNvert C hcomp
  have hkw : k * (k + 8) ≤ 2 * P.depth :=
    kw_pathCut_omega_log_sq k hk1 P (PNP.STConnMonotoneKWGameCore.solvesDirPathCut_to_undir hPsol)
  have hsq : (Nat.log 2 N) ^ 2 ≤ (51 * k) ^ 2 := Nat.pow_le_pow_left hlog_ub 2
  have hkk : (51 * k) ^ 2 ≤ 2601 * (k * (k + 8)) := by
    have : k * k ≤ k * (k + 8) := Nat.mul_le_mul_left k (by omega)
    calc (51 * k) ^ 2 = 2601 * (k * k) := by simp only [Nat.pow_two]; ring
      _ ≤ 2601 * (k * (k + 8)) := Nat.mul_le_mul_left 2601 this
  omega

/-- **Unconditional `Ω(log² N)` Monotone Circuit DAG-Depth Lower Bound (Undirected `s-t` Connectivity):**
For every `N ≥ 2 ^ 47`, every well-formed `MonotoneCircuit` computing `undirSTConnFn N` satisfies
`(Nat.log 2 N) ^ 2 ≤ 5202 * circuitDepth C`. -/
theorem undirSTConn_monotone_circuit_depth_lb (N : Nat) (hN : 2 ^ 47 ≤ N)
    (C : MonotoneCircuit (N * N))
    (hcomp : ComputesMonoFn C (undirSTConnFn N (by
      have : 2 ≤ 2 ^ 47 := by decide
      omega))) :
    (Nat.log 2 N) ^ 2 ≤ 5202 * circuitDepth C := by
  obtain ⟨hk1, hNvert, hlog_ub⟩ := general_scale_of_ge_pow47 hN
  let k := (Nat.log 2 N - 40) / 6
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
  obtain ⟨P, hPdep, hPsol⟩ :=
    undirSTConn_monotoneCircuit_to_undirPathCut hL (kwWidth_pos k) hNvert C hcomp
  have hkw : k * (k + 8) ≤ 2 * P.depth := kw_pathCut_omega_log_sq k hk1 P hPsol
  have hsq : (Nat.log 2 N) ^ 2 ≤ (51 * k) ^ 2 := Nat.pow_le_pow_left hlog_ub 2
  have hkk : (51 * k) ^ 2 ≤ 2601 * (k * (k + 8)) := by
    have : k * k ≤ k * (k + 8) := Nat.mul_le_mul_left k (by omega)
    calc (51 * k) ^ 2 = 2601 * (k * k) := by simp only [Nat.pow_two]; ring
      _ ≤ 2601 * (k * (k + 8)) := Nat.mul_le_mul_left 2601 this
  omega

/-- **Unconditional `N^{Ω(log N)}` Monotone Formula Size Lower Bound (Directed `s-t` Connectivity):**
For EVERY graph size `N ≥ 2 ^ 52`, every `MonoFormula` computing `stConnFn N` has leaf size
at least **`N ^ (Nat.log 2 N / 67626)`**. -/
theorem stConn_monotone_leafSize_lb (N : Nat) (hN : 2 ^ 52 ≤ N)
    (φ : MonoFormula (N * N))
    (hcomp : ∀ z, φ.eval z = stConnFn N (by
      have : 2 ≤ 2 ^ 52 := by decide
      omega) z) :
    N ^ (Nat.log 2 N / 67626) ≤ monoLeafSize φ := by
  have hN47 : 2 ^ 47 ≤ N := by
    have : 2 ^ 47 ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  obtain ⟨_, hNvert, hlog_ub⟩ := general_scale_of_ge_pow47 hN47
  let k := (Nat.log 2 N - 40) / 6
  have hlog52 : 52 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hN
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hNpos : 1 ≤ N := by
    have : 1 ≤ 2 ^ 52 := by decide
    omega
  refine leafSize_lb_of_depth_lb hk2 hNpos (by decide) hlog_ub (by decide : 26 * 51 * 51 ≤ 67626) φ ?_
  intro ψ hψ
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨P, hPdep, _, hPsol⟩ :=
    stConn_monoFormula_to_dirPathCut hL (kwWidth_pos k) hNvert ψ
      (fun z => (hψ z).trans (hcomp z))
  have hkw := kw_pathCut_omega_log_sq k (by omega) (mapProtocolOut Prod.fst P)
    (PNP.STConnMonotoneKWGameCore.solvesDirPathCut_to_undir hPsol)
  erw [mapProtocolOut_depth] at hkw
  exact Nat.le_trans hkw (Nat.mul_le_mul_left 2 hPdep)

/-- **Unconditional `N^{Ω(log N)}` Monotone Formula Size Lower Bound (Undirected `s-t` Connectivity):**
For EVERY graph size `N ≥ 2 ^ 52`, every `MonoFormula` computing `undirSTConnFn N` has leaf size
at least **`N ^ (Nat.log 2 N / 67626)`**. -/
theorem undirSTConn_monotone_leafSize_lb (N : Nat) (hN : 2 ^ 52 ≤ N)
    (φ : MonoFormula (N * N))
    (hcomp : ∀ z, φ.eval z = undirSTConnFn N (by
      have : 2 ≤ 2 ^ 52 := by decide
      omega) z) :
    N ^ (Nat.log 2 N / 67626) ≤ monoLeafSize φ := by
  have hN47 : 2 ^ 47 ≤ N := by
    have : 2 ^ 47 ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  obtain ⟨_, hNvert, hlog_ub⟩ := general_scale_of_ge_pow47 hN47
  let k := (Nat.log 2 N - 40) / 6
  have hlog52 : 52 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hN
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hNpos : 1 ≤ N := by
    have : 1 ≤ 2 ^ 52 := by decide
    omega
  refine leafSize_lb_of_depth_lb hk2 hNpos (by decide) hlog_ub (by decide : 26 * 51 * 51 ≤ 67626) φ ?_
  intro ψ hψ
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨P, hPdep, hPsol⟩ :=
    undirSTConn_monoFormula_to_undirPathCut hL (kwWidth_pos k) hNvert ψ
      (fun z => (hψ z).trans (hcomp z))
  have hkw := kw_pathCut_omega_log_sq k (by omega) P hPsol
  exact Nat.le_trans hkw (Nat.mul_le_mul_left 2 hPdep)

/-! ## Section 4: Explicit `mNC¹ ⊊ mNL ⊆ mNC²` Separation Witnessed by `STCONN` -/

private theorem pow2_sq_add_40 (k : Nat) :
    2 ^ (40 + 6 * k) * 2 ^ (40 + 6 * k) = 2 ^ (80 + 12 * k) := by
  rw [← Nat.pow_add]
  exact congrArg (2 ^ ·) (by omega)

private theorem pow2_add_self (e : Nat) : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]

private theorem not_in_mNC1_of_omega_k_sq (F : BoolFamily)
    (hF_sq : ∀ k : Nat, 1 ≤ k →
      let N := kwLayeredVerts k
      ∀ C : MonotoneCircuit (N * N),
        ComputesMonoFn C (F (N * N)) →
        k * (k + 8) ≤ 2 * circuitDepth C) :
    ¬ InMonotoneNCLevel 1 F := by
  intro ⟨cS, kS, cD, d0, C, hC⟩
  let k := 200 * cD + 2 * d0 + 47
  have hk : 1 ≤ k := by dsimp only [k]; omega
  let N := kwLayeredVerts k
  let m := N * N
  have hN_le : N ≤ 2 ^ (40 + 6 * k) := kwLayeredVerts_le_pow k
  have hm_lt : m + 2 ≤ 2 ^ (81 + 12 * k) := by
    have hm_le : m ≤ 2 ^ (80 + 12 * k) :=
      Nat.le_trans (Nat.mul_le_mul hN_le hN_le) (Nat.le_of_eq (pow2_sq_add_40 k))
    have hpow2 : 2 ≤ 2 ^ (80 + 12 * k) := by
      calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
        _ ≤ 2 ^ (80 + 12 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsum : 2 ^ (80 + 12 * k) + 2 ^ (80 + 12 * k) = 2 ^ ((80 + 12 * k) + 1) :=
      pow2_add_self (80 + 12 * k)
    have hsum' : 2 ^ ((80 + 12 * k) + 1) = 2 ^ (81 + 12 * k) :=
      congrArg (2 ^ ·) (by omega)
    omega
  have hlog_m : Nat.log 2 (m + 2) ≤ 81 + 12 * k := nat_log_le_of_le_pow hm_lt
  obtain ⟨hcomp, _, hdep_ub⟩ := hC m
  rw [Nat.pow_one] at hdep_ub
  have hlb := hF_sq k hk (C m) hcomp
  have hub : 2 * circuitDepth (C m) ≤ 2 * cD * (81 + 12 * k) + 2 * d0 := by
    have h1 : 2 * circuitDepth (C m) ≤ 2 * (cD * Nat.log 2 (m + 2) + d0) :=
      Nat.mul_le_mul_left 2 hdep_ub
    have h2 : 2 * (cD * Nat.log 2 (m + 2) + d0) ≤ 2 * (cD * (81 + 12 * k) + d0) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left cD hlog_m) d0)
    have h3 : 2 * (cD * (81 + 12 * k) + d0) = 2 * cD * (81 + 12 * k) + 2 * d0 := by ring
    omega
  have hk_big : 2 * cD * (81 + 12 * k) + 2 * d0 < k * (k + 8) := by
    dsimp only [k]
    nlinarith
  omega

/-- **Directed `s-t` Connectivity Is Not in `mNC¹` (`stConnFamily ∉ mNC¹`):**
No polynomial-size `O(log n)`-depth monotone circuit family computes `stConnFamily`. -/
theorem stConn_not_in_mNC1 : ¬ InMonotoneNCLevel 1 stConnFamily := by
  refine not_in_mNC1_of_omega_k_sq stConnFamily fun k hk C hcomp => ?_
  let N := kwLayeredVerts k
  have hNge2 : 2 ≤ N := layeredNumVerts_ge_two (2 ^ k) (kwWidth k)
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hcomp' : ComputesMonoFn C (stConnFn N hNge2) := by
    refine ⟨hcomp.1, fun z => ?_⟩
    rw [hcomp.2 z]
    exact stConnFamily_at_sq N hNge2 z
  obtain ⟨P, hPdep, hPsol⟩ :=
    stConn_monotoneCircuit_to_dirPathCut hL (kwWidth_pos k) (Nat.le_refl N) C hcomp'
  have hkw := kw_pathCut_omega_log_sq k hk P
    (PNP.STConnMonotoneKWGameCore.solvesDirPathCut_to_undir hPsol)
  exact Nat.le_trans hkw (Nat.mul_le_mul_left 2 hPdep)

/-- **Undirected `s-t` Connectivity Is Not in `mNC¹` (`undirSTConnFamily ∉ mNC¹`):**
No polynomial-size `O(log n)`-depth monotone circuit family computes `undirSTConnFamily`. -/
theorem undirSTConn_not_in_mNC1 : ¬ InMonotoneNCLevel 1 undirSTConnFamily := by
  refine not_in_mNC1_of_omega_k_sq undirSTConnFamily fun k hk C hcomp => ?_
  let N := kwLayeredVerts k
  have hNge2 : 2 ≤ N := layeredNumVerts_ge_two (2 ^ k) (kwWidth k)
  have hL : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hcomp' : ComputesMonoFn C (undirSTConnFn N hNge2) := by
    refine ⟨hcomp.1, fun z => ?_⟩
    rw [hcomp.2 z]
    exact undirSTConnFamily_at_sq N hNge2 z
  obtain ⟨P, hPdep, hPsol⟩ :=
    undirSTConn_monotoneCircuit_to_undirPathCut hL (kwWidth_pos k) (Nat.le_refl N) C hcomp'
  have hkw := kw_pathCut_omega_log_sq k hk P hPsol
  exact Nat.le_trans hkw (Nat.mul_le_mul_left 2 hPdep)

/-- **Unconditional `mNC¹ ⊊ mNL ⊆ mNC²` Witnessed by Directed `s-t` Connectivity:**
`stConnFamily` is a monotone family in `mNL` (hence in `mNC²` via Savitch's theorem) and
strictly outside `mNC¹`. -/
theorem stConn_separates_mNC1_from_mNL :
    (∀ F : BoolFamily, InMonotoneNL F → InMonotoneNCLevel 2 F) ∧
    IsMonotoneFamily stConnFamily ∧
    InMonotoneNL stConnFamily ∧
    InMonotoneNCLevel 2 stConnFamily ∧
    ¬ InMonotoneNCLevel 1 stConnFamily :=
  ⟨fun _ hF => inMonotoneNL_subset_mNC2 hF,
   isMonotone_stConnFamily,
   stConnFamily_in_mNL,
   stConnFamily_in_mNC2,
   stConn_not_in_mNC1⟩

/-- **Unconditional `mNC¹ ⊊ mNL ⊆ mNC²` Witnessed by Undirected `s-t` Connectivity:**
`undirSTConnFamily` is a monotone family in `mNL` (hence in `mNC²` via Savitch's theorem) and
strictly outside `mNC¹`. -/
theorem undirSTConn_separates_mNC1_from_mNL :
    (∀ F : BoolFamily, InMonotoneNL F → InMonotoneNCLevel 2 F) ∧
    IsMonotoneFamily undirSTConnFamily ∧
    InMonotoneNL undirSTConnFamily ∧
    InMonotoneNCLevel 2 undirSTConnFamily ∧
    ¬ InMonotoneNCLevel 1 undirSTConnFamily :=
  ⟨fun _ hF => inMonotoneNL_subset_mNC2 hF,
   isMonotone_undirSTConnFamily,
   undirSTConnFamily_in_mNL,
   undirSTConnFamily_in_mNC2,
   undirSTConn_not_in_mNC1⟩

end PNP.STConnMonotoneDepthLowerBound
