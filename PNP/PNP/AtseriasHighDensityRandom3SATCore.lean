/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.ChvatalSzemerediRandomResLB
import PNP.BKPSDenseRandomKCNFExpansionCore
import PNP.BKPSSuperlinearResolutionLB
import PNP.BKPSDPLLOrderedAverageCase
import PNP.RandomSATProofComplexityAtlas

/-!
# High-Density Random `3`-SAT Expansion, Local Satisfiability, & Subcritical Lower Bounds

Formalizes the finite random `3`-CNF (and `k`-CNF) density phase up to the critical
`m = n ^ (3 / 2 - ε)` resolution-width and tree-size threshold from Atserias
(*J. ACM* 51(2):281–311, 2004 / *LICS 2002*) and Ben-Sasson–Wigderson (2001), cleanly recording the
honest exponent separation between `TreeRes`/`DAGRes`-width (`m ≤ n ^ (3/2 - ε)`) and `DAGRes`
size via BSW (`m ≤ n ^ (5/4 - ε)`):

1. **Finite Random `3`-CNF Unsatisfiability Decay (`Section 1`):**
   - `atserias_3cnf_unsat_ratio_decay`: for all `m ≥ 6 * n + 12`, strictly less than `1 / 4` of
     all `KCNF n 3 m` formulas are satisfiable (`4 * (satKCNFs n 3 m).card ≤ |KCNF n 3 m|`).
   - `atserias_3cnf_unsat_exp_decay`: for every `Δ ≥ 6`, `satKCNFs n 3 (Δ * n)` shrinks as
     `2 ^ (- n / (2 * 7 ^ Δ))`; and for `n * 2 ^ k ≤ m` (`k ≥ 3`), it shrinks as `2 ^ (- (n / 4))`.

2. **Parametric Sublinear Boundary Expansion (`Section 2`):**
   - `atserias_high_density_expansion_existence`: at rational expansion slack `2 * b < d`
     (`d / b = 2 + δ > 2` for `k = 3`), for every radius `r` with `3 * r ≤ n` and
     `(12 * d + 1) ^ b * (expConcBase 3 * Δ) ^ d * r ^ b ≤ n ^ b` (realized at
     `r = Θ(n / Δ ^ (d / b))`), at least `1 / 2` of all `KCNF n 3 m` formulas (`6 * n + 12 ≤ m ≤ Δ * n`)
     are simultaneously unsatisfiable and `(r, d - 2 * b, d)`-fractional boundary expanders.
   - `atserias_high_density_expansion_whp`: high-probability (`1 - O(1 / T)`) concentration at any
     `2 ≤ T ≤ 2 ^ (n / 4)`, together with `atserias_kcnf_high_density_expansion_existence` for
     general `k ≥ 3` (`2 * b < d * (k - 2)`).

3. **Subcritical Local Satisfiability (`Section 3`):**
   - `atserias_subcritical_no_small_unsat_core`: every `F ∈ goodSuperlinearKCNFs n k m r b d`
     satisfies every subset `I` of at most `r` clauses simultaneously; hence no subformula of size
     `≤ r` is unsatisfiable.

4. **Subcritical Resolution, `DPLL`, & `CDCL` Lower Bounds (`Section 4`):**
   - `atserias_subcritical_dagRes_5quarters_lb`: at `m = Δ · n ≤ n ^ (5 / 4 - ε)` (`4 * p < q`,
     `Δ ^ q ≤ n ^ p`), whp `DAGRes` width `≥ Ω(n ^ Ω(ε))`, `DAGRes` / `TreeRes` size
     `≥ 2 ^ (n ^ Ω(ε))`, and `CDCL` size `≥ 2 ^ (n ^ Ω(ε))`.
   - `atserias_subcritical_width_and_dll_3halves_lb`: at `m = Δ · n ≤ n ^ (3 / 2 - ε)` (`2 * p < q`,
     `Δ ^ q ≤ n ^ p`), whp `DAGRes` width `≥ Ω(n ^ Ω(ε))`, `TreeRes` / `DPLL` / ordered `BKPSDLL`
     size `≥ 2 ^ (n ^ Ω(ε))`, and every `R`-clause subformula is satisfiable.

## References

- Albert Atserias (2004), *"On sufficient conditions for unsatisfiability of random formulas"*,
  *J. ACM* 51(2):281–311 (`doi:10.1145/972639.972645`; preliminary *LICS 2002*).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow—resolution made simple"*,
  *J. ACM* 48(2):149–169.
- Paul Beame, Richard Karp, Toniann Pitassi, and Michael Saks (2002), *"The efficiency of
  resolution and Davis–Putnam procedures"*, *SIAM J. Comput.* 31(4):1048–1075.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasHighDensityRandom3SATCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.CDCLAssertingLearningCore (CDCLRefutation)
open PNP.BoundaryExpanderKCNFCore
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.BKPSDenseRandomKCNFExpansionCore
open PNP.BKPSSuperlinearResolutionLB
open PNP.BKPSDPLLOrderedAverageCase

/-! ## Section 1: Finite Random `3`-CNF Unsatisfiability Decay -/

private theorem two_pow_mul_seven_pow_6n12 {n : Nat} :
    4 * 2 ^ n * 7 ^ (6 * n + 12) ≤ 8 ^ (6 * n + 12) := by
  have h1 : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
  have h2 : 4 * 7 ^ 12 ≤ 8 ^ 12 := by decide
  have hpow : (2 * 7 ^ 6) ^ n ≤ (8 ^ 6) ^ n := Nat.pow_le_pow_left h1 n
  calc 4 * 2 ^ n * 7 ^ (6 * n + 12)
      = (2 * 7 ^ 6) ^ n * (4 * 7 ^ 12) := by
          rw [Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]
          ring
    _ ≤ (8 ^ 6) ^ n * 8 ^ 12 := Nat.mul_le_mul hpow h2
    _ = 8 ^ (6 * n + 12) := by
          rw [Nat.pow_add, ← Nat.pow_mul]

/-- **Finite Random `3`-CNF Unsatisfiability Fraction (`atserias_3cnf_unsat_ratio_decay`):**
for all `n` and `m ≥ 6 * n + 12`, strictly at most `1 / 4` of all `3`-CNFs in `KCNF n 3 m` are
satisfiable: `4 * (satKCNFs n 3 m).card ≤ Fintype.card (KCNF n 3 m)`. -/
theorem atserias_3cnf_unsat_ratio_decay {n m : Nat} (hm : 6 * n + 12 ≤ m) :
    4 * (satKCNFs n 3 m).card ≤ Fintype.card (KCNF n 3 m) := by
  have hle := satKCNFs_card_le n 3 m
  rw [HrubesPudlakRandomCNFCPLB.card_kCNF]
  have h78 : 7 ≤ 8 := by omega
  have hrest : 7 ^ (m - (6 * n + 12)) ≤ 8 ^ (m - (6 * n + 12)) := Nat.pow_le_pow_left h78 _
  have hm_split : m = 6 * n + 12 + (m - (6 * n + 12)) := (Nat.add_sub_cancel' hm).symm
  have hnum : 4 * (2 ^ n * ((2 ^ 3 - 1) * n ^ 3) ^ m) ≤ ((2 * n) ^ 3) ^ m := by
    have h7pow : 4 * 2 ^ n * 7 ^ m ≤ 8 ^ m := by
      rw [hm_split, Nat.pow_add 7 (6 * n + 12), Nat.pow_add 8 (6 * n + 12)]
      calc 4 * 2 ^ n * (7 ^ (6 * n + 12) * 7 ^ (m - (6 * n + 12)))
          = (4 * 2 ^ n * 7 ^ (6 * n + 12)) * 7 ^ (m - (6 * n + 12)) := by ring
        _ ≤ 8 ^ (6 * n + 12) * 8 ^ (m - (6 * n + 12)) :=
            Nat.mul_le_mul two_pow_mul_seven_pow_6n12 hrest
    have hnm : (2 ^ 3 - 1 : Nat) = 7 := by decide
    have h2n3 : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
    rw [hnm, h2n3, Nat.mul_pow, Nat.mul_pow]
    calc 4 * (2 ^ n * (7 ^ m * (n ^ 3) ^ m))
        = (4 * 2 ^ n * 7 ^ m) * (n ^ 3) ^ m := by ring
      _ ≤ 8 ^ m * (n ^ 3) ^ m := Nat.mul_le_mul_right _ h7pow
  exact le_trans (Nat.mul_le_mul_left 4 hle) hnum

/-- **Constant-Density `3`-CNF Exponential Unsatisfiability Decay (`atserias_3cnf_unsat_exp_decay`):**
for every density `Δ ≥ 6`, the satisfiable fraction of `KCNF n 3 (Δ * n)` is at most
`2 ^ (- (n / (2 * 7 ^ Δ)))`. -/
theorem atserias_3cnf_unsat_exp_decay {n Δ : Nat} (hΔ : 6 ≤ Δ) :
    2 ^ (n / (2 * 7 ^ Δ)) * (satKCNFs n 3 (Δ * n)).card ≤ Fintype.card (KCNF n 3 (Δ * n)) :=
  random_3cnf_unsat_exp_decay hΔ

/-- **Superlinear `k`-CNF `2 ^ (-n/4)` Unsatisfiability Decay (`atserias_kcnf_unsat_quarter_decay`):**
whenever `k ≥ 3`, `n ≥ 1`, and `n * 2 ^ k ≤ m ≤ Δ * n`, at most a `2 ^ (- (n / 4))` fraction of
`KCNF n k m` is satisfiable. -/
theorem atserias_kcnf_unsat_quarter_decay {n k m Δ : Nat} (hk : 3 ≤ k) (_hn : 1 ≤ n)
    (_hΔ : 1 ≤ Δ) (hm_lo : n * 2 ^ k ≤ m) (_hm_hi : m ≤ Δ * n) :
    (satKCNFs n k m).card * 2 ^ (n / 4) ≤ Fintype.card (KCNF n k m) := by
  rw [Nat.mul_comm]
  exact random_kcnf_unsat_uniform_exp_decay (by omega) hm_lo

/-! ## Section 2: Parametric Sublinear Boundary Expansion Concentration & Radius Scale -/

/-- **Atserias High-Density `3`-CNF Boundary-Expansion Existence (`atserias_high_density_expansion_existence`):**
for any growing density `Δ ≥ 1`, clause count `6 * n + 12 ≤ m ≤ Δ * n`, rational expansion slack
`2 * b < d` (`d / b = 2 + δ`), and sublinear radius `r` satisfying `3 * r ≤ n` and
`(12 * d + 1) ^ b * (expConcBase 3 * Δ) ^ d * r ^ b ≤ n ^ b`:
1. The bad vertex-expansion fraction is strictly less than `1 / 4`;
2. At least `1 / 2` of all `3`-CNFs in `KCNF n 3 m` belong to `goodSuperlinearKCNFs n 3 m r b d`;
3. Consequently, `goodSuperlinearKCNFs n 3 m r b d` is nonempty, and every formula in it is both
   unsatisfiable and an `(r, d - 2 * b, d)`-fractional boundary expander! -/
theorem atserias_high_density_expansion_existence {n m r b d Δ : Nat}
    (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hm_lo : 6 * n + 12 ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d)
    (hkr : 3 * r ≤ n)
    (hr_cond : (12 * d + 1) ^ b * (expConcBase 3 * Δ) ^ d * r ^ b ≤ n ^ b) :
    (badVertexExpKCNFs n 3 m r b d).card * (12 * d + 1) ≤ 3 * d * Fintype.card (KCNF n 3 m) ∧
    2 * (Finset.univ \ goodSuperlinearKCNFs n 3 m r b d).card ≤ Fintype.card (KCNF n 3 m) ∧
    (goodSuperlinearKCNFs n 3 m r b d).Nonempty ∧
    ∀ F ∈ goodSuperlinearKCNFs n 3 m r b d,
      F.toCNF.Unsatisfiable ∧
      IsFracBoundaryExpander (kcnfMatrix F) r (d - 2 * b) d := by
  have hT2 : 2 ≤ 12 * d + 1 := by omega
  have hbad := badVertexExpKCNFs_card_parametric (n := n) (k := 3) (m := m) (r := r) (b := b)
    (d := d) (T := 12 * d + 1) (Δ := Δ) (by omega) hn hΔ hm_hi hb1 hd1 (by omega) hT2 hkr hr_cond
  have hsat := atserias_3cnf_unsat_ratio_decay hm_lo
  have hsub : Finset.univ \ goodSuperlinearKCNFs n 3 m r b d ⊆
      satKCNFs n 3 m ∪ badVertexExpKCNFs n 3 m r b d := by
    intro F hF
    rw [Finset.mem_sdiff] at hF
    rw [Finset.mem_union]
    by_contra hnone
    push Not at hnone
    apply hF.2
    classical
    simp only [goodSuperlinearKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hunsat : F.toCNF.Unsatisfiable := by
      intro a
      by_contra hna
      have ha : F.toCNF.eval a = true := Bool.eq_true_of_not_eq_false hna
      apply hnone.1
      simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, ha⟩
    have hexp := badVertexExpKCNFs_complement_fracBoundaryExpander (n := n) (k := 3) (m := m)
      (r := r) (b := b) (d := d) (by omega) hd1 (by omega) hnone.2
    simpa using And.intro hunsat hexp
  have hcard_union : (Finset.univ \ goodSuperlinearKCNFs n 3 m r b d).card ≤
      (satKCNFs n 3 m).card + (badVertexExpKCNFs n 3 m r b d).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hbad4 : 4 * (badVertexExpKCNFs n 3 m r b d).card ≤ Fintype.card (KCNF n 3 m) := by
    have hmul : (badVertexExpKCNFs n 3 m r b d).card * (12 * d) ≤
        (badVertexExpKCNFs n 3 m r b d).card * (12 * d + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h12 : (badVertexExpKCNFs n 3 m r b d).card * (12 * d) ≤ 3 * d * Fintype.card (KCNF n 3 m) :=
      le_trans hmul hbad
    have h3d : 3 * d * (4 * (badVertexExpKCNFs n 3 m r b d).card) ≤
        3 * d * Fintype.card (KCNF n 3 m) := by
      calc 3 * d * (4 * (badVertexExpKCNFs n 3 m r b d).card)
          = (badVertexExpKCNFs n 3 m r b d).card * (12 * d) := by ring
        _ ≤ 3 * d * Fintype.card (KCNF n 3 m) := h12
    exact Nat.le_of_mul_le_mul_left h3d (by omega)
  have hgood_half : 2 * (Finset.univ \ goodSuperlinearKCNFs n 3 m r b d).card ≤
      Fintype.card (KCNF n 3 m) := by
    omega
  have hN0_pos : 0 < Fintype.card (KCNF n 3 m) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Fintype.card_pos_iff.mpr ⟨fun _ _ => ⟨⟨0, hn⟩, true⟩⟩
  have hne : (goodSuperlinearKCNFs n 3 m r b d).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sdiff_empty, Finset.card_univ] at hgood_half
    omega
  refine ⟨hbad, hgood_half, hne, fun F hF => ?_⟩
  classical
  simp only [goodSuperlinearKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
  simpa using hF

/-- **Canonical `bkpsRadius` Instantiation & Asymptotic Scale (`atserias_high_density_radius_scale`):**
at `T := 12 * d + 1` and `r := bkpsRadius n 3 Δ b d (12 * d + 1)`, every `m` with
`6 * n + 12 ≤ m ≤ Δ * n` satisfies `atserias_high_density_expansion_existence`, with
`r = Θ(n / (d * Δ ^ (d / b)))` (`d / b > 2`). -/
theorem atserias_high_density_radius_scale {n m b d Δ : Nat}
    (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hm_lo : 6 * n + 12 ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d) :
    let T := 12 * d + 1
    let r := bkpsRadius n 3 Δ b d T
    let denom : ℝ := (T : ℝ) * (((expConcBase 3 * Δ : Nat) : ℝ) ^ ((d : ℝ) / (b : ℝ)))
    ((r : ℝ) ≤ (n : ℝ) / denom ∧ (r = n / 3 ∨ (n : ℝ) / denom < (r + 1 : ℝ))) ∧
    2 * (Finset.univ \ goodSuperlinearKCNFs n 3 m r b d).card ≤ Fintype.card (KCNF n 3 m) ∧
    (goodSuperlinearKCNFs n 3 m r b d).Nonempty := by
  intro T r denom
  have hscale := bkpsRadius_rpow_asymptotics (n := n) (k := 3) (Δ := Δ) (b := b) (d := d) (T := T)
    (by omega) hΔ hb1 (by omega)
  have hex := atserias_high_density_expansion_existence hn hΔ hm_lo hm_hi hb1 hd1 hb
    (bkpsRadius_mul_k_le hb1) (bkpsRadius_pow_cond hb1)
  exact ⟨hscale, hex.2.1, hex.2.2.1⟩

/-- **High-Probability Superlinear `3`-CNF Expansion (`atserias_high_density_expansion_whp`):**
for any growing error denominator `2 ≤ T ≤ 2 ^ (n / 4)`, `8 * n ≤ m ≤ Δ * n`, and `2 * b < d`, outside
a bad fraction at most `(3 * d + 1) / T`, every `F ∈ goodSuperlinearKCNFs n 3 m r b d` is both
unsatisfiable and an `(r, d - 2 * b, d)`-fractional boundary expander. -/
theorem atserias_high_density_expansion_whp {n m r b d T Δ : Nat}
    (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hm_lo : 8 * n ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d)
    (hT : 2 ≤ T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hkr : 3 * r ≤ n) (hr_cond : T ^ b * (expConcBase 3 * Δ) ^ d * r ^ b ≤ n ^ b) :
    (Finset.univ \ goodSuperlinearKCNFs n 3 m r b d).card * T ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 m) ∧
    ∀ F ∈ goodSuperlinearKCNFs n 3 m r b d,
      F.toCNF.Unsatisfiable ∧
      IsFracBoundaryExpander (kcnfMatrix F) r (d - 2 * b) d := by
  have hm_lo' : n * 2 ^ 3 ≤ m := by
    calc n * 2 ^ 3 = 8 * n := by ring
      _ ≤ m := hm_lo
  have hconc := bkps_superlinear_simultaneous_concentration (n := n) (k := 3) (m := m) (r := r)
    (b := b) (d := d) (T := T) (Δ := Δ) (by omega) hn hΔ hm_lo' hm_hi hb1 hd1 (by omega)
    hT hT_sat hkr hr_cond
  refine ⟨hconc.2.2.2, fun F hF => ?_⟩
  simpa using hconc.1 F hF

/-- **General `k`-CNF High-Density Expansion Existence (`atserias_kcnf_high_density_expansion_existence`):**
for any `k ≥ 3`, `n * 2 ^ k ≤ m ≤ Δ * n`, rational slack `2 * b < d * (k - 2)`
(`d / b > 2 / (k - 2)`), `3 * d + 1 < T ≤ 2 ^ (n / 4)`, and `k * r ≤ n` with
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`, `goodSuperlinearKCNFs n k m r b d` is nonempty
and holds outside fraction `≤ (3 * d + 1) / T`. -/
theorem atserias_kcnf_high_density_expansion_existence {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hT_gt : 3 * d + 1 < T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hkr : k * r ≤ n) (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (Finset.univ \ goodSuperlinearKCNFs n k m r b d).card * T ≤
      (3 * d + 1) * Fintype.card (KCNF n k m) ∧
    (goodSuperlinearKCNFs n k m r b d).Nonempty ∧
    ∀ F ∈ goodSuperlinearKCNFs n k m r b d,
      F.toCNF.Unsatisfiable ∧
      IsFracBoundaryExpander (kcnfMatrix F) r (d * (k - 2) - 2 * b) d := by
  have hconc := bkps_superlinear_simultaneous_concentration hk hn hΔ hm_lo hm_hi hb1 hd1 hb
    (by omega) hT_sat hkr hr_cond
  have hne := goodSuperlinearKCNFs_nonempty hk hn hΔ hm_lo hm_hi hb1 hd1 hb hT_gt hT_sat hkr hr_cond
  exact ⟨hconc.2.2.2, hne, hconc.1⟩

/-! ## Section 3: Subcritical Local Satisfiability (No Small Unsatisfiable Core) -/

/-- **Subcritical No-Small-Unsatisfiable-Core (`atserias_subcritical_no_small_unsat_core`):**
for every `F ∈ goodSuperlinearKCNFs n k m r b d` (`3 ≤ k`, `2 * b < d * (k - 2)`), every subformula
of at most `r` distinct clauses is simultaneously satisfiable; hence no subformula of size `≤ r` is
unsatisfiable. -/
theorem atserias_subcritical_no_small_unsat_core {n k m r b d : Nat}
    (_hk : 3 ≤ k) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    {F : KCNF n k m} (hF : F ∈ goodSuperlinearKCNFs n k m r b d)
    (I : List (Fin m)) (hnd : I.Nodup) (hlen : I.length ≤ r) :
    (∃ a : Assignment n, ∀ i ∈ I, (F i).toClause.eval a = true) ∧
    ¬ CNF.Unsatisfiable (I.map fun i => (F i).toClause) := by
  classical
  simp only [goodSuperlinearKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
  have hcNum : 1 ≤ d * (k - 2) - 2 * b := by omega
  have hsat := kcnf_fracBoundaryExpander_local_sat F hcNum hd1 hF.2 I hnd hlen
  refine ⟨hsat, fun hunsat => ?_⟩
  rcases hsat with ⟨a, ha⟩
  have hev_true : CNF.eval (I.map fun i => (F i).toClause) a = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    exact ha i hi
  have hev_false := hunsat a
  rw [hev_true] at hev_false
  cases hev_false

/-! ## Section 4: Subcritical Random `3`-CNF Resolution, `DPLL`, & `CDCL` Lower Bounds -/

/-- **Subcritical `5/4 - ε` `DAGRes`, `TreeRes`, & `CDCL` Lower Bounds (`atserias_subcritical_dagRes_5quarters_lb`):**
for any rational density `Δ ^ q ≤ n ^ p` with `4 * p < q` (`m = Δ · n ≤ n ^ (5/4 - ε)`), outside a
bad fraction at most `(3 * d + 1) / y`, every `F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d` is
unsatisfiable and simultaneously requires `DAGRes` width `≥ R / (4 * q)`, `DAGRes` & `TreeRes`
size `≥ 2 ^ y`, and `CDCL` size `≥ 2 ^ (y / 2)` (`y = Ω(n ^ (1 / (6 * (4 * p + q))))`). -/
theorem atserias_subcritical_dagRes_5quarters_lb {n Δ p q : Nat}
    (hq : 1 ≤ q) (hΔ8 : 8 ≤ Δ) (hpq : 4 * p < q) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : bkpsDAGRootThreshold 3 p q ≤ natRootFloor (6 * bkpsDAGParamB 3 p q) n) :
    let b := bkpsDAGParamB 3 p q
    let d := bkpsDAGParamD q
    let g := bkpsDAGGap 3 p q
    let y := natRootFloor (6 * b) n
    let R := y ^ (3 * b + 3 * g - 2)
    (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
    ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF, R / (4 * q) ≤ π.width ∧ 2 ^ y ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF, R / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ y ≤ t.tree.size) ∧
      (∀ π : CDCLRefutation F.toCNF, 2 ^ (y / 2) ≤ π.size) :=
  bkps_superlinear_3cnf_dagRes_lb hq hΔ8 hpq hΔ_poly hy_lo

/-- **Subcritical `3/2 - ε` `DAGRes` Width, `TreeRes`/`DPLL` Size, & Local-Sat Package
(`atserias_subcritical_width_and_dll_3halves_lb`):**
for any rational density `Δ ^ q ≤ n ^ p` with `2 * p < q` (`m = Δ · n ≤ n ^ (3/2 - ε)`), outside a
bad fraction at most `(3 * d + 1) / y`, every `F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d` is
unsatisfiable, has EVERY `R`-clause subformula satisfiable, forces `DAGRes` width
`≥ (g * R) / (4 * q) = Ω(n ^ Ω(ε))`, and forces `TreeRes` / `DPLL` / `BKPSDLL` size
`≥ 2 ^ (y / (8 * q)) = 2 ^ Ω(n ^ Ω(ε))` (whereas above `n ^ (5/4)`, `n ≤ Δ ^ 4` makes `r^2 ≤ n` so
BSW's `w^2 / n` `DAGRes`-size bound vanishes). -/
theorem atserias_subcritical_width_and_dll_3halves_lb {n Δ p q : Nat}
    (hq : 1 ≤ q) (hΔ8 : 8 ≤ Δ) (hpq : 2 * p < q) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2)) (bkpsDLLRootThreshold 3 q) ≤
      natRootFloor (3 * bkpsWidthParamB 3 p q) n) :
    let b := bkpsWidthParamB 3 p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap 3 p q
    let y := natRootFloor (3 * b) n
    let R := y ^ (3 * g - 2)
    (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
    (∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
      F.toCNF.Unsatisfiable ∧
      (∀ I : List (Fin (Δ * n)), I.Nodup → I.length ≤ R →
        ∃ a : Assignment n, ∀ i ∈ I, (F i).toClause.eval a = true) ∧
      (∀ π : DAGResProof F.toCNF, (g * R) / (4 * q) ≤ π.width) ∧
      (∀ t : TreeResProof F.toCNF,
        (g * R) / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ (y / (8 * q)) ≤ t.tree.size) ∧
      (∀ dp : DPLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dp.tree.size) ∧
      (∀ dl : BKPSDLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dl.tree.size)) ∧
    (∀ r : Nat, 1 ≤ r → Δ ^ 2 * r ≤ n → n ≤ Δ ^ 4 → r ^ 2 ≤ n) := by
  intro b d g y R
  have hm_lo : n * 2 ^ 3 ≤ Δ * n := by
    calc n * 2 ^ 3 = 8 * n := by ring
      _ ≤ Δ * n := Nat.mul_le_mul_right n hΔ8
  have hy_w : max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2) ≤
      natRootFloor (3 * bkpsWidthParamB 3 p q) n := le_trans (le_max_left _ _) hy_lo
  have hy_dll : bkpsDLLRootThreshold 3 q ≤ natRootFloor (3 * bkpsWidthParamB 3 p q) n :=
    le_trans (le_max_right _ _) hy_lo
  obtain ⟨hcomp, hw_all⟩ := bkps_poly_density_width_lb (n := n) (k := 3) (m := Δ * n) (Δ := Δ)
    (p := p) (q := q) (by omega) hq (by omega) (by simpa using hpq) hΔ_poly hm_lo (le_refl _) hy_w
  obtain ⟨_, hdll_all, hwin⟩ := bkps_3cnf_dll_3halves_lb_and_window_contrast hq hΔ8 hpq hΔ_poly hy_dll
  obtain ⟨_, hd1, _, h2b, _, _⟩ := bkpsWidthParams_spec (k := 3) (by omega) hq (by simpa using hpq)
  refine ⟨hcomp, fun F hF => ?_, hwin⟩
  obtain ⟨hunsat, hdag_w, htree_w⟩ := hw_all F hF
  obtain ⟨_, htree_sz, hdp_sz, hdl_sz⟩ := hdll_all F hF
  have hlocal : ∀ I : List (Fin (Δ * n)), I.Nodup → I.length ≤ R →
      ∃ a : Assignment n, ∀ i ∈ I, (F i).toClause.eval a = true := fun I hnd hlen =>
    (atserias_subcritical_no_small_unsat_core (n := n) (k := 3) (m := Δ * n) (r := R) (b := b)
      (d := d) (by omega) hd1 (by simpa using h2b) hF I hnd hlen).1
  exact ⟨hunsat, hlocal, hdag_w, fun t => ⟨htree_w t, (htree_sz t).2⟩, fun dp => (hdp_sz dp).2, hdl_sz⟩

/-- **Unified Subcritical Density Resolution Lower-Bound Package (`atserias_subcritical_density_res_lb`):**
packages all three subcritical random `3`-CNF resolution regimes side-by-side:
1. Constant density `Δ ≥ 6` → `2 ^ Ω(n)` `DAGRes` & `TreeRes` size whp (`Chvátal–Szemerédi` / `BSW`);
2. Subcritical `m ≤ n ^ (5 / 4 - ε)` → `2 ^ (n ^ Ω(ε))` `DAGRes`, `TreeRes`, & `CDCL` size whp;
3. Subcritical `m ≤ n ^ (3 / 2 - ε)` → `Ω(n ^ Ω(ε))` `DAGRes` width, `2 ^ (n ^ Ω(ε))` `TreeRes` /
   `DPLL` / `BKPSDLL` size, and `R`-local satisfiability whp. -/
theorem atserias_subcritical_density_res_lb :
    (∀ {n Δ : Nat}, 6 ≤ Δ → randomKCNFDAGThreshold 3 Δ ≤ n →
      (∀ F ∈ goodRandomKCNFs n 3 Δ,
        F.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F.toCNF,
          n / randomKCNFWidthConst 3 Δ ≤ π.width ∧
          2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ π.size) ∧
        (∀ t : TreeResProof F.toCNF,
          n / randomKCNFWidthConst 3 Δ ≤ treeResWidth t.tree ∧
          2 ^ (n / randomKCNFWidthConst 3 Δ) ≤ t.tree.size)) ∧
      (satKCNFs n 3 (Δ * n)).card * 2 ^ (n / (2 * 7 ^ Δ)) ≤ Fintype.card (KCNF n 3 (Δ * n)) ∧
      (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
        goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n))) ∧
    (∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 4 * p < q → Δ ^ q ≤ n ^ p →
      bkpsDAGRootThreshold 3 p q ≤ natRootFloor (6 * bkpsDAGParamB 3 p q) n →
      let b := bkpsDAGParamB 3 p q
      let d := bkpsDAGParamD q
      let g := bkpsDAGGap 3 p q
      let y := natRootFloor (6 * b) n
      let R := y ^ (3 * b + 3 * g - 2)
      (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ π : DAGResProof F.toCNF, R / (4 * q) ≤ π.width ∧ 2 ^ y ≤ π.size) ∧
        (∀ t : TreeResProof F.toCNF, R / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ y ≤ t.tree.size) ∧
        (∀ π : CDCLRefutation F.toCNF, 2 ^ (y / 2) ≤ π.size)) ∧
    (∀ {n Δ p q : Nat}, 1 ≤ q → 8 ≤ Δ → 2 * p < q → Δ ^ q ≤ n ^ p →
      max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2)) (bkpsDLLRootThreshold 3 q) ≤
        natRootFloor (3 * bkpsWidthParamB 3 p q) n →
      let b := bkpsWidthParamB 3 p q
      let d := bkpsWidthParamD q
      let g := bkpsWidthGap 3 p q
      let y := natRootFloor (3 * b) n
      let R := y ^ (3 * g - 2)
      (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
        (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
      (∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
        F.toCNF.Unsatisfiable ∧
        (∀ I : List (Fin (Δ * n)), I.Nodup → I.length ≤ R →
          ∃ a : Assignment n, ∀ i ∈ I, (F i).toClause.eval a = true) ∧
        (∀ π : DAGResProof F.toCNF, (g * R) / (4 * q) ≤ π.width) ∧
        (∀ t : TreeResProof F.toCNF,
          (g * R) / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ (y / (8 * q)) ≤ t.tree.size) ∧
        (∀ dp : DPLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dp.tree.size) ∧
        (∀ dl : BKPSDLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dl.tree.size)) ∧
      (∀ r : Nat, 1 ≤ r → Δ ^ 2 * r ≤ n → n ≤ Δ ^ 4 → r ^ 2 ≤ n)) :=
  ⟨fun hΔ hn => random_3cnf_dagRes_exp_lb hΔ hn,
   fun hq hΔ hpq hpoly hy => atserias_subcritical_dagRes_5quarters_lb hq hΔ hpq hpoly hy,
   fun hq hΔ hpq hpoly hy => atserias_subcritical_width_and_dll_3halves_lb hq hΔ hpq hpoly hy⟩

end PNP.AtseriasHighDensityRandom3SATCore
