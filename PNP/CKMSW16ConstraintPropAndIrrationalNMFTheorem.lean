/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CKMSW16BilinearNestedTriangleCore
import PNP.CKMSW16StochasticNMFAndPolytopeCore

/-!
# Constraint Propagation (`Lemma 8`, `Claims 10–15`) & Main Irrationality Theorem (`Theorem 2`)

This module completes the 100% formalization of Dmitry Chistikov, Stefan Kiefer, Ines Marušić,
Mahsa Shirmohammadi, and James Worrell, *"Nonnegative Matrix Factorization Requires Irrationality"*
(*SIAGA* **1**(1):285–307, 2017, `doi:10.1137/16M1078835`; conf. *SODA* 2017,
`doi:10.1137/1.9781611974782.84`, and *ICALP* 2016, `doi:10.4230/LIPIcs.ICALP.2016.103`;
`arXiv:1605.06848v2`), covering Section 4.5, Section 3 (`Proposition 4`, `Theorem 2`, `Remark 3`),
Appendix A's full 5-dimensional uniqueness corollary, and constructive Appendix B (`Proposition 17`):

1. **Figure-6 Entry-Wise Constraints (`Section 1`):**
   - Defines `epsConst := 1 / 100000` and `SatisfiesFig6` capturing all 24 entry-wise inequalities
     from Figure 6 verbatim, and proves that BOTH `matWepsReal` and `matW` satisfy `SatisfiesFig6`.
2. **Constructive Rational Constraint Propagation (`Section 2`, `Lemma 8`, `Claims 10–15`):**
   - Normalizes any Type-4 factorization (`k = 3, k₁ = 1, k₂ = 1`) via column permutation to satisfy
     the zero pattern and WLOG assumptions `(A1) L₆,₃ = max{L₆,₃, L₆,₄, L₆,₅}` and
     `(A2) L₅,₄ = max{L₅,₄, L₅,₅}`.
   - Formalizes `Claim 12`, `Claim 13`, `Claim 10`, repaired `Claim 14`, `Claim 15`, `Claim 11`,
     and `Lemma 8` (reaching `10025 / 10000 ≤ 1` or `10004 / 10000 ≤ 1`), together with an explicit
     counterexample (`claim14_published_intermediate_ineq_false`) refuting the paper's literal
     intermediate inequality `max{a₂, a₃, a₄, 2x - y} ≤ max{a₂, a₃, a₄} + 2x` whenever
     `a₂, a₃, a₄ < 0`.
   - Deduces `Claim 7` (`W` has no Type-4 NMF), `Proposition 4(4)` (`M` has no Type-4 NMF), and
     constructive Appendix B `Proposition 17` (witnessed explicitly by `W_ε`).
3. **Complete `Proposition 4`, `Theorem 2`, `Remark 3`, and Uniqueness Corollary (`Section 3`):**
   - Solves the Cohen–Rothblum (1993) open problem: `nonnegRank ℝ matMReal = 5` and
     `nonnegRank ℚ matM = 6`, so `nonnegRank ℝ matMReal < nonnegRank ℚ matM`.
   - Proves `Remark 3`: `restrictedNonnegRank ℝ matMReal = 5` and
     `restrictedNonnegRank ℚ matM = 6`.
   - Proves the global 5-dimensional uniqueness corollary: every 5-dimensional stochastic NMF
     `M = L * R` over `ℝ` coincides with `(matW, matH)` up to column/row permutation.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.CKMSW16StochasticNMFAndPolytopeCore
open PNP.CKMSW16BilinearNestedTriangleCore

namespace PNP.CKMSW16ConstraintPropAndIrrationalNMFTheorem

/-! ## Section 1: Figure-6 Entry-Wise Constraints (`ε = 10⁻⁵`) on `W_ε` and `W` -/

/-- The explicit tolerance constant `ε = 10⁻⁵` from Figure 6 of CKMSW (2017). -/
noncomputable def epsConst : ℝ := 1 / 100000

/-- Tight decimal bounds `14142 / 10000 < √2 < 14143 / 10000` for checking `SatisfiesFig6 matW`. -/
theorem sqrt_two_tight_bounds :
    (14142 / 10000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (14143 / 10000 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- All 24 entry-wise constraints from Figure 6 (`ε = 10⁻⁵`) on a `6 × 5` stochastic matrix `Wt`. -/
def SatisfiesFig6 (Wt : Matrix (Fin 6) (Fin 5) ℝ) : Prop :=
  -- Row 0 (W̃_{1,:})
  Wt 0 0 = 0 ∧ (8 / 10 : ℝ) ≤ Wt 0 1 ∧
    (286 / 1000 : ℝ) ≤ Wt 0 2 ∧ Wt 0 2 ≤ (287 / 1000 : ℝ) ∧
    Wt 0 3 = 0 ∧ Wt 0 4 = 0 ∧
  -- Row 1 (W̃_{2,:})
  Wt 1 0 ≤ epsConst ∧ Wt 1 1 = 0 ∧ Wt 1 2 = 0 ∧
    (29 / 100 : ℝ) ≤ Wt 1 3 ∧ (196 / 1000 : ℝ) ≤ Wt 1 4 ∧
  -- Row 2 (W̃_{3,:})
  Wt 2 1 ≤ epsConst ∧ (335 / 10000 : ℝ) ≤ Wt 2 2 ∧
    (21 / 100 : ℝ) ≤ Wt 2 3 ∧ Wt 2 4 ≤ (15 / 1000 : ℝ) ∧
  -- Row 3 (W̃_{4,:})
  (7 / 100 : ℝ) ≤ Wt 3 1 ∧ Wt 3 2 ≤ epsConst ∧
    (27 / 100 : ℝ) ≤ Wt 3 3 ∧ Wt 3 4 ≤ (22 / 1000 : ℝ) ∧
  -- Row 4 (W̃_{5,:})
  Wt 4 3 ≤ epsConst ∧ (767 / 1000 : ℝ) ≤ Wt 4 4 ∧
  -- Row 5 (W̃_{6,:})
  (62 / 100 : ℝ) ≤ Wt 5 0 ∧ Wt 5 2 ≤ (32 / 100 : ℝ) ∧
    Wt 5 3 ≤ (21 / 100 : ℝ) ∧ Wt 5 4 ≤ epsConst

/-- The explicit rational perturbation matrix `W_ε` satisfies all 24 Figure-6 constraints. -/
theorem matWepsReal_satisfiesFig6 : SatisfiesFig6 matWepsReal := by
  unfold SatisfiesFig6 epsConst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    norm_num [matWepsReal, ratMatToReal, matWeps]

/-- The exact irrational factor `W` itself satisfies all 24 Figure-6 constraints (yielding
`Claim 7` as an immediate corollary of `Lemma 8`). -/
theorem matW_satisfiesFig6 : SatisfiesFig6 matW := by
  rcases sqrt_two_tight_bounds with ⟨hlo, hhi⟩
  unfold SatisfiesFig6 epsConst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    (simp only [matW, matWQ2, Q2.eval]; norm_num; try linarith)

/-! ## Section 2: Constructive Rational Constraint Propagation (`Lemma 8`, `Claims 10–15`) -/

/-- Normalized Type-4 pattern on `L : Matrix (Fin 6) (Fin 5) ℝ` incorporating the zero pattern
and WLOG assumptions `(A1) L₆,₃ = max{L₆,₃, L₆,₄, L₆,₅}` and `(A2) L₅,₄ = max{L₅,₄, L₅,₅}`. -/
def IsType4Normalized (L : Matrix (Fin 6) (Fin 5) ℝ) : Prop :=
  0 < L 0 0 ∧ L 0 1 = 0 ∧ L 0 2 = 0 ∧ L 0 3 = 0 ∧ L 0 4 = 0 ∧
  L 1 0 = 0 ∧ 0 < L 1 1 ∧ L 1 2 = 0 ∧ L 1 3 = 0 ∧ L 1 4 = 0 ∧
  L 5 3 ≤ L 5 2 ∧ L 5 4 ≤ L 5 2 ∧ L 4 4 ≤ L 4 3

/-- Any Type-4 matrix (`k = 3, k₁ = 1, k₂ = 1`) admits a column permutation placing it into
`IsType4Normalized` form (enforcing both the zero pattern and `(A1)`–`(A2)`). -/
theorem exists_type4_normalized {L : Matrix (Fin 6) (Fin 5) ℝ}
    (hk0 : (colSet0 L).card = 3) (hk1 : (colSet1 L).card = 1) (hk2 : (colSet2 L).card = 1) :
    ∃ τ : Equiv.Perm (Fin 5), IsType4Normalized (fun i j => L i (τ j)) := by
  classical
  rcases Finset.card_eq_one.mp hk1 with ⟨a0, ha0⟩
  rcases Finset.card_eq_one.mp hk2 with ⟨a1, ha1⟩
  rcases Finset.card_eq_three.mp hk0 with ⟨b0, b1, b2, hb01, hb02, hb12, hb⟩
  have hmem0 : a0 ∈ colSet1 L := by rw [ha0]; simp
  have hmem1 : a1 ∈ colSet2 L := by rw [ha1]; simp
  have hmb0 : b0 ∈ colSet0 L := by rw [hb]; simp
  have hmb1 : b1 ∈ colSet0 L := by rw [hb]; simp
  have hmb2 : b2 ∈ colSet0 L := by rw [hb]; simp
  -- Sort {b0, b1, b2} into (c2, c3, c4) so L 5 c2 = max and L 4 c3 >= L 4 c4:
  have hsort3 : ∃ c2 c3 c4 : Fin 5,
      c2 ∈ colSet0 L ∧ c3 ∈ colSet0 L ∧ c4 ∈ colSet0 L ∧
      c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4 ∧
      L 5 c3 ≤ L 5 c2 ∧ L 5 c4 ≤ L 5 c2 ∧ L 4 c4 ≤ L 4 c3 := by
    have hpair : ∀ x y : Fin 5, x ∈ colSet0 L → y ∈ colSet0 L → x ≠ y →
        ∀ z : Fin 5, z ∈ colSet0 L → z ≠ x → z ≠ y →
        L 5 x ≤ L 5 z → L 5 y ≤ L 5 z →
        ∃ c2 c3 c4 : Fin 5,
          c2 ∈ colSet0 L ∧ c3 ∈ colSet0 L ∧ c4 ∈ colSet0 L ∧
          c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4 ∧
          L 5 c3 ≤ L 5 c2 ∧ L 5 c4 ≤ L 5 c2 ∧ L 4 c4 ≤ L 4 c3 := fun x y hx hy hxy z hz hzx hzy hxz hyz => by
      rcases le_total (L 4 y) (L 4 x) with hle | hle
      · exact ⟨z, x, y, hz, hx, hy, hzx, hzy, hxy, hxz, hyz, hle⟩
      · exact ⟨z, y, x, hz, hy, hx, hzy, hzx, hxy.symm, hyz, hxz, hle⟩
    rcases le_total (L 5 b1) (L 5 b0) with h10 | h01
    · rcases le_total (L 5 b2) (L 5 b0) with h20 | h02
      · exact hpair b1 b2 hmb1 hmb2 hb12 b0 hmb0 hb01 hb02 h10 h20
      · exact hpair b0 b1 hmb0 hmb1 hb01 b2 hmb2 hb02.symm hb12.symm h02 (le_trans h10 h02)
    · rcases le_total (L 5 b2) (L 5 b1) with h21 | h12
      · exact hpair b0 b2 hmb0 hmb2 hb02 b1 hmb1 hb01.symm hb12 h01 h21
      · exact hpair b0 b1 hmb0 hmb1 hb01 b2 hmb2 hb02.symm hb12.symm (le_trans h01 h12) h12
  rcases hsort3 with ⟨c2, c3, c4, hmc2, hmc3, hmc4, hc23, hc24, hc34, h53, h54, h44⟩
  have h01 : a0 ≠ a1 := fun h => by
    subst h; linarith [(Finset.mem_filter.mp hmem0).2.1, (Finset.mem_filter.mp hmem1).2.1]
  have h0c2 : a0 ≠ c2 := fun h => by
    subst h; linarith [(Finset.mem_filter.mp hmem0).2.1, (Finset.mem_filter.mp hmc2).2.1]
  have h0c3 : a0 ≠ c3 := fun h => by
    subst h; linarith [(Finset.mem_filter.mp hmem0).2.1, (Finset.mem_filter.mp hmc3).2.1]
  have h0c4 : a0 ≠ c4 := fun h => by
    subst h; linarith [(Finset.mem_filter.mp hmem0).2.1, (Finset.mem_filter.mp hmc4).2.1]
  have h1c2 : a1 ≠ c2 := fun h => by
    subst h; linarith [(Finset.mem_filter.mp hmem1).2.2, (Finset.mem_filter.mp hmc2).2.2]
  have h1c3 : a1 ≠ c3 := fun h => by
    subst h; linarith [(Finset.mem_filter.mp hmem1).2.2, (Finset.mem_filter.mp hmc3).2.2]
  have h1c4 : a1 ≠ c4 := fun h => by
    subst h; linarith [(Finset.mem_filter.mp hmem1).2.2, (Finset.mem_filter.mp hmc4).2.2]
  let f : Fin 5 → Fin 5 := ![a0, a1, c2, c3, c4]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢
    all_goals first | rfl | exact absurd hij h01 | exact absurd hij h0c2 | exact absurd hij h0c3 |
      exact absurd hij h0c4 | exact absurd hij h1c2 | exact absurd hij h1c3 |
      exact absurd hij h1c4 | exact absurd hij hc23 | exact absurd hij hc24 |
      exact absurd hij hc34 | exact absurd hij.symm h01 | exact absurd hij.symm h0c2 |
      exact absurd hij.symm h0c3 | exact absurd hij.symm h0c4 | exact absurd hij.symm h1c2 |
      exact absurd hij.symm h1c3 | exact absurd hij.symm h1c4 | exact absurd hij.symm hc23 |
      exact absurd hij.symm hc24 | exact absurd hij.symm hc34
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hA0 := (Finset.mem_filter.mp hmem0).2
  have hA1 := (Finset.mem_filter.mp hmem1).2
  have hC2 := (Finset.mem_filter.mp hmc2).2
  have hC3 := (Finset.mem_filter.mp hmc3).2
  have hC4 := (Finset.mem_filter.mp hmc4).2
  exact ⟨τ, hA0.1, hA1.1, hC2.1, hC3.1, hC4.1, hA0.2, hA1.2, hC2.2, hC3.2, hC4.2, h53, h54, h44⟩

private theorem simple_ub_mul {L : Matrix (Fin 6) (Fin 5) ℝ} {R : Matrix (Fin 5) (Fin 5) ℝ}
    {Wt : Matrix (Fin 6) (Fin 5) ℝ} (hL : IsNonnegMat L) (hR : IsNonnegMat R)
    (hmul : L * R = Wt) (i : Fin 6) (k j : Fin 5) :
    L i k * R k j ≤ Wt i j := by
  have h := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply] at h
  rw [← h]
  exact Finset.single_le_sum (fun t _ => mul_nonneg (hL i t) (hR t j)) (Finset.mem_univ k)

private theorem row0_eq_L00_mul {L : Matrix (Fin 6) (Fin 5) ℝ} {R : Matrix (Fin 5) (Fin 5) ℝ}
    {Wt : Matrix (Fin 6) (Fin 5) ℝ} (hT4 : IsType4Normalized L) (hmul : L * R = Wt) (j : Fin 5) :
    Wt 0 j = L 0 0 * R 0 j := by
  have h := congrFun (congrFun hmul 0) j
  rw [Matrix.mul_apply, Fin.sum_univ_five] at h
  rcases hT4 with ⟨_, h01, h02, h03, h04, _⟩
  rw [h01, h02, h03, h04] at h
  linarith

private theorem row1_eq_L11_mul {L : Matrix (Fin 6) (Fin 5) ℝ} {R : Matrix (Fin 5) (Fin 5) ℝ}
    {Wt : Matrix (Fin 6) (Fin 5) ℝ} (hT4 : IsType4Normalized L) (hmul : L * R = Wt) (j : Fin 5) :
    Wt 1 j = L 1 1 * R 1 j := by
  have h := congrFun (congrFun hmul 1) j
  rw [Matrix.mul_apply, Fin.sum_univ_five] at h
  rcases hT4 with ⟨_, _, _, _, _, h10, _, h12, h13, h14, _⟩
  rw [h10, h12, h13, h14] at h
  linarith

private theorem R0_eq_zero_of_Wt0_zero {L : Matrix (Fin 6) (Fin 5) ℝ} {R : Matrix (Fin 5) (Fin 5) ℝ}
    {Wt : Matrix (Fin 6) (Fin 5) ℝ} (hT4 : IsType4Normalized L) (hmul : L * R = Wt)
    {j : Fin 5} (h0 : Wt 0 j = 0) : R 0 j = 0 := by
  have heq := row0_eq_L00_mul hT4 hmul j
  rw [h0] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left hT4.1.ne'

private theorem R1_eq_zero_of_Wt1_zero {L : Matrix (Fin 6) (Fin 5) ℝ} {R : Matrix (Fin 5) (Fin 5) ℝ}
    {Wt : Matrix (Fin 6) (Fin 5) ℝ} (hT4 : IsType4Normalized L) (hmul : L * R = Wt)
    {j : Fin 5} (h0 : Wt 1 j = 0) : R 1 j = 0 := by
  have heq := row1_eq_L11_mul hT4 hmul j
  rw [h0] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left hT4.2.2.2.2.2.2.1.ne'

/-- **Claim 12 (Section 4.5):** `0.29 ≤ R₂,₄` and `0.196 ≤ R₂,₅` (in 0-based indices `R 1 3` and
`R 1 4`). -/
theorem claim12_R24_R25 {Wt : Matrix (Fin 6) (Fin 5) ℝ} {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R : Matrix (Fin 5) (Fin 5) ℝ}
    (hFig6 : SatisfiesFig6 Wt) (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hT4 : IsType4Normalized L) (hmul : L * R = Wt) :
    (29 / 100 : ℝ) ≤ R 1 3 ∧ (196 / 1000 : ℝ) ≤ R 1 4 := by
  have hL11_le : L 1 1 ≤ 1 := by
    have hs := hL.2 1
    simp only [Fin.sum_univ_six] at hs
    linarith [hL.1 0 1, hL.1 2 1, hL.1 3 1, hL.1 4 1, hL.1 5 1]
  have h3 := row1_eq_L11_mul hT4 hmul 3
  have h4 := row1_eq_L11_mul hT4 hmul 4
  have hW13 : (29 / 100 : ℝ) ≤ Wt 1 3 := hFig6.2.2.2.2.2.2.2.2.2.1
  have hW14 : (196 / 1000 : ℝ) ≤ Wt 1 4 := hFig6.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨by nlinarith [hR.1 1 3], by nlinarith [hR.1 1 4]⟩

/-- **Claim 13 (Section 4.5):** bounds on column `L_{:,2}` (0-based column `1`):
`L₃,₂ ≤ 0.077`, `L₄,₂ ≤ 0.12`, `L₅,₂ ≤ 4ε`, `L₆,₂ ≤ 6ε`, and `0.8 ≤ L₂,₂`. -/
theorem claim13_col2_bounds {Wt : Matrix (Fin 6) (Fin 5) ℝ} {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R : Matrix (Fin 5) (Fin 5) ℝ}
    (hFig6 : SatisfiesFig6 Wt) (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hT4 : IsType4Normalized L) (hmul : L * R = Wt) :
    L 2 1 ≤ (77 / 1000 : ℝ) ∧ L 3 1 ≤ (12 / 100 : ℝ) ∧
    L 4 1 ≤ 4 * epsConst ∧ L 5 1 ≤ 6 * epsConst ∧ (8 / 10 : ℝ) ≤ L 1 1 := by
  rcases claim12_R24_R25 hFig6 hL hR hT4 hmul with ⟨hR13, hR14⟩
  have hb2 : L 2 1 * R 1 4 ≤ Wt 2 4 := simple_ub_mul hL.1 hR.1 hmul 2 1 4
  have hb3 : L 3 1 * R 1 4 ≤ Wt 3 4 := simple_ub_mul hL.1 hR.1 hmul 3 1 4
  have hb5 : L 5 1 * R 1 4 ≤ Wt 5 4 := simple_ub_mul hL.1 hR.1 hmul 5 1 4
  have hb4 : L 4 1 * R 1 3 ≤ Wt 4 3 := simple_ub_mul hL.1 hR.1 hmul 4 1 3
  have hW24 : Wt 2 4 ≤ 15 / 1000 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW34 : Wt 3 4 ≤ 22 / 1000 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW43 : Wt 4 3 ≤ epsConst := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW54 : Wt 5 4 ≤ epsConst := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hL21 : L 2 1 ≤ 77 / 1000 := by nlinarith [hL.1 2 1]
  have hL31 : L 3 1 ≤ 12 / 100 := by nlinarith [hL.1 3 1]
  have hL41 : L 4 1 ≤ 4 * epsConst := by unfold epsConst at *; nlinarith [hL.1 4 1]
  have hL51 : L 5 1 ≤ 6 * epsConst := by unfold epsConst at *; nlinarith [hL.1 5 1]
  have hs := hL.2 1
  simp only [Fin.sum_univ_six] at hs
  have hL01 : L 0 1 = 0 := hT4.2.1
  have hL11 : 8 / 10 ≤ L 1 1 := by unfold epsConst at *; linarith
  exact ⟨hL21, hL31, hL41, hL51, hL11⟩

/-- **Claim 10 (Section 4.5):** `0.61 ≤ L₆,₃` and `0.9539 ≤ L₅,₄` (0-based `L 5 2` and `L 4 3`). -/
theorem claim10_L63_L54 {Wt : Matrix (Fin 6) (Fin 5) ℝ} {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R : Matrix (Fin 5) (Fin 5) ℝ}
    (hFig6 : SatisfiesFig6 Wt) (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hT4 : IsType4Normalized L) (hmul : L * R = Wt) :
    (61 / 100 : ℝ) ≤ L 5 2 ∧ (9539 / 10000 : ℝ) ≤ L 4 3 := by
  rcases claim12_R24_R25 hFig6 hL hR hT4 hmul with ⟨_, hR14⟩
  rcases claim13_col2_bounds hFig6 hL hR hT4 hmul with ⟨_, _, hL41, hL51, hL11⟩
  have hR00 : R 0 0 = 0 := R0_eq_zero_of_Wt0_zero hT4 hmul hFig6.1
  have hR04 : R 0 4 = 0 := R0_eq_zero_of_Wt0_zero hT4 hmul hFig6.2.2.2.2.2.1
  have hR10 : R 1 0 ≤ 2 * epsConst := by
    have h := simple_ub_mul hL.1 hR.1 hmul 1 1 0
    have hW10 : Wt 1 0 ≤ epsConst := hFig6.2.2.2.2.2.2.1
    unfold epsConst at *
    nlinarith [hR.1 1 0]
  have hL52 : 61 / 100 ≤ L 5 2 := by
    have hW50 : 62 / 100 ≤ Wt 5 0 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmul50 := congrFun (congrFun hmul 5) 0
    rw [Matrix.mul_apply, Fin.sum_univ_five, hR00, mul_zero, zero_add] at hmul50
    have hsumR := hR.2 0
    simp only [Fin.sum_univ_five, hR00, zero_add] at hsumR
    have hA1_3 : L 5 3 ≤ L 5 2 := hT4.2.2.2.2.2.2.2.2.2.2.1
    have hA1_4 : L 5 4 ≤ L 5 2 := hT4.2.2.2.2.2.2.2.2.2.2.2.1
    have hbound : Wt 5 0 ≤ L 5 1 * R 1 0 + L 5 2 * (R 2 0 + R 3 0 + R 4 0) := by
      rw [← hmul50]
      nlinarith [hR.1 2 0, hR.1 3 0, hR.1 4 0]
    have hsum3_le : R 2 0 + R 3 0 + R 4 0 ≤ 1 := by linarith [hR.1 1 0]
    unfold epsConst at *
    nlinarith [hL.1 5 1, hL.1 5 2, hR.1 1 0]
  have hL43 : 9539 / 10000 ≤ L 4 3 := by
    have hW44 : 767 / 1000 ≤ Wt 4 4 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmul44 := congrFun (congrFun hmul 4) 4
    rw [Matrix.mul_apply, Fin.sum_univ_five, hR04, mul_zero, zero_add] at hmul44
    have hsumR := hR.2 4
    simp only [Fin.sum_univ_five, hR04, zero_add] at hsumR
    have hA2 : L 4 4 ≤ L 4 3 := hT4.2.2.2.2.2.2.2.2.2.2.2.2
    -- L 4 2 + L 5 2 <= 1 gives L 4 2 <= 0.39:
    have hL42_le : L 4 2 ≤ 39 / 100 := by
      have hs2 := hL.2 2
      simp only [Fin.sum_univ_six] at hs2
      linarith [hL.1 0 2, hL.1 1 2, hL.1 2 2, hL.1 3 2]
    -- Suppose for contradiction L 4 3 < 9539 / 10000:
    by_contra hlt
    push Not at hlt
    have hL42_lt : L 4 2 ≤ 9539 / 10000 := by linarith
    have hR14_le1 : R 1 4 ≤ 1 := by
      linarith [hR.1 2 4, hR.1 3 4, hR.1 4 4]
    have hrem : R 2 4 + R 3 4 + R 4 4 ≤ 1 - 196 / 1000 := by linarith
    have hbound : Wt 4 4 ≤ 4 * epsConst + (9539 / 10000) * (R 2 4 + R 3 4 + R 4 4) := by
      rw [← hmul44]
      nlinarith [hL.1 4 1, hR.1 1 4, hR.1 2 4, hR.1 3 4, hR.1 4 4]
    unfold epsConst at *
    linarith
  exact ⟨hL52, hL43⟩

/-- **Published-proof erratum refutation (`[CKMSW16-E1]`, Claim 14 L1042/L1063):**
the literal intermediate inequality `max{a₂, a₃, a₄, 2x - y} ≤ max{a₂, a₃, a₄} + 2x` printed in
the proof of Claim 14 is FALSE when `a₂, a₃, a₄ < 0` (witnessed by `a₂ = a₃ = a₄ = -1/10`,
`x = 1/100`, `y = 0`, where `LHS = 1/50 > -2/25 = RHS`). -/
theorem claim14_published_intermediate_ineq_false :
    ∃ (a2 a3 a4 x y : ℝ), 0 ≤ x ∧ 0 ≤ y ∧
      max (max a2 (max a3 a4)) (2 * x - y) > max a2 (max a3 a4) + 2 * x := by
  refine ⟨-1 / 10, -1 / 10, -1 / 10, 1 / 100, 0, by norm_num, by norm_num, ?_⟩
  norm_num

/-- **Repaired Claim 14 (Section 4.5, `[CKMSW16-E1]`):**
avoids the false intermediate `max` inequality by directly bounding each term of
`(2 L_{3,:} - L_{6,:}) · R_{:,4}` and `(2 L_{4,:} - L_{6,:}) · R_{:,4}`, establishing the
strengthened bounds `21 / 200 ≤ L 2 4` and `33 / 200 ≤ L 3 4` and hence
`R₅,₂ ≤ 50ε` and `R₅,₃ ≤ 23ε` (0-based `R 4 1` and `R 4 2`). -/
theorem claim14_R52_R53_repaired {Wt : Matrix (Fin 6) (Fin 5) ℝ} {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R : Matrix (Fin 5) (Fin 5) ℝ}
    (hFig6 : SatisfiesFig6 Wt) (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hT4 : IsType4Normalized L) (hmul : L * R = Wt) :
    (21 / 200 : ℝ) ≤ L 2 4 ∧ (33 / 200 : ℝ) ≤ L 3 4 ∧
    R 4 1 ≤ 50 * epsConst ∧ R 4 2 ≤ 23 * epsConst := by
  rcases claim13_col2_bounds hFig6 hL hR hT4 hmul with ⟨hL21, hL31, _, _, _⟩
  rcases claim10_L63_L54 hFig6 hL hR hT4 hmul with ⟨hL52, hL43⟩
  have hR03 : R 0 3 = 0 := R0_eq_zero_of_Wt0_zero hT4 hmul hFig6.2.2.2.2.1
  have hsumR3 := hR.2 3
  simp only [Fin.sum_univ_five, hR03, zero_add] at hsumR3
  have hs2 := hL.2 2
  simp only [Fin.sum_univ_six] at hs2
  have hs3 := hL.2 3
  simp only [Fin.sum_univ_six] at hs3
  have hL22_le : L 2 2 ≤ 1 - L 5 2 := by
    linarith [hL.1 0 2, hL.1 1 2, hL.1 3 2, hL.1 4 2]
  have hL32_le : L 3 2 ≤ 1 - L 5 2 := by
    linarith [hL.1 0 2, hL.1 1 2, hL.1 2 2, hL.1 4 2]
  have hL23_le : L 2 3 ≤ 461 / 10000 := by
    linarith [hL.1 0 3, hL.1 1 3, hL.1 3 3, hL.1 5 3]
  have hL33_le : L 3 3 ≤ 461 / 10000 := by
    linarith [hL.1 0 3, hL.1 1 3, hL.1 2 3, hL.1 5 3]
  -- Part 1: 2 * Wt 2 3 - Wt 5 3 >= 0.21 forces 2 * L 2 4 >= 0.21 => L 2 4 >= 21 / 200.
  have hL24 : 21 / 200 ≤ L 2 4 := by
    have hW23 : 21 / 100 ≤ Wt 2 3 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hW53 : Wt 5 3 ≤ 21 / 100 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hm23 := congrFun (congrFun hmul 2) 3
    have hm53 := congrFun (congrFun hmul 5) 3
    rw [Matrix.mul_apply, Fin.sum_univ_five, hR03, mul_zero, zero_add] at hm23 hm53
    have hc1 : 2 * L 2 1 - L 5 1 ≤ 17 / 100 := by linarith [hL.1 5 1]
    have hc2 : 2 * L 2 2 - L 5 2 ≤ 17 / 100 := by linarith
    have hc3 : 2 * L 2 3 - L 5 3 ≤ 17 / 100 := by linarith [hL.1 5 3]
    have hc4 : 2 * L 2 4 - L 5 4 ≤ 2 * L 2 4 := by linarith [hL.1 5 4]
    by_contra hlt
    push Not at hlt
    have hcomb : 2 * Wt 2 3 - Wt 5 3 ≤
        (17 / 100) * (R 1 3 + R 2 3 + R 3 3) + (2 * L 2 4) * R 4 3 := by
      rw [← hm23, ← hm53]
      nlinarith only [hc1, hc2, hc3, hc4, hR.1 1 3, hR.1 2 3, hR.1 3 3, hR.1 4 3]
    rcases eq_or_lt_of_le (hR.1 4 3) with h0 | hpos
    · rw [← h0] at hcomb hsumR3
      linarith only [hW23, hW53, hcomb, hsumR3]
    · have hstrict : (2 * L 2 4) * R 4 3 < (21 / 100) * R 4 3 := by
        nlinarith only [hlt, hpos]
      linarith only [hW23, hW53, hcomb, hstrict, hsumR3, hR.1 1 3, hR.1 2 3, hR.1 3 3]
  -- Part 2: 2 * Wt 3 3 - Wt 5 3 >= 0.33 forces 2 * L 3 4 >= 0.33 => L 3 4 >= 33 / 200.
  have hL34 : 33 / 200 ≤ L 3 4 := by
    have hW33 : 27 / 100 ≤ Wt 3 3 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hW53 : Wt 5 3 ≤ 21 / 100 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hm33 := congrFun (congrFun hmul 3) 3
    have hm53 := congrFun (congrFun hmul 5) 3
    rw [Matrix.mul_apply, Fin.sum_univ_five, hR03, mul_zero, zero_add] at hm33 hm53
    have hc1 : 2 * L 3 1 - L 5 1 ≤ 24 / 100 := by linarith only [hL31, hL.1 5 1]
    have hc2 : 2 * L 3 2 - L 5 2 ≤ 24 / 100 := by linarith only [hL32_le, hL52]
    have hc3 : 2 * L 3 3 - L 5 3 ≤ 24 / 100 := by linarith only [hL33_le, hL.1 5 3]
    have hc4 : 2 * L 3 4 - L 5 4 ≤ 2 * L 3 4 := by linarith only [hL.1 5 4]
    by_contra hlt
    push Not at hlt
    have hcomb : 2 * Wt 3 3 - Wt 5 3 ≤
        (24 / 100) * (R 1 3 + R 2 3 + R 3 3) + (2 * L 3 4) * R 4 3 := by
      rw [← hm33, ← hm53]
      nlinarith only [hc1, hc2, hc3, hc4, hR.1 1 3, hR.1 2 3, hR.1 3 3, hR.1 4 3]
    rcases eq_or_lt_of_le (hR.1 4 3) with h0 | hpos
    · rw [← h0] at hcomb hsumR3
      linarith only [hW33, hW53, hcomb, hsumR3]
    · have hstrict : (2 * L 3 4) * R 4 3 < (33 / 100) * R 4 3 := by
        nlinarith only [hlt, hpos]
      linarith only [hW33, hW53, hcomb, hstrict, hsumR3, hR.1 1 3, hR.1 2 3, hR.1 3 3]
  have hR41 : R 4 1 ≤ 50 * epsConst := by
    have h := simple_ub_mul hL.1 hR.1 hmul 2 4 1
    have hW21 : Wt 2 1 ≤ epsConst := hFig6.2.2.2.2.2.2.2.2.2.2.2.1
    nlinarith only [h, hW21, hL24, hR.1 4 1]
  have hR42 : R 4 2 ≤ 23 * epsConst := by
    have h := simple_ub_mul hL.1 hR.1 hmul 3 4 2
    have hW32 : Wt 3 2 ≤ epsConst := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    nlinarith only [h, hW32, hL34, hR.1 4 2]
  exact ⟨hL24, hL34, hR41, hR42⟩

/-- **Claim 15 (Section 4.5):** bounds `0.8 ≤ R₁,₂`, `0.286 ≤ R₁,₃`, `L₃,₁ ≤ 2ε`, `L₄,₁ ≤ 4ε`,
and `L₄,₄ ≤ 10ε` (0-based `R 0 1`, `R 0 2`, `L 2 0`, `L 3 0`, `L 3 3`). -/
theorem claim15_bounds {Wt : Matrix (Fin 6) (Fin 5) ℝ} {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R : Matrix (Fin 5) (Fin 5) ℝ}
    (hFig6 : SatisfiesFig6 Wt) (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hT4 : IsType4Normalized L) (hmul : L * R = Wt) :
    (8 / 10 : ℝ) ≤ R 0 1 ∧ (286 / 1000 : ℝ) ≤ R 0 2 ∧
    L 2 0 ≤ 2 * epsConst ∧ L 3 0 ≤ 4 * epsConst ∧ L 3 3 ≤ 10 * epsConst := by
  rcases claim10_L63_L54 hFig6 hL hR hT4 hmul with ⟨hL52, _⟩
  rcases claim14_R52_R53_repaired hFig6 hL hR hT4 hmul with ⟨_, _, _, hR42⟩
  have hL00_le : L 0 0 ≤ 1 := by
    have hs := hL.2 0; simp only [Fin.sum_univ_six] at hs
    linarith [hL.1 1 0, hL.1 2 0, hL.1 3 0, hL.1 4 0, hL.1 5 0]
  have hR01_le : R 0 1 ≤ 1 := by
    have hs := hR.2 1; simp only [Fin.sum_univ_five] at hs
    linarith [hR.1 1 1, hR.1 2 1, hR.1 3 1, hR.1 4 1]
  have hW01 : 8 / 10 ≤ Wt 0 1 := hFig6.2.1
  have hW02_lo : 286 / 1000 ≤ Wt 0 2 := hFig6.2.2.1
  have hW02_hi : Wt 0 2 ≤ 287 / 1000 := hFig6.2.2.2.1
  have hrow01 := row0_eq_L00_mul hT4 hmul 1
  have hrow02 := row0_eq_L00_mul hT4 hmul 2
  have hR01 : 8 / 10 ≤ R 0 1 := by nlinarith [hR.1 0 1]
  have hR02 : 286 / 1000 ≤ R 0 2 := by nlinarith [hR.1 0 2]
  have hL00 : 8 / 10 ≤ L 0 0 := by nlinarith [hL.1 0 0]
  have hL20 : L 2 0 ≤ 2 * epsConst := by
    have h := simple_ub_mul hL.1 hR.1 hmul 2 0 1
    have hW21 : Wt 2 1 ≤ epsConst := hFig6.2.2.2.2.2.2.2.2.2.2.2.1
    unfold epsConst at *; nlinarith [hL.1 2 0]
  have hR02_ub : R 0 2 ≤ 36 / 100 := by nlinarith [hR.1 0 2]
  have hR22_ub : R 2 2 ≤ 53 / 100 := by
    have h := simple_ub_mul hL.1 hR.1 hmul 5 2 2
    have hW52 : Wt 5 2 ≤ 32 / 100 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    nlinarith [hR.1 2 2]
  have hR12 : R 1 2 = 0 := R1_eq_zero_of_Wt1_zero hT4 hmul hFig6.2.2.2.2.2.2.2.2.1
  have hR32_lb : 1 / 10 ≤ R 3 2 := by
    have hs := hR.2 2
    simp only [Fin.sum_univ_five, hR12] at hs
    unfold epsConst at *
    linarith
  have hW32 : Wt 3 2 ≤ epsConst := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL33 : L 3 3 ≤ 10 * epsConst := by
    have h := simple_ub_mul hL.1 hR.1 hmul 3 3 2
    unfold epsConst at *; nlinarith [hL.1 3 3]
  have hL30 : L 3 0 ≤ 4 * epsConst := by
    have h := simple_ub_mul hL.1 hR.1 hmul 3 0 2
    unfold epsConst at *; nlinarith [hL.1 3 0]
  exact ⟨hR01, hR02, hL20, hL30, hL33⟩

/-- **Claim 11 (Section 4.5):** `0.346 ≤ L₄,₃` and `0.0465 ≤ max{L₃,₃, L₃,₄}` (0-based `L 3 2`
and `max (L 2 2) (L 2 3)`). -/
theorem claim11_L43_maxL33_L34 {Wt : Matrix (Fin 6) (Fin 5) ℝ} {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R : Matrix (Fin 5) (Fin 5) ℝ}
    (hFig6 : SatisfiesFig6 Wt) (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hT4 : IsType4Normalized L) (hmul : L * R = Wt) :
    (346 / 1000 : ℝ) ≤ L 3 2 ∧ (465 / 10000 : ℝ) ≤ max (L 2 2) (L 2 3) := by
  rcases claim14_R52_R53_repaired hFig6 hL hR hT4 hmul with ⟨_, _, hR41, hR42⟩
  rcases claim15_bounds hFig6 hL hR hT4 hmul with ⟨hR01, hR02, hL20, hL30, hL33⟩
  have hR11 : R 1 1 = 0 := R1_eq_zero_of_Wt1_zero hT4 hmul hFig6.2.2.2.2.2.2.2.1
  have hR12 : R 1 2 = 0 := R1_eq_zero_of_Wt1_zero hT4 hmul hFig6.2.2.2.2.2.2.2.2.1
  have hL34_le1 : L 3 4 ≤ 1 := by
    have hs := hL.2 4; simp only [Fin.sum_univ_six] at hs
    linarith [hL.1 0 4, hL.1 1 4, hL.1 2 4, hL.1 4 4, hL.1 5 4]
  have hL24_le1 : L 2 4 ≤ 1 := by
    have hs := hL.2 4; simp only [Fin.sum_univ_six] at hs
    linarith [hL.1 0 4, hL.1 1 4, hL.1 3 4, hL.1 4 4, hL.1 5 4]
  have hR_le1 : R 0 1 ≤ 1 ∧ R 3 1 ≤ 1 ∧ R 0 2 ≤ 1 := by
    have hs1 := hR.2 1; have hs2 := hR.2 2
    simp only [Fin.sum_univ_five, hR11, hR12] at hs1 hs2
    exact ⟨by linarith [hR.1 2 1, hR.1 3 1, hR.1 4 1],
      by linarith [hR.1 0 1, hR.1 2 1, hR.1 4 1],
      by linarith [hR.1 2 2, hR.1 3 2, hR.1 4 2]⟩
  have hL32 : 346 / 1000 ≤ L 3 2 := by
    have hW31 : 7 / 100 ≤ Wt 3 1 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hm := congrFun (congrFun hmul 3) 1
    rw [Matrix.mul_apply, Fin.sum_univ_five, hR11, mul_zero] at hm
    have hs1 := hR.2 1
    simp only [Fin.sum_univ_five, hR11] at hs1
    have hR21_le : R 2 1 ≤ 1 - R 0 1 := by linarith [hR.1 3 1, hR.1 4 1]
    have hbound : Wt 3 1 ≤ L 3 0 + L 3 2 * (1 - R 0 1) + L 3 3 + R 4 1 := by
      rw [← hm]
      nlinarith [hL.1 3 0, hL.1 3 2, hL.1 3 3, hL.1 3 4, hR.1 0 1, hR.1 2 1, hR.1 3 1, hR.1 4 1]
    unfold epsConst at *
    nlinarith [hL.1 3 2]
  have hmax : 465 / 10000 ≤ max (L 2 2) (L 2 3) := by
    have hW22 : 335 / 10000 ≤ Wt 2 2 := hFig6.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hm := congrFun (congrFun hmul 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_five, hR12, mul_zero] at hm
    have hs2 := hR.2 2
    simp only [Fin.sum_univ_five, hR12] at hs2
    have hR23_le : R 2 2 + R 3 2 ≤ 1 - R 0 2 := by linarith [hR.1 4 2]
    let m := max (L 2 2) (L 2 3)
    have hm_nn : 0 ≤ m := le_trans (hL.1 2 2) (le_max_left _ _)
    have hbound : Wt 2 2 ≤ L 2 0 + m * (1 - R 0 2) + R 4 2 := by
      rw [← hm]
      have h1 : L 2 2 * R 2 2 ≤ m * R 2 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (hR.1 2 2)
      have h2 : L 2 3 * R 3 2 ≤ m * R 3 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (hR.1 3 2)
      nlinarith [hL.1 2 0, hL.1 2 4, hR.1 0 2, hR.1 4 2]
    unfold epsConst at *
    nlinarith
  exact ⟨hL32, hmax⟩

/-- **Lemma 8 (Section 4.5):** for EVERY `6 × 5` stochastic matrix `Wt` satisfying Figure 6,
there exists NO Type-4 stochastic NMF `Wt = L * R` (`k = 3, k₁ = 1, k₂ = 1`). -/
theorem lemma8_no_type4_of_fig6 {Wt : Matrix (Fin 6) (Fin 5) ℝ} (hFig6 : SatisfiesFig6 Wt)
    {L : Matrix (Fin 6) (Fin 5) ℝ} {R : Matrix (Fin 5) (Fin 5) ℝ}
    (hL : IsStochasticMat L) (hR : IsStochasticMat R) (hmul : L * R = Wt)
    (hk0 : (colSet0 L).card = 3) (hk1 : (colSet1 L).card = 1) (hk2 : (colSet2 L).card = 1) :
    False := by
  rcases exists_type4_normalized hk0 hk1 hk2 with ⟨τ, hT4⟩
  let L' : Matrix (Fin 6) (Fin 5) ℝ := fun i j => L i (τ j)
  let R' : Matrix (Fin 5) (Fin 5) ℝ := fun j c => R (τ j) c
  have hL' : IsStochasticMat L' := ⟨fun i j => hL.1 i (τ j), fun j => hL.2 (τ j)⟩
  have hR' : IsStochasticMat R' := by
    refine ⟨fun j c => hR.1 (τ j) c, fun c => ?_⟩
    rw [Fintype.sum_equiv τ (fun j => R (τ j) c) (fun j => R j c) (fun _ => rfl)]
    exact hR.2 c
  have hmul' : L' * R' = Wt := by
    ext i c
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun hmul i) c
    rw [Matrix.mul_apply] at h
    rw [← h]
    exact Fintype.sum_equiv τ (fun j => L' i j * R' j c) (fun j => L i j * R j c) (fun _ => rfl)
  rcases claim10_L63_L54 hFig6 hL' hR' hT4 hmul' with ⟨hL52, hL43⟩
  rcases claim11_L43_maxL33_L34 hFig6 hL' hR' hT4 hmul' with ⟨hL32, hmax⟩
  rcases le_max_iff.mp hmax with hL22 | hL23
  · -- Column 2 sum: 0.0465 + 0.346 + 0.61 = 1.0025 > 1!
    have hs2 := hL'.2 2
    simp only [Fin.sum_univ_six] at hs2
    linarith [hL'.1 0 2, hL'.1 1 2, hL'.1 4 2]
  · -- Column 3 sum: 0.0465 + 0.9539 = 1.0004 > 1!
    have hs3 := hL'.2 3
    simp only [Fin.sum_univ_six] at hs3
    linarith [hL'.1 0 3, hL'.1 1 3, hL'.1 3 3, hL'.1 5 3]

/-- **Claim 7 (Section 4.5):** the irrational left factor `W` has no Type-4 stochastic NMF. -/
theorem claim7_W_no_type4 {L : Matrix (Fin 6) (Fin 5) ℝ} {R : Matrix (Fin 5) (Fin 5) ℝ}
    (hL : IsStochasticMat L) (hR : IsStochasticMat R) (hmul : L * R = matW)
    (hk0 : (colSet0 L).card = 3) (hk1 : (colSet1 L).card = 1) (hk2 : (colSet2 L).card = 1) :
    False :=
  lemma8_no_type4_of_fig6 matW_satisfiesFig6 hL hR hmul hk0 hk1 hk2

/-- **Proposition 4(4) (Section 4.5):** `M = [M' | W_ε]` has no Type-4 stochastic NMF. -/
theorem prop4_part4_no_type4 {L : Matrix (Fin 6) (Fin 5) ℝ} {R : Matrix (Fin 5) (Fin 11) ℝ}
    (hL : IsStochasticMat L) (hR : IsStochasticMat R) (hmul : L * R = matMReal)
    (hk0 : (colSet0 L).card = 3) (hk1 : (colSet1 L).card = 1) (hk2 : (colSet2 L).card = 1) :
    False := by
  let R5 : Matrix (Fin 5) (Fin 5) ℝ := fun k j => R k ⟨j.val + 6, by omega⟩
  have hR5 : IsStochasticMat R5 :=
    ⟨fun k j => hR.1 k ⟨j.val + 6, by omega⟩, fun j => hR.2 ⟨j.val + 6, by omega⟩⟩
  have hmul5 : L * R5 = matWepsReal := by
    ext i j
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun hmul i) ⟨j.val + 6, by omega⟩
    rw [Matrix.mul_apply] at h
    have hM : matMReal i ⟨j.val + 6, by omega⟩ = matWepsReal i j := by
      simp [matMReal, matWepsReal, ratMatToReal, matM]
    exact h.trans hM
  exact lemma8_no_type4_of_fig6 matWepsReal_satisfiesFig6 hL hR5 hmul5 hk0 hk1 hk2

/-- **Constructive Appendix B `Proposition 17`:** there exists an explicit `6 × 5` rational
stochastic matrix (`W_ε`) whose columns lie in the convex hull of the columns of `W` (`W * H_ε`)
and which admits no Type-4 stochastic NMF. -/
theorem prop17_exists_rat_no_type4_in_convW :
    ∃ (Wrat : Matrix (Fin 6) (Fin 5) ℚ) (H : Matrix (Fin 5) (Fin 5) ℝ),
      IsStochasticMat Wrat ∧ IsStochasticMat H ∧ matW * H = ratMatToReal Wrat ∧
      ∀ (L : Matrix (Fin 6) (Fin 5) ℝ) (R : Matrix (Fin 5) (Fin 5) ℝ),
        IsStochasticMat L → IsStochasticMat R → L * R = ratMatToReal Wrat →
        (colSet0 L).card = 3 → (colSet1 L).card = 1 → (colSet2 L).card = 1 → False :=
  ⟨matWeps, matHeps, matWeps_stochastic, matHeps_stochastic, matW_mul_matHeps_eq_matWeps,
    fun _ _ hL hR hmul hk0 hk1 hk2 =>
      lemma8_no_type4_of_fig6 matWepsReal_satisfiesFig6 hL hR hmul hk0 hk1 hk2⟩

/-! ## Section 3: `Proposition 4`, `Theorem 2`, `Remark 3`, and Global 5D Uniqueness -/

/-- **Proposition 4 (Section 3.1):** complete four-part classification ruling out rational Type-1
NMFs and excluding Types 2, 3, and 4 altogether. -/
theorem proposition4_complete :
    (∀ (L : Matrix (Fin 6) (Fin 5) ℝ) (R : Matrix (Fin 5) (Fin 11) ℝ),
      IsStochasticMat L → IsStochasticMat R → L * R = matMReal →
      (colSet0 L).card = 1 → (colSet1 L).card = 2 → (colSet2 L).card = 2 →
      (∃ j0 : Fin 5, ∀ i, L i j0 = matW i 0) ∧ ¬ IsRatMat L) ∧
    (∀ (d : ℕ) (L : Matrix (Fin 6) (Fin d) ℝ) (R : Matrix (Fin d) (Fin 11) ℝ),
      IsStochasticMat L → IsStochasticMat R → L * R = matMReal →
      (colSet0 L).card = 2 → (colSet1 L).card = 1 → False) ∧
    (∀ (d : ℕ) (L : Matrix (Fin 6) (Fin d) ℝ) (R : Matrix (Fin d) (Fin 11) ℝ),
      IsStochasticMat L → IsStochasticMat R → L * R = matMReal →
      (colSet0 L).card = 2 → (colSet2 L).card = 1 → False) ∧
    (∀ (L : Matrix (Fin 6) (Fin 5) ℝ) (R : Matrix (Fin 5) (Fin 11) ℝ),
      IsStochasticMat L → IsStochasticMat R → L * R = matMReal →
      (colSet0 L).card = 3 → (colSet1 L).card = 1 → (colSet2 L).card = 1 → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L R hL hR hmul hk0 hk1 hk2
    rcases restrict_nmf_to_M' hR hmul with ⟨hR', hmul'⟩
    exact prop4_part1_type1_irrational hL hR' hmul' hk0 hk1 hk2
  · intro d L R hL hR hmul hk0 hk1
    rcases restrict_nmf_to_M' hR hmul with ⟨hR', hmul'⟩
    exact prop4_part2_no_type2 hL hR' hmul' hk0 hk1
  · intro d L R hL hR hmul hk0 hk2
    rcases restrict_nmf_to_M' hR hmul with ⟨hR', hmul'⟩
    exact prop4_part3_no_type3 hL hR' hmul' hk0 hk2
  · intro L R hL hR hmul hk0 hk1 hk2
    exact prop4_part4_no_type4 hL hR hmul hk0 hk1 hk2

/-- `M` admits no NMF of inner dimension `d < 5` over `ℝ`. -/
theorem matM_no_real_nmf_lt_5 {d : ℕ} (hd : d < 5) : ¬ HasNMF ℝ matMReal d := by
  intro hnmf
  rcases hasStochasticNMF_of_hasNMF matMReal_stochastic hnmf with ⟨d', hd', L, R, hL, hR, hmul⟩
  rcases restrict_nmf_to_M' hR hmul with ⟨hR', hmul'⟩
  rcases type_classification_le_4 (by omega : d' ≤ 4) hL hR' hmul' with ⟨hk0, hk1, _, _, _⟩
  exact prop4_part2_no_type2 hL hR' hmul' hk0 hk1

/-- `M` admits no NMF of inner dimension `d < 6` over `ℚ`. -/
theorem matM_no_rat_nmf_lt_6 {d : ℕ} (hd : d < 6) : ¬ HasNMF ℚ matM d := by
  intro hnmf
  rcases hasStochasticNMF_of_hasNMF matM_stochastic hnmf with ⟨d', hd', hstoch⟩
  rcases lift_rat_stochasticNMF hstoch with ⟨L, R, hL, hR, hmul, hLrat, _⟩
  rcases restrict_nmf_to_M' hR hmul with ⟨hR', hmul'⟩
  rcases type_classification_le_5 (by omega : d' ≤ 5) hL hR' hmul' with
    ⟨hk0, hk1, hk2, _, rfl⟩ | ⟨hk0, hk1, _⟩ | ⟨hk0, hk2, _⟩ | ⟨hk0, hk1, hk2, _, rfl⟩
  · exact (prop4_part1_type1_irrational hL hR' hmul' hk0 hk1 hk2).2 hLrat
  · exact prop4_part2_no_type2 hL hR' hmul' hk0 hk1
  · exact prop4_part3_no_type3 hL hR' hmul' hk0 hk2
  · exact prop4_part4_no_type4 hL hR hmul hk0 hk1 hk2

/-- **Theorem 2 (Part 1):** the nonnegative rank of `M` over `ℝ` is exactly `5`. -/
theorem theorem2_real_nonneg_rank_eq_five : nonnegRank ℝ matMReal = 5 :=
  nonnegRank_eq_of_bounds matM_hasNMF_real_five (fun _ hd => matM_no_real_nmf_lt_5 hd)

/-- **Theorem 2 (Part 2):** the nonnegative rank of `M` over `ℚ` is exactly `6`. -/
theorem theorem2_rat_nonneg_rank_eq_six : nonnegRank ℚ matM = 6 :=
  nonnegRank_eq_of_bounds matM_hasNMF_rat_six (fun _ hd => matM_no_rat_nmf_lt_6 hd)

/-- **Theorem 2 (Cohen–Rothblum 1993 Open Problem Resolution):**
the explicit `6 × 11` stochastic rational matrix `M = [M' | W_ε]` satisfies
`rank_+(M; ℝ) = 5 < 6 = rank_+(M; ℚ)`. -/
theorem theorem2_cohen_rothblum_separation :
    nonnegRank ℝ matMReal = 5 ∧ nonnegRank ℚ matM = 6 ∧
    nonnegRank ℝ matMReal < nonnegRank ℚ matM := by
  rw [theorem2_real_nonneg_rank_eq_five, theorem2_rat_nonneg_rank_eq_six]
  exact ⟨rfl, rfl, by omega⟩

/-- **Remark 3 (Restricted Nonnegative Rank Separation):**
the restricted nonnegative rank of `M` is `5` over `ℝ` (via `M = W · [H' | H_ε]`) and `6` over
`ℚ` (via the 6-vertex polytope factorization `M = L₆ · R₆`). -/
theorem remark3_restricted_nmf_separation :
    restrictedNonnegRank ℝ matMReal = 5 ∧ restrictedNonnegRank ℚ matM = 6 := by
  constructor
  · exact restrictedNonnegRank_eq_of_bounds matM_hasRestrictedNMF_real_five
      (fun _ hd h => matM_no_real_nmf_lt_5 hd (hasNMF_of_hasRestrictedNMF h))
  · exact restrictedNonnegRank_eq_of_bounds matM_hasRestrictedNMF_rat_six
      (fun _ hd h => matM_no_rat_nmf_lt_6 hd (hasNMF_of_hasRestrictedNMF h))

/-- **Global 5-Dimensional Stochastic NMF Uniqueness Corollary (Appendix A, Proposition 16):**
EVERY 5-dimensional stochastic NMF `M = L * R` over `ℝ` coincides with `M = W * [H' | H_ε]`
up to a permutation `σ : Equiv.Perm (Fin 5)` of the columns of `W` and rows of `[H' | H_ε]`. -/
theorem corollary_unique_5d_stochastic_nmf {L : Matrix (Fin 6) (Fin 5) ℝ}
    {R : Matrix (Fin 5) (Fin 11) ℝ} (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hmul : L * R = matMReal) :
    ∃ σ : Equiv.Perm (Fin 5),
      (∀ i j, L i j = matW i (σ j)) ∧ (∀ j c, R j c = matH (σ j) c) := by
  rcases restrict_nmf_to_M' hR hmul with ⟨hR', hmul'⟩
  rcases type_classification_le_5 (le_refl 5) hL hR' hmul' with
    ⟨hk0, hk1, hk2, _, _⟩ | ⟨hk0, hk1, _⟩ | ⟨hk0, hk2, _⟩ | ⟨hk0, hk1, hk2, _, _⟩
  · exact prop16_type1_unique_L_and_R hL hR hmul hk0 hk1 hk2
  · exact False.elim (prop4_part2_no_type2 hL hR' hmul' hk0 hk1)
  · exact False.elim (prop4_part3_no_type3 hL hR' hmul' hk0 hk2)
  · exact False.elim (prop4_part4_no_type4 hL hR hmul hk0 hk1 hk2)

end PNP.CKMSW16ConstraintPropAndIrrationalNMFTheorem
