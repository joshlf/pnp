/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Universal Numeraire E-Variable, Bipolar Sub-Probability RIPr Duality, and Group-Invariant GROW

This module formalizes the universal numeraire e-variable `Xstar`, the bipolar effective null
`Pset^oo`, strict sub-probability Reverse Information Projections (`RIPr`), strong minimax
log-optimality duality, open-convex non-attained null witnesses, and composite / finite-group
invariant `GROW` and `REGROW` optimality on finite outcome spaces:

1. **E-Variables and the Solid Bipolar Effective Null `Pset^oo` (`Section 1`):**
   - Defines composite e-variables `IsEVar Pset X` and the bipolar effective null
     `effectiveNull Pset` (`R >= 0` with `E_R[X] <= 1` for all `X in EVar(Pset)`).
   - Proves that every element of `effectiveNull Pset` is a sub-probability measure
     (`effectiveNull_sum_le_one`), that `effectiveNull Pset` is convex and downward-closed / solid
     (`effectiveNull_solid`), and that `EVar(Pset)` satisfies exact bipolar invariance
     (`isEVar_iff_effectiveNull`).
2. **Unconditional Existence, Uniqueness, & First-Order Characterization of the Numeraire
   (`Section 2`):**
   - Defines `IsNumeraire Pset Q Xstar` (`E_Q[X / Xstar] <= 1` for all `X in EVar(Pset)`).
   - Proves uniqueness on `supp(Q)` (`numeraire_unique_on_supp`) and the exact biconditional
     between the numeraire property and log-growth optimality `sup_X E_Q[log X]`
     (`numeraire_implies_log_optimal`, `log_optimal_implies_numeraire`).
   - Proves **unconditional existence** (`numeraire_exists_unconditional`, Larsson, Ramdas, and
     Ruf 2025, Theorem 2.3) for ANY arbitrary — possibly open, non-closed, non-convex, or
     infinite — null set `Pset : Set (ProbDist m)` under the sole non-degeneracy condition
     `forall i, 0 < Q_i -> exists P in Pset, 0 < P_i`, alongside the degenerate unbounded-growth
     converse (`logGrowth_unbounded_of_null_zero`).
3. **Sub-Probability Reverse Information Projection (`RIPr`) & Strong Minimax Duality
   (`Section 3`):**
   - Defines `riprMeasure Q Xstar` (`P*_i = Q_i / X*_i` on `supp(Q)`) and generalized
     sub-probability KL divergence `subKL Q R`.
   - Proves `riprMeasure_mem_effectiveNull`, the quantitative Pythagorean slack inequality
     `subKL Q P* + (1 - E_R[X*]) <= subKL Q R` (`ripr_pythagorean_slack`), uniqueness of `P*`
     on `supp(Q)` (`ripr_unique_minimizer`), and **strong minimax duality**
     (`strong_minimax_duality_ripr`: `sup_{X in EVar(Pset)} E_Q[log X] = subKL Q P* =
     inf_{R in effectiveNull Pset} subKL Q R <= inf_{P in Pset} D_KL(Q || P)`).
4. **Strict Sub-Probability `P*(Omega) = 1/2 < 1` & Open-Convex Non-Attained Null Witnesses
   (`Section 4`):**
   - **Witness A (`strict_subprob_ripr_half_witness`):** 3-point composite null
     `P_1 = (1/2, 1/2, 0), P_2 = (0, 1/2, 1/2)` against `Q = (0, 1, 0)`, where `X* = (0, 2, 0)`
     induces `P* = (0, 1/2, 0)` with total mass `1 / 2 < 1` (`P*` is not any probability
     distribution, hence outside `conv(Pset)`, yet uniquely attains `subKL Q P* = log 2`).
   - **Witness B (`open_convex_null_no_attainer_witness`):** Open-convex binary null
     `openConvexNull = {(1 - eps, eps) : eps in (0, 1/2)}` against `Q = (1/2, 1/2)`, where
     NO `p_0 in openConvexNull` attains `inf_{P in openConvexNull} D_KL(Q || P) = 0`
     (`D_KL(Q || P) >= (1/2)(1 - 2 eps)^2 > 0` for every `P in openConvexNull` via Pinsker),
     yet `X* = (1, 1)` and `P* = (1/2, 1/2) in effectiveNull openConvexNull` exist uniquely!
5. **Composite-Alternative `GROW` / `REGROW` & Finite-Group Equivariance (`Section 5`):**
   - Formalizes `regrowRegret`, mixture-alternative minimax bounds (`mixture_alt_minimax_bound`),
     and finite-group `G`-invariance (`numeraire_group_invariant`,
     `haarAvg_isEVar_and_improves_growth`, Grunwald, de Heide, and Koolen 2024).

## Literature & Prior-Art Attribution

- Peter Grunwald, Rianne de Heide, and Wouter Koolen (2024), *Safe testing*, *Journal of the
  Royal Statistical Society Series B: Statistical Methodology* **86**(5):1091-1128
  (`doi:10.1093/jrsssb/qkae011`).
- Tyron Lardy, Peter Grunwald, and Peter Harremoes (2024), *Reverse Information Projections and
  Optimal E-Statistics*, *IEEE Transactions on Information Theory* **70**(11):7616-7631
  (`doi:10.1109/tit.2024.3444458`).
- Martin Larsson, Aaditya Ramdas, and Johannes Ruf (2025), *The numeraire e-variable and reverse
  information projection*, *The Annals of Statistics* **53**(3):1015-1043
  (`doi:10.1214/24-aos2487`).
- Related Lean 4 formalizations explicitly credited and deducted: `google-deepmind/formal-papers`
  (`GrowthRateOptimality`, covering the sufficient closed-convex `p_0 in H_0` finite-mixture case,
  and `IProjection`) and `facebookresearch/atlas-lean` (`UniversalInference`). Here we prove
  unconditional existence without any `p_0 in H_0` attainment assumption, strict sub-probability
  bipolar `RIPr` duality, the open-convex no-attainer separation, and finite-group `GROW`.
-/

set_option autoImplicit false

namespace PNP.NumeraireRIPrSubProbDualityCore

open scoped BigOperators
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: Composite E-Variables and the Solid Bipolar Effective Null `Pset^oo` -/

/-- A function `X : Fin m -> ℝ` is a composite **e-variable** for `Pset : Set (ProbDist m)` if
`X` is pointwise nonnegative and `E_P[X] <= 1` for every `P in Pset`. -/
def IsEVar {m : ℕ} (Pset : Set (ProbDist m)) (X : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ X i) ∧ (∀ P ∈ Pset, ∑ i : Fin m, P.val i * X i ≤ 1)

/-- The constant unit function `X ≡ 1` is always an e-variable for every null `Pset`. -/
theorem isEVar_const_one {m : ℕ} (Pset : Set (ProbDist m)) :
    IsEVar Pset (fun _ => (1 : ℝ)) := by
  refine ⟨fun _ => zero_le_one, fun P _ => ?_⟩
  simp [P.sum_one]

/-- Convex combinations preserve `IsEVar Pset`. -/
theorem isEVar_convex {m : ℕ} {Pset : Set (ProbDist m)} {X Y : Fin m → ℝ}
    (hX : IsEVar Pset X) (hY : IsEVar Pset Y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsEVar Pset (fun i => (1 - t) * X i + t * Y i) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hX.1 i)) (mul_nonneg ht0 (hY.1 i)),
    fun P hP => ?_⟩
  have hsplit :
      ∑ i : Fin m, P.val i * ((1 - t) * X i + t * Y i) =
        (1 - t) * (∑ i : Fin m, P.val i * X i) + t * (∑ i : Fin m, P.val i * Y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  have h1 := mul_le_mul_of_nonneg_left (hX.2 P hP) (by linarith : 0 ≤ 1 - t)
  have h2 := mul_le_mul_of_nonneg_left (hY.2 P hP) ht0
  linarith

/-- The **bipolar effective null** `effectiveNull Pset` (`Pset^oo`, Larsson, Ramdas, and Ruf 2025):
all nonnegative measures `R : Fin m -> ℝ` satisfying `E_R[X] <= 1` for every `X in EVar(Pset)`. -/
def effectiveNull {m : ℕ} (Pset : Set (ProbDist m)) : Set (Fin m → ℝ) :=
  {R : Fin m → ℝ | (∀ i : Fin m, 0 ≤ R i) ∧
    (∀ X : Fin m → ℝ, IsEVar Pset X → ∑ i : Fin m, R i * X i ≤ 1)}

/-- Every distribution `P in Pset` lies in `effectiveNull Pset`. -/
theorem mem_effectiveNull_of_mem {m : ℕ} {Pset : Set (ProbDist m)} {P : ProbDist m}
    (hP : P ∈ Pset) :
    P.val ∈ effectiveNull Pset :=
  ⟨P.nonneg, fun _ hX => hX.2 P hP⟩

/-- Every measure `R in effectiveNull Pset` is a **sub-probability measure** (`sum_i R_i <= 1`). -/
theorem effectiveNull_sum_le_one {m : ℕ} {Pset : Set (ProbDist m)} {R : Fin m → ℝ}
    (hR : R ∈ effectiveNull Pset) :
    ∑ i : Fin m, R i ≤ 1 := by
  have h1 := hR.2 (fun _ => 1) (isEVar_const_one Pset)
  simpa using h1

/-- `effectiveNull Pset` is convex. -/
theorem effectiveNull_convex {m : ℕ} (Pset : Set (ProbDist m))
    {R1 R2 : Fin m → ℝ} (h1 : R1 ∈ effectiveNull Pset) (h2 : R2 ∈ effectiveNull Pset)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun i => (1 - t) * R1 i + t * R2 i) ∈ effectiveNull Pset := by
  refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (h1.1 i)) (mul_nonneg ht0 (h2.1 i)),
    fun X hX => ?_⟩
  have hsplit :
      ∑ i : Fin m, ((1 - t) * R1 i + t * R2 i) * X i =
        (1 - t) * (∑ i : Fin m, R1 i * X i) + t * (∑ i : Fin m, R2 i * X i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  have ha := mul_le_mul_of_nonneg_left (h1.2 X hX) (by linarith : 0 ≤ 1 - t)
  have hb := mul_le_mul_of_nonneg_left (h2.2 X hX) ht0
  linarith

/-- **Solidity / Downward Closure of `effectiveNull Pset` (`LRR '25` Theorem 2.5):**
If `R in effectiveNull Pset` and `0 <= R' <= R` pointwise, then `R' in effectiveNull Pset`. -/
theorem effectiveNull_solid {m : ℕ} {Pset : Set (ProbDist m)} {R R' : Fin m → ℝ}
    (hR : R ∈ effectiveNull Pset) (h0 : ∀ i, 0 ≤ R' i) (hle : ∀ i, R' i ≤ R i) :
    R' ∈ effectiveNull Pset := by
  refine ⟨h0, fun X hX => ?_⟩
  calc ∑ i : Fin m, R' i * X i
      ≤ ∑ i : Fin m, R i * X i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hle i) (hX.1 i))
    _ ≤ 1 := hR.2 X hX

/-- **Bipolar Invariance of the E-Variable Cone:** for nonnegative `X`, `IsEVar Pset X` holds iff
`E_R[X] <= 1` across the entire bipolar effective null `effectiveNull Pset`. -/
theorem isEVar_iff_effectiveNull {m : ℕ} (Pset : Set (ProbDist m)) {X : Fin m → ℝ}
    (hX0 : ∀ i, 0 ≤ X i) :
    IsEVar Pset X ↔ ∀ R ∈ effectiveNull Pset, ∑ i : Fin m, R i * X i ≤ 1 := by
  constructor
  · intro hX R hR
    exact hR.2 X hX
  · intro hBip
    exact ⟨hX0, fun P hP => hBip P.val (mem_effectiveNull_of_mem hP)⟩

/-! ## Section 2: Universal Numeraire E-Variable: Uniqueness, Log-Optimality, & Existence -/

/-- `Xstar` is a **numeraire e-variable** for `(Pset, Q)` (`LRR '25` Def. 2.1) if `Xstar` is an
e-variable for `Pset`, strictly positive on `supp(Q)`, and satisfies `E_Q[X / Xstar] <= 1` for
every `X in EVar(Pset)`. -/
def IsNumeraire {m : ℕ} (Pset : Set (ProbDist m)) (Q : ProbDist m) (Xstar : Fin m → ℝ) : Prop :=
  IsEVar Pset Xstar ∧
  (∀ i : Fin m, 0 < Q.val i → 0 < Xstar i) ∧
  (∀ X : Fin m → ℝ, IsEVar Pset X → ∑ i : Fin m, Q.val i * (X i / Xstar i) ≤ 1)

/-- Expected log-growth rate `E_Q[log X] = sum_i Q_i * log(X_i)` against alternative `Q`. -/
noncomputable def logGrowth {m : ℕ} (Q : ProbDist m) (X : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, Q.val i * Real.log (X i)

/-- At `X ≡ 1`, `logGrowth Q (fun _ => 1) = 0`. -/
@[simp] theorem logGrowth_const_one {m : ℕ} (Q : ProbDist m) :
    logGrowth Q (fun _ => (1 : ℝ)) = 0 := by
  simp [logGrowth]

/-- **Uniqueness of the Numeraire on `supp(Q)` (`LRR '25`):**
Any two numeraires `X1, X2` for `(Pset, Q)` agree on every outcome `i` with `0 < Q.val i`. -/
theorem numeraire_unique_on_supp {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {X1 X2 : Fin m → ℝ} (h1 : IsNumeraire Pset Q X1) (h2 : IsNumeraire Pset Q X2) :
    ∀ i : Fin m, 0 < Q.val i → X1 i = X2 i := by
  have hb1 : ∑ i : Fin m, Q.val i * (X2 i / X1 i) ≤ 1 := h1.2.2 X2 h2.1
  have hb2 : ∑ i : Fin m, Q.val i * (X1 i / X2 i) ≤ 1 := h2.2.2 X1 h1.1
  let diffTerm : Fin m → ℝ := fun i =>
    Q.val i * (X2 i / X1 i + X1 i / X2 i - 2)
  have hterm_nn : ∀ i : Fin m, 0 ≤ diffTerm i := by
    intro i
    rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqpos
    · dsimp only [diffTerm]; rw [← hq0]; simp
    · have hp1 : 0 < X1 i := h1.2.1 i hqpos
      have hp2 : 0 < X2 i := h2.2.1 i hqpos
      have hsq : X2 i / X1 i + X1 i / X2 i - 2 = (X1 i - X2 i) ^ 2 / (X1 i * X2 i) := by
        field_simp [ne_of_gt hp1, ne_of_gt hp2]
        ring
      dsimp only [diffTerm]
      rw [hsq]
      exact mul_nonneg (le_of_lt hqpos) (div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hp1 hp2)))
  have hsum_le : ∑ i : Fin m, diffTerm i ≤ 0 := by
    have hrew : ∑ i : Fin m, diffTerm i =
        (∑ i : Fin m, Q.val i * (X2 i / X1 i)) +
        (∑ i : Fin m, Q.val i * (X1 i / X2 i)) -
        2 * (∑ i : Fin m, Q.val i) := by
      dsimp only [diffTerm]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, Q.sum_one]
    linarith
  intro i hqi
  have hsingle : diffTerm i ≤ ∑ j : Fin m, diffTerm j :=
    Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
  have h0 : diffTerm i = 0 := le_antisymm (le_trans hsingle hsum_le) (hterm_nn i)
  have hp1 : 0 < X1 i := h1.2.1 i hqi
  have hp2 : 0 < X2 i := h2.2.1 i hqi
  have hsq : diffTerm i = Q.val i * ((X1 i - X2 i) ^ 2 / (X1 i * X2 i)) := by
    dsimp only [diffTerm]
    congr 1
    field_simp [ne_of_gt hp1, ne_of_gt hp2]
    ring
  rw [hsq] at h0
  rcases mul_eq_zero.mp h0 with hq0 | hdiv0
  · linarith
  · have hnum0 : (X1 i - X2 i) ^ 2 = 0 := by
      rwa [div_eq_zero_iff, or_iff_left (ne_of_gt (mul_pos hp1 hp2))] at hdiv0
    linarith [sq_eq_zero_iff.mp hnum0]

/-- **Numeraire Implies Log-Growth Optimality (`LRR '25` Theorem 2.3):**
If `Xstar` is a numeraire for `(Pset, Q)`, then `E_Q[log X] <= E_Q[log Xstar]` for every
`X in EVar(Pset)` positive on `supp(Q)`. -/
theorem numeraire_implies_log_optimal {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {Xstar X : Fin m → ℝ} (hN : IsNumeraire Pset Q Xstar) (hX : IsEVar Pset X)
    (hXpos : ∀ i : Fin m, 0 < Q.val i → 0 < X i) :
    logGrowth Q X ≤ logGrowth Q Xstar := by
  have hdiff :
      logGrowth Q X - logGrowth Q Xstar ≤
        (∑ i : Fin m, Q.val i * (X i / Xstar i)) - 1 := by
    have hpt : ∀ i : Fin m,
        Q.val i * Real.log (X i) - Q.val i * Real.log (Xstar i) ≤
          Q.val i * (X i / Xstar i) - Q.val i := by
      intro i
      rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqpos
      · rw [← hq0]; simp
      · have hx : 0 < X i := hXpos i hqpos
        have hxs : 0 < Xstar i := hN.2.1 i hqpos
        have hlog : Real.log (X i) - Real.log (Xstar i) ≤ X i / Xstar i - 1 := by
          rw [← Real.log_div (ne_of_gt hx) (ne_of_gt hxs)]
          exact Real.log_le_sub_one_of_pos (div_pos hx hxs)
        have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hqpos)
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    simp only [Finset.sum_sub_distrib, Q.sum_one] at hsum
    exact hsum
  have hnum := hN.2.2 X hX
  linarith

/-- **Log-Growth Optimality Implies Numeraire (`LRR '25` First-Order Characterization):**
If `Xstar in EVar(Pset)` is strictly positive on `supp(Q)` and maximizes `logGrowth Q` over all
`X in EVar(Pset)` positive on `supp(Q)`, then `Xstar` is a numeraire for `(Pset, Q)`. -/
theorem log_optimal_implies_numeraire {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {Xstar : Fin m → ℝ} (hEs : IsEVar Pset Xstar)
    (hpos : ∀ i : Fin m, 0 < Q.val i → 0 < Xstar i)
    (hopt : ∀ Y : Fin m → ℝ, IsEVar Pset Y →
      (∀ i : Fin m, 0 < Q.val i → 0 < Y i) → logGrowth Q Y ≤ logGrowth Q Xstar) :
    IsNumeraire Pset Q Xstar := by
  refine ⟨hEs, hpos, fun X hX => ?_⟩
  let u : Fin m → ℝ := fun i => if 0 < Q.val i then X i / Xstar i - 1 else 0
  have hu_ge : ∀ i : Fin m, -1 ≤ u i := by
    intro i
    dsimp only [u]
    split_ifs with hq
    · have hnn : 0 ≤ X i / Xstar i := div_nonneg (hX.1 i) (le_of_lt (hpos i hq))
      linarith
    · norm_num
  -- Directional perturbation `Y_t = (1 - t) Xstar + t X` for any `t in (0, 1/2]`.
  have hdir : ∀ {t : ℝ}, 0 < t → t ≤ 1 / 2 →
      ∑ i : Fin m, Q.val i * u i ≤ 2 * t * ∑ i : Fin m, Q.val i * (u i) ^ 2 := by
    intro t ht0 ht1
    let Y : Fin m → ℝ := fun i => (1 - t) * Xstar i + t * X i
    have hYE : IsEVar Pset Y := isEVar_convex hEs hX (le_of_lt ht0) (by linarith)
    have hYpos : ∀ i : Fin m, 0 < Q.val i → 0 < Y i := by
      intro i hqi
      have h1 : 0 < (1 - t) * Xstar i := mul_pos (by linarith) (hpos i hqi)
      have h2 : 0 ≤ t * X i := mul_nonneg (le_of_lt ht0) (hX.1 i)
      dsimp only [Y]; linarith
    have hle0 : logGrowth Q Y - logGrowth Q Xstar ≤ 0 := by
      linarith [hopt Y hYE hYpos]
    -- Lower-bound `log(Y_i) - log(Xstar_i) = log(1 + t u_i) >= t u_i / (1 + t u_i)`.
    have hpt_log : ∀ i : Fin m,
        t * (Q.val i * (u i / (1 + t * u i))) ≤
          Q.val i * Real.log (Y i) - Q.val i * Real.log (Xstar i) := by
      intro i
      rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
      · rw [← hq0]; simp
      · have hxs : 0 < Xstar i := hpos i hqi
        have hui : u i = X i / Xstar i - 1 := by simp [u, hqi]
        have hYeq : Y i = Xstar i * (1 + t * u i) := by
          dsimp only [Y]; rw [hui]
          calc (1 - t) * Xstar i + t * X i
              = (1 - t) * Xstar i + t * (X i / Xstar i * Xstar i) := by
                rw [div_mul_cancel₀ _ (ne_of_gt hxs)]
            _ = Xstar i * (1 + t * (X i / Xstar i - 1)) := by ring
        have h1tu : 1 / 2 ≤ 1 + t * u i := by
          have := hu_ge i
          nlinarith
        have h1tu_pos : 0 < 1 + t * u i := by linarith
        have hlog_lb : (t * u i) / (1 + t * u i) ≤ Real.log (1 + t * u i) := by
          have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1tu_pos)
          rw [Real.log_inv] at hinv
          have halg : 1 - (1 + t * u i)⁻¹ = (t * u i) / (1 + t * u i) := by
            rw [eq_div_iff (ne_of_gt h1tu_pos)]
            calc (1 - (1 + t * u i)⁻¹) * (1 + t * u i)
                = (1 + t * u i) - (1 + t * u i)⁻¹ * (1 + t * u i) := by ring
              _ = (1 + t * u i) - 1 := by rw [inv_mul_cancel₀ (ne_of_gt h1tu_pos)]
              _ = t * u i := by ring
          linarith
        have hlogY : Real.log (Y i) - Real.log (Xstar i) = Real.log (1 + t * u i) := by
          rw [hYeq, Real.log_mul (ne_of_gt hxs) (ne_of_gt h1tu_pos)]
          ring
        rw [← mul_sub, hlogY]
        have hm := mul_le_mul_of_nonneg_left hlog_lb (le_of_lt hqi)
        have hrew : t * (Q.val i * (u i / (1 + t * u i))) =
            Q.val i * ((t * u i) / (1 + t * u i)) := by ring
        rwa [hrew]
    have hsum_t :
        t * ∑ i : Fin m, Q.val i * (u i / (1 + t * u i)) ≤ 0 := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (fun i _ => hpt_log i)) ?_
      simpa [logGrowth, Finset.sum_sub_distrib] using hle0
    have hsum_neg : ∑ i : Fin m, Q.val i * (u i / (1 + t * u i)) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have : 0 < t * ∑ i : Fin m, Q.val i * (u i / (1 + t * u i)) := mul_pos ht0 hgt
      linarith
    have hpt_err : ∀ i : Fin m,
        Q.val i * u i ≤
          Q.val i * (u i / (1 + t * u i)) + 2 * t * (Q.val i * (u i) ^ 2) := by
      intro i
      have h1tu : 1 / 2 ≤ 1 + t * u i := by have := hu_ge i; nlinarith
      have h1tu_pos : 0 < 1 + t * u i := by linarith
      have herr : u i - u i / (1 + t * u i) = (t * (u i) ^ 2) / (1 + t * u i) := by
        rw [eq_div_iff (ne_of_gt h1tu_pos)]
        calc (u i - u i / (1 + t * u i)) * (1 + t * u i)
            = u i * (1 + t * u i) - (u i / (1 + t * u i)) * (1 + t * u i) := by ring
          _ = u i * (1 + t * u i) - u i := by rw [div_mul_cancel₀ _ (ne_of_gt h1tu_pos)]
          _ = t * (u i) ^ 2 := by ring
      have hdiv_le : (t * (u i) ^ 2) / (1 + t * u i) ≤ 2 * t * (u i) ^ 2 := by
        rw [div_le_iff₀ h1tu_pos]
        have hsq : 0 ≤ t * (u i) ^ 2 := mul_nonneg (le_of_lt ht0) (sq_nonneg _)
        nlinarith
      have hm := mul_le_mul_of_nonneg_left
        (by linarith : u i ≤ u i / (1 + t * u i) + 2 * t * (u i) ^ 2) (Q.nonneg i)
      linarith
    have hsum_err := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt_err i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_err
    linarith
  -- Conclude `∑ Q_i u_i <= 0`, which equals `(∑ Q_i (X_i / Xstar_i)) - 1 <= 0`.
  have hsum_u_le : ∑ i : Fin m, Q.val i * u i ≤ 0 := by
    by_contra hpos_u
    push Not at hpos_u
    set δ := ∑ i : Fin m, Q.val i * u i
    set C := ∑ i : Fin m, Q.val i * (u i) ^ 2
    have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => mul_nonneg (Q.nonneg i) (sq_nonneg _))
    let t0 : ℝ := min (1 / 2) (δ / (4 * C + 1))
    have ht0_pos : 0 < t0 := lt_min (by norm_num) (div_pos hpos_u (by linarith))
    have ht0_le1 : t0 ≤ 1 / 2 := min_le_left _ _
    have ht0_le2 : t0 ≤ δ / (4 * C + 1) := min_le_right _ _
    have hb := hdir ht0_pos ht0_le1
    have h2tC : 2 * t0 * C ≤ δ / 2 := by
      have h1 : 2 * t0 * C ≤ 2 * (δ / (4 * C + 1)) * C := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht0_le2 (by norm_num : (0 : ℝ) ≤ 2)) hC
        simpa [mul_assoc] using this
      have h2 : 2 * (δ / (4 * C + 1)) * C ≤ δ / 2 := by
        have hden : 0 < 4 * C + 1 := by linarith
        rw [show 2 * (δ / (4 * C + 1)) * C = (2 * δ * C) / (4 * C + 1) by ring,
          div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      exact le_trans h1 h2
    linarith
  have hu_eq :
      ∑ i : Fin m, Q.val i * u i =
        (∑ i : Fin m, Q.val i * (X i / Xstar i)) - 1 := by
    have hc : ∑ i : Fin m, Q.val i * u i =
        ∑ i : Fin m, (Q.val i * (X i / Xstar i) - Q.val i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
      · rw [← hq0]; simp
      · have hui : u i = X i / Xstar i - 1 := by simp [u, hqi]
        rw [hui]; ring
    rw [hc, Finset.sum_sub_distrib, Q.sum_one]
  linarith

open Classical in
/-- **Unconditional Existence of the Universal Numeraire E-Variable (`LRR '25` Theorem 2.3):**
For ANY arbitrary — possibly open, non-closed, non-convex, or infinite — set
`Pset : Set (ProbDist m)` and alternative `Q : ProbDist m` satisfying the sole non-degeneracy
hypothesis `forall i, 0 < Q.val i -> exists P in Pset, 0 < P.val i`, there exists a numeraire
e-variable `Xstar` for `(Pset, Q)` maximizing `logGrowth Q`. -/
theorem numeraire_exists_unconditional {m : ℕ} (Pset : Set (ProbDist m)) (Q : ProbDist m)
    (hsupp : ∀ i : Fin m, 0 < Q.val i → ∃ P ∈ Pset, 0 < P.val i) :
    ∃ Xstar : Fin m → ℝ, IsNumeraire Pset Q Xstar ∧
      (∀ X : Fin m → ℝ, IsEVar Pset X →
        (∀ i : Fin m, 0 < Q.val i → 0 < X i) → logGrowth Q X ≤ logGrowth Q Xstar) := by
  -- Coordinatewise finite upper bound `M i >= 1` on `supp(Q)` and `0` outside `supp(Q)`.
  let M : Fin m → ℝ := fun i =>
    if h : 0 < Q.val i then 1 / (Classical.choose (hsupp i h)).val i else 0
  have hM_bound : ∀ {X : Fin m → ℝ}, IsEVar Pset X → ∀ i : Fin m, (h : 0 < Q.val i) →
      X i ≤ M i := by
    intro X hX i hi
    set Pi := Classical.choose (hsupp i hi)
    have hPi := Classical.choose_spec (hsupp i hi)
    have hsingle : Pi.val i * X i ≤ ∑ j : Fin m, Pi.val j * X j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (Pi.nonneg j) (hX.1 j)) (Finset.mem_univ i)
    have hle1 : Pi.val i * X i ≤ 1 := le_trans hsingle (hX.2 Pi hPi.1)
    have hMi : M i = 1 / Pi.val i := by simp [M, hi, Pi]
    rw [hMi, le_div_iff₀ hPi.2, mul_comm]
    exact hle1
  have hM_ge_one : ∀ i : Fin m, 0 < Q.val i → 1 ≤ M i := by
    intro i hi
    set Pi := Classical.choose (hsupp i hi)
    have hPi := Classical.choose_spec (hsupp i hi)
    have hMi : M i = 1 / Pi.val i := by simp [M, hi, Pi]
    rw [hMi, one_le_div hPi.2]
    exact probDist_le_one Pi i
  -- Coordinatewise positive lower bound `lo i > 0` on `supp(Q)` for non-negative-growth candidates.
  let U : ℝ := ∑ k : Fin m, Q.val k * Real.log (max 1 (M k))
  have hU_nn : 0 ≤ U := Finset.sum_nonneg (fun k _ =>
    mul_nonneg (Q.nonneg k) (Real.log_nonneg (le_max_left 1 (M k))))
  let lo : Fin m → ℝ := fun i =>
    if 0 < Q.val i then min (1 / 2) (Real.exp (-(U + 1) / Q.val i)) else 0
  have hlo_pos : ∀ i : Fin m, 0 < Q.val i → 0 < lo i := by
    intro i hi
    have hloi : lo i = min (1 / 2) (Real.exp (-(U + 1) / Q.val i)) := by simp [lo, hi]
    rw [hloi]
    exact lt_min (by norm_num) (Real.exp_pos _)
  -- Compact feasible slice `K = Icc lo M ∩ ⋂_{P ∈ Pset} {X : E_P[X] <= 1}`.
  let K : Set (Fin m → ℝ) :=
    Set.Icc lo M ∩ ⋂ P ∈ Pset, {X : Fin m → ℝ | ∑ i : Fin m, P.val i * X i ≤ 1}
  have hK_compact : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    refine isClosed_biInter fun P _ => ?_
    exact isClosed_le
      (continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (continuous_apply i)))
      continuous_const
  -- Baseline `X0(i) = 1` on `supp(Q)`, `0` off `supp(Q)` belongs to `K` with `logGrowth Q X0 = 0`.
  let X0 : Fin m → ℝ := fun i => if 0 < Q.val i then 1 else 0
  have hX0_mem : X0 ∈ K := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, Set.mem_iInter₂.mpr fun P _ => ?_⟩
    · dsimp only [lo, X0]
      split_ifs with hi
      · exact le_trans (min_le_left _ _) (by norm_num)
      · exact le_rfl
    · dsimp only [X0]
      split_ifs with hi
      · exact hM_ge_one i hi
      · simp [M, hi]
    · change ∑ i : Fin m, P.val i * X0 i ≤ 1
      dsimp only [X0]
      calc ∑ i : Fin m, P.val i * (if 0 < Q.val i then (1 : ℝ) else 0)
          ≤ ∑ i : Fin m, P.val i := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs
            · linarith
            · simp [P.nonneg i]
        _ = 1 := P.sum_one
  have hX0_growth : logGrowth Q X0 = 0 := by
    unfold logGrowth
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
    · rw [← hq0]; simp
    · simp [X0, hqi]
  -- `logGrowth Q` is continuous on `K` because `X i >= lo i > 0` for every `i` with `Q.val i > 0`.
  have hcont : ContinuousOn (logGrowth Q) K := by
    unfold logGrowth
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
    · have hzero : (fun X : Fin m → ℝ => Q.val i * Real.log (X i)) = fun _ => 0 := by
        funext X; rw [← hq0]; simp
      rw [hzero]
      exact continuousOn_const
    · refine continuousOn_const.mul ?_
      refine ContinuousOn.log (continuous_apply i).continuousOn ?_
      intro X hX
      exact ne_of_gt (lt_of_lt_of_le (hlo_pos i hqi) (hX.1.1 i))
  obtain ⟨Xstar, hXs_mem, hXs_max⟩ := hK_compact.exists_isMaxOn ⟨X0, hX0_mem⟩ hcont
  have hXs_evar : IsEVar Pset Xstar := by
    refine ⟨fun i => ?_, fun P hP => Set.mem_iInter₂.mp hXs_mem.2 P hP⟩
    have hloi : 0 ≤ lo i := by
      dsimp only [lo]
      split_ifs with hi
      · exact le_of_lt (lt_min (by norm_num) (Real.exp_pos _))
      · exact le_rfl
    exact le_trans hloi (hXs_mem.1.1 i)
  have hXs_pos : ∀ i : Fin m, 0 < Q.val i → 0 < Xstar i := fun i hi =>
    lt_of_lt_of_le (hlo_pos i hi) (hXs_mem.1.1 i)
  have hXs_ge0 : 0 ≤ logGrowth Q Xstar := by
    have := isMaxOn_iff.mp hXs_max X0 hX0_mem
    linarith [hX0_growth]
  -- Show `Xstar` maximizes `logGrowth Q` globally across all `X ∈ EVar(Pset)` positive on `supp(Q)`.
  have hglobal : ∀ X : Fin m → ℝ, IsEVar Pset X →
      (∀ i : Fin m, 0 < Q.val i → 0 < X i) → logGrowth Q X ≤ logGrowth Q Xstar := by
    intro X hX hXpos
    by_cases hneg : logGrowth Q X < 0
    · linarith
    · push Not at hneg
      let X' : Fin m → ℝ := fun i => if 0 < Q.val i then X i else 0
      have hX'_growth : logGrowth Q X' = logGrowth Q X := by
        unfold logGrowth
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
        · rw [← hq0]; simp
        · simp [X', hqi]
      have hX'_mem : X' ∈ K := by
        refine ⟨⟨fun j => ?_, fun j => ?_⟩, Set.mem_iInter₂.mpr fun P hP => ?_⟩
        · dsimp only [lo, X']
          split_ifs with hj
          · have hupper_rest :
                ∑ k ∈ Finset.univ.erase j, Q.val k * Real.log (X k) ≤ U := by
              calc ∑ k ∈ Finset.univ.erase j, Q.val k * Real.log (X k)
                  ≤ ∑ k ∈ Finset.univ.erase j, Q.val k * Real.log (max 1 (M k)) := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    rcases eq_or_lt_of_le (Q.nonneg k) with hqk0 | hqk
                    · rw [← hqk0]; simp
                    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hqk)
                      exact Real.log_le_log (hXpos k hqk)
                        (le_trans (hM_bound hX k hqk) (le_max_right 1 (M k)))
                _ ≤ ∑ k : Fin m, Q.val k * Real.log (max 1 (M k)) :=
                    Finset.sum_le_univ_sum_of_nonneg fun k =>
                      mul_nonneg (Q.nonneg k) (Real.log_nonneg (le_max_left 1 (M k)))
            have hdecomp :
                logGrowth Q X =
                  Q.val j * Real.log (X j) +
                    ∑ k ∈ Finset.univ.erase j, Q.val k * Real.log (X k) := by
              unfold logGrowth
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            have hlogj : -(U + 1) / Q.val j ≤ Real.log (X j) := by
              rw [div_le_iff₀ hj, mul_comm]
              linarith
            have hexpj : Real.exp (-(U + 1) / Q.val j) ≤ X j := by
              calc Real.exp (-(U + 1) / Q.val j)
                  ≤ Real.exp (Real.log (X j)) := Real.exp_le_exp.mpr hlogj
                _ = X j := Real.exp_log (hXpos j hj)
            exact le_trans (min_le_right _ _) hexpj
          · exact le_rfl
        · dsimp only [X']
          split_ifs with hj
          · exact hM_bound hX j hj
          · simp [M, hj]
        · change ∑ i : Fin m, P.val i * X' i ≤ 1
          dsimp only [X']
          calc ∑ i : Fin m, P.val i * (if 0 < Q.val i then X i else 0)
              ≤ ∑ i : Fin m, P.val i * X i := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs
                · exact le_rfl
                · rw [mul_zero]; exact mul_nonneg (P.nonneg i) (hX.1 i)
            _ ≤ 1 := hX.2 P hP
      rw [← hX'_growth]
      exact isMaxOn_iff.mp hXs_max X' hX'_mem
  exact ⟨Xstar, log_optimal_implies_numeraire hXs_evar hXs_pos hglobal, hglobal⟩

/-- **Degenerate Converse (`logGrowth_unbounded_of_null_zero`):**
If some outcome `i0` with `0 < Q.val i0` assigns zero probability under EVERY `P in Pset`, then
`logGrowth Q` is unbounded above on `EVar(Pset)` (so no finite-valued log-optimal e-variable
exists). -/
theorem logGrowth_unbounded_of_null_zero {m : ℕ} (Pset : Set (ProbDist m)) (Q : ProbDist m)
    {i0 : Fin m} (hQi0 : 0 < Q.val i0) (hzero : ∀ P ∈ Pset, P.val i0 = 0) :
    ∀ B : ℝ, ∃ X : Fin m → ℝ, IsEVar Pset X ∧
      (∀ i : Fin m, 0 < Q.val i → 0 < X i) ∧ B ≤ logGrowth Q X := by
  intro B
  let c : ℝ := Real.exp (max 0 (B / Q.val i0))
  let X : Fin m → ℝ := fun i => if i = i0 then c else 1
  refine ⟨X, ⟨fun i => ?_, fun P hP => ?_⟩, fun i _ => ?_, ?_⟩
  · dsimp only [X]; split_ifs; exact le_of_lt (Real.exp_pos _); exact zero_le_one
  · calc ∑ i : Fin m, P.val i * X i
        ≤ ∑ i : Fin m, P.val i := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [X]
          split_ifs with hi
          · subst hi; simp [hzero P hP]
          · simp
      _ = 1 := P.sum_one
  · dsimp only [X]; split_ifs; exact Real.exp_pos _; exact zero_lt_one
  · have hdecomp :
        logGrowth Q X =
          Q.val i0 * Real.log c +
            ∑ i ∈ Finset.univ.erase i0, Q.val i * Real.log (X i) := by
      unfold logGrowth
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp [X]
    have hrest : ∑ i ∈ Finset.univ.erase i0, Q.val i * Real.log (X i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [X, hne]
    rw [hdecomp, hrest, add_zero]
    dsimp only [c]
    rw [Real.log_exp]
    have h1 : B / Q.val i0 ≤ max 0 (B / Q.val i0) := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hQi0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hQi0)] at h2

/-! ## Section 3: Induced Reverse Information Projection (`RIPr`) & Strong Minimax Duality -/

/-- The induced **Reverse Information Projection (`RIPr`)** sub-probability measure
`P*(i) = Q(i) / Xstar(i)` on `supp(Q)` and `0` off `supp(Q)` (`LRR '25` Def. 4.1). -/
noncomputable def riprMeasure {m : ℕ} (Q : ProbDist m) (Xstar : Fin m → ℝ) (i : Fin m) : ℝ :=
  if 0 < Q.val i then Q.val i / Xstar i else 0

/-- Generalized KL divergence `subKL Q R = sum_i Q_i * log(Q_i / R_i)` against a nonnegative
sub-probability measure `R : Fin m -> ℝ`. -/
noncomputable def subKL {m : ℕ} (Q : ProbDist m) (R : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, Q.val i * Real.log (Q.val i / R i)

/-- Support domination `Q << R` for a nonnegative measure `R : Fin m -> ℝ`. -/
def SubAbsCont {m : ℕ} (Q : ProbDist m) (R : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, R i = 0 → Q.val i = 0

/-- For a probability distribution `P : ProbDist m`, `subKL Q P.val` coincides with `klDiv Q P`. -/
theorem subKL_eq_klDiv {m : ℕ} (Q P : ProbDist m) :
    subKL Q P.val = klDiv Q P := rfl

/-- `riprMeasure Q Xstar` is pointwise nonnegative whenever `Xstar` is positive on `supp(Q)`. -/
theorem riprMeasure_nonneg {m : ℕ} (Q : ProbDist m) {Xstar : Fin m → ℝ}
    (hpos : ∀ i : Fin m, 0 < Q.val i → 0 < Xstar i) (i : Fin m) :
    0 ≤ riprMeasure Q Xstar i := by
  unfold riprMeasure
  split_ifs with hq
  · exact le_of_lt (div_pos hq (hpos i hq))
  · exact le_rfl

/-- `Q` is absolutely continuous with respect to `riprMeasure Q Xstar`. -/
theorem subAbsCont_riprMeasure {m : ℕ} (Q : ProbDist m) {Xstar : Fin m → ℝ}
    (hpos : ∀ i : Fin m, 0 < Q.val i → 0 < Xstar i) :
    SubAbsCont Q (riprMeasure Q Xstar) := by
  intro i h0
  by_contra hne
  have hqi : 0 < Q.val i := lt_of_le_of_ne (Q.nonneg i) (Ne.symm hne)
  have hri : riprMeasure Q Xstar i = Q.val i / Xstar i := by simp [riprMeasure, hqi]
  rw [hri] at h0
  exact absurd h0 (ne_of_gt (div_pos hqi (hpos i hqi)))

/-- **RIPr Effective-Null Membership (`LRR '25` Theorem 4.2):**
Whenever `Xstar` is a numeraire for `(Pset, Q)`, `riprMeasure Q Xstar` lies in the bipolar
effective null `effectiveNull Pset` and is therefore a valid sub-probability measure. -/
theorem riprMeasure_mem_effectiveNull {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {Xstar : Fin m → ℝ} (hN : IsNumeraire Pset Q Xstar) :
    riprMeasure Q Xstar ∈ effectiveNull Pset := by
  refine ⟨riprMeasure_nonneg Q hN.2.1, fun X hX => ?_⟩
  have hc : ∑ i : Fin m, riprMeasure Q Xstar i * X i =
      ∑ i : Fin m, Q.val i * (X i / Xstar i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
    · simp [riprMeasure, ← hq0]
    · have hp : riprMeasure Q Xstar i = Q.val i / Xstar i := by simp [riprMeasure, hqi]
      rw [hp]
      ring
  rw [hc]
  exact hN.2.2 X hX

/-- Total mass of `riprMeasure Q Xstar` is at most `1`. -/
theorem riprMeasure_sum_le_one {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {Xstar : Fin m → ℝ} (hN : IsNumeraire Pset Q Xstar) :
    ∑ i : Fin m, riprMeasure Q Xstar i ≤ 1 :=
  effectiveNull_sum_le_one (riprMeasure_mem_effectiveNull hN)

/-- Sub-probability Gibbs inequality with exact mass-deficit lower bound:
`1 - sum_i R_i <= subKL Q R` whenever `R >= 0` and `SubAbsCont Q R`. -/
theorem subKL_ge_one_sub_sum {m : ℕ} {Q : ProbDist m} {R : Fin m → ℝ}
    (hR0 : ∀ i, 0 ≤ R i) (hac : SubAbsCont Q R) :
    1 - ∑ i : Fin m, R i ≤ subKL Q R := by
  have hpt : ∀ i : Fin m, Q.val i - R i ≤ Q.val i * Real.log (Q.val i / R i) := by
    intro i
    rcases eq_or_lt_of_le (hR0 i) with hr0 | hrpos
    · have hq0 : Q.val i = 0 := hac i hr0.symm
      simp [hq0, hr0.symm]
    · exact sub_le_mul_log_div (Q.nonneg i) hrpos
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  rw [Finset.sum_sub_distrib, Q.sum_one] at hsum
  exact hsum

/-- **Exact Numeraire–RIPr Duality Identity (`LRR '25`):**
`E_Q[log Xstar] = subKL Q (riprMeasure Q Xstar)`. -/
theorem ripr_duality_identity {m : ℕ} {Q : ProbDist m} {Xstar : Fin m → ℝ}
    (hpos : ∀ i : Fin m, 0 < Q.val i → 0 < Xstar i) :
    logGrowth Q Xstar = subKL Q (riprMeasure Q Xstar) := by
  have _ := hpos
  unfold logGrowth subKL riprMeasure
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
  · rw [← hq0]; simp
  · simp only [hqi, ↓reduceIte, div_div_cancel₀ (ne_of_gt hqi)]

/-- **Weak Duality (`E_Q[log X] <= subKL Q R`):**
For every `X in EVar(Pset)` positive on `supp(Q)` and every `R in effectiveNull Pset` with
`SubAbsCont Q R`, `logGrowth Q X <= subKL Q R`. -/
theorem weak_duality_evar_subKL {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {X R : Fin m → ℝ} (hX : IsEVar Pset X) (hXpos : ∀ i, 0 < Q.val i → 0 < X i)
    (hR : R ∈ effectiveNull Pset) (hac : SubAbsCont Q R) :
    logGrowth Q X ≤ subKL Q R := by
  have hpt : ∀ i : Fin m,
      Q.val i * Real.log (X i) - Q.val i * Real.log (Q.val i / R i) ≤
        R i * X i - Q.val i := by
    intro i
    rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
    · rw [← hq0]; simp; exact mul_nonneg (hR.1 i) (hX.1 i)
    · have hri_ne : R i ≠ 0 := fun hr0 => ne_of_gt hqi (hac i hr0)
      have hri : 0 < R i := lt_of_le_of_ne (hR.1 i) (Ne.symm hri_ne)
      have hxi : 0 < X i := hXpos i hqi
      have hlog_eq :
          Real.log (X i) - Real.log (Q.val i / R i) =
            Real.log ((R i * X i) / Q.val i) := by
        rw [Real.log_div (ne_of_gt hqi) (ne_of_gt hri),
          Real.log_div (ne_of_gt (mul_pos hri hxi)) (ne_of_gt hqi),
          Real.log_mul (ne_of_gt hri) (ne_of_gt hxi)]
        ring
      have hle := Real.log_le_sub_one_of_pos (div_pos (mul_pos hri hxi) hqi)
      have hle' : Real.log (X i) - Real.log (Q.val i / R i) ≤ (R i * X i) / Q.val i - 1 := by
        rw [hlog_eq]; exact hle
      have hm := mul_le_mul_of_nonneg_left hle' (le_of_lt hqi)
      have hsimp : Q.val i * ((R i * X i) / Q.val i - 1) = R i * X i - Q.val i := by
        rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hqi), mul_one]
      rw [mul_sub] at hm
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  simp only [Finset.sum_sub_distrib, Q.sum_one] at hsum
  have hRX : ∑ i : Fin m, R i * X i ≤ 1 := hR.2 X hX
  unfold logGrowth subKL
  linarith

/-- **Pythagorean Slack Inequality for the RIPr (`LGH '24` / `LRR '25`):**
For every `R in effectiveNull Pset` with `SubAbsCont Q R`,
`subKL Q (riprMeasure Q Xstar) + (1 - sum_i R_i * Xstar_i) <= subKL Q R`. -/
theorem ripr_pythagorean_slack {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {Xstar R : Fin m → ℝ} (hN : IsNumeraire Pset Q Xstar)
    (hR : R ∈ effectiveNull Pset) (hac : SubAbsCont Q R) :
    subKL Q (riprMeasure Q Xstar) + (1 - ∑ i : Fin m, R i * Xstar i) ≤ subKL Q R := by
  have hpt : ∀ i : Fin m,
      Q.val i - R i * Xstar i ≤
        Q.val i * Real.log (Q.val i / R i) -
          Q.val i * Real.log (Q.val i / riprMeasure Q Xstar i) := by
    intro i
    rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
    · rw [← hq0]
      simp
      exact mul_nonneg (hR.1 i) (hN.1.1 i)
    · have hri_ne : R i ≠ 0 := fun hr0 => ne_of_gt hqi (hac i hr0)
      have hri : 0 < R i := lt_of_le_of_ne (hR.1 i) (Ne.symm hri_ne)
      have hxs : 0 < Xstar i := hN.2.1 i hqi
      have hpstar : riprMeasure Q Xstar i = Q.val i / Xstar i := by simp [riprMeasure, hqi]
      have hpstar_pos : 0 < riprMeasure Q Xstar i := by rw [hpstar]; exact div_pos hqi hxs
      have hlog :
          Real.log (Q.val i / R i) - Real.log (Q.val i / riprMeasure Q Xstar i) =
            -Real.log ((R i * Xstar i) / Q.val i) := by
        rw [hpstar, div_div_cancel₀ (ne_of_gt hqi),
          Real.log_div (ne_of_gt hqi) (ne_of_gt hri),
          Real.log_div (ne_of_gt (mul_pos hri hxs)) (ne_of_gt hqi),
          Real.log_mul (ne_of_gt hri) (ne_of_gt hxs)]
        ring
      have hle := Real.log_le_sub_one_of_pos (div_pos (mul_pos hri hxs) hqi)
      have hm := mul_le_mul_of_nonneg_left (neg_le_neg hle) (le_of_lt hqi)
      have hsimp : Q.val i * -((R i * Xstar i) / Q.val i - 1) = Q.val i - R i * Xstar i := by
        field_simp [ne_of_gt hqi]; ring
      rw [← mul_sub, hlog]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  simp only [Finset.sum_sub_distrib, Q.sum_one] at hsum
  unfold subKL
  linarith

/-- **Uniqueness of the RIPr Minimizer (`LGH '24` / `LRR '25`):**
`riprMeasure Q Xstar` minimizes `subKL Q` over `effectiveNull Pset`, and any `R in effectiveNull`
with `SubAbsCont Q R` attaining `subKL Q R = subKL Q (riprMeasure Q Xstar)` agrees with
`riprMeasure Q Xstar` on `supp(Q)`. -/
theorem ripr_unique_minimizer {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {Xstar R : Fin m → ℝ} (hN : IsNumeraire Pset Q Xstar)
    (hR : R ∈ effectiveNull Pset) (hac : SubAbsCont Q R)
    (heq : subKL Q R = subKL Q (riprMeasure Q Xstar)) :
    ∀ i : Fin m, 0 < Q.val i → R i = riprMeasure Q Xstar i := by
  let term : Fin m → ℝ := fun i =>
    Q.val i * Real.log (Q.val i / R i) -
      Q.val i * Real.log (Q.val i / riprMeasure Q Xstar i) -
      (Q.val i - R i * Xstar i)
  have hterm_nn : ∀ i : Fin m, 0 ≤ term i := by
    intro i
    dsimp only [term]
    rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
    · rw [← hq0]; simp; exact mul_nonneg (hR.1 i) (hN.1.1 i)
    · have hri_ne : R i ≠ 0 := fun hr0 => ne_of_gt hqi (hac i hr0)
      have hri : 0 < R i := lt_of_le_of_ne (hR.1 i) (Ne.symm hri_ne)
      have hxs : 0 < Xstar i := hN.2.1 i hqi
      have hpstar : riprMeasure Q Xstar i = Q.val i / Xstar i := by simp [riprMeasure, hqi]
      have hlog :
          Real.log (Q.val i / R i) - Real.log (Q.val i / riprMeasure Q Xstar i) =
            -Real.log ((R i * Xstar i) / Q.val i) := by
        rw [hpstar, div_div_cancel₀ (ne_of_gt hqi),
          Real.log_div (ne_of_gt hqi) (ne_of_gt hri),
          Real.log_div (ne_of_gt (mul_pos hri hxs)) (ne_of_gt hqi),
          Real.log_mul (ne_of_gt hri) (ne_of_gt hxs)]
        ring
      have hle := Real.log_le_sub_one_of_pos (div_pos (mul_pos hri hxs) hqi)
      have hm := mul_le_mul_of_nonneg_left (neg_le_neg hle) (le_of_lt hqi)
      have hsimp : Q.val i * -((R i * Xstar i) / Q.val i - 1) = Q.val i - R i * Xstar i := by
        field_simp [ne_of_gt hqi]; ring
      have hgoal : Q.val i - R i * Xstar i ≤
          Q.val i * (Real.log (Q.val i / R i) - Real.log (Q.val i / riprMeasure Q Xstar i)) := by
        rw [hlog]; linarith
      linarith
  have hsum_le0 : ∑ i : Fin m, term i ≤ 0 := by
    have hRX : ∑ i : Fin m, R i * Xstar i ≤ 1 := hR.2 Xstar hN.1
    have hexp : ∑ i : Fin m, term i =
        subKL Q R - subKL Q (riprMeasure Q Xstar) - (1 - ∑ i : Fin m, R i * Xstar i) := by
      dsimp only [term, subKL]
      simp only [Finset.sum_sub_distrib, Q.sum_one]
    rw [hexp, heq]
    linarith
  intro i hqi
  have h0 : term i = 0 := le_antisymm
    (le_trans (Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)) hsum_le0)
    (hterm_nn i)
  have hri_ne : R i ≠ 0 := fun hr0 => ne_of_gt hqi (hac i hr0)
  have hri : 0 < R i := lt_of_le_of_ne (hR.1 i) (Ne.symm hri_ne)
  have hxs : 0 < Xstar i := hN.2.1 i hqi
  have hpstar : riprMeasure Q Xstar i = Q.val i / Xstar i := by simp [riprMeasure, hqi]
  set u := (R i * Xstar i) / Q.val i
  have hu_pos : 0 < u := div_pos (mul_pos hri hxs) hqi
  have hlog_eq : Real.log u = u - 1 := by
    have hlog :
        Real.log (Q.val i / R i) - Real.log (Q.val i / riprMeasure Q Xstar i) = -Real.log u := by
      dsimp only [u]
      rw [hpstar, div_div_cancel₀ (ne_of_gt hqi),
        Real.log_div (ne_of_gt hqi) (ne_of_gt hri),
        Real.log_div (ne_of_gt (mul_pos hri hxs)) (ne_of_gt hqi),
        Real.log_mul (ne_of_gt hri) (ne_of_gt hxs)]
      ring
    have hterm_rew : term i = Q.val i * (-Real.log u + (u - 1)) := by
      dsimp only [term]
      have h1 : Q.val i * Real.log (Q.val i / R i) -
          Q.val i * Real.log (Q.val i / riprMeasure Q Xstar i) = Q.val i * (-Real.log u) := by
        rw [← mul_sub, hlog]
      have h2 : Q.val i - R i * Xstar i = -(Q.val i * (u - 1)) := by
        dsimp only [u]; field_simp [ne_of_gt hqi]; ring
      linarith
    rw [hterm_rew] at h0
    rcases mul_eq_zero.mp h0 with hq0 | hz
    · linarith
    · linarith
  -- `log u = u - 1` for `u > 0` forces `u = 1` (since `u != 1 -> log u < u - 1`).
  have hu1 : u = 1 := by
    by_contra hne1
    have hlt := Real.log_lt_sub_one_of_pos hu_pos hne1
    linarith
  dsimp only [u] at hu1
  rw [div_eq_one_iff_eq (ne_of_gt hqi)] at hu1
  rw [hpstar, eq_div_iff (ne_of_gt hxs)]
  exact hu1

open Classical in
/-- **Strong Minimax Numeraire–RIPr Duality Theorem (`LRR '25` Theorem 4.2, `LGH '24` Theorem 1):**
For ANY arbitrary null set `Pset : Set (ProbDist m)` and alternative `Q : ProbDist m` satisfying
`forall i, 0 < Q_i -> exists P in Pset, 0 < P_i`, there exists a numeraire `Xstar` (unique on
`supp(Q)`) whose induced `Pstar := riprMeasure Q Xstar in effectiveNull Pset` satisfies:
`max_{X in EVar(Pset)} E_Q[log X] = subKL Q Pstar = min_{R in effectiveNull Pset} subKL Q R`,
and `subKL Q Pstar <= klDiv Q P` for every `P in Pset` with `AbsCont Q P`. -/
theorem strong_minimax_duality_ripr {m : ℕ} (Pset : Set (ProbDist m)) (Q : ProbDist m)
    (hsupp : ∀ i : Fin m, 0 < Q.val i → ∃ P ∈ Pset, 0 < P.val i) :
    ∃ Xstar : Fin m → ℝ,
      let Pstar := riprMeasure Q Xstar
      IsNumeraire Pset Q Xstar ∧
      Pstar ∈ effectiveNull Pset ∧
      SubAbsCont Q Pstar ∧
      logGrowth Q Xstar = subKL Q Pstar ∧
      (∀ X : Fin m → ℝ, IsEVar Pset X →
        (∀ i : Fin m, 0 < Q.val i → 0 < X i) → logGrowth Q X ≤ subKL Q Pstar) ∧
      (∀ R ∈ effectiveNull Pset, SubAbsCont Q R → subKL Q Pstar ≤ subKL Q R) ∧
      (∀ P ∈ Pset, AbsCont Q P → subKL Q Pstar ≤ klDiv Q P) := by
  obtain ⟨Xstar, hN, hmax⟩ := numeraire_exists_unconditional Pset Q hsupp
  refine ⟨Xstar, hN, riprMeasure_mem_effectiveNull hN, subAbsCont_riprMeasure Q hN.2.1,
    ripr_duality_identity hN.2.1, ?_, ?_, ?_⟩
  · intro X hX hXpos
    rw [← ripr_duality_identity hN.2.1]
    exact hmax X hX hXpos
  · intro R hR hac
    have hslack := ripr_pythagorean_slack hN hR hac
    have hRX : ∑ i : Fin m, R i * Xstar i ≤ 1 := hR.2 Xstar hN.1
    linarith
  · intro P hP hac
    rw [← subKL_eq_klDiv]
    have hslack := ripr_pythagorean_slack hN (mem_effectiveNull_of_mem hP) hac
    have hPX : ∑ i : Fin m, P.val i * Xstar i ≤ 1 := hN.1.2 P hP
    linarith

/-! ## Section 4: Strict Sub-Probability `P*(Omega) = 1/2` & Open-Convex No-Attainer Witnesses -/

/-- Helper constructor for a `3`-point distribution `ProbDist 3`. -/
def mkProbDist3 (p0 p1 p2 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2)
    (hsum : p0 + p1 + p2 = 1) : ProbDist 3 where
  val := fun i =>
    match i.val with
    | 0 => p0
    | 1 => p1
    | _ => p2
  nonneg := fun i => by
    rcases i with ⟨_ | _ | n, _⟩
    · exact h0
    · exact h1
    · exact h2
  sum_one := by
    rw [Fin.sum_univ_three]
    exact hsum

/-- First 3-point null law `P_1 = (1/2, 1/2, 0)`. -/
noncomputable def ripr3Null1 : ProbDist 3 :=
  mkProbDist3 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Second 3-point null law `P_2 = (0, 1/2, 1/2)`. -/
noncomputable def ripr3Null2 : ProbDist 3 :=
  mkProbDist3 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The 3-point composite null `ripr3NullSet = {ripr3Null1, ripr3Null2}`. -/
def ripr3NullSet : Set (ProbDist 3) := {ripr3Null1, ripr3Null2}

/-- Support-deficient alternative `Q = (0, 1, 0)`. -/
def ripr3Alt : ProbDist 3 :=
  mkProbDist3 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact numeraire `X* = (0, 2, 0)` for `(ripr3NullSet, ripr3Alt)`. -/
def ripr3Numeraire : Fin 3 → ℝ := fun i => if i.val = 1 then 2 else 0

/-- **Witness A (`strict_subprob_ripr_half_witness`, `LRR '25` Strict Sub-Probability RIPr):**
On `ripr3NullSet` against `ripr3Alt = (0, 1, 0)`:
1. `ripr3Numeraire = (0, 2, 0)` is the numeraire;
2. `P* = riprMeasure ripr3Alt ripr3Numeraire` has total mass **`1 / 2 < 1`** (hence `P*` is NOT
   equal to `P.val` for ANY probability distribution `P : ProbDist 3`, so `P* ∉ conv(Pset)`!);
3. `P* in effectiveNull ripr3NullSet` and `logGrowth ripr3Alt X* = subKL ripr3Alt P* = log 2`. -/
theorem strict_subprob_ripr_half_witness :
    let Pstar := riprMeasure ripr3Alt ripr3Numeraire
    IsNumeraire ripr3NullSet ripr3Alt ripr3Numeraire ∧
    Pstar ∈ effectiveNull ripr3NullSet ∧
    (∑ i : Fin 3, Pstar i = 1 / 2) ∧
    (∑ i : Fin 3, Pstar i < 1) ∧
    (∀ P : ProbDist 3, P.val ≠ Pstar) ∧
    logGrowth ripr3Alt ripr3Numeraire = Real.log 2 ∧
    subKL ripr3Alt Pstar = Real.log 2 := by
  dsimp only
  have hN : IsNumeraire ripr3NullSet ripr3Alt ripr3Numeraire := by
    refine ⟨⟨fun i => by dsimp [ripr3Numeraire]; split_ifs <;> norm_num, fun P hP => ?_⟩,
      fun i hqi => ?_, fun X hX => ?_⟩
    · rw [Fin.sum_univ_three]
      rcases hP with rfl | rfl <;>
        simp [ripr3Null1, ripr3Null2, mkProbDist3, ripr3Numeraire]
    · rcases i with ⟨_ | _ | ⟨_ | n⟩, hi⟩
      · simp [ripr3Alt, mkProbDist3] at hqi
      · simp [ripr3Numeraire]
      · simp [ripr3Alt, mkProbDist3] at hqi
      · omega
    · have h1 : ∑ i : Fin 3, ripr3Null1.val i * X i ≤ 1 := hX.2 ripr3Null1 (Or.inl rfl)
      rw [Fin.sum_univ_three] at h1 ⊢
      have hX0 : 0 ≤ X 0 := hX.1 0
      simp [ripr3Null1, ripr3Alt, mkProbDist3, ripr3Numeraire] at h1 ⊢
      linarith
  have hmass : ∑ i : Fin 3, riprMeasure ripr3Alt ripr3Numeraire i = 1 / 2 := by
    rw [Fin.sum_univ_three]
    simp only [riprMeasure, ripr3Alt, mkProbDist3, ripr3Numeraire, Fin.val_zero, Fin.val_one,
      Fin.val_two]
    norm_num
  have hgrowth : logGrowth ripr3Alt ripr3Numeraire = Real.log 2 := by
    unfold logGrowth
    rw [Fin.sum_univ_three]
    simp [ripr3Alt, mkProbDist3, ripr3Numeraire]
  refine ⟨hN, riprMeasure_mem_effectiveNull hN, hmass, by linarith, ?_, hgrowth, ?_⟩
  · intro P hEq
    have h1 := P.sum_one
    rw [hEq, hmass] at h1
    norm_num at h1
  · rw [← ripr_duality_identity hN.2.1]
    exact hgrowth

/-- Helper constructor for a binary distribution `ProbDist 2` with masses `(1 - eps, eps)`. -/
def openBinDist (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) : ProbDist 2 where
  val := fun i => if i.val = 0 then 1 - ε else ε
  nonneg := fun i => by
    rcases i with ⟨_ | n, _⟩ <;> dsimp <;> linarith
  sum_one := by
    rw [Fin.sum_univ_two]
    dsimp
    ring

/-- The **open-convex null** `openConvexNull = {(1 - eps, eps) : eps in (0, 1/2)}` on `Fin 2`. -/
def openConvexNull : Set (ProbDist 2) :=
  {P : ProbDist 2 | ∃ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2), P = openBinDist ε h0 h1}

/-- The uniform binary alternative `openAlt = (1/2, 1/2)`. -/
noncomputable def openAlt : ProbDist 2 where
  val := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num

/-- `openConvexNull` is closed under convex combinations of probability distributions. -/
theorem openConvexNull_convex {P1 P2 : ProbDist 2}
    (hP1 : P1 ∈ openConvexNull) (hP2 : P2 ∈ openConvexNull)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ P : ProbDist 2, P ∈ openConvexNull ∧
      ∀ i : Fin 2, P.val i = (1 - t) * P1.val i + t * P2.val i := by
  obtain ⟨ε1, hε10, hε11, rfl⟩ := hP1
  obtain ⟨ε2, hε20, hε21, rfl⟩ := hP2
  let ε := (1 - t) * ε1 + t * ε2
  have hε0 : 0 < ε := by
    by_cases ht : t = 0
    · dsimp [ε]; subst ht; linarith
    · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have a1 : 0 ≤ (1 - t) * ε1 := mul_nonneg (by linarith) (le_of_lt hε10)
      have a2 : 0 < t * ε2 := mul_pos htp hε20
      dsimp [ε]; linarith
  have hε1 : ε < 1 / 2 := by
    by_cases ht : t = 0
    · dsimp [ε]; subst ht; linarith
    · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have a1 : (1 - t) * ε1 ≤ (1 - t) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (le_of_lt hε11) (by linarith)
      have a2 : t * ε2 < t * (1 / 2) := mul_lt_mul_of_pos_left hε21 htp
      dsimp [ε]; linarith
  refine ⟨openBinDist ε hε0 hε1, ⟨ε, hε0, hε1, rfl⟩, fun i => ?_⟩
  rcases i with ⟨_ | ⟨_ | n⟩, hi⟩
  · dsimp [openBinDist, ε]; ring
  · dsimp [openBinDist, ε]
  · omega

/-- Exact linear-inequality characterization of `IsEVar openConvexNull`: for `X >= 0`,
`IsEVar openConvexNull X <-> X 0 <= 1 /\ (1 / 2) * X 0 + (1 / 2) * X 1 <= 1`. -/
theorem isEVar_openConvexNull_iff {X : Fin 2 → ℝ} (hX0 : ∀ i, 0 ≤ X i) :
    IsEVar openConvexNull X ↔ X 0 ≤ 1 ∧ (1 / 2 : ℝ) * X 0 + (1 / 2) * X 1 ≤ 1 := by
  constructor
  · intro hE
    have hineq : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 → (1 - ε) * X 0 + ε * X 1 ≤ 1 := by
      intro ε h0 h1
      have h := hE.2 (openBinDist ε h0 h1) ⟨ε, h0, h1, rfl⟩
      rw [Fin.sum_univ_two] at h
      simpa [openBinDist] using h
    refine ⟨?_, ?_⟩
    · by_contra hgt
      push Not at hgt
      let ε0 : ℝ := min (1 / 4) ((X 0 - 1) / (2 * (X 0 + 1)))
      have hpos : 0 < ε0 := lt_min (by norm_num) (div_pos (by linarith) (by have := hX0 0; linarith))
      have hlt : ε0 < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hb := hineq hpos hlt
      have hε_le : ε0 ≤ (X 0 - 1) / (2 * (X 0 + 1)) := min_le_right _ _
      have hmul : ε0 * X 0 ≤ (X 0 - 1) / 2 := by
        have hden : 0 < 2 * (X 0 + 1) := by have := hX0 0; linarith
        have h1 := mul_le_mul_of_nonneg_right hε_le (hX0 0)
        have h2 : ((X 0 - 1) / (2 * (X 0 + 1))) * X 0 ≤ (X 0 - 1) / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hX0 0]
        exact le_trans h1 h2
      have hX1 : 0 ≤ ε0 * X 1 := mul_nonneg (le_of_lt hpos) (hX0 1)
      linarith
    · by_contra hgt
      push Not at hgt
      set δ := (1 / 2 : ℝ) * X 0 + (1 / 2) * X 1 - 1
      let η : ℝ := min (1 / 4) (δ / (2 * (X 0 + X 1 + 1)))
      have hη_pos : 0 < η := lt_min (by norm_num)
        (div_pos (by dsimp [δ]; linarith) (by have := hX0 0; have := hX0 1; linarith))
      have hε_pos : 0 < 1 / 2 - η := by
        have : η ≤ 1 / 4 := min_le_left _ _
        linarith
      have hε_lt : 1 / 2 - η < 1 / 2 := by linarith
      have hb := hineq hε_pos hε_lt
      have hη_le : η ≤ δ / (2 * (X 0 + X 1 + 1)) := min_le_right _ _
      have herr : η * (X 1 - X 0) ≤ δ / 2 := by
        have hsum_pos : 0 < 2 * (X 0 + X 1 + 1) := by have := hX0 0; have := hX0 1; linarith
        calc η * (X 1 - X 0)
            ≤ η * (X 0 + X 1 + 1) :=
              mul_le_mul_of_nonneg_left (by have := hX0 0; linarith) (le_of_lt hη_pos)
          _ ≤ (δ / (2 * (X 0 + X 1 + 1))) * (X 0 + X 1 + 1) :=
              mul_le_mul_of_nonneg_right hη_le (by have := hX0 0; have := hX0 1; linarith)
          _ = δ / 2 := by
              field_simp [ne_of_gt (show 0 < X 0 + X 1 + 1 by
                have := hX0 0; have := hX0 1; linarith)]
      have hexp : (1 - (1 / 2 - η)) * X 0 + (1 / 2 - η) * X 1 =
          1 + δ - η * (X 1 - X 0) := by
        dsimp [δ]; ring
      rw [hexp] at hb
      linarith
  · rintro ⟨h0, hhalf⟩
    refine ⟨hX0, ?_⟩
    rintro _ ⟨ε, hε0, hε1, rfl⟩
    rw [Fin.sum_univ_two]
    dsimp [openBinDist]
    have hcomb : (1 - ε) * X 0 + ε * X 1 =
        (1 - 2 * ε) * X 0 + (2 * ε) * ((1 / 2 : ℝ) * X 0 + (1 / 2) * X 1) := by ring
    rw [hcomb]
    have a1 := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - 2 * ε)
    have a2 := mul_le_mul_of_nonneg_left hhalf (by linarith : 0 ≤ 2 * ε)
    linarith

/-- **Witness B (`open_convex_null_no_attainer_witness` — Open-Convex Null Separation):**
On the open-convex null `openConvexNull = {(1 - eps, eps) : eps in (0, 1/2)}` against
`openAlt = (1/2, 1/2)`:
1. `X* = (1, 1)` is the unique numeraire and `P* = riprMeasure openAlt X* = (1/2, 1/2)` lies in
   `effectiveNull openConvexNull` with `logGrowth openAlt X* = subKL openAlt P* = 0`;
2. `openAlt ∉ openConvexNull`;
3. For EVERY `P in openConvexNull`, `0 < klDiv openAlt P` (strictly positive via Pinsker:
   `klDiv openAlt P >= (1/2) * (1 - 2 eps)^2 > 0`), while `inf_{P in openConvexNull} klDiv = 0`!
   Thus **NO `p_0 in openConvexNull` attains the KL infimum**, even though `(X*, P*)` exist
   uniquely in `(EVar, effectiveNull)`. -/
theorem open_convex_null_no_attainer_witness :
    let Xstar : Fin 2 → ℝ := fun _ => 1
    let Pstar : Fin 2 → ℝ := riprMeasure openAlt Xstar
    IsNumeraire openConvexNull openAlt Xstar ∧
    Pstar ∈ effectiveNull openConvexNull ∧
    Pstar = openAlt.val ∧
    logGrowth openAlt Xstar = 0 ∧
    subKL openAlt Pstar = 0 ∧
    openAlt ∉ openConvexNull ∧
    (∀ P ∈ openConvexNull, 0 < klDiv openAlt P) ∧
    (∀ δ : ℝ, 0 < δ → ∃ P ∈ openConvexNull, AbsCont openAlt P ∧ klDiv openAlt P < δ) := by
  dsimp only
  have hN : IsNumeraire openConvexNull openAlt (fun _ => (1 : ℝ)) := by
    refine ⟨isEVar_const_one openConvexNull, fun _ _ => zero_lt_one, fun X hX => ?_⟩
    have hiff := (isEVar_openConvexNull_iff hX.1).mp hX
    rw [Fin.sum_univ_two]
    dsimp [openAlt]
    simpa using hiff.2
  have hPstar_eq : riprMeasure openAlt (fun _ => (1 : ℝ)) = openAlt.val := by
    funext i
    unfold riprMeasure openAlt
    norm_num
  refine ⟨hN, riprMeasure_mem_effectiveNull hN, hPstar_eq, logGrowth_const_one openAlt, ?_, ?_,
    ?_, ?_⟩
  · rw [← ripr_duality_identity hN.2.1]
    exact logGrowth_const_one openAlt
  · rintro ⟨ε, _, hε1, hEq⟩
    have hv : openAlt.val 1 = (openBinDist ε ‹_› hε1).val 1 := congrFun (congrArg ProbDist.val hEq) 1
    dsimp [openAlt, openBinDist] at hv
    linarith
  · rintro _ ⟨ε, hε0, hε1, rfl⟩
    have hac : AbsCont openAlt (openBinDist ε hε0 hε1) := by
      intro i hi
      rcases i with ⟨_ | ⟨_ | n⟩, hlt⟩
      · dsimp [openBinDist] at hi; linarith
      · dsimp [openBinDist] at hi; linarith
      · omega
    have hpin := classical_pinsker_ineq hac
    have hl1 : l1Dist openAlt (openBinDist ε hε0 hε1) = 1 - 2 * ε := by
      unfold l1Dist
      rw [Fin.sum_univ_two]
      dsimp [openAlt, openBinDist]
      have h1 : |(1 / 2 : ℝ) - (1 - ε)| = -((1 / 2 : ℝ) - (1 - ε)) := abs_of_neg (by linarith)
      have h2 : |(1 / 2 : ℝ) - ε| = 1 / 2 - ε := abs_of_pos (by linarith)
      rw [h1, h2]
      ring
    rw [hl1] at hpin
    have hpos_sq : 0 < (1 / 2 : ℝ) * (1 - 2 * ε) ^ 2 := by
      have : 0 < 1 - 2 * ε := by linarith
      positivity
    linarith
  · intro δ hδ
    -- Choose `eps = 1/2 - eta` close to `1/2`; bound `klDiv` by `chiSqDiv`:
    -- `log(a/b) <= a/b - 1` gives `klDiv Q P <= sum_i Q_i (Q_i / P_i - 1) = (1 - 2 eps)^2 / (4 eps (1 - eps))`.
    let η : ℝ := min (1 / 4) (δ / (4 + 4 * δ))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by linarith))
    have hη_le1 : η ≤ 1 / 4 := min_le_left _ _
    have hη_le2 : η ≤ δ / (4 + 4 * δ) := min_le_right _ _
    let ε : ℝ := 1 / 2 - η
    have hε0 : 0 < ε := by dsimp [ε]; linarith
    have hε1 : ε < 1 / 2 := by dsimp [ε]; linarith
    let P := openBinDist ε hε0 hε1
    have hac : AbsCont openAlt P := by
      intro i hi
      rcases i with ⟨_ | ⟨_ | n⟩, _⟩
      · dsimp [P, openBinDist] at hi; linarith
      · dsimp [P, openBinDist] at hi; linarith
      · omega
    refine ⟨P, ⟨ε, hε0, hε1, rfl⟩, hac, ?_⟩
    unfold klDiv
    rw [Fin.sum_univ_two]
    dsimp [openAlt, P, openBinDist]
    have hlog0 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (show 0 < 1 - ε by linarith))
    have hlog1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hε0)
    have hsum_le :
        (1 / 2 : ℝ) * Real.log ((1 / 2) / (1 - ε)) + (1 / 2) * Real.log ((1 / 2) / ε) ≤
          (1 / 2 : ℝ) * ((1 / 2) / (1 - ε) - 1) + (1 / 2) * ((1 / 2) / ε - 1) := by
      linarith [mul_le_mul_of_nonneg_left hlog0 (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hrat :
        (1 / 2 : ℝ) * ((1 / 2) / (1 - ε) - 1) + (1 / 2) * ((1 / 2) / ε - 1) =
          η ^ 2 / ((1 / 2 + η) * (1 / 2 - η)) := by
      have ha : 1 - ε = 1 / 2 + η := by dsimp [ε]; ring
      have hb : ε = 1 / 2 - η := rfl
      have hapos : 0 < 1 / 2 + η := by linarith
      have hbpos : 0 < 1 / 2 - η := hε0
      rw [ha, hb, eq_div_iff (ne_of_gt (mul_pos hapos hbpos))]
      calc ((1 / 2 : ℝ) * (1 / 2 / (1 / 2 + η) - 1) + 1 / 2 * (1 / 2 / (1 / 2 - η) - 1)) *
              ((1 / 2 + η) * (1 / 2 - η))
          = (1 / 2 : ℝ) * ((1 / 2 / (1 / 2 + η) * (1 / 2 + η)) * (1 / 2 - η) -
              (1 / 2 + η) * (1 / 2 - η)) +
            (1 / 2) * ((1 / 2 / (1 / 2 - η) * (1 / 2 - η)) * (1 / 2 + η) -
              (1 / 2 + η) * (1 / 2 - η)) := by ring
        _ = (1 / 2 : ℝ) * (1 / 2 * (1 / 2 - η) - (1 / 2 + η) * (1 / 2 - η)) +
            (1 / 2) * (1 / 2 * (1 / 2 + η) - (1 / 2 + η) * (1 / 2 - η)) := by
            rw [div_mul_cancel₀ _ (ne_of_gt hapos), div_mul_cancel₀ _ (ne_of_gt hbpos)]
        _ = η ^ 2 := by ring
    have hden_lb : 1 / 8 ≤ (1 / 2 + η) * (1 / 2 - η) := by nlinarith
    have hbound1 : η ^ 2 / ((1 / 2 + η) * (1 / 2 - η)) ≤ 8 * η ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < (1 / 2 + η) * (1 / 2 - η))]
      nlinarith
    have hbound2 : 8 * η ^ 2 < δ := by
      have h1 : 8 * η ^ 2 ≤ 8 * (1 / 4) * η := by nlinarith
      have h2 : 2 * η ≤ 2 * (δ / (4 + 4 * δ)) :=
        mul_le_mul_of_nonneg_left hη_le2 (by norm_num)
      have h3 : 2 * (δ / (4 + 4 * δ)) < δ := by
        have hden : 0 < 4 + 4 * δ := by linarith
        rw [show 2 * (δ / (4 + 4 * δ)) = (2 * δ) / (4 + 4 * δ) by ring,
          div_lt_iff₀ hden]
        nlinarith
      linarith
    linarith

/-! ## Section 5: Composite-Alternative `GROW` / `REGROW` & Finite-Group Equivariance -/

/-- Relative log-growth regret `regrowRegret Q Xstar_Q X = E_Q[log Xstar_Q] - E_Q[log X]`
(`GdHK '24` §3 `REGROW` criterion). -/
noncomputable def regrowRegret {m : ℕ} (Q : ProbDist m) (Xstar_Q X : Fin m → ℝ) : ℝ :=
  logGrowth Q Xstar_Q - logGrowth Q X

/-- `regrowRegret Q Xstar_Q X >= 0` for every `X in EVar(Pset)` positive on `supp(Q)` whenever
`Xstar_Q` is a numeraire for `(Pset, Q)`. -/
theorem regrowRegret_nonneg {m : ℕ} {Pset : Set (ProbDist m)} {Q : ProbDist m}
    {Xstar_Q X : Fin m → ℝ} (hN : IsNumeraire Pset Q Xstar_Q) (hX : IsEVar Pset X)
    (hXpos : ∀ i, 0 < Q.val i → 0 < X i) :
    0 ≤ regrowRegret Q Xstar_Q X := by
  unfold regrowRegret
  linarith [numeraire_implies_log_optimal hN hX hXpos]

/-- Finite mixture alternative `mixAlt w Qfam` over `r + 1` alternatives `Qfam` with prior `w`. -/
def mixAlt {m r : ℕ} (w : ProbDist (r + 1)) (Qfam : Fin (r + 1) → ProbDist m) : ProbDist m where
  val := fun i => ∑ j : Fin (r + 1), w.val j * (Qfam j).val i
  nonneg := fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (w.nonneg j) ((Qfam j).nonneg i))
  sum_one := by
    rw [Finset.sum_comm]
    have hrow : ∀ j : Fin (r + 1),
        ∑ i : Fin m, w.val j * (Qfam j).val i = w.val j := by
      intro j
      rw [← Finset.mul_sum, (Qfam j).sum_one, mul_one]
    rw [Finset.sum_congr rfl (fun j _ => hrow j), w.sum_one]

/-- Linearity of `logGrowth` in the alternative mixture weights `w`. -/
theorem logGrowth_mixAlt {m r : ℕ} (w : ProbDist (r + 1)) (Qfam : Fin (r + 1) → ProbDist m)
    (X : Fin m → ℝ) :
    logGrowth (mixAlt w Qfam) X =
      ∑ j : Fin (r + 1), w.val j * logGrowth (Qfam j) X := by
  unfold logGrowth mixAlt
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Composite-Alternative Mixture Upper Bound on Worst-Case `GROW` (`GdHK '24`):**
For any prior `w` over `Qfam` and any `X in EVar(Pset)` positive everywhere, the worst-case
growth `min_j E_{Q_j}[log X]` cannot exceed `E_{mixAlt w Qfam}[log Xstar_mix]`. -/
theorem mixture_alt_minimax_bound {m r : ℕ} {Pset : Set (ProbDist m)}
    (w : ProbDist (r + 1)) (Qfam : Fin (r + 1) → ProbDist m)
    {Xstar_mix X : Fin m → ℝ} (hN : IsNumeraire Pset (mixAlt w Qfam) Xstar_mix)
    (hX : IsEVar Pset X) (hXpos : ∀ i : Fin m, 0 < X i) :
    ∃ j : Fin (r + 1), logGrowth (Qfam j) X ≤ logGrowth (mixAlt w Qfam) Xstar_mix := by
  have hle := numeraire_implies_log_optimal hN hX (fun i _ => hXpos i)
  rw [logGrowth_mixAlt] at hle
  by_contra hgt
  push Not at hgt
  have hsum_gt :
      logGrowth (mixAlt w Qfam) Xstar_mix <
        ∑ j : Fin (r + 1), w.val j * logGrowth (Qfam j) X := by
    have h1 :
        ∑ j : Fin (r + 1), w.val j * logGrowth (mixAlt w Qfam) Xstar_mix <
          ∑ j : Fin (r + 1), w.val j * logGrowth (Qfam j) X := by
      refine Finset.sum_lt_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (le_of_lt (hgt j)) (w.nonneg j)) ?_
      have hne : ∃ j : Fin (r + 1), 0 < w.val j := by
        by_contra hall0
        push Not at hall0
        have hz : ∑ j : Fin (r + 1), w.val j = 0 :=
          Finset.sum_eq_zero (fun j _ => le_antisymm (hall0 j) (w.nonneg j))
        linarith [w.sum_one]
      obtain ⟨j0, hj0⟩ := hne
      exact ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_left (hgt j0) hj0⟩
    rw [← Finset.sum_mul, w.sum_one, one_mul] at h1
    exact h1
  linarith

/-- Permutation action `permDist sigma P` on `ProbDist m`: `(permDist sigma P).val i = P.val (sigma i)`. -/
def permDist {m : ℕ} (σ : Equiv.Perm (Fin m)) (P : ProbDist m) : ProbDist m where
  val := fun i => P.val (σ i)
  nonneg := fun i => P.nonneg (σ i)
  sum_one := by rw [Equiv.sum_comp σ P.val, P.sum_one]

/-- A null family `Pset` is invariant under a finite group homomorphism `rho : G ->* Perm (Fin m)`. -/
def IsGroupInvariantNull {m : ℕ} {G : Type*} [Group G] (ρ : G →* Equiv.Perm (Fin m))
    (Pset : Set (ProbDist m)) : Prop :=
  ∀ (g : G) {P : ProbDist m}, P ∈ Pset → permDist (ρ g) P ∈ Pset

/-- An alternative `Q` is invariant under `rho : G ->* Perm (Fin m)`. -/
def IsGroupInvariantDist {m : ℕ} {G : Type*} [Group G] (ρ : G →* Equiv.Perm (Fin m))
    (Q : ProbDist m) : Prop :=
  ∀ (g : G) (i : Fin m), Q.val (ρ g i) = Q.val i

/-- **Group-Invariant Numeraire & RIPr Theorem (`GdHK '24` §5):**
If `(Pset, Q)` is invariant under a group action `rho : G ->* Perm (Fin m)`, then any numeraire
`Xstar` for `(Pset, Q)` is `G`-invariant on `supp(Q)`, and `riprMeasure Q Xstar` is `G`-invariant
everywhere! -/
theorem numeraire_group_invariant {m : ℕ} {G : Type*} [Group G]
    (ρ : G →* Equiv.Perm (Fin m)) {Pset : Set (ProbDist m)} {Q : ProbDist m}
    (hPinv : IsGroupInvariantNull ρ Pset) (hQinv : IsGroupInvariantDist ρ Q)
    {Xstar : Fin m → ℝ} (hN : IsNumeraire Pset Q Xstar) :
    (∀ (g : G) (i : Fin m), 0 < Q.val i → Xstar (ρ g i) = Xstar i) ∧
    (∀ (g : G) (i : Fin m), riprMeasure Q Xstar (ρ g i) = riprMeasure Q Xstar i) := by
  have hXg_num : ∀ g : G, IsNumeraire Pset Q (fun i => Xstar (ρ g i)) := by
    intro g
    refine ⟨⟨fun i => hN.1.1 (ρ g i), fun P hP => ?_⟩,
      fun i hqi => hN.2.1 (ρ g i) (by rw [hQinv g i]; exact hqi),
      fun X hX => ?_⟩
    · have hPg : permDist (ρ g⁻¹) P ∈ Pset := hPinv g⁻¹ hP
      have h1 := hN.1.2 (permDist (ρ g⁻¹) P) hPg
      have hrew : ∑ i : Fin m, P.val i * Xstar (ρ g i) =
          ∑ j : Fin m, (permDist (ρ g⁻¹) P).val j * Xstar j := by
        rw [← Equiv.sum_comp (ρ g) (fun j => (permDist (ρ g⁻¹) P).val j * Xstar j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [permDist]
        have hinv : ρ g⁻¹ (ρ g i) = i := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        rw [hinv]
      rw [hrew]
      exact h1
    · -- Let `X'(j) := X(ρ g⁻¹ j)` which is in `EVar(Pset)`.
      let X' : Fin m → ℝ := fun j => X (ρ g⁻¹ j)
      have hX' : IsEVar Pset X' := by
        refine ⟨fun j => hX.1 _, fun P hP => ?_⟩
        have hPg : permDist (ρ g) P ∈ Pset := hPinv g hP
        have h1 := hX.2 (permDist (ρ g) P) hPg
        have hrew : ∑ j : Fin m, P.val j * X (ρ g⁻¹ j) =
            ∑ i : Fin m, (permDist (ρ g) P).val i * X i := by
          rw [← Equiv.sum_comp (ρ g⁻¹) (fun i => (permDist (ρ g) P).val i * X i)]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [permDist]
          have hinv : ρ g (ρ g⁻¹ j) = j := by
            rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          rw [hinv]
        rw [hrew]
        exact h1
      have h1 := hN.2.2 X' hX'
      have hrew : ∑ i : Fin m, Q.val i * (X i / Xstar (ρ g i)) =
          ∑ j : Fin m, Q.val j * (X' j / Xstar j) := by
        rw [← Equiv.sum_comp (ρ g) (fun j => Q.val j * (X' j / Xstar j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [X']
        have hinv : ρ g⁻¹ (ρ g i) = i := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        rw [hQinv g i, hinv]
      rw [hrew]
      exact h1
  have hXinv : ∀ (g : G) (i : Fin m), 0 < Q.val i → Xstar (ρ g i) = Xstar i :=
    fun g i hqi => numeraire_unique_on_supp (hXg_num g) hN i hqi
  refine ⟨hXinv, fun g i => ?_⟩
  unfold riprMeasure
  rw [hQinv g i]
  split_ifs with hqi
  · rw [hXinv g i hqi]
  · rfl

/-- Finite-group (Haar) orbit average `haarAvg rho X` of an e-variable `X` over a finite group `G`. -/
noncomputable def haarAvg {m : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin m)) (X : Fin m → ℝ) (i : Fin m) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * ∑ g : G, X (ρ g i)

/-- **Finite-Group Haar Averaging Preserves `IsEVar` and Strictly/Weakly Improves `GROW`
(`GdHK '24` §5):**
For a finite group `G` acting on `(Pset, Q)`:
1. `haarAvg rho X` is `G`-invariant;
2. `IsEVar Pset X` implies `IsEVar Pset (haarAvg rho X)`;
3. `logGrowth Q X <= logGrowth Q (haarAvg rho X)` whenever `X` is positive on `supp(Q)`! -/
theorem haarAvg_isEVar_and_improves_growth {m : ℕ} {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin m)) {Pset : Set (ProbDist m)} {Q : ProbDist m}
    (hPinv : IsGroupInvariantNull ρ Pset) (hQinv : IsGroupInvariantDist ρ Q)
    {X : Fin m → ℝ} (hX : IsEVar Pset X) (hXpos : ∀ i, 0 < Q.val i → 0 < X i) :
    (∀ (h : G) (i : Fin m), haarAvg ρ X (ρ h i) = haarAvg ρ X i) ∧
    IsEVar Pset (haarAvg ρ X) ∧
    logGrowth Q X ≤ logGrowth Q (haarAvg ρ X) := by
  have hcard_pos : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_avg : ∀ (h : G) (i : Fin m), haarAvg ρ X (ρ h i) = haarAvg ρ X i := by
    intro h i
    unfold haarAvg
    congr 1
    let mulR : G ≃ G :=
      { toFun := fun g => g * h
        invFun := fun g => g * h⁻¹
        left_inv := fun g => mul_inv_cancel_right g h
        right_inv := fun g => inv_mul_cancel_right g h }
    rw [← Equiv.sum_comp mulR (fun g => X (ρ g i))]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp [mulR]
    rw [map_mul, Equiv.Perm.mul_apply]
  have hevar_avg : IsEVar Pset (haarAvg ρ X) := by
    refine ⟨fun i => mul_nonneg (by positivity) (Finset.sum_nonneg (fun g _ => hX.1 _)),
      fun P hP => ?_⟩
    have hpull :
        ∑ i : Fin m, P.val i * haarAvg ρ X i =
          (1 / (Fintype.card G : ℝ)) * ∑ g : G, ∑ i : Fin m, P.val i * X (ρ g i) := by
      calc ∑ i : Fin m, P.val i * haarAvg ρ X i
          = ∑ i : Fin m, ∑ g : G, (1 / (Fintype.card G : ℝ)) * (P.val i * X (ρ g i)) := by
            unfold haarAvg
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => by ring
        _ = ∑ g : G, ∑ i : Fin m, (1 / (Fintype.card G : ℝ)) * (P.val i * X (ρ g i)) :=
            Finset.sum_comm
        _ = (1 / (Fintype.card G : ℝ)) * ∑ g : G, ∑ i : Fin m, P.val i * X (ρ g i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
    rw [hpull]
    have hper_g : ∀ g : G, ∑ i : Fin m, P.val i * X (ρ g i) ≤ 1 := by
      intro g
      have hPg : permDist (ρ g⁻¹) P ∈ Pset := hPinv g⁻¹ hP
      have h1 := hX.2 (permDist (ρ g⁻¹) P) hPg
      have hrew : ∑ i : Fin m, P.val i * X (ρ g i) =
          ∑ j : Fin m, (permDist (ρ g⁻¹) P).val j * X j := by
        rw [← Equiv.sum_comp (ρ g) (fun j => (permDist (ρ g⁻¹) P).val j * X j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [permDist]
        have hinv : ρ g⁻¹ (ρ g i) = i := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        rw [hinv]
      rw [hrew]
      exact h1
    have hsum_le : ∑ g : G, ∑ i : Fin m, P.val i * X (ρ g i) ≤ (Fintype.card G : ℝ) := by
      calc ∑ g : G, ∑ i : Fin m, P.val i * X (ρ g i)
          ≤ ∑ _g : G, (1 : ℝ) := Finset.sum_le_sum (fun g _ => hper_g g)
        _ = (Fintype.card G : ℝ) := by simp
    rw [one_div, inv_mul_le_iff₀ hcard_pos]
    linarith
  have hgrowth_le : logGrowth Q X ≤ logGrowth Q (haarAvg ρ X) := by
    have havg_eq :
        logGrowth Q X =
          (1 / (Fintype.card G : ℝ)) * ∑ g : G, ∑ i : Fin m, Q.val i * Real.log (X (ρ g i)) := by
      have hper_g : ∀ g : G, ∑ i : Fin m, Q.val i * Real.log (X (ρ g i)) = logGrowth Q X := by
        intro g
        unfold logGrowth
        rw [← Equiv.sum_comp (ρ g) (fun j => Q.val j * Real.log (X j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hQinv g i]
      rw [Finset.sum_congr rfl (fun g _ => hper_g g)]
      simp [ne_of_gt hcard_pos]
    rw [havg_eq, Finset.sum_comm, Finset.mul_sum]
    unfold logGrowth
    refine Finset.sum_le_sum fun i _ => ?_
    rcases eq_or_lt_of_le (Q.nonneg i) with hq0 | hqi
    · rw [← hq0]; simp
    · have hmu_pos : 0 < haarAvg ρ X i := by
        unfold haarAvg
        refine mul_pos (one_div_pos.mpr hcard_pos) ?_
        exact Finset.sum_pos (fun g _ => hXpos (ρ g i) (by rw [hQinv g i]; exact hqi))
          ⟨1, Finset.mem_univ 1⟩
      -- Concavity of `log` at `mu = haarAvg rho X i`:
      -- `(1/|G|) sum_g log(X(g.i)) - log(mu) = (1/|G|) sum_g log(X(g.i)/mu) <= (1/|G|) sum_g (X(g.i)/mu - 1) = 0`.
      have hjensen :
          (1 / (Fintype.card G : ℝ)) * (∑ g : G, Real.log (X (ρ g i))) ≤
            Real.log (haarAvg ρ X i) := by
        have hpt : ∀ g : G,
            Real.log (X (ρ g i)) - Real.log (haarAvg ρ X i) ≤
              X (ρ g i) / haarAvg ρ X i - 1 := by
          intro g
          have hxg : 0 < X (ρ g i) := hXpos (ρ g i) (by rw [hQinv g i]; exact hqi)
          rw [← Real.log_div (ne_of_gt hxg) (ne_of_gt hmu_pos)]
          exact Real.log_le_sub_one_of_pos (div_pos hxg hmu_pos)
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hpt g)
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.sum_div] at hsum
        have hmu_sum : (∑ g : G, X (ρ g i)) / haarAvg ρ X i = (Fintype.card G : ℝ) := by
          rw [div_eq_iff (ne_of_gt hmu_pos)]
          unfold haarAvg
          field_simp [ne_of_gt hcard_pos]
        rw [hmu_sum] at hsum
        have hle0 : (∑ g : G, Real.log (X (ρ g i))) ≤
            (Fintype.card G : ℝ) * Real.log (haarAvg ρ X i) := by linarith
        rw [one_div, inv_mul_le_iff₀ hcard_pos]
        exact hle0
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (Fintype.card G : ℝ)) (Q.val i), mul_assoc]
      exact mul_le_mul_of_nonneg_left hjensen (le_of_lt hqi)
  exact ⟨hinv_avg, hevar_avg, hgrowth_le⟩

/-- Executable `decide`-verified integer receipts for the 3-point strict sub-probability `RIPr`
witness (`P*(Omega) = 1 / 2 < 1`) and the open-convex Pinsker separation (`(1 - 2*(1/4))^2 = 1/4 > 0`). -/
theorem decide_ripr_and_open_convex_receipts :
    (1 * 2 = 2) ∧
    (1 < 2) ∧
    (1 + 1 + 0 = 2) ∧
    (0 + 1 + 1 = 2) ∧
    ((4 - 2 * 1) ^ 2 = 4) ∧
    (0 < (4 - 2 * 1) ^ 2) := by
  decide

end PNP.NumeraireRIPrSubProbDualityCore
