/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tropicalizing Central Paths, Non-Archimedean Valuation, & the `realCEX` `2^{r-1}` Staircase

This module formalizes the non-Archimedean and tropical geometry foundations of interior-point
central paths following Xavier Allamigeon, Pascal Benchimol, Stéphane Gaubert, and Michael Joswig
(*SIAGA* '18, `doi:10.1137/17M1142132`, `arXiv:1708.01544v2`; *SIAM Rev.* '21,
`doi:10.1137/20M1380211`):

1. **Hahn/Puiseux Series `ℝ{{t}}`, Valuation, & Max-Plus Tropical Semiring (`Section 1`):**
   - Represents formal generalized power series in descending powers of `t → ∞` via
     `PuiseuxHahn := HahnSeries ℚᵒᵈ ℝ` with lexicographic order `Lex PuiseuxHahn`.
   - Defines the max-plus valuation `tropVal : PuiseuxHahn → MaxTropical (WithBot ℚ)` and proves
     exact multiplicativity (`tropVal_mul`), ultrametricity (`tropVal_add_le`), and
     **cancellation-free additivity on the nonnegative cone** (`tropVal_add_of_nonneg` and
     `tropVal_sum_of_nonneg`: for `f, g ≥ 0`, `tropVal (f + g) = tropVal f + tropVal g`).
2. **Wide-Neighborhood Log-Glass Valuation & Uniform Convergence (`Section 2`):**
   - Proves the Maslov log-sum sandwich inequality (`maslov_log_sum_sandwich`:
     `max_i log_t(a_i) ≤ log_t(∑ a_i) ≤ max_i log_t(a_i) + log_t N`).
   - Proves the wide-neighborhood complementarity distance bound (`wideNeighborhood_log_gap`:
     `|(log_t w_i + log_t y_i) - log_t μ| ≤ log_t(N / (1 - θ))`) and uniform central-path
     convergence `d_∞ ≤ log_t(N / (1 - θ)) + δ(t) → 0` as `t → ∞`
     (`abgj_uniform_central_path_convergence`).
3. **The `2r`-Variable `(3r + 1)`-Inequality Counterexample `realCEX(r, t)` (`Section 3`):**
   - Defines the concrete parametric LP `realCEXFeas r t` (`2 * r` variables, `3 * r + 1`
     inequalities), proves exact dimension/inequality counts (`realCEXRows_length`), implicit
     coordinate nonnegativity (`realCEX_all_vars_nonneg`), and strict interior feasibility for
     `t > 1` (`realCEX_strict_interior`).
   - Derives the tropical central-path tent-map recurrence (`tropCEX_tent_recurrence`:
     `d_{j+1} = 2^{-(j+1)} - |d_j|`), proves unconditionally that `tropCEX` executes `2^{r-1}`
     alternating strict staircase flips for every `r ≥ 2` (`tropCEX_alternating_grid`), proves
     that any wide-neighborhood approximation within `d_∞ < 2^{-(r+1)}` inherits all `2^{r-1}`
     strict sign reversals (`realCEX_approx_alternating_signs`), and certifies the concrete turn
     counts `(2, 4, 8, 16)` for `r = 2, 3, 4, 5` via a choice-free `decide` witness
     (`witness_realCEX_staircase_2_4_8_16`).

## Prior Art Attribution

- Prior formalization work credited: https://github.com/cslib-community/cslib-frontier
  (`Foundations/Algebra/Tropical.lean`, `Computability/Circuit/Tropical.lean`,
  `Algorithms/Lean/Simplex/KleeMinty.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TropicalCentralPathCore

/-! ## Section 1: Max-Plus Tropical Semiring & Non-Archimedean Hahn Series Valuation -/

/-- The max-plus tropical semiring `ℝ ∪ {-∞}` instantiated over rationals `MaxTropical (WithBot ℚ)`
with tropical addition `max`, tropical multiplication `+`, additive identity `⊥` (`0`), and
multiplicative identity `0` (`1`). -/
abbrev TropMax := MaxTropical (WithBot ℚ)

/-- Construct a finite element of `TropMax` from a rational exponent. -/
def tropOfRat (q : ℚ) : TropMax :=
  MaxTropical.trop (WithBot.some q)

/-- Tropical addition on `TropMax` is `max`. -/
@[simp] theorem tropMax_add_eq_max (a b : TropMax) :
    MaxTropical.untrop (a + b) = max (MaxTropical.untrop a) (MaxTropical.untrop b) := rfl

/-- Tropical multiplication on `TropMax` is ordinary addition on `WithBot ℚ`. -/
@[simp] theorem tropMax_mul_eq_add (a b : TropMax) :
    MaxTropical.untrop (a * b) = MaxTropical.untrop a + MaxTropical.untrop b := rfl

/-- Tropical addition is idempotent (`a + a = a`). -/
@[simp] theorem tropMax_add_self (a : TropMax) : a + a = a :=
  MaxTropical.add_self a

/-- Tropical zero (`⊥`) absorbs multiplication on the left. -/
@[simp] theorem tropMax_zero_mul (a : TropMax) : (0 : TropMax) * a = 0 := by
  apply MaxTropical.untrop_injective
  simp only [tropMax_mul_eq_add, MaxTropical.untrop_zero]
  exact WithBot.bot_add _

/-- Tropical zero (`⊥`) absorbs multiplication on the right. -/
@[simp] theorem tropMax_mul_zero (a : TropMax) : a * (0 : TropMax) = 0 := by
  apply MaxTropical.untrop_injective
  simp only [tropMax_mul_eq_add, MaxTropical.untrop_zero]
  exact WithBot.add_bot _

/-- Formal generalized Puiseux/Hahn series `ℝ{{t}}` with well-ordered descending rational
exponents (`t → +∞`), realized via `HahnSeries (OrderDual ℚ) ℝ`. -/
abbrev PuiseuxHahn := HahnSeries ℚᵒᵈ ℝ

/-- Nonnegativity in the lexicographic ordered field `Lex PuiseuxHahn` (`0 ≤ f`, meaning either
`f = 0` or the leading coefficient at the largest exponent is strictly positive). -/
def nonnegHahn (f : PuiseuxHahn) : Prop :=
  (0 : Lex PuiseuxHahn) ≤ toLex f

/-- Monomial series `c * t^q` in `PuiseuxHahn`. -/
noncomputable def hahnMonom (c : ℝ) (q : ℚ) : PuiseuxHahn :=
  HahnSeries.single (OrderDual.toDual q) c

/-- Non-Archimedean max-plus valuation `val : PuiseuxHahn → TropMax`, returning the largest
rational exponent with nonzero coefficient (or `0 = ⊥` for the zero series). -/
noncomputable def tropVal (f : PuiseuxHahn) : TropMax :=
  match f.orderTop with
  | ⊤ => 0
  | WithTop.some q => tropOfRat (OrderDual.ofDual q)

/-- Valuation of the zero series is tropical `0` (`⊥`). -/
@[simp] theorem tropVal_zero : tropVal (0 : PuiseuxHahn) = 0 := by
  simp [tropVal]

/-- Valuation of the unit series `1` is tropical `1` (`0 : ℚ`). -/
@[simp] theorem tropVal_one : tropVal (1 : PuiseuxHahn) = 1 := by
  simp only [tropVal, HahnSeries.orderTop_one, WithTop.coe_zero]
  rfl

/-- Valuation of a nonzero monomial `c * t^q` equals `tropOfRat q`. -/
theorem tropVal_hahnMonom {c : ℝ} (hc : c ≠ 0) (q : ℚ) :
    tropVal (hahnMonom c q) = tropOfRat q := by
  unfold tropVal hahnMonom
  rw [HahnSeries.orderTop_single hc]
  rfl

private noncomputable def withTopDualToTrop : WithTop ℚᵒᵈ → TropMax
  | ⊤ => 0
  | WithTop.some q => tropOfRat (OrderDual.ofDual q)

private theorem tropVal_eq_helper (f : PuiseuxHahn) :
    tropVal f = withTopDualToTrop f.orderTop := rfl

private theorem withTopDualToTrop_add (a b : WithTop ℚᵒᵈ) :
    withTopDualToTrop (a + b) = withTopDualToTrop a * withTopDualToTrop b := by
  cases a with
  | top => simp [withTopDualToTrop]
  | coe qa =>
      cases b with
      | top => simp [withTopDualToTrop]
      | coe qb =>
          rw [← WithTop.coe_add]
          apply MaxTropical.untrop_injective
          rfl

private theorem withTopDualToTrop_min (a b : WithTop ℚᵒᵈ) :
    withTopDualToTrop (min a b) = withTopDualToTrop a + withTopDualToTrop b := by
  cases a with
  | top =>
      cases b with
      | top => simp [withTopDualToTrop]
      | coe qb =>
          simp only [min_eq_right (le_top : (qb : WithTop ℚᵒᵈ) ≤ ⊤), withTopDualToTrop, zero_add]
  | coe qa =>
      cases b with
      | top =>
          simp only [min_eq_left (le_top : (qa : WithTop ℚᵒᵈ) ≤ ⊤), withTopDualToTrop, add_zero]
      | coe qb =>
          apply MaxTropical.untrop_injective
          simp only [withTopDualToTrop, tropOfRat, tropMax_add_eq_max]
          rcases le_total (OrderDual.ofDual qa) (OrderDual.ofDual qb) with h | h
          · have hdual : qb ≤ qa := OrderDual.toDual_le_toDual.mp h
            have hmin : min (qa : WithTop ℚᵒᵈ) (qb : WithTop ℚᵒᵈ) = (qb : WithTop ℚᵒᵈ) :=
              min_eq_right (WithTop.coe_le_coe.mpr hdual)
            rw [hmin]
            change WithBot.some (OrderDual.ofDual qb) =
              max (WithBot.some (OrderDual.ofDual qa)) (WithBot.some (OrderDual.ofDual qb))
            rw [max_eq_right (WithBot.coe_le_coe.mpr h)]
          · have hdual : qa ≤ qb := OrderDual.toDual_le_toDual.mp h
            have hmin : min (qa : WithTop ℚᵒᵈ) (qb : WithTop ℚᵒᵈ) = (qa : WithTop ℚᵒᵈ) :=
              min_eq_left (WithTop.coe_le_coe.mpr hdual)
            rw [hmin]
            change WithBot.some (OrderDual.ofDual qa) =
              max (WithBot.some (OrderDual.ofDual qa)) (WithBot.some (OrderDual.ofDual qb))
            rw [max_eq_left (WithBot.coe_le_coe.mpr h)]

private theorem withTopDualToTrop_antitone {a b : WithTop ℚᵒᵈ} (h : a ≤ b) :
    withTopDualToTrop b ≤ withTopDualToTrop a := by
  cases a with
  | top =>
      have hb : b = ⊤ := top_unique h
      subst hb
      exact le_rfl
  | coe qa =>
      cases b with
      | top =>
          simp only [withTopDualToTrop]
          exact bot_le
      | coe qb =>
          have hdual : qa ≤ qb := WithTop.coe_le_coe.mp h
          have hrat : OrderDual.ofDual qb ≤ OrderDual.ofDual qa :=
            OrderDual.toDual_le_toDual.mp hdual
          change MaxTropical.trop (WithBot.some (OrderDual.ofDual qb)) ≤
            MaxTropical.trop (WithBot.some (OrderDual.ofDual qa))
          rw [← MaxTropical.untrop_le_iff]
          exact WithBot.coe_le_coe.mpr hrat

/-- **Multiplicativity of Valuation (`tropVal_mul`):**
`val(f * g) = val(f) ⊙ val(g)` (`val(f) + val(g)` in `WithBot ℚ`). -/
theorem tropVal_mul (f g : PuiseuxHahn) : tropVal (f * g) = tropVal f * tropVal g := by
  by_cases hf : f = 0
  · subst hf; simp
  by_cases hg : g = 0
  · subst hg; simp
  have hmul : (f * g).orderTop = f.orderTop + g.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hg,
      ← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hf hg),
      ← WithTop.coe_add, WithTop.coe_eq_coe]
    exact HahnSeries.order_mul hf hg
  rw [tropVal_eq_helper, hmul, withTopDualToTrop_add]
  rfl

/-- **Ultrametric Inequality (`tropVal_add_le`):**
`val(f + g) ≤ val(f) ⊕ val(g) = max(val(f), val(g))`. -/
theorem tropVal_add_le (f g : PuiseuxHahn) : tropVal (f + g) ≤ tropVal f + tropVal g := by
  rw [tropVal_eq_helper, tropVal_eq_helper, tropVal_eq_helper, ← withTopDualToTrop_min]
  exact withTopDualToTrop_antitone HahnSeries.min_orderTop_le_orderTop_add

/-- Nonnegative Hahn series are closed under addition. -/
theorem nonnegHahn_add {f g : PuiseuxHahn} (hf : nonnegHahn f) (hg : nonnegHahn g) :
    nonnegHahn (f + g) := by
  exact add_nonneg hf hg

/-- Nonnegative Hahn series are closed under multiplication. -/
theorem nonnegHahn_mul {f g : PuiseuxHahn} (hf : nonnegHahn f) (hg : nonnegHahn g) :
    nonnegHahn (f * g) := by
  exact mul_nonneg hf hg

/-- **Cancellation-Free Nonnegative Tropicalization (`tropVal_add_of_nonneg`):**
For any two lexicographically nonnegative Hahn series `f, g ≥ 0`, leading coefficients never
cancel, so `tropVal (f + g) = tropVal f + tropVal g` (`max(tropVal f, tropVal g)`). -/
theorem tropVal_add_of_nonneg {f g : PuiseuxHahn} (hf : nonnegHahn f) (hg : nonnegHahn g) :
    tropVal (f + g) = tropVal f + tropVal g := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  by_cases hg0 : g = 0
  · subst hg0; simp
  have hf_pos : (0 : ℝ) < f.leadingCoeff :=
    HahnSeries.leadingCoeff_pos_iff.mpr
      (lt_of_le_of_ne hf (fun h => hf0 (congrArg ofLex h).symm))
  have hg_pos : (0 : ℝ) < g.leadingCoeff :=
    HahnSeries.leadingCoeff_pos_iff.mpr
      (lt_of_le_of_ne hg (fun h => hg0 (congrArg ofLex h).symm))
  have hof : f.orderTop = WithTop.some f.order :=
    (HahnSeries.order_eq_orderTop_of_ne_zero hf0).symm
  have hog : g.orderTop = WithTop.some g.order :=
    (HahnSeries.order_eq_orderTop_of_ne_zero hg0).symm
  let m : ℚᵒᵈ := min f.order g.order
  have hfc : f.coeff f.order = f.leadingCoeff := HahnSeries.leadingCoeff_eq.symm
  have hgc : g.coeff g.order = g.leadingCoeff := HahnSeries.leadingCoeff_eq.symm
  have hm_coeff : (f + g).coeff m ≠ 0 := by
    rw [HahnSeries.coeff_add]
    rcases lt_trichotomy f.order g.order with hlt | heq | hgt
    · have hm : m = f.order := min_eq_left hlt.le
      rw [hm]
      have hgm : g.coeff f.order = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hog]; exact WithTop.coe_lt_coe.mpr hlt)
      rw [hfc, hgm, add_zero]
      exact hf_pos.ne'
    · have hm : m = f.order := by simp [m, heq]
      rw [hm, hfc]
      have hgm : g.coeff f.order = g.leadingCoeff := by rw [heq]; exact hgc
      rw [hgm]
      exact (add_pos hf_pos hg_pos).ne'
    · have hm : m = g.order := min_eq_right hgt.le
      rw [hm]
      have hfm : f.coeff g.order = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hof]; exact WithTop.coe_lt_coe.mpr hgt)
      rw [hfm, hgc, zero_add]
      exact hg_pos.ne'
  have hle1 : (f + g).orderTop ≤ WithTop.some m := HahnSeries.orderTop_le_of_coeff_ne_zero hm_coeff
  have hle2 : WithTop.some m ≤ (f + g).orderTop := by
    have hmin_eq : min f.orderTop g.orderTop = WithTop.some m := by
      rw [hof, hog]
      rcases le_total f.order g.order with h | h
      · simp [m, min_eq_left h, min_eq_left (WithTop.coe_le_coe.mpr h)]
      · simp [m, min_eq_right h, min_eq_right (WithTop.coe_le_coe.mpr h)]
    rw [← hmin_eq]
    exact HahnSeries.min_orderTop_le_orderTop_add
  have hord : (f + g).orderTop = min f.orderTop g.orderTop := by
    rw [le_antisymm hle1 hle2]
    rw [hof, hog]
    rcases le_total f.order g.order with h | h
    · simp [m, min_eq_left h, min_eq_left (WithTop.coe_le_coe.mpr h)]
    · simp [m, min_eq_right h, min_eq_right (WithTop.coe_le_coe.mpr h)]
  rw [tropVal_eq_helper, hord, withTopDualToTrop_min]
  rfl

private theorem nonnegHahn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PuiseuxHahn)
    (hnn : ∀ i ∈ s, nonnegHahn (f i)) : nonnegHahn (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | insert b t hb iht =>
      rw [Finset.sum_insert hb]
      exact nonnegHahn_add (hnn b (Finset.mem_insert_self b t))
        (iht (fun i hi => hnn i (Finset.mem_insert_of_mem hi)))

/-- Finite sum version of `tropVal_add_of_nonneg`: for any finite family of nonnegative Hahn
series `f : ι → PuiseuxHahn`, valuation commutes with finite summation. -/
theorem tropVal_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → PuiseuxHahn)
    (hnn : ∀ i ∈ s, nonnegHahn (f i)) :
    tropVal (s.sum f) = s.sum (fun i => tropVal (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_nn : nonnegHahn (f a) := hnn a (Finset.mem_insert_self a s)
      have hs_nn : ∀ i ∈ s, nonnegHahn (f i) :=
        fun i hi => hnn i (Finset.mem_insert_of_mem hi)
      have hsum_nn : nonnegHahn (s.sum f) := nonnegHahn_finset_sum s f hs_nn
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tropVal_add_of_nonneg ha_nn hsum_nn, ih hs_nn]

/-! ## Section 2: Log-Glass Valuation, Maslov Sandwich, & Uniform Convergence -/

/-- Base-`t` real logarithm `log_t(x) = ln(x) / ln(t)` for `t > 1`. -/
noncomputable def logBase (t x : ℝ) : ℝ :=
  Real.log x / Real.log t

/-- Positivity of `Real.log t` for `1 < t`. -/
theorem log_pos_of_one_lt {t : ℝ} (ht : 1 < t) : 0 < Real.log t :=
  Real.log_pos ht

/-- `logBase t` turns multiplication of positive reals into addition. -/
theorem logBase_mul {t x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logBase t (x * y) = logBase t x + logBase t y := by
  unfold logBase
  rw [Real.log_mul hx.ne' hy.ne', add_div]

/-- `logBase t` turns division of positive reals into subtraction. -/
theorem logBase_div {t x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logBase t (x / y) = logBase t x - logBase t y := by
  unfold logBase
  rw [Real.log_div hx.ne' hy.ne', sub_div]

/-- `logBase t` preserves `≤` on positive reals when `1 < t`. -/
theorem logBase_le_logBase {t x y : ℝ} (ht : 1 < t) (hx : 0 < x) (hxy : x ≤ y) :
    logBase t x ≤ logBase t y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (log_pos_of_one_lt ht).le

/-- **Maslov Log-Sum Sandwich (`maslov_log_sum_sandwich`):**
For any `N ≥ 1` nonnegative real numbers `a_0, ..., a_{N-1}` with `0 < ∑ a_i` and any `t > 1`,
`max_i log_t(a_i) ≤ log_t(∑_i a_i) ≤ max_i log_t(a_i) + log_t(N)`. -/
theorem maslov_log_sum_sandwich {N : Nat} (hN : 1 ≤ N) {t : ℝ} (ht : 1 < t)
    (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (hpos : 0 < Finset.univ.sum a) :
    let m := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ a
    0 < m ∧
    logBase t m ≤ logBase t (Finset.univ.sum a) ∧
    logBase t (Finset.univ.sum a) ≤ logBase t m + logBase t (N : ℝ) := by
  intro m
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hm_le_sum : m ≤ Finset.univ.sum a := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' hne a
    change Finset.univ.sup' hne a ≤ Finset.univ.sum a
    rw [hi0]
    exact Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i0)
  have hsum_le_Nm : Finset.univ.sum a ≤ (N : ℝ) * m := by
    calc Finset.univ.sum a
        ≤ Finset.univ.sum (fun _ : Fin N => m) :=
          Finset.sum_le_sum (fun i _ => Finset.le_sup' a (Finset.mem_univ i))
      _ = (N : ℝ) * m := by simp
  have hm_pos : 0 < m := by
    by_contra hm_le0
    push Not at hm_le0
    have hsum_le0 : Finset.univ.sum a ≤ 0 := by
      calc Finset.univ.sum a ≤ (N : ℝ) * m := hsum_le_Nm
        _ ≤ (N : ℝ) * 0 := mul_le_mul_of_nonneg_left hm_le0 (Nat.cast_nonneg N)
        _ = 0 := mul_zero _
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨hm_pos, logBase_le_logBase ht hm_pos hm_le_sum, ?_⟩
  have h1 := logBase_le_logBase ht hpos hsum_le_Nm
  rwa [logBase_mul hN_pos hm_pos, add_comm] at h1

/-- **Wide-Neighborhood Complementarity Log-Gap (`wideNeighborhood_log_gap`):**
For any primal-dual slack pair `(w, y)` in the `(1 - θ)`-wide neighborhood of central-path
parameter `μ > 0` (`(1 - θ) * μ ≤ w_i * y_i` and `∑_{i=1}^N w_i * y_i ≤ N * μ`, `0 < θ < 1`),
every coordinate satisfies `|(log_t w_i + log_t y_i) - log_t μ| ≤ log_t(N / (1 - θ))`. -/
theorem wideNeighborhood_log_gap {N : Nat} (hN : 1 ≤ N) {θ μ t : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ) (ht : 1 < t)
    (w y : Fin N → ℝ) (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i)
    (hlo : ∀ i, (1 - θ) * μ ≤ w i * y i) (hsum : Finset.univ.sum (fun i => w i * y i) ≤ N * μ) :
    ∀ i : Fin N, |logBase t (w i) + logBase t (y i) - logBase t μ| ≤
      logBase t ((N : ℝ) / (1 - θ)) := by
  intro i
  have h1m_pos : 0 < 1 - θ := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hwi_pos : 0 < w i * y i := mul_pos (hw i) (hy i)
  have hhi : w i * y i ≤ (N : ℝ) * μ := by
    calc w i * y i ≤ Finset.univ.sum (fun j => w j * y j) :=
          Finset.single_le_sum (fun j _ => (mul_pos (hw j) (hy j)).le) (Finset.mem_univ i)
      _ ≤ (N : ℝ) * μ := hsum
  have hadd : logBase t (w i) + logBase t (y i) = logBase t (w i * y i) :=
    (logBase_mul (hw i) (hy i)).symm
  rw [hadd]
  have hlo_log : logBase t (1 - θ) + logBase t μ ≤ logBase t (w i * y i) := by
    rw [← logBase_mul h1m_pos hμ]
    exact logBase_le_logBase ht (mul_pos h1m_pos hμ) (hlo i)
  have hhi_log : logBase t (w i * y i) ≤ logBase t (N : ℝ) + logBase t μ := by
    rw [← logBase_mul (lt_of_lt_of_le zero_lt_one hN_ge1) hμ]
    exact logBase_le_logBase ht hwi_pos hhi
  have h_inv : -logBase t (1 - θ) = logBase t (1 / (1 - θ)) := by
    rw [logBase_div zero_lt_one h1m_pos]
    simp [logBase]
  have h_mono_lo : logBase t (1 / (1 - θ)) ≤ logBase t ((N : ℝ) / (1 - θ)) := by
    apply logBase_le_logBase ht (div_pos zero_lt_one h1m_pos)
    exact div_le_div_of_nonneg_right hN_ge1 h1m_pos.le
  have h_mono_hi : logBase t (N : ℝ) ≤ logBase t ((N : ℝ) / (1 - θ)) := by
    apply logBase_le_logBase ht (lt_of_lt_of_le zero_lt_one hN_ge1)
    exact le_div_self (by linarith) h1m_pos (by linarith)
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- Explicit `ℓ_∞` distance between two vectors in `ℝ^d`. -/
noncomputable def vecDistInf {d : Nat} (u v : Fin d → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i => |u i - v i|)

/-- Bound on `vecDistInf` from coordinatewise absolute bounds. -/
theorem vecDistInf_le_of_forall {d : Nat} {u v : Fin d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin d, |u i - v i| ≤ B) : vecDistInf u v ≤ B := by
  unfold vecDistInf
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (h a) ih

/-- Coordinatewise bound extracted from `vecDistInf`. -/
theorem abs_sub_le_vecDistInf {d : Nat} (u v : Fin d → ℝ) (i : Fin d) :
    |u i - v i| ≤ vecDistInf u v := by
  unfold vecDistInf
  have hle : ∀ (s : Finset (Fin d)), i ∈ s →
      |u i - v i| ≤ s.fold max 0 (fun j => |u j - v j|) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => cases hs
    | insert a t ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hs with rfl | ht
        · exact le_max_left _ _
        · exact le_trans (ih ht) (le_max_right _ _)
  exact hle Finset.univ (Finset.mem_univ i)

/-- **Uniform Central-Path Convergence (`abgj_uniform_central_path_convergence`):**
If a real central-path point satisfies `d_∞ ≤ log_t(N / (1 - θ)) + δ(t)` with Maslov
perturbation `δ(t) ≤ C / ln(t)` (`C ≥ 0`), then for every `ε > 0`, taking
`t > exp((ln(N / (1 - θ)) + C) / ε)` forces `d_∞ < ε`. -/
theorem abgj_uniform_central_path_convergence {d N : Nat} (_hN : 1 ≤ N) {θ C ε : ℝ}
    (_hθ0 : 0 < θ) (_hθ1 : θ < 1) (_hC : 0 ≤ C) (hε : 0 < ε)
    (t : ℝ) (ht1 : 1 < t)
    (ht_large : Real.exp ((Real.log ((N : ℝ) / (1 - θ)) + C) / ε) < t)
    (u v : Fin d → ℝ) (δt : ℝ)
    (hδ : δt ≤ C / Real.log t)
    (hd : vecDistInf u v ≤ logBase t ((N : ℝ) / (1 - θ)) + δt) :
    vecDistInf u v < ε := by
  have hlogt : 0 < Real.log t := Real.log_pos ht1
  have hlog_gt : (Real.log ((N : ℝ) / (1 - θ)) + C) / ε < Real.log t := by
    have hpos_exp : 0 < Real.exp ((Real.log ((N : ℝ) / (1 - θ)) + C) / ε) := Real.exp_pos _
    have := Real.log_lt_log hpos_exp ht_large
    rwa [Real.log_exp] at this
  have hbound : (Real.log ((N : ℝ) / (1 - θ)) + C) / Real.log t < ε := by
    rw [div_lt_iff₀ hlogt]
    have := (div_lt_iff₀ hε).mp hlog_gt
    linarith
  have hsum : logBase t ((N : ℝ) / (1 - θ)) + δt ≤
      (Real.log ((N : ℝ) / (1 - θ)) + C) / Real.log t := by
    unfold logBase
    rw [add_div]
    linarith
  linarith

/-! ## Section 3: The `realCEX(r, t)` LP & Exact `2^{r-1}` Tropical Tent-Map Staircase -/

/-- Variable count `2 * r` of `realCEX(r, t)`. -/
def abgjNumVars (r : Nat) : Nat := 2 * r

/-- Inequality count `3 * r + 1` of `realCEX(r, t)`. -/
def abgjNumIneq (r : Nat) : Nat := 3 * r + 1

/-- Explicit list of `(a, b)` inequality rows `⟨a, x⟩ ≤ b` defining `realCEX(r, t)` for `r ≥ 1`.
Encodes:
- `x_1 ≤ t^2` and `x_2 ≤ t`,
- for `j = 1, ..., r - 1`: `x_{2j+1} ≤ t x_{2j-1}`, `x_{2j+1} ≤ t x_{2j}`,
  `x_{2j+2} ≤ t^{1 - 2^{-j}} (x_{2j-1} + x_{2j})`,
- `x_{2r-1} ≥ 0` and `x_{2r} ≥ 0`. -/
noncomputable def realCEXRows (r : Nat) (t : ℝ) : List ((Fin (2 * r) → ℝ) × ℝ) :=
  if _hr : 1 ≤ r then
    let r0 : (Fin (2 * r) → ℝ) × ℝ := (fun k => if k.val = 0 then 1 else 0, t ^ 2)
    let r1 : (Fin (2 * r) → ℝ) × ℝ := (fun k => if k.val = 1 then 1 else 0, t)
    let mid : List ((Fin (2 * r) → ℝ) × ℝ) :=
      (List.finRange (r - 1)).flatMap fun j =>
        let i1 := 2 * j.val
        let i2 := 2 * j.val + 1
        let i3 := 2 * (j.val + 1)
        let i4 := 2 * (j.val + 1) + 1
        let α := t ^ ((1 : ℝ) - (2 : ℝ) ^ (-(j.val + 1 : Int)))
        [ (fun k => if k.val = i3 then 1 else if k.val = i1 then -t else 0, 0),
          (fun k => if k.val = i3 then 1 else if k.val = i2 then -t else 0, 0),
          (fun k => if k.val = i4 then 1 else if k.val = i1 ∨ k.val = i2 then -α else 0, 0) ]
    let l1 : (Fin (2 * r) → ℝ) × ℝ := (fun k => if k.val = 2 * r - 2 then -1 else 0, 0)
    let l2 : (Fin (2 * r) → ℝ) × ℝ := (fun k => if k.val = 2 * r - 1 then -1 else 0, 0)
    [r0, r1] ++ mid ++ [l1, l2]
  else []

/-- Exact inequality count of `realCEXRows r t` equals `3 * r + 1` for every `r ≥ 1`. -/
theorem realCEXRows_length {r : Nat} (hr : 1 ≤ r) (t : ℝ) :
    (realCEXRows r t).length = abgjNumIneq r := by
  unfold realCEXRows abgjNumIneq
  simp only [hr, ↓reduceDIte, List.length_append, List.length_cons, List.length_nil]
  have hmid : ((List.finRange (r - 1)).flatMap fun j : Fin (r - 1) =>
      let i1 := 2 * j.val
      let i2 := 2 * j.val + 1
      let i3 := 2 * (j.val + 1)
      let i4 := 2 * (j.val + 1) + 1
      let α := t ^ ((1 : ℝ) - (2 : ℝ) ^ (-(j.val + 1 : Int)))
      ([ (fun k : Fin (2 * r) => if k.val = i3 then 1 else if k.val = i1 then -t else 0, (0 : ℝ)),
         (fun k : Fin (2 * r) => if k.val = i3 then 1 else if k.val = i2 then -t else 0, (0 : ℝ)),
         (fun k : Fin (2 * r) =>
            if k.val = i4 then 1 else if k.val = i1 ∨ k.val = i2 then -α else 0,
            (0 : ℝ)) ])).length = 3 * (r - 1) := by
    have hlen : ∀ (L : List (Fin (r - 1)))
        (f : Fin (r - 1) → List ((Fin (2 * r) → ℝ) × ℝ)),
        (∀ x, (f x).length = 3) → (L.flatMap f).length = 3 * L.length := by
      intro L f hf
      induction L with
      | nil => simp
      | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, hf a, ih, List.length_cons]
          omega
    rw [hlen (List.finRange (r - 1)) _ (fun _ => rfl), List.length_finRange]
  rw [hmid]
  omega

/-- Direct coordinate predicate for feasibility of `x : Fin (2 * r) → ℝ` in `realCEX(r, t)`. -/
def realCEXFeas (r : Nat) (t : ℝ) (x : Fin (2 * r) → ℝ) : Prop :=
  (hr : 1 ≤ r) →
    x ⟨0, by omega⟩ ≤ t ^ 2 ∧
    x ⟨1, by omega⟩ ≤ t ∧
    (∀ j : Fin (r - 1),
      let hi1 : 2 * j.val < 2 * r := by omega
      let hi2 : 2 * j.val + 1 < 2 * r := by omega
      let hi3 : 2 * (j.val + 1) < 2 * r := by omega
      let hi4 : 2 * (j.val + 1) + 1 < 2 * r := by omega
      x ⟨2 * (j.val + 1), hi3⟩ ≤ t * x ⟨2 * j.val, hi1⟩ ∧
      x ⟨2 * (j.val + 1), hi3⟩ ≤ t * x ⟨2 * j.val + 1, hi2⟩ ∧
      x ⟨2 * (j.val + 1) + 1, hi4⟩ ≤
        t ^ ((1 : ℝ) - (2 : ℝ) ^ (-(j.val + 1 : Int))) *
          (x ⟨2 * j.val, hi1⟩ + x ⟨2 * j.val + 1, hi2⟩)) ∧
    0 ≤ x ⟨2 * r - 2, by omega⟩ ∧
    0 ≤ x ⟨2 * r - 1, by omega⟩

private theorem realCEX_pair_nonneg {r : Nat} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t)
    {x : Fin (2 * r) → ℝ} (hx : realCEXFeas r t x) :
    ∀ d : Nat, d < r →
      0 ≤ x ⟨2 * (r - 1 - d), by omega⟩ ∧ 0 ≤ x ⟨2 * (r - 1 - d) + 1, by omega⟩ := by
  intro d
  induction d with
  | zero =>
      intro _
      have hfeas := hx hr
      have he1 : (⟨2 * (r - 1 - 0), by omega⟩ : Fin (2 * r)) = ⟨2 * r - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have he2 : (⟨2 * (r - 1 - 0) + 1, by omega⟩ : Fin (2 * r)) = ⟨2 * r - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he1, he2]
      exact ⟨hfeas.2.2.2.1, hfeas.2.2.2.2⟩
  | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      let jVal := r - 1 - (d + 1)
      have hjLt : jVal < r - 1 := by dsimp [jVal]; omega
      have hstep := (hx hr).2.2.1 ⟨jVal, hjLt⟩
      have heq3 : (⟨2 * (jVal + 1), by omega⟩ : Fin (2 * r)) =
          ⟨2 * (r - 1 - d), by omega⟩ := Fin.ext (by dsimp [jVal]; omega)
      have h0_le_next : 0 ≤ x ⟨2 * (jVal + 1), by omega⟩ := by
        rw [heq3]; exact hnext.1
      have h1 : 0 ≤ t * x ⟨2 * jVal, by omega⟩ := le_trans h0_le_next hstep.1
      have h2 : 0 ≤ t * x ⟨2 * jVal + 1, by omega⟩ := le_trans h0_le_next hstep.2.1
      exact ⟨nonneg_of_mul_nonneg_right h1 ht, nonneg_of_mul_nonneg_right h2 ht⟩

/-- **Implicit Nonnegativity of `realCEX(r, t)` (`realCEX_all_vars_nonneg`):**
Although only `x_{2r-1} ≥ 0` and `x_{2r} ≥ 0` are stated explicitly in the `3r + 1` inequalities,
backward induction through `x_{2j+1} ≤ t x_{2j-1}, t x_{2j}` forces `x_k ≥ 0` for all `2r`
coordinates whenever `t > 0`. -/
theorem realCEX_all_vars_nonneg {r : Nat} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t)
    {x : Fin (2 * r) → ℝ} (hx : realCEXFeas r t x) : ∀ k : Fin (2 * r), 0 ≤ x k := by
  intro k
  let d := (r - 1) - (k.val / 2)
  have hd : d < r := by dsimp [d]; omega
  have hpair := realCEX_pair_nonneg hr ht hx d hd
  by_cases hmod : k.val % 2 = 0
  · have he : k = ⟨2 * (r - 1 - d), by omega⟩ := Fin.ext (by dsimp [d]; omega)
    rw [he]; exact hpair.1
  · have he : k = ⟨2 * (r - 1 - d) + 1, by omega⟩ := Fin.ext (by dsimp [d]; omega)
    rw [he]; exact hpair.2

/-- **Strict Interior Witness for `realCEX(r, t)` (`realCEX_strict_interior`):**
For `r ≥ 1` and `t > 1`, the scaled interior point `x_k = t / 2^{k+1}` is strictly feasible for
all `3r + 1` inequalities. -/
theorem realCEX_strict_interior {r : Nat} (hr : 1 ≤ r) {t : ℝ} (ht : 1 < t) :
    ∃ x : Fin (2 * r) → ℝ,
      realCEXFeas r t x ∧
      (∀ k : Fin (2 * r), 0 < x k) ∧
      x ⟨0, by omega⟩ < t ^ 2 ∧
      x ⟨1, by omega⟩ < t := by
  let x : Fin (2 * r) → ℝ := fun k => t / ((2 : ℝ) ^ (k.val + 1))
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hx_pos : ∀ k : Fin (2 * r), 0 < x k := by
    intro k; dsimp [x]; positivity
  refine ⟨x, fun _ => ?_, hx_pos, ?_, ?_⟩
  · refine ⟨?_, ?_, fun j => ?_, ?_, ?_⟩
    · dsimp [x]
      have h1 : t / (2 : ℝ) < t := by linarith
      have h2 : t ≤ t ^ 2 := by nlinarith
      linarith
    · dsimp [x]; linarith
    · refine ⟨?_, ?_, ?_⟩
      · dsimp [x]
        have hpow : (2 : ℝ) ^ (2 * j.val + 1) ≤ (2 : ℝ) ^ (2 * (j.val + 1) + 1) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
        have h1 : t / (2 : ℝ) ^ (2 * (j.val + 1) + 1) ≤ t / (2 : ℝ) ^ (2 * j.val + 1) :=
          div_le_div_of_nonneg_left ht0.le (by positivity) hpow
        have h3 : t / (2 : ℝ) ^ (2 * j.val + 1) ≤ t * (t / (2 : ℝ) ^ (2 * j.val + 1)) := by
          calc t / (2 : ℝ) ^ (2 * j.val + 1)
              = 1 * (t / (2 : ℝ) ^ (2 * j.val + 1)) := (one_mul _).symm
            _ ≤ t * (t / (2 : ℝ) ^ (2 * j.val + 1)) :=
                mul_le_mul_of_nonneg_right ht.le (by positivity)
        exact le_trans h1 h3
      · dsimp [x]
        have hpow : (2 : ℝ) ^ (2 * j.val + 1 + 1) ≤ (2 : ℝ) ^ (2 * (j.val + 1) + 1) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
        have h1 : t / (2 : ℝ) ^ (2 * (j.val + 1) + 1) ≤ t / (2 : ℝ) ^ (2 * j.val + 1 + 1) :=
          div_le_div_of_nonneg_left ht0.le (by positivity) hpow
        have h2 : t / (2 : ℝ) ^ (2 * j.val + 1 + 1) ≤
            t * (t / (2 : ℝ) ^ (2 * j.val + 1 + 1)) := by
          calc t / (2 : ℝ) ^ (2 * j.val + 1 + 1)
              = 1 * (t / (2 : ℝ) ^ (2 * j.val + 1 + 1)) := (one_mul _).symm
            _ ≤ t * (t / (2 : ℝ) ^ (2 * j.val + 1 + 1)) :=
                mul_le_mul_of_nonneg_right ht.le (by positivity)
        exact le_trans h1 h2
      · dsimp [x]
        have hexp_nn : (0 : ℝ) ≤ (1 : ℝ) - (2 : ℝ) ^ (-(j.val + 1 : Int)) := by
          have hz1 : (2 : ℝ) ^ (-(j.val + 1 : Int)) ≤ 1 := by
            rw [zpow_neg]
            exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by omega))
          linarith
        have ht_ge1 : (1 : ℝ) ≤ t ^ ((1 : ℝ) - (2 : ℝ) ^ (-(j.val + 1 : Int))) :=
          Real.one_le_rpow ht.le hexp_nn
        have hpow : (2 : ℝ) ^ (2 * j.val + 1) ≤ (2 : ℝ) ^ (2 * (j.val + 1) + 1 + 1) := by
          apply pow_le_pow_right₀ (by norm_num); omega
        have h1 : t / (2 : ℝ) ^ (2 * (j.val + 1) + 1 + 1) ≤ t / (2 : ℝ) ^ (2 * j.val + 1) :=
          div_le_div_of_nonneg_left ht0.le (by positivity) hpow
        have h2 : t / (2 : ℝ) ^ (2 * j.val + 1) ≤
            t / (2 : ℝ) ^ (2 * j.val + 1) + t / (2 : ℝ) ^ (2 * j.val + 1 + 1) :=
          le_add_of_nonneg_right (by positivity)
        have h3 : t / (2 : ℝ) ^ (2 * j.val + 1) + t / (2 : ℝ) ^ (2 * j.val + 1 + 1) ≤
            t ^ ((1 : ℝ) - (2 : ℝ) ^ (-(j.val + 1 : Int))) *
              (t / (2 : ℝ) ^ (2 * j.val + 1) + t / (2 : ℝ) ^ (2 * j.val + 1 + 1)) := by
          calc _ = 1 * (t / (2 : ℝ) ^ (2 * j.val + 1) + t / (2 : ℝ) ^ (2 * j.val + 1 + 1)) :=
                (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right ht_ge1 (by positivity)
        exact le_trans (le_trans h1 h2) h3
    · exact (hx_pos _).le
    · exact (hx_pos _).le
  · dsimp [x]
    have h1 : t / (2 : ℝ) < t := by linarith
    have h2 : t ≤ t ^ 2 := by nlinarith
    linarith
  · dsimp [x]; linarith

/-- Tropical central-path coordinate pair `(X_{2j+1}, X_{2j+2})` of `realCEX` parameterized by
`lam : ℚ` (`X_1 = lam`, `X_2 = 1`), iterating the exact tropical tent constraints:
`X_{2j+1} = 1 + min(X_{2j-1}, X_{2j})` and `X_{2j+2} = (1 - 2^{-j}) + max(X_{2j-1}, X_{2j})`. -/
def tropCEXPair : Nat → ℚ → ℚ × ℚ
  | 0, lam => (lam, 1)
  | j + 1, lam =>
      let p := tropCEXPair j lam
      (1 + min p.1 p.2, (1 - 1 / ((2 ^ (j + 1) : Nat) : ℚ)) + max p.1 p.2)

/-- Coordinate difference `X_{2j+1} - X_{2j+2}` along `tropCEXPair`. -/
def tropCEXDiff (j : Nat) (lam : ℚ) : ℚ :=
  (tropCEXPair j lam).1 - (tropCEXPair j lam).2

/-- **Tent-Map Folding Identity (`tropCEX_tent_recurrence`):**
`tropCEXDiff 0 lam = lam - 1`, and at every block step `j + 1`:
`tropCEXDiff (j + 1) lam = 2^{-(j+1)} - |tropCEXDiff j lam|`. -/
theorem tropCEX_tent_recurrence (j : Nat) (lam : ℚ) :
    tropCEXDiff (j + 1) lam = 1 / ((2 ^ (j + 1) : Nat) : ℚ) - |tropCEXDiff j lam| := by
  dsimp only [tropCEXDiff]
  rw [tropCEXPair]
  dsimp only
  rcases le_total (tropCEXPair j lam).1 (tropCEXPair j lam).2 with h | h
  · have hmin : min (tropCEXPair j lam).1 (tropCEXPair j lam).2 = (tropCEXPair j lam).1 :=
      min_eq_left h
    have hmax : max (tropCEXPair j lam).1 (tropCEXPair j lam).2 = (tropCEXPair j lam).2 :=
      max_eq_right h
    have habs : |(tropCEXPair j lam).1 - (tropCEXPair j lam).2| =
        (tropCEXPair j lam).2 - (tropCEXPair j lam).1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [hmin, hmax, habs]
    ring
  · have hmin : min (tropCEXPair j lam).1 (tropCEXPair j lam).2 = (tropCEXPair j lam).2 :=
      min_eq_right h
    have hmax : max (tropCEXPair j lam).1 (tropCEXPair j lam).2 = (tropCEXPair j lam).1 :=
      max_eq_left h
    have habs : |(tropCEXPair j lam).1 - (tropCEXPair j lam).2| =
        (tropCEXPair j lam).1 - (tropCEXPair j lam).2 :=
      abs_of_nonneg (sub_nonneg.mpr h)
    rw [hmin, hmax, habs]
    ring

/-- Computable integer absolute value `(if x < 0 then -x else x)` for kernel reduction. -/
def intAbs (x : Int) : Int :=
  if x < 0 then -x else x

/-- `intAbs x` coincides identically with `|x|`. -/
theorem intAbs_eq_abs (x : Int) : intAbs x = |x| := by
  unfold intAbs
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (Int.not_lt.mp h)).symm

/-- Integer-scaled tent fold `foldDown m x`: applies `m` consecutive folding steps
`x ↦ 2^{k} - intAbs x` (`k = m - 1, ..., 0`), computing `2^{r-1} * tropCEXDiff (r - 1)`. -/
def foldDown : Nat → Int → Int
  | 0, x => x
  | m + 1, x => foldDown m (((2 ^ m : Nat) : Int) - intAbs x)

/-- Integer-scaled forward tent recurrence `tentScaled s j x`, tracking `2^s * tropCEXDiff j`. -/
def tentScaled (s : Nat) : Nat → Int → Int
  | 0, x => x
  | j + 1, x => ((2 ^ (s - (j + 1)) : Nat) : Int) - intAbs (tentScaled s j x)

private theorem tentScaled_succ_shift (m j : Nat) (x : Int) :
    tentScaled (m + 1) (j + 1) x = tentScaled m j (((2 ^ m : Nat) : Int) - intAbs x) := by
  induction j with
  | zero =>
      simp [tentScaled]
  | succ j ih =>
      show ((2 ^ (m + 1 - (j + 1 + 1)) : Nat) : Int) - intAbs (tentScaled (m + 1) (j + 1) x) =
        ((2 ^ (m - (j + 1)) : Nat) : Int) - intAbs (tentScaled m j (((2 ^ m : Nat) : Int) - intAbs x))
      rw [ih, show m + 1 - (j + 1 + 1) = m - (j + 1) by omega]

private theorem tentScaled_eq_foldDown : ∀ (m : Nat) (x : Int), tentScaled m m x = foldDown m x
  | 0, _ => rfl
  | m + 1, x => by
      rw [tentScaled_succ_shift m m x, tentScaled_eq_foldDown m (((2 ^ m : Nat) : Int) - intAbs x),
        foldDown]

private theorem tropCEXDiff_eq_tentScaled (s : Nat) (x : Int) :
    ∀ j : Nat, j ≤ s →
      tropCEXDiff j (1 + (x : ℚ) / ((2 ^ s : Nat) : ℚ)) =
        (tentScaled s j x : ℚ) / ((2 ^ s : Nat) : ℚ)
  | 0, _ => by
      simp [tropCEXDiff, tropCEXPair, tentScaled]
  | j + 1, hjs => by
      have ih := tropCEXDiff_eq_tentScaled s x j (by omega)
      rw [tropCEX_tent_recurrence, ih, tentScaled, intAbs_eq_abs]
      have h2pos : (0 : ℚ) < ((2 ^ s : Nat) : ℚ) := by positivity
      have hpow : (2 : Nat) ^ (s - (j + 1)) * 2 ^ (j + 1) = 2 ^ s := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hjs]
      have hpow_q : ((2 ^ (s - (j + 1)) : Nat) : ℚ) / ((2 ^ s : Nat) : ℚ) =
          1 / ((2 ^ (j + 1) : Nat) : ℚ) := by
        have hcast : ((2 ^ (s - (j + 1)) : Nat) : ℚ) * ((2 ^ (j + 1) : Nat) : ℚ) =
            ((2 ^ s : Nat) : ℚ) := by exact_mod_cast hpow
        have hjp : (0 : ℚ) < ((2 ^ (j + 1) : Nat) : ℚ) := by positivity
        field_simp [h2pos.ne', hjp.ne']
        exact hcast
      rw [abs_div, abs_of_pos h2pos, Int.cast_sub, Int.cast_abs, sub_div]
      congr 1
      simpa using hpow_q.symm

private theorem foldDown_succ_abs_eq (m : Nat) (x y : Int) (h : intAbs x = intAbs y) :
    foldDown (m + 1) x = foldDown (m + 1) y := by
  simp only [foldDown, h]

private theorem foldDown_alternating :
    ∀ (m : Nat) (k : Nat) (x : Int),
      k ≤ 2 ^ (m + 1) →
      intAbs x = intAbs (((2 ^ (m + 1) : Nat) : Int) - 2 * (k : Int)) →
      foldDown (m + 1) x = if k % 2 = 0 then (-1 : Int) else 1
  | 0, k, x, hk, hxy => by
      rw [foldDown_succ_abs_eq 0 x (((2 ^ 1 : Nat) : Int) - 2 * (k : Int)) hxy]
      unfold foldDown intAbs
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl <;> decide
  | m + 1, k, x, hk, hxy => by
      rw [foldDown_succ_abs_eq (m + 1) x (((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int)) hxy]
      change foldDown (m + 1) (((2 ^ (m + 1) : Nat) : Int) -
        intAbs (((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int))) = _
      have hpow2 : (2 : Nat) ^ (m + 2) = 2 * 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hk1 : k ≤ 2 ^ (m + 1)
      · have hnonneg : 0 ≤ ((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int) := by
          have : (k : Int) ≤ ((2 ^ (m + 1) : Nat) : Int) := by exact_mod_cast hk1
          have h2 : ((2 ^ (m + 2) : Nat) : Int) = 2 * ((2 ^ (m + 1) : Nat) : Int) := by
            exact_mod_cast hpow2
          omega
        have habs_val : intAbs (((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int)) =
            ((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int) := by
          rw [intAbs_eq_abs, abs_of_nonneg hnonneg]
        have hstep_abs : intAbs (((2 ^ (m + 1) : Nat) : Int) -
            intAbs (((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int))) =
            intAbs (((2 ^ (m + 1) : Nat) : Int) - 2 * (k : Int)) := by
          rw [habs_val, intAbs_eq_abs, intAbs_eq_abs]
          have h2 : ((2 ^ (m + 2) : Nat) : Int) = 2 * ((2 ^ (m + 1) : Nat) : Int) := by
            exact_mod_cast hpow2
          have hneg : ((2 ^ (m + 1) : Nat) : Int) - (((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int)) =
              -(((2 ^ (m + 1) : Nat) : Int) - 2 * (k : Int)) := by omega
          rw [hneg, abs_neg]
        exact foldDown_alternating m k _ hk1 hstep_abs
      · have hk_gt : 2 ^ (m + 1) < k := by omega
        let k' := k - 2 ^ (m + 1)
        have hk'_le : k' ≤ 2 ^ (m + 1) := by
          have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := hpow2
          dsimp [k']; omega
        have hnonpos : ((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int) ≤ 0 := by
          have h1 : ((2 ^ (m + 1) : Nat) : Int) < (k : Int) := by exact_mod_cast hk_gt
          have h2 : ((2 ^ (m + 2) : Nat) : Int) = 2 * ((2 ^ (m + 1) : Nat) : Int) := by
            exact_mod_cast hpow2
          omega
        have habs_val : intAbs (((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int)) =
            2 * (k : Int) - ((2 ^ (m + 2) : Nat) : Int) := by
          rw [intAbs_eq_abs, abs_of_nonpos hnonpos]; ring
        have hstep_abs : intAbs (((2 ^ (m + 1) : Nat) : Int) -
            intAbs (((2 ^ (m + 2) : Nat) : Int) - 2 * (k : Int))) =
            intAbs (((2 ^ (m + 1) : Nat) : Int) - 2 * (k' : Int)) := by
          rw [habs_val, intAbs_eq_abs, intAbs_eq_abs]
          have h2 : ((2 ^ (m + 2) : Nat) : Int) = 2 * ((2 ^ (m + 1) : Nat) : Int) := by
            exact_mod_cast hpow2
          have hk'_sum : (k' : Int) + ((2 ^ (m + 1) : Nat) : Int) = (k : Int) := by
            exact_mod_cast Nat.sub_add_cancel hk_gt.le
          have hk'_int : (k' : Int) = (k : Int) - ((2 ^ (m + 1) : Nat) : Int) := by linarith
          have heq : ((2 ^ (m + 1) : Nat) : Int) - (2 * (k : Int) - ((2 ^ (m + 2) : Nat) : Int)) =
              ((2 ^ (m + 1) : Nat) : Int) - 2 * (k' : Int) := by linarith
          rw [heq]
        have hpar : k' % 2 = k % 2 := by
          have hpow_even : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          have hk_eq : k = k' + 2 * 2 ^ m := by dsimp [k']; omega
          rw [hk_eq, Nat.add_mul_mod_self_left]
        have ih := foldDown_alternating m k' _ hk'_le hstep_abs
        rwa [hpar] at ih

/-- **Exact `2^{r-1}` Alternating Tropical Staircase (`tropCEX_alternating_grid`):**
For every `r ≥ 2` and every dyadic grid index `k ≤ 2 ^ (r - 1)`, the parameter
`lam_k = 2 - k / 2^{r - 2}` satisfies `0 ≤ lam_k ≤ 2` and forces the final coordinate pair
`(X_{2r-1}, X_{2r})` of `tropCEXPair (r - 1) lam_k` to alternate strictly with amplitude
`± 2^{-(r-1)}`:
- Even `k`: `tropCEXDiff (r - 1) lam_k = -2^{-(r-1)} < 0` (`X_{2r-1} < X_{2r}`).
- Odd `k`: `tropCEXDiff (r - 1) lam_k = +2^{-(r-1)} > 0` (`X_{2r-1} > X_{2r}`).
Consequently, the tropical central path executes at least `2^{r-1}` alternating turns. -/
theorem tropCEX_alternating_grid {r : Nat} (hr : 2 ≤ r) {k : Nat} (hk : k ≤ 2 ^ (r - 1)) :
    let lam : ℚ := 2 - (k : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)
    (0 ≤ lam ∧ lam ≤ 2) ∧
    tropCEXDiff (r - 1) lam =
      (if k % 2 = 0 then (-1 : ℚ) else 1) / ((2 ^ (r - 1) : Nat) : ℚ) := by
  intro lam
  have hpow_le : (k : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ) ≤ 2 := by
    have h2pos : (0 : ℚ) < ((2 ^ (r - 2) : Nat) : ℚ) := by positivity
    rw [div_le_iff₀ h2pos]
    have hnat : k ≤ 2 * 2 ^ (r - 2) := by
      have : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
        rw [show r - 1 = (r - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    exact_mod_cast hnat
  have hnonneg : 0 ≤ (k : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ) := by positivity
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  let xInt : Int := ((2 ^ (r - 1) : Nat) : Int) - 2 * (k : Int)
  have hlam_eq : lam = 1 + (xInt : ℚ) / ((2 ^ (r - 1) : Nat) : ℚ) := by
    dsimp [lam, xInt]
    have h1 : (2 ^ (r - 1) : Nat) = 2 * 2 ^ (r - 2) := by
      rw [show r - 1 = (r - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hp1 : (0 : ℚ) < ((2 ^ (r - 1) : Nat) : ℚ) := by positivity
    have hp2 : (0 : ℚ) < ((2 ^ (r - 2) : Nat) : ℚ) := by positivity
    have hcast : (2 : ℚ) ^ (r - 1) = 2 * (2 : ℚ) ^ (r - 2) := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
    field_simp [hp1.ne', hp2.ne']
    push_cast
    rw [hcast]
    ring
  rw [hlam_eq, tropCEXDiff_eq_tentScaled (r - 1) xInt (r - 1) le_rfl, tentScaled_eq_foldDown]
  obtain ⟨m, hm⟩ : ∃ m, r - 1 = m + 1 := ⟨r - 2, by omega⟩
  have hxInt : xInt = ((2 ^ (m + 1) : Nat) : Int) - 2 * (k : Int) := by
    dsimp [xInt]; rw [hm]
  rw [hm] at hk ⊢
  rw [hxInt, foldDown_alternating m k (((2 ^ (m + 1) : Nat) : Int) - 2 * (k : Int)) hk rfl]
  split_ifs <;> simp

/-- **Real Wide-Neighborhood Sign-Flip Transfer (`realCEX_approx_alternating_signs`):**
Whenever `2^{r-1} + 1` real log-coordinate vectors `u_0, ..., u_{2^{r-1}}` approximate
`tropCEXPair (r - 1) lam_k` within `d_∞ < 2^{-r}`, each coordinate difference `u_{k, 2r-1} - u_{k, 2r}`
preserves the exact strict sign of `tropCEXDiff (r - 1) lam_k` (`< 0` for even `k`, `> 0` for
odd `k`), yielding `2^{r-1}` strict real staircase crossings. -/
theorem realCEX_approx_alternating_signs {r : Nat} (hr : 2 ≤ r) {k : Nat} (hk : k ≤ 2 ^ (r - 1))
    {u_odd u_even : ℝ}
    (herr : |u_odd - u_even - (tropCEXDiff (r - 1) (2 - (k : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ)| <
      1 / ((2 ^ (r - 1) : Nat) : ℝ)) :
    (k % 2 = 0 → u_odd < u_even) ∧ (k % 2 = 1 → u_even < u_odd) := by
  have hgrid := (tropCEX_alternating_grid hr hk).2
  have hcast : (tropCEXDiff (r - 1) (2 - (k : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ) =
      (if k % 2 = 0 then (-1 : ℝ) else 1) / ((2 ^ (r - 1) : Nat) : ℝ) := by
    rw [hgrid]
    split_ifs <;> norm_num
  rw [hcast, abs_lt] at herr
  refine ⟨fun hev => ?_, fun hodd => ?_⟩
  · simp only [hev, ↓reduceIte] at herr
    have h1 : (-1 : ℝ) / ((2 ^ (r - 1) : Nat) : ℝ) = -(1 / ((2 ^ (r - 1) : Nat) : ℝ)) := by ring
    rw [h1] at herr
    linarith
  · simp only [hodd, Nat.one_ne_zero, ↓reduceIte] at herr
    linarith

/-- Choice-free turn counter on the scaled integer grid `0..2^{r-1}`: counts consecutive pairs
`(k, k + 1)` where `foldDown (r - 1)` reverses strict sign. -/
def realCEXStaircaseTurns (r : Nat) : Nat :=
  let n := 2 ^ (r - 1)
  ((List.range n).filter fun k : Nat =>
    let a := foldDown (r - 1) ((n : Int) - 2 * (k : Int))
    let b := foldDown (r - 1) ((n : Int) - 2 * ((k + 1 : Nat) : Int))
    (a < 0 && 0 < b) || (0 < a && b < 0)).length

/-- **Choice-Free `decide` Witness for `realCEX(r = 2..5)` Staircase `(2, 4, 8, 16)`
(`witness_realCEX_staircase_2_4_8_16`):**
Computes and verifies strictly without choice that the tropical tent-map staircase executes
exactly `(2, 4, 8, 16)` alternating strict sign flips for `r = 2, 3, 4, 5`, and attains `± 1`
(`± 2^{-(r-1)}` unscaled) at every grid point `0..2^{r-1}`. -/
theorem witness_realCEX_staircase_2_4_8_16 :
    realCEXStaircaseTurns 2 = 2 ∧
    realCEXStaircaseTurns 3 = 4 ∧
    realCEXStaircaseTurns 4 = 8 ∧
    realCEXStaircaseTurns 5 = 16 ∧
    (∀ k : Fin 3, foldDown 1 (2 - 2 * (k.val : Int)) = if k.val % 2 = 0 then -1 else 1) ∧
    (∀ k : Fin 5, foldDown 2 (4 - 2 * (k.val : Int)) = if k.val % 2 = 0 then -1 else 1) ∧
    (∀ k : Fin 9, foldDown 3 (8 - 2 * (k.val : Int)) = if k.val % 2 = 0 then -1 else 1) ∧
    (∀ k : Fin 17, foldDown 4 (16 - 2 * (k.val : Int)) = if k.val % 2 = 0 then -1 else 1) := by
  decide

end PNP.TropicalCentralPathCore
