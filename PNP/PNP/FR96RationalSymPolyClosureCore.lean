/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FR96GapPCertificateCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fortnow–Reingold (1996) Polynomial-Arity Truth-Table Compilation Core

This module proves the core probability-distribution and denominator-clearing compilation lemmas of
Fortnow and Reingold (*`PP` Is Closed under Truth-Table Reductions*, *Information and Computation*
124(1):1–6, 1996, `doi:10.1006/inco.1996.0001`), upgrading bounded-arity `O(log n)` truth-table
closure to full polynomial-arity (`m = poly(n)`) non-adaptive closure for both deterministic
(`P^{PP}_{tt}`) and counting/randomized (`BPP^{PP}_{tt}`, `PP^{PP}_{tt}`) evaluators:

1. **Section 1 — Product Probability Distributions on `{0, 1}^m` and Bernoulli Concentration:**
   - Given per-coordinate nonnegative weights `p : Fin m → Bool → ℚ` with `p i false + p i true = 1`,
     defines `prodWeight p v = ∏_{i < m} p i (v i)`.
   - Proves `prodWeight_nonneg`, the exact partition-of-unity identity
     `∑_{v ∈ {0, 1}^m} prodWeight p v = 1` (`sum_prodWeight_eq_one`), Bernoulli's lower bound
     `1 - m * ε ≤ (1 - ε) ^ m ≤ prodWeight p v*` (`bernoulli_pow_ge`, `prodWeight_true_vec_ge`),
     and the off-target mass bound `∑_{v ≠ v*} prodWeight p v ≤ m * ε`
     (`sum_erase_prodWeight_le`).
2. **Section 2 — Weighted-Average Sign Preservation (`weighted_avg_pos_of_margin`,
   `weighted_avg_neg_of_margin`):**
   - For any probability distribution `w` concentrating mass `≥ 1 - δ` on `v*` and any bounded
     evaluator `E : (Fin m → Bool) → ℚ` with `|E v| ≤ M` and signal margin `|E v*| ≥ γ > 0`,
     proves that `(γ + M) * δ < γ` guarantees strict sign agreement between `∑_v E v * w v` and
     `E v*`.
   - Specializes to deterministic `±1` evaluators (`γ = M = 1`, `δ < 1 / 4` yielding `|F| > 1 / 2`),
     bounded-margin `BPP` evaluators (`γ = M / 2`, `δ < 1 / 3`), and arbitrary odd-padded `PP`
     evaluators (`γ = 1`, `M = 2 ^ (bE + 2)`).
3. **Section 3 — Simultaneous Common-Denominator Clearing Identities:**
   - Because Newman's `{0, 1}` indicators `I_1(y) = (B(y) + A(y)) / (2 B(y)) = Q(y) / B(y)` and
     `I_0(y) = (B(y) - A(y)) / (2 B(y)) = Q(-y) / B(y)` share the exact same strictly positive
     denominator `B(y)` independent of the bit choice `v_i ∈ {0, 1}`, multiplying
     `F(x) = ∑_{v ∈ {0, 1}^m} E(x, v) · ∏_i I_{v_i}(g_i(x))` by the single positive common
     denominator `D(x) = ∏_{i < m} B(g_i(x)) > 0` clears all `2 ^ m` terms simultaneously:
     `G(x) = D(x) · F(x) = ∑_{v ∈ {0, 1}^m} E(x, v) · ∏_{i < m} Q((-1)^{1 - v_i} g_i(x))`
     (`fr96_denominator_clearing_identity`), and similarly `2 ^ m · G(x)` equals the `(B ± A)` form
     with common denominator `∏_i (2 B(g_i(x)))` (`fr96_denominator_clearing_identity_two`).
4. **Section 4 — Master `GapFunc` Compilers (`fr96CompileDet`, `fr96CompileMarginGap`,
   `fr96CompileGap`):**
   - Compiles all three reduction regimes into explicit computable `GapFunc` witness tables via
     `GapFunc.boolVecSum`, using `m` witness bits to guess `v ∈ {0, 1}^m` and polynomial witness
     bits per branch:
     * **`fr96CompileDet`** (`P^{PP}_{tt}`): `t = Nat.log 2 (m + 1) + 2`, witness bit-length
       `m + 2 * m * t * (b + 2) * (b + 3)`, strict rational margin `|F(x)| > 1 / 2`, exact sign
       equivalence `0 < G.eval x ↔ E x v* = true`.
     * **`fr96CompileMarginGap`** (`BPP^{PP}_{tt}` / half-margin `PP`): same `t = O(log m)`
       independent of `bE`, witness bit-length `m + bE + 2 * m * t * (b + 2) * (b + 3)`.
     * **`fr96CompileGap`** (full `PP^{PP}_{tt}`): `t = (bE + 2) + Nat.log 2 (m + 1) + 2`, witness
       bit-length `m + (bE + 2) + 2 * m * t * (b + 2) * (b + 3)`.
5. **Section 5 — Explicit Polynomial Bit-Length Envelopes:**
   - Proves clean closed-form polynomial bounds on the compiled witness bit-lengths in terms of
     `(m, b, bE)` for direct asymptotic instantiation in `FR96PPTruthTableClosureTheorem`.

## References

- Lance Fortnow and Nick Reingold, *`PP` Is Closed under Truth-Table Reductions*,
  *Information and Computation* 124(1):1–6, 1996, `doi:10.1006/inco.1996.0001`.
- Richard Beigel, Nick Reingold, and Daniel Spielman, *`PP` Is Closed under Intersection*,
  *Journal of Computer and System Sciences* 50(2):191–202, 1995.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FR96RationalSymPolyClosureCore

open scoped BigOperators
open PNP.FR96GapPCertificateCore

/-! ## Section 1: Product Probability Distributions on `{0, 1}^m` and Bernoulli Concentration -/

/-- Monotonicity of finite rational products with nonnegative lower factors. -/
private theorem rat_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hgs hfs (le_trans hfa hfga)

/-- Product weight `w_v = ∏_{i < m} p i (v i)` induced on `{0, 1}^m` by per-coordinate weights
`p : Fin m → Bool → ℚ`. -/
def prodWeight {m : Nat} (p : Fin m → Bool → ℚ) (v : Fin m → Bool) : ℚ :=
  ∏ i : Fin m, p i (v i)

/-- Every product weight `prodWeight p v` is nonnegative when every coordinate weight is nonnegative. -/
theorem prodWeight_nonneg {m : Nat} (p : Fin m → Bool → ℚ) (hp : ∀ i b, 0 ≤ p i b)
    (v : Fin m → Bool) : 0 ≤ prodWeight p v :=
  Finset.prod_nonneg fun i _ => hp i (v i)

/-- Distributive expansion: summing `prodWeight p v` over all `v ∈ {0, 1}^m` equals the product of
coordinate totals `∏_{i < m} (p i false + p i true)`. -/
theorem sum_prodWeight_eq_prod_add :
    ∀ {m : Nat} (p : Fin m → Bool → ℚ),
      (∑ v : Fin m → Bool, prodWeight p v) = ∏ i : Fin m, (p i false + p i true)
  | 0, p => by
      unfold prodWeight
      simp [card_finBool]
  | m + 1, p => by
      have hbody : ∀ v : Fin (m + 1) → Bool,
          prodWeight p v = p 0 (v 0) * prodWeight (fun j : Fin m => p j.succ) (fun j => v j.succ) := by
        intro v
        unfold prodWeight
        exact Fin.prod_univ_succ fun i : Fin (m + 1) => p i (v i)
      simp_rw [hbody]
      have hsplit := sum_consBits m (fun c (v' : Fin m → Bool) =>
        p 0 c * prodWeight (fun j : Fin m => p j.succ) v')
      rw [hsplit]
      simp_rw [← Finset.mul_sum]
      rw [← add_mul, sum_prodWeight_eq_prod_add (fun j : Fin m => p j.succ)]
      exact (Fin.prod_univ_succ fun i : Fin (m + 1) => p i false + p i true).symm

/-- **Partition of unity (`sum_prodWeight_eq_one`):** if `p i false + p i true = 1` for every
coordinate `i : Fin m`, then `∑_{v ∈ {0, 1}^m} prodWeight p v = 1`. -/
theorem sum_prodWeight_eq_one {m : Nat} (p : Fin m → Bool → ℚ)
    (hsum : ∀ i : Fin m, p i false + p i true = 1) :
    (∑ v : Fin m → Bool, prodWeight p v) = 1 := by
  rw [sum_prodWeight_eq_prod_add]
  simp [hsum]

/-- **Bernoulli's inequality over `ℚ` (`bernoulli_pow_ge`):** for every `m : Nat` and `0 ≤ ε ≤ 1`,
`1 - m * ε ≤ (1 - ε) ^ m`. -/
theorem bernoulli_pow_ge : ∀ (m : Nat) {ε : ℚ}, 0 ≤ ε → ε ≤ 1 →
    1 - (m : ℚ) * ε ≤ (1 - ε) ^ m
  | 0, _, _, _ => by simp
  | m + 1, ε, h0, h1 => by
      have ih := bernoulli_pow_ge m h0 h1
      have h1e : 0 ≤ 1 - ε := by linarith
      have hsq : 0 ≤ (m : ℚ) * ε ^ 2 := by positivity
      calc 1 - ((m + 1 : Nat) : ℚ) * ε
            = (1 - ε) * (1 - (m : ℚ) * ε) - (m : ℚ) * ε ^ 2 := by push_cast; ring
        _ ≤ (1 - ε) * (1 - (m : ℚ) * ε) := by linarith
        _ ≤ (1 - ε) * (1 - ε) ^ m := mul_le_mul_of_nonneg_left ih h1e
        _ = (1 - ε) ^ (m + 1) := by ring

/-- **True-vector mass concentration (`prodWeight_true_vec_ge`):** if every coordinate `i < m` places
weight at least `1 - ε` on `vStar i` (with `0 ≤ ε ≤ 1`), then
`1 - m * ε ≤ (1 - ε) ^ m ≤ prodWeight p vStar`. -/
theorem prodWeight_true_vec_ge {m : Nat} (p : Fin m → Bool → ℚ) (vStar : Fin m → Bool)
    {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hge : ∀ i : Fin m, 1 - ε ≤ p i (vStar i)) :
    1 - (m : ℚ) * ε ≤ (1 - ε) ^ m ∧ (1 - ε) ^ m ≤ prodWeight p vStar := by
  refine ⟨bernoulli_pow_ge m h0 h1, ?_⟩
  unfold prodWeight
  have h1e : 0 ≤ 1 - ε := by linarith
  have hconst : (1 - ε) ^ m = ∏ _i : Fin m, (1 - ε) := by simp
  rw [hconst]
  exact rat_prod_le_prod Finset.univ (fun _ => 1 - ε) (fun i => p i (vStar i))
    (fun _ _ => h1e) (fun i _ => hge i)

/-- **Off-target total mass bound (`sum_erase_prodWeight_le`):** under a coordinate-wise probability
distribution concentrating at least `1 - ε` on `vStar i`, the combined mass of all `2 ^ m - 1`
incorrect vectors `v ≠ vStar` equals `1 - prodWeight p vStar` and is at most `m * ε`. -/
theorem sum_erase_prodWeight_le {m : Nat} (p : Fin m → Bool → ℚ) (vStar : Fin m → Bool)
    {ε : ℚ} (hsum : ∀ i : Fin m, p i false + p i true = 1)
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hge : ∀ i : Fin m, 1 - ε ≤ p i (vStar i)) :
    (∑ v ∈ Finset.univ.erase vStar, prodWeight p v) = 1 - prodWeight p vStar ∧
    (∑ v ∈ Finset.univ.erase vStar, prodWeight p v) ≤ (m : ℚ) * ε := by
  have htot := sum_prodWeight_eq_one p hsum
  have hsplit : prodWeight p vStar + ∑ v ∈ Finset.univ.erase vStar, prodWeight p v = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ vStar), htot]
  have heq : (∑ v ∈ Finset.univ.erase vStar, prodWeight p v) = 1 - prodWeight p vStar := by
    linarith
  have hconc := prodWeight_true_vec_ge p vStar h0 h1 hge
  exact ⟨heq, by linarith [hconc.1, hconc.2]⟩

/-! ## Section 2: Weighted-Average Sign-Preservation Lemmas -/

/-- **Positive weighted-average lower bound (`weighted_avg_pos_of_margin`):** if a probability
distribution `w` on `{0, 1}^m` places at least `1 - δ` mass on `vStar`, `E vStar ≥ γ ≥ 0`, and
`E v ≥ -M` (with `M ≥ 0`) for every `v`, then `∑ v, E v * w v ≥ γ - (γ + M) * δ`. -/
theorem weighted_avg_pos_of_margin {m : Nat} (w E : (Fin m → Bool) → ℚ) (vStar : Fin m → Bool)
    {γ M δ : ℚ} (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : Fin m → Bool, w v = 1)
    (hw_star : 1 - δ ≤ w vStar) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hE_star : γ ≤ E vStar) (hE_lo : ∀ v, -M ≤ E v) :
    γ - (γ + M) * δ ≤ ∑ v : Fin m → Bool, E v * w v := by
  have hsplit :
      (∑ v : Fin m → Bool, E v * w v) =
        E vStar * w vStar + ∑ v ∈ Finset.univ.erase vStar, E v * w v :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ vStar)).symm
  have hstar_ge : γ * w vStar ≤ E vStar * w vStar :=
    mul_le_mul_of_nonneg_right hE_star (hw_nn vStar)
  have hoff_sum : (∑ v ∈ Finset.univ.erase vStar, w v) = 1 - w vStar := by
    have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ vStar)
    linarith
  have hoff_ge : -M * (1 - w vStar) ≤ ∑ v ∈ Finset.univ.erase vStar, E v * w v := by
    calc -M * (1 - w vStar)
          = -M * ∑ v ∈ Finset.univ.erase vStar, w v := by rw [hoff_sum]
      _ = ∑ v ∈ Finset.univ.erase vStar, (-M) * w v := by rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ Finset.univ.erase vStar, E v * w v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hE_lo v) (hw_nn v)
  have hcomb : (γ + M) * (1 - δ) ≤ (γ + M) * w vStar :=
    mul_le_mul_of_nonneg_left hw_star (by linarith)
  linarith

/-- **Negative weighted-average upper bound (`weighted_avg_neg_of_margin`):** dual to
`weighted_avg_pos_of_margin`; if `E vStar ≤ -γ` and `E v ≤ M` everywhere, then
`∑ v, E v * w v ≤ -γ + (γ + M) * δ`. -/
theorem weighted_avg_neg_of_margin {m : Nat} (w E : (Fin m → Bool) → ℚ) (vStar : Fin m → Bool)
    {γ M δ : ℚ} (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : Fin m → Bool, w v = 1)
    (hw_star : 1 - δ ≤ w vStar) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hE_star : E vStar ≤ -γ) (hE_hi : ∀ v, E v ≤ M) :
    (∑ v : Fin m → Bool, E v * w v) ≤ -γ + (γ + M) * δ := by
  have hpos := weighted_avg_pos_of_margin w (fun v => -E v) vStar hw_nn hw_sum hw_star hγ hM
    (by linarith) (fun v => by linarith [hE_hi v])
  have hneg : (∑ v : Fin m → Bool, (-E v) * w v) = -(∑ v : Fin m → Bool, E v * w v) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Deterministic `±1` positive margin: when `E vStar = 1`, `∀ v, |E v| ≤ 1`, and `δ < 1 / 4`,
the weighted average exceeds `+1 / 2`. -/
theorem weighted_avg_det_pos_half {m : Nat} (w E : (Fin m → Bool) → ℚ) (vStar : Fin m → Bool)
    {δ : ℚ} (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : Fin m → Bool, w v = 1)
    (hw_star : 1 - δ ≤ w vStar) (hδ : δ < 1 / 4)
    (hE_star : E vStar = 1) (hE_bd : ∀ v, |E v| ≤ 1) :
    1 / 2 < ∑ v : Fin m → Bool, E v * w v := by
  have hge := weighted_avg_pos_of_margin w E vStar hw_nn hw_sum hw_star
    (γ := 1) (M := 1) (by norm_num) (by norm_num) (by linarith)
    (fun v => (abs_le.mp (hE_bd v)).1)
  linarith

/-- Deterministic `±1` negative margin: when `E vStar = -1`, `∀ v, |E v| ≤ 1`, and `δ < 1 / 4`,
the weighted average is strictly less than `-1 / 2`. -/
theorem weighted_avg_det_neg_half {m : Nat} (w E : (Fin m → Bool) → ℚ) (vStar : Fin m → Bool)
    {δ : ℚ} (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : Fin m → Bool, w v = 1)
    (hw_star : 1 - δ ≤ w vStar) (hδ : δ < 1 / 4)
    (hE_star : E vStar = -1) (hE_bd : ∀ v, |E v| ≤ 1) :
    (∑ v : Fin m → Bool, E v * w v) < -(1 / 2) := by
  have hle := weighted_avg_neg_of_margin w E vStar hw_nn hw_sum hw_star
    (γ := 1) (M := 1) (by norm_num) (by norm_num) (by linarith)
    (fun v => (abs_le.mp (hE_bd v)).2)
  linarith

/-! ## Section 3: Simultaneous Common-Denominator Clearing Identities -/

/-- Common positive integer denominator `D(y) = ∏_{i < m} B_{d, t}(y_i)` shared across all `2 ^ m`
terms of the Fortnow–Reingold rational truth-table sum. -/
noncomputable def fr96CommonDen (d t : Nat) {m : Nat} (y : Fin m → ℤ) : ℤ :=
  ∏ i : Fin m, (newmanDenPoly d t).eval (y i)

/-- Factor-of-`2` common denominator `D_2(y) = ∏_{i < m} (2 * B_{d, t}(y_i)) = 2 ^ m * D(y)` for
the explicit `(B ± A) / (2 B)` form of the `{0, 1}` indicators. -/
noncomputable def fr96CommonDenTwo (d t : Nat) {m : Nat} (y : Fin m → ℤ) : ℤ :=
  ∏ i : Fin m, (2 * (newmanDenPoly d t).eval (y i))

/-- Fortnow–Reingold rational truth-table average
`F(y, E) = ∑_{v ∈ {0, 1}^m} E(v) · ∏_{i < m} I_{v_i}(y_i) ∈ ℚ`. -/
noncomputable def fr96RationalEval (d t : Nat) {m : Nat} (y : Fin m → ℤ)
    (E : (Fin m → Bool) → ℤ) : ℚ :=
  ∑ v : Fin m → Bool, (E v : ℚ) * prodWeight (fun i b => newmanInd d t b (y i)) v

/-- Denominator-cleared integer gap value
`G(y, E) = ∑_{v ∈ {0, 1}^m} E(v) · ∏_{i < m} Q_{d, t}(if v i then y_i else -y_i) ∈ ℤ`. -/
noncomputable def fr96ClearedGapVal (d t : Nat) {m : Nat} (y : Fin m → ℤ)
    (E : (Fin m → Bool) → ℤ) : ℤ :=
  ∑ v : Fin m → Bool,
    E v * ∏ i : Fin m, (newmanSqPoly d t).eval (if v i then y i else -y i)

/-- Equivalent `(B ± A)` denominator-cleared integer gap value
`G_2(y, E) = ∑_{v ∈ {0, 1}^m} E(v) · ∏_{i < m} (B(y_i) + (-1)^{1 - v_i} A(y_i)) ∈ ℤ`. -/
noncomputable def fr96ClearedGapValTwo (d t : Nat) {m : Nat} (y : Fin m → ℤ)
    (E : (Fin m → Bool) → ℤ) : ℤ :=
  ∑ v : Fin m → Bool,
    E v * ∏ i : Fin m,
      ((newmanDenPoly d t).eval (y i) +
        (if v i then (1 : ℤ) else -1) * (newmanNumPoly d t).eval (y i))

/-- Positivity of the common denominator `fr96CommonDen d t y` whenever every query value is
nonzero and strictly bounded by `2 ^ d`. -/
theorem fr96CommonDen_pos (d t : Nat) {m : Nat} (y : Fin m → ℤ)
    (hy : ∀ i : Fin m, y i ≠ 0 ∧ |y i| < (2 : ℤ) ^ d) :
    0 < fr96CommonDen d t y := by
  unfold fr96CommonDen
  exact Finset.prod_pos fun i _ => newmanDenPoly_pos d t (hy i).1 (hy i).2

/-- `fr96CommonDenTwo d t y = 2 ^ m * fr96CommonDen d t y`. -/
theorem fr96CommonDenTwo_eq (d t : Nat) {m : Nat} (y : Fin m → ℤ) :
    fr96CommonDenTwo d t y = (2 : ℤ) ^ m * fr96CommonDen d t y := by
  unfold fr96CommonDenTwo fr96CommonDen
  rw [Finset.prod_mul_distrib]
  simp

/-- `fr96ClearedGapValTwo d t y E = 2 ^ m * fr96ClearedGapVal d t y E`: the `(B ± A)` form and the
`Q(±y)` form differ by the strictly positive constant factor `2 ^ m`. -/
theorem fr96ClearedGapValTwo_eq (d t : Nat) {m : Nat} (y : Fin m → ℤ) (E : (Fin m → Bool) → ℤ) :
    fr96ClearedGapValTwo d t y E = (2 : ℤ) ^ m * fr96ClearedGapVal d t y E := by
  unfold fr96ClearedGapValTwo fr96ClearedGapVal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hfac : ∀ i : Fin m,
      (newmanDenPoly d t).eval (y i) +
        (if v i then (1 : ℤ) else -1) * (newmanNumPoly d t).eval (y i) =
      2 * (newmanSqPoly d t).eval (if v i then y i else -y i) := by
    intro i
    cases v i
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      simpa [sub_eq_add_neg] using newmanDen_sub_num d t (y i)
    · simp only [↓reduceIte, one_mul]
      exact newmanDen_add_num d t (y i)
  simp_rw [hfac, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Simultaneous denominator-clearing identity (`fr96_denominator_clearing_identity`):**
whenever `B(y_i) ≠ 0` for all `i < m`, multiplying `fr96RationalEval` by `fr96CommonDen` yields
the exact integer `fr96ClearedGapVal` (no denominators remain across all `2 ^ m` terms). -/
theorem fr96_denominator_clearing_identity (d t : Nat) {m : Nat} (y : Fin m → ℤ)
    (E : (Fin m → Bool) → ℤ) (hB : ∀ i : Fin m, (newmanDenPoly d t).eval (y i) ≠ 0) :
    ((fr96ClearedGapVal d t y E : ℤ) : ℚ) =
      ((fr96CommonDen d t y : ℤ) : ℚ) * fr96RationalEval d t y E := by
  unfold fr96ClearedGapVal fr96CommonDen fr96RationalEval prodWeight
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  have hprod :
      (∏ i : Fin m, newmanInd d t (v i) (y i)) =
        (∏ i : Fin m, (((newmanSqPoly d t).eval (if v i then y i else -y i) : ℤ) : ℚ)) /
        (∏ i : Fin m, (((newmanDenPoly d t).eval (y i) : ℤ) : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => newmanInd_eq_sq_div_den (v i) (hB i)
  have hden_ne : (∏ i : Fin m, (((newmanDenPoly d t).eval (y i) : ℤ) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Int.cast_ne_zero.mpr (hB i)
  rw [hprod]
  field_simp [hden_ne]

/-- Equivalent `(B ± A) / (2 B)` denominator-clearing identity. -/
theorem fr96_denominator_clearing_identity_two (d t : Nat) {m : Nat} (y : Fin m → ℤ)
    (E : (Fin m → Bool) → ℤ) (hB : ∀ i : Fin m, (newmanDenPoly d t).eval (y i) ≠ 0) :
    ((fr96ClearedGapValTwo d t y E : ℤ) : ℚ) =
      ((fr96CommonDenTwo d t y : ℤ) : ℚ) * fr96RationalEval d t y E := by
  rw [fr96ClearedGapValTwo_eq, fr96CommonDenTwo_eq]
  push_cast
  rw [fr96_denominator_clearing_identity d t y E hB]
  ring

/-- Exact sign equivalence between the cleared integer `fr96ClearedGapVal` and the rational average
`fr96RationalEval` whenever every query value is nonzero and bounded by `2 ^ d`. -/
theorem fr96_cleared_sign_iff (d t : Nat) {m : Nat} (y : Fin m → ℤ) (E : (Fin m → Bool) → ℤ)
    (hy : ∀ i : Fin m, y i ≠ 0 ∧ |y i| < (2 : ℤ) ^ d) :
    (0 < fr96ClearedGapVal d t y E ↔ 0 < fr96RationalEval d t y E) ∧
    (fr96ClearedGapVal d t y E < 0 ↔ fr96RationalEval d t y E < 0) := by
  have hDpos : 0 < fr96CommonDen d t y := fr96CommonDen_pos d t y hy
  have hBne : ∀ i : Fin m, (newmanDenPoly d t).eval (y i) ≠ 0 :=
    fun i => ne_of_gt (newmanDenPoly_pos d t (hy i).1 (hy i).2)
  have hid := fr96_denominator_clearing_identity d t y E hBne
  have hDq : (0 : ℚ) < ((fr96CommonDen d t y : ℤ) : ℚ) := Int.cast_pos.mpr hDpos
  constructor
  · constructor
    · intro hpos
      have hq : (0 : ℚ) < ((fr96ClearedGapVal d t y E : ℤ) : ℚ) := Int.cast_pos.mpr hpos
      rw [hid] at hq
      exact pos_of_mul_pos_right hq (le_of_lt hDq)
    · intro hq
      have hmul : (0 : ℚ) < ((fr96ClearedGapVal d t y E : ℤ) : ℚ) := by
        rw [hid]; exact mul_pos hDq hq
      exact Int.cast_pos.mp hmul
  · constructor
    · intro hneg
      have hq : ((fr96ClearedGapVal d t y E : ℤ) : ℚ) < 0 := Int.cast_lt_zero.mpr hneg
      rw [hid] at hq
      nlinarith
    · intro hq
      have hmul : ((fr96ClearedGapVal d t y E : ℤ) : ℚ) < 0 := by
        rw [hid]; exact mul_neg_of_pos_of_neg hDq hq
      exact Int.cast_lt_zero.mp hmul

/-- Pure-integer partition of unity: summing the cleared vector-indicator numerators over all
`v ∈ {0, 1}^m` equals the common denominator `fr96CommonDen d t y`. -/
theorem sum_prod_newmanSq_eq_commonDen (d t : Nat) {m : Nat} (y : Fin m → ℤ)
    (hy : ∀ i : Fin m, y i ≠ 0 ∧ |y i| < (2 : ℤ) ^ d) :
    (∑ v : Fin m → Bool, ∏ i : Fin m, (newmanSqPoly d t).eval (if v i then y i else -y i)) =
      fr96CommonDen d t y := by
  have hBne : ∀ i : Fin m, (newmanDenPoly d t).eval (y i) ≠ 0 :=
    fun i => ne_of_gt (newmanDenPoly_pos d t (hy i).1 (hy i).2)
  have hid := fr96_denominator_clearing_identity d t y (fun _ => 1) hBne
  have hsum1 : fr96RationalEval d t y (fun _ => 1) = 1 := by
    unfold fr96RationalEval
    simp only [Int.cast_one, one_mul]
    exact sum_prodWeight_eq_one _ fun i => newmanInd0_add_newmanInd1 d t (y i)
  rw [hsum1, mul_one] at hid
  have hint : fr96ClearedGapVal d t y (fun _ => 1) = fr96CommonDen d t y :=
    Int.cast_injective (α := ℚ) hid
  simpa [fr96ClearedGapVal] using hint

/-! ## Section 4: Master `GapFunc` Truth-Table Compilers -/

/-- Newman amplification exponent `t = Nat.log 2 (m + 1) + 2` for deterministic and bounded-margin
`m`-query truth-table reductions: guarantees `4 * m < 9 ^ t + 1`. -/
def fr96DetAmp (m : Nat) : Nat :=
  Nat.log 2 (m + 1) + 2

/-- Proof that `4 * m < 9 ^ (fr96DetAmp m) + 1` for every `m : Nat` (giving `m / (9 ^ t + 1) < 1 / 4`). -/
theorem fr96DetAmp_bound (m : Nat) : 4 * m < 9 ^ (fr96DetAmp m) + 1 := by
  unfold fr96DetAmp
  have hlog : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (m + 1)
  have h4 : 4 * (m + 1) < 2 ^ (Nat.log 2 (m + 1) + 3) := by
    have hpow : 2 ^ (Nat.log 2 (m + 1) + 3) = 4 * 2 ^ (Nat.log 2 (m + 1) + 1) := by ring
    omega
  have hexp : Nat.log 2 (m + 1) + 3 ≤ 3 * (Nat.log 2 (m + 1) + 2) := by omega
  have h2le : 2 ^ (Nat.log 2 (m + 1) + 3) ≤ 2 ^ (3 * (Nat.log 2 (m + 1) + 2)) :=
    Nat.pow_le_pow_right (by decide) hexp
  have h8le : 2 ^ (3 * (Nat.log 2 (m + 1) + 2)) ≤ 9 ^ (Nat.log 2 (m + 1) + 2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 9) _
  omega

/-- Newman amplification exponent `t = (bE + 2) + Nat.log 2 (m + 1) + 2` for full `PP^{PP}_{tt}`
truth-table reductions with a `bE`-bit `GapFunc` post-processor. -/
def fr96GapAmp (m bE : Nat) : Nat :=
  (bE + 2) + Nat.log 2 (m + 1) + 2

/-- Proof that `(2 ^ (bE + 2) + 1) * m < 9 ^ (fr96GapAmp m bE) + 1` for all `m, bE : Nat`. -/
theorem fr96GapAmp_bound (m bE : Nat) :
    (2 ^ (bE + 2) + 1) * m < 9 ^ (fr96GapAmp m bE) + 1 := by
  unfold fr96GapAmp
  have hlog : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (m + 1)
  have h2pos : 1 ≤ 2 ^ (bE + 2) := Nat.one_le_pow _ _ (by decide)
  have h1 : (2 ^ (bE + 2) + 1) * m ≤ 2 * 2 ^ (bE + 2) * m := by
    have hmul : 2 ^ (bE + 2) + 1 ≤ 2 * 2 ^ (bE + 2) := by omega
    exact Nat.mul_le_mul_right m hmul
  have h2 : 2 * 2 ^ (bE + 2) * m < 2 * 2 ^ (bE + 2) * 2 ^ (Nat.log 2 (m + 1) + 1) := by
    have hpos : 0 < 2 * 2 ^ (bE + 2) := by positivity
    exact Nat.mul_lt_mul_of_pos_left (by omega : m < 2 ^ (Nat.log 2 (m + 1) + 1)) hpos
  have hpow : 2 * 2 ^ (bE + 2) * 2 ^ (Nat.log 2 (m + 1) + 1) =
      2 ^ ((bE + 2) + Nat.log 2 (m + 1) + 2) := by
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  have h9 : 2 ^ ((bE + 2) + Nat.log 2 (m + 1) + 2) ≤ 9 ^ ((bE + 2) + Nat.log 2 (m + 1) + 2) :=
    Nat.pow_le_pow_left (by decide : 2 ≤ 9) _
  omega

/-- Raw deterministic Fortnow–Reingold compiler: builds the denominator-cleared `GapFunc`
`∑_{v ∈ {0, 1}^m} (2 E(x, v) - 1) · ∏_{i < m} Q_{d, t}(if v i then g_i(x) else -g_i(x))`
for explicit parameters `(b, d, t)`. -/
def fr96CompileDetRaw {α : Type} {m : Nat} (b d t : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (E : α → (Fin m → Bool) → Bool) : GapFunc α :=
  GapFunc.boolVecSum m (2 * m * t * d * (max b d + 1))
    (fun v => (GapFunc.ofBoolSign fun x => E x v).mul (GapFunc.newmanVecIndNum d t gs v))
    (fun v => by
      rw [GapFunc.bits_mul, GapFunc.bits_ofBoolSign, zero_add]
      exact GapFunc.bits_newmanVecIndNum_le b d t gs hb v)

/-- Exact evaluation formula for `fr96CompileDetRaw`. -/
theorem eval_fr96CompileDetRaw {α : Type} {m : Nat} (b d t : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (E : α → (Fin m → Bool) → Bool) (x : α) :
    (fr96CompileDetRaw b d t gs hb E).eval x =
      fr96ClearedGapVal d t (fun i => (gs i).eval x) (fun v => if E x v then 1 else -1) := by
  unfold fr96CompileDetRaw fr96ClearedGapVal
  rw [GapFunc.eval_boolVecSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-- Exact bit-length of `fr96CompileDetRaw`. -/
theorem bits_fr96CompileDetRaw {α : Type} {m : Nat} (b d t : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (E : α → (Fin m → Bool) → Bool) :
    (fr96CompileDetRaw b d t gs hb E).bits = m + 2 * m * t * d * (max b d + 1) := rfl

/-- Raw `GapFunc`-evaluator Fortnow–Reingold compiler: builds
`∑_{v ∈ {0, 1}^m} E_gap(v)(x) · ∏_{i < m} Q_{d, t}(if v i then g_i(x) else -g_i(x))`
for explicit parameters `(b, bE, d, t)`. -/
def fr96CompileGapRaw {α : Type} {m : Nat} (b bE d t : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) : GapFunc α :=
  GapFunc.boolVecSum m (bE + 2 * m * t * d * (max b d + 1))
    (fun v => (Egap v).mul (GapFunc.newmanVecIndNum d t gs v))
    (fun v => by
      rw [GapFunc.bits_mul]
      exact Nat.add_le_add (hbE v) (GapFunc.bits_newmanVecIndNum_le b d t gs hb v))

/-- Exact evaluation formula for `fr96CompileGapRaw`. -/
theorem eval_fr96CompileGapRaw {α : Type} {m : Nat} (b bE d t : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) (x : α) :
    (fr96CompileGapRaw b bE d t gs hb Egap hbE).eval x =
      fr96ClearedGapVal d t (fun i => (gs i).eval x) (fun v => (Egap v).eval x) := by
  unfold fr96CompileGapRaw fr96ClearedGapVal
  rw [GapFunc.eval_boolVecSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-- Exact bit-length of `fr96CompileGapRaw`. -/
theorem bits_fr96CompileGapRaw {α : Type} {m : Nat} (b bE d t : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) :
    (fr96CompileGapRaw b bE d t gs hb Egap hbE).bits =
      m + (bE + 2 * m * t * d * (max b d + 1)) := rfl

/-- **Deterministic `P^{PP}_{tt}` compiler (`fr96CompileDet`):** automatically odd-pads all `m`
`PP` queries (`d = b + 2`) and sets `t = fr96DetAmp m = Nat.log 2 (m + 1) + 2`. -/
def fr96CompileDet {α : Type} {m : Nat} (b : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (E : α → (Fin m → Bool) → Bool) : GapFunc α :=
  fr96CompileDetRaw (b + 2) (b + 2) (fr96DetAmp m)
    (fun i => (gs i).padOdd)
    (fun i => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (hb i) 2)
    E

/-- Exact bit-length of `fr96CompileDet`. -/
theorem bits_fr96CompileDet {α : Type} {m : Nat} (b : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (E : α → (Fin m → Bool) → Bool) :
    (fr96CompileDet b gs hb E).bits =
      m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) := by
  unfold fr96CompileDet fr96DetAmp
  rw [bits_fr96CompileDetRaw]
  simp only [max_self]

/-- **Core Fortnow–Reingold (1996) Deterministic Truth-Table Compilation Theorem
(`fr96CompileDet_spec`):** for any `m` `PP` queries `gs` of bit-length at most `b` and any
truth-table evaluator `E : α → (Fin m → Bool) → Bool`, the compiled `GapFunc` `G := fr96CompileDet`
is nonzero everywhere, satisfies `0 < G.eval x ↔ E x (fun i => decide (0 < (gs i).eval x)) = true`,
and achieves rational margin `> 1 / 2` (resp. `< -1 / 2`) after dividing by the common positive
denominator `fr96CommonDen`. -/
theorem fr96CompileDet_spec {α : Type} {m : Nat} (b : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (E : α → (Fin m → Bool) → Bool) (x : α) :
    let G := fr96CompileDet b gs hb E
    let y : Fin m → ℤ := fun i => (gs i).padOdd.eval x
    let vStar : Fin m → Bool := fun i => decide (0 < (gs i).eval x)
    let F := fr96RationalEval (b + 2) (fr96DetAmp m) y (fun v => if E x v then 1 else -1)
    G.eval x ≠ 0 ∧
    (0 < G.eval x ↔ E x vStar = true) ∧
    (E x vStar = true → 1 / 2 < F) ∧
    (E x vStar = false → F < -(1 / 2)) := by
  intro G y vStar F
  have hy : ∀ i : Fin m, y i ≠ 0 ∧ |y i| < (2 : ℤ) ^ (b + 2) := fun i => by
    refine ⟨(gs i).padOdd_eval_ne_zero x, ?_⟩
    calc |(gs i).padOdd.eval x|
          < (2 : ℤ) ^ ((gs i).bits + 2) := (gs i).padOdd_abs_eval_lt x
      _ ≤ (2 : ℤ) ^ (b + 2) := by
          have hle : (gs i).bits + 2 ≤ b + 2 := Nat.add_le_add_right (hb i) 2
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have hvStar_eq : ∀ i : Fin m, posBit (y i) = vStar i := fun i => by
    dsimp only [y, vStar, posBit]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact (gs i).padOdd_pos_iff x)
  let t := fr96DetAmp m
  let p : Fin m → Bool → ℚ := fun i c => newmanInd (b + 2) t c (y i)
  let w : (Fin m → Bool) → ℚ := prodWeight p
  let Erat : (Fin m → Bool) → ℚ := fun v => ((if E x v then (1 : ℤ) else -1 : ℤ) : ℚ)
  let ε : ℚ := 1 / ((9 : ℚ) ^ t + 1)
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h9 : (1 : ℚ) ≤ (9 : ℚ) ^ t + 1 := by
      have : (0 : ℚ) ≤ (9 : ℚ) ^ t := by positivity
      linarith
    exact div_le_one_of_le₀ h9 (by linarith)
  have hw_nn : ∀ v, 0 ≤ w v := fun v =>
    prodWeight_nonneg p (fun i c => newmanInd_nonneg (b + 2) t c (hy i).1 (hy i).2) v
  have hw_sum : ∑ v : Fin m → Bool, w v = 1 :=
    sum_prodWeight_eq_one p fun i => newmanInd0_add_newmanInd1 (b + 2) t (y i)
  have hp_star : ∀ i : Fin m, 1 - ε ≤ p i (vStar i) := fun i => by
    rw [← hvStar_eq i]
    exact newmanInd_posBit_ge (b + 2) t (hy i).1 (hy i).2
  have hw_star : 1 - (m : ℚ) * ε ≤ w vStar :=
    le_trans (prodWeight_true_vec_ge p vStar hε0 hε1 hp_star).1
      (prodWeight_true_vec_ge p vStar hε0 hε1 hp_star).2
  have hδ : (m : ℚ) * ε < 1 / 4 := by
    have hamp : 4 * m < 9 ^ t + 1 := fr96DetAmp_bound m
    have hamp_q : 4 * (m : ℚ) < (9 : ℚ) ^ t + 1 := by exact_mod_cast hamp
    have hden_pos : (0 : ℚ) < (9 : ℚ) ^ t + 1 := by positivity
    dsimp only [ε]
    rw [mul_one_div, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 4)]
    linarith
  have hE_bd : ∀ v, |Erat v| ≤ 1 := fun v => by
    dsimp only [Erat]
    cases E x v <;> norm_num
  have hF_eq : F = ∑ v : Fin m → Bool, Erat v * w v := rfl
  have hG_eq : G.eval x = fr96ClearedGapVal (b + 2) t y (fun v => if E x v then 1 else -1) :=
    eval_fr96CompileDetRaw (b + 2) (b + 2) t (fun i => (gs i).padOdd) _ E x
  have hsign := fr96_cleared_sign_iff (b + 2) t y (fun v => if E x v then 1 else -1) hy
  have htrue : E x vStar = true → 1 / 2 < F := by
    intro hEv
    rw [hF_eq]
    have hEs : Erat vStar = 1 := by dsimp only [Erat]; simp [hEv]
    exact weighted_avg_det_pos_half w Erat vStar hw_nn hw_sum hw_star hδ hEs hE_bd
  have hfalse : E x vStar = false → F < -(1 / 2) := by
    intro hEv
    rw [hF_eq]
    have hEs : Erat vStar = -1 := by dsimp only [Erat]; simp [hEv]
    exact weighted_avg_det_neg_half w Erat vStar hw_nn hw_sum hw_star hδ hEs hE_bd
  refine ⟨?_, ?_, htrue, hfalse⟩
  · cases hEv : E x vStar
    · have hFneg : F < 0 := by linarith [hfalse hEv]
      have hGneg : G.eval x < 0 := by rw [hG_eq]; exact hsign.2.mpr hFneg
      exact ne_of_lt hGneg
    · have hFpos : 0 < F := by linarith [htrue hEv]
      have hGpos : 0 < G.eval x := by rw [hG_eq]; exact hsign.1.mpr hFpos
      exact ne_of_gt hGpos
  · constructor
    · intro hGpos
      cases hEv : E x vStar
      · have hFneg : F < 0 := by linarith [hfalse hEv]
        have hGneg : G.eval x < 0 := by rw [hG_eq]; exact hsign.2.mpr hFneg
        linarith
      · rfl
    · intro hEv
      have hFpos : 0 < F := by linarith [htrue hEv]
      rw [hG_eq]
      exact hsign.1.mpr hFpos

/-- **Bounded-margin `BPP^{PP}_{tt}` compiler (`fr96CompileMarginGap`):** compiles an `m`-query
truth-table reduction whose post-processor `Egap` is a `bE`-bit `GapFunc` with half-scale margin
`2 ^ bE ≤ 2 * |Egap v*|` using only `t = fr96DetAmp m = O(log m)` (independent of `bE`). -/
def fr96CompileMarginGap {α : Type} {m : Nat} (b bE : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) : GapFunc α :=
  fr96CompileGapRaw (b + 2) bE (b + 2) (fr96DetAmp m)
    (fun i => (gs i).padOdd)
    (fun i => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (hb i) 2)
    Egap hbE

/-- Exact bit-length of `fr96CompileMarginGap`. -/
theorem bits_fr96CompileMarginGap {α : Type} {m : Nat} (b bE : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) :
    (fr96CompileMarginGap b bE gs hb Egap hbE).bits =
      m + (bE + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3)) := by
  unfold fr96CompileMarginGap fr96DetAmp
  rw [bits_fr96CompileGapRaw]
  simp only [max_self]

/-- **Bounded-margin `BPP^{PP}_{tt}` compilation correctness (`fr96CompileMarginGap_spec`):**
whenever `2 ^ bE ≤ 2 * |(Egap v*).eval x|` (equivalently error at most `1 / 4` on `v*`), the
compiled `GapFunc` preserves strict positivity with `t = Nat.log 2 (m + 1) + 2` (independent of
`bE`). -/
theorem fr96CompileMarginGap_spec {α : Type} {m : Nat} (b bE : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) (x : α)
    (hmargin : (2 : ℤ) ^ bE ≤ 2 * |(Egap (fun i => decide (0 < (gs i).eval x))).eval x|) :
    let G := fr96CompileMarginGap b bE gs hb Egap hbE
    let vStar : Fin m → Bool := fun i => decide (0 < (gs i).eval x)
    G.eval x ≠ 0 ∧ (0 < G.eval x ↔ 0 < (Egap vStar).eval x) := by
  intro G vStar
  let y : Fin m → ℤ := fun i => (gs i).padOdd.eval x
  let t := fr96DetAmp m
  have hy : ∀ i : Fin m, y i ≠ 0 ∧ |y i| < (2 : ℤ) ^ (b + 2) := fun i => by
    refine ⟨(gs i).padOdd_eval_ne_zero x, ?_⟩
    calc |(gs i).padOdd.eval x|
          < (2 : ℤ) ^ ((gs i).bits + 2) := (gs i).padOdd_abs_eval_lt x
      _ ≤ (2 : ℤ) ^ (b + 2) := by
          have hle : (gs i).bits + 2 ≤ b + 2 := Nat.add_le_add_right (hb i) 2
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have hvStar_eq : ∀ i : Fin m, posBit (y i) = vStar i := fun i => by
    dsimp only [y, vStar, posBit]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact (gs i).padOdd_pos_iff x)
  let p : Fin m → Bool → ℚ := fun i c => newmanInd (b + 2) t c (y i)
  let w : (Fin m → Bool) → ℚ := prodWeight p
  let Erat : (Fin m → Bool) → ℚ := fun v => ((Egap v).eval x : ℚ)
  let M : ℚ := (2 : ℚ) ^ bE
  let γ : ℚ := M / 2
  let ε : ℚ := 1 / ((9 : ℚ) ^ t + 1)
  have hMpos : 0 < M := by positivity
  have hγpos : 0 < γ := by dsimp only [γ]; linarith
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h9 : (1 : ℚ) ≤ (9 : ℚ) ^ t + 1 := by
      have : (0 : ℚ) ≤ (9 : ℚ) ^ t := by positivity
      linarith
    exact div_le_one_of_le₀ h9 (by linarith)
  have hw_nn : ∀ v, 0 ≤ w v := fun v =>
    prodWeight_nonneg p (fun i c => newmanInd_nonneg (b + 2) t c (hy i).1 (hy i).2) v
  have hw_sum : ∑ v : Fin m → Bool, w v = 1 :=
    sum_prodWeight_eq_one p fun i => newmanInd0_add_newmanInd1 (b + 2) t (y i)
  have hp_star : ∀ i : Fin m, 1 - ε ≤ p i (vStar i) := fun i => by
    rw [← hvStar_eq i]
    exact newmanInd_posBit_ge (b + 2) t (hy i).1 (hy i).2
  have hw_star : 1 - (m : ℚ) * ε ≤ w vStar :=
    le_trans (prodWeight_true_vec_ge p vStar hε0 hε1 hp_star).1
      (prodWeight_true_vec_ge p vStar hε0 hε1 hp_star).2
  have hδ : (m : ℚ) * ε < 1 / 4 := by
    have hamp : 4 * m < 9 ^ t + 1 := fr96DetAmp_bound m
    have hamp_q : 4 * (m : ℚ) < (9 : ℚ) ^ t + 1 := by exact_mod_cast hamp
    have hden_pos : (0 : ℚ) < (9 : ℚ) ^ t + 1 := by positivity
    dsimp only [ε]
    rw [mul_one_div, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 4)]
    linarith
  have hE_bd : ∀ v, |Erat v| ≤ M := fun v => by
    have hz : |(Egap v).eval x| ≤ (2 : ℤ) ^ bE := by
      refine le_trans ((Egap v).abs_eval_le x) ?_
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (hbE v)
    have hq := (Int.cast_le (R := ℚ)).mpr hz
    simpa [Erat, M] using hq
  have hG_eq : G.eval x = fr96ClearedGapVal (b + 2) t y (fun v => (Egap v).eval x) :=
    eval_fr96CompileGapRaw (b + 2) bE (b + 2) t (fun i => (gs i).padOdd) _ Egap hbE x
  have hsign := fr96_cleared_sign_iff (b + 2) t y (fun v => (Egap v).eval x) hy
  have hne_star : (Egap vStar).eval x ≠ 0 := by
    intro hz
    rw [hz, abs_zero, mul_zero] at hmargin
    have h2 : (0 : ℤ) < (2 : ℤ) ^ bE := by positivity
    linarith
  have hmargin_q : γ ≤ |Erat vStar| := by
    have hq : M ≤ 2 * |Erat vStar| := by
      have h := (Int.cast_le (R := ℚ)).mpr hmargin
      simpa [Erat, M] using h
    dsimp only [γ]
    linarith
  have hgap_margin : (γ + M) * ((m : ℚ) * ε) < γ := by
    have h1 : γ + M = 3 * γ := by dsimp only [γ]; ring
    rw [h1]
    nlinarith
  rcases lt_or_gt_of_ne hne_star with hneg | hpos
  · have hEs : Erat vStar ≤ -γ := by
      have hq : Erat vStar < 0 := Int.cast_lt_zero.mpr hneg
      rw [abs_of_neg hq] at hmargin_q
      linarith
    have hFneg : fr96RationalEval (b + 2) t y (fun v => (Egap v).eval x) < 0 := by
      have hle := weighted_avg_neg_of_margin w Erat vStar hw_nn hw_sum hw_star
        (le_of_lt hγpos) (le_of_lt hMpos) hEs (fun v => (abs_le.mp (hE_bd v)).2)
      change (∑ v : Fin m → Bool, Erat v * w v) < 0
      linarith
    have hGneg : G.eval x < 0 := by rw [hG_eq]; exact hsign.2.mpr hFneg
    refine ⟨ne_of_lt hGneg, ?_⟩
    constructor <;> intro h <;> linarith
  · have hEs : γ ≤ Erat vStar := by
      have hq : 0 < Erat vStar := Int.cast_pos.mpr hpos
      rw [abs_of_pos hq] at hmargin_q
      exact hmargin_q
    have hFpos : 0 < fr96RationalEval (b + 2) t y (fun v => (Egap v).eval x) := by
      have hge := weighted_avg_pos_of_margin w Erat vStar hw_nn hw_sum hw_star
        (le_of_lt hγpos) (le_of_lt hMpos) hEs (fun v => (abs_le.mp (hE_bd v)).1)
      change 0 < ∑ v : Fin m → Bool, Erat v * w v
      linarith
    have hGpos : 0 < G.eval x := by rw [hG_eq]; exact hsign.1.mpr hFpos
    exact ⟨ne_of_gt hGpos, ⟨fun _ => hpos, fun _ => hGpos⟩⟩

/-- **Full `PP^{PP}_{tt}` compiler (`fr96CompileGap`):** compiles an `m`-query non-adaptive
truth-table reduction with an arbitrary `bE`-bit `GapFunc` post-processor `Egap` (no error-margin
assumption needed!) by odd-padding both the queries (`d = b + 2`) and `Egap` (`bE + 2`), with
amplification `t = fr96GapAmp m bE = (bE + 2) + Nat.log 2 (m + 1) + 2`. -/
def fr96CompileGap {α : Type} {m : Nat} (b bE : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) : GapFunc α :=
  fr96CompileGapRaw (b + 2) (bE + 2) (b + 2) (fr96GapAmp m bE)
    (fun i => (gs i).padOdd)
    (fun i => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (hb i) 2)
    (fun v => (Egap v).padOdd)
    (fun v => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (hbE v) 2)

/-- Exact bit-length of `fr96CompileGap`. -/
theorem bits_fr96CompileGap {α : Type} {m : Nat} (b bE : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) :
    (fr96CompileGap b bE gs hb Egap hbE).bits =
      m + ((bE + 2) + 2 * m * ((bE + 2) + Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3)) := by
  unfold fr96CompileGap fr96GapAmp
  rw [bits_fr96CompileGapRaw]
  simp only [max_self]

/-- **Full `PP^{PP}_{tt}` compilation correctness (`fr96CompileGap_spec`):** for any `m` `PP`
queries `gs` of bit-length at most `b` and any `GapFunc`-valued post-processor `Egap` of
bit-length at most `bE`, `G := fr96CompileGap` is nonzero everywhere and satisfies
`0 < G.eval x ↔ 0 < (Egap (fun i => decide (0 < (gs i).eval x))).eval x`. -/
theorem fr96CompileGap_spec {α : Type} {m : Nat} (b bE : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) (x : α) :
    let G := fr96CompileGap b bE gs hb Egap hbE
    let vStar : Fin m → Bool := fun i => decide (0 < (gs i).eval x)
    G.eval x ≠ 0 ∧ (0 < G.eval x ↔ 0 < (Egap vStar).eval x) := by
  intro G vStar
  let y : Fin m → ℤ := fun i => (gs i).padOdd.eval x
  let t := fr96GapAmp m bE
  have hy : ∀ i : Fin m, y i ≠ 0 ∧ |y i| < (2 : ℤ) ^ (b + 2) := fun i => by
    refine ⟨(gs i).padOdd_eval_ne_zero x, ?_⟩
    calc |(gs i).padOdd.eval x|
          < (2 : ℤ) ^ ((gs i).bits + 2) := (gs i).padOdd_abs_eval_lt x
      _ ≤ (2 : ℤ) ^ (b + 2) := by
          have hle : (gs i).bits + 2 ≤ b + 2 := Nat.add_le_add_right (hb i) 2
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have hvStar_eq : ∀ i : Fin m, posBit (y i) = vStar i := fun i => by
    dsimp only [y, vStar, posBit]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact (gs i).padOdd_pos_iff x)
  let p : Fin m → Bool → ℚ := fun i c => newmanInd (b + 2) t c (y i)
  let w : (Fin m → Bool) → ℚ := prodWeight p
  let Eodd : (Fin m → Bool) → ℤ := fun v => (Egap v).padOdd.eval x
  let Erat : (Fin m → Bool) → ℚ := fun v => (Eodd v : ℚ)
  let M : ℚ := (2 : ℚ) ^ (bE + 2)
  let ε : ℚ := 1 / ((9 : ℚ) ^ t + 1)
  have hMpos : 0 ≤ M := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h9 : (1 : ℚ) ≤ (9 : ℚ) ^ t + 1 := by
      have : (0 : ℚ) ≤ (9 : ℚ) ^ t := by positivity
      linarith
    exact div_le_one_of_le₀ h9 (by linarith)
  have hw_nn : ∀ v, 0 ≤ w v := fun v =>
    prodWeight_nonneg p (fun i c => newmanInd_nonneg (b + 2) t c (hy i).1 (hy i).2) v
  have hw_sum : ∑ v : Fin m → Bool, w v = 1 :=
    sum_prodWeight_eq_one p fun i => newmanInd0_add_newmanInd1 (b + 2) t (y i)
  have hp_star : ∀ i : Fin m, 1 - ε ≤ p i (vStar i) := fun i => by
    rw [← hvStar_eq i]
    exact newmanInd_posBit_ge (b + 2) t (hy i).1 (hy i).2
  have hw_star : 1 - (m : ℚ) * ε ≤ w vStar :=
    le_trans (prodWeight_true_vec_ge p vStar hε0 hε1 hp_star).1
      (prodWeight_true_vec_ge p vStar hε0 hε1 hp_star).2
  have hE_bd : ∀ v, |Erat v| ≤ M := fun v => by
    have hz : |Eodd v| ≤ (2 : ℤ) ^ (bE + 2) := by
      refine le_trans (le_of_lt ((Egap v).padOdd_abs_eval_lt x)) ?_
      have hle : (Egap v).bits + 2 ≤ bE + 2 := Nat.add_le_add_right (hbE v) 2
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hq := (Int.cast_le (R := ℚ)).mpr hz
    simpa [Erat, M] using hq
  have hgap_lt : (1 + M) * ((m : ℚ) * ε) < 1 := by
    have hamp : (2 ^ (bE + 2) + 1) * m < 9 ^ t + 1 := fr96GapAmp_bound m bE
    have hamp_q : (M + 1) * (m : ℚ) < (9 : ℚ) ^ t + 1 := by
      dsimp only [M]
      exact_mod_cast hamp
    have hden_pos : (0 : ℚ) < (9 : ℚ) ^ t + 1 := by positivity
    dsimp only [ε]
    have hlhs : (1 + M) * ((m : ℚ) * (1 / ((9 : ℚ) ^ t + 1))) =
        ((M + 1) * (m : ℚ)) / ((9 : ℚ) ^ t + 1) := by ring
    rw [hlhs, div_lt_one hden_pos]
    exact hamp_q
  have hG_eq : G.eval x = fr96ClearedGapVal (b + 2) t y Eodd :=
    eval_fr96CompileGapRaw (b + 2) (bE + 2) (b + 2) t (fun i => (gs i).padOdd) _
      (fun v => (Egap v).padOdd) _ x
  have hsign := fr96_cleared_sign_iff (b + 2) t y Eodd hy
  have hne_odd : Eodd vStar ≠ 0 := (Egap vStar).padOdd_eval_ne_zero x
  have hpos_iff : 0 < Eodd vStar ↔ 0 < (Egap vStar).eval x := (Egap vStar).padOdd_pos_iff x
  rcases lt_or_gt_of_ne hne_odd with hneg | hpos
  · have hEs : Erat vStar ≤ -1 := by
      dsimp only [Erat]
      have hz : Eodd vStar ≤ -1 := by omega
      exact_mod_cast hz
    have hFneg : fr96RationalEval (b + 2) t y Eodd < 0 := by
      have hle := weighted_avg_neg_of_margin w Erat vStar hw_nn hw_sum hw_star
        (γ := 1) (by norm_num) hMpos hEs (fun v => (abs_le.mp (hE_bd v)).2)
      change (∑ v : Fin m → Bool, Erat v * w v) < 0
      linarith
    have hGneg : G.eval x < 0 := by rw [hG_eq]; exact hsign.2.mpr hFneg
    refine ⟨ne_of_lt hGneg, ?_⟩
    constructor
    · intro h; linarith
    · intro h; have := hpos_iff.mpr h; linarith
  · have hEs : 1 ≤ Erat vStar := by
      dsimp only [Erat]
      have hz : 1 ≤ Eodd vStar := by omega
      exact_mod_cast hz
    have hFpos : 0 < fr96RationalEval (b + 2) t y Eodd := by
      have hge := weighted_avg_pos_of_margin w Erat vStar hw_nn hw_sum hw_star
        (γ := 1) (by norm_num) hMpos hEs (fun v => (abs_le.mp (hE_bd v)).1)
      change 0 < ∑ v : Fin m → Bool, Erat v * w v
      linarith
    have hGpos : 0 < G.eval x := by rw [hG_eq]; exact hsign.1.mpr hFpos
    exact ⟨ne_of_gt hGpos, ⟨fun _ => hpos_iff.mp hpos, fun _ => hGpos⟩⟩

/-! ## Section 5: Explicit Polynomial Witness-Bit Envelopes -/

/-- Elementary logarithmic bound `Nat.log 2 (m + 1) ≤ m` for every `m : Nat`. -/
theorem nat_log2_succ_le (m : Nat) : Nat.log 2 (m + 1) ≤ m := by
  have h1 : Nat.log 2 (m + 1) < 2 ^ Nat.log 2 (m + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
  omega

/-- Clean closed-form polynomial bit-length envelope for `fr96CompileDet`:
`G.bits ≤ 4 * (m + 1) * (Nat.log 2 (m + 1) + 2) * (b + 3) ^ 2` and
`G.bits ≤ 4 * (m + 2) ^ 2 * (b + 3) ^ 2`. -/
theorem fr96CompileDet_bits_poly_bound {α : Type} {m : Nat} (b : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (E : α → (Fin m → Bool) → Bool) :
    (fr96CompileDet b gs hb E).bits ≤
      4 * (m + 1) * (Nat.log 2 (m + 1) + 2) * (b + 3) ^ 2 ∧
    (fr96CompileDet b gs hb E).bits ≤ 4 * (m + 2) ^ 2 * (b + 3) ^ 2 := by
  rw [bits_fr96CompileDet]
  have hlog : Nat.log 2 (m + 1) ≤ m := nat_log2_succ_le m
  let L := Nat.log 2 (m + 1) + 2
  have hL : 2 ≤ L := by dsimp only [L]; omega
  have hb3 : 1 ≤ (b + 3) ^ 2 := Nat.one_le_pow 2 (b + 3) (by omega)
  have hm_le : m ≤ 2 * (m + 1) * L * (b + 3) ^ 2 := by
    have h1 : m ≤ 2 * (m + 1) * L := by nlinarith
    have h2 := Nat.mul_le_mul_left (2 * (m + 1) * L) hb3
    omega
  have hprod_le : 2 * m * L * (b + 2) * (b + 3) ≤ 2 * (m + 1) * L * (b + 3) ^ 2 := by
    have h1 : 2 * m * L ≤ 2 * (m + 1) * L := by nlinarith
    have h2 : (b + 2) * (b + 3) ≤ (b + 3) ^ 2 := by nlinarith
    calc 2 * m * L * (b + 2) * (b + 3)
          = (2 * m * L) * ((b + 2) * (b + 3)) := by ring
      _ ≤ (2 * (m + 1) * L) * (b + 3) ^ 2 := Nat.mul_le_mul h1 h2
  have hfirst :
      m + 2 * m * L * (b + 2) * (b + 3) ≤ 4 * (m + 1) * L * (b + 3) ^ 2 := by
    linarith
  have hsecond :
      4 * (m + 1) * L * (b + 3) ^ 2 ≤ 4 * (m + 2) ^ 2 * (b + 3) ^ 2 := by
    have h1 : (m + 1) * L ≤ (m + 2) ^ 2 := by dsimp only [L]; nlinarith
    have h2 : 4 * ((m + 1) * L) ≤ 4 * (m + 2) ^ 2 := Nat.mul_le_mul_left 4 h1
    have h3 := Nat.mul_le_mul_right ((b + 3) ^ 2) h2
    linarith
  exact ⟨hfirst, le_trans hfirst hsecond⟩

/-- Clean closed-form polynomial bit-length envelope for `fr96CompileMarginGap` (`BPP^{PP}_{tt}`). -/
theorem fr96CompileMarginGap_bits_poly_bound {α : Type} {m : Nat} (b bE : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) :
    (fr96CompileMarginGap b bE gs hb Egap hbE).bits ≤
      bE + 4 * (m + 2) ^ 2 * (b + 3) ^ 2 := by
  rw [bits_fr96CompileMarginGap]
  have hdet := (fr96CompileDet_bits_poly_bound b gs hb (fun _ _ => false)).2
  rw [bits_fr96CompileDet] at hdet
  omega

/-- Clean closed-form polynomial bit-length envelope for `fr96CompileGap` (`PP^{PP}_{tt}`). -/
theorem fr96CompileGap_bits_poly_bound {α : Type} {m : Nat} (b bE : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b)
    (Egap : (Fin m → Bool) → GapFunc α) (hbE : ∀ v, (Egap v).bits ≤ bE) :
    (fr96CompileGap b bE gs hb Egap hbE).bits ≤
      4 * (m + 2) ^ 2 * (bE + 4) * (b + 3) ^ 2 := by
  rw [bits_fr96CompileGap]
  have hlog : Nat.log 2 (m + 1) ≤ m := nat_log2_succ_le m
  have hamp_le : (bE + 2) + Nat.log 2 (m + 1) + 2 ≤ (bE + 4) * (m + 1) := by nlinarith
  have hterm :
      2 * m * ((bE + 2) + Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ≤
        2 * m * ((bE + 4) * (m + 1)) * (b + 3) ^ 2 := by
    have h1 : 2 * m * ((bE + 2) + Nat.log 2 (m + 1) + 2) ≤ 2 * m * ((bE + 4) * (m + 1)) :=
      Nat.mul_le_mul_left (2 * m) hamp_le
    have h2 : (b + 2) * (b + 3) ≤ (b + 3) ^ 2 := by nlinarith
    calc 2 * m * ((bE + 2) + Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3)
          = (2 * m * ((bE + 2) + Nat.log 2 (m + 1) + 2)) * ((b + 2) * (b + 3)) := by ring
      _ ≤ (2 * m * ((bE + 4) * (m + 1))) * (b + 3) ^ 2 := Nat.mul_le_mul h1 h2
  have hhead : m + (bE + 2) ≤ 2 * (m + 2) ^ 2 * (bE + 4) * (b + 3) ^ 2 := by
    have h3 : 1 ≤ (b + 3) ^ 2 := by nlinarith
    have h4 : m + (bE + 2) ≤ 2 * (m + 2) ^ 2 * (bE + 4) := by nlinarith
    have h5 := Nat.mul_le_mul_left (2 * (m + 2) ^ 2 * (bE + 4)) h3
    omega
  have htail : 2 * m * ((bE + 4) * (m + 1)) * (b + 3) ^ 2 ≤
      2 * (m + 2) ^ 2 * (bE + 4) * (b + 3) ^ 2 := by
    have h1 : m * (m + 1) ≤ (m + 2) ^ 2 := by nlinarith
    have h2 : 2 * (m * (m + 1)) * (bE + 4) ≤ 2 * (m + 2) ^ 2 * (bE + 4) := by
      exact Nat.mul_le_mul_right (bE + 4) (Nat.mul_le_mul_left 2 h1)
    have h3 := Nat.mul_le_mul_right ((b + 3) ^ 2) h2
    linarith
  linarith

end PNP.FR96RationalSymPolyClosureCore
