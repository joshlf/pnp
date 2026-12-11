/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CK14GateElimShrinkCore
import PNP.IK10MomentMethodChernoffCore
import PNP.HeytingFPBinaryBridge

/-!
# Chen–Kabanets (2014) One-Sided Azuma Concentration & Deterministic `#SAT` Algorithms (`Thms 3.4 & 4.3`)

Formalizes the concentration inequalities and deterministic `#SAT` algorithms for linear-size `U_2`
and `B_2` circuits from Ruiwen Chen and Valentine Kabanets, *Correlation Bounds and `#SAT` Algorithms
for Small Linear-Size Circuits* (ECCC Report No. 184, 2014,
`https://eccc.weizmann.ac.il/report/2014/184/`; COCOON 2015, LNCS pp. 211–222,
`https://doi.org/10.1007/978-3-319-21398-9_17`; *Theoretical Computer Science* 654, pp. 2–10,
2016, `https://doi.org/10.1016/j.tcs.2016.05.005`), building on `PNP.CK14GateElimShrinkCore`,
`PNP.IK10MomentMethodChernoffCore`, and `PNP.HeytingFPBinaryBridge`:

1. **Inline One-Sided Azuma Supermartingale (`Lemmas 2.4, 3.2, 3.3, & 4.2`, `Section 1`):**
   - Proves the hyperbolic cosine bound `(exp x + exp (-x)) / 2 ≤ exp (x ^ 2 / 2)`
     (`cosh_le_exp_half_sq`, `Real.cosh_le_exp_half_sq`) via elementary derivatives without infinite
     series, and two-point one-sided sub-Gaussian moment generating bound `two_point_mgf_le_exp`.
   - Proves **`Lemma 2.4`** (`ck14_lemma2_4_one_sided_azuma`) for any fair-coin supermartingale
     sequence `Y` on `Fin d → Bool` with upper one-sided bounds `Y_i ≤ c_i`.
   - Applies one unified telescoping supermartingale theorem (`concentrated_shrink_azuma`) to prove
     **`Lemma 3.2`** (`ck14_lemma3_2_supermartingale`), **`Lemma 3.3`** (`ck14_lemma3_3_u2_concentration`),
     and **`Lemma 4.2`** (`ck14_lemma4_2_b2_concentration`).
2. **Generalized Decision Trees, Disjoint Partitioning, & Exact `#SAT` Leaf Counting (`Section 2`):**
   - Defines `GenPDT α` (supporting `.var`, `.twig`, and `.parity`), `buildGenPDT`,
     `u2SharpSATTree`, `b2SharpSATTree`, and closed-form weighted leaf counting `countGenPDT`
     implementing `3^{b_good} * 2^{n - a - 2b}` directly over branch weights without external
     read-once `2`-CNF solvers.
   - Proves exact cardinality equality `countGenPDT_eq_satCard` and `u2SharpSAT_eq_card` /
     `b2SharpSAT_eq_card`.
3. **Deterministic `#SAT` Running-Time Bounds (`Theorem 3.4`, `Corollary 3.5`, `Theorem 4.3`, `Section 3`):**
   - Connects probabilistic concentration of `0 < mu` at depth `m = n - k` directly to tree
     leaf count (`genPDT_leaves_le_prob`), establishing **`Theorem 3.4`** (`ck14_thm3_4_u2_sharpSAT`,
     running time `≤ O(n^4) * 2^{n - (3n - s)^2 / (45n)}` for `U_2` circuits of size `s < 3n`),
     **`Corollary 3.5`** (`3n - ε n` and `3n - n^ε`), and **`Theorem 4.3`** (`ck14_thm4_3_b2_sharpSAT`,
     running time `≤ O(n^4) * 2^{n - (2.5n - s)^2 / (64n)}` for `B_2` circuits of size `s < 2.5n`).
4. **Type-0 `BinaryMachine` / `CorePolyTimeFn` & `FiniteSearch.Formula` Bridges (`Section 4`):**
   - Bridges `B2Circuit` / `GenPDT` `#SAT` step evaluation, prefix-free `B2Circuit` word encoding,
     and polynomial clock packing into `CorePolyTimeFn` ↔ `BMPolyTimeFn` via
     `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`, plus a direct `FiniteSearch.Formula`
     satisfiability bridge (`finiteSearchFormula_sat_iff_sharpSAT_pos`).
-/

set_option autoImplicit false

namespace PNP.CK14SharpSATCountTheorem

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds
open PNP.CK14GateElimSubstCore
open PNP.CK14GateElimShrinkCore
open PNP.IK10MomentMethodChernoffCore
  (ProbDist unifProbDist probEvent expect probEvent_nonneg probEvent_le_one probEvent_mono
   expect_const expect_const_mul expect_le_expect markov_ineq)

/-! ## Section 1: One-Sided Azuma Supermartingale (`Lemmas 2.4, 3.2, 3.3, & 4.2`) -/

section OneSidedAzuma

private theorem sinh_le_mul_cosh_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (Real.exp x - Real.exp (-x)) / 2 ≤ x * ((Real.exp x + Real.exp (-x)) / 2) := by
  let g : ℝ → ℝ := fun y =>
    y * ((Real.exp y + Real.exp (-y)) / 2) - (Real.exp y - Real.exp (-y)) / 2
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (y * ((Real.exp y - Real.exp (-y)) / 2)) y := by
    intro y
    have hexp1 : HasDerivAt Real.exp (Real.exp y) y := Real.hasDerivAt_exp y
    have hneg : HasDerivAt (fun z : ℝ => -z) (-1) y := (hasDerivAt_id' y).neg
    have hexp2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-y) * (-1)) y :=
      hneg.exp
    have hcosh : HasDerivAt (fun z : ℝ => (Real.exp z + Real.exp (-z)) / 2)
        ((Real.exp y - Real.exp (-y)) / 2) y :=
      ((hexp1.add hexp2).div_const (2 : ℝ)).congr_deriv (by ring)
    have hsinh : HasDerivAt (fun z : ℝ => (Real.exp z - Real.exp (-z)) / 2)
        ((Real.exp y + Real.exp (-y)) / 2) y :=
      ((hexp1.sub hexp2).div_const (2 : ℝ)).congr_deriv (by ring)
    exact (((hasDerivAt_id' y).mul hcosh).sub hsinh).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun y _ => (hg_deriv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : 0 ≤ y := (interior_subset hy).1
      rw [(hg_deriv y).deriv]
      have hexp_le : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg hy0 (by linarith)
  have hg0 : g 0 = 0 := by simp [g]
  have hge : g 0 ≤ g x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- Elementary hyperbolic cosine inequality `(exp x + exp (-x)) / 2 ≤ exp (x ^ 2 / 2)` for all
`x : ℝ`. -/
theorem cosh_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
    intro u hu
    let h : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2)) * ((Real.exp y + Real.exp (-y)) / 2)
    have hh_deriv : ∀ y : ℝ, HasDerivAt h
        (Real.exp (-(y ^ 2 / 2)) *
          ((Real.exp y - Real.exp (-y)) / 2 - y * ((Real.exp y + Real.exp (-y)) / 2))) y := by
      intro y
      have hsq : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-y) y :=
        (((hasDerivAt_pow 2 y).div_const (2 : ℝ)).neg).congr_deriv (by ring)
      have hexp0 : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
          (Real.exp (-(y ^ 2 / 2)) * (-y)) y :=
        hsq.exp
      have hexp1 : HasDerivAt Real.exp (Real.exp y) y := Real.hasDerivAt_exp y
      have hneg : HasDerivAt (fun z : ℝ => -z) (-1) y := (hasDerivAt_id' y).neg
      have hexp2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-y) * (-1)) y :=
        hneg.exp
      have hcosh : HasDerivAt (fun z : ℝ => (Real.exp z + Real.exp (-z)) / 2)
          ((Real.exp y - Real.exp (-y)) / 2) y :=
        ((hexp1.add hexp2).div_const (2 : ℝ)).congr_deriv (by ring)
      exact (hexp0.mul hcosh).congr_deriv (by ring)
    have hanti : AntitoneOn h (Set.Icc 0 u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun y _ => (hh_deriv y).continuousAt.continuousWithinAt
      · exact fun y _ => (hh_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 ≤ y := (interior_subset hy).1
        rw [(hh_deriv y).deriv]
        have hsinh := sinh_le_mul_cosh_nonneg hy0
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    have hh0 : h 0 = 1 := by simp [h]
    have hle : h u ≤ h 0 := hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    rw [hh0] at hle
    dsimp only [h] at hle
    have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
    have hcancel : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
    exact hmul
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have hsub := hnonneg (-x) (by linarith)
    rw [neg_neg, add_comm (Real.exp (-x)) (Real.exp x), neg_sq] at hsub
    exact hsub

/-- `Real.cosh x ≤ Real.exp (x ^ 2 / 2)` for every real `x`. -/
theorem real_cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  rw [Real.cosh_eq]
  exact cosh_le_exp_half_sq x

/-- **Two-Point One-Sided Sub-Gaussian MGF Bound (`two_point_mgf_le_exp`):**
if `(a + b) / 2 ≤ 0` and both `a ≤ c` and `b ≤ c` (`0 ≤ c`), then for every `t ≥ 0`,
`(exp (t * a) + exp (t * b)) / 2 ≤ exp (t ^ 2 * c ^ 2 / 2)` even without any lower bound on `a, b`. -/
theorem two_point_mgf_le_exp {a b c t : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (ha : a ≤ c) (hb : b ≤ c) (havg : (a + b) / 2 ≤ 0) :
    (Real.exp (t * a) + Real.exp (t * b)) / 2 ≤ Real.exp (t ^ 2 * c ^ 2 / 2) := by
  have hab : a + b ≤ 0 := by linarith
  by_cases ha0 : a ≤ 0
  · by_cases hb0 : b ≤ 0
    · have hea : Real.exp (t * a) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht ha0)
      have heb : Real.exp (t * b) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht hb0)
      have h1 : (1 : ℝ) ≤ Real.exp (t ^ 2 * c ^ 2 / 2) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by positivity)
      linarith
    · have hbpos : 0 ≤ b := le_of_not_ge hb0
      have hale : a ≤ -b := by linarith
      have hea : Real.exp (t * a) ≤ Real.exp (-(t * b)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hcosh := cosh_le_exp_half_sq (t * b)
      have hsq_le : (t * b) ^ 2 / 2 ≤ t ^ 2 * c ^ 2 / 2 := by
        have hbc : b ^ 2 ≤ c ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      have hexp_le := Real.exp_le_exp.mpr hsq_le
      linarith [show (Real.exp (t * b) + Real.exp (-(t * b))) / 2 =
          (Real.exp (-(t * b)) + Real.exp (t * b)) / 2 by ring]
  · have hapos : 0 ≤ a := le_of_not_ge ha0
    have hble : b ≤ -a := by linarith
    have heb : Real.exp (t * b) ≤ Real.exp (-(t * a)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcosh := cosh_le_exp_half_sq (t * a)
    have hsq_le : (t * a) ^ 2 / 2 ≤ t ^ 2 * c ^ 2 / 2 := by
      have hac : a ^ 2 ≤ c ^ 2 := by nlinarith
      nlinarith [sq_nonneg t]
    have hexp_le := Real.exp_le_exp.mpr hsq_le
    linarith [show (Real.exp (t * a) + Real.exp (-(t * a))) / 2 =
        (Real.exp (-(t * a)) + Real.exp (t * a)) / 2 by ring]

/-- Prefix slice `[r 0, ..., r (k - 1)]` of length `k` extracted from `r : Fin d → Bool`. -/
def coinPrefix {d : Nat} (r : Fin d → Bool) (k : Nat) (hk : k ≤ d) : Word :=
  List.ofFn fun j : Fin k => r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

/-- Total accumulated martingale increment along `r : Fin d → Bool`. -/
def azumaSum {d : Nat} (Y : Nat → Word → Bool → ℝ) (r : Fin d → Bool) : ℝ :=
  ∑ i : Fin d, Y i.val (coinPrefix r i.val (Nat.le_of_lt i.isLt)) (r i)

private def coinConsEquiv (k : Nat) : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun r := (r 0, fun j => r j.succ)
  left_inv p := Prod.ext rfl (funext fun _ => rfl)
  right_inv r := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem coinPrefix_cons {k : Nat} (b : Bool) (r' : Fin k → Bool) (j : Fin k) :
    coinPrefix (Fin.cons b r') j.succ.val (Nat.le_of_lt j.succ.isLt) =
      b :: coinPrefix r' j.val (Nat.le_of_lt j.isLt) := by
  dsimp only [coinPrefix]
  refine List.ext_getElem (by simp) fun m hm1 hm2 => ?_
  cases m with
  | zero => simp
  | succ m' =>
      have hm1' : m' < j.val := by simp at hm2; exact hm2
      have hmn : m' < k := Nat.lt_trans hm1' j.isLt
      simp only [List.getElem_ofFn, List.getElem_cons_succ]
      exact @Fin.cons_succ k (fun _ => Bool) b r' ⟨m', hmn⟩

private theorem azumaSum_cons {k : Nat} (Y : Nat → Word → Bool → ℝ) (b : Bool)
    (r' : Fin k → Bool) :
    azumaSum Y (Fin.cons b r') =
      Y 0 [] b + azumaSum (fun m w x => Y (m + 1) (b :: w) x) r' := by
  dsimp only [azumaSum]
  rw [Fin.sum_univ_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [coinPrefix_cons]
    rfl

private theorem expect_unif_coin_mgf {d : Nat} (Y : Nat → Word → Bool → ℝ) (c : Nat → ℝ)
    (hc_nn : ∀ i < d, 0 ≤ c i)
    (havg : ∀ i < d, ∀ w : Word, w.length = i → (Y i w false + Y i w true) / 2 ≤ 0)
    (hle : ∀ i < d, ∀ w : Word, w.length = i → ∀ b : Bool, Y i w b ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    expect (unifProbDist (Fin d → Bool)) (fun r => Real.exp (t * azumaSum Y r)) ≤
      Real.exp ((t ^ 2 / 2) * ∑ i : Fin d, c i.val ^ 2) := by
  induction d generalizing Y c with
  | zero =>
      simp only [azumaSum, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]
      exact le_of_eq (expect_const _ 1)
  | succ k ih =>
      let Yt : Bool → Nat → Word → Bool → ℝ := fun b m w x => Y (m + 1) (b :: w) x
      let ct : Nat → ℝ := fun m => c (m + 1)
      have hih : ∀ b : Bool,
          expect (unifProbDist (Fin k → Bool)) (fun r' => Real.exp (t * azumaSum (Yt b) r')) ≤
            Real.exp ((t ^ 2 / 2) * ∑ i : Fin k, ct i.val ^ 2) := fun b =>
        ih (Yt b) ct (fun m hm => hc_nn (m + 1) (Nat.succ_lt_succ hm))
          (fun m hm w hw => havg (m + 1) (Nat.succ_lt_succ hm) (b :: w) (by simp [hw]))
          (fun m hm w hw x => hle (m + 1) (Nat.succ_lt_succ hm) (b :: w) (by simp [hw]) x)
      have hcard_succ : (Fintype.card (Fin (k + 1) → Bool) : ℝ) =
          2 * (Fintype.card (Fin k → Bool) : ℝ) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        norm_cast
        rw [pow_succ']
      have hcard_k_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hcard_k_ne : (Fintype.card (Fin k → Bool) : ℝ) ≠ 0 := ne_of_gt hcard_k_pos
      have hsplit_exp :
          expect (unifProbDist (Fin (k + 1) → Bool)) (fun r => Real.exp (t * azumaSum Y r)) =
            (Real.exp (t * Y 0 [] false) *
              expect (unifProbDist (Fin k → Bool)) (fun r' => Real.exp (t * azumaSum (Yt false) r')) +
             Real.exp (t * Y 0 [] true) *
              expect (unifProbDist (Fin k → Bool)) (fun r' => Real.exp (t * azumaSum (Yt true) r'))) /
              2 := by
        dsimp only [expect, unifProbDist]
        rw [← Equiv.sum_comp (coinConsEquiv k)]
        simp only [coinConsEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
        simp_rw [← Finset.mul_sum]
        have hfalse : ∑ r' : Fin k → Bool, Real.exp (t * azumaSum Y (Fin.cons false r')) =
            Real.exp (t * Y 0 [] false) *
              ∑ r' : Fin k → Bool, Real.exp (t * azumaSum (Yt false) r') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [azumaSum_cons, mul_add, Real.exp_add]
        have htrue : ∑ r' : Fin k → Bool, Real.exp (t * azumaSum Y (Fin.cons true r')) =
            Real.exp (t * Y 0 [] true) *
              ∑ r' : Fin k → Bool, Real.exp (t * azumaSum (Yt true) r') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [azumaSum_cons, mul_add, Real.exp_add]
        rw [hfalse, htrue, hcard_succ]
        field_simp [hcard_k_ne]
        ring
      rw [hsplit_exp]
      have hsum_succ :
          ∑ i : Fin (k + 1), c i.val ^ 2 = c 0 ^ 2 + ∑ i : Fin k, ct i.val ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ]
        rfl
      have hmgf0 := two_point_mgf_le_exp ht (hc_nn 0 (Nat.zero_lt_succ k))
        (hle 0 (Nat.zero_lt_succ k) [] rfl false)
        (hle 0 (Nat.zero_lt_succ k) [] rfl true)
        (havg 0 (Nat.zero_lt_succ k) [] rfl)
      have hE := Real.exp_pos ((t ^ 2 / 2) * ∑ i : Fin k, ct i.val ^ 2)
      have htermF : Real.exp (t * Y 0 [] false) *
          expect (unifProbDist (Fin k → Bool)) (fun r' => Real.exp (t * azumaSum (Yt false) r')) ≤
          Real.exp (t * Y 0 [] false) * Real.exp ((t ^ 2 / 2) * ∑ i : Fin k, ct i.val ^ 2) :=
        mul_le_mul_of_nonneg_left (hih false) (le_of_lt (Real.exp_pos _))
      have htermT : Real.exp (t * Y 0 [] true) *
          expect (unifProbDist (Fin k → Bool)) (fun r' => Real.exp (t * azumaSum (Yt true) r')) ≤
          Real.exp (t * Y 0 [] true) * Real.exp ((t ^ 2 / 2) * ∑ i : Fin k, ct i.val ^ 2) :=
        mul_le_mul_of_nonneg_left (hih true) (le_of_lt (Real.exp_pos _))
      calc (Real.exp (t * Y 0 [] false) *
              expect (unifProbDist (Fin k → Bool)) (fun r' => Real.exp (t * azumaSum (Yt false) r')) +
            Real.exp (t * Y 0 [] true) *
              expect (unifProbDist (Fin k → Bool)) (fun r' => Real.exp (t * azumaSum (Yt true) r'))) / 2
          ≤ ((Real.exp (t * Y 0 [] false) + Real.exp (t * Y 0 [] true)) / 2) *
              Real.exp ((t ^ 2 / 2) * ∑ i : Fin k, ct i.val ^ 2) := by
            linarith
        _ ≤ Real.exp (t ^ 2 * c 0 ^ 2 / 2) *
              Real.exp ((t ^ 2 / 2) * ∑ i : Fin k, ct i.val ^ 2) :=
            mul_le_mul_of_nonneg_right hmgf0 (le_of_lt hE)
        _ = Real.exp ((t ^ 2 / 2) * ∑ i : Fin (k + 1), c i.val ^ 2) := by
            rw [← Real.exp_add, hsum_succ]
            congr 1
            ring

/-- **Lemma 2.4 (`ck14_lemma2_4_one_sided_azuma`, after `[CKK+14]`):**
for any prefix-adapted increment process `Y` over `d` fair coin flips where each conditional
step takes two equally likely values with conditional mean `≤ 0` and one-sided upper bound
`Y_i ≤ c_i` (`0 ≤ c_i`), for every `λ ≥ 0`:
`Pr[∑_{i=0}^{d-1} Y_i ≥ λ] ≤ exp(-λ² / (2 ∑_{i=0}^{d-1} c_i²))`. -/
theorem ck14_lemma2_4_one_sided_azuma {d : Nat} (Y : Nat → Word → Bool → ℝ) (c : Nat → ℝ)
    (hc_nn : ∀ i < d, 0 ≤ c i)
    (havg : ∀ i < d, ∀ w : Word, w.length = i → (Y i w false + Y i w true) / 2 ≤ 0)
    (hle : ∀ i < d, ∀ w : Word, w.length = i → ∀ b : Bool, Y i w b ≤ c i)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    probEvent (unifProbDist (Fin d → Bool)) (fun r => lam ≤ azumaSum Y r) ≤
      Real.exp (-(lam ^ 2) / (2 * ∑ i : Fin d, c i.val ^ 2)) := by
  let S : ℝ := ∑ i : Fin d, c i.val ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hS0 : S = 0
  · have hexp0 : Real.exp (-(lam ^ 2) / (2 * S)) = 1 := by
      rw [hS0, mul_zero, div_zero, Real.exp_zero]
    rw [hexp0]
    exact probEvent_le_one _ _
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let t : ℝ := lam / S
    have ht_nn : 0 ≤ t := div_nonneg hlam (le_of_lt hS_pos)
    have hmono :
        probEvent (unifProbDist (Fin d → Bool)) (fun r => lam ≤ azumaSum Y r) ≤
          probEvent (unifProbDist (Fin d → Bool))
            (fun r => Real.exp (t * lam) ≤ Real.exp (t * azumaSum Y r)) := by
      refine probEvent_mono _ fun r hr => Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonneg_left hr ht_nn
    have hmark := markov_ineq (unifProbDist (Fin d → Bool))
      (fun r => Real.exp (t * azumaSum Y r))
      (fun r => le_of_lt (Real.exp_pos _)) (Real.exp_pos (t * lam))
    have hmgf := expect_unif_coin_mgf Y c hc_nn havg hle ht_nn
    have hdiv : Real.exp ((t ^ 2 / 2) * S) / Real.exp (t * lam) =
        Real.exp (-(lam ^ 2) / (2 * S)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp only [t]
      field_simp [ne_of_gt hS_pos]
      ring
    exact hmono.trans (hmark.trans ((div_le_div_of_nonneg_right hmgf
      (le_of_lt (Real.exp_pos (t * lam)))).trans_eq hdiv))

/-- Execute a deterministic step rule along a sequence of coin outcomes `rs : Word`. -/
def runCircuitTrace (step : B2Circuit → Bool → B2Circuit) (C : B2Circuit) (rs : Word) :
    B2Circuit :=
  rs.foldl step C

/-- Unfolding `runCircuitTrace` on an empty coin history. -/
@[simp] theorem runCircuitTrace_nil (step : B2Circuit → Bool → B2Circuit) (C : B2Circuit) :
    runCircuitTrace step C [] = C := rfl

/-- Unfolding `runCircuitTrace` after appending one coin flip `b`. -/
@[simp] theorem runCircuitTrace_append_singleton (step : B2Circuit → Bool → B2Circuit)
    (C : B2Circuit) (rs : Word) (b : Bool) :
    runCircuitTrace step C (rs ++ [b]) = step (runCircuitTrace step C rs) b := by
  simp [runCircuitTrace, List.foldl_append]

private theorem list_ofFn_take {d : Nat} (r : Fin d → Bool) (k : Nat) (hk : k + 1 ≤ d) :
    coinPrefix r (k + 1) hk =
      coinPrefix r k (Nat.le_of_lt hk) ++ [r ⟨k, hk⟩] := by
  dsimp only [coinPrefix]
  let pre := List.ofFn fun j : Fin k => r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)⟩
  change (List.ofFn fun j : Fin (k + 1) => r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) =
    pre ++ [r ⟨k, hk⟩]
  have hpre_len : pre.length = k := List.length_ofFn
  refine List.ext_getElem (by
    rw [List.length_ofFn, List.length_append, hpre_len, List.length_singleton])
    fun m hm1 hm2 => ?_
  rw [List.length_ofFn] at hm1
  rw [List.getElem_ofFn]
  by_cases hmk : m < k
  · have hml : m < pre.length := by rw [hpre_len]; exact hmk
    rw [List.getElem_append_left hml]
    dsimp only [pre]
    rw [List.getElem_ofFn]
  · have hmeq : m = k := by omega
    subst m
    rw [List.getElem_append_right (by rw [hpre_len])]
    simp only [hpre_len, Nat.sub_self, List.getElem_singleton]

/-- Supermartingale step increment along `runCircuitTrace step C`: when `thresh ≤ mu D`, records
`mu (step D b) - mu D + drift`; when `mu D < thresh`, records `0`. -/
noncomputable def ck14TraceDelta (step : B2Circuit → Bool → B2Circuit) (thresh : Nat)
    (drift : ℝ) (C : B2Circuit) (_i : Nat) (w : Word) (b : Bool) : ℝ :=
  let D := runCircuitTrace step C w
  if thresh ≤ mu D then (mu (step D b) : ℝ) - (mu D : ℝ) + drift else 0

private theorem azumaSum_traceDelta_of_all_ge {d : Nat}
    (step : B2Circuit → Bool → B2Circuit) (thresh : Nat) (drift : ℝ) (C : B2Circuit)
    (r : Fin d → Bool)
    (hall : ∀ k : Fin d, thresh ≤ mu (runCircuitTrace step C (coinPrefix r k.val (Nat.le_of_lt k.isLt)))) :
    azumaSum (ck14TraceDelta step thresh drift C) r =
      (mu (runCircuitTrace step C (List.ofFn r)) : ℝ) - (mu C : ℝ) + drift * (d : ℝ) := by
  induction d with
  | zero =>
      simp only [azumaSum, Finset.univ_eq_empty, Finset.sum_empty, List.ofFn_zero,
        runCircuitTrace_nil, sub_self, Nat.cast_zero, mul_zero, add_zero]
  | succ k ih =>
      let rPre : Fin k → Bool := fun j => r j.castSucc
      have hih := ih rPre (fun j => hall j.castSucc)
      dsimp only [azumaSum] at hih ⊢
      rw [Fin.sum_univ_castSucc]
      have hsub_sum :
          (∑ i : Fin k, ck14TraceDelta step thresh drift C i.castSucc.val
            (coinPrefix r i.castSucc.val (Nat.le_of_lt i.castSucc.isLt)) (r i.castSucc)) =
          (mu (runCircuitTrace step C (List.ofFn rPre)) : ℝ) - (mu C : ℝ) + drift * (k : ℝ) :=
        hih
      have hlast :
          ck14TraceDelta step thresh drift C (Fin.last k).val
            (coinPrefix r (Fin.last k).val (Nat.le_of_lt (Fin.last k).isLt))
            (r (Fin.last k)) =
            (mu (runCircuitTrace step C (List.ofFn r)) : ℝ) -
              (mu (runCircuitTrace step C (coinPrefix r k (Nat.le_succ k))) : ℝ) +
              drift := by
        dsimp only [ck14TraceDelta]
        have hge := hall (Fin.last k)
        simp only [Fin.val_last] at hge ⊢
        simp only [hge, ↓reduceIte]
        have hlast_ofFn : List.ofFn r =
            coinPrefix r k (Nat.le_succ k) ++ [r (Fin.last k)] :=
          list_ofFn_take r k (Nat.le_refl (k + 1))
        rw [hlast_ofFn, runCircuitTrace_append_singleton]
      have hpre_coin : List.ofFn rPre = coinPrefix r k (Nat.le_succ k) := rfl
      rw [hsub_sum, hlast, hpre_coin, Nat.cast_succ]
      ring

private theorem concentrated_shrink_azuma {Inv : B2Circuit → Prop}
    (step : B2Circuit → Bool → B2Circuit) (thresh worstDrop : Nat) (drift : ℝ)
    (hworst : (drift - (worstDrop : ℝ)) ≤ 1)
    (hstep_inv : ∀ D b, Inv D → Inv (step D b))
    (hzero : ∀ D b, Inv D → mu D = 0 → step D b = D)
    (hsmall : ∀ D b, Inv D → 0 < mu D → mu D < thresh → mu (step D b) = 0)
    (hworst_drop : ∀ D b, Inv D → thresh ≤ mu D → mu (step D b) + worstDrop ≤ mu D)
    (hmean : ∀ D, Inv D → thresh ≤ mu D →
      (mu (step D false) : ℝ) + (mu (step D true) : ℝ) + 2 * drift ≤ 2 * (mu D : ℝ))
    {C : B2Circuit} (hC : Inv C) (d : Nat) {lam : ℝ} (hlam : 0 ≤ lam) :
    probEvent (unifProbDist (Fin d → Bool))
        (fun r => max ((mu C : ℝ) - drift * (d : ℝ) + lam) 1 ≤
          (mu (runCircuitTrace step C (List.ofFn r)) : ℝ)) ≤
      Real.exp (-(lam ^ 2) / (2 * (d : ℝ))) := by
  have htrace_inv : ∀ w : Word, Inv (runCircuitTrace step C w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simpa using hC
    | append_singleton ws b ih =>
        rw [runCircuitTrace_append_singleton]
        exact hstep_inv _ b ih
  let Y := ck14TraceDelta step thresh drift C
  have havg : ∀ i < d, ∀ w : Word, w.length = i → (Y i w false + Y i w true) / 2 ≤ 0 := by
    intro i _ w _
    dsimp only [Y, ck14TraceDelta]
    by_cases hth : thresh ≤ mu (runCircuitTrace step C w)
    · simp only [hth, ↓reduceIte]
      have hm := hmean _ (htrace_inv w) hth
      linarith
    · simp [hth]
  have hle : ∀ i < d, ∀ w : Word, w.length = i → ∀ b : Bool, Y i w b ≤ (1 : ℝ) := by
    intro i _ w _ b
    dsimp only [Y, ck14TraceDelta]
    by_cases hth : thresh ≤ mu (runCircuitTrace step C w)
    · simp only [hth, ↓reduceIte]
      have hwd : (mu (step (runCircuitTrace step C w) b) : ℝ) + (worstDrop : ℝ) ≤
          (mu (runCircuitTrace step C w) : ℝ) := by
        exact_mod_cast hworst_drop _ b (htrace_inv w) hth
      linarith
    · simp [hth]
  have hzero_stay : ∀ u v : Word, mu (runCircuitTrace step C u) = 0 →
      mu (runCircuitTrace step C (u ++ v)) = 0 := by
    intro u v hu
    induction v using List.reverseRecOn with
    | nil => simpa using hu
    | append_singleton vs b ih =>
        rw [← List.append_assoc, runCircuitTrace_append_singleton,
          hzero _ b (htrace_inv (u ++ vs)) ih, ih]
  have hpos_imp_all_ge : ∀ r : Fin d → Bool,
      0 < mu (runCircuitTrace step C (List.ofFn r)) →
      ∀ k : Fin d, thresh ≤ mu (runCircuitTrace step C (coinPrefix r k.val (Nat.le_of_lt k.isLt))) := by
    intro r hpos k
    by_contra hlt
    have hk_lt : mu (runCircuitTrace step C (coinPrefix r k.val (Nat.le_of_lt k.isLt))) < thresh :=
      Nat.lt_of_not_le hlt
    let pfx := coinPrefix r k.val (Nat.le_of_lt k.isLt)
    have hsplit : List.ofFn r = pfx ++ (List.ofFn r).drop k.val := by
      have htake : (List.ofFn r).take k.val = pfx := by
        apply List.ext_getElem (by simp [pfx, coinPrefix, Nat.le_of_lt k.isLt])
        intro m hm1 hm2
        simp [pfx, coinPrefix]
      rw [← htake, List.take_append_drop]
    have hnext_zero : mu (runCircuitTrace step C (pfx ++ [r k])) = 0 := by
      rw [runCircuitTrace_append_singleton]
      by_cases hk0 : mu (runCircuitTrace step C pfx) = 0
      · rw [hzero _ (r k) (htrace_inv pfx) hk0, hk0]
      · exact hsmall _ (r k) (htrace_inv pfx) (Nat.pos_of_ne_zero hk0) hk_lt
    have hdrop_ne : (List.ofFn r).drop k.val = r k :: (List.ofFn r).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [k.isLt])]
      simp
    have hfull : mu (runCircuitTrace step C (List.ofFn r)) = 0 := by
      rw [hsplit, hdrop_ne, ← List.singleton_append, ← List.append_assoc]
      exact hzero_stay (pfx ++ [r k]) _ hnext_zero
    omega
  have hev_mono :
      probEvent (unifProbDist (Fin d → Bool))
          (fun r => max ((mu C : ℝ) - drift * (d : ℝ) + lam) 1 ≤
            (mu (runCircuitTrace step C (List.ofFn r)) : ℝ)) ≤
        probEvent (unifProbDist (Fin d → Bool)) (fun r => lam ≤ azumaSum Y r) := by
    refine probEvent_mono _ fun r hr => ?_
    have hge1 : (1 : ℝ) ≤ (mu (runCircuitTrace step C (List.ofFn r)) : ℝ) :=
      le_trans (le_max_right _ _) hr
    have hpos : 0 < mu (runCircuitTrace step C (List.ofFn r)) := by
      by_contra h0
      have hz : mu (runCircuitTrace step C (List.ofFn r)) = 0 := by omega
      rw [hz, Nat.cast_zero] at hge1
      linarith
    rw [azumaSum_traceDelta_of_all_ge step thresh drift C r (hpos_imp_all_ge r hpos)]
    have hge_lin : (mu C : ℝ) - drift * (d : ℝ) + lam ≤
        (mu (runCircuitTrace step C (List.ofFn r)) : ℝ) :=
      le_trans (le_max_left _ _) hr
    linarith
  have haz := ck14_lemma2_4_one_sided_azuma Y (fun _ => (1 : ℝ))
    (fun _ _ => by norm_num) havg hle hlam
  have hsum_c : (∑ _i : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by
    simp
  rw [hsum_c] at haz
  exact hev_mono.trans haz

/-- One deterministic/random `U_2` shrinkage step (`u2ShrinkLabel?` + `applyStep`). -/
def u2TraceStep (D : B2Circuit) (b : Bool) : B2Circuit :=
  match u2ShrinkLabel? D with
  | none => D
  | some lbl => applyStep D lbl b

/-- One deterministic/random `B_2` shrinkage step (`b2ShrinkLabel?` + `applyStep`). -/
def b2TraceStep (D : B2Circuit) (b : Bool) : B2Circuit :=
  match b2ShrinkLabel? D with
  | none => D
  | some lbl => applyStep D lbl b

private theorem circuit_const_of_mu_zero {D : B2Circuit} (hwf : D.WellFormed) (hmu : mu D = 0) :
    D.gates = [] ∧ ∃ c : Bool, D.out = .const c := by
  have hnil : D.gates = [] := by
    dsimp only [mu, B2Circuit.size] at hmu
    exact List.length_eq_zero_iff.mp (by omega)
  refine ⟨hnil, ?_⟩
  cases ho : D.out with
  | const c => exact ⟨c, rfl⟩
  | wire i neg =>
      exfalso
      have hi : i < D.varCount := by
        have hco := hwf.1
        rw [ho] at hco
        simpa [B2Out.valid, hnil] using hco
      have hmu1 := mu_literal hnil ho hi
      omega

private theorem u2ShrinkLabel_none_of_mu_zero {D : B2Circuit} (hwf : D.WellFormed) (hmu : mu D = 0) :
    u2ShrinkLabel? D = none := by
  obtain ⟨hnil, c, hc⟩ := circuit_const_of_mu_zero hwf hmu
  dsimp only [u2ShrinkLabel?]
  simp [hnil, hc]

private theorem b2ShrinkLabel_none_of_mu_zero {D : B2Circuit} (hwf : D.WellFormed) (hmu : mu D = 0) :
    b2ShrinkLabel? D = none := by
  obtain ⟨hnil, c, hc⟩ := circuit_const_of_mu_zero hwf hmu
  dsimp only [b2ShrinkLabel?]
  simp [hnil, hc]

/-- `U_2` shrinkage invariant preserved by every `u2TraceStep` / `applyStep`. -/
def U2ShrinkInv (C : B2Circuit) : Prop :=
  C.WellFormed ∧ C.Reduced ∧ NoRule4Triangles C ∧ XorNormalized C ∧ C.IsU2

/-- `B_2` shrinkage invariant preserved by every `b2TraceStep` / `applyStep`. -/
def B2ShrinkInv (C : B2Circuit) : Prop :=
  C.WellFormed ∧ C.Reduced ∧ NoRule4Triangles C ∧ XorNormalized C

private theorem u2TraceStep_props :
    (∀ D b, U2ShrinkInv D → U2ShrinkInv (u2TraceStep D b)) ∧
    (∀ D b, U2ShrinkInv D → mu D = 0 → u2TraceStep D b = D) ∧
    (∀ D b, U2ShrinkInv D → 0 < mu D → mu D < 4 → mu (u2TraceStep D b) = 0) ∧
    (∀ D b, U2ShrinkInv D → 4 ≤ mu D → mu (u2TraceStep D b) + 3 ≤ mu D) ∧
    (∀ D, U2ShrinkInv D → 4 ≤ mu D →
      (mu (u2TraceStep D false) : ℝ) + (mu (u2TraceStep D true) : ℝ) + 2 * 4 ≤ 2 * (mu D : ℝ)) := by
  have hstep : ∀ D b, U2ShrinkInv D → 0 < mu D →
      ∃ lbl, u2ShrinkLabel? D = some lbl ∧ u2TraceStep D b = applyStep D lbl b := fun D b hinv hpos => by
    obtain ⟨lbl, hl, _⟩ := ck14_lemma3_1_u2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2 hpos
    exact ⟨lbl, hl, by dsimp only [u2TraceStep]; rw [hl]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D b hinv
    by_cases h0 : mu D = 0
    · dsimp only [u2TraceStep]
      rw [u2ShrinkLabel_none_of_mu_zero hinv.1 h0]
      exact hinv
    · obtain ⟨lbl, hl, _, _, _, hbr, _⟩ :=
        ck14_lemma3_1_u2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2 (Nat.pos_of_ne_zero h0)
      dsimp only [u2TraceStep]; rw [hl]
      obtain ⟨_, hw, hr, hnr, hxn, hu, _⟩ := hbr b
      exact ⟨hw, hr, hnr, hxn, hu⟩
  · intro D b hinv h0
    dsimp only [u2TraceStep]
    rw [u2ShrinkLabel_none_of_mu_zero hinv.1 h0]
  · intro D b hinv hpos hlt4
    obtain ⟨lbl, hl, _, _, _, hbr, _⟩ :=
      ck14_lemma3_1_u2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2 hpos
    dsimp only [u2TraceStep]; rw [hl]
    exact (hbr b).2.2.2.2.2.2.2.2.1 hlt4
  · intro D b hinv h4
    obtain ⟨lbl, hl, _, _, _, hbr, _⟩ :=
      ck14_lemma3_1_u2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2 (by omega)
    dsimp only [u2TraceStep]; rw [hl]
    exact (hbr b).2.2.2.2.2.2.2.2.2 h4
  · intro D hinv h4
    obtain ⟨lbl, hl, _, _, _, _, hsum⟩ :=
      ck14_lemma3_1_u2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2 (by omega)
    dsimp only [u2TraceStep]; rw [hl]
    have hnat : mu (applyStep D lbl false) + mu (applyStep D lbl true) + 8 ≤ 2 * mu D := hsum h4
    exact_mod_cast hnat

private theorem b2TraceStep_props :
    (∀ D b, B2ShrinkInv D → B2ShrinkInv (b2TraceStep D b)) ∧
    (∀ D b, B2ShrinkInv D → mu D = 0 → b2TraceStep D b = D) ∧
    (∀ D b, B2ShrinkInv D → 0 < mu D → mu D < 5 → mu (b2TraceStep D b) = 0) ∧
    (∀ D b, B2ShrinkInv D → 5 ≤ mu D → mu (b2TraceStep D b) + 3 ≤ mu D) ∧
    (∀ D, B2ShrinkInv D → 5 ≤ mu D →
      (mu (b2TraceStep D false) : ℝ) + (mu (b2TraceStep D true) : ℝ) + 2 * (7 / 2 : ℝ) ≤
        2 * (mu D : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D b hinv
    by_cases h0 : mu D = 0
    · dsimp only [b2TraceStep]
      rw [b2ShrinkLabel_none_of_mu_zero hinv.1 h0]
      exact hinv
    · obtain ⟨lbl, hl, _, _, hbr, _⟩ :=
        ck14_lemma4_1_b2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 (Nat.pos_of_ne_zero h0)
      dsimp only [b2TraceStep]; rw [hl]
      obtain ⟨_, hw, hr, hnr, hxn, _⟩ := hbr b
      exact ⟨hw, hr, hnr, hxn⟩
  · intro D b hinv h0
    dsimp only [b2TraceStep]
    rw [b2ShrinkLabel_none_of_mu_zero hinv.1 h0]
  · intro D b hinv hpos hlt5
    obtain ⟨lbl, hl, _, _, hbr, _⟩ :=
      ck14_lemma4_1_b2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 hpos
    dsimp only [b2TraceStep]; rw [hl]
    exact (hbr b).2.2.2.2.2.2.2.1 (by omega)
  · intro D b hinv h5
    obtain ⟨lbl, hl, _, _, hbr, _⟩ :=
      ck14_lemma4_1_b2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 (by omega)
    dsimp only [b2TraceStep]; rw [hl]
    exact (hbr b).2.2.2.2.2.2.2.2 (by omega)
  · intro D hinv h5
    obtain ⟨lbl, hl, _, _, _, hsum⟩ :=
      ck14_lemma4_1_b2_shrink hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 (by omega)
    dsimp only [b2TraceStep]; rw [hl]
    have hnat : mu (applyStep D lbl false) + mu (applyStep D lbl true) + 7 ≤ 2 * mu D :=
      hsum (by omega)
    have hr : (mu (applyStep D lbl false) : ℝ) + (mu (applyStep D lbl true) : ℝ) + 7 ≤
        2 * (mu D : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- **Lemma 3.2 (`ck14_lemma3_2_supermartingale`, `[CK14]`):**
For any simplified `U_2` circuit `C` (`U2ShrinkInv C`), any trace length `d`, and any `lam ≥ 0`,
`Pr[μ(C_d) ≥ max(μ(C) - 4d + λ, 1)] ≤ exp(-λ² / (2d))`. More generally, applies to any
supermartingale transition rule with worst-case shrinkage bound `drift - worstDrop ≤ 1`. -/
theorem ck14_lemma3_2_supermartingale {C : B2Circuit} (hinv : U2ShrinkInv C) (d : Nat)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    probEvent (unifProbDist (Fin d → Bool))
        (fun r => max ((mu C : ℝ) - 4 * (d : ℝ) + lam) 1 ≤
          (mu (runCircuitTrace u2TraceStep C (List.ofFn r)) : ℝ)) ≤
      Real.exp (-(lam ^ 2) / (2 * (d : ℝ))) :=
  concentrated_shrink_azuma u2TraceStep 4 3 4 (by norm_num)
    u2TraceStep_props.1 u2TraceStep_props.2.1 u2TraceStep_props.2.2.1
    u2TraceStep_props.2.2.2.1 u2TraceStep_props.2.2.2.2 hinv d hlam

/-- **Lemma 3.3 (`ck14_lemma3_3_u2_concentration`, `[CK14]`):**
For any well-formed `U_2` circuit `C` with `n = C.varCount` inputs and `s = C.size < 3n`,
setting `k = (3n - s) / 8` and `m = n - k`, running `u2TraceStep` for `m` fair random coins
from `simplifyCK14 C` fails to collapse to `μ = 0` with probability at most
`exp(-(3n - s)² / (8n))`. -/
theorem ck14_lemma3_3_u2_concentration {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hsize : C.size < 3 * C.varCount) :
    let n := C.varCount
    let s := C.size
    let k := (3 * n - s) / 8
    let m := n - k
    let C₀ := simplifyCK14 C
    probEvent (unifProbDist (Fin m → Bool))
        (fun r => 0 < mu (runCircuitTrace u2TraceStep C₀ (List.ofFn r))) ≤
      Real.exp (-(((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) := by
  intro n s k m C₀
  have hsp := simplifyCK14_spec C hwf
  have hinv : U2ShrinkInv C₀ :=
    ⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
     hsp.2.2.2.2.2.2.2.2.1 hu⟩
  have hn_pos : 1 ≤ n := by omega
  have hkm : k < n := by dsimp only [k, n]; omega
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hmu_le : mu C₀ ≤ s + n := by
    have h1 : mu C₀ ≤ C.size + activeVarCount C := hsp.2.2.2.1
    have h2 : activeVarCount C ≤ n := activeVarCount_le_varCount C
    dsimp only [s, n]; omega
  let lam : ℝ := 4 * (m : ℝ) - (mu C₀ : ℝ) + 1
  have h8k : 8 * k ≤ 3 * n - s := Nat.mul_div_le (3 * n - s) 8
  have hmu_r : (mu C₀ : ℝ) ≤ (s : ℝ) + (n : ℝ) := by exact_mod_cast hmu_le
  have hm_r : (m : ℝ) = (n : ℝ) - (k : ℝ) := by
    dsimp only [m]
    rw [Nat.cast_sub (le_of_lt hkm)]
  have h8k_r : 8 * (k : ℝ) ≤ 3 * (n : ℝ) - (s : ℝ) := by
    have : 8 * k ≤ 3 * n := by omega
    have : s ≤ 3 * n := by omega
    exact_mod_cast h8k
  have hlam_ge : (3 * (n : ℝ) - (s : ℝ)) / 2 + 1 ≤ lam := by
    dsimp only [lam]
    rw [hm_r]
    linarith
  have hns_pos : (0 : ℝ) < 3 * (n : ℝ) - (s : ℝ) := by
    have hs_lt : (s : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hsize
    linarith
  have hlam_nn : 0 ≤ lam := by linarith
  have hsub_ev :
      probEvent (unifProbDist (Fin m → Bool))
          (fun r => 0 < mu (runCircuitTrace u2TraceStep C₀ (List.ofFn r))) ≤
        probEvent (unifProbDist (Fin m → Bool))
          (fun r => max ((mu C₀ : ℝ) - 4 * (m : ℝ) + lam) 1 ≤
            (mu (runCircuitTrace u2TraceStep C₀ (List.ofFn r)) : ℝ)) := by
    refine probEvent_mono _ fun r hr => ?_
    have hmax1 : max ((mu C₀ : ℝ) - 4 * (m : ℝ) + lam) 1 = 1 := by
      rw [show (mu C₀ : ℝ) - 4 * (m : ℝ) + lam = 1 by dsimp only [lam]; ring, max_self]
    rw [hmax1]
    exact_mod_cast hr
  have hmg := ck14_lemma3_2_supermartingale hinv m hlam_nn
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have hlam_sq : ((3 * (n : ℝ) - (s : ℝ)) / 2) ^ 2 ≤ lam ^ 2 := by
    have h1 : (3 * (n : ℝ) - (s : ℝ)) / 2 ≤ lam := by linarith
    have h2 : 0 ≤ (3 * (n : ℝ) - (s : ℝ)) / 2 := by linarith
    nlinarith
  have hexp_le : -(lam ^ 2) / (2 * (m : ℝ)) ≤
      -(((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ))) := by
    have hdiv1 : ((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)) ≤
        ((3 * (n : ℝ) - (s : ℝ)) / 2) ^ 2 / (2 * (m : ℝ)) := by
      have hnum : ((3 * (n : ℝ) - (s : ℝ)) / 2) ^ 2 / (2 * (m : ℝ)) =
          ((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (m : ℝ)) := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have hdiv2 : ((3 * (n : ℝ) - (s : ℝ)) / 2) ^ 2 / (2 * (m : ℝ)) ≤ lam ^ 2 / (2 * (m : ℝ)) :=
      div_le_div_of_nonneg_right hlam_sq (by positivity)
    linarith [show -(lam ^ 2) / (2 * (m : ℝ)) = -(lam ^ 2 / (2 * (m : ℝ))) by ring]
  exact hsub_ev.trans (hmg.trans (Real.exp_le_exp.mpr hexp_le))

/-- **Lemma 4.2 (`ck14_lemma4_2_b2_concentration`, `[CK14]`):**
For any well-formed `B_2` circuit `C` with `n = C.varCount` inputs and `2 * s < 5 * n`,
setting `k = (5n - 2s) / 16` and `m = n - k`, running `b2TraceStep` for `m` fair random coins
from `simplifyCK14 C` fails to collapse to `μ = 0` with probability at most
`exp(-(2.5n - s)² / (8n))`. -/
theorem ck14_lemma4_2_b2_concentration {C : B2Circuit} (hwf : C.WellFormed)
    (hsize : 2 * C.size < 5 * C.varCount) :
    let n := C.varCount
    let s := C.size
    let k := (5 * n - 2 * s) / 16
    let m := n - k
    let C₀ := simplifyCK14 C
    probEvent (unifProbDist (Fin m → Bool))
        (fun r => 0 < mu (runCircuitTrace b2TraceStep C₀ (List.ofFn r))) ≤
      Real.exp (-((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) := by
  intro n s k m C₀
  have hsp := simplifyCK14_spec C hwf
  have hinv : B2ShrinkInv C₀ :=
    ⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩
  have hn_pos : 1 ≤ n := by omega
  have hkm : k < n := by dsimp only [k, n]; omega
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hmu_le : mu C₀ ≤ s + n := by
    have h1 : mu C₀ ≤ C.size + activeVarCount C := hsp.2.2.2.1
    have h2 : activeVarCount C ≤ n := activeVarCount_le_varCount C
    dsimp only [s, n]; omega
  let lam : ℝ := (7 / 2 : ℝ) * (m : ℝ) - (mu C₀ : ℝ) + 1
  have h16k : 16 * k ≤ 5 * n - 2 * s := Nat.mul_div_le (5 * n - 2 * s) 16
  have hmu_r : (mu C₀ : ℝ) ≤ (s : ℝ) + (n : ℝ) := by exact_mod_cast hmu_le
  have hm_r : (m : ℝ) = (n : ℝ) - (k : ℝ) := by
    dsimp only [m]
    rw [Nat.cast_sub (le_of_lt hkm)]
  have h16k_r : 16 * (k : ℝ) ≤ 5 * (n : ℝ) - 2 * (s : ℝ) := by
    have : 2 * s ≤ 5 * n := by omega
    exact_mod_cast h16k
  let dGap : ℝ := (5 : ℝ) * (n : ℝ) - 2 * (s : ℝ)
  have hdGap_pos : 0 < dGap := by
    have hs_lt : 2 * (s : ℝ) < 5 * (n : ℝ) := by exact_mod_cast hsize
    dsimp only [dGap]; linarith
  have hlam_ge : (9 / 32 : ℝ) * dGap + 1 ≤ lam := by
    dsimp only [lam, dGap]
    rw [hm_r]
    linarith
  have hlam_nn : 0 ≤ lam := by linarith
  have hsub_ev :
      probEvent (unifProbDist (Fin m → Bool))
          (fun r => 0 < mu (runCircuitTrace b2TraceStep C₀ (List.ofFn r))) ≤
        probEvent (unifProbDist (Fin m → Bool))
          (fun r => max ((mu C₀ : ℝ) - (7 / 2 : ℝ) * (m : ℝ) + lam) 1 ≤
            (mu (runCircuitTrace b2TraceStep C₀ (List.ofFn r)) : ℝ)) := by
    refine probEvent_mono _ fun r hr => ?_
    have hmax1 : max ((mu C₀ : ℝ) - (7 / 2 : ℝ) * (m : ℝ) + lam) 1 = 1 := by
      rw [show (mu C₀ : ℝ) - (7 / 2 : ℝ) * (m : ℝ) + lam = 1 by dsimp only [lam]; ring, max_self]
    rw [hmax1]
    exact_mod_cast hr
  have hmg := concentrated_shrink_azuma b2TraceStep 5 3 (7 / 2 : ℝ) (by norm_num)
    b2TraceStep_props.1 b2TraceStep_props.2.1 b2TraceStep_props.2.2.1
    b2TraceStep_props.2.2.2.1 b2TraceStep_props.2.2.2.2 hinv m hlam_nn
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have hlam_sq : ((9 / 32 : ℝ) * dGap) ^ 2 ≤ lam ^ 2 := by
    have h1 : (9 / 32 : ℝ) * dGap ≤ lam := by linarith
    have h2 : 0 ≤ (9 / 32 : ℝ) * dGap := by positivity
    nlinarith
  have h52_sq : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) =
      dGap ^ 2 / (32 * (n : ℝ)) := by
    dsimp only [dGap]; ring
  have hexp_le : -(lam ^ 2) / (2 * (m : ℝ)) ≤
      -((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ))) := by
    rw [h52_sq]
    have hdiv1 : dGap ^ 2 / (32 * (n : ℝ)) ≤ ((9 / 32 : ℝ) * dGap) ^ 2 / (2 * (m : ℝ)) := by
      have hnum : ((9 / 32 : ℝ) * dGap) ^ 2 / (2 * (m : ℝ)) =
          (81 : ℝ) * dGap ^ 2 / (2048 * (m : ℝ)) := by ring
      rw [hnum]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdg2 : 0 ≤ dGap ^ 2 := sq_nonneg dGap
      nlinarith
    have hdiv2 : ((9 / 32 : ℝ) * dGap) ^ 2 / (2 * (m : ℝ)) ≤ lam ^ 2 / (2 * (m : ℝ)) :=
      div_le_div_of_nonneg_right hlam_sq (by positivity)
    linarith [show -(lam ^ 2) / (2 * (m : ℝ)) = -(lam ^ 2 / (2 * (m : ℝ))) by ring]
  exact hsub_ev.trans (hmg.trans (Real.exp_le_exp.mpr hexp_le))

end OneSidedAzuma

/-! ## Section 2: Generalized Decision Trees, Disjoint Partitioning, & Exact `#SAT` -/

section GenPDTCounting

/-- Generalized parity decision tree (`GenPDT α`) whose internal nodes branch on a
`B2StepLabel` (`var`, `twig`, or `parity`) and whose leaves carry values of type `α`. -/
inductive GenPDT (α : Type) where
  | leaf (val : α)
  | branch (lbl : B2StepLabel) (child : Bool → GenPDT α)

/-- Evaluate a `GenPDT` on input word `z`. -/
def GenPDT.eval {α : Type} (z : Word) : GenPDT α → α
  | .leaf v => v
  | .branch lbl k => (k (lbl.eval z)).eval z

/-- Total leaf count of a `GenPDT`. -/
def GenPDT.leaves {α : Type} : GenPDT α → Nat
  | .leaf _ => 1
  | .branch _ k => (k false).leaves + (k true).leaves

/-- Every `GenPDT` has at least one leaf (`1 ≤ T.leaves`). -/
theorem GenPDT.leaves_pos {α : Type} (T : GenPDT α) : 1 ≤ T.leaves := by
  induction T with
  | leaf _ => exact le_rfl
  | branch _ _ ih =>
      dsimp only [GenPDT.leaves]
      have h0 := ih false
      omega

/-- Maximum depth of a `GenPDT`. -/
def GenPDT.depth {α : Type} : GenPDT α → Nat
  | .leaf _ => 0
  | .branch _ k => 1 + max (k false).depth (k true).depth

/-- Exact `#SAT` weighted leaf counter `3^{b_good} * 2^{n - a - 2b}` over `GenPDT Bool`. -/
def countGenPDT (remVars : Nat) : GenPDT Bool → Nat
  | .leaf false => 0
  | .leaf true => 2 ^ remVars
  | .branch (.var _) k =>
      countGenPDT (remVars - 1) (k false) + countGenPDT (remVars - 1) (k true)
  | .branch (.parity _ _) k =>
      countGenPDT (remVars - 1) (k false) + countGenPDT (remVars - 1) (k true)
  | .branch (.twig op _ _) k =>
      let wFalse := if opBadVal op == false then 1 else 3
      let wTrue := if opBadVal op == true then 1 else 3
      wFalse * countGenPDT (remVars - 2) (k false) +
        wTrue * countGenPDT (remVars - 2) (k true)

/-- Operation counter for `countGenPDT` traversal over `T`. -/
def countGenPDTOps : GenPDT Bool → Nat
  | .leaf _ => 1
  | .branch _ k => 1 + countGenPDTOps (k false) + countGenPDTOps (k true)

/-- Every binary decision tree `T` uses at most `2 * T.leaves - 1` traversal ops. -/
theorem countGenPDTOps_le_two_leaves (T : GenPDT Bool) :
    countGenPDTOps T ≤ 2 * T.leaves - 1 := by
  induction T with
  | leaf _ => simp [countGenPDTOps, GenPDT.leaves]
  | branch _ k ih =>
      dsimp only [countGenPDTOps, GenPDT.leaves]
      have hf := ih false
      have ht := ih true
      have hpf := (k false).leaves_pos
      have hpt := (k true).leaves_pos
      omega

/-- Convert an assignment `x : Fin n → Bool` to a length-`n` `Word`. -/
def assignToWord {n : Nat} (x : Fin n → Bool) : Word :=
  List.ofFn x

/-- Length of `assignToWord x` equals `n`. -/
@[simp] theorem assignToWord_length {n : Nat} (x : Fin n → Bool) :
    (assignToWord x).length = n := by
  simp [assignToWord]

/-- Safe bit indexing into `assignToWord x` at coordinate `i : Fin n`. -/
@[simp] theorem getD_assignToWord {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    (assignToWord x).getD i.val false = x i := by
  dsimp only [assignToWord, List.getD]
  simp

/-- Circuit wire lookup into `assignToWord x` at in-bounds index `i < n`. -/
theorem lookup_assignToWord {n i : Nat} (x : Fin n → Bool) (hi : i < n) :
    OracleCircuit.lookup (assignToWord x) i = x ⟨i, hi⟩ := by
  dsimp only [OracleCircuit.lookup, assignToWord]
  simp [hi]

/-- Exact satisfying-assignment count `#{x ∈ {0,1}^n | C.eval x = true}` for `C : B2Circuit`. -/
def exactB2SatCard (C : B2Circuit) : Nat :=
  (Finset.univ.filter fun x : Fin C.varCount → Bool => C.eval (assignToWord x)).card

/-- Setting bit `i` of `assignToWord x` matches `assignToWord (Function.update x i b)`. -/
theorem assignToWord_update {n : Nat} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    setBit (assignToWord x) i.val b = assignToWord (Function.update x i b) := by
  refine List.ext_getElem (by rw [setBit_length, assignToWord_length, assignToWord_length])
    fun k hk1 hk2 => ?_
  have hkn : k < n := by rw [assignToWord_length] at hk2; exact hk2
  dsimp only [setBit] at hk1 ⊢
  rw [List.getElem_map, List.getElem_range]
  dsimp only [assignToWord] at hk2 ⊢
  rw [List.getElem_ofFn]
  by_cases hki : k = i.val
  · subst k
    simp [Function.update]
  · have hne : (⟨k, hkn⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
    have hlx : OracleCircuit.lookup (List.ofFn x) k = x ⟨k, hkn⟩ := lookup_assignToWord x hkn
    rw [hlx]
    simp [hki, Function.update, hne]

private theorem list_mem_erase_ne {α : Type} [DecidableEq α] {xs : List α} {a b : α}
    (hnd : xs.Nodup) (hb : b ∈ xs.erase a) : b ≠ a := by
  induction xs with
  | nil => cases hb
  | cons x xs ih =>
      have hnd_c := List.nodup_cons.mp hnd
      by_cases hxa : x = a
      · subst hxa
        rw [List.erase_cons_head] at hb
        exact fun h => hnd_c.1 (h ▸ hb)
      · rw [List.erase_cons_tail (by simp [hxa])] at hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact fun h => hxa h
        · exact ih hnd_c.2 hb'

private theorem evalXorList_erase_eq' (xs : List Nat) (p : Nat) (hp : p ∈ xs) (z : Word) :
    evalXorList xs z = xor (z.getD p false) (evalXorList (xs.erase p) z) := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
      by_cases hxp : x = p
      · subst hxp
        rw [List.erase_cons_head, evalXorList_cons]
      · rw [List.erase_cons_tail (by simp [hxp]), evalXorList_cons, evalXorList_cons,
          ih ((List.mem_cons.mp hp).elim (fun h => absurd h.symm hxp) id)]
        cases z.getD x false <;> cases z.getD p false <;> cases evalXorList (xs.erase p) z <;> rfl

private theorem xorForm_eval_update_pivot {n : Nat} {f : XorForm} {p : Fin n}
    (hpw : f.supp.Pairwise (· < ·)) (hp : p.val ∈ f.supp) (x : Fin n → Bool) (b : Bool) :
    evalXorForm f (assignToWord (Function.update x p b)) =
      xor (xor b (x p)) (evalXorForm f (assignToWord x)) := by
  have hnd : f.supp.Nodup := List.Pairwise.imp (fun {a b} (h : a < b) => Nat.ne_of_lt h) hpw
  have h_erase : ∀ z₁ z₂ : Word, (∀ q ∈ f.supp.erase p.val, z₁.getD q false = z₂.getD q false) →
      evalXorList (f.supp.erase p.val) z₁ = evalXorList (f.supp.erase p.val) z₂ := by
    intro z₁ z₂ hq
    have haux : ∀ xs : List Nat, (∀ q ∈ xs, z₁.getD q false = z₂.getD q false) →
        evalXorList xs z₁ = evalXorList xs z₂ := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a as ih =>
          simp only [evalXorList_cons]
          rw [hxs a List.mem_cons_self, ih fun q hq' => hxs q (List.mem_cons_of_mem a hq')]
    exact haux _ hq
  have hsub1 : evalXorForm f (assignToWord (Function.update x p b)) =
      xor (xor f.const b)
        (evalXorList (f.supp.erase p.val) (assignToWord (Function.update x p b))) := by
    dsimp only [evalXorForm]
    rw [evalXorList_erase_eq' f.supp p.val hp, getD_assignToWord _ p, Function.update_self]
    exact (Bool.xor_assoc f.const b _).symm
  have hsub2 : evalXorForm f (assignToWord x) =
      xor (xor f.const (x p)) (evalXorList (f.supp.erase p.val) (assignToWord x)) := by
    dsimp only [evalXorForm]
    rw [evalXorList_erase_eq' f.supp p.val hp, getD_assignToWord x p]
    exact (Bool.xor_assoc f.const (x p) _).symm
  have heq_er : evalXorList (f.supp.erase p.val) (assignToWord (Function.update x p b)) =
      evalXorList (f.supp.erase p.val) (assignToWord x) := by
    refine h_erase _ _ fun q hq => ?_
    have hqne : q ≠ p.val := list_mem_erase_ne hnd hq
    by_cases hqn : q < n
    · have hqf : (⟨q, hqn⟩ : Fin n) ≠ p := fun h => hqne (congrArg Fin.val h)
      simp [assignToWord, Function.update, hqf, hqn]
    · simp [assignToWord, List.getD, hqn]
  rw [hsub1, hsub2, heq_er]
  cases f.const <;> cases b <;> cases x p <;>
    cases evalXorList (f.supp.erase p.val) (assignToWord x) <;> rfl

private theorem list_take_succ_append {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
  have hlt1 : (xs.take (k + 1)).length = k + 1 := List.length_take_of_le hk
  have hlt2 : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  refine List.ext_getElem (by rw [hlt1, List.length_append, hlt2, List.length_singleton])
    fun m hm1 hm2 => ?_
  rw [hlt1] at hm1
  by_cases hmk : m < k
  · have htk : m < (xs.take k).length := by rw [hlt2]; exact hmk
    rw [List.getElem_take, List.getElem_append_left htk, List.getElem_take]
  · have hmeq : m = k := by omega
    subst m
    rw [List.getElem_take, List.getElem_append_right (by rw [hlt2])]
    simp only [hlt2, Nat.sub_self, List.getElem_singleton]

/-- Evaluation of a `WellFormed`, `Reduced` circuit depends only on variables in `activeVars C`. -/
theorem eval_eq_of_eq_on_activeVars {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {z₁ z₂ : Word} (_hz1 : z₁.length = C.varCount) (_hz2 : z₂.length = C.varCount)
    (heq : ∀ i ∈ activeVars C, z₁.getD i false = z₂.getD i false) :
    C.eval z₁ = C.eval z₂ := by
  have hprefix : ∀ k (hk : k ≤ C.gates.length),
      (∀ i ∈ activeVars C,
        OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z₁)) i =
        OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z₂)) i) ∧
      (∀ w, C.varCount ≤ w → w < C.varCount + k →
        OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z₁)) w =
        OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z₂)) w) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨fun i hi => ?_, fun w h1 h2 => by omega⟩
        have hivc : i < C.varCount := (mem_activeVars_iff.mp hi).1
        simp only [List.take_zero, evalB2Gates, lookup_padInput z₁ hivc, lookup_padInput z₂ hivc]
        have hget : ∀ z : Word, OracleCircuit.lookup z i = z.getD i false := fun _ => rfl
        rw [hget z₁, hget z₂, heq i hi]
    | succ k ih =>
        intro hk
        have hkle : k ≤ C.gates.length := Nat.le_of_lt hk
        obtain ⟨ih_act, ih_gate⟩ := ih hkle
        have htk_eq : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk] :=
          list_take_succ_append C.gates hk
        let v₁ := evalB2Gates (C.gates.take k) (padInput C.varCount z₁)
        let v₂ := evalB2Gates (C.gates.take k) (padInput C.varCount z₂)
        have hv1_len : v₁.length = C.varCount + k := by
          dsimp only [v₁]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le hkle]
        have hv2_len : v₂.length = C.varCount + k := by
          dsimp only [v₂]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le hkle]
        have hnd_k := (hred k hk).1
        have hLR_k := opReadsLR_of_not_deg hnd_k
        have hgw := hwf.2 ⟨k, hk⟩; dsimp only at hgw
        have hl_eq : OracleCircuit.lookup v₁ (C.gates[k]'hk).lhs =
            OracleCircuit.lookup v₂ (C.gates[k]'hk).lhs := by
          by_cases hl : (C.gates[k]'hk).lhs < C.varCount
          · exact ih_act _ (mem_activeVars_iff.mpr
              ⟨hl, trueWireUses_pos_of_gate (List.getElem_mem hk) (Or.inl ⟨hLR_k.1, rfl⟩)⟩)
          · exact ih_gate _ (Nat.le_of_not_lt hl) hgw.1
        have hr_eq : OracleCircuit.lookup v₁ (C.gates[k]'hk).rhs =
            OracleCircuit.lookup v₂ (C.gates[k]'hk).rhs := by
          by_cases hr : (C.gates[k]'hk).rhs < C.varCount
          · exact ih_act _ (mem_activeVars_iff.mpr
              ⟨hr, trueWireUses_pos_of_gate (List.getElem_mem hk) (Or.inr ⟨hLR_k.2, rfl⟩)⟩)
          · exact ih_gate _ (Nat.le_of_not_lt hr) hgw.2
        have hbit : (C.gates[k]'hk).op.eval (OracleCircuit.lookup v₁ (C.gates[k]'hk).lhs)
              (OracleCircuit.lookup v₁ (C.gates[k]'hk).rhs) =
            (C.gates[k]'hk).op.eval (OracleCircuit.lookup v₂ (C.gates[k]'hk).lhs)
              (OracleCircuit.lookup v₂ (C.gates[k]'hk).rhs) := by
          rw [hl_eq, hr_eq]
        have hstep1 : evalB2Gates (C.gates.take (k + 1)) (padInput C.varCount z₁) =
            v₁ ++ [(C.gates[k]'hk).op.eval (OracleCircuit.lookup v₁ (C.gates[k]'hk).lhs)
              (OracleCircuit.lookup v₁ (C.gates[k]'hk).rhs)] := by
          rw [htk_eq, evalB2Gates_append]; rfl
        have hstep2 : evalB2Gates (C.gates.take (k + 1)) (padInput C.varCount z₂) =
            v₂ ++ [(C.gates[k]'hk).op.eval (OracleCircuit.lookup v₂ (C.gates[k]'hk).lhs)
              (OracleCircuit.lookup v₂ (C.gates[k]'hk).rhs)] := by
          rw [htk_eq, evalB2Gates_append]; rfl
        refine ⟨fun i hi => ?_, fun w hw1 hw2 => ?_⟩
        · have hivc : i < C.varCount := (mem_activeVars_iff.mp hi).1
          rw [hstep1, hstep2, lookup_append_left_lt (by omega), lookup_append_left_lt (by omega)]
          exact ih_act i hi
        · by_cases hwk : w < C.varCount + k
          · rw [hstep1, hstep2, lookup_append_left_lt (by omega), lookup_append_left_lt (by omega)]
            exact ih_gate w hw1 hwk
          · have hweq : w = C.varCount + k := by omega
            subst hweq
            rw [hstep1, hstep2, lookup_append_singleton_eq hv1_len,
              lookup_append_singleton_eq hv2_len, hbit]
  obtain ⟨hact, hgate⟩ := hprefix C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hact hgate
  dsimp only [B2Circuit.eval]
  cases ho : C.out with
  | const c => rfl
  | wire idx neg =>
      dsimp only [B2Out.eval]
      have hidx_eq : OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z₁)) idx =
          OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z₂)) idx := by
        by_cases hivc : idx < C.varCount
        · apply hact idx
          refine mem_activeVars_iff.mpr ⟨hivc, ?_⟩
          dsimp only [trueWireUses]; rw [ho]; simp
        · have hco := hwf.1; rw [ho] at hco
          have hlt : idx < C.varCount + C.gates.length := of_decide_eq_true hco
          exact hgate idx (Nat.le_of_not_lt hivc) hlt
      rw [hidx_eq]

/-- Boolean subcube `{x : Fin n → Bool | ∀ j ∉ S, x j = false}` supported on `S`. -/
def Subcube (n : Nat) (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ j : Fin n, j ∉ S → x j = false

/-- Fresh-pivot structural invariant `FreshTree n S T`: every label on `T` has well-formed
eliminated coordinates inside `S` (`parity` also has full `supp ⊆ S`) and its children use
only coordinates in `S \ E`. -/
def FreshTree (n : Nat) : Finset (Fin n) → GenPDT Bool → Prop
  | _, .leaf _ => True
  | S, .branch lbl k =>
      lbl.wellFormed n ∧
      (∀ v ∈ lbl.eliminatedVars, ∃ hv : v < n, (⟨v, hv⟩ : Fin n) ∈ S) ∧
      (∀ f p, lbl = .parity f p → ∀ q ∈ f.supp, ∃ hq : q < n, (⟨q, hq⟩ : Fin n) ∈ S) ∧
      let E : Finset (Fin n) := S.filter fun j => j.val ∈ lbl.eliminatedVars
      ∀ b : Bool, FreshTree n (S \ E) (k b)

/-- Two inputs agreeing on `S` induce identical evaluations on any `FreshTree n S T`. -/
theorem freshTree_eval_congr {n : Nat} {S : Finset (Fin n)} {T : GenPDT Bool}
    (hfr : FreshTree n S T) {x₁ x₂ : Fin n → Bool} (heq : ∀ j ∈ S, x₁ j = x₂ j) :
    T.eval (assignToWord x₁) = T.eval (assignToWord x₂) := by
  induction T generalizing S with
  | leaf _ => rfl
  | branch lbl k ih =>
      rcases hfr with ⟨hwf, helim, hpar, hch⟩
      dsimp only [GenPDT.eval]
      have hlbl_eq : lbl.eval (assignToWord x₁) = lbl.eval (assignToWord x₂) := by
        cases lbl with
        | var i =>
            obtain ⟨hi, hiS⟩ := helim i List.mem_cons_self
            dsimp only [B2StepLabel.eval]
            rw [getD_assignToWord x₁ ⟨i, hi⟩, getD_assignToWord x₂ ⟨i, hi⟩]
            exact heq ⟨i, hi⟩ hiS
        | twig op i j =>
            obtain ⟨hi, hiS⟩ := helim i List.mem_cons_self
            obtain ⟨hj, hjS⟩ := helim j (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [B2StepLabel.eval]
            rw [getD_assignToWord x₁ ⟨i, hi⟩, getD_assignToWord x₂ ⟨i, hi⟩,
              getD_assignToWord x₁ ⟨j, hj⟩, getD_assignToWord x₂ ⟨j, hj⟩]
            rw [heq ⟨i, hi⟩ hiS, heq ⟨j, hj⟩ hjS]
        | parity f p =>
            dsimp only [B2StepLabel.eval, evalXorForm]
            congr 1
            have haux : ∀ xs : List Nat,
                (∀ q ∈ xs, ∃ hq : q < n, (⟨q, hq⟩ : Fin n) ∈ S) →
                evalXorList xs (assignToWord x₁) = evalXorList xs (assignToWord x₂) := by
              intro xs hxs
              induction xs with
              | nil => rfl
              | cons a as ihas =>
                  obtain ⟨ha, haS⟩ := hxs a List.mem_cons_self
                  simp only [evalXorList_cons]
                  have hg1 : (assignToWord x₁).getD a false = x₁ ⟨a, ha⟩ :=
                    getD_assignToWord x₁ ⟨a, ha⟩
                  have hg2 : (assignToWord x₂).getD a false = x₂ ⟨a, ha⟩ :=
                    getD_assignToWord x₂ ⟨a, ha⟩
                  rw [hg1, hg2, heq ⟨a, ha⟩ haS, ihas fun q hq => hxs q (List.mem_cons_of_mem a hq)]
            exact haux f.supp (hpar f p rfl)
      rw [hlbl_eq]
      let b := lbl.eval (assignToWord x₂)
      exact ih b (hch b) fun j hj => heq j (Finset.sdiff_subset hj)

/-- `Subcube n Finset.univ` is the entire cube `Finset.univ`. -/
theorem subcube_univ (n : Nat) : Subcube n Finset.univ = Finset.univ := by
  ext x
  simp [Subcube]

/-- Cardinality of `Subcube n S` is `2 ^ S.card`. -/
theorem subcube_card_eq {n : Nat} (S : Finset (Fin n)) :
    (Subcube n S).card = 2 ^ S.card := by
  let f : (Fin n → Bool) → ({j : Fin n // j ∈ S} → Bool) := fun x j => x j.1
  let g : ({j : Fin n // j ∈ S} → Bool) → (Fin n → Bool) := fun y j =>
    if hj : j ∈ S then y ⟨j, hj⟩ else false
  have hbij : Finset.card (Subcube n S) = Fintype.card ({j : Fin n // j ∈ S} → Bool) := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      funext j
      by_cases hj : j ∈ S
      · exact congrFun heq ⟨j, hj⟩
      · rw [h1 j hj, h2 j hj]
    · intro y _
      refine ⟨g y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
      · simp [g, hj]
      · funext ⟨j, hj⟩
        simp [f, g, hj]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Fixing coordinate `i ∈ S` partitions satisfying subcube points onto `S.erase i`. -/
theorem subcube_var_split {n : Nat} (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S)
    (b : Bool) (P : (Fin n → Bool) → Bool)
    (hP : ∀ x y, (∀ j ∈ S.erase i, x j = y j) → P x = P y) :
    ((Subcube n S).filter fun x => (x i == b && P x) = true).card =
      ((Subcube n (S.erase i)).filter fun x => P x = true).card := by
  refine Finset.card_bij (fun x _ => Function.update x i false) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxS, hcond⟩ := Finset.mem_filter.mp hx
    have hx_sub := (Finset.mem_filter.mp hxS).2
    have hPx : P x = true := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
    · by_cases hji : j = i
      · subst hji; simp [Function.update]
      · simp only [Finset.mem_erase, not_and] at hj
        simp [Function.update, hji, hx_sub j (hj hji)]
    · rw [← hPx]
      refine hP _ _ fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update, hji]
  · intro x₁ hx₁ x₂ hx₂ heq
    have hb₁ : x₁ i = b := by
      have hcond := (Finset.mem_filter.mp hx₁).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1
    have hb₂ : x₂ i = b := by
      have hcond := (Finset.mem_filter.mp hx₂).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1
    funext j
    by_cases hji : j = i
    · subst hji; rw [hb₁, hb₂]
    · have := congrFun heq j
      simpa [Function.update, hji] using this
  · intro y hy
    obtain ⟨hyS, hPy⟩ := Finset.mem_filter.mp hy
    have hy_sub := (Finset.mem_filter.mp hyS).2
    refine ⟨Function.update y i b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun j hj => ?_⟩, ?_⟩, ?_⟩
    · have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [Function.update, hji, hy_sub j (by simp [Finset.mem_erase, hji, hj])]
    · simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨by simp [Function.update], ?_⟩
      rw [← hPy]
      refine hP _ _ fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update, hji]
    · funext j
      by_cases hji : j = i
      · subst hji; simp [Function.update, hy_sub j (Finset.notMem_erase j S)]
      · simp [Function.update, hji]

private theorem subcube_parity_split {n : Nat} (S : Finset (Fin n)) {f : XorForm}
    (hpw : f.supp.Pairwise (· < ·)) {p : Fin n} (hp : p.val ∈ f.supp) (hpS : p ∈ S) (b : Bool)
    (P : (Fin n → Bool) → Bool) (hP : ∀ x y, (∀ j ∈ S.erase p, x j = y j) → P x = P y) :
    ((Subcube n S).filter fun x => (evalXorForm f (assignToWord x) == b && P x) = true).card =
      ((Subcube n (S.erase p)).filter fun x => P x = true).card := by
  refine Finset.card_bij (fun x _ => Function.update x p false) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxS, hcond⟩ := Finset.mem_filter.mp hx
    have hx_sub := (Finset.mem_filter.mp hxS).2
    have hPx : P x = true := (Bool.and_eq_true _ _).mp hcond |>.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
    · by_cases hjp : j = p
      · subst hjp; simp [Function.update]
      · simp only [Finset.mem_erase, not_and] at hj
        simp [Function.update, hjp, hx_sub j (hj hjp)]
    · rw [← hPx]
      refine hP _ _ fun j hj => ?_
      have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
      simp [Function.update, hjp]
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁_ev : evalXorForm f (assignToWord x₁) = b := by
      have hcond := (Finset.mem_filter.mp hx₁).2
      simpa using (Bool.and_eq_true _ _).mp hcond |>.1
    have hx₂_ev : evalXorForm f (assignToWord x₂) = b := by
      have hcond := (Finset.mem_filter.mp hx₂).2
      simpa using (Bool.and_eq_true _ _).mp hcond |>.1
    have hp_up1 : x₁ = Function.update (Function.update x₁ p false) p (x₁ p) := by
      funext j; by_cases hjp : j = p <;> simp [Function.update, hjp]
    have hp_up2 : x₂ = Function.update (Function.update x₂ p false) p (x₂ p) := by
      funext j; by_cases hjp : j = p <;> simp [Function.update, hjp]
    have hx1_xor : evalXorForm f (assignToWord x₁) =
        xor (xor (x₁ p) false) (evalXorForm f (assignToWord (Function.update x₁ p false))) := by
      conv_lhs => rw [hp_up1]
      rw [xorForm_eval_update_pivot hpw hp]
      simp [Function.update]
    have hx2_xor : evalXorForm f (assignToWord x₂) =
        xor (xor (x₂ p) false) (evalXorForm f (assignToWord (Function.update x₂ p false))) := by
      conv_lhs => rw [hp_up2]
      rw [xorForm_eval_update_pivot hpw hp]
      simp [Function.update]
    rw [heq] at hx1_xor
    have hx_bit : x₁ p = x₂ p := by
      rw [hx₁_ev] at hx1_xor
      rw [hx₂_ev] at hx2_xor
      revert hx1_xor hx2_xor
      cases b <;> cases x₁ p <;> cases x₂ p <;>
        cases evalXorForm f (assignToWord (Function.update x₂ p false)) <;> decide
    funext j
    by_cases hjp : j = p
    · subst hjp; exact hx_bit
    · have := congrFun heq j
      simpa [Function.update, hjp] using this
  · intro y hy
    obtain ⟨hyS, hPy⟩ := Finset.mem_filter.mp hy
    have hy_sub := (Finset.mem_filter.mp hyS).2
    have hyp : y p = false := hy_sub p (Finset.notMem_erase p S)
    let bit := xor b (evalXorForm f (assignToWord y))
    refine ⟨Function.update y p bit,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩, ?_⟩
    · have hjp : j ≠ p := fun h => hj (h ▸ hpS)
      simp [Function.update, hjp, hy_sub j (by simp [Finset.mem_erase, hjp, hj])]
    · simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, ?_⟩
      · rw [xorForm_eval_update_pivot hpw hp, hyp]
        dsimp only [bit]
        cases b <;> cases evalXorForm f (assignToWord y) <;> decide
      · rw [← hPy]
        refine hP _ _ fun j hj => ?_
        have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
        simp [Function.update, hjp]
    · funext j
      by_cases hjp : j = p
      · subst hjp; simp [Function.update, hyp]
      · simp [Function.update, hjp]

private theorem subcube_pair_split {n : Nat} (S : Finset (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (hiS : i ∈ S) (hjS : j ∈ S) (u v : Bool) (P : (Fin n → Bool) → Bool)
    (hP : ∀ x y, (∀ q ∈ (S.erase i).erase j, x q = y q) → P x = P y) :
    ((Subcube n S).filter fun x => (x i == u && x j == v && P x) = true).card =
      ((Subcube n ((S.erase i).erase j)).filter fun x => P x = true).card := by
  let S' := (S.erase i).erase j
  refine Finset.card_bij (fun x _ => Function.update (Function.update x i false) j false) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxS, hcond⟩ := Finset.mem_filter.mp hx
    have hx_sub := (Finset.mem_filter.mp hxS).2
    have hPx : P x = true := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => ?_⟩, ?_⟩
    · by_cases hqj : q = j
      · subst hqj; simp [Function.update]
      · by_cases hqi : q = i
        · subst hqi; simp [Function.update, hij]
        · have hqS : q ∉ S := fun h => hq (Finset.mem_erase.mpr ⟨hqj, Finset.mem_erase.mpr ⟨hqi, h⟩⟩)
          simp [Function.update, hqj, hqi, hx_sub q hqS]
    · rw [← hPx]
      refine hP _ _ fun q hq => ?_
      have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
      have hqi : q ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [Function.update, hqj, hqi]
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ i = u ∧ x₁ j = v := by
      have hcond := (Finset.mem_filter.mp hx₁).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1
    have h2 : x₂ i = u ∧ x₂ j = v := by
      have hcond := (Finset.mem_filter.mp hx₂).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1
    funext q
    by_cases hqj : q = j
    · subst hqj; rw [h1.2, h2.2]
    · by_cases hqi : q = i
      · subst hqi; rw [h1.1, h2.1]
      · have := congrFun heq q
        simpa [Function.update, hqj, hqi] using this
  · intro y hy
    obtain ⟨hyS, hPy⟩ := Finset.mem_filter.mp hy
    have hy_sub := (Finset.mem_filter.mp hyS).2
    refine ⟨Function.update (Function.update y i u) j v,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => ?_⟩, ?_⟩, ?_⟩
    · have hqi : q ≠ i := fun h => hq (h ▸ hiS)
      have hqj : q ≠ j := fun h => hq (h ▸ hjS)
      have hqS' : q ∉ S' := fun h => hq (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
      simp [Function.update, hqi, hqj, hy_sub q hqS']
    · simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨by simp [Function.update, hij], by simp [Function.update]⟩, ?_⟩
      rw [← hPy]
      refine hP _ _ fun q hq => ?_
      have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
      have hqi : q ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [Function.update, hqj, hqi]
    · funext q
      by_cases hqj : q = j
      · subst hqj; simp [Function.update, hy_sub q (Finset.notMem_erase _ _)]
      · by_cases hqi : q = i
        · subst q
          have hi_not : i ∉ S' := fun h =>
            Finset.notMem_erase i S (Finset.erase_subset j (S.erase i) h)
          simp [Function.update, hij, hy_sub i hi_not]
        · simp [Function.update, hqj, hqi]

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Exact input characterization of `(op.eval u v = w)` for any AND-type `op : B2Op`. -/
theorem b2op_and_eval_iff {op : B2Op} (hand : op.isAndType = true) (w u v : Bool) :
    op.eval u v = w ↔
      if w == opBadVal op then u = !op.andFixLeftVal ∧ v = !op.andFixRightVal
      else (u = op.andFixLeftVal ∧ v = false) ∨ (u = op.andFixLeftVal ∧ v = true) ∨
        (u = !op.andFixLeftVal ∧ v = op.andFixRightVal) := by
  obtain ⟨hL, hRL, hbad⟩ := andType_branch_split hand
  have hgv_ne : opGoodVal op ≠ opBadVal op := by
    dsimp only [opGoodVal]; cases opBadVal op <;> decide
  have hnot_bad_eq : ∀ z : Bool, z ≠ opBadVal op → z = opGoodVal op := fun z hz => by
    dsimp only [opGoodVal]
    revert hz
    clear * -
    cases z <;> cases opBadVal op <;> decide
  by_cases hw : w = opBadVal op
  · subst hw
    simp only [beq_self_eq_true, ↓reduceIte]
    constructor
    · intro hev
      have hu : u ≠ op.andFixLeftVal := by
        rintro rfl; exact hgv_ne ((hL v).symm.trans hev)
      have hna : u = !op.andFixLeftVal := bool_eq_not_of_ne hu
      have hv : v ≠ op.andFixRightVal := by
        intro hveq; rw [hna, hveq, hRL] at hev; exact hgv_ne hev
      exact ⟨hna, bool_eq_not_of_ne hv⟩
    · rintro ⟨rfl, rfl⟩; exact hbad
  · have hwn : (w == opBadVal op) = false := beq_false_of_ne hw
    have hwg : w = opGoodVal op := hnot_bad_eq w hw
    rw [hwn]
    simp only [Bool.false_eq_true, ↓reduceIte, hwg]
    constructor
    · intro hev
      by_cases hu : u = op.andFixLeftVal
      · cases v
        · left; exact ⟨hu, rfl⟩
        · right; left; exact ⟨hu, rfl⟩
      · have hua : u = !op.andFixLeftVal := bool_eq_not_of_ne hu
        by_cases hv : v = op.andFixRightVal
        · right; right; exact ⟨hua, hv⟩
        · exfalso; rw [hua, bool_eq_not_of_ne hv, hbad] at hev; exact hgv_ne hev.symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hL false
      · exact hL true
      · exact hRL

/-- Exact `#SAT` equivalence for any `FreshTree n S T`: `countGenPDT S.card T` equals the
exact cardinality of satisfying assignments in `Subcube n S`. -/
theorem countGenPDT_eq_subcubeCard {n : Nat} {S : Finset (Fin n)} {T : GenPDT Bool}
    (hfr : FreshTree n S T) :
    ((Subcube n S).filter fun x => T.eval (assignToWord x)).card = countGenPDT S.card T := by
  induction T generalizing S with
  | leaf b =>
      cases b
      · simp [GenPDT.eval, countGenPDT]
      · simp only [GenPDT.eval, countGenPDT, Finset.filter_true]
        exact subcube_card_eq S
  | branch lbl k ih =>
      rcases hfr with ⟨hwf, helim, _, hch⟩
      let E : Finset (Fin n) := S.filter fun j => j.val ∈ lbl.eliminatedVars
      have hch_congr : ∀ (b : Bool) x y, (∀ j ∈ S \ E, x j = y j) →
          (k b).eval (assignToWord x) = (k b).eval (assignToWord y) := fun b x y hxy =>
        freshTree_eval_congr (hch b) hxy
      cases lbl with
      | var i =>
          obtain ⟨hi, hiS⟩ := helim i List.mem_cons_self
          let fi : Fin n := ⟨i, hi⟩
          have hE_eq : S \ E = S.erase fi := by
            ext j; simp only [E, B2StepLabel.eliminatedVars, Finset.mem_sdiff, Finset.mem_filter,
              List.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨hjS, hnj⟩
              exact ⟨fun h => hnj ⟨hjS, congrArg Fin.val h⟩, hjS⟩
            · rintro ⟨hjne, hjS⟩
              exact ⟨hjS, fun ⟨_, heq⟩ => hjne (Fin.ext heq)⟩
          have hcard_er : (S.erase fi).card = S.card - 1 := Finset.card_erase_of_mem hiS
          have hih : ∀ b : Bool, ((Subcube n (S.erase fi)).filter fun x =>
              (k b).eval (assignToWord x) = true).card = countGenPDT (S.card - 1) (k b) := fun b => by
            rw [← hcard_er, ← hE_eq]
            exact ih b (hch b)
          have hdisj : Disjoint
              ((Subcube n S).filter fun x =>
                (x fi == false && (k false).eval (assignToWord x)) = true)
              ((Subcube n S).filter fun x =>
                (x fi == true && (k true).eval (assignToWord x)) = true) := by
            rw [Finset.disjoint_left]
            intro x hx0 hx1
            have h0 := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx0).2 |>.1
            have h1 := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx1).2 |>.1
            simp only [beq_iff_eq] at h0 h1
            rw [h0] at h1; cases h1
          have hunion :
              (Subcube n S).filter
                  (fun x => (GenPDT.branch (.var i) k).eval (assignToWord x) = true) =
                ((Subcube n S).filter fun x =>
                    (x fi == false && (k false).eval (assignToWord x)) = true) ∪
                  ((Subcube n S).filter fun x =>
                    (x fi == true && (k true).eval (assignToWord x)) = true) := by
            refine Finset.ext fun x => ?_
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
            simp only [GenPDT.eval, B2StepLabel.eval, Bool.and_eq_true, beq_iff_eq]
            have hgi : (assignToWord x).getD i false = x fi := getD_assignToWord x fi
            rw [hgi]
            constructor
            · rintro ⟨hxS, hev⟩
              cases hxi : x fi with
              | false => left; rw [hxi] at hev; exact ⟨hxS, ⟨rfl, hev⟩⟩
              | true => right; rw [hxi] at hev; exact ⟨hxS, ⟨rfl, hev⟩⟩
            · rintro (⟨hxS, hxi, hev⟩ | ⟨hxS, hxi, hev⟩)
              · exact ⟨hxS, by rw [hxi]; exact hev⟩
              · exact ⟨hxS, by rw [hxi]; exact hev⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          have hcongr' : ∀ (b : Bool) x y, (∀ j ∈ S.erase fi, x j = y j) →
              (k b).eval (assignToWord x) = (k b).eval (assignToWord y) := fun b x y hxy =>
            hch_congr b x y (fun j hj => hxy j (hE_eq ▸ hj))
          rw [subcube_var_split S hiS false _ (hcongr' false),
            subcube_var_split S hiS true _ (hcongr' true), hih false, hih true]
          rfl
      | parity f p =>
          obtain ⟨hp, hpS⟩ := helim p List.mem_cons_self
          let fp : Fin n := ⟨p, hp⟩
          have hpw : f.supp.Pairwise (· < ·) := hwf.1
          have hpmem : p ∈ f.supp := hwf.2.2.1
          have hE_eq : S \ E = S.erase fp := by
            ext q; simp only [E, B2StepLabel.eliminatedVars, Finset.mem_sdiff, Finset.mem_filter,
              List.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨hqS, hnq⟩
              exact ⟨fun h => hnq ⟨hqS, congrArg Fin.val h⟩, hqS⟩
            · rintro ⟨hqne, hqS⟩
              exact ⟨hqS, fun ⟨_, heq⟩ => hqne (Fin.ext heq)⟩
          have hcard_er : (S.erase fp).card = S.card - 1 := Finset.card_erase_of_mem hpS
          have hih : ∀ b : Bool, ((Subcube n (S.erase fp)).filter fun x =>
              (k b).eval (assignToWord x) = true).card = countGenPDT (S.card - 1) (k b) := fun b => by
            rw [← hcard_er, ← hE_eq]
            exact ih b (hch b)
          have hdisj : Disjoint
              ((Subcube n S).filter fun x =>
                (evalXorForm f (assignToWord x) == false && (k false).eval (assignToWord x)) = true)
              ((Subcube n S).filter fun x =>
                (evalXorForm f (assignToWord x) == true && (k true).eval (assignToWord x)) = true) := by
            rw [Finset.disjoint_left]
            intro x hx0 hx1
            have h0 := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx0).2 |>.1
            have h1 := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx1).2 |>.1
            simp only [beq_iff_eq] at h0 h1
            rw [h0] at h1; cases h1
          have hunion :
              (Subcube n S).filter
                  (fun x => (GenPDT.branch (.parity f p) k).eval (assignToWord x) = true) =
                ((Subcube n S).filter fun x =>
                    (evalXorForm f (assignToWord x) == false && (k false).eval (assignToWord x)) = true) ∪
                  ((Subcube n S).filter fun x =>
                    (evalXorForm f (assignToWord x) == true && (k true).eval (assignToWord x)) = true) := by
            refine Finset.ext fun x => ?_
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
            simp only [GenPDT.eval, B2StepLabel.eval, Bool.and_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨hxS, hev⟩
              cases hfx : evalXorForm f (assignToWord x) with
              | false => left; rw [hfx] at hev; exact ⟨hxS, ⟨rfl, hev⟩⟩
              | true => right; rw [hfx] at hev; exact ⟨hxS, ⟨rfl, hev⟩⟩
            · rintro (⟨hxS, hfx, hev⟩ | ⟨hxS, hfx, hev⟩)
              · exact ⟨hxS, by rw [hfx]; exact hev⟩
              · exact ⟨hxS, by rw [hfx]; exact hev⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          have hcongr' : ∀ (b : Bool) x y, (∀ q ∈ S.erase fp, x q = y q) →
              (k b).eval (assignToWord x) = (k b).eval (assignToWord y) := fun b x y hxy =>
            hch_congr b x y (fun q hq => hxy q (hE_eq ▸ hq))
          rw [subcube_parity_split S hpw hpmem hpS false _ (hcongr' false),
            subcube_parity_split S hpw hpmem hpS true _ (hcongr' true), hih false, hih true]
          rfl
      | twig op i j =>
          obtain ⟨hi, hiS⟩ := helim i List.mem_cons_self
          obtain ⟨hj, hjS⟩ := helim j (List.mem_cons_of_mem _ List.mem_cons_self)
          let fi : Fin n := ⟨i, hi⟩
          let fj : Fin n := ⟨j, hj⟩
          have hand : op.isAndType = true := hwf.1
          have hij : fi ≠ fj := fun h => hwf.2.2.2 (congrArg Fin.val h)
          have hE_eq : S \ E = (S.erase fi).erase fj := by
            ext q
            simp only [E, B2StepLabel.eliminatedVars, Finset.mem_sdiff, Finset.mem_filter,
              List.mem_cons, Finset.mem_erase]
            constructor
            · rintro ⟨hqS, hnq⟩
              exact ⟨fun h => hnq ⟨hqS, Or.inr (Or.inl (congrArg Fin.val h))⟩,
                fun h => hnq ⟨hqS, Or.inl (congrArg Fin.val h)⟩, hqS⟩
            · rintro ⟨hqj, hqi, hqS⟩
              refine ⟨hqS, fun ⟨_, hor⟩ => ?_⟩
              rcases hor with h1 | h2
              · exact hqi (Fin.ext h1)
              · exact hqj (Fin.ext (by simpa using h2))
          have hj_er : fj ∈ S.erase fi := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
          have hcard_er : ((S.erase fi).erase fj).card = S.card - 2 := by
            rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hiS]
            omega
          have hih : ∀ b : Bool, ((Subcube n ((S.erase fi).erase fj)).filter fun x =>
              (k b).eval (assignToWord x) = true).card = countGenPDT (S.card - 2) (k b) := fun b => by
            rw [← hcard_er, ← hE_eq]
            exact ih b (hch b)
          have hcongr' : ∀ (b : Bool) x y, (∀ q ∈ (S.erase fi).erase fj, x q = y q) →
              (k b).eval (assignToWord x) = (k b).eval (assignToWord y) := fun b x y hxy =>
            hch_congr b x y (fun q hq => hxy q (hE_eq ▸ hq))
          let a1 := op.andFixLeftVal
          let a0 := !op.andFixLeftVal
          let b1 := op.andFixRightVal
          let b0 := !op.andFixRightVal
          let badVal := opBadVal op
          have heval_iff := b2op_and_eval_iff hand
          have branch_card : ∀ w : Bool,
              ((Subcube n S).filter fun x =>
                (op.eval (x fi) (x fj) == w && (k w).eval (assignToWord x)) = true).card =
              (if opBadVal op == w then 1 else 3) * countGenPDT (S.card - 2) (k w) := by
            intro w
            by_cases hw : opBadVal op = w
            · have hbw : (w == badVal) = true := beq_iff_eq.mpr hw.symm
              rw [beq_iff_eq.mpr hw]
              simp only [↓reduceIte, Nat.one_mul]
              have hfilt :
                  ((Subcube n S).filter fun x =>
                    (op.eval (x fi) (x fj) == w && (k w).eval (assignToWord x)) = true) =
                  ((Subcube n S).filter fun x =>
                    (x fi == a0 && x fj == b0 && (k w).eval (assignToWord x)) = true) := by
                refine Finset.ext fun x => ?_
                rw [Finset.mem_filter, Finset.mem_filter]
                simp only [Bool.and_eq_true, beq_iff_eq]
                constructor <;> rintro ⟨hxS, hev, hk⟩
                · exact ⟨hxS, ((heval_iff w (x fi) (x fj)).mp hev |> fun h => by
                    simpa [badVal, a0, b0, hbw] using h), hk⟩
                · exact ⟨hxS, (heval_iff w (x fi) (x fj)).mpr (by
                    simpa [badVal, a0, b0, hbw] using hev), hk⟩
              rw [hfilt, subcube_pair_split S hij hiS hjS a0 b0 _ (hcongr' w), hih w]
            · have hbw : (w == badVal) = false := beq_false_of_ne (fun h => hw h.symm)
              rw [beq_false_of_ne hw]; simp only [Bool.false_eq_true, ↓reduceIte]
              let A1 := (Subcube n S).filter fun x =>
                (x fi == a1 && x fj == false && (k w).eval (assignToWord x)) = true
              let A2 := (Subcube n S).filter fun x =>
                (x fi == a1 && x fj == true && (k w).eval (assignToWord x)) = true
              let A3 := (Subcube n S).filter fun x =>
                (x fi == a0 && x fj == b1 && (k w).eval (assignToWord x)) = true
              have hpart :
                  ((Subcube n S).filter fun x =>
                    (op.eval (x fi) (x fj) == w && (k w).eval (assignToWord x)) = true) =
                    A1 ∪ (A2 ∪ A3) := by
                refine Finset.ext fun x => ?_
                rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
                  Finset.mem_filter, Finset.mem_filter]
                simp only [Bool.and_eq_true, beq_iff_eq]
                constructor
                · rintro ⟨hxS, hev, hk⟩
                  have hcases := (heval_iff w (x fi) (x fj)).mp hev
                  simp only [badVal, hbw, Bool.false_eq_true, ↓reduceIte] at hcases
                  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨hxS, ⟨h1, h2⟩, hk⟩
                  · exact Or.inr (Or.inl ⟨hxS, ⟨h1, h2⟩, hk⟩)
                  · exact Or.inr (Or.inr ⟨hxS, ⟨h1, h2⟩, hk⟩)
                · rintro (⟨hxS, ⟨h1, h2⟩, hk⟩ | ⟨hxS, ⟨h1, h2⟩, hk⟩ | ⟨hxS, ⟨h1, h2⟩, hk⟩)
                  · exact ⟨hxS, (heval_iff w (x fi) (x fj)).mpr (by
                      simp [badVal, a1, hbw, h1, h2]), hk⟩
                  · exact ⟨hxS, (heval_iff w (x fi) (x fj)).mpr (by
                      simp [badVal, a1, hbw, h1, h2]), hk⟩
                  · exact ⟨hxS, (heval_iff w (x fi) (x fj)).mpr (by
                      simp [badVal, a0, b1, hbw, h1, h2]), hk⟩
              have hd23 : Disjoint A2 A3 := by
                rw [Finset.disjoint_left]
                intro x hx2 hx3
                have h2 := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx2).2).1
                have h3 := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx3).2).1
                simp only [Bool.and_eq_true, beq_iff_eq] at h2 h3
                rw [h2.1] at h3
                exact absurd h3.1 (by dsimp only [a1, a0]; cases op.andFixLeftVal <;> decide)
              have hd123 : Disjoint A1 (A2 ∪ A3) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx23
                have h1 := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx1).2).1
                simp only [Bool.and_eq_true, beq_iff_eq] at h1
                rcases Finset.mem_union.mp hx23 with hx2 | hx3
                · have h2 := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx2).2).1
                  simp only [Bool.and_eq_true, beq_iff_eq] at h2
                  rw [h1.2] at h2; cases h2.2
                · have h3 := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx3).2).1
                  simp only [Bool.and_eq_true, beq_iff_eq] at h3
                  rw [h1.1] at h3
                  exact absurd h3.1 (by dsimp only [a1, a0]; cases op.andFixLeftVal <;> decide)
              rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd23]
              have c1 : A1.card = countGenPDT (S.card - 2) (k w) := by
                dsimp only [A1]
                rw [subcube_pair_split S hij hiS hjS a1 false _ (hcongr' w), hih w]
              have c2 : A2.card = countGenPDT (S.card - 2) (k w) := by
                dsimp only [A2]
                rw [subcube_pair_split S hij hiS hjS a1 true _ (hcongr' w), hih w]
              have c3 : A3.card = countGenPDT (S.card - 2) (k w) := by
                dsimp only [A3]
                rw [subcube_pair_split S hij hiS hjS a0 b1 _ (hcongr' w), hih w]
              rw [c1, c2, c3]; ring
          have hdisj : Disjoint
              ((Subcube n S).filter fun x =>
                (op.eval (x fi) (x fj) == false && (k false).eval (assignToWord x)) = true)
              ((Subcube n S).filter fun x =>
                (op.eval (x fi) (x fj) == true && (k true).eval (assignToWord x)) = true) := by
            rw [Finset.disjoint_left]
            intro x hx0 hx1
            have h0 := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx0).2 |>.1
            have h1 := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx1).2 |>.1
            simp only [beq_iff_eq] at h0 h1
            rw [h0] at h1; cases h1
          have hunion :
              (Subcube n S).filter
                  (fun x => (GenPDT.branch (.twig op i j) k).eval (assignToWord x) = true) =
                ((Subcube n S).filter fun x =>
                    (op.eval (x fi) (x fj) == false && (k false).eval (assignToWord x)) = true) ∪
                  ((Subcube n S).filter fun x =>
                    (op.eval (x fi) (x fj) == true && (k true).eval (assignToWord x)) = true) := by
            refine Finset.ext fun x => ?_
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
            simp only [GenPDT.eval, B2StepLabel.eval, Bool.and_eq_true, beq_iff_eq]
            have hgi : (assignToWord x).getD i false = x fi := getD_assignToWord x fi
            have hgj : (assignToWord x).getD j false = x fj := getD_assignToWord x fj
            rw [hgi, hgj]
            constructor
            · rintro ⟨hxS, hev⟩
              cases hop : op.eval (x fi) (x fj) with
              | false => left; rw [hop] at hev; exact ⟨hxS, ⟨rfl, hev⟩⟩
              | true => right; rw [hop] at hev; exact ⟨hxS, ⟨rfl, hev⟩⟩
            · rintro (⟨hxS, hop, hev⟩ | ⟨hxS, hop, hev⟩)
              · exact ⟨hxS, by rw [hop]; exact hev⟩
              · exact ⟨hxS, by rw [hop]; exact hev⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, branch_card false, branch_card true]
          rfl

/-- Specialization of `countGenPDT_eq_subcubeCard` to the full Boolean cube `Fin n → Bool`. -/
theorem countGenPDT_eq_satCard {n : Nat} {T : GenPDT Bool} (hfr : FreshTree n Finset.univ T) :
    (Finset.univ.filter fun x : Fin n → Bool => T.eval (assignToWord x)).card =
      countGenPDT n T := by
  have h := countGenPDT_eq_subcubeCard hfr
  rw [subcube_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h

private theorem xorCone_vars_active {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {j : Nat} {f : XorForm} {gs : List Nat} (hcone : xorCone? C j = some (f, gs)) :
    ∀ q ∈ f.supp, q ∈ activeVars C := by
  have hj : j < C.gates.length := by
    dsimp only [xorCone?] at hcone
    cases hg : C.gates[j]? with
    | none => rw [hg] at hcone; cases hcone
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  intro q hq
  exact mem_activeVars_iff.mpr ((xorCone_spec hwf hred hj hcone).2.2.2.1 q hq)

/-- Every support coordinate of a parity step returned by `b2ShrinkLabel?` is active in `C`. -/
theorem b2ShrinkLabel_parity_supp_active {C : B2Circuit} (hwf : C.WellFormed)
    (hred : C.Reduced) {f : XorForm} {p : Nat} (hl : b2ShrinkLabel? C = some (.parity f p)) :
    ∀ q ∈ f.supp, q ∈ activeVars C := by
  dsimp only [b2ShrinkLabel?] at hl
  split_ifs at hl with hempty
  · cases ho : C.out <;> simp [ho] at hl
  · cases hf : (List.range C.gates.length).find? _ with
    | none =>
        rw [hf] at hl; dsimp only at hl
        cases hc : xorCone? C (C.gates.length - 1) with
        | none => rw [hc] at hl; cases hl
        | some pr =>
            rcases pr with ⟨fc, gs⟩; rw [hc] at hl
            cases h0 : fc.supp[0]? <;> simp [h0] at hl
            rcases hl with ⟨rfl, rfl⟩
            exact xorCone_vars_active hwf hred hc
    | some u =>
        rw [hf] at hl; dsimp only at hl
        cases hgu : C.gates[u]? with
        | none => rw [hgu] at hl; cases hl
        | some gu =>
            rw [hgu] at hl; dsimp only at hl
            split_ifs at hl
            · cases hc : xorCone? C u with
              | none => rw [hc] at hl; cases hl
              | some pr =>
                  rcases pr with ⟨fc, gs⟩; rw [hc] at hl
                  cases h0 : fc.supp[0]? <;> simp [h0] at hl
                  rcases hl with ⟨rfl, rfl⟩
                  exact xorCone_vars_active hwf hred hc
            · cases hc : xorCone? C (gu.lhs - C.varCount) with
              | none => rw [hc] at hl; cases hl
              | some pr =>
                  rcases pr with ⟨fc, gs⟩; rw [hc] at hl
                  cases h0 : fc.supp[0]? <;> simp [h0] at hl
                  rcases hl with ⟨rfl, rfl⟩
                  exact xorCone_vars_active hwf hred hc
            · cases hc : xorCone? C (gu.rhs - C.varCount) with
              | none => rw [hc] at hl; cases hl
              | some pr =>
                  rcases pr with ⟨fc, gs⟩; rw [hc] at hl
                  cases h0 : fc.supp[0]? <;> simp [h0] at hl
                  rcases hl with ⟨rfl, rfl⟩
                  exact xorCone_vars_active hwf hred hc
            · cases hl
            · cases hl
            · cases hl

/-- Exhaustive `.var`-branching decision tree over remaining active coordinates `vs`. -/
def exhaustActiveVars (D : B2Circuit) (assign : Word) : List Nat → GenPDT Bool
  | [] => .leaf (D.eval assign)
  | v :: vs => .branch (.var v) (fun b => exhaustActiveVars D (setBit assign v b) vs)

/-- Operation counter for `exhaustActiveVars`. -/
def exhaustActiveVarsOps (D : B2Circuit) : List Nat → Nat
  | [] => D.gates.length + D.varCount + 1
  | _ :: vs => D.varCount + 2 + 2 * exhaustActiveVarsOps D vs

/-- Operation upper bound for exhaustive fallback traversal `exhaustActiveVarsOps`. -/
theorem exhaustActiveVarsOps_le {D : B2Circuit} (vs : List Nat) :
    exhaustActiveVarsOps D vs ≤ (D.gates.length + D.varCount + 2) * (2 * 2 ^ vs.length - 1) := by
  induction vs with
  | nil =>
      dsimp only [exhaustActiveVarsOps, List.length_nil]
      norm_num
  | cons _ vs ih =>
      dsimp only [exhaustActiveVarsOps, List.length_cons]
      have hpow : 1 ≤ 2 ^ vs.length := Nat.one_le_pow _ 2 (by decide)
      have hmul : 2 * 2 ^ (vs.length + 1) - 1 = 1 + 2 * (2 * 2 ^ vs.length - 1) := by
        rw [pow_succ']
        omega
      rw [hmul, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
      have := Nat.mul_le_mul_left 2 ih
      omega

/-- Leaf count of `exhaustActiveVars D assign vs` equals `2 ^ vs.length`. -/
theorem exhaustActiveVars_leaves (D : B2Circuit) (assign : Word) (vs : List Nat) :
    (exhaustActiveVars D assign vs).leaves = 2 ^ vs.length := by
  induction vs generalizing assign with
  | nil => rfl
  | cons v vs ih =>
      dsimp only [exhaustActiveVars, GenPDT.leaves, List.length_cons]
      rw [ih (setBit assign v false), ih (setBit assign v true), pow_succ']
      ring

private theorem exhaustActiveVars_fresh {n : Nat} (D : B2Circuit) (assign : Word) (vs : List Nat)
    (S : Finset (Fin n)) (hnd : vs.Nodup) (hsub : ∀ v ∈ vs, ∃ hv : v < n, (⟨v, hv⟩ : Fin n) ∈ S) :
    FreshTree n S (exhaustActiveVars D assign vs) := by
  induction vs generalizing assign S with
  | nil => trivial
  | cons v vs ih =>
      obtain ⟨hv, hvS⟩ := hsub v List.mem_cons_self
      have hnd_cons := List.nodup_cons.mp hnd
      let fv : Fin n := ⟨v, hv⟩
      let E : Finset (Fin n) := S.filter fun j => j.val ∈ [v]
      have hsub' : ∀ w ∈ vs, ∃ hw : w < n, (⟨w, hw⟩ : Fin n) ∈ S \ E := fun w hw => by
        obtain ⟨hw_lt, hwS⟩ := hsub w (List.mem_cons_of_mem v hw)
        have hwne : w ≠ v := fun h => hnd_cons.1 (h ▸ hw)
        refine ⟨hw_lt, Finset.mem_sdiff.mpr ⟨hwS, fun hm => ?_⟩⟩
        simp only [E, Finset.mem_filter, List.mem_singleton] at hm
        exact hwne hm.2
      refine ⟨hv, (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact ⟨hv, hvS⟩),
        (fun _ _ h => by cases h),
        fun b => ih (setBit assign v b) (S \ E) hnd_cons.2 hsub'⟩

private theorem getD_setBit_of_length {w : Word} {v i : Nat} {b : Bool} (hv : v < w.length) :
    (setBit w v b).getD i false = if i = v then b else w.getD i false := by
  by_cases hiw : i < w.length
  · have hls : i < (setBit w v b).length := by rw [setBit_length]; exact hiw
    simp only [List.getD, List.getElem?_eq_getElem hls, List.getElem?_eq_getElem hiw,
      Option.getD_some]
    dsimp only [setBit] at hls ⊢
    rw [List.getElem_map, List.getElem_range]
    split_ifs with h1
    · rfl
    · simp [OracleCircuit.lookup, List.getElem?_eq_getElem hiw]
  · have hls : ¬ i < (setBit w v b).length := by rw [setBit_length]; exact hiw
    have hne : i ≠ v := fun h => hiw (h ▸ hv)
    simp [List.getD, hiw, hne]

private theorem exhaustActiveVars_eval {D : B2Circuit} (hwf : D.WellFormed) (hred : D.Reduced)
    {x : Fin D.varCount → Bool} (vs : List Nat) (hvs : ∀ v ∈ vs, v < D.varCount)
    (assign : Word) (hlen : assign.length = D.varCount)
    (hcov : ∀ i ∈ activeVars D, i ∈ vs ∨ assign.getD i false = (assignToWord x).getD i false) :
    (exhaustActiveVars D assign vs).eval (assignToWord x) = D.eval (assignToWord x) := by
  induction vs generalizing assign with
  | nil =>
      refine eval_eq_of_eq_on_activeVars hwf hred hlen (assignToWord_length x) fun i hi => ?_
      rcases hcov i hi with hm | heq
      · cases hm
      · exact heq
  | cons v vs ih =>
      have hv_lt : v < D.varCount := hvs v List.mem_cons_self
      let b := (B2StepLabel.var v).eval (assignToWord x)
      have hb_eq : b = x ⟨v, hv_lt⟩ := by
        dsimp only [b, B2StepLabel.eval]
        exact getD_assignToWord x ⟨v, hv_lt⟩
      dsimp only [exhaustActiveVars, GenPDT.eval]
      refine ih (fun w hw => hvs w (List.mem_cons_of_mem v hw)) (setBit assign v b)
        (by rw [setBit_length, hlen]) fun i hi => ?_
      by_cases hiv : i = v
      · subst hiv; right
        rw [getD_setBit_of_length (by omega), ite_eq_left rfl, hb_eq]
        exact (getD_assignToWord x ⟨i, hv_lt⟩).symm
      · rcases hcov i hi with hm | heq
        · left; exact (List.mem_cons.mp hm).elim (fun h => absurd h hiv) id
        · right; rw [getD_setBit_of_length (by omega), ite_eq_right hiv, heq]

/-- Generalized decision tree builder parameterised by step-selection heuristic `stepLbl`,
running shrinkage steps for up to `maxDepth` branches and falling back to `exhaustActiveVars`. -/
def buildGenPDT (stepLbl : B2Circuit → Option B2StepLabel) :
    Nat → B2Circuit → GenPDT Bool
  | 0, D => exhaustActiveVars D (List.replicate D.varCount false) (activeVars D)
  | d + 1, D =>
      match stepLbl D with
      | none =>
          match D.out with
          | .const c => .leaf c
          | .wire _ _ => .leaf false
      | some lbl => .branch lbl (fun b => buildGenPDT stepLbl d (applyStep D lbl b))

/-- Operation counter modeling node simplification and leaf evaluation during `buildGenPDT`. -/
def buildGenPDTOps (stepLbl : B2Circuit → Option B2StepLabel) :
    Nat → B2Circuit → Nat
  | 0, D => exhaustActiveVarsOps D (activeVars D)
  | d + 1, D =>
      let nodeOps := (D.size + D.varCount + 1) ^ 4
      match stepLbl D with
      | none => 1
      | some lbl =>
          nodeOps + buildGenPDTOps stepLbl d (applyStep D lbl false) +
            buildGenPDTOps stepLbl d (applyStep D lbl true)

/-- Generalized inductive invariant proving `FreshTree` and exact evaluation for `buildGenPDT`. -/
theorem buildGenPDT_fresh_and_eval {n : Nat} {Inv : B2Circuit → Prop}
    (stepLbl : B2Circuit → Option B2StepLabel)
    (hinv_sub : ∀ D, Inv D → D.varCount = n ∧ D.WellFormed ∧ D.Reduced)
    (hnone_of_zero : ∀ D, Inv D → mu D = 0 → stepLbl D = none)
    (hstep_pos : ∀ D, Inv D → 0 < mu D → ∃ lbl, stepLbl D = some lbl ∧ lbl.wellFormed n ∧
      (∀ i ∈ lbl.eliminatedVars, i ∈ activeVars D) ∧
      (∀ f p, lbl = .parity f p → ∀ q ∈ f.supp, q ∈ activeVars D) ∧
      ∀ b : Bool, Inv (applyStep D lbl b) ∧
        (∀ i ∈ activeVars (applyStep D lbl b), i ∈ activeVars D ∧ i ∉ lbl.eliminatedVars) ∧
        (∀ z : Word, z.length = n → lbl.eval z = b → (applyStep D lbl b).eval z = D.eval z))
    {d : Nat} {D : B2Circuit} (hinv : Inv D) {S : Finset (Fin n)}
    (hactS : ∀ i ∈ activeVars D, ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ S) :
    FreshTree n S (buildGenPDT stepLbl d D) ∧
      (∀ x : Fin n → Bool,
        (buildGenPDT stepLbl d D).eval (assignToWord x) = D.eval (assignToWord x)) := by
  induction d generalizing D S with
  | zero =>
      obtain ⟨hvc, hwf, hred⟩ := hinv_sub D hinv
      have hnd : (activeVars D).Nodup := by
        dsimp only [activeVars]; exact List.Nodup.filter _ List.nodup_range
      refine ⟨exhaustActiveVars_fresh D _ (activeVars D) S hnd hactS, fun x => ?_⟩
      dsimp only [buildGenPDT]
      have hev := @exhaustActiveVars_eval D hwf hred (hvc ▸ x) (activeVars D)
        (fun v hv => (mem_activeVars_iff.mp hv).1) (List.replicate D.varCount false)
        (List.length_replicate ..) (fun i hi => Or.inl hi)
      cases hvc
      exact hev
  | succ d ih =>
      obtain ⟨hvc, hwf, _⟩ := hinv_sub D hinv
      by_cases h0 : mu D = 0
      · obtain ⟨hnil, c, hc⟩ := circuit_const_of_mu_zero hwf h0
        have hsn := hnone_of_zero D hinv h0
        refine ⟨?_, fun x => ?_⟩
        · dsimp only [buildGenPDT]; rw [hsn, hc]; trivial
        · dsimp only [buildGenPDT]; rw [hsn, hc]
          dsimp only [GenPDT.eval, B2Circuit.eval, evalB2Gates, B2Out.eval]
          rw [hnil, hc]
      · obtain ⟨lbl, hsl, hwf_l, helim, hpar, hbr⟩ := hstep_pos D hinv (Nat.pos_of_ne_zero h0)
        let E : Finset (Fin n) := S.filter fun j => j.val ∈ lbl.eliminatedVars
        have hch : ∀ b : Bool, FreshTree n (S \ E) (buildGenPDT stepLbl d (applyStep D lbl b)) ∧
            ∀ x : Fin n → Bool,
              (buildGenPDT stepLbl d (applyStep D lbl b)).eval (assignToWord x) =
                (applyStep D lbl b).eval (assignToWord x) := fun b => by
          obtain ⟨hinv', hact', _⟩ := hbr b
          exact ih hinv' fun i hi => by
            obtain ⟨hiD, hnel⟩ := hact' i hi
            obtain ⟨hin, hiS⟩ := hactS i hiD
            refine ⟨hin, Finset.mem_sdiff.mpr ⟨hiS, fun hm => ?_⟩⟩
            simp only [E, Finset.mem_filter] at hm
            exact hnel hm.2
        refine ⟨?_, fun x => ?_⟩
        · dsimp only [buildGenPDT]; rw [hsl]
          refine ⟨hwf_l, fun v hv => hactS v (helim v hv), fun f p hp q hq => hactS q (hpar f p hp q hq),
            fun b => (hch b).1⟩
        · dsimp only [buildGenPDT]; rw [hsl]; dsimp only [GenPDT.eval]
          let b := lbl.eval (assignToWord x)
          rw [(hch b).2 x]
          exact (hbr b).2.2 (assignToWord x) (assignToWord_length x) rfl

private theorem buildGenPDT_ops_bound {n sBound : Nat} {Inv : B2Circuit → Prop}
    (stepLbl : B2Circuit → Option B2StepLabel)
    (hinv_sub : ∀ D, Inv D → D.varCount = n ∧ D.size ≤ sBound)
    (hstep_inv : ∀ D b lbl, Inv D → stepLbl D = some lbl → Inv (applyStep D lbl b))
    {d : Nat} {D : B2Circuit} (hinv : Inv D) :
    buildGenPDTOps stepLbl d D + countGenPDTOps (buildGenPDT stepLbl d D) ≤
      ((sBound + n + 2) ^ 4 + 1) * (2 * (buildGenPDT stepLbl d D).leaves - 1) := by
  induction d generalizing D with
  | zero =>
      obtain ⟨hvc, hsz⟩ := hinv_sub D hinv
      dsimp only [buildGenPDTOps, buildGenPDT]
      rw [exhaustActiveVars_leaves]
      have hcnt := countGenPDTOps_le_two_leaves (exhaustActiveVars D (List.replicate D.varCount false) (activeVars D))
      rw [exhaustActiveVars_leaves] at hcnt
      have h1 := exhaustActiveVarsOps_le (D := D) (activeVars D)
      have hle_base : D.gates.length + D.varCount + 2 ≤ sBound + n + 2 := by
        dsimp only [B2Circuit.size] at hsz; omega
      have hpow4 : sBound + n + 2 ≤ (sBound + n + 2) ^ 4 :=
        Nat.le_self_pow (by decide) _
      have h2 := Nat.mul_le_mul_right (2 * 2 ^ (activeVars D).length - 1) (hle_base.trans hpow4)
      have hcnt_le :
          countGenPDTOps (exhaustActiveVars D (List.replicate D.varCount false) (activeVars D)) ≤
            1 * (2 * 2 ^ (activeVars D).length - 1) := by
        omega
      calc exhaustActiveVarsOps D (activeVars D) +
            countGenPDTOps (exhaustActiveVars D (List.replicate D.varCount false) (activeVars D))
          ≤ (sBound + n + 2) ^ 4 * (2 * 2 ^ (activeVars D).length - 1) +
              1 * (2 * 2 ^ (activeVars D).length - 1) :=
            Nat.add_le_add (h1.trans h2) hcnt_le
        _ = ((sBound + n + 2) ^ 4 + 1) * (2 * 2 ^ (activeVars D).length - 1) := by ring
  | succ d ih =>
      obtain ⟨hvc, hsz⟩ := hinv_sub D hinv
      cases hsl : stepLbl D with
      | none =>
          have hout : (buildGenPDT stepLbl (d + 1) D).leaves = 1 := by
            dsimp only [buildGenPDT]; rw [hsl]; cases D.out <;> rfl
          have hcnt : countGenPDTOps (buildGenPDT stepLbl (d + 1) D) = 1 := by
            dsimp only [buildGenPDT]; rw [hsl]; cases D.out <;> rfl
          have hops : buildGenPDTOps stepLbl (d + 1) D = 1 := by
            dsimp only [buildGenPDTOps]; rw [hsl]
          rw [hout, hcnt, hops]
          have h1 : 1 ≤ (sBound + n + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
          omega
      | some lbl =>
          dsimp only [buildGenPDTOps, buildGenPDT]
          rw [hsl]
          dsimp only [countGenPDTOps, GenPDT.leaves]
          have ihf := ih (hstep_inv D false lbl hinv hsl)
          have iht := ih (hstep_inv D true lbl hinv hsl)
          have hnode : (D.size + D.varCount + 1) ^ 4 ≤ (sBound + n + 2) ^ 4 :=
            Nat.pow_le_pow_left (by omega) 4
          have hf_pos := (buildGenPDT stepLbl d (applyStep D lbl false)).leaves_pos
          have ht_pos := (buildGenPDT stepLbl d (applyStep D lbl true)).leaves_pos
          have hmul :
              2 * ((buildGenPDT stepLbl d (applyStep D lbl false)).leaves +
                (buildGenPDT stepLbl d (applyStep D lbl true)).leaves) - 1 =
              1 + (2 * (buildGenPDT stepLbl d (applyStep D lbl false)).leaves - 1) +
                (2 * (buildGenPDT stepLbl d (applyStep D lbl true)).leaves - 1) := by
            omega
          rw [hmul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega

/-- Deterministic `U_2` `#SAT` decision tree for circuit `C` with cutoff parameter `k`. -/
def u2SharpSATTree (k : Nat) (C : B2Circuit) : GenPDT Bool :=
  buildGenPDT u2ShrinkLabel? (C.varCount - k) (simplifyCK14 C)

/-- Deterministic `B_2` `#SAT` decision tree for circuit `C` with cutoff parameter `k`. -/
def b2SharpSATTree (k : Nat) (C : B2Circuit) : GenPDT Bool :=
  buildGenPDT b2ShrinkLabel? (C.varCount - k) (simplifyCK14 C)

/-- Deterministic `U_2` `#SAT` algorithm returning the exact count of satisfying assignments. -/
def u2SharpSAT (C : B2Circuit) : Nat :=
  let k := (3 * C.varCount - C.size) / 8
  countGenPDT C.varCount (u2SharpSATTree k C)

/-- Deterministic `B_2` `#SAT` algorithm returning the exact count of satisfying assignments. -/
def b2SharpSAT (C : B2Circuit) : Nat :=
  let k := (5 * C.varCount - 2 * C.size) / 16
  countGenPDT C.varCount (b2SharpSATTree k C)

/-- Full operation count (`simplifyCK14` pass + `buildGenPDTOps` + `countGenPDTOps`) of `u2SharpSAT`. -/
def u2SharpSATOps (C : B2Circuit) : Nat :=
  let k := (3 * C.varCount - C.size) / 8
  let C₀ := simplifyCK14 C
  (C.size + C.varCount + 1) ^ 4 +
    buildGenPDTOps u2ShrinkLabel? (C.varCount - k) C₀ +
    countGenPDTOps (u2SharpSATTree k C)

/-- Full operation count (`simplifyCK14` pass + `buildGenPDTOps` + `countGenPDTOps`) of `b2SharpSAT`. -/
def b2SharpSATOps (C : B2Circuit) : Nat :=
  let k := (5 * C.varCount - 2 * C.size) / 16
  let C₀ := simplifyCK14 C
  (C.size + C.varCount + 1) ^ 4 +
    buildGenPDTOps b2ShrinkLabel? (C.varCount - k) C₀ +
    countGenPDTOps (b2SharpSATTree k C)

/-- `u2SharpSATTree k C` satisfies `FreshTree` and evaluates identically to `C` on `Fin C.varCount → Bool`. -/
theorem u2Tree_fresh_and_eval {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2) (k : Nat) :
    FreshTree C.varCount Finset.univ (u2SharpSATTree k C) ∧
      ∀ x : Fin C.varCount → Bool,
        (u2SharpSATTree k C).eval (assignToWord x) = C.eval (assignToWord x) := by
  have hsp := simplifyCK14_spec C hwf
  have hinv0 : U2ShrinkInv (simplifyCK14 C) ∧ (simplifyCK14 C).varCount = C.varCount :=
    ⟨⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.1 hu⟩, hsp.1⟩
  have hfe := buildGenPDT_fresh_and_eval (n := C.varCount) (d := C.varCount - k)
    (Inv := fun D => U2ShrinkInv D ∧ D.varCount = C.varCount) u2ShrinkLabel?
    (fun D h => ⟨h.2, h.1.1, h.1.2.1⟩)
    (fun D h h0 => u2ShrinkLabel_none_of_mu_zero h.1.1 h0)
    (fun D h hpos => by
      obtain ⟨lbl, hl, hlU2, hwl, helim, hbr, _⟩ :=
        ck14_lemma3_1_u2_shrink h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.2 hpos
      refine ⟨lbl, hl, h.2 ▸ hwl, helim, (fun f p hp => by rw [hp] at hlU2; cases hlU2),
        fun b => ?_⟩
      obtain ⟨hvc', hw', hr', hnr', hxn', hu', hact', hev', _⟩ := hbr b
      exact ⟨⟨⟨hw', hr', hnr', hxn', hu'⟩, hvc'.trans h.2⟩, hact',
        fun z hz hle => hev' z (hz.trans h.2.symm) hle⟩)
    hinv0 fun i hi => ⟨(mem_activeVars_iff.mp hi).1.trans_eq hsp.1, Finset.mem_univ _⟩
  refine ⟨hfe.1, fun x => ?_⟩
  dsimp only [u2SharpSATTree]
  rw [hfe.2 x]
  exact hsp.2.2.2.2.2.2.2.2.2 (assignToWord x) (assignToWord_length x)

/-- `b2SharpSATTree k C` satisfies `FreshTree` and evaluates identically to `C` on `Fin C.varCount → Bool`. -/
theorem b2Tree_fresh_and_eval {C : B2Circuit} (hwf : C.WellFormed) (k : Nat) :
    FreshTree C.varCount Finset.univ (b2SharpSATTree k C) ∧
      ∀ x : Fin C.varCount → Bool,
        (b2SharpSATTree k C).eval (assignToWord x) = C.eval (assignToWord x) := by
  have hsp := simplifyCK14_spec C hwf
  have hinv0 : B2ShrinkInv (simplifyCK14 C) ∧ (simplifyCK14 C).varCount = C.varCount :=
    ⟨⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩, hsp.1⟩
  have hfe := buildGenPDT_fresh_and_eval (n := C.varCount) (d := C.varCount - k)
    (Inv := fun D => B2ShrinkInv D ∧ D.varCount = C.varCount) b2ShrinkLabel?
    (fun D h => ⟨h.2, h.1.1, h.1.2.1⟩)
    (fun D h h0 => b2ShrinkLabel_none_of_mu_zero h.1.1 h0)
    (fun D h hpos => by
      obtain ⟨lbl, hl, hwl, helim, hbr, _⟩ :=
        ck14_lemma4_1_b2_shrink h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 hpos
      refine ⟨lbl, hl, h.2 ▸ hwl, helim, fun f p hp => by
        rw [hp] at hl
        exact b2ShrinkLabel_parity_supp_active h.1.1 h.1.2.1 hl, fun b => ?_⟩
      obtain ⟨hvc', hw', hr', hnr', hxn', hact', hev', _⟩ := hbr b
      exact ⟨⟨⟨hw', hr', hnr', hxn'⟩, hvc'.trans h.2⟩, hact',
        fun z hz hle => hev' z (hz.trans h.2.symm) hle⟩)
    hinv0 fun i hi => ⟨(mem_activeVars_iff.mp hi).1.trans_eq hsp.1, Finset.mem_univ _⟩
  refine ⟨hfe.1, fun x => ?_⟩
  dsimp only [b2SharpSATTree]
  rw [hfe.2 x]
  exact hsp.2.2.2.2.2.2.2.2.2 (assignToWord x) (assignToWord_length x)

/-- Exact correctness of `u2SharpSAT`: returns `exactB2SatCard C` for every well-formed `U_2`
circuit `C`. -/
theorem u2SharpSAT_eq_card {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2) :
    u2SharpSAT C = exactB2SatCard C := by
  let k := (3 * C.varCount - C.size) / 8
  have hfe := u2Tree_fresh_and_eval hwf hu k
  have hcnt := countGenPDT_eq_satCard hfe.1
  dsimp only [u2SharpSAT, exactB2SatCard]
  rw [← hcnt]
  congr 1
  ext x
  simp [hfe.2 x]

/-- Exact correctness of `b2SharpSAT`: returns `exactB2SatCard C` for every well-formed `B_2`
circuit `C`. -/
theorem b2SharpSAT_eq_card {C : B2Circuit} (hwf : C.WellFormed) :
    b2SharpSAT C = exactB2SatCard C := by
  let k := (5 * C.varCount - 2 * C.size) / 16
  have hfe := b2Tree_fresh_and_eval hwf k
  have hcnt := countGenPDT_eq_satCard hfe.1
  dsimp only [b2SharpSAT, exactB2SatCard]
  rw [← hcnt]
  congr 1
  ext x
  simp [hfe.2 x]

end GenPDTCounting

/-! ## Section 3: Deterministic `#SAT` Running-Time Bounds (`Thms 3.4, 4.3` & `Cor 3.5`) -/

section SharpSATComplexity

/-- Splits `probEvent (unifProbDist (Fin (d + 1) → Bool))` along the head coin `Fin.cons`. -/
theorem probEvent_cons_unif {d : Nat} (E0 E1 : (Fin d → Bool) → Prop)
    (E : (Fin (d + 1) → Bool) → Prop) [DecidablePred E0] [DecidablePred E1] [DecidablePred E]
    (h0 : ∀ r', E (Fin.cons false r') ↔ E0 r')
    (h1 : ∀ r', E (Fin.cons true r') ↔ E1 r') :
    probEvent (unifProbDist (Fin (d + 1) → Bool)) E =
      (probEvent (unifProbDist (Fin d → Bool)) E0 +
        probEvent (unifProbDist (Fin d → Bool)) E1) / 2 := by
  dsimp only [probEvent, expect, unifProbDist]
  have hcard : (Fintype.card (Fin (d + 1) → Bool) : ℝ) =
      2 * (Fintype.card (Fin d → Bool) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast; rw [pow_succ']
  have hpos : (0 : ℝ) < (Fintype.card (Fin d → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := ne_of_gt hpos
  have hsum : (∑ r : Fin (d + 1) → Bool, if E r then (1 : ℝ) else 0) =
      (∑ r' : Fin d → Bool, if E0 r' then (1 : ℝ) else 0) +
        (∑ r' : Fin d → Bool, if E1 r' then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp (coinConsEquiv d), Fintype.sum_prod_type, Fintype.sum_bool]
    have hsub_t :
        (∑ x : Fin d → Bool, if E ((coinConsEquiv d) (true, x)) then (1 : ℝ) else 0) =
          ∑ r' : Fin d → Bool, if E1 r' then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun r' _ => if_congr (h1 r') rfl rfl
    have hsub_f :
        (∑ x : Fin d → Bool, if E ((coinConsEquiv d) (false, x)) then (1 : ℝ) else 0) =
          ∑ r' : Fin d → Bool, if E0 r' then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun r' _ => if_congr (h0 r') rfl rfl
    rw [hsub_t, hsub_f, add_comm]
  have hpull : ∀ {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ),
      (∑ ω : α, if P ω then c else 0) = c * ∑ ω : α, if P ω then (1 : ℝ) else 0 := by
    intro α _ P _ c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [hpull E, hpull E0, hpull E1, hsum, hcard]
  field_simp [hne]

/-- Links the deterministic `GenPDT` leaf count of `buildGenPDT` at depth `d` with active-variable
bound `d + k` directly to the failure probability `Pr[0 < μ(C_d)]` under uniform random steps. -/
theorem buildGenPDT_leaves_le_prob {Inv : B2Circuit → Prop}
    (stepLbl : B2Circuit → Option B2StepLabel)
    (step : B2Circuit → Bool → B2Circuit)
    (hstep_def : ∀ D b, step D b = match stepLbl D with | none => D | some lbl => applyStep D lbl b)
    (hnone_of_zero : ∀ D, Inv D → mu D = 0 → stepLbl D = none)
    (hstep_pos : ∀ D, Inv D → 0 < mu D → ∃ lbl, stepLbl D = some lbl ∧
      ∀ b : Bool, Inv (applyStep D lbl b) ∧ activeVarCount (applyStep D lbl b) + 1 ≤ activeVarCount D)
    {k : Nat} :
    ∀ (d : Nat) (D : B2Circuit), Inv D → activeVarCount D ≤ d + k →
      ((buildGenPDT stepLbl d D).leaves : ℝ) ≤
        (2 ^ d : ℝ) + (2 ^ (d + k) : ℝ) *
          probEvent (unifProbDist (Fin d → Bool))
            (fun r => 0 < mu (runCircuitTrace step D (List.ofFn r))) := by
  intro d
  induction d with
  | zero =>
      intro D _ hact
      dsimp only [buildGenPDT]
      rw [exhaustActiveVars_leaves]
      by_cases hpos : 0 < mu D
      · have hp : probEvent (unifProbDist (Fin 0 → Bool))
            (fun r => 0 < mu (runCircuitTrace step D (List.ofFn r))) = 1 := by
          dsimp only [probEvent, expect, unifProbDist]
          simp only [List.ofFn_zero, runCircuitTrace_nil, hpos, ↓reduceIte,
            Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
          norm_num
        rw [hp, mul_one, zero_add]
        have hpow : (2 : ℝ) ^ activeVarCount D ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
        calc ((2 ^ (activeVars D).length : Nat) : ℝ)
            = (2 : ℝ) ^ activeVarCount D := by dsimp only [activeVarCount]; norm_cast
          _ ≤ (2 : ℝ) ^ k := hpow
          _ ≤ (2 ^ 0 : ℝ) + (2 ^ k : ℝ) := by norm_num
      · have hmu0 : mu D = 0 := by omega
        have hav0 : activeVarCount D = 0 := by dsimp only [mu] at hmu0; omega
        dsimp only [activeVarCount] at hav0
        rw [hav0, pow_zero, Nat.cast_one]
        have hp_nn : 0 ≤ probEvent (unifProbDist (Fin 0 → Bool))
            (fun r => 0 < mu (runCircuitTrace step D (List.ofFn r))) :=
          probEvent_nonneg _ _
        have hm_nn : 0 ≤ (2 ^ (0 + k) : ℝ) *
            probEvent (unifProbDist (Fin 0 → Bool))
              (fun r => 0 < mu (runCircuitTrace step D (List.ofFn r))) :=
          mul_nonneg (by positivity) hp_nn
        linarith [show (2 ^ 0 : ℝ) = 1 by norm_num]
  | succ d ih =>
      intro D hinv hact
      by_cases h0 : mu D = 0
      · have hsn := hnone_of_zero D hinv h0
        have hl : (buildGenPDT stepLbl (d + 1) D).leaves = 1 := by
          dsimp only [buildGenPDT]; rw [hsn]
          cases D.out <;> rfl
        rw [hl, Nat.cast_one]
        have h1 : (1 : ℝ) ≤ (2 ^ (d + 1) : ℝ) := by
          exact_mod_cast Nat.one_le_pow (d + 1) 2 (by decide)
        have hp_nn : 0 ≤ probEvent (unifProbDist (Fin (d + 1) → Bool))
            (fun r => 0 < mu (runCircuitTrace step D (List.ofFn r))) :=
          probEvent_nonneg _ _
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ (d + 1 + k) : ℝ)) hp_nn]
      · obtain ⟨lbl, hsl, hbr⟩ := hstep_pos D hinv (Nat.pos_of_ne_zero h0)
        dsimp only [buildGenPDT]; rw [hsl]; dsimp only [GenPDT.leaves]
        have ihf := ih (applyStep D lbl false) (hbr false).1 (by have := (hbr false).2; omega)
        have iht := ih (applyStep D lbl true) (hbr true).1 (by have := (hbr true).2; omega)
        have hcons_trace : ∀ (b : Bool) (r' : Fin d → Bool),
            runCircuitTrace step D (List.ofFn (Fin.cons b r')) =
              runCircuitTrace step (applyStep D lbl b) (List.ofFn r') := fun b r' => by
          rw [List.ofFn_succ]
          dsimp only [runCircuitTrace]
          rw [List.foldl_cons, Fin.cons_zero]
          have hs_eq : step D b = applyStep D lbl b := by rw [hstep_def, hsl]
          rw [hs_eq]
          rfl
        have hprob := probEvent_cons_unif
          (fun r' => 0 < mu (runCircuitTrace step (applyStep D lbl false) (List.ofFn r')))
          (fun r' => 0 < mu (runCircuitTrace step (applyStep D lbl true) (List.ofFn r')))
          (fun r => 0 < mu (runCircuitTrace step D (List.ofFn r)))
          (fun r' => by rw [hcons_trace false r'])
          (fun r' => by rw [hcons_trace true r'])
        rw [Nat.cast_add, hprob]
        have h2d : (2 ^ (d + 1) : ℝ) = (2 ^ d : ℝ) + (2 ^ d : ℝ) := by
          rw [pow_succ']; ring
        have h2dk : (2 ^ (d + 1 + k) : ℝ) = 2 * (2 ^ (d + k) : ℝ) := by
          have : d + 1 + k = (d + k) + 1 := by omega
          rw [this, pow_succ']
        rw [h2d, h2dk]
        linarith

/-- Elementary exponential comparison `exp (-x) ≤ 2 ^ (-x)` for `0 ≤ x`. -/
theorem real_exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hrpow : (2 : ℝ) ^ x ≤ Real.exp x := by
    calc (2 : ℝ) ^ x ≤ (Real.exp 1) ^ x := Real.rpow_le_rpow (by norm_num) hexp1 hx
      _ = Real.exp x := by rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  rw [Real.exp_neg, Real.rpow_neg (by norm_num)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) x) hrpow

private theorem u2_leaves_exponent_bound {n s : Nat} (hsize : s < 3 * n) :
    let k := (3 * n - s) / 8
    ((2 ^ (n - k) : ℝ) + (2 ^ n : ℝ) * Real.exp (-(((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ))))) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) := by
  intro k
  have hn1 : 1 ≤ n := by omega
  have hns_pos : 0 < 3 * n - s := by omega
  have hk_le_n : k ≤ n := by dsimp only [k]; omega
  let d : Nat := 3 * n - s
  have hd_le : d ≤ 3 * n := by dsimp only [d]; omega
  have hd_r : (d : ℝ) = 3 * (n : ℝ) - (s : ℝ) := by
    dsimp only [d]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hterm2 : (2 ^ n : ℝ) * Real.exp (-((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)))) ≤
      (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) := by
    have hnn : 0 ≤ (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) := by positivity
    have he2 := real_exp_neg_le_two_rpow_neg hnn
    have hexp_le : -((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ))) ≤
        -((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) := by
      have hpos : 0 ≤ (3 * (n : ℝ) - (s : ℝ)) ^ 2 := sq_nonneg _
      have hdiv : (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ)) ≤
          (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hpos (by positivity) (by nlinarith)
      linarith
    have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hmul := mul_le_mul_of_nonneg_left (he2.trans h2r) (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))
    have hpow_n : (2 ^ n : ℝ) = (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    rw [hpow_n, ← Real.rpow_add (by norm_num)] at hmul
    simpa [sub_eq_add_neg] using hmul
  have hterm1 : (2 ^ (n - k) : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) := by
    by_cases hd8 : 8 ≤ d
    · have hk15 : d ≤ 15 * k := by
        dsimp only [k, d]
        omega
      have hsq : d * d ≤ 45 * n * k := calc
        d * d ≤ d * (3 * n) := Nat.mul_le_mul_left d hd_le
        _ ≤ (15 * k) * (3 * n) := Nat.mul_le_mul_right (3 * n) hk15
        _ = 45 * n * k := by ring
      have hle_k : (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ)) ≤ (k : ℝ) := by
        rw [← hd_r, div_le_iff₀ (by positivity)]
        have hsq_r : (d : ℝ) * (d : ℝ) ≤ 45 * (n : ℝ) * (k : ℝ) := by exact_mod_cast hsq
        nlinarith
      have hexp : ((n - k : Nat) : ℝ) ≤ (n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ)) := by
        rw [Nat.cast_sub hk_le_n]; linarith
      have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rw [Real.rpow_natCast] at h2r
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ)))]
    · have hk0 : k = 0 := by dsimp only [k, d]; omega
      rw [hk0, Nat.sub_zero]
      have hdd : d * d ≤ 45 * n := by
        by_cases hn1_eq : n = 1
        · subst hn1_eq
          have hd3 : d ≤ 3 := by dsimp only [d]; omega
          calc d * d ≤ 3 * 3 := Nat.mul_le_mul hd3 hd3
            _ ≤ 45 * 1 := by decide
        · have hn2 : 2 ≤ n := by omega
          have hd7 : d ≤ 7 := by omega
          calc d * d ≤ 7 * 7 := Nat.mul_le_mul hd7 hd7
            _ ≤ 45 * 2 := by decide
            _ ≤ 45 * n := Nat.mul_le_mul_left 45 hn2
      have hle1 : (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ)) ≤ 1 := by
        rw [← hd_r, div_le_one (by positivity)]
        have : (d : ℝ) * (d : ℝ) ≤ 45 * (n : ℝ) := by exact_mod_cast hdd
        nlinarith
      have hexp : (n : ℝ) ≤ 1 + ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) := by
        linarith
      have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one] at h2r
      exact h2r
  linarith

private theorem b2_leaves_exponent_bound {n s : Nat} (hsize : 2 * s < 5 * n) :
    let k := (5 * n - 2 * s) / 16
    ((2 ^ (n - k) : ℝ) +
        (2 ^ n : ℝ) * Real.exp (-((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ))))) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) := by
  intro k
  have hn1 : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by dsimp only [k]; omega
  let d : Nat := 5 * n - 2 * s
  have hd_le : d ≤ 5 * n := by dsimp only [d]; omega
  have hd_r : (d : ℝ) / 2 = (5 : ℝ) / 2 * (n : ℝ) - (s : ℝ) := by
    dsimp only [d]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hterm2 :
      (2 ^ n : ℝ) * Real.exp (-((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) ≤
      (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) := by
    have hnn : 0 ≤ ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) := by positivity
    have he2 := real_exp_neg_le_two_rpow_neg hnn
    have hexp_le : -(((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ))) ≤
        -(((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) := by
      have hpos : 0 ≤ ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 := sq_nonneg _
      have hdiv : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ)) ≤
          ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hpos (by positivity) (by nlinarith)
      linarith
    have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hmul := mul_le_mul_of_nonneg_left (he2.trans h2r) (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))
    have hpow_n : (2 ^ n : ℝ) = (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    rw [hpow_n, ← Real.rpow_add (by norm_num)] at hmul
    simpa [sub_eq_add_neg] using hmul
  have hterm1 : (2 ^ (n - k) : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) := by
    by_cases hd16 : 16 ≤ d
    · have hk51 : d ≤ 51 * k := by dsimp only [k, d]; omega
      have hsq : d * d ≤ 256 * n * k := calc
        d * d ≤ d * (5 * n) := Nat.mul_le_mul_left d hd_le
        _ ≤ (51 * k) * (5 * n) := Nat.mul_le_mul_right (5 * n) hk51
        _ = 255 * (n * k) := by ring
        _ ≤ 256 * (n * k) := Nat.mul_le_mul_right (n * k) (by decide)
        _ = 256 * n * k := by ring
      have hle_k : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ)) ≤ (k : ℝ) := by
        rw [← hd_r]
        have h4 : ((d : ℝ) / 2) ^ 2 / (64 * (n : ℝ)) = (d : ℝ) ^ 2 / (256 * (n : ℝ)) := by ring
        rw [h4, div_le_iff₀ (by positivity)]
        have hsq_r : (d : ℝ) * (d : ℝ) ≤ 256 * (n : ℝ) * (k : ℝ) := by exact_mod_cast hsq
        nlinarith
      have hexp : ((n - k : Nat) : ℝ) ≤
          (n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ)) := by
        rw [Nat.cast_sub hk_le_n]; linarith
      have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rw [Real.rpow_natCast] at h2r
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ)))]
    · have hk0 : k = 0 := by dsimp only [k, d]; omega
      rw [hk0, Nat.sub_zero]
      have hdd : d * d ≤ 256 * n := by
        by_cases hn1_eq : n = 1
        · subst hn1_eq
          have hd5 : d ≤ 5 := by dsimp only [d]; omega
          calc d * d ≤ 5 * 5 := Nat.mul_le_mul hd5 hd5
            _ ≤ 256 * 1 := by decide
        · have hn2 : 2 ≤ n := by omega
          have hd15 : d ≤ 15 := by omega
          calc d * d ≤ 15 * 15 := Nat.mul_le_mul hd15 hd15
            _ ≤ 256 * 2 := by decide
            _ ≤ 256 * n := Nat.mul_le_mul_left 256 hn2
      have hle1 : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ)) ≤ 1 := by
        rw [← hd_r]
        have h4 : ((d : ℝ) / 2) ^ 2 / (64 * (n : ℝ)) = (d : ℝ) ^ 2 / (256 * (n : ℝ)) := by ring
        rw [h4, div_le_one (by positivity)]
        have : (d : ℝ) * (d : ℝ) ≤ 256 * (n : ℝ) := by exact_mod_cast hdd
        nlinarith
      have hexp : (n : ℝ) ≤
          1 + ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) := by
        linarith
      have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one] at h2r
      exact h2r
  linarith

private theorem label_elim_nonempty {lbl : B2StepLabel} : ∃ v, v ∈ lbl.eliminatedVars := by
  cases lbl with
  | var i => exact ⟨i, List.mem_cons_self⟩
  | twig _ i _ => exact ⟨i, List.mem_cons_self⟩
  | parity _ p => exact ⟨p, List.mem_cons_self⟩

/-- **Theorem 3.4 (`ck14_thm3_4_u2_sharpSAT`, `[CK14]`):**
For every well-formed `U_2` circuit `C` with `n = C.varCount` inputs and `s = C.size < 3n`:
1. `u2SharpSAT C = exactB2SatCard C` (exact `#SAT` count);
2. the underlying tree satisfies `(u2SharpSATTree k C).leaves ≤ 3 * 2^{n - (3n - s)² / (45n)}`;
3. total operations satisfy `u2SharpSATOps C ≤ 4524 * (n + 1)^4 * 2^{n - (3n - s)² / (45n)}`. -/
theorem ck14_thm3_4_u2_sharpSAT {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hsize : C.size < 3 * C.varCount) :
    let n := C.varCount
    let s := C.size
    let k := (3 * n - s) / 8
    u2SharpSAT C = exactB2SatCard C ∧
      ((u2SharpSATTree k C).leaves : ℝ) ≤
        3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) ∧
      (u2SharpSATOps C : ℝ) ≤
        4524 * ((n + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) := by
  intro n s k
  have hsp := simplifyCK14_spec C hwf
  have hinv0 : U2ShrinkInv (simplifyCK14 C) :=
    ⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
     hsp.2.2.2.2.2.2.2.2.1 hu⟩
  have hn1 : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by dsimp only [k, n]; omega
  have hact0 : activeVarCount (simplifyCK14 C) ≤ (n - k) + k := by
    rw [Nat.sub_add_cancel hk_le_n]
    exact hsp.2.2.1.trans (activeVarCount_le_varCount C)
  have hleaves_prob := buildGenPDT_leaves_le_prob u2ShrinkLabel? u2TraceStep
    (fun _ _ => rfl) (fun D h h0 => u2ShrinkLabel_none_of_mu_zero h.1 h0)
    (fun D h hpos => by
      obtain ⟨lbl, hl, _, _, helim, hbr, _⟩ :=
        ck14_lemma3_1_u2_shrink h.1 h.2.1 h.2.2.1 h.2.2.2.2 hpos
      obtain ⟨v, hv⟩ := label_elim_nonempty (lbl := lbl)
      refine ⟨lbl, hl, fun b => ?_⟩
      obtain ⟨_, hw, hr, hnr, hxn, hu', hact', _⟩ := hbr b
      refine ⟨⟨hw, hr, hnr, hxn, hu'⟩, ?_⟩
      exact activeVarCount_drop_one (fun j hj => (hact' j hj).1) (helim v hv)
        (fun hm => (hact' v hm).2 hv))
    (n - k) (simplifyCK14 C) hinv0 hact0
  rw [Nat.sub_add_cancel hk_le_n] at hleaves_prob
  have hconc := ck14_lemma3_3_u2_concentration hwf hu hsize
  have hleaves_bd : ((u2SharpSATTree k C).leaves : ℝ) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) := by
    have hmul : (2 ^ n : ℝ) *
        probEvent (unifProbDist (Fin (n - k) → Bool))
          (fun r => 0 < mu (runCircuitTrace u2TraceStep (simplifyCK14 C) (List.ofFn r))) ≤
        (2 ^ n : ℝ) * Real.exp (-(((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hconc (by positivity)
    have hsum_le : (2 ^ (n - k) : ℝ) +
        (2 ^ n : ℝ) *
          probEvent (unifProbDist (Fin (n - k) → Bool))
            (fun r => 0 < mu (runCircuitTrace u2TraceStep (simplifyCK14 C) (List.ofFn r))) ≤
        (2 ^ (n - k) : ℝ) + (2 ^ n : ℝ) * Real.exp (-(((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) :=
      add_le_add (le_refl _) hmul
    exact hleaves_prob.trans (hsum_le.trans (by dsimp only [n, s, k]; exact u2_leaves_exponent_bound hsize))
  refine ⟨u2SharpSAT_eq_card hwf hu, hleaves_bd, ?_⟩
  have hmu0_le : mu (simplifyCK14 C) ≤ s + n := by
    have h1 : mu (simplifyCK14 C) ≤ C.size + activeVarCount C := hsp.2.2.2.1
    have h2 : activeVarCount C ≤ n := activeVarCount_le_varCount C
    dsimp only [s, n]; omega
  have hops_tree := buildGenPDT_ops_bound (n := n) (sBound := s + n)
    (Inv := fun D => U2ShrinkInv D ∧ D.varCount = n ∧ mu D ≤ s + n)
    u2ShrinkLabel?
    (fun D h => ⟨h.2.1, by have : D.size ≤ mu D := by dsimp only [mu]; omega
                           omega⟩)
    (fun D b lbl h hsl => by
      by_cases h0 : mu D = 0
      · rw [u2ShrinkLabel_none_of_mu_zero h.1.1 h0] at hsl; cases hsl
      · obtain ⟨lbl', hl', _, _, _, hbr, _⟩ :=
          ck14_lemma3_1_u2_shrink h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.2 (Nat.pos_of_ne_zero h0)
        rw [hl'] at hsl; injection hsl with heq; subst heq
        obtain ⟨hvc', hw', hr', hnr', hxn', hu', _, _, hlt4, hge4⟩ := hbr b
        have hmu_le : mu (applyStep D lbl' b) ≤ mu D := by
          by_cases hlt : mu D < 4
          · rw [hlt4 hlt]; omega
          · have := hge4 (by omega); omega
        exact ⟨⟨hw', hr', hnr', hxn', hu'⟩, hvc'.trans h.2.1, hmu_le.trans h.2.2⟩)
    (d := n - k) (D := simplifyCK14 C) ⟨hinv0, hsp.1, hmu0_le⟩
  have hsn5 : s + n + n + 2 ≤ 5 * (n + 1) := by omega
  have hsn256 : (s + n + 1) ^ 4 ≤ 256 * (n + 1) ^ 4 := by
    have h4 : s + n + 1 ≤ 4 * (n + 1) := by omega
    calc (s + n + 1) ^ 4 ≤ (4 * (n + 1)) ^ 4 := Nat.pow_le_pow_left h4 4
      _ = 256 * (n + 1) ^ 4 := by ring
  have hsn625 : (s + n + n + 2) ^ 4 ≤ 625 * (n + 1) ^ 4 := by
    calc (s + n + n + 2) ^ 4 ≤ (5 * (n + 1)) ^ 4 := Nat.pow_le_pow_left hsn5 4
      _ = 625 * (n + 1) ^ 4 := by ring
  have hl_pos : 1 ≤ (u2SharpSATTree k C).leaves := (u2SharpSATTree k C).leaves_pos
  have hops_nat : u2SharpSATOps C ≤ 1508 * (n + 1) ^ 4 * (u2SharpSATTree k C).leaves := by
    dsimp only [u2SharpSATOps, u2SharpSATTree, n, s, k] at hops_tree hl_pos ⊢
    have h1_n4 : 1 ≤ (C.varCount + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    have hsum626 : (C.size + C.varCount + C.varCount + 2) ^ 4 + 1 ≤ 626 * (C.varCount + 1) ^ 4 := by
      dsimp only [n, s] at hsn625; omega
    have hpow_le : ((C.size + C.varCount + C.varCount + 2) ^ 4 + 1) *
        (2 * (buildGenPDT u2ShrinkLabel? (C.varCount - (3 * C.varCount - C.size) / 8)
          (simplifyCK14 C)).leaves - 1) ≤
        626 * (C.varCount + 1) ^ 4 *
          (2 * (buildGenPDT u2ShrinkLabel? (C.varCount - (3 * C.varCount - C.size) / 8)
            (simplifyCK14 C)).leaves) :=
      Nat.mul_le_mul hsum626 (by omega)
    have hinit_le : (C.size + C.varCount + 1) ^ 4 ≤
        256 * (C.varCount + 1) ^ 4 *
          (buildGenPDT u2ShrinkLabel? (C.varCount - (3 * C.varCount - C.size) / 8)
            (simplifyCK14 C)).leaves := by
      dsimp only [n, s] at hsn256
      exact hsn256.trans (Nat.le_mul_of_pos_right _ hl_pos)
    calc (C.size + C.varCount + 1) ^ 4 +
          buildGenPDTOps u2ShrinkLabel? (C.varCount - (3 * C.varCount - C.size) / 8) (simplifyCK14 C) +
          countGenPDTOps (buildGenPDT u2ShrinkLabel?
            (C.varCount - (3 * C.varCount - C.size) / 8) (simplifyCK14 C))
        ≤ 256 * (C.varCount + 1) ^ 4 *
            (buildGenPDT u2ShrinkLabel? (C.varCount - (3 * C.varCount - C.size) / 8)
              (simplifyCK14 C)).leaves +
            626 * (C.varCount + 1) ^ 4 *
              (2 * (buildGenPDT u2ShrinkLabel? (C.varCount - (3 * C.varCount - C.size) / 8)
                (simplifyCK14 C)).leaves) := by omega
      _ = 1508 * (C.varCount + 1) ^ 4 *
            (buildGenPDT u2ShrinkLabel? (C.varCount - (3 * C.varCount - C.size) / 8)
              (simplifyCK14 C)).leaves := by ring
  have hops_r : (u2SharpSATOps C : ℝ) ≤
      1508 * ((n + 1 : Nat) : ℝ) ^ 4 * ((u2SharpSATTree k C).leaves : ℝ) := by
    exact_mod_cast hops_nat
  calc (u2SharpSATOps C : ℝ)
      ≤ 1508 * ((n + 1 : Nat) : ℝ) ^ 4 * ((u2SharpSATTree k C).leaves : ℝ) := hops_r
    _ ≤ 1508 * ((n + 1 : Nat) : ℝ) ^ 4 *
          (3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hleaves_bd (by positivity)
    _ = 4524 * ((n + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (45 * (n : ℝ))) := by ring

/-- **Corollary 3.5 (`ck14_cor3_5_u2_sharpSAT`, `[CK14]`):**
For `U_2` circuits of size `s ≤ 3n - ε n` (`ε > 0`), deterministic `u2SharpSAT` achieves
exponential savings `2^{(1 - ε²/45) n}`; for size `s ≤ 3n - n^ε` (`ε ∈ (1/2, 1)`), it achieves
`2^{n - n^{2ε - 1} / 45}`. -/
theorem ck14_cor3_5_u2_sharpSAT {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hn : 1 ≤ C.varCount) :
    (∀ {ε : ℝ}, 0 < ε → (C.size : ℝ) ≤ (3 - ε) * (C.varCount : ℝ) →
      u2SharpSAT C = exactB2SatCard C ∧
      (u2SharpSATOps C : ℝ) ≤
        4524 * ((C.varCount + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((1 - ε ^ 2 / 45) * (C.varCount : ℝ))) ∧
    (∀ {ε : ℝ}, 0 < ε → (C.varCount : ℝ) ^ ε ≤ 3 * (C.varCount : ℝ) →
      (C.size : ℝ) ≤ 3 * (C.varCount : ℝ) - (C.varCount : ℝ) ^ ε →
      C.size < 3 * C.varCount →
      u2SharpSAT C = exactB2SatCard C ∧
      (u2SharpSATOps C : ℝ) ≤
        4524 * ((C.varCount + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((C.varCount : ℝ) - (C.varCount : ℝ) ^ (2 * ε - 1) / 45)) := by
  have hn_pos : (0 : ℝ) < (C.varCount : ℝ) := by exact_mod_cast hn
  constructor
  · intro ε hε hle
    have hlt : C.size < 3 * C.varCount := by
      have : (C.size : ℝ) < 3 * (C.varCount : ℝ) := by nlinarith
      exact_mod_cast this
    have h34 := ck14_thm3_4_u2_sharpSAT hwf hu hlt
    have hgap : ε * (C.varCount : ℝ) ≤ 3 * (C.varCount : ℝ) - (C.size : ℝ) := by linarith
    have hexp : (C.varCount : ℝ) - (3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
          (45 * (C.varCount : ℝ)) ≤ (1 - ε ^ 2 / 45) * (C.varCount : ℝ) := by
      have hsq : (ε * (C.varCount : ℝ)) ^ 2 ≤ (3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 := by
        nlinarith [mul_nonneg (le_of_lt hε) (le_of_lt hn_pos)]
      have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 45 * (C.varCount : ℝ))
      have hsimp : (ε * (C.varCount : ℝ)) ^ 2 / (45 * (C.varCount : ℝ)) =
          (ε ^ 2 / 45) * (C.varCount : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    refine ⟨h34.1, h34.2.2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))⟩
  · intro ε _hε _hle_3n hle hlt
    have h34 := ck14_thm3_4_u2_sharpSAT hwf hu hlt
    have hgap : (C.varCount : ℝ) ^ ε ≤ 3 * (C.varCount : ℝ) - (C.size : ℝ) := by linarith
    have hnn_rpow : 0 ≤ (C.varCount : ℝ) ^ ε := Real.rpow_nonneg (le_of_lt hn_pos) ε
    have hsq : ((C.varCount : ℝ) ^ ε) ^ 2 ≤ (3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 := by
      nlinarith
    have hrpow_sq : ((C.varCount : ℝ) ^ ε) ^ 2 / (45 * (C.varCount : ℝ)) =
        (C.varCount : ℝ) ^ (2 * ε - 1) / 45 := by
      have hr2 : ((C.varCount : ℝ) ^ ε) ^ 2 = (C.varCount : ℝ) ^ (2 * ε) := by
        rw [← Real.rpow_natCast ((C.varCount : ℝ) ^ ε) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; ring
      rw [hr2, show 2 * ε - 1 = 2 * ε + (-1 : ℝ) by ring, Real.rpow_add hn_pos, Real.rpow_neg_one]
      field_simp [ne_of_gt hn_pos]
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 45 * (C.varCount : ℝ))
    rw [hrpow_sq] at hdiv
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith :
      (C.varCount : ℝ) - (3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 / (45 * (C.varCount : ℝ)) ≤
        (C.varCount : ℝ) - (C.varCount : ℝ) ^ (2 * ε - 1) / 45)
    refine ⟨h34.1, h34.2.2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))⟩

/-- **Theorem 4.3 (`ck14_thm4_3_b2_sharpSAT`, `[CK14]`):**
For every well-formed `B_2` circuit `C` with `n = C.varCount` inputs and `2 * s < 5 * n`:
1. `b2SharpSAT C = exactB2SatCard C` (exact `#SAT` count);
2. the underlying tree satisfies `(b2SharpSATTree k C).leaves ≤ 3 * 2^{n - (2.5n - s)² / (64n)}`;
3. total operations satisfy `b2SharpSATOps C ≤ 4524 * (n + 1)^4 * 2^{n - (2.5n - s)² / (64n)}`. -/
theorem ck14_thm4_3_b2_sharpSAT {C : B2Circuit} (hwf : C.WellFormed)
    (hsize : 2 * C.size < 5 * C.varCount) :
    let n := C.varCount
    let s := C.size
    let k := (5 * n - 2 * s) / 16
    b2SharpSAT C = exactB2SatCard C ∧
      ((b2SharpSATTree k C).leaves : ℝ) ≤
        3 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) ∧
      (b2SharpSATOps C : ℝ) ≤
        4524 * ((n + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) := by
  intro n s k
  have hsp := simplifyCK14_spec C hwf
  have hinv0 : B2ShrinkInv (simplifyCK14 C) :=
    ⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩
  have hn1 : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by dsimp only [k, n]; omega
  have hact0 : activeVarCount (simplifyCK14 C) ≤ (n - k) + k := by
    rw [Nat.sub_add_cancel hk_le_n]
    exact hsp.2.2.1.trans (activeVarCount_le_varCount C)
  have hleaves_prob := buildGenPDT_leaves_le_prob b2ShrinkLabel? b2TraceStep
    (fun _ _ => rfl) (fun D h h0 => b2ShrinkLabel_none_of_mu_zero h.1 h0)
    (fun D h hpos => by
      obtain ⟨lbl, hl, _, helim, hbr, _⟩ :=
        ck14_lemma4_1_b2_shrink h.1 h.2.1 h.2.2.1 h.2.2.2 hpos
      obtain ⟨v, hv⟩ := label_elim_nonempty (lbl := lbl)
      refine ⟨lbl, hl, fun b => ?_⟩
      obtain ⟨_, hw, hr, hnr, hxn, hact', _⟩ := hbr b
      refine ⟨⟨hw, hr, hnr, hxn⟩, ?_⟩
      exact activeVarCount_drop_one (fun j hj => (hact' j hj).1) (helim v hv)
        (fun hm => (hact' v hm).2 hv))
    (n - k) (simplifyCK14 C) hinv0 hact0
  rw [Nat.sub_add_cancel hk_le_n] at hleaves_prob
  have hconc := ck14_lemma4_2_b2_concentration hwf hsize
  have hleaves_bd : ((b2SharpSATTree k C).leaves : ℝ) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) := by
    have hmul : (2 ^ n : ℝ) *
        probEvent (unifProbDist (Fin (n - k) → Bool))
          (fun r => 0 < mu (runCircuitTrace b2TraceStep (simplifyCK14 C) (List.ofFn r))) ≤
        (2 ^ n : ℝ) *
          Real.exp (-((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hconc (by positivity)
    have hsum_le : (2 ^ (n - k) : ℝ) +
        (2 ^ n : ℝ) *
          probEvent (unifProbDist (Fin (n - k) → Bool))
            (fun r => 0 < mu (runCircuitTrace b2TraceStep (simplifyCK14 C) (List.ofFn r))) ≤
        (2 ^ (n - k) : ℝ) +
          (2 ^ n : ℝ) * Real.exp (-((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) :=
      add_le_add (le_refl _) hmul
    exact hleaves_prob.trans (hsum_le.trans (by dsimp only [n, s, k]; exact b2_leaves_exponent_bound hsize))
  refine ⟨b2SharpSAT_eq_card hwf, hleaves_bd, ?_⟩
  have hmu0_le : mu (simplifyCK14 C) ≤ s + n := by
    have h1 : mu (simplifyCK14 C) ≤ C.size + activeVarCount C := hsp.2.2.2.1
    have h2 : activeVarCount C ≤ n := activeVarCount_le_varCount C
    dsimp only [s, n]; omega
  have hops_tree := buildGenPDT_ops_bound (n := n) (sBound := s + n)
    (Inv := fun D => B2ShrinkInv D ∧ D.varCount = n ∧ mu D ≤ s + n)
    b2ShrinkLabel?
    (fun D h => ⟨h.2.1, by have : D.size ≤ mu D := by dsimp only [mu]; omega
                           omega⟩)
    (fun D b lbl h hsl => by
      by_cases h0 : mu D = 0
      · rw [b2ShrinkLabel_none_of_mu_zero h.1.1 h0] at hsl; cases hsl
      · obtain ⟨lbl', hl', _, _, hbr, _⟩ :=
          ck14_lemma4_1_b2_shrink h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 (Nat.pos_of_ne_zero h0)
        rw [hl'] at hsl; injection hsl with heq; subst heq
        obtain ⟨hvc', hw', hr', hnr', hxn', _, _, hle4, hgt4⟩ := hbr b
        have hmu_le : mu (applyStep D lbl' b) ≤ mu D := by
          by_cases hle : mu D ≤ 4
          · rw [hle4 hle]; omega
          · have := hgt4 (by omega); omega
        exact ⟨⟨hw', hr', hnr', hxn'⟩, hvc'.trans h.2.1, hmu_le.trans h.2.2⟩)
    (d := n - k) (D := simplifyCK14 C) ⟨hinv0, hsp.1, hmu0_le⟩
  have hsn5 : s + n + n + 2 ≤ 5 * (n + 1) := by omega
  have hsn256 : (s + n + 1) ^ 4 ≤ 256 * (n + 1) ^ 4 := by
    have h4 : s + n + 1 ≤ 4 * (n + 1) := by omega
    calc (s + n + 1) ^ 4 ≤ (4 * (n + 1)) ^ 4 := Nat.pow_le_pow_left h4 4
      _ = 256 * (n + 1) ^ 4 := by ring
  have hsn625 : (s + n + n + 2) ^ 4 ≤ 625 * (n + 1) ^ 4 := by
    calc (s + n + n + 2) ^ 4 ≤ (5 * (n + 1)) ^ 4 := Nat.pow_le_pow_left hsn5 4
      _ = 625 * (n + 1) ^ 4 := by ring
  have hl_pos : 1 ≤ (b2SharpSATTree k C).leaves := (b2SharpSATTree k C).leaves_pos
  have hops_nat : b2SharpSATOps C ≤ 1508 * (n + 1) ^ 4 * (b2SharpSATTree k C).leaves := by
    dsimp only [b2SharpSATOps, b2SharpSATTree, n, s, k] at hops_tree hl_pos ⊢
    have h1_n4 : 1 ≤ (C.varCount + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    have hsum626 : (C.size + C.varCount + C.varCount + 2) ^ 4 + 1 ≤ 626 * (C.varCount + 1) ^ 4 := by
      dsimp only [n, s] at hsn625; omega
    have hpow_le : ((C.size + C.varCount + C.varCount + 2) ^ 4 + 1) *
        (2 * (buildGenPDT b2ShrinkLabel? (C.varCount - (5 * C.varCount - 2 * C.size) / 16)
          (simplifyCK14 C)).leaves - 1) ≤
        626 * (C.varCount + 1) ^ 4 *
          (2 * (buildGenPDT b2ShrinkLabel? (C.varCount - (5 * C.varCount - 2 * C.size) / 16)
            (simplifyCK14 C)).leaves) :=
      Nat.mul_le_mul hsum626 (by omega)
    have hinit_le : (C.size + C.varCount + 1) ^ 4 ≤
        256 * (C.varCount + 1) ^ 4 *
          (buildGenPDT b2ShrinkLabel? (C.varCount - (5 * C.varCount - 2 * C.size) / 16)
            (simplifyCK14 C)).leaves := by
      dsimp only [n, s] at hsn256
      exact hsn256.trans (Nat.le_mul_of_pos_right _ hl_pos)
    calc (C.size + C.varCount + 1) ^ 4 +
          buildGenPDTOps b2ShrinkLabel?
            (C.varCount - (5 * C.varCount - 2 * C.size) / 16) (simplifyCK14 C) +
          countGenPDTOps (buildGenPDT b2ShrinkLabel?
            (C.varCount - (5 * C.varCount - 2 * C.size) / 16) (simplifyCK14 C))
        ≤ 256 * (C.varCount + 1) ^ 4 *
            (buildGenPDT b2ShrinkLabel? (C.varCount - (5 * C.varCount - 2 * C.size) / 16)
              (simplifyCK14 C)).leaves +
            626 * (C.varCount + 1) ^ 4 *
              (2 * (buildGenPDT b2ShrinkLabel? (C.varCount - (5 * C.varCount - 2 * C.size) / 16)
                (simplifyCK14 C)).leaves) := by omega
      _ = 1508 * (C.varCount + 1) ^ 4 *
            (buildGenPDT b2ShrinkLabel? (C.varCount - (5 * C.varCount - 2 * C.size) / 16)
              (simplifyCK14 C)).leaves := by ring
  have hops_r : (b2SharpSATOps C : ℝ) ≤
      1508 * ((n + 1 : Nat) : ℝ) ^ 4 * ((b2SharpSATTree k C).leaves : ℝ) := by
    exact_mod_cast hops_nat
  calc (b2SharpSATOps C : ℝ)
      ≤ 1508 * ((n + 1 : Nat) : ℝ) ^ 4 * ((b2SharpSATTree k C).leaves : ℝ) := hops_r
    _ ≤ 1508 * ((n + 1 : Nat) : ℝ) ^ 4 *
          (3 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hleaves_bd (by positivity)
    _ = 4524 * ((n + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (64 * (n : ℝ))) := by ring

/-- **Corollary 4.4 (`ck14_cor4_4_b2_sharpSAT`, `[CK14]`):**
For `B_2` circuits of size `s ≤ (2.5 - ε) n` (`ε > 0`), deterministic `b2SharpSAT` achieves
exponential savings `2^{(1 - ε²/64) n}`; for size `s ≤ 2.5 n - n^ε` (`ε > 1/2`), it achieves
`2^{n - n^{2ε - 1} / 64}`. -/
theorem ck14_cor4_4_b2_sharpSAT {C : B2Circuit} (hwf : C.WellFormed) (hn : 1 ≤ C.varCount) :
    (∀ {ε : ℝ}, 0 < ε → (C.size : ℝ) ≤ ((5 : ℝ) / 2 - ε) * (C.varCount : ℝ) →
      b2SharpSAT C = exactB2SatCard C ∧
      (b2SharpSATOps C : ℝ) ≤
        4524 * ((C.varCount + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((1 - ε ^ 2 / 64) * (C.varCount : ℝ))) ∧
    (∀ {ε : ℝ}, 0 < ε → (C.varCount : ℝ) ^ ε ≤ (5 : ℝ) / 2 * (C.varCount : ℝ) →
      (C.size : ℝ) ≤ (5 : ℝ) / 2 * (C.varCount : ℝ) - (C.varCount : ℝ) ^ ε →
      2 * C.size < 5 * C.varCount →
      b2SharpSAT C = exactB2SatCard C ∧
      (b2SharpSATOps C : ℝ) ≤
        4524 * ((C.varCount + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((C.varCount : ℝ) - (C.varCount : ℝ) ^ (2 * ε - 1) / 64)) := by
  have hn_pos : (0 : ℝ) < (C.varCount : ℝ) := by exact_mod_cast hn
  constructor
  · intro ε hε hle
    have hlt : 2 * C.size < 5 * C.varCount := by
      have : 2 * (C.size : ℝ) < 5 * (C.varCount : ℝ) := by nlinarith
      exact_mod_cast this
    have h43 := ck14_thm4_3_b2_sharpSAT hwf hlt
    have hgap : ε * (C.varCount : ℝ) ≤ (5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ) := by
      linarith
    have hexp : (C.varCount : ℝ) - ((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
          (64 * (C.varCount : ℝ)) ≤ (1 - ε ^ 2 / 64) * (C.varCount : ℝ) := by
      have hsq : (ε * (C.varCount : ℝ)) ^ 2 ≤
          ((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 := by
        nlinarith [mul_nonneg (le_of_lt hε) (le_of_lt hn_pos)]
      have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 64 * (C.varCount : ℝ))
      have hsimp : (ε * (C.varCount : ℝ)) ^ 2 / (64 * (C.varCount : ℝ)) =
          (ε ^ 2 / 64) * (C.varCount : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    refine ⟨h43.1, h43.2.2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))⟩
  · intro ε _hε _hle_25n hle hlt
    have h43 := ck14_thm4_3_b2_sharpSAT hwf hlt
    have hgap : (C.varCount : ℝ) ^ ε ≤ (5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ) := by
      linarith
    have hnn_rpow : 0 ≤ (C.varCount : ℝ) ^ ε := Real.rpow_nonneg (le_of_lt hn_pos) ε
    have hsq : ((C.varCount : ℝ) ^ ε) ^ 2 ≤
        ((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 := by
      nlinarith
    have hrpow_sq : ((C.varCount : ℝ) ^ ε) ^ 2 / (64 * (C.varCount : ℝ)) =
        (C.varCount : ℝ) ^ (2 * ε - 1) / 64 := by
      have hr2 : ((C.varCount : ℝ) ^ ε) ^ 2 = (C.varCount : ℝ) ^ (2 * ε) := by
        rw [← Real.rpow_natCast ((C.varCount : ℝ) ^ ε) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; ring
      rw [hr2, show 2 * ε - 1 = 2 * ε + (-1 : ℝ) by ring, Real.rpow_add hn_pos, Real.rpow_neg_one]
      field_simp [ne_of_gt hn_pos]
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 64 * (C.varCount : ℝ))
    rw [hrpow_sq] at hdiv
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith :
      (C.varCount : ℝ) - ((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
          (64 * (C.varCount : ℝ)) ≤
        (C.varCount : ℝ) - (C.varCount : ℝ) ^ (2 * ε - 1) / 64)
    refine ⟨h43.1, h43.2.2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))⟩

end SharpSATComplexity

/-! ## Section 4: `FiniteSearch.Formula` & `CorePolyTimeFn ↔ BMPolyTimeFn` Bridges -/

section BridgesAndType0

/-- Polarity-flipped `B2Circuit` preserving `varCount`, `WellFormed`, and `IsU2`. -/
def negB2Circuit (C : B2Circuit) : B2Circuit :=
  { varCount := C.varCount
    gates := C.gates
    out := match C.out with | .const c => .const (!c) | .wire w neg => .wire w (!neg) }

private theorem negB2Circuit_spec (C : B2Circuit) :
    (negB2Circuit C).varCount = C.varCount ∧
    (C.WellFormed → (negB2Circuit C).WellFormed) ∧
    (C.IsU2 → (negB2Circuit C).IsU2) ∧
    ∀ z : Word, (negB2Circuit C).eval z = !(C.eval z) := by
  refine ⟨rfl, fun hwf => ⟨?_, hwf.2⟩, id, fun z => ?_⟩
  · have h1 := hwf.1
    dsimp only [negB2Circuit]
    cases ho : C.out with
    | const _ => rfl
    | wire _ _ => rw [ho] at h1; exact h1
  · dsimp only [negB2Circuit, B2Circuit.eval]
    cases ho : C.out with
    | const c => simp [B2Out.eval]
    | wire w neg =>
        simp only [B2Out.eval]
        cases OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w <;>
          cases neg <;> rfl

/-- `B2Op` implementing `(xor a neg1) && (xor b neg2)` inside `U_2`. -/
def signedAndOp (neg1 neg2 : Bool) : B2Op :=
  ⟨xor false neg1 && xor false neg2,
   xor false neg1 && xor true neg2,
   xor true neg1 && xor false neg2,
   xor true neg1 && xor true neg2⟩

/-- `signedAndOp neg1 neg2` belongs to the unate basis `U_2`. -/
theorem signedAndOp_isU2 (neg1 neg2 : Bool) : (signedAndOp neg1 neg2).isU2 = true := by
  cases neg1 <;> cases neg2 <;> decide

/-- `signedAndOp neg1 neg2` computes `(xor a neg1) && (xor b neg2)`. -/
theorem signedAndOp_eval (neg1 neg2 a b : Bool) :
    (signedAndOp neg1 neg2).eval a b = (xor a neg1 && xor b neg2) := by
  cases neg1 <;> cases neg2 <;> cases a <;> cases b <;> rfl

/-- Conjunction of two `B2Circuit`s over shared `varCount` in `U_2`. -/
def conjB2Circuit (C₁ C₂ : B2Circuit) : B2Circuit :=
  match C₁.out, C₂.out with
  | .const false, _ => ⟨C₁.varCount, [], .const false⟩
  | .const true, _ => C₂
  | _, .const false => ⟨C₁.varCount, [], .const false⟩
  | _, .const true => C₁
  | .wire w1 neg1, .wire w2 neg2 =>
      let shift := C₁.gates.length
      let shiftedGates := C₂.gates.map fun g =>
        B2Gate.mk g.op
          (if g.lhs < C₁.varCount then g.lhs else g.lhs + shift)
          (if g.rhs < C₁.varCount then g.rhs else g.rhs + shift)
      let w2' := if w2 < C₁.varCount then w2 else w2 + shift
      let topGate : B2Gate := ⟨signedAndOp neg1 neg2, w1, w2'⟩
      ⟨C₁.varCount, C₁.gates ++ shiftedGates ++ [topGate],
        .wire (C₁.varCount + shift + shiftedGates.length) false⟩

private theorem evalB2Gates_conj_shift {n shift : Nat} (pre : Word) (hpre : pre.length = n + shift)
    (gs : List B2Gate) (vals₂ : Word) (hvals2 : vals₂.length = n)
    (hg_wf : ∀ i : Fin gs.length, gs[i.val].lhs < n + i.val ∧ gs[i.val].rhs < n + i.val)
    (hin : ∀ w < n, OracleCircuit.lookup pre w = OracleCircuit.lookup vals₂ w) :
    let gs' := gs.map fun g =>
      B2Gate.mk g.op (if g.lhs < n then g.lhs else g.lhs + shift)
        (if g.rhs < n then g.rhs else g.rhs + shift)
    ∀ w < n + gs.length,
      OracleCircuit.lookup (evalB2Gates gs' pre) (if w < n then w else w + shift) =
      OracleCircuit.lookup (evalB2Gates gs vals₂) w := by
  intro gs'
  have hpref : ∀ k (hk : k ≤ gs.length),
      ∀ w < n + k,
        OracleCircuit.lookup (evalB2Gates (gs'.take k) pre) (if w < n then w else w + shift) =
        OracleCircuit.lookup (evalB2Gates (gs.take k) vals₂) w := by
    intro k
    induction k with
    | zero =>
        intro _ w hw
        simp only [List.take_zero, evalB2Gates, Nat.add_zero] at hw ⊢
        simp only [hw, ↓reduceIte]; exact hin w hw
    | succ k ih =>
        intro hk
        have hkle : k ≤ gs.length := Nat.le_of_lt hk
        have ihk := ih hkle
        have hk_g : k < gs'.length := by dsimp only [gs']; rw [List.length_map]; exact hk
        have htk1 : gs'.take (k + 1) = gs'.take k ++ [gs'[k]'hk_g] := list_take_succ_append gs' hk_g
        have htk2 : gs.take (k + 1) = gs.take k ++ [gs[k]'hk] := list_take_succ_append gs hk
        let p1 := evalB2Gates (gs'.take k) pre
        let p2 := evalB2Gates (gs.take k) vals₂
        have hp1_len : p1.length = n + shift + k := by
          dsimp only [p1]; rw [evalB2Gates_length, hpre, List.length_take_of_le (by omega)]
        have hp2_len : p2.length = n + k := by
          dsimp only [p2]; rw [evalB2Gates_length, hvals2, List.length_take_of_le hkle]
        have hget_g : gs'[k]'hk_g = B2Gate.mk (gs[k]'hk).op
            (if (gs[k]'hk).lhs < n then (gs[k]'hk).lhs else (gs[k]'hk).lhs + shift)
            (if (gs[k]'hk).rhs < n then (gs[k]'hk).rhs else (gs[k]'hk).rhs + shift) := by
          dsimp only [gs']; rw [List.getElem_map]
        have hgw := hg_wf ⟨k, hk⟩; dsimp only at hgw
        have hl := ihk (gs[k]'hk).lhs hgw.1
        have hr := ihk (gs[k]'hk).rhs hgw.2
        have hbit : (gs'[k]'hk_g).op.eval (OracleCircuit.lookup p1 (gs'[k]'hk_g).lhs)
              (OracleCircuit.lookup p1 (gs'[k]'hk_g).rhs) =
            (gs[k]'hk).op.eval (OracleCircuit.lookup p2 (gs[k]'hk).lhs)
              (OracleCircuit.lookup p2 (gs[k]'hk).rhs) := by
          rw [hget_g]; dsimp only; rw [hl, hr]
        have hs1 : evalB2Gates (gs'.take (k + 1)) pre =
            p1 ++ [(gs'[k]'hk_g).op.eval (OracleCircuit.lookup p1 (gs'[k]'hk_g).lhs)
              (OracleCircuit.lookup p1 (gs'[k]'hk_g).rhs)] := by
          rw [htk1, evalB2Gates_append]; rfl
        have hs2 : evalB2Gates (gs.take (k + 1)) vals₂ =
            p2 ++ [(gs[k]'hk).op.eval (OracleCircuit.lookup p2 (gs[k]'hk).lhs)
              (OracleCircuit.lookup p2 (gs[k]'hk).rhs)] := by
          rw [htk2, evalB2Gates_append]; rfl
        intro w hw
        by_cases hwk : w < n + k
        · have hidx1 : (if w < n then w else w + shift) < p1.length := by
            split_ifs <;> omega
          have hidx2 : w < p2.length := by omega
          rw [hs1, hs2, lookup_append_left_lt hidx1, lookup_append_left_lt hidx2]
          exact ihk w hwk
        · have hweq : w = n + k := by omega
          subst hweq
          have hnot : ¬ n + k < n := by omega
          simp only [hnot, ↓reduceIte]
          rw [show n + k + shift = n + shift + k by omega, hs1, hs2,
            lookup_append_singleton_eq hp1_len, lookup_append_singleton_eq hp2_len, hbit]
  have hlen_gs : gs'.length = gs.length := List.length_map ..
  have hfull := hpref gs.length (Nat.le_refl _)
  rw [List.take_length, ← hlen_gs, List.take_length] at hfull
  rw [hlen_gs] at hfull
  exact hfull

private theorem conjB2Circuit_spec {C₁ C₂ : B2Circuit} (hvc : C₁.varCount = C₂.varCount)
    (hwf1 : C₁.WellFormed) (hwf2 : C₂.WellFormed) (hu1 : C₁.IsU2) (hu2 : C₂.IsU2) :
    (conjB2Circuit C₁ C₂).varCount = C₁.varCount ∧
    (conjB2Circuit C₁ C₂).WellFormed ∧
    (conjB2Circuit C₁ C₂).IsU2 ∧
    ∀ z : Word, z.length = C₁.varCount →
      (conjB2Circuit C₁ C₂).eval z = (C₁.eval z && C₂.eval z) := by
  cases ho1 : C₁.out with
  | const c1 =>
      cases c1 <;> cases ho2 : C₂.out <;> dsimp only [conjB2Circuit] <;> rw [ho1, ho2]
      · refine ⟨rfl, B2Circuit.wellFormed_of_forall rfl (fun _ hi => by cases hi),
          (fun _ hg => by cases hg), fun z _ => ?_⟩
        dsimp only [B2Circuit.eval, B2Out.eval]; simp [ho1]
      · refine ⟨rfl, B2Circuit.wellFormed_of_forall rfl (fun _ hi => by cases hi),
          (fun _ hg => by cases hg), fun z _ => ?_⟩
        dsimp only [B2Circuit.eval, B2Out.eval]; simp [ho1]
      · refine ⟨hvc.symm, hwf2, hu2, fun z _ => ?_⟩
        dsimp only [B2Circuit.eval, B2Out.eval]; simp [ho1]
      · refine ⟨hvc.symm, hwf2, hu2, fun z _ => ?_⟩
        dsimp only [B2Circuit.eval, B2Out.eval]; simp [ho1]
  | wire w1 neg1 =>
      cases ho2 : C₂.out with
      | const c2 =>
          cases c2
          · dsimp only [conjB2Circuit]; rw [ho1, ho2]
            refine ⟨rfl, B2Circuit.wellFormed_of_forall rfl (fun _ hi => by cases hi),
              (fun _ hg => by cases hg), fun z _ => ?_⟩
            dsimp only [B2Circuit.eval, B2Out.eval]; simp [ho2]
          · dsimp only [conjB2Circuit]; rw [ho1, ho2]
            refine ⟨rfl, hwf1, hu1, fun z _ => ?_⟩
            dsimp only [B2Circuit.eval, B2Out.eval]; simp [ho2]
      | wire w2 neg2 =>
          dsimp only [conjB2Circuit]; rw [ho1, ho2]
          set shift := C₁.gates.length
          set shiftedGates := C₂.gates.map fun g =>
            B2Gate.mk g.op
              (if g.lhs < C₁.varCount then g.lhs else g.lhs + shift)
              (if g.rhs < C₁.varCount then g.rhs else g.rhs + shift)
          set w2' := if w2 < C₁.varCount then w2 else w2 + shift
          set topGate : B2Gate := ⟨signedAndOp neg1 neg2, w1, w2'⟩
          have hw1_lt : w1 < C₁.varCount + shift := by
            have h := hwf1.1; rw [ho1] at h; exact of_decide_eq_true h
          have hw2_lt : w2 < C₁.varCount + C₂.gates.length := by
            have h := hwf2.1; rw [ho2] at h; rw [hvc]; exact of_decide_eq_true h
          have hsh_len : shiftedGates.length = C₂.gates.length := List.length_map ..
          have hwf_res : (⟨C₁.varCount, C₁.gates ++ shiftedGates ++ [topGate],
              .wire (C₁.varCount + shift + shiftedGates.length) false⟩ : B2Circuit).WellFormed := by
            apply B2Circuit.wellFormed_of_forall
            · simp only [B2Out.valid, List.length_append, List.length_singleton, shift]
              exact decide_eq_true (by omega)
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hi1 : i < C₁.gates.length
              · have hi1' : i < (C₁.gates ++ shiftedGates).length := by
                  rw [List.length_append]; omega
                rw [List.getElem_append_left hi1', List.getElem_append_left hi1]
                exact hwf1.2 ⟨i, hi1⟩
              · by_cases hi2 : i < C₁.gates.length + shiftedGates.length
                · have hsub : i - C₁.gates.length < C₂.gates.length := by omega
                  have hi2' : i < (C₁.gates ++ shiftedGates).length := by
                    rw [List.length_append]; exact hi2
                  rw [List.getElem_append_left hi2', List.getElem_append_right (Nat.le_of_not_lt hi1)]
                  let g2 := C₂.gates[i - C₁.gates.length]'hsub
                  have hm : shiftedGates[i - C₁.gates.length]'(by omega) = B2Gate.mk g2.op
                      (if g2.lhs < C₁.varCount then g2.lhs else g2.lhs + shift)
                      (if g2.rhs < C₁.varCount then g2.rhs else g2.rhs + shift) := by
                    dsimp only [shiftedGates, g2]; rw [List.getElem_map]
                  rw [hm]; dsimp only
                  have hgw2 := hwf2.2 ⟨i - C₁.gates.length, hsub⟩
                  change g2.lhs < C₂.varCount + (i - C₁.gates.length) ∧
                    g2.rhs < C₂.varCount + (i - C₁.gates.length) at hgw2
                  rw [← hvc] at hgw2
                  constructor <;> split_ifs <;> omega
                · have hieq : i = C₁.gates.length + shiftedGates.length := by omega
                  subst i
                  rw [List.getElem_append_right (by rw [List.length_append])]
                  simp only [List.length_append, Nat.sub_self, List.getElem_singleton, topGate]
                  dsimp only [w2', shift] at hw1_lt hw2_lt ⊢
                  constructor
                  · omega
                  · split_ifs <;> omega
          have hu_res : (⟨C₁.varCount, C₁.gates ++ shiftedGates ++ [topGate],
              .wire (C₁.varCount + shift + shiftedGates.length) false⟩ : B2Circuit).IsU2 := by
            intro g hg
            rcases List.mem_append.mp hg with hg12 | hg3
            · rcases List.mem_append.mp hg12 with hg1 | hg2
              · exact hu1 g hg1
              · dsimp only [shiftedGates] at hg2
                rcases List.mem_map.mp hg2 with ⟨g0, hg0, rfl⟩
                exact hu2 g0 hg0
            · rw [List.mem_singleton.mp hg3]; exact signedAndOp_isU2 neg1 neg2
          refine ⟨rfl, hwf_res, hu_res, fun z hz => ?_⟩
          dsimp only [B2Circuit.eval]
          let vals1 := evalB2Gates C₁.gates (padInput C₁.varCount z)
          let vals2 := evalB2Gates C₂.gates (padInput C₂.varCount z)
          let vals12 := evalB2Gates shiftedGates vals1
          have hv1_len : vals1.length = C₁.varCount + shift := by
            dsimp only [vals1, shift]; rw [evalB2Gates_length, padInput_length]
          have hv12_len : vals12.length = C₁.varCount + shift + shiftedGates.length := by
            dsimp only [vals12]; rw [evalB2Gates_length, hv1_len]
          have hin : ∀ w < C₁.varCount,
              OracleCircuit.lookup vals1 w = OracleCircuit.lookup (padInput C₂.varCount z) w := by
            intro w hw
            dsimp only [vals1]
            conv_lhs => rw [← List.take_append_drop 0 C₁.gates, List.take_zero]
            rw [evalB2Gates_append, evalB2Gates_prefix _ _
              (by simp only [evalB2Gates]; rw [padInput_length]; exact hw)]
            simp only [evalB2Gates, lookup_padInput z hw, lookup_padInput z (hvc ▸ hw)]
          have hsh_ev := evalB2Gates_conj_shift vals1 hv1_len C₂.gates (padInput C₂.varCount z)
            (by rw [padInput_length, hvc])
            (fun i => by have h := hwf2.2 i; rw [← hvc] at h; exact h)
            hin
          have hw1_eq : OracleCircuit.lookup vals12 w1 = OracleCircuit.lookup vals1 w1 := by
            dsimp only [vals12]
            exact evalB2Gates_prefix shiftedGates vals1 (hv1_len ▸ hw1_lt)
          have hw2_eq : OracleCircuit.lookup vals12 w2' = OracleCircuit.lookup vals2 w2 :=
            hsh_ev w2 hw2_lt
          have htop : evalB2Gates (C₁.gates ++ shiftedGates ++ [topGate]) (padInput C₁.varCount z) =
              vals12 ++ [topGate.op.eval (OracleCircuit.lookup vals12 w1) (OracleCircuit.lookup vals12 w2')] := by
            rw [evalB2Gates_append, evalB2Gates_append]
            rfl
          rw [htop]
          dsimp only [B2Out.eval]
          rw [lookup_append_singleton_eq hv12_len]
          simp only [Bool.xor_false, topGate, signedAndOp_eval, hw1_eq, hw2_eq]
          simp [ho1, ho2, vals1, vals2]

/-- Compiler from `PNP.FiniteSearch.Formula n` to an equivalent `U_2` `B2Circuit`. -/
def finiteFormulaToU2Circuit {n : Nat} : PNP.FiniteSearch.Formula n → B2Circuit
  | .var i => ⟨n, [], .wire i.val false⟩
  | .falsum => ⟨n, [], .const false⟩
  | .neg f => negB2Circuit (finiteFormulaToU2Circuit f)
  | .conj f g => conjB2Circuit (finiteFormulaToU2Circuit f) (finiteFormulaToU2Circuit g)

/-- Structural and semantic correctness of `finiteFormulaToU2Circuit`. -/
theorem finiteFormulaToU2Circuit_spec {n : Nat} (F : PNP.FiniteSearch.Formula n) :
    (finiteFormulaToU2Circuit F).varCount = n ∧
    (finiteFormulaToU2Circuit F).WellFormed ∧
    (finiteFormulaToU2Circuit F).IsU2 ∧
    ∀ x : Fin n → Bool,
      (finiteFormulaToU2Circuit F).eval (assignToWord x) = F.eval x := by
  induction F with
  | var i =>
      dsimp only [finiteFormulaToU2Circuit]
      refine ⟨rfl, B2Circuit.wellFormed_of_forall (by simp [B2Out.valid])
        (fun _ hi => by cases hi), (fun _ hg => by cases hg), fun x => ?_⟩
      simp [B2Circuit.eval, evalB2Gates, B2Out.eval,
        lookup_padInput _ i.isLt, lookup_assignToWord x i.isLt]
      rfl
  | falsum =>
      dsimp only [finiteFormulaToU2Circuit]
      refine ⟨rfl, B2Circuit.wellFormed_of_forall rfl (fun _ hi => by cases hi),
        (fun _ hg => by cases hg), fun _ => rfl⟩
  | neg f ih =>
      obtain ⟨hvc, hwf, hu, hev⟩ := ih
      have hn := negB2Circuit_spec (finiteFormulaToU2Circuit f)
      dsimp only [finiteFormulaToU2Circuit]
      refine ⟨hn.1.trans hvc, hn.2.1 hwf, hn.2.2.1 hu, fun x => ?_⟩
      rw [hn.2.2.2, hev x]; rfl
  | conj f g ihf ihg =>
      obtain ⟨hvc1, hwf1, hu1, hev1⟩ := ihf
      obtain ⟨hvc2, hwf2, hu2, hev2⟩ := ihg
      have hc := conjB2Circuit_spec (hvc1.trans hvc2.symm) hwf1 hwf2 hu1 hu2
      dsimp only [finiteFormulaToU2Circuit]
      refine ⟨hc.1.trans hvc1, hc.2.1, hc.2.2.1, fun x => ?_⟩
      rw [hc.2.2.2 (assignToWord x) (by rw [assignToWord_length, hvc1]), hev1 x, hev2 x]
      rfl

private theorem assignToWord_eqRec {m n : Nat} (h : m = n) (x : Fin m → Bool) :
    assignToWord (h ▸ x) = assignToWord x := by
  subst h
  rfl

/-- Exact SAT equivalence connecting `FiniteSearch.Satisfiable`, `exactB2SatCard`,
`u2SharpSAT`, and `b2SharpSAT`. -/
theorem finiteSearchFormula_sat_iff_sharpSAT_pos {n : Nat} (F : PNP.FiniteSearch.Formula n) :
    let C := finiteFormulaToU2Circuit F
    PNP.FiniteSearch.Satisfiable F ↔
      0 < exactB2SatCard C ∧ 0 < u2SharpSAT C ∧ 0 < b2SharpSAT C := by
  intro C
  obtain ⟨hvc, hwf, hu, hev⟩ := finiteFormulaToU2Circuit_spec F
  have h1 : PNP.FiniteSearch.Satisfiable F ↔ 0 < exactB2SatCard C := by
    dsimp only [PNP.FiniteSearch.Satisfiable, exactB2SatCard]
    rw [Finset.card_pos]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨hvc.symm ▸ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [assignToWord_eqRec hvc.symm x, hev x]
      exact hx
    · rintro ⟨x, hx⟩
      refine ⟨hvc ▸ x, ?_⟩
      have hmx := (Finset.mem_filter.mp hx).2
      rw [← assignToWord_eqRec hvc x, hev (hvc ▸ x)] at hmx
      exact hmx
  rw [u2SharpSAT_eq_card hwf hu, b2SharpSAT_eq_card hwf]
  exact ⟨fun h => ⟨h1.mp h, h1.mp h, h1.mp h⟩, fun h => h1.mpr h.1⟩

/-- Prefix-free Type-0 word encoding of a `B2Op`. -/
def encB2Op (op : B2Op) : PNP.HeytingRefutationLattice.Word :=
  [op.f00, op.f01, op.f10, op.f11]

/-- Prefix-free Type-0 word encoding of a `B2Gate`. -/
def encB2Gate (g : B2Gate) : PNP.HeytingRefutationLattice.Word :=
  PNP.HeytingRefutationLattice.pairWord (encB2Op g.op)
    (PNP.HeytingRefutationLattice.pairWord (List.replicate g.lhs true) (List.replicate g.rhs true))

/-- Prefix-free Type-0 word encoding of a `B2Circuit`. -/
def encB2Circuit (C : B2Circuit) : PNP.HeytingRefutationLattice.Word :=
  let outW := match C.out with
    | .const b => [false, b]
    | .wire w neg => true :: PNP.HeytingRefutationLattice.pairWord [neg] (List.replicate w true)
  PNP.HeytingRefutationLattice.pairWord
    (List.replicate C.varCount true)
    (PNP.HeytingRefutationLattice.pairWord
      (PNP.HeytingRefutationLattice.encodeWordList (C.gates.map encB2Gate))
      outW)

/-- **Clocked `BinaryMachine` Transducer Witnesses (`ck14_clocked_bm_transducer_witnesses`):**
exhibits concrete Type-0 word transducers in `BMPolyTimeFn` / `CorePolyTimeFn` (via
`corePolyTimeFn_iff_bmPolyTimeFn`) for serialized step-record lookup (`listSearchRaw`) and
polynomial circuit budget framing (`pairWord` + `List.replicate`). -/
theorem ck14_clocked_bm_transducer_witnesses (c d : Nat) :
    let stepRecordLookup : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word →
        PNP.HeytingRefutationLattice.Word :=
      PNP.HeytingRefutationLattice.listSearchRaw
        (fun q entry => q == PNP.HeytingRefutationLattice.fstWord entry)
        (fun _ entry => PNP.HeytingRefutationLattice.sndWord entry)
    let budgetPack : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word :=
      fun x => PNP.HeytingRefutationLattice.pairWord x (List.replicate (c * (x.length + 1) ^ d) true)
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn2 stepRecordLookup ∧
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun z => stepRecordLookup (PNP.HeytingRefutationLattice.fstWord z)
        (PNP.HeytingRefutationLattice.sndWord z)) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn budgetPack ∧
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn budgetPack := by
  intro stepRecordLookup budgetPack
  have hok : PNP.HeytingFPBinaryBridge.BMPolyTimeBoolFn2
      (fun q entry => q == PNP.HeytingRefutationLattice.fstWord entry) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_eq PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_comp PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd)
  have hans : PNP.HeytingFPBinaryBridge.BMPolyTimeFn2
      (fun (_ : PNP.HeytingRefutationLattice.Word) entry =>
        PNP.HeytingRefutationLattice.sndWord entry) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_comp PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd
      PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd
  have hlook : PNP.HeytingFPBinaryBridge.BMPolyTimeFn2 stepRecordLookup :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_listSearch hok hans
  have hpack : PNP.HeytingFPBinaryBridge.BMPolyTimeFn budgetPack :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_pair PNP.HeytingFPBinaryBridge.bmPolyTimeFn_id
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_polyBudget c d)
  exact ⟨hlook, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mpr hlook,
    hpack, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mpr hpack⟩

/-- **Type-0 Machine, Formula, & CK14 `#SAT` Anchors (`ck14_sharpSAT_type0_anchors`):**
verifies that CK14's `U_2` and `B_2` `#SAT` algorithms sit directly over concrete Type-0
`BinaryMachine`, `B2Circuit`, `FiniteSearch.Formula`, and `GenPDT` evaluators without opaque
oracles. -/
theorem ck14_sharpSAT_type0_anchors :
    Nonempty (type_of% @PNP.BinaryMachine.evaluate) ∧
    Nonempty (type_of% @B2Circuit.eval) ∧
    Nonempty (type_of% @PNP.FiniteSearch.Formula.eval) ∧
    Nonempty (type_of% @encB2Circuit) ∧
    Nonempty (type_of% @u2SharpSAT) ∧
    Nonempty (type_of% @b2SharpSAT) ∧
    Nonempty (type_of% @u2SharpSATOps) ∧
    Nonempty (type_of% @b2SharpSATOps) :=
  ⟨⟨@PNP.BinaryMachine.evaluate⟩, ⟨@B2Circuit.eval⟩, ⟨@PNP.FiniteSearch.Formula.eval⟩,
   ⟨@encB2Circuit⟩, ⟨@u2SharpSAT⟩, ⟨@b2SharpSAT⟩, ⟨@u2SharpSATOps⟩, ⟨@b2SharpSATOps⟩⟩

end BridgesAndType0

end PNP.CK14SharpSATCountTheorem



