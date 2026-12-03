/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.PaturiMinskyPapertSymCore
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bernstein, Markov, Ehlich–Zeller, Coppersmith–Rivlin, and Paturi's $\Omega(\sqrt{n \cdot m(f)})$ Lower Bound

This module establishes the classical approximation-theoretic inequalities and Paturi's
unconditional lower bound on the approximate polynomial degree of every symmetric Boolean
function (*STOC 1992*, pp. 468–474, `doi:10.1145/129712.129758`):

1. **Analytic & Interpolation Preliminaries:**
   - Complex unit-circle polynomial lift (`circleLift`) turning trigonometric sums of degree
     `d` into complex polynomials of degree `≤ 2d`, together with unit-circle injectivity on
     half-open intervals of length `2π`.
   - Iterated Rolle's theorem (`exists_iterate_deriv_eq_zero_of_strictMono`) and exact Cauchy
     interpolation remainder (`cauchy_interpolation_remainder`) for `Lagrange.interpolate`.
2. **Bernstein's and Markov Brothers' Inequalities:**
   - **Bernstein's Inequality (`bernstein_deriv_bound`):** For `q : ℝ[X]` with `natDegree ≤ d`
     and `|q(x)| ≤ M` on `[-1, 1]`, `|q'(x)| ≤ d · M / √(1 - x²)` for every `x ∈ (-1, 1)`.
   - **Markov Brothers' Exact Inequality (`markov_brothers_bound`):** Under the same
     hypotheses, `|q'(x)| ≤ d² · M` for every `x ∈ [-1, 1]`.
   - **Higher-Order Markov Bound (`iterated_markov_bound`):** For every order `k` and
     `x ∈ [-1, 1]`, `|q^{(k)}(x)| ≤ 2^k · T_d^{(k)}(1) · M`, together with
     `T_d^{(k)}(1) ≤ d^{2k} / k!`.
3. **Ehlich–Zeller (1964) & Coppersmith–Rivlin (1992) Discrete-to-Continuous Bounds:**
   - `ehlich_zeller_discrete_sup_bound`: If `d² ≤ n / 2` and `|Q| ≤ M` on the equispaced grid
     `{-1 + 2j / n : 0 ≤ j ≤ n}`, then `|Q| ≤ 2M` on all of `[-1, 1]`.
   - `coppersmith_rivlin_discrete_sup_bound`: For `20 d < n`, `|Q| ≤ 2^{48 d² / n + 8} · M` on
     all of `[-1, 1]`, via Lagrange Lebesgue-constant bounds and Cauchy remainder damping.
4. **Paturi's $\Omega(\sqrt{n \cdot m(f)})$ Lower Bound:**
   - Formal cosine-sum algebra (`CosSum`), Fejér damping kernel (`fejerCosSum`), and symmetric
     cosine localization polynomial (`toEvenSymPoly`).
   - `paturi_univariate_lower_bound` and `paturi_symmetric_lower_bound`: For `0 ≤ ε < 1/2`,
     every non-constant symmetric `f` of `n` bits obeys `c(ε) · √(n · m(f)) ≤ approxDeg f ε`.
-/

namespace PNP.PaturiSymApprox

open scoped BigOperators

/-! ## Section 1: Unit-Circle Lifting, Iterated Rolle, and Cauchy Interpolation Remainder -/

/-- The map `θ ↦ Complex.exp (θ * Complex.I)` is injective on `[a, a + 2 * Real.pi)`. -/
theorem injOn_complex_exp_Ico (a : ℝ) :
    Set.InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) (Set.Ico a (a + 2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have him : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have hcongr := congrArg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] using hcongr
  have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by
    have hdiff : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [h₁.2, h₂.1]
    nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    have hdiff : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [h₁.1, h₂.2]
    nlinarith
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
  exact him

/-- Equispaced grid points on `[-1, 1]` corresponding to Hamming weights `0, 1, ..., n`. -/
noncomputable def gridPt (n j : ℕ) : ℝ :=
  -1 + 2 * (j : ℝ) / (n : ℝ)

/-- Every `j ≤ n` (`1 ≤ n`) maps to a point `gridPt n j ∈ [-1, 1]`. -/
theorem gridPt_mem_Icc {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    gridPt n j ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold gridPt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hjle : (j : ℝ) ≤ n := by exact_mod_cast hj
  constructor
  · have : 0 ≤ 2 * (j : ℝ) / (n : ℝ) := by positivity
    linarith
  · have hdiv : 2 * (j : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hnpos]
      linarith
    linarith

/-- `gridPt n` is strictly increasing in `j` for `1 ≤ n`. -/
theorem gridPt_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (gridPt n) := by
  intro i j hij
  unfold gridPt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hijr : (i : ℝ) < j := by exact_mod_cast hij
  gcongr

/-- **Iterated Rolle's Theorem for Real Polynomials (`exists_iterate_deriv_eq_zero_of_strictMono`):**
If `q : ℝ[X]` vanishes on `m + 1` strictly increasing points `t 0 < ... < t m`, then
`(Polynomial.derivative^[m] q)` vanishes at some `ξ ∈ [t 0, t m]` (strictly inside `(t 0, t m)`
whenever `1 ≤ m`). -/
theorem exists_iterate_deriv_eq_zero_of_strictMono :
    ∀ (m : ℕ) (q : Polynomial ℝ) (t : Fin (m + 1) → ℝ),
      StrictMono t → (∀ i, q.eval (t i) = 0) →
        ∃ ξ ∈ Set.Icc (t 0) (t ⟨m, Nat.lt_succ_self m⟩),
          (Polynomial.derivative^[m] q).eval ξ = 0
  | 0, q, t, _, hzero => ⟨t 0, ⟨le_refl _, le_refl _⟩, by simpa using hzero 0⟩
  | m + 1, q, t, hmono, hzero => by
      have hstep : ∀ i : Fin (m + 1),
          ∃ s ∈ Set.Ioo (t ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (t ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩),
            q.derivative.eval s = 0 := by
        intro i
        let a := t ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        let b := t ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        have hab : a < b := hmono (show (⟨i.1, _⟩ : Fin (m + 2)) < ⟨i.1 + 1, _⟩ by
          exact Nat.lt_succ_self i.1)
        have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y => q.eval y) (q.derivative.eval x) x :=
          fun x _ => q.hasDerivAt x
        have heq : q.eval a = q.eval b := by rw [hzero _, hzero _]
        exact exists_hasDerivAt_eq_zero hab (fun z _ => (q.hasDerivAt z).continuousAt.continuousWithinAt) heq hd
      choose s hs_mem hs_zero using hstep
      have hs_mono : StrictMono s := by
        intro i j hij
        have hlt1 : s i < t ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := (hs_mem i).2
        have hle2 : t ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ t ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
          apply hmono.monotone
          exact Fin.mk_le_mk.mpr (by exact Nat.succ_le_of_lt hij)
        have hlt3 : t ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < s j := (hs_mem j).1
        linarith
      obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        exists_iterate_deriv_eq_zero_of_strictMono m q.derivative s hs_mono hs_zero
      refine ⟨ξ, ?_, ?_⟩
      · have h0 : t 0 < s 0 := (hs_mem 0).1
        have hm : s ⟨m, Nat.lt_succ_self m⟩ < t ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
          (hs_mem ⟨m, Nat.lt_succ_self m⟩).2
        exact ⟨le_trans h0.le hξ_mem.1, le_trans hξ_mem.2 hm.le⟩
      · rwa [← Function.iterate_succ_apply] at hξ_zero

/-- Iterated `Polynomial.derivative` vanishes on polynomials of `natDegree < k`. -/
private theorem iterate_deriv_eq_zero_of_natDegree_lt (k : ℕ) {p : Polynomial ℝ}
    (hp : p.natDegree < k) : Polynomial.derivative^[k] p = 0 := by
  induction k generalizing p with
  | zero => exact absurd hp (Nat.not_lt_zero _)
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      rcases eq_or_ne p.natDegree 0 with h0 | hpos
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
        clear h0 hp ih
        induction k with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ihm]
      · exact ih ((Polynomial.natDegree_derivative_lt hpos).trans_le (Nat.le_of_lt_succ hp))

/-- Iterated derivative of `X ^ k` at order `k` equals `C (k! : ℝ)`. -/
private theorem iterate_deriv_X_pow (k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.X ^ k : Polynomial ℝ) =
      Polynomial.C (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsmul : ∀ (m : ℕ) (c : ℝ) (a : Polynomial ℝ),
          Polynomial.derivative^[m] (Polynomial.C c * a) =
            Polynomial.C c * Polynomial.derivative^[m] a := by
        intro m c a
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]; simp
      have hderiv : Polynomial.derivative (Polynomial.X ^ (k + 1) : Polynomial ℝ) =
          Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X ^ k := by
        rw [Polynomial.derivative_X_pow]
        simp
      rw [Function.iterate_succ_apply, hderiv, hsmul, ih, ← map_mul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- For a monic polynomial `p` of degree `k`, `(derivative^[k] p) = C (k! : ℝ)`. -/
private theorem iterate_deriv_monic_eq_factorial (k : ℕ) (p : Polynomial ℝ)
    (hmon : p.Monic) (hdeg : p.natDegree = k) :
    Polynomial.derivative^[k] p = Polynomial.C (Nat.factorial k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hp1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
    simp [hp1]
  have hlin_iter : ∀ (m : ℕ) (a b : Polynomial ℝ),
      Polynomial.derivative^[m] (a + b) =
        Polynomial.derivative^[m] a + Polynomial.derivative^[m] b := by
    intro m a b
    induction m with
    | zero => rfl
    | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ihm, Polynomial.derivative_add]
  have hsub_deg : (p - Polynomial.X ^ k).natDegree < k := by
    have hp0 : p ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hdeg; exact hk0 hdeg.symm
    have hx0 : (Polynomial.X ^ k : Polynomial ℝ) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hdeq : p.degree = (Polynomial.X ^ k : Polynomial ℝ).degree := by
      rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hx0,
        hdeg, Polynomial.natDegree_X_pow]
    have hlc : p.leadingCoeff = (Polynomial.X ^ k : Polynomial ℝ).leadingCoeff := by
      rw [hmon.leadingCoeff, (Polynomial.monic_X_pow k).leadingCoeff]
    have hlt := Polynomial.degree_sub_lt_left hdeq hp0 hlc
    rw [Polynomial.degree_eq_natDegree hp0, hdeg] at hlt
    by_cases hrem0 : p - Polynomial.X ^ k = 0
    · simp [hrem0, Nat.pos_of_ne_zero hk0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hrem0).mpr hlt
  have hdecomp : p = Polynomial.X ^ k + (p - Polynomial.X ^ k) := by ring
  rw [hdecomp, hlin_iter, iterate_deriv_X_pow k,
    iterate_deriv_eq_zero_of_natDegree_lt k hsub_deg, add_zero]

/-- **Cauchy Interpolation Remainder (`cauchy_interpolation_remainder`):**
For any polynomial `Q : ℝ[X]`, strictly monotone nodes `u 0 < u 1 < ... < u r`, and evaluation
point `x*` in the span `[u 0, u r]` with `x* ≠ u j` for all `j ≤ r`, letting
`L = Lagrange.interpolate (Finset.range (r + 1)) u (fun j => Q.eval (u j))`, there exists
`ξ ∈ [u 0, u r]` such that
`Q(x*) - L(x*) = ((derivative^[r + 1] Q).eval ξ / (r + 1)!) * ∏ j ≤ r, (x* - u j)`. -/
theorem cauchy_interpolation_remainder (Q : Polynomial ℝ) (r : ℕ) (u : ℕ → ℝ)
    (hu : StrictMono u) {xstar : ℝ} (hlo : u 0 ≤ xstar) (hhi : xstar ≤ u r)
    (hne : ∀ j ≤ r, xstar ≠ u j) :
    let L := Lagrange.interpolate (Finset.range (r + 1)) u (fun j => Q.eval (u j))
    ∃ ξ ∈ Set.Icc (u 0) (u r),
      Q.eval xstar - L.eval xstar =
        ((Polynomial.derivative^[r + 1] Q).eval ξ / ((Nat.factorial (r + 1) : ℕ) : ℝ)) *
          ∏ j ∈ Finset.range (r + 1), (xstar - u j) := by
  intro L
  let nod : Polynomial ℝ := ∏ j ∈ Finset.range (r + 1), (Polynomial.X - Polynomial.C (u j))
  have hnod_eval : nod.eval xstar = ∏ j ∈ Finset.range (r + 1), (xstar - u j) := by
    simp [nod, Polynomial.eval_prod]
  have hnod_ne : nod.eval xstar ≠ 0 := by
    rw [hnod_eval, Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hne j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  let c : ℝ := (Q.eval xstar - L.eval xstar) / nod.eval xstar
  let Φ : Polynomial ℝ := Q - L - Polynomial.C c * nod
  have hinj : Set.InjOn u (Finset.range (r + 1)) := hu.injective.injOn
  have hΦ_node : ∀ j ∈ Finset.range (r + 1), Φ.eval (u j) = 0 := by
    intro j hj
    have hL : L.eval (u j) = Q.eval (u j) :=
      Lagrange.eval_interpolate_at_node (fun k => Q.eval (u k)) hinj hj
    have hnodj : nod.eval (u j) = 0 := by
      simp only [nod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hj (by simp)
    simp [Φ, hL, hnodj]
  have hΦ_xstar : Φ.eval xstar = 0 := by
    simp [Φ, c, hnod_ne]
  -- Insert `xstar` into the strictly increasing tuple `u 0, ..., u r` to obtain `r + 2` distinct roots.
  have hex_k : ∃ k ≤ r, u k < xstar ∧ (k < r → xstar < u (k + 1)) := by
    have hlt0 : u 0 < xstar := lt_of_le_of_ne hlo (hne 0 (Nat.zero_le r)).symm
    let S := (Finset.range (r + 1)).filter fun j => u j < xstar
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ r), hlt0⟩⟩
    let k := S.max' hSne
    have hkS := Finset.max'_mem S hSne
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkS).1)
    refine ⟨k, hk_le, (Finset.mem_filter.mp hkS).2, fun hkr => ?_⟩
    have hnot : ¬ u (k + 1) < xstar := by
      intro hc
      have hmem : k + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.succ_le_of_lt hkr)), hc⟩
      have := Finset.le_max' S (k + 1) hmem
      omega
    exact lt_of_le_of_ne (not_lt.mp hnot) (hne (k + 1) (Nat.succ_le_of_lt hkr))
  obtain ⟨k, hkr, huk_lt, hku1_gt⟩ := hex_k
  let pts : Fin (r + 2) → ℝ := fun i =>
    if i.1 ≤ k then u i.1 else if i.1 = k + 1 then xstar else u (i.1 - 1)
  have hpts_mono : StrictMono pts := by
    intro i j hij
    have hstep : ∀ (a : ℕ) (ha : a + 1 < r + 2),
        pts ⟨a, Nat.lt_of_succ_lt ha⟩ < pts ⟨a + 1, ha⟩ := by
      intro a ha
      dsimp only [pts]
      by_cases ha_k : a + 1 ≤ k
      · have hak : a ≤ k := by omega
        simp only [hak, ha_k, ↓reduceIte]
        exact hu (Nat.lt_succ_self a)
      · by_cases ha_eq : a = k
        · subst ha_eq
          have hak1 : ¬ (a + 1 ≤ a) := by omega
          simp only [le_refl, hak1, ↓reduceIte]
          exact huk_lt
        · have hak_gt : k + 1 ≤ a := by omega
          by_cases ha_k1 : a = k + 1
          · subst ha_k1
            have h1 : ¬ (k + 1 ≤ k) := by omega
            have h2 : ¬ (k + 2 ≤ k) := by omega
            have h3 : ¬ (k + 2 = k + 1) := by omega
            simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel]
            have hkr' : k < r := by omega
            exact hku1_gt hkr'
          · have h1 : ¬ (a ≤ k) := by omega
            have h2 : ¬ (a = k + 1) := ha_k1
            have h3 : ¬ (a + 1 ≤ k) := by omega
            have h4 : ¬ (a + 1 = k + 1) := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte]
            exact hu (by omega)
    have hij_nat : i.1 < j.1 := hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij_nat)
    have hfin : ∀ (b c : ℕ) (hb : b < r + 2) (hc : c < r + 2), b < c →
        pts ⟨b, hb⟩ < pts ⟨c, hc⟩ := by
      intro b c hb hc hbc
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hbc)
      induction e generalizing b with
      | zero =>
          have hcb : c = b + 1 := by omega
          subst hcb
          exact hstep b hc
      | succ e ihe =>
          have hb1 : b + 1 < r + 2 := by omega
          exact (hstep b hb1).trans (ihe (b + 1) hb1 (by omega) (by omega))
    exact hfin i.1 j.1 i.2 j.2 hij_nat
  have hpts_zero : ∀ i : Fin (r + 2), Φ.eval (pts i) = 0 := by
    intro i
    dsimp only [pts]
    split_ifs with h1 h2
    · exact hΦ_node i.1 (Finset.mem_range.mpr (by omega))
    · exact hΦ_xstar
    · exact hΦ_node (i.1 - 1) (Finset.mem_range.mpr (by omega))
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ :=
    exists_iterate_deriv_eq_zero_of_strictMono (r + 1) Φ pts hpts_mono hpts_zero
  have hpts0 : pts 0 = u 0 := by simp [pts]
  have hptsr : pts ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ = u r := by
    dsimp only [pts]
    split_ifs with hrk hrk1
    · omega
    · have hkr_eq : r = k := by omega
      subst hkr_eq
      exfalso
      exact (hne r (le_refl r)) (le_antisymm hhi huk_lt.le)
    · simp
  rw [hpts0, hptsr] at hξ_mem
  have hL_deg : L.natDegree < r + 1 := by
    have hdegL := Lagrange.degree_interpolate_lt (fun j => Q.eval (u j)) hinj
    rw [Finset.card_range] at hdegL
    by_cases hL0 : L = 0
    · simp [hL0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hL0).mpr hdegL
  have hnod_monic : nod.Monic := by
    unfold nod
    exact Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (u j))
  have hnod_deg : nod.natDegree = r + 1 := by
    unfold nod
    have h := Polynomial.natDegree_prod_of_monic
      (s := Finset.range (r + 1)) (f := fun j => Polynomial.X - Polynomial.C (u j))
      (fun j _ => Polynomial.monic_X_sub_C (u j))
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one] at h
    exact h
  have hiter_sub : ∀ (m : ℕ) (a b : Polynomial ℝ),
      Polynomial.derivative^[m] (a - b) =
        Polynomial.derivative^[m] a - Polynomial.derivative^[m] b := by
    intro m a b
    induction m with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ihm, Polynomial.derivative_sub]
  have hiter_smul : ∀ (m : ℕ) (α : ℝ) (a : Polynomial ℝ),
      Polynomial.derivative^[m] (Polynomial.C α * a) =
        Polynomial.C α * Polynomial.derivative^[m] a := by
    intro m α a
    induction m with
    | zero => rfl
    | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]
        simp
  have hΦ_deriv : Polynomial.derivative^[r + 1] Φ =
      Polynomial.derivative^[r + 1] Q -
        Polynomial.C (c * (Nat.factorial (r + 1) : ℝ)) := by
    dsimp only [Φ]
    rw [hiter_sub, hiter_sub, iterate_deriv_eq_zero_of_natDegree_lt (r + 1) hL_deg, sub_zero,
      hiter_smul, iterate_deriv_monic_eq_factorial (r + 1) nod hnod_monic hnod_deg, ← map_mul]
  rw [hΦ_deriv, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hξ_deriv
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [← hnod_eval, hξ_deriv]
  have hfac_ne : ((Nat.factorial (r + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  dsimp only [c]
  field_simp

/-- Complex polynomial lift of `q : ℝ[X]` (degree `≤ d`) encoding `(2 z)^d * q((z + z⁻¹)/2)`. -/
noncomputable def circleLift (d : ℕ) (q : Polynomial ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C ((q.coeff k : ℂ) * (2 : ℂ) ^ (d - k)) *
      (Polynomial.X ^ 2 + 1) ^ k * Polynomial.X ^ (d - k)

/-- `circleLift d q` has `natDegree ≤ 2 * d`. -/
theorem natDegree_circleLift_le (d : ℕ) (q : Polynomial ℝ) :
    (circleLift d q).natDegree ≤ 2 * d := by
  unfold circleLift
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  dsimp only [Function.comp_apply]
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ((Polynomial.C ((q.coeff k : ℂ) * (2 : ℂ) ^ (d - k)) *
      (Polynomial.X ^ 2 + 1) ^ k) * Polynomial.X ^ (d - k)).natDegree ≤
      (Polynomial.C ((q.coeff k : ℂ) * (2 : ℂ) ^ (d - k)) *
        (Polynomial.X ^ 2 + 1) ^ k).natDegree + (Polynomial.X ^ (d - k) : Polynomial ℂ).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.C ((q.coeff k : ℂ) * (2 : ℂ) ^ (d - k)) *
      (Polynomial.X ^ 2 + 1) ^ k).natDegree ≤
      (Polynomial.C ((q.coeff k : ℂ) * (2 : ℂ) ^ (d - k))).natDegree +
        ((Polynomial.X ^ 2 + 1 : Polynomial ℂ) ^ k).natDegree :=
    Polynomial.natDegree_mul_le
  have h3 : ((Polynomial.X ^ 2 + 1 : Polynomial ℂ) ^ k).natDegree ≤ 2 * k := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have hx2 : ((Polynomial.X ^ 2 + 1 : Polynomial ℂ)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 2) ?_)
      simp
    have hmul : k * ((Polynomial.X ^ 2 + 1 : Polynomial ℂ)).natDegree ≤ 2 * k :=
      (Nat.mul_le_mul_left k hx2).trans_eq (Nat.mul_comm k 2)
    exact hmul
  have h4 : (Polynomial.X ^ (d - k) : Polynomial ℂ).natDegree ≤ d - k :=
    Polynomial.natDegree_X_pow_le (d - k)
  have h5 : (Polynomial.C ((q.coeff k : ℂ) * (2 : ℂ) ^ (d - k))).natDegree = 0 :=
    Polynomial.natDegree_C _
  have htot : (Polynomial.C ((q.coeff k : ℂ) * (2 : ℂ) ^ (d - k)) *
      (Polynomial.X ^ 2 + 1) ^ k * Polynomial.X ^ (d - k)).natDegree ≤ 0 + 2 * k + (d - k) :=
    h1.trans (Nat.add_le_add (h2.trans (Nat.add_le_add h5.le h3)) h4)
  omega

/-- On `z = Complex.exp (θ * Complex.I)`, `circleLift d q` evaluates to
`(2 * z)^d * q(Real.cos θ)` whenever `q.natDegree ≤ d`. -/
theorem eval_circleLift_exp {d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ d) (θ : ℝ) :
    (circleLift d q).eval (Complex.exp ((θ : ℂ) * Complex.I)) =
      ((2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ d * ((q.eval (Real.cos θ) : ℝ) : ℂ) := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hcos : (2 : ℂ) * z * ((Real.cos θ : ℝ) : ℂ) = z ^ 2 + 1 := by
    have hreal : ((Real.cos θ : ℝ) : ℂ) = Complex.cos (θ : ℂ) := Complex.ofReal_cos θ
    rw [hreal, Complex.cos]
    have hinv : Complex.exp (-(θ : ℂ) * Complex.I) = z⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    rw [hinv, sq]
    field_simp
    ring
  unfold circleLift
  rw [Polynomial.eval_finsetSum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (Polynomial.C ((q.coeff k : ℂ) * (2 : ℂ) ^ (d - k)) *
        (Polynomial.X ^ 2 + 1) ^ k * Polynomial.X ^ (d - k)).eval z =
        ((2 : ℂ) * z) ^ d * (((q.coeff k : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) ^ k) := by
    intro k hk
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [← hcos]
    have hexp : k + (d - k) = d := Nat.add_sub_cancel' hk_le
    calc
      ((q.coeff k : ℂ) * 2 ^ (d - k)) * (2 * z * ((Real.cos θ : ℝ) : ℂ)) ^ k * z ^ (d - k)
        = (2 * z) ^ k * (2 * z) ^ (d - k) *
            (((q.coeff k : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) ^ k) := by
          rw [mul_pow, mul_pow, mul_pow]
          ring
      _ = (2 * z) ^ d * (((q.coeff k : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) ^ k) := by
          rw [← pow_add, hexp]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  simp

/-- Contradiction engine for Bernstein's inequality: no real polynomial `q` of degree `≤ d`
can match `γ * cos (d * (θ - θ₀) - α)` (`γ > 1`) at `2 * d + 1` distinct points on `[ψ₀, ψ₀ + 2π)`. -/
private theorem no_2d_plus_one_trig_roots {d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ d)
    (γ θ₀ α ψ₀ : ℝ) (_hγ : 0 < γ)
    (hnonzero : γ * Real.cos (d * (ψ₀ - θ₀) - α) - q.eval (Real.cos ψ₀) ≠ 0)
    (pts : Fin (2 * d + 1) → ℝ)
    (hmem : ∀ i, pts i ∈ Set.Ico ψ₀ (ψ₀ + 2 * Real.pi))
    (hinj : Function.Injective pts)
    (hroot : ∀ i, γ * Real.cos (d * (pts i - θ₀) - α) - q.eval (Real.cos (pts i)) = 0) :
    False := by
  let φ : ℝ := (d : ℝ) * θ₀ + α
  let P : Polynomial ℂ :=
    Polynomial.C ((2 : ℂ) ^ d * (γ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) * Polynomial.X ^ (2 * d) +
    Polynomial.C ((2 : ℂ) ^ d * (γ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) -
    2 * circleLift d q
  have hP_deg : P.natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le (2 * d))
      · rw [Polynomial.natDegree_C]
        exact Nat.zero_le _
    · refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_ofNat, zero_add]
      exact natDegree_circleLift_le d q
  have hP_eval : ∀ θ : ℝ,
      P.eval (Complex.exp (θ * Complex.I)) =
        (2 : ℂ) ^ (d + 1) * (Complex.exp (θ * Complex.I)) ^ d *
          ((γ * Real.cos (d * (θ - θ₀) - α) - q.eval (Real.cos θ) : ℝ) : ℂ) := by
    intro θ
    let z := Complex.exp (θ * Complex.I)
    have hcos_eq : Complex.cos ((d : ℂ) * ((θ : ℂ) - (θ₀ : ℂ)) - (α : ℂ)) =
        (Complex.exp ((d * θ - φ : ℝ) * Complex.I) +
          Complex.exp (-((d * θ - φ : ℝ) * Complex.I))) / 2 := by
      rw [Complex.cos]
      congr 2
      · simp only [φ]; push_cast; ring
      · simp only [φ]; push_cast; ring
    have hz_d : Complex.exp ((d * θ - φ : ℝ) * Complex.I) =
        z ^ d * Complex.exp (-(φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hz_neg_d : z ^ d * Complex.exp (-((d * θ - φ : ℝ) * Complex.I)) =
        Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp only [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [eval_circleLift_exp hq θ]
    have hpow : z ^ (2 * d) = z ^ d * z ^ d := by rw [two_mul, pow_add]
    push_cast
    rw [hcos_eq, hpow, mul_pow]
    calc
      (2 : ℂ) ^ d * (γ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) * (z ^ d * z ^ d) +
          (2 : ℂ) ^ d * (γ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
          2 * ((2 : ℂ) ^ d * z ^ d * ((q.eval (Real.cos θ) : ℝ) : ℂ))
        = (2 : ℂ) ^ d * (γ : ℂ) * (z ^ d * (z ^ d * Complex.exp (-(φ : ℂ) * Complex.I) +
            Complex.exp (-((d * θ - φ : ℝ) * Complex.I)))) -
          2 ^ (d + 1) * z ^ d * ((q.eval (Real.cos θ) : ℝ) : ℂ) := by
          rw [mul_add, hz_neg_d, pow_succ]
          ring
      _ = (2 : ℂ) ^ (d + 1) * z ^ d *
          ((γ : ℂ) * ((Complex.exp ((d * θ - φ : ℝ) * Complex.I) +
            Complex.exp (-((d * θ - φ : ℝ) * Complex.I))) / 2) -
            ((q.eval (Real.cos θ) : ℝ) : ℂ)) := by
          rw [hz_d, pow_succ]
          ring
  have hP_ne0 : P ≠ 0 := by
    intro h0
    have hev := hP_eval ψ₀
    rw [h0, Polynomial.eval_zero] at hev
    have hne1 : (2 : ℂ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne2 : (Complex.exp (ψ₀ * Complex.I)) ^ d ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hne3 : ((γ * Real.cos (d * (ψ₀ - θ₀) - α) - q.eval (Real.cos ψ₀) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnonzero
    exact (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hev.symm
  let Z : Finset ℂ := Finset.univ.image (fun i : Fin (2 * d + 1) => Complex.exp (pts i * Complex.I))
  have hZ_card : Z.card = 2 * d + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact hinj (injOn_complex_exp_Ico ψ₀ (hmem i) (hmem j) hij)
  have hZ_sub : Z ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot]
    rw [hP_eval (pts i), hroot i]
    simp
  have hle_deg := (Finset.card_le_card hZ_sub).trans
    ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
  omega

/-! ## Section 2: Bernstein's Inequality and Markov Brothers' Inequalities -/

/-- Exact derivative of `θ ↦ q.eval (Real.cos θ)` is `- q.derivative.eval (Real.cos θ) * Real.sin θ`. -/
private theorem hasDerivAt_poly_cos (q : Polynomial ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => q.eval (Real.cos t))
      (-(q.derivative.eval (Real.cos θ) * Real.sin θ)) θ := by
  have h1 := (q.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have heq : q.derivative.eval (Real.cos θ) * (-Real.sin θ) =
      -(q.derivative.eval (Real.cos θ) * Real.sin θ) := by ring
  exact h1.congr_deriv heq

/-- Every polynomial over `ℝ` defines a continuous evaluation map. -/
private theorem poly_continuous (q : Polynomial ℝ) : Continuous (fun x : ℝ => q.eval x) :=
  continuous_iff_continuousAt.mpr fun x => (q.hasDerivAt x).continuousAt

/-- A polynomial of degree `≤ d` bounded by `0` in absolute value on `[-1, 1]` is zero. -/
private theorem poly_eq_zero_of_abs_le_zero {d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ d)
    (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ 0) : q = 0 := by
  by_contra hne
  let S : Finset ℝ :=
    (Finset.range (d + 1)).image (fun k : ℕ => (-1 : ℝ) + (k : ℝ) / ((d + 1 : ℕ) : ℝ))
  have hS_sub : ∀ y ∈ S, y ∈ Set.Icc (-1 : ℝ) 1 := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdp : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hkr : (k : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hk_le.trans (Nat.le_succ d)
    exact ⟨by linarith [show 0 ≤ (k : ℝ) / ((d + 1 : ℕ) : ℝ) by positivity],
      by linarith [show (k : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 1 from (div_le_one hdp).mpr hkr]⟩
  have hS_card : S.card = d + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      have hdp : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : (a : ℝ) = b := (div_left_inj' hdp).mp (add_left_cancel hab)
      exact_mod_cast heq
  have hroots : S ⊆ q.roots.toFinset := fun y hy =>
    (Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hne).mpr
      (abs_nonpos_iff.mp (hbnd y (hS_sub y hy))))
  have hle := (Finset.card_le_card hroots).trans
    ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q))
  omega

/-- Sign-normalized Bernstein inequality: if `q.natDegree ≤ d`, `|q(x)| ≤ 1` on `[-1, 1]`,
and `0 < θ₀ < π`, then `-(q.derivative.eval (Real.cos θ₀) * Real.sin θ₀) ≤ d`. -/
private theorem bernstein_signed_unit {d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ d)
    (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ 1)
    {θ₀ : ℝ} (_hθ0 : 0 < θ₀) (_hθpi : θ₀ < Real.pi) :
    -(q.derivative.eval (Real.cos θ₀) * Real.sin θ₀) ≤ (d : ℝ) := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [Nat.le_zero] at hq
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hq
    rw [hc, Polynomial.derivative_C] at hlt
    simp at hlt
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  let deriv0 : ℝ := -(q.derivative.eval (Real.cos θ₀) * Real.sin θ₀)
  let γ : ℝ := deriv0 / (d : ℝ)
  have hγ_gt : 1 < γ := by
    dsimp only [γ, deriv0]
    rwa [one_lt_div hd_pos]
  have hγ_pos : 0 < γ := by linarith
  let δshift : ℝ := if q.eval (Real.cos θ₀) = 0 then (γ - 1) / 2 else 0
  let q' : Polynomial ℝ := q + Polynomial.C δshift
  have hq'deg : q'.natDegree ≤ d := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le hq ?_)
    simp
  have hq'deriv : q'.derivative = q.derivative := by simp [q']
  let Mbound : ℝ := 1 + |δshift|
  have hMbound_lt : Mbound < γ := by
    dsimp only [Mbound, δshift]
    split_ifs with h0
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_zero]
      linarith
  have hMbound_pos : 0 < Mbound := by
    dsimp only [Mbound]
    linarith [abs_nonneg δshift]
  have hq'bnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q'.eval x| ≤ Mbound := by
    intro x hx
    dsimp only [q', Mbound]
    rw [Polynomial.eval_add, Polynomial.eval_C]
    exact (abs_add_le _ _).trans (add_le_add (hbnd x hx) (le_refl _))
  let f0 : ℝ := q'.eval (Real.cos θ₀)
  have hf0_ne : f0 ≠ 0 := by
    dsimp only [f0, q', δshift]
    rw [Polynomial.eval_add, Polynomial.eval_C]
    split_ifs with h0
    · rw [h0, zero_add]
      linarith
    · rwa [add_zero]
  have hf0_bnd : |f0| ≤ Mbound := hq'bnd _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hf0_lt_γ : |f0| < γ := lt_of_le_of_lt hf0_bnd hMbound_lt
  have hdiv_bnd : f0 / γ ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : |f0 / γ| ≤ 1 := by
      rw [abs_div, abs_of_pos hγ_pos, div_le_one hγ_pos]
      exact hf0_lt_γ.le
    exact abs_le.mp h1
  let α : ℝ := Real.arccos (f0 / γ)
  have hα_pos : 0 < α := by
    rw [Real.arccos_pos, div_lt_one hγ_pos]
    exact lt_of_le_of_lt (le_abs_self f0) hf0_lt_γ
  have hα_lt_pi : α < Real.pi := by
    rw [Real.arccos_lt_pi, lt_div_iff₀ hγ_pos]
    linarith [(abs_lt.mp hf0_lt_γ).1]
  have hcos_α : Real.cos α = f0 / γ := Real.cos_arccos hdiv_bnd.1 hdiv_bnd.2
  have hcos_α_ne : Real.cos α ≠ 0 := by
    rw [hcos_α]
    exact div_ne_zero hf0_ne hγ_pos.ne'
  have hsin_α_lt_one : Real.sin α < 1 := by
    have hsq : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hcos_pos : 0 < Real.cos α ^ 2 := sq_pos_of_ne_zero hcos_α_ne
    nlinarith
  -- Define `h(θ) = γ * cos (d * (θ - θ₀) - α) - q'.eval (cos θ)`.
  let h : ℝ → ℝ := fun θ => γ * Real.cos (d * (θ - θ₀) - α) - q'.eval (Real.cos θ)
  have hh_cont : Continuous h := by
    dsimp only [h]
    refine Continuous.sub ?_ ((poly_continuous q').comp Real.continuous_cos)
    exact continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))
  have hh_θ0 : h θ₀ = 0 := by
    dsimp only [h]
    rw [sub_self, mul_zero, zero_sub, Real.cos_neg, hcos_α]
    change γ * (f0 / γ) - f0 = 0
    field_simp [hγ_pos.ne']
    ring
  have hh_per : ∀ θ : ℝ, h (θ + 2 * Real.pi) = h θ := by
    intro θ
    dsimp only [h]
    have hcos1 : Real.cos ((d : ℝ) * (θ + 2 * Real.pi - θ₀) - α) =
        Real.cos ((d : ℝ) * (θ - θ₀) - α) := by
      have hid : (d : ℝ) * (θ + 2 * Real.pi - θ₀) - α =
          ((d : ℝ) * (θ - θ₀) - α) + (d : ℝ) * (2 * Real.pi) := by ring
      rw [hid, Real.cos_add_nat_mul_two_pi]
    have hcos2 : Real.cos (θ + 2 * Real.pi) = Real.cos θ := Real.cos_add_two_pi θ
    rw [hcos1, hcos2]
  let a0 : ℝ := θ₀ + 2 * Real.pi
  have hh_a0 : h a0 = 0 := by rw [hh_per θ₀, hh_θ0]
  have hh_deriv_θ0 : HasDerivAt h ((d : ℝ) * γ * (Real.sin α - 1)) θ₀ := by
    dsimp only [h]
    have hlin : HasDerivAt (fun θ : ℝ => (d : ℝ) * (θ - θ₀) - α) (d : ℝ) θ₀ := by
      simpa using ((hasDerivAt_id θ₀).sub_const θ₀ |>.const_mul (d : ℝ)).sub_const α
    have hcomp := (Real.hasDerivAt_cos ((d : ℝ) * (θ₀ - θ₀) - α)).comp θ₀ hlin
    have hq_d := hasDerivAt_poly_cos q' θ₀
    have hcomb := (hcomp.const_mul γ).sub hq_d
    have hderiv_eq : γ * (-Real.sin ((d : ℝ) * (θ₀ - θ₀) - α) * (d : ℝ)) -
        -(q'.derivative.eval (Real.cos θ₀) * Real.sin θ₀) =
        (d : ℝ) * γ * (Real.sin α - 1) := by
      rw [sub_self, mul_zero, zero_sub, Real.sin_neg, neg_neg, hq'deriv]
      have hderiv0 : -(q.derivative.eval (Real.cos θ₀) * Real.sin θ₀) = (d : ℝ) * γ := by
        dsimp only [γ, deriv0]
        field_simp [hd_pos.ne']
      linarith [hderiv0]
    exact hcomb.congr_deriv hderiv_eq
  have hh_deriv_a0 : HasDerivAt h ((d : ℝ) * γ * (Real.sin α - 1)) a0 := by
    have hshift : h = (fun t => h (t - 2 * Real.pi)) := by
      ext t
      rw [← hh_per (t - 2 * Real.pi), sub_add_cancel]
    have ht : HasDerivAt (fun t : ℝ => h (t - 2 * Real.pi))
        ((d : ℝ) * γ * (Real.sin α - 1)) a0 := by
      have hid := (hasDerivAt_id a0).sub_const (2 * Real.pi)
      have heq : a0 - 2 * Real.pi = θ₀ := by dsimp [a0]; ring
      rw [← heq] at hh_deriv_θ0
      have hcomp := hh_deriv_θ0.comp a0 hid
      exact hcomp.congr_deriv (mul_one _)
    rwa [← hshift] at ht
  have hh_slope_neg : (d : ℝ) * γ * (Real.sin α - 1) < 0 := by
    have : 0 < (d : ℝ) * γ := mul_pos hd_pos hγ_pos
    nlinarith
  let ψ : ℕ → ℝ := fun k => θ₀ + (α + (k : ℝ) * Real.pi) / (d : ℝ)
  have hψ_eval : ∀ k : ℕ, (-1 : ℝ) ^ k * h (ψ k) ≥ γ - Mbound := by
    intro k
    dsimp only [h, ψ]
    have harg : (d : ℝ) * (θ₀ + (α + (k : ℝ) * Real.pi) / (d : ℝ) - θ₀) - α =
        (k : ℝ) * Real.pi := by
      field_simp [hd_pos.ne']
      ring
    rw [harg, Real.cos_nat_mul_pi]
    have hqb := abs_le.mp (hq'bnd (Real.cos (ψ k)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow]
      linarith
    · rw [hk.neg_one_pow]
      linarith
  -- Extract a small neighborhood around `a0 = θ₀ + 2π` strictly inside `(ψ (2*d - 1), ψ (2*d))`.
  have ha0_lo : ψ (2 * d - 1) < a0 := by
    dsimp only [ψ, a0]
    have hd1 : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
      have : 1 ≤ 2 * d := by omega
      push_cast [this]
      ring
    rw [hd1]
    have hdiff : (α + (2 * (d : ℝ) - 1) * Real.pi) / (d : ℝ) =
        2 * Real.pi - (Real.pi - α) / (d : ℝ) := by
      field_simp [hd_pos.ne']
      ring
    rw [hdiff]
    have hpos_div : 0 < (Real.pi - α) / (d : ℝ) := div_pos (by linarith) hd_pos
    linarith
  have ha0_hi : a0 < ψ (2 * d) := by
    dsimp only [ψ, a0]
    have hdiff : (α + ((2 * d : ℕ) : ℝ) * Real.pi) / (d : ℝ) =
        2 * Real.pi + α / (d : ℝ) := by
      push_cast
      field_simp [hd_pos.ne']
      ring
    rw [hdiff]
    have hpos_div : 0 < α / (d : ℝ) := div_pos hα_pos hd_pos
    linarith
  have htend := hh_deriv_a0.tendsto_slope
  have hevent := htend.eventually (gt_mem_nhds hh_slope_neg)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hevent
  obtain ⟨r_nhd, hr_pos, hr_spec⟩ := hevent
  let δ : ℝ := min (r_nhd / 2) (min ((a0 - ψ (2 * d - 1)) / 2) ((ψ (2 * d) - a0) / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_r : δ < r_nhd := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lo : ψ (2 * d - 1) < a0 - δ := by
    have h1 : δ ≤ (a0 - ψ (2 * d - 1)) / 2 := min_le_of_right_le (min_le_left _ _)
    have h2 : 0 < a0 - ψ (2 * d - 1) := by linarith
    linarith
  have hδ_hi : a0 + δ < ψ (2 * d) := by
    have h1 : δ ≤ (ψ (2 * d) - a0) / 2 := min_le_of_right_le (min_le_right _ _)
    have h2 : 0 < ψ (2 * d) - a0 := by linarith
    linarith
  have hh_left_pos : 0 < h (a0 - δ) := by
    have hne : a0 - δ ≠ a0 := by linarith
    have hdist : dist (a0 - δ) a0 < r_nhd := by
      rw [Real.dist_eq, show a0 - δ - a0 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_r
    have hsl := hr_spec ⟨Metric.mem_ball.mpr hdist, hne⟩
    change slope h a0 (a0 - δ) < 0 at hsl
    rw [slope_def_field] at hsl
    rw [hh_a0, sub_zero, show a0 - δ - a0 = -δ by ring] at hsl
    have hmul := mul_pos_of_neg_of_neg hsl (by linarith : (-δ) < 0)
    have hid : h (a0 - δ) / (-δ) * (-δ) = h (a0 - δ) := div_mul_cancel₀ _ (by linarith)
    linarith
  have hh_right_neg : h (a0 + δ) < 0 := by
    have hne : a0 + δ ≠ a0 := by linarith
    have hdist : dist (a0 + δ) a0 < r_nhd := by
      rw [Real.dist_eq, show a0 + δ - a0 = δ by ring, abs_of_pos hδ_pos]
      exact hδ_lt_r
    have hsl := hr_spec ⟨Metric.mem_ball.mpr hdist, hne⟩
    change slope h a0 (a0 + δ) < 0 at hsl
    rw [slope_def_field] at hsl
    rw [hh_a0, sub_zero, show a0 + δ - a0 = δ by ring] at hsl
    have hdiv : h (a0 + δ) / δ < 0 := hsl
    have hmul := mul_neg_of_neg_of_pos hdiv hδ_pos
    rwa [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
  -- Locate `2 * d - 1` roots in `(ψ k, ψ (k + 1))` (`k < 2 * d - 1`),
  -- 1 root in `(ψ (2 * d - 1), a0 - δ)`, and 1 root at `a0`. Total: `2 * d + 1` roots in `[ψ 0, ψ (2*d))`.
  have hψ_mono : StrictMono ψ := by
    intro a b hab
    dsimp only [ψ]
    have habr : (a : ℝ) < b := by exact_mod_cast hab
    gcongr
  have hroot_sub : ∀ k < 2 * d - 1, ∃ t ∈ Set.Ioo (ψ k) (ψ (k + 1)), h t = 0 := by
    intro k _
    have hk_lt := hψ_mono (Nat.lt_succ_self k)
    have h1 := hψ_eval k
    have h2 := hψ_eval (k + 1)
    rcases Nat.even_or_odd k with hev | hod
    · have hposk : 0 < h (ψ k) := by
        rw [hev.neg_one_pow, one_mul] at h1
        linarith
      have hnegk1 : h (ψ (k + 1)) < 0 := by
        have hod1 : Odd (k + 1) := hev.add_one
        rw [hod1.neg_one_pow, neg_one_mul] at h2
        linarith
      exact intermediate_value_Ioo' hk_lt.le hh_cont.continuousOn ⟨hnegk1, hposk⟩
    · have hnegk : h (ψ k) < 0 := by
        rw [hod.neg_one_pow, neg_one_mul] at h1
        linarith
      have hposk1 : 0 < h (ψ (k + 1)) := by
        have hev1 : Even (k + 1) := hod.add_one
        rw [hev1.neg_one_pow, one_mul] at h2
        linarith
      exact intermediate_value_Ioo hk_lt.le hh_cont.continuousOn ⟨hnegk, hposk1⟩
  have hroot_extra : ∃ t ∈ Set.Ioo (ψ (2 * d - 1)) (a0 - δ), h t = 0 := by
    have hlast := hψ_eval (2 * d - 1)
    have hodd : Odd (2 * d - 1) := by
      rw [Nat.odd_iff]
      omega
    have hneg_last : h (ψ (2 * d - 1)) < 0 := by
      rw [hodd.neg_one_pow, neg_one_mul] at hlast
      linarith
    exact intermediate_value_Ioo hδ_lo.le hh_cont.continuousOn ⟨hneg_last, hh_left_pos⟩
  choose r_sub hr_sub_mem hr_sub_zero using fun k (hk : k < 2 * d - 1) => hroot_sub k hk
  obtain ⟨r_ex, hr_ex_mem, hr_ex_zero⟩ := hroot_extra
  let pts : Fin (2 * d + 1) → ℝ := fun i =>
    if h1 : i.1 < 2 * d - 1 then r_sub i.1 h1
    else if i.1 = 2 * d - 1 then r_ex
    else a0
  have hψ_2d : ψ (2 * d) = ψ 0 + 2 * Real.pi := by
    dsimp only [ψ]
    push_cast
    field_simp [hd_pos.ne']
    ring
  have hpts_mem : ∀ i : Fin (2 * d + 1), pts i ∈ Set.Ico (ψ 0) (ψ 0 + 2 * Real.pi) := by
    intro i
    rw [← hψ_2d]
    dsimp only [pts]
    split_ifs with h1 h2
    · have hm := hr_sub_mem i.1 h1
      have hlo : ψ 0 ≤ ψ i.1 := hψ_mono.monotone (Nat.zero_le _)
      have hhi : ψ (i.1 + 1) ≤ ψ (2 * d) := hψ_mono.monotone (by omega)
      exact ⟨le_trans hlo hm.1.le, lt_of_lt_of_le hm.2 hhi⟩
    · have hlo : ψ 0 ≤ ψ (2 * d - 1) := hψ_mono.monotone (Nat.zero_le _)
      have hhi : a0 - δ < ψ (2 * d) := lt_trans (by linarith) ha0_hi
      exact ⟨le_trans hlo hr_ex_mem.1.le, lt_trans hr_ex_mem.2 hhi⟩
    · have hlo : ψ 0 ≤ ψ (2 * d - 1) := hψ_mono.monotone (Nat.zero_le _)
      exact ⟨le_trans hlo ha0_lo.le, ha0_hi⟩
  have hpts_mono : StrictMono pts := by
    intro i j hij
    have hi_le : i.1 < j.1 := hij
    dsimp only [pts]
    by_cases hi1 : i.1 < 2 * d - 1
    · by_cases hj1 : j.1 < 2 * d - 1
      · simp only [hi1, hj1, ↓reduceDIte]
        have hmi := hr_sub_mem i.1 hi1
        have hmj := hr_sub_mem j.1 hj1
        have hmid : ψ (i.1 + 1) ≤ ψ j.1 := hψ_mono.monotone (by omega)
        linarith [hmi.2, hmj.1]
      · simp only [hi1, hj1, ↓reduceDIte]
        have hmi := hr_sub_mem i.1 hi1
        have hmid : ψ (i.1 + 1) ≤ ψ (2 * d - 1) := hψ_mono.monotone (by omega)
        split_ifs
        · linarith [hmi.2, hr_ex_mem.1]
        · linarith [hmi.2, ha0_lo]
    · have hj1 : ¬ (j.1 < 2 * d - 1) := by omega
      simp only [hi1, hj1, ↓reduceDIte]
      by_cases hi2 : i.1 = 2 * d - 1
      · have hj2 : j.1 ≠ 2 * d - 1 := by omega
        simp only [hi2, hj2, ↓reduceIte]
        linarith [hr_ex_mem.2, hδ_pos]
      · omega
  have hpts_root : ∀ i : Fin (2 * d + 1),
      γ * Real.cos (d * (pts i - θ₀) - α) - q'.eval (Real.cos (pts i)) = 0 := by
    intro i
    dsimp only [pts]
    split_ifs with h1 h2
    · exact hr_sub_zero i.1 h1
    · exact hr_ex_zero
    · exact hh_a0
  have hnonzero : γ * Real.cos (d * (ψ 0 - θ₀) - α) - q'.eval (Real.cos (ψ 0)) ≠ 0 := by
    have h0 := hψ_eval 0
    simp only [pow_zero, one_mul] at h0
    change h (ψ 0) ≥ γ - Mbound at h0
    dsimp only [h] at h0
    linarith
  exact no_2d_plus_one_trig_roots hq'deg γ θ₀ α (ψ 0) (by linarith) hnonzero pts hpts_mem
    hpts_mono.injective hpts_root

/-- **Bernstein's Inequality (`bernstein_deriv_bound`):**
If `q : ℝ[X]` has `natDegree ≤ d` and satisfies `|q.eval x| ≤ M` on `[-1, 1]`, then for every
interior point `x ∈ (-1, 1)`, `|q.derivative.eval x| ≤ d * M / √(1 - x ^ 2)`. -/
theorem bernstein_deriv_bound {d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ d) {M : ℝ}
    (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |q.derivative.eval x| ≤ (d : ℝ) * M / Real.sqrt (1 - x ^ 2) := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hbnd 0 (by simp))
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
  rw [le_div_iff₀ hsqrt_pos]
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hq0 := poly_eq_zero_of_abs_le_zero hq hbnd
    simp [hq0]
  let θ₀ : ℝ := Real.arccos x
  have hθ0 : 0 < θ₀ := Real.arccos_pos.mpr hx.2
  have hθpi : θ₀ < Real.pi := Real.arccos_lt_pi.mpr hx.1
  have hcosθ : Real.cos θ₀ = x := Real.cos_arccos hx.1.le hx.2.le
  have hsinθ : Real.sin θ₀ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have h_one_side : ∀ (p : Polynomial ℝ), p.natDegree ≤ d →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) →
      -(p.derivative.eval x * Real.sqrt (1 - x ^ 2)) ≤ (d : ℝ) * M := by
    intro p hp hpbnd
    let p_norm : Polynomial ℝ := Polynomial.C M⁻¹ * p
    have hpn_deg : p_norm.natDegree ≤ d :=
      (Polynomial.natDegree_C_mul_le _ _).trans hp
    have hpn_bnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p_norm.eval y| ≤ 1 := by
      intro y hy
      simp only [p_norm, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      rw [inv_mul_le_one₀ hM_pos]
      exact hpbnd y hy
    have hres := bernstein_signed_unit hpn_deg hpn_bnd hθ0 hθpi
    rw [hcosθ, hsinθ] at hres
    have hder : p_norm.derivative.eval x = M⁻¹ * p.derivative.eval x := by
      simp [p_norm]
    rw [hder] at hres
    have hmul := mul_le_mul_of_nonneg_left hres hM_pos.le
    have hid : -(p.derivative.eval x * Real.sqrt (1 - x ^ 2)) =
        M * -(M⁻¹ * p.derivative.eval x * Real.sqrt (1 - x ^ 2)) := by
      field_simp [hM_pos.ne']
    rw [hid]
    exact hmul.trans_eq (mul_comm _ _)
  have hneg := h_one_side q hq hbnd
  have hpos := h_one_side (-q) (by simpa using hq) (fun y hy => by simpa using hbnd y hy)
  simp only [Polynomial.derivative_neg, Polynomial.eval_neg, neg_mul, neg_neg] at hpos
  rw [← abs_of_pos hsqrt_pos, ← abs_mul, abs_le]
  exact ⟨by linarith, hpos⟩

/-- At `|x| = 1`, `|q.derivative.eval x| ≤ d ^ 2 * M` via Chebyshev extremal inequality. -/
private theorem markov_at_endpoints {d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ d) {M : ℝ}
    (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ M) {x : ℝ} (hx : x = 1 ∨ x = -1) :
    |q.derivative.eval x| ≤ (d : ℝ) ^ 2 * M := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hbnd 0 (by simp))
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hq0 := poly_eq_zero_of_abs_le_zero hq hbnd
    simp [hq0]
  have hone_side : ∀ (p : Polynomial ℝ), p.natDegree ≤ d →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) →
      p.derivative.eval 1 ≤ (d : ℝ) ^ 2 * M := by
    intro p hp hpbnd
    let p_norm : Polynomial ℝ := Polynomial.C M⁻¹ * p
    have hpn_deg : p_norm.degree ≤ d :=
      (Polynomial.degree_le_natDegree.trans (by exact_mod_cast (Polynomial.natDegree_C_mul_le _ _).trans hp))
    have hpn_bnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p_norm.eval y| ≤ 1 := by
      intro y hy
      simp only [p_norm, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      rw [inv_mul_le_one₀ hM_pos]
      exact hpbnd y hy
    have hext := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := d) (k := 1) (x := 1) (le_refl 1) hpn_deg hpn_bnd
    simp only [Function.iterate_one] at hext
    rw [Polynomial.Chebyshev.derivative_T_eval_one] at hext
    have hder : p_norm.derivative.eval 1 = M⁻¹ * p.derivative.eval 1 := by simp [p_norm]
    rw [hder] at hext
    have hmul := mul_le_mul_of_nonneg_left hext hM_pos.le
    calc
      p.derivative.eval 1 = M * (M⁻¹ * p.derivative.eval 1) := by field_simp [hM_pos.ne']
      _ ≤ M * ((d : ℤ) : ℝ) ^ 2 := hmul
      _ = (d : ℝ) ^ 2 * M := by simp [mul_comm]
  rcases hx with rfl | rfl
  · have hpos := hone_side q hq hbnd
    have hneg := hone_side (-q) (by simpa using hq) (fun y hy => by simpa using hbnd y hy)
    simp only [Polynomial.derivative_neg, Polynomial.eval_neg] at hneg
    exact abs_le.mpr ⟨by linarith, hpos⟩
  · let q_flip : Polynomial ℝ := q.comp (-Polynomial.X)
    have hqf_deg : q_flip.natDegree ≤ d := by
      refine (Polynomial.natDegree_comp_le).trans ?_
      simpa using hq
    have hqf_bnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q_flip.eval y| ≤ M := by
      intro y hy
      simp only [q_flip, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      exact hbnd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hqf_der : q_flip.derivative.eval 1 = -q.derivative.eval (-1) := by
      simp [q_flip, Polynomial.derivative_comp]
    have hpos := hone_side q_flip hqf_deg hqf_bnd
    have hneg := hone_side (-q_flip) (by simpa using hqf_deg) (fun y hy => by simpa using hqf_bnd y hy)
    rw [hqf_der] at hpos
    simp only [Polynomial.derivative_neg, Polynomial.eval_neg, hqf_der, neg_neg] at hneg
    exact abs_le.mpr ⟨by linarith, hneg⟩

/-- **Markov Brothers' Inequality (`markov_brothers_bound`):**
If `q : ℝ[X]` has `natDegree ≤ d` and `|q.eval x| ≤ M` for all `x ∈ [-1, 1]`, then
`|q.derivative.eval x| ≤ (d : ℝ) ^ 2 * M` for every `x ∈ [-1, 1]`. -/
theorem markov_brothers_bound {d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ d) {M : ℝ}
    (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |q.derivative.eval x| ≤ (d : ℝ) ^ 2 * M := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hbnd 0 (by simp))
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [Nat.le_zero] at hq
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hq
    rw [hc, Polynomial.derivative_C, Polynomial.eval_zero, abs_zero]
    positivity
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · by_cases hxe : x = 1 ∨ x = -1
    · exact markov_at_endpoints hq hbnd hxe
    · have hx_int : x ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (fun h => hxe (Or.inr h.symm)),
          lt_of_le_of_ne hx.2 (fun h => hxe (Or.inl h))⟩
      have hbern := bernstein_deriv_bound hq hbnd hx_int
      simpa using hbern
  by_cases hxe : x = 1 ∨ x = -1
  · exact markov_at_endpoints hq hbnd hxe
  have hx_int : x ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (fun h => hxe (Or.inr h.symm)),
      lt_of_le_of_ne hx.2 (fun h => hxe (Or.inl h))⟩
  rcases eq_or_ne d 1 with rfl | hd1
  · -- For `d = 1`, `q = C a * X + C b`, so `q'(x) = a = (q(1) - q(-1))/2`, bounded by `M`.
    have hc := Polynomial.eq_X_add_C_of_natDegree_le_one hq
    have h1 := abs_le.mp (hbnd 1 (by simp))
    have hm1 := abs_le.mp (hbnd (-1) (by simp))
    rw [hc] at h1 hm1 ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, mul_neg_one] at h1 hm1
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, Polynomial.derivative_X, mul_one, zero_add, add_zero, Polynomial.eval_C]
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hd2 : 2 ≤ d := by omega
  -- WLOG `0 ≤ x` (via `q(-X)`) and `0 ≤ q'(x)` (via `-q`), and assume `q'(x) > d^2 * M` for contradiction.
  have hmain : ∀ (p : Polynomial ℝ), p.natDegree ≤ d →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) →
      ∀ y ∈ Set.Ico (0 : ℝ) 1, p.derivative.eval y ≤ (d : ℝ) ^ 2 * M := by
    intro p hp hpbnd y hy
    by_contra hlt
    push Not at hlt
    let p_norm : Polynomial ℝ := Polynomial.C M⁻¹ * p
    have hpn_deg : p_norm.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans hp
    have hpn_bnd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |p_norm.eval z| ≤ 1 := by
      intro z hz
      simp only [p_norm, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
        abs_of_pos (inv_pos.mpr hM_pos)]
      rw [inv_mul_le_one₀ hM_pos]
      exact hpbnd z hz
    have hder_gt : (d : ℝ) ^ 2 < p_norm.derivative.eval y := by
      dsimp only [p_norm]
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_C, ← div_eq_inv_mul, lt_div_iff₀ hM_pos]
      exact hlt
    -- By Bernstein at `y ∈ [0, 1)`, `d / √(1 - y^2) ≥ p_norm'(y) > d^2`, so `√(1 - y^2) < 1 / d`.
    have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
    have hbern := bernstein_deriv_bound hpn_deg hpn_bnd hy_oo
    simp only [mul_one] at hbern
    have hy_abs := le_trans (le_abs_self _) hbern
    let θ₀ : ℝ := Real.arccos y
    have hθ0_pos : 0 < θ₀ := Real.arccos_pos.mpr hy.2
    have hθ0_le_half : θ₀ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hy.1
    have hcosθ : Real.cos θ₀ = y := Real.cos_arccos (by linarith [hy.1]) hy.2.le
    have hsinθ : Real.sin θ₀ = Real.sqrt (1 - y ^ 2) := Real.sin_arccos y
    have hsin_pos : 0 < Real.sin θ₀ := by
      rw [hsinθ]
      exact Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
    have hsin_lt : Real.sin θ₀ < 1 / (d : ℝ) := by
      have h1 : (d : ℝ) ^ 2 < (d : ℝ) / Real.sin θ₀ := by
        rw [hsinθ]
        exact lt_of_lt_of_le hder_gt hy_abs
      rw [lt_div_iff₀ hsin_pos] at h1
      rw [lt_div_iff₀ hd_pos]
      nlinarith [sq (d : ℝ)]
    have hθ0_lt_div : θ₀ < Real.pi / (2 * (d : ℝ)) := by
      have hjordan := Real.mul_le_sin hθ0_pos.le hθ0_le_half
      have h2pi : 2 / Real.pi * θ₀ < 1 / (d : ℝ) := lt_of_le_of_lt hjordan hsin_lt
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      rw [lt_div_iff₀ (by positivity)]
      calc
        θ₀ * (2 * (d : ℝ)) = Real.pi * (d : ℝ) * (2 / Real.pi * θ₀) := by
          field_simp [hpi_pos.ne']
        _ < Real.pi * (d : ℝ) * (1 / (d : ℝ)) := by gcongr
        _ = Real.pi := by field_simp [hd_pos.ne']
    have hdθ0_lt : (d : ℝ) * θ₀ < Real.pi / 2 := by
      rw [← lt_div_iff₀' hd_pos]
      simpa [div_div] using hθ0_lt_div
    have hsin_dθ_pos : 0 < Real.sin ((d : ℝ) * θ₀) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hd_pos hθ0_pos) (by linarith [Real.pi_pos])
    have hsin_dθ_le : Real.sin ((d : ℝ) * θ₀) ≤ (d : ℝ) * Real.sin θ₀ := by
      have hmul : ∀ m : ℕ, |Real.sin ((m : ℝ) * θ₀)| ≤ (m : ℝ) * |Real.sin θ₀| := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
            have h1 : |Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀| ≤ |Real.sin ((m : ℝ) * θ₀)| := by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
            have h2 : |Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀| ≤ |Real.sin θ₀| := by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
            have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
            linarith
      have hres := hmul d
      rwa [abs_of_pos hsin_pos, abs_of_pos hsin_dθ_pos] at hres
    let c : ℝ := p_norm.derivative.eval y * Real.sin θ₀ / Real.sin ((d : ℝ) * θ₀)
    have hc_gt : (d : ℝ) < c := by
      dsimp only [c]
      rw [lt_div_iff₀ hsin_dθ_pos]
      calc
        (d : ℝ) * Real.sin ((d : ℝ) * θ₀) ≤ (d : ℝ) * ((d : ℝ) * Real.sin θ₀) := by gcongr
        _ = (d : ℝ) ^ 2 * Real.sin θ₀ := by ring
        _ < p_norm.derivative.eval y * Real.sin θ₀ := by gcongr
    -- Consider `Q = C c * U ℝ (d - 1) - p_norm.derivative` (`natDegree ≤ d - 1`).
    -- At `cos θ₀`, `Q(cos θ₀) = 0`; at `cos ((2k + 1) π / (2d))` (`k < d`), `(-1)^k Q > 0`.
    let Q : Polynomial ℝ :=
      Polynomial.C c * Polynomial.Chebyshev.U ℝ (d - 1 : ℕ) - p_norm.derivative
    have hQ_deg : Q.natDegree ≤ d - 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.Chebyshev.natDegree_U_natCast (R := ℝ) (d - 1)).le
      · by_cases hp0 : p_norm.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C]
          simp
        · exact Nat.le_pred_of_lt ((Polynomial.natDegree_derivative_lt hp0).trans_le hpn_deg)
    have hUcast : (((d - 1 : ℕ) : ℤ) + 1 : ℝ) = (d : ℝ) := by
      have : 1 ≤ d := Nat.one_le_of_lt hd2
      push_cast [this]
      ring
    have hUcast_poly : ((d - 1 : ℕ) : ℤ) = ((d - 1 : ℕ) : ℤ) := rfl
    have hQ_y : Q.eval y = 0 := by
      have hU : (Polynomial.Chebyshev.U ℝ ((d - 1 : ℕ) : ℤ)).eval (Real.cos θ₀) * Real.sin θ₀ =
          Real.sin ((d : ℝ) * θ₀) := by
        rw [Polynomial.Chebyshev.U_real_cos, hUcast]
      dsimp only [Q, c]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, ← hcosθ]
      have hU_eq : (Polynomial.Chebyshev.U ℝ (d - 1 : ℕ)).eval (Real.cos θ₀) =
          Real.sin ((d : ℝ) * θ₀) / Real.sin θ₀ := eq_div_of_mul_eq hsin_pos.ne' hU
      rw [hU_eq, hcosθ]
      have hid : (p_norm.derivative.eval y * Real.sin θ₀ / Real.sin ((d : ℝ) * θ₀)) *
          (Real.sin ((d : ℝ) * θ₀) / Real.sin θ₀) = p_norm.derivative.eval y := by
        field_simp [hsin_pos.ne', hsin_dθ_pos.ne']
      linarith [hid]
    let φ : ℕ → ℝ := fun k => ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (d : ℝ))
    have hφ_alt : ∀ k < d, 0 < (-1 : ℝ) ^ k * Q.eval (Real.cos (φ k)) := by
      intro k hk
      have hφ_pos : 0 < φ k := by dsimp [φ]; positivity [Real.pi_pos]
      have hφ_lt_pi : φ k < Real.pi := by
        dsimp only [φ]
        rw [div_lt_iff₀ (by positivity)]
        have hk2 : 2 * (k : ℝ) + 1 < 2 * (d : ℝ) := by
          exact_mod_cast (by omega : 2 * k + 1 < 2 * d)
        calc
          (2 * (k : ℝ) + 1) * Real.pi < (2 * (d : ℝ)) * Real.pi := by gcongr
          _ = Real.pi * (2 * (d : ℝ)) := mul_comm _ _
      have hsin_φ_pos : 0 < Real.sin (φ k) := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
      have hU_φ : (Polynomial.Chebyshev.U ℝ (d - 1 : ℕ)).eval (Real.cos (φ k)) * Real.sin (φ k) =
          (-1 : ℝ) ^ k := by
        have h1 : (Polynomial.Chebyshev.U ℝ ((d - 1 : ℕ) : ℤ)).eval (Real.cos (φ k)) *
            Real.sin (φ k) = Real.sin (((((d - 1 : ℕ) : ℤ) : ℝ) + 1) * φ k) := by
          simp [Polynomial.Chebyshev.U_real_cos]
        have hid : (((((d - 1 : ℕ) : ℤ) : ℝ) + 1) * φ k) = (k : ℝ) * Real.pi + Real.pi / 2 := by
          have : 1 ≤ d := Nat.one_le_of_lt hd2
          dsimp only [φ]
          push_cast [this]
          field_simp [hd_pos.ne']
          ring
        rw [hid, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi] at h1
        exact h1
      have hp_bern : |p_norm.derivative.eval (Real.cos (φ k))| * Real.sin (φ k) ≤ (d : ℝ) := by
        have hmem : Real.cos (φ k) ∈ Set.Ioo (-1 : ℝ) 1 := by
          rw [← Real.cos_pi, ← Real.cos_zero]
          exact ⟨Real.cos_lt_cos_of_nonneg_of_le_pi hφ_pos.le (le_refl _) hφ_lt_pi,
            Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl _) hφ_lt_pi.le hφ_pos⟩
        have hb := bernstein_deriv_bound hpn_deg hpn_bnd hmem
        have hsqrt : Real.sqrt (1 - Real.cos (φ k) ^ 2) = Real.sin (φ k) := by
          rw [← Real.sin_sq (φ k)]
          exact Real.sqrt_sq hsin_φ_pos.le
        rw [hsqrt, mul_one, le_div_iff₀ hsin_φ_pos] at hb
        exact hb
      have hprod : 0 < ((-1 : ℝ) ^ k * Q.eval (Real.cos (φ k))) * Real.sin (φ k) := by
        dsimp only [Q]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        calc
          ((-1 : ℝ) ^ k * (c * (Polynomial.Chebyshev.U ℝ (d - 1 : ℕ)).eval (Real.cos (φ k)) -
              p_norm.derivative.eval (Real.cos (φ k)))) * Real.sin (φ k)
            = c * ((-1 : ℝ) ^ k * ((Polynomial.Chebyshev.U ℝ (d - 1 : ℕ)).eval
                (Real.cos (φ k)) * Real.sin (φ k))) -
              (-1 : ℝ) ^ k * (p_norm.derivative.eval (Real.cos (φ k)) * Real.sin (φ k)) := by ring
          _ = c - (-1 : ℝ) ^ k * (p_norm.derivative.eval (Real.cos (φ k)) * Real.sin (φ k)) := by
              rw [hU_φ, ← mul_pow]; simp
          _ ≥ c - |p_norm.derivative.eval (Real.cos (φ k))| * Real.sin (φ k) := by
              have habs := le_abs_self ((-1 : ℝ) ^ k *
                (p_norm.derivative.eval (Real.cos (φ k)) * Real.sin (φ k)))
              rw [abs_mul, abs_neg_one_pow, one_mul, abs_mul, abs_of_pos hsin_φ_pos] at habs
              linarith
          _ > 0 := by linarith
      exact (mul_pos_iff_of_pos_right hsin_φ_pos).mp hprod
    -- Note `φ 0 = π / (2d) > θ₀`, so `y = cos θ₀ > cos (φ 0) > ... > cos (φ (d - 1))`.
    have hθ0_lt_φ0 : θ₀ < φ 0 := by simpa [φ] using hθ0_lt_div
    have hφ_strictMono : ∀ a b, a < b → φ a < φ b := by
      intro a b hab
      dsimp only [φ]
      have habr : (a : ℝ) < b := by exact_mod_cast hab
      gcongr
    have hQ_ne0 : Q ≠ 0 := by
      intro h0
      have := hφ_alt 0 (Nat.zero_lt_of_lt hd2)
      simp [h0] at this
    -- Count `d` distinct roots: `y` (`> cos (φ 0)`) + `d - 1` roots in `(cos (φ (k+1)), cos (φ k))`.
    have hroot_pair : ∀ k < d - 1,
        ∃ z ∈ Set.Ioo (Real.cos (φ (k + 1))) (Real.cos (φ k)), Q.eval z = 0 := by
      intro k hk
      have hphi_k1_le : φ (k + 1) ≤ Real.pi := by
        dsimp only [φ]
        rw [div_le_iff₀ (by positivity)]
        have hk2 : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * (d : ℝ) := by
          norm_cast
          omega
        nlinarith [Real.pi_pos]
      have hphi_k_nn : 0 ≤ φ k := by dsimp [φ]; positivity [Real.pi_pos]
      have hcos_lt : Real.cos (φ (k + 1)) < Real.cos (φ k) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hphi_k_nn hphi_k1_le
          (hφ_strictMono k (k + 1) (Nat.lt_succ_self k))
      have hk_alt := hφ_alt k (by omega)
      have hk1_alt := hφ_alt (k + 1) (by omega)
      rcases Nat.even_or_odd k with hev | hod
      · have hp1 : 0 < Q.eval (Real.cos (φ k)) := by rwa [hev.neg_one_pow, one_mul] at hk_alt
        have hp2 : Q.eval (Real.cos (φ (k + 1))) < 0 := by
          rw [hev.add_one.neg_one_pow, neg_one_mul] at hk1_alt
          linarith
        exact intermediate_value_Ioo hcos_lt.le (poly_continuous Q).continuousOn ⟨hp2, hp1⟩
      · have hp1 : Q.eval (Real.cos (φ k)) < 0 := by
          rw [hod.neg_one_pow, neg_one_mul] at hk_alt
          linarith
        have hp2 : 0 < Q.eval (Real.cos (φ (k + 1))) := by
          rwa [hod.add_one.neg_one_pow, one_mul] at hk1_alt
        exact intermediate_value_Ioo' hcos_lt.le (poly_continuous Q).continuousOn ⟨hp1, hp2⟩
    choose r_int hr_int_mem hr_int_zero using fun k (hk : k < d - 1) => hroot_pair k hk
    let rootPts : Fin d → ℝ := fun i =>
      if h : i.1 < d - 1 then r_int i.1 h else y
    have hrootPts_inj : Function.Injective rootPts := by
      have hstrict : ∀ a b : Fin d, a < b → rootPts b ≠ rootPts a := by
        intro a b hab
        have hlt_nat : a.1 < b.1 := hab
        dsimp only [rootPts]
        by_cases hb : b.1 < d - 1 <;> by_cases ha : a.1 < d - 1 <;>
          simp only [hb, ha, ↓reduceDIte]
        · have hphi_lo : 0 ≤ φ (a.1 + 1) := by dsimp [φ]; positivity [Real.pi_pos]
          have hphi_hi : φ b.1 ≤ Real.pi := by
            dsimp only [φ]
            rw [div_le_iff₀ (by positivity)]
            have hb2 : 2 * (b.1 : ℝ) + 1 ≤ 2 * (d : ℝ) := by
              exact_mod_cast (by omega : 2 * b.1 + 1 ≤ 2 * d)
            calc
              (2 * (b.1 : ℝ) + 1) * Real.pi ≤ (2 * (d : ℝ)) * Real.pi := by gcongr
              _ = Real.pi * (2 * (d : ℝ)) := mul_comm _ _
          have hcos_le : Real.cos (φ b.1) ≤ Real.cos (φ (a.1 + 1)) := by
            by_cases heq : a.1 + 1 = b.1
            · rw [heq]
            · exact (Real.cos_lt_cos_of_nonneg_of_le_pi hphi_lo hphi_hi
                (hφ_strictMono (a.1 + 1) b.1 (by omega))).le
          exact ne_of_lt (by linarith [(hr_int_mem a.1 ha).1, (hr_int_mem b.1 hb).2])
        · omega
        · have hphi_hi : φ 0 ≤ Real.pi := by
            dsimp only [φ]
            rw [div_le_iff₀ (by positivity)]
            have h12 : (1 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * d)
            calc
              (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi = 1 * Real.pi := by norm_num
              _ ≤ (2 * (d : ℝ)) * Real.pi := by gcongr
              _ = Real.pi * (2 * (d : ℝ)) := mul_comm _ _
          have hcos_lt_y : Real.cos (φ 0) < y := by
            rw [← hcosθ]
            exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ0_pos.le hphi_hi hθ0_lt_φ0
          have hcos_le : Real.cos (φ a.1) ≤ Real.cos (φ 0) := by
            by_cases ha0 : a.1 = 0
            · rw [ha0]
            · have hp0 : 0 ≤ φ 0 := by dsimp [φ]; positivity [Real.pi_pos]
              have hpa : φ a.1 ≤ Real.pi := by
                dsimp only [φ]
                rw [div_le_iff₀ (by positivity)]
                have ha2 : 2 * (a.1 : ℝ) + 1 ≤ 2 * (d : ℝ) := by
                  exact_mod_cast (by omega : 2 * a.1 + 1 ≤ 2 * d)
                calc
                  (2 * (a.1 : ℝ) + 1) * Real.pi ≤ (2 * (d : ℝ)) * Real.pi := by gcongr
                  _ = Real.pi * (2 * (d : ℝ)) := mul_comm _ _
              exact (Real.cos_lt_cos_of_nonneg_of_le_pi hp0 hpa
                (hφ_strictMono 0 a.1 (Nat.pos_of_ne_zero ha0))).le
          exact ne_of_gt (by linarith [(hr_int_mem a.1 ha).2, hcos_le, hcos_lt_y])
        · omega
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (hstrict a b hlt).symm
      · rfl
      · exact absurd hab (hstrict b a hgt)
    let Z : Finset ℝ := Finset.univ.image rootPts
    have hZ_card : Z.card = d := by
      rw [Finset.card_image_of_injective _ hrootPts_inj, Finset.card_fin]
    have hZ_sub : Z ⊆ Q.roots.toFinset := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot]
      dsimp only [rootPts]
      split_ifs with h1
      · exact hr_int_zero i.1 h1
      · exact hQ_y
    have hle := (Finset.card_le_card hZ_sub).trans
      ((Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q))
    omega
  -- Reduce general `x ∈ [-1, 1]` and sign `±q'(x)` to `hmain`.
  by_cases hx0 : 0 ≤ x
  · have hx_co : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0, hx_int.2⟩
    have h1 := hmain q hq hbnd x hx_co
    have h2 := hmain (-q) (by simpa using hq) (fun y hy => by simpa using hbnd y hy) x hx_co
    simp only [Polynomial.derivative_neg, Polynomial.eval_neg] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · have hx_co : -x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hx_int.1]⟩
    let q_flip : Polynomial ℝ := q.comp (-Polynomial.X)
    have hqf_deg : q_flip.natDegree ≤ d := (Polynomial.natDegree_comp_le).trans (by simpa using hq)
    have hqf_bnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q_flip.eval y| ≤ M := by
      intro y hy
      simp only [q_flip, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      exact hbnd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hqf_der : q_flip.derivative.eval (-x) = -q.derivative.eval x := by
      simp [q_flip, Polynomial.derivative_comp]
    have h1 := hmain q_flip hqf_deg hqf_bnd (-x) hx_co
    have h2 := hmain (-q_flip) (by simpa using hqf_deg) (fun y hy => by simpa using hqf_bnd y hy) (-x) hx_co
    rw [hqf_der] at h1
    simp only [Polynomial.derivative_neg, Polynomial.eval_neg, hqf_der, neg_neg] at h2
    exact abs_le.mpr ⟨by linarith, h2⟩

/-- **Higher-Order Markov Inequality (`iterated_markov_bound`):**
For every `q : ℝ[X]` with `natDegree ≤ d`, `|q(x)| ≤ M` on `[-1, 1]`, order `k : ℕ`, and
`x ∈ [-1, 1]`, `|(derivative^[k] q).eval x| ≤ 2^k * ((derivative^[k] (T ℝ d)).eval 1) * M`. -/
theorem iterated_markov_bound {d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ d) {M : ℝ}
    (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ M) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.derivative^[k] q).eval x| ≤
      (2 : ℝ) ^ k * (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 * M := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hbnd 0 (by simp))
  have hTd_nn : 0 ≤ (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 := by
    have h0 := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le d k (x := 0) (by simp)
    exact le_trans (abs_nonneg _) h0
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hq0 := poly_eq_zero_of_abs_le_zero hq hbnd
    simp [hq0]
  have hcomp_deriv : ∀ (m : ℕ) (p : Polynomial ℝ) (a b : ℝ),
      Polynomial.derivative^[m] (p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
        Polynomial.C (a ^ m) * (Polynomial.derivative^[m] p).comp
          (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    intro m p a b
    induction m generalizing p with
    | zero => simp
    | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, Function.iterate_succ_apply']
        have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).derivative = Polynomial.C a := by
          simp
        rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_comp, hlin, pow_succ']
        simp only [map_mul, mul_assoc]
        ring
  have hnonneg_case : ∀ (p : Polynomial ℝ), p.natDegree ≤ d →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) →
      ∀ y ∈ Set.Icc (0 : ℝ) 1, (Polynomial.derivative^[k] p).eval y ≤
        (2 : ℝ) ^ k * (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 * M := by
    intro p hp hpbnd y hy
    let a : ℝ := (y + 1) / 2
    let b : ℝ := (y - 1) / 2
    have ha_ge : (1 / 2 : ℝ) ≤ a := by dsimp [a]; linarith [hy.1]
    let g : Polynomial ℝ :=
      Polynomial.C M⁻¹ * p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)
    have hg_deg : g.degree ≤ d := by
      have hg_nat : g.natDegree ≤ d := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_comp_le).trans ?_)
        have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hp)
      exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hg_nat)
    have hg_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g.eval t| ≤ 1 := by
      intro t ht
      simp only [g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      rw [inv_mul_le_one₀ hM_pos]
      have harg_mem : a * t + b ∈ Set.Icc (-1 : ℝ) 1 := by
        dsimp only [a, b]
        constructor <;> nlinarith [ht.1, ht.2, hy.1, hy.2]
      exact hpbnd _ harg_mem
    have hext := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := d) (k := k) (x := 1) (le_refl 1) hg_deg hg_bnd
    have hsmul_iter : ∀ (m : ℕ) (c : ℝ) (f : Polynomial ℝ),
        Polynomial.derivative^[m] (Polynomial.C c * f) =
          Polynomial.C c * Polynomial.derivative^[m] f := by
      intro m c f
      induction m with
      | zero => rfl
      | succ m ihm =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]
          simp
    have hgeval : (Polynomial.derivative^[k] g).eval 1 =
        M⁻¹ * a ^ k * (Polynomial.derivative^[k] p).eval y := by
      dsimp only [g]
      rw [hsmul_iter, hcomp_deriv, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hid : a * 1 + b = y := by dsimp [a, b]; ring
      rw [hid]
      ring
    rw [hgeval] at hext
    have ha_pos : 0 < a := by linarith
    have hpow_pos : 0 < a ^ k := pow_pos ha_pos k
    have ha_inv_base : a⁻¹ ≤ 2 := by
      have h2a : 1 ≤ 2 * a := by linarith
      calc
        a⁻¹ = 1 * a⁻¹ := by ring
        _ ≤ (2 * a) * a⁻¹ := by gcongr
        _ = 2 := by field_simp [ha_pos.ne']
    have ha_inv : (a ^ k)⁻¹ ≤ (2 : ℝ) ^ k := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) ha_inv_base k
    by_cases hnon : (Polynomial.derivative^[k] p).eval y ≤ 0
    · exact hnon.trans (by positivity)
    · have hnon' : 0 ≤ (Polynomial.derivative^[k] p).eval y := (not_le.mp hnon).le
      calc
        (Polynomial.derivative^[k] p).eval y
          = M * (a ^ k)⁻¹ * (M⁻¹ * a ^ k * (Polynomial.derivative^[k] p).eval y) := by
            field_simp [hM_pos.ne', hpow_pos.ne']
        _ ≤ M * (2 : ℝ) ^ k *
            (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 := by
            gcongr
        _ = (2 : ℝ) ^ k *
            (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 * M := by
            ring
  by_cases hx0 : 0 ≤ x
  · have h1 := hnonneg_case q hq hbnd x ⟨hx0, hx.2⟩
    have h2 := hnonneg_case (-q) (by simpa using hq) (fun y hy => by simpa using hbnd y hy) x
      ⟨hx0, hx.2⟩
    have hneg_iter : ∀ (m : ℕ) (f : Polynomial ℝ),
        Polynomial.derivative^[m] (-f) = -Polynomial.derivative^[m] f := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ihm =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm,
            Polynomial.derivative_neg]
    rw [hneg_iter, Polynomial.eval_neg] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · have hx_nn : -x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
    let q_flip : Polynomial ℝ := q.comp (-Polynomial.X)
    have hqf_deg : q_flip.natDegree ≤ d := (Polynomial.natDegree_comp_le).trans (by simpa using hq)
    have hqf_bnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q_flip.eval y| ≤ M := by
      intro y hy
      simp only [q_flip, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      exact hbnd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hqf_iter : (Polynomial.derivative^[k] q_flip).eval (-x) =
        (-1 : ℝ) ^ k * (Polynomial.derivative^[k] q).eval x := by
      have hid : -Polynomial.X = Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 0 := by simp
      dsimp only [q_flip]
      rw [hid, hcomp_deriv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
      simp
    have hneg_iter : ∀ (m : ℕ) (f : Polynomial ℝ),
        Polynomial.derivative^[m] (-f) = -Polynomial.derivative^[m] f := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ihm =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm,
            Polynomial.derivative_neg]
    have h1 := hnonneg_case q_flip hqf_deg hqf_bnd (-x) hx_nn
    have h2 := hnonneg_case (-q_flip) (by simpa using hqf_deg)
      (fun y hy => by simpa using hqf_bnd y hy) (-x) hx_nn
    rw [hqf_iter] at h1
    rw [hneg_iter, Polynomial.eval_neg, hqf_iter] at h2
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, one_mul] at h1 h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    · rw [hk.neg_one_pow, neg_one_mul] at h1 h2
      rw [neg_neg] at h2
      exact abs_le.mpr ⟨by linarith, h2⟩


/-- Exact upper bound `(derivative^[k] (T ℝ d)).eval 1 ≤ d ^ (2 * k) / k!` for all `d, k : ℕ`. -/
theorem chebyshev_iterate_deriv_eval_one_le (d k : ℕ) :
    0 ≤ (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 ∧
      (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 ≤
        (d : ℝ) ^ (2 * k) / ((Nat.factorial k : ℕ) : ℝ) := by
  have hnn : 0 ≤ (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 := by
    have h0 := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le d k (x := 0) (by simp)
    exact le_trans (abs_nonneg _) h0
  refine ⟨hnn, ?_⟩
  rcases lt_or_ge d k with hdk | hkd
  · have hdeg : (Polynomial.Chebyshev.T ℝ d).natDegree < k := by
      have ht := Polynomial.Chebyshev.natDegree_T (R := ℝ) d
      omega
    rw [iterate_deriv_eq_zero_of_natDegree_lt k hdeg, Polynomial.eval_zero]
    positivity
  · have hid := Polynomial.Chebyshev.iterate_derivative_T_eval_one (R := ℝ) (d : ℤ) k
    have hden_pos : (0 : ℝ) < ((∏ l ∈ Finset.range k, (2 * l + 1) : ℕ) : ℝ) := by
      norm_cast
      exact Finset.prod_pos fun l _ => Nat.succ_pos _
    have hnum_le_aux : ∀ m ≤ d,
        ∏ l ∈ Finset.range m, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2) ≤ (d : ℝ) ^ (2 * m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
          rw [Finset.prod_range_succ, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
          have h1 := ihm (Nat.le_of_succ_le hm)
          have h2 : (d : ℝ) ^ 2 - (m : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by linarith [sq_nonneg (m : ℝ)]
          have hnn_m : 0 ≤ (d : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
            have : (m : ℝ) ≤ d := by exact_mod_cast (by omega : m ≤ d)
            nlinarith
          have hnn_p : 0 ≤ ∏ l ∈ Finset.range m, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2) :=
            Finset.prod_nonneg fun l hl => by
              have : (l : ℝ) ≤ d := by
                exact_mod_cast (Nat.lt_trans (Finset.mem_range.mp hl) hm).le
              nlinarith
          exact mul_le_mul h1 h2 hnn_m (by positivity)
    have hnum_le : ((∏ l ∈ Finset.range k, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2))) ≤ (d : ℝ) ^ (2 * k) :=
      hnum_le_aux k hkd
    have hden_ge : ((Nat.factorial k : ℕ) : ℝ) ≤ ((∏ l ∈ Finset.range k, (2 * l + 1) : ℕ) : ℝ) := by
      norm_cast
      have hfac : ∀ m : ℕ, m.factorial = ∏ l ∈ Finset.range m, (l + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.prod_range_succ, Nat.factorial_succ, ihm, mul_comm]
      rw [hfac]
      exact Finset.prod_le_prod fun l _ => by omega
    have hid' : ((∏ l ∈ Finset.range k, (2 * l + 1) : ℕ) : ℝ) *
        (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 =
        ∏ l ∈ Finset.range k, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2) := by
      simpa using hid
    have hfac_pos : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [le_div_iff₀ hfac_pos]
    calc
      (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 *
          ((Nat.factorial k : ℕ) : ℝ)
        ≤ (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ d)).eval 1 *
            ((∏ l ∈ Finset.range k, (2 * l + 1) : ℕ) : ℝ) := by gcongr
      _ = ∏ l ∈ Finset.range k, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2) := by linarith [hid']
      _ ≤ (d : ℝ) ^ (2 * k) := hnum_le

/-- Elementary factorial lower bound: `(k : ℝ) ^ k ≤ 3 ^ k * (k! : ℝ)` for every `k : ℕ`. -/
theorem pow_le_three_pow_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * ((Nat.factorial k : ℕ) : ℝ) := by
  have h2pow : ∀ j : ℕ, 1 ≤ j → (2 : ℝ) ^ (j - 1) ≤ ((Nat.factorial j : ℕ) : ℝ) := by
    intro j hj; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [Nat.add_sub_cancel_left] at ihm ⊢
        have hstep : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
        have hfac : ((Nat.factorial (1 + (m + 1)) : ℕ) : ℝ) =
            ((1 + m + 1 : ℕ) : ℝ) * ((Nat.factorial (1 + m) : ℕ) : ℝ) := by
          rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        rw [hstep, hfac]
        exact mul_le_mul (by exact_mod_cast (by omega : 2 ≤ 1 + m + 1)) ihm (by positivity) (by positivity)
  have hstep_base : ∀ m : ℕ, 1 ≤ m → ((m + 1 : ℕ) : ℝ) ^ m ≤ 3 * (m : ℝ) ^ m := by
    intro m hm
    have hbin : ((m : ℝ) + 1) ^ m =
        ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℝ) * (m : ℝ) ^ (m - j) * 1 ^ j := by
      rw [add_comm (m : ℝ) 1, add_pow]; exact Finset.sum_congr rfl fun j _ => by ring
    have hterm : ∀ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℝ) * (m : ℝ) ^ (m - j) * 1 ^ j ≤
        (m : ℝ) ^ m * (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1)) := fun j hj => by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [one_pow, mul_one]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0; simp only [hj0, ↓reduceIte]
        have hnat : ((m.choose j * j.factorial : ℕ) : ℝ) ≤ (m : ℝ) ^ j := by
          exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact m.descFactorial_le_pow j)
        have hch_le : ((m.choose j : ℕ) : ℝ) * (2 : ℝ) ^ (j - 1) ≤ (m : ℝ) ^ j :=
          (mul_le_mul_of_nonneg_left (h2pow j hj1) (by positivity)).trans (by exact_mod_cast hnat)
        have hdiv_ch : ((m.choose j : ℕ) : ℝ) ≤ (m : ℝ) ^ j * (1 / 2 : ℝ) ^ (j - 1) := by
          rw [one_div, inv_pow, le_mul_inv_iff₀ (by positivity)]; exact hch_le
        calc ((m.choose j : ℕ) : ℝ) * (m : ℝ) ^ (m - j)
            ≤ ((m : ℝ) ^ j * (1 / 2 : ℝ) ^ (j - 1)) * (m : ℝ) ^ (m - j) := by gcongr
          _ = ((m : ℝ) ^ j * (m : ℝ) ^ (m - j)) * (1 / 2 : ℝ) ^ (j - 1) := by ring
          _ = (m : ℝ) ^ m * (1 / 2 : ℝ) ^ (j - 1) := by rw [← pow_add, Nat.add_sub_cancel' hjm]
    have hgeom : ∑ j ∈ Finset.range (m + 1), (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1)) ≤ 3 := by
      have hsplit : ∑ j ∈ Finset.range (m + 1), (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1)) =
          1 + ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by rw [Finset.sum_range_succ', add_comm]; simp
      have hgeo : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ n) := fun n => by
        induction n with | zero => simp | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ]; ring
      rw [hsplit, hgeo m]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
    calc ((m + 1 : ℕ) : ℝ) ^ m = ((m : ℝ) + 1) ^ m := by push_cast; rfl
      _ = ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℝ) * (m : ℝ) ^ (m - j) * 1 ^ j := hbin
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m : ℝ) ^ m * (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1)) :=
          Finset.sum_le_sum hterm
      _ = (m : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1), (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (m : ℝ) ^ m * 3 := by gcongr
      _ = 3 * (m : ℝ) ^ m := mul_comm _ _
  induction k with
  | zero => simp
  | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · have hstep := hstep_base k (Nat.pos_of_ne_zero hk0)
        calc ((k + 1 : ℕ) : ℝ) ^ (k + 1) = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k := by rw [pow_succ']
          _ ≤ ((k + 1 : ℕ) : ℝ) * (3 * (k : ℝ) ^ k) := by gcongr
          _ ≤ ((k + 1 : ℕ) : ℝ) * (3 * ((3 : ℝ) ^ k * ((k.factorial : ℕ) : ℝ))) := by gcongr
          _ = (3 : ℝ) ^ (k + 1) * ((Nat.factorial (k + 1) : ℕ) : ℝ) := by
              rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; ring

/-! ## Section 3: Ehlich–Zeller and Coppersmith–Rivlin Discrete-to-Continuous Bounds -/

/-- Every `x ∈ [-1, 1]` has a grid point `gridPt n j` (`j ≤ n`) at distance `≤ 1 / n`. -/
theorem exists_nearest_gridPt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ j ≤ n, |x - gridPt n j| ≤ 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let t : ℝ := (x + 1) * (n : ℝ) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; nlinarith [hx.1]
  have htn : t ≤ (n : ℝ) := by dsimp [t]; nlinarith [hx.2]
  let k : ℕ := Nat.floor t
  have hk_le_t : (k : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt_k1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hk_le_n : k ≤ n := Nat.floor_le_of_le (by exact_mod_cast htn)
  let j : ℕ := if t - (k : ℝ) ≤ 1 / 2 then k else k + 1
  have hj_le : j ≤ n := by
    dsimp only [j]
    split_ifs with h1
    · exact hk_le_n
    · have hkn_lt : (k : ℝ) < (n : ℝ) := by linarith
      have : k < n := by exact_mod_cast hkn_lt
      omega
  have htj : |t - (j : ℝ)| ≤ 1 / 2 := by
    dsimp only [j]
    split_ifs with h1
    · rw [abs_le]
      constructor <;> linarith
    · push_cast
      rw [abs_le]
      constructor <;> linarith
  refine ⟨j, hj_le, ?_⟩
  have hdiff : x - gridPt n j = (2 / (n : ℝ)) * (t - (j : ℝ)) := by
    unfold gridPt
    dsimp only [t]
    field_simp [hnpos.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  calc
    (2 / (n : ℝ)) * |t - (j : ℝ)| ≤ (2 / (n : ℝ)) * (1 / 2) := by gcongr
    _ = 1 / (n : ℝ) := by field_simp [hnpos.ne']

private theorem abs_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_mul, ih]

private theorem poly_sub_gridPt_le {n : ℕ} (hn : 1 ≤ n) {P : Polynomial ℝ}
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {j : ℕ} (hj : j ≤ n) {D : ℝ} (_hD_nn : 0 ≤ D)
    (hD : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      min y (gridPt n j) < z → z < max y (gridPt n j) → |P.derivative.eval z| ≤ D) :
    |P.eval y - P.eval (gridPt n j)| ≤ D * |y - gridPt n j| := by
  have hj_mem := gridPt_mem_Icc hn hj
  rcases lt_trichotomy y (gridPt n j) with hlt | heq | hgt
  · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun z => P.eval z)
      (fun z => P.derivative.eval z) hlt (poly_continuous P).continuousOn
      (fun z _ => P.hasDerivAt z)
    have hη_icc : η ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hy.1 hη.1.le, le_trans hη.2.le hj_mem.2⟩
    have hη_d : |P.derivative.eval η| ≤ D :=
      hD η hη_icc (by simpa [min_eq_left hlt.le] using hη.1)
        (by simpa [max_eq_right hlt.le] using hη.2)
    have hne : gridPt n j - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hid : P.eval y - P.eval (gridPt n j) = P.derivative.eval η * (y - gridPt n j) := by
      rw [hslope]; field_simp [hne]; ring
    rw [hid, abs_mul]
    exact mul_le_mul_of_nonneg_right hη_d (abs_nonneg _)
  · simp [heq]
  · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun z => P.eval z)
      (fun z => P.derivative.eval z) hgt (poly_continuous P).continuousOn
      (fun z _ => P.hasDerivAt z)
    have hη_icc : η ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hj_mem.1 hη.1.le, le_trans hη.2.le hy.2⟩
    have hη_d : |P.derivative.eval η| ≤ D :=
      hD η hη_icc (by simpa [min_eq_right hgt.le] using hη.1)
        (by simpa [max_eq_left hgt.le] using hη.2)
    have hne : y - gridPt n j ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hid : P.eval y - P.eval (gridPt n j) = P.derivative.eval η * (y - gridPt n j) := by
      rw [hslope]; field_simp [hne]
    rw [hid, abs_mul]
    exact mul_le_mul_of_nonneg_right hη_d (abs_nonneg _)

/-- **Ehlich–Zeller (1964) Discrete-to-Continuous Bound (`ehlich_zeller_discrete_sup_bound`):**
If `Q : ℝ[X]` has `natDegree ≤ d` with `d ^ 2 ≤ n / 2` (`1 ≤ n`) and `|Q(gridPt n j)| ≤ M`
for all `j ≤ n`, then `|Q(x)| ≤ 2 * M` on all of `[-1, 1]`. -/
theorem ehlich_zeller_discrete_sup_bound {d n : ℕ} (hn : 1 ≤ n) (hdn : d ^ 2 ≤ n / 2)
    {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ d) {M : ℝ} (hM : ∀ j ≤ n, |Q.eval (gridPt n j)| ≤ M) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 2 * M := by
  obtain ⟨xstar, hxstar_mem, hxstar_max⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ (poly_continuous Q).abs.continuousOn
  let Mstar : ℝ := |Q.eval xstar|
  have hMstar_nn : 0 ≤ Mstar := abs_nonneg _
  have hQ_max : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤ Mstar := fun y hy => hxstar_max hy
  obtain ⟨j, hj_le, hdist⟩ := exists_nearest_gridPt hn hxstar_mem
  have hdiff_bnd : |Q.eval xstar - Q.eval (gridPt n j)| ≤ Mstar / 2 := by
    have hlip := poly_sub_gridPt_le hn hxstar_mem hj_le (mul_nonneg (by positivity) hMstar_nn)
      (fun z hz _ _ => markov_brothers_bound hQ hQ_max hz)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdn_r : (d : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      exact_mod_cast (by omega : d ^ 2 * 2 ≤ 1 * n)
    calc
      |Q.eval xstar - Q.eval (gridPt n j)|
        ≤ ((d : ℝ) ^ 2 * Mstar) * |xstar - gridPt n j| := hlip
      _ ≤ ((d : ℝ) ^ 2 * Mstar) * (1 / (n : ℝ)) := by gcongr
      _ = ((d : ℝ) ^ 2 / (n : ℝ)) * Mstar := by ring
      _ ≤ (1 / 2) * Mstar := by gcongr
      _ = Mstar / 2 := by ring
  have hMstar_le : Mstar ≤ 2 * M := by
    have htri : Mstar ≤ |Q.eval (gridPt n j)| + |Q.eval xstar - Q.eval (gridPt n j)| := by
      have : Q.eval xstar = Q.eval (gridPt n j) + (Q.eval xstar - Q.eval (gridPt n j)) := by ring
      calc
        Mstar = |Q.eval (gridPt n j) + (Q.eval xstar - Q.eval (gridPt n j))| := by rw [← this]
        _ ≤ |Q.eval (gridPt n j)| + |Q.eval xstar - Q.eval (gridPt n j)| := abs_add_le _ _
    have h1 := hM j hj_le
    linarith
  intro x hx
  exact le_trans (hQ_max x hx) hMstar_le

private theorem prod_range_sub_factorial :
    ∀ k : ℕ, ∏ j ∈ Finset.range k, (k + 1 - j) = (k + 1).factorial
  | 0 => by simp
  | k + 1 => by
      rw [Finset.prod_range_succ']
      have h0 : k + 1 + 1 - 0 = k + 2 := by omega
      have hsub : ∏ x ∈ Finset.range k, (k + 1 + 1 - (x + 1)) =
          ∏ x ∈ Finset.range k, (k + 1 - x) :=
        Finset.prod_congr rfl fun x _ => by omega
      rw [h0, hsub, prod_range_sub_factorial k, mul_comm]
      exact (Nat.factorial_succ (k + 1)).symm

private theorem prod_range_left_sub_factorial :
    ∀ i : ℕ, ∏ j ∈ Finset.range i, (i - j) = i.factorial
  | 0 => by simp
  | i + 1 => by
      rw [Finset.prod_range_succ']
      have hsub : ∏ x ∈ Finset.range i, (i + 1 - (x + 1)) =
          ∏ x ∈ Finset.range i, (i - x) :=
        Finset.prod_congr rfl fun x _ => by omega
      rw [Nat.sub_zero, hsub, prod_range_left_sub_factorial i, mul_comm, Nat.factorial_succ]

private theorem prod_Ico_sub_factorial (k : ℕ) :
    ∀ d : ℕ, ∏ j ∈ Finset.Ico (k + 1) (k + 1 + d), (j - k) = d.factorial
  | 0 => by simp
  | d + 1 => by
      rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega,
        Finset.prod_Ico_succ_top (by omega), prod_Ico_sub_factorial k d,
        show k + 1 + d - k = d + 1 by omega, Nat.factorial_succ]
      ring

/-- Shared equispaced product bound: for `r ≤ n`, `1 ≤ n`, and `x ∈ [-1, gridPt n r]`,
`(1)` `∏_{j ≤ r} |x - gridPt n j| ≤ (2 / n) ^ (r + 1) * (r + 1)!`, and
`(2)` for every `i ≤ r`, bounds on the numerator and denominator of Lagrange basis `i`. -/
private theorem equispaced_nodal_products {n r : ℕ} (hn : 1 ≤ n) (_hr : r ≤ n) {x : ℝ}
    (hlo : -1 ≤ x) (hhi : x ≤ gridPt n r) :
    (∏ j ∈ Finset.range (r + 1), |x - gridPt n j| ≤
      (2 / (n : ℝ)) ^ (r + 1) * ((Nat.factorial (r + 1) : ℕ) : ℝ)) ∧
    (∀ i ∈ Finset.range (r + 1),
      ∏ j ∈ (Finset.range (r + 1)).erase i, |x - gridPt n j| ≤
        (2 / (n : ℝ)) ^ r * ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℕ) : ℝ) ∧
      ∏ j ∈ (Finset.range (r + 1)).erase i, |gridPt n i - gridPt n j| =
        (2 / (n : ℝ)) ^ r * ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let t : ℝ := (x + 1) * (n : ℝ) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; nlinarith
  have htr : t ≤ (r : ℝ) := by
    dsimp only [t]
    have hx_le : x ≤ -1 + 2 * (r : ℝ) / (n : ℝ) := hhi
    have : x + 1 ≤ 2 * (r : ℝ) / (n : ℝ) := by linarith
    calc
      (x + 1) * (n : ℝ) / 2 ≤ (2 * (r : ℝ) / (n : ℝ)) * (n : ℝ) / 2 := by gcongr
      _ = (r : ℝ) := by field_simp [hnpos.ne']
  let k : ℕ := if Nat.floor t < r then Nat.floor t else r
  have hkr : k ≤ r := by dsimp only [k]; split_ifs with h <;> [exact h.le; exact le_refl r]
  have hkt : (k : ℝ) ≤ t := by
    dsimp only [k]
    split_ifs with h
    · exact Nat.floor_le ht0
    · exact le_trans (by exact_mod_cast (Nat.le_of_not_lt h)) (Nat.floor_le ht0)
  have htk1 : t ≤ (k : ℝ) + 1 := by
    dsimp only [k]
    split_ifs with h
    · exact (Nat.lt_floor_add_one t).le
    · linarith [htr]
  let g : ℕ → ℕ := fun j => if j = k then 1 else if j < k then k + 1 - j else j - k
  have hg_pos : ∀ j, 1 ≤ g j := fun j => by dsimp [g]; split_ifs <;> omega
  have hg_bnd : ∀ j : ℕ, |t - (j : ℝ)| ≤ (g j : ℝ) := by
    intro j
    dsimp only [g]
    split_ifs with h1 h2
    · subst h1; rw [abs_le, Nat.cast_one]; constructor <;> linarith
    · have hjr : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2.le
      rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega : j ≤ k + 1),
        Nat.cast_add, Nat.cast_one]
      linarith
    · have hkj : k + 1 ≤ j := by omega
      have hkj_r : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
      rw [abs_of_nonpos (by linarith), neg_sub, Nat.cast_sub (by omega : k ≤ j)]
      linarith
  have hg_prod : ∏ j ∈ Finset.range (r + 1), g j = (k + 1).factorial * (r - k).factorial := by
    have hsplit : Finset.range (r + 1) =
        Finset.range k ∪ insert k (Finset.Ico (k + 1) (r + 1)) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hdis1 : Disjoint (Finset.range k) (insert k (Finset.Ico (k + 1) (r + 1))) := by
      rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hj ⊢
      omega
    have hk_not : k ∉ Finset.Ico (k + 1) (r + 1) := by simp
    rw [hsplit, Finset.prod_union hdis1, Finset.prod_insert hk_not]
    have hlo_eq : ∏ j ∈ Finset.range k, g j = (k + 1).factorial := by
      have hid : ∀ j ∈ Finset.range k, g j = k + 1 - j := fun j hj => by
        have hjk : j < k := Finset.mem_range.mp hj
        dsimp only [g]
        simp [show j ≠ k by omega, hjk]
      rw [Finset.prod_congr rfl hid, prod_range_sub_factorial k]
    have hmid_eq : g k = 1 := by simp [g]
    have hhi_eq : ∏ j ∈ Finset.Ico (k + 1) (r + 1), g j = (r - k).factorial := by
      have hid : ∀ j ∈ Finset.Ico (k + 1) (r + 1), g j = j - k := fun j hj => by
        have hkj : k < j := (Finset.mem_Ico.mp hj).1
        dsimp only [g]
        simp [show j ≠ k by omega, show ¬(j < k) by omega]
      rw [Finset.prod_congr rfl hid]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkr
      rw [hd, show k + d - k = d by omega, show k + d + 1 = k + 1 + d by omega]
      exact prod_Ico_sub_factorial k d
    rw [hlo_eq, hmid_eq, hhi_eq, one_mul]
  have hfac_bound : (k + 1).factorial * (r - k).factorial ≤ (r + 1) * r.factorial := by
    have hch : r.choose k * (k.factorial * (r - k).factorial) = r.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hkr
    have hch_pos : 1 ≤ r.choose k := Nat.choose_pos hkr
    have hk_le_fac : k.factorial * (r - k).factorial ≤ r.factorial := by
      calc
        k.factorial * (r - k).factorial = 1 * (k.factorial * (r - k).factorial) := (one_mul _).symm
        _ ≤ r.choose k * (k.factorial * (r - k).factorial) := Nat.mul_le_mul_right _ hch_pos
        _ = r.factorial := hch
    rw [Nat.factorial_succ, mul_assoc]
    exact Nat.mul_le_mul (by omega) hk_le_fac
  have hdiff_pt : ∀ j : ℕ, |x - gridPt n j| = (2 / (n : ℝ)) * |t - (j : ℝ)| := fun j => by
    have hid : x - gridPt n j = (2 / (n : ℝ)) * (t - (j : ℝ)) := by
      unfold gridPt; dsimp only [t]; field_simp [hnpos.ne']; ring
    rw [hid, abs_mul, abs_of_pos (by positivity)]
  refine ⟨?_, ?_⟩
  · calc
      ∏ j ∈ Finset.range (r + 1), |x - gridPt n j|
        = ∏ j ∈ Finset.range (r + 1), ((2 / (n : ℝ)) * |t - (j : ℝ)|) :=
          Finset.prod_congr rfl fun j _ => hdiff_pt j
      _ = (2 / (n : ℝ)) ^ (r + 1) * ∏ j ∈ Finset.range (r + 1), |t - (j : ℝ)| := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ (2 / (n : ℝ)) ^ (r + 1) * ∏ j ∈ Finset.range (r + 1), (g j : ℝ) := by
          gcongr with j _
          exact hg_bnd j
      _ ≤ (2 / (n : ℝ)) ^ (r + 1) * ((Nat.factorial (r + 1) : ℕ) : ℝ) := by
          gcongr
          rw [← Nat.cast_prod]
          exact_mod_cast hg_prod.le.trans (Nat.factorial_succ r ▸ hfac_bound)
  · intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcard : ((Finset.range (r + 1)).erase i).card = r := by
      rw [Finset.card_erase_of_mem hi, Finset.card_range, Nat.add_sub_cancel]
    have hnum_le : ∏ j ∈ (Finset.range (r + 1)).erase i, |x - gridPt n j| ≤
        (2 / (n : ℝ)) ^ r * ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℕ) : ℝ) := by
      have hprod_erase : ∏ j ∈ (Finset.range (r + 1)).erase i, g j ≤
          ∏ j ∈ Finset.range (r + 1), g j := by
        have hm := Finset.mul_prod_erase (Finset.range (r + 1)) g hi
        rw [← hm]
        exact Nat.le_mul_of_pos_left _ (hg_pos i)
      have hprod_erase_r : ∏ j ∈ (Finset.range (r + 1)).erase i, (g j : ℝ) ≤
          ∏ j ∈ Finset.range (r + 1), (g j : ℝ) := by
        rw [← Nat.cast_prod, ← Nat.cast_prod]
        exact_mod_cast hprod_erase
      calc
        ∏ j ∈ (Finset.range (r + 1)).erase i, |x - gridPt n j|
          = ∏ j ∈ (Finset.range (r + 1)).erase i, ((2 / (n : ℝ)) * |t - (j : ℝ)|) :=
            Finset.prod_congr rfl fun j _ => hdiff_pt j
        _ = (2 / (n : ℝ)) ^ r * ∏ j ∈ (Finset.range (r + 1)).erase i, |t - (j : ℝ)| := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        _ ≤ (2 / (n : ℝ)) ^ r * ∏ j ∈ (Finset.range (r + 1)).erase i, (g j : ℝ) := by
            gcongr with j _; exact hg_bnd j
        _ ≤ (2 / (n : ℝ)) ^ r * ∏ j ∈ Finset.range (r + 1), (g j : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_erase_r (by positivity)
        _ ≤ (2 / (n : ℝ)) ^ r * (((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℕ) : ℝ)) := by
            gcongr
            rw [← Nat.cast_prod]
            exact_mod_cast hg_prod.le.trans hfac_bound
        _ = (2 / (n : ℝ)) ^ r * ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℕ) : ℝ) := by ring
    refine ⟨hnum_le, ?_⟩
    have hdiff_grid : ∀ j : ℕ, |gridPt n i - gridPt n j| =
        (2 / (n : ℝ)) * |(i : ℝ) - (j : ℝ)| := fun j => by
      have hid : gridPt n i - gridPt n j = (2 / (n : ℝ)) * ((i : ℝ) - (j : ℝ)) := by
        unfold gridPt; field_simp [hnpos.ne']; ring
      rw [hid, abs_mul, abs_of_pos (by positivity)]
    have hnat_prod : ∏ j ∈ (Finset.range (r + 1)).erase i, |(i : ℝ) - (j : ℝ)| =
        ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ) := by
      have hsplit : (Finset.range (r + 1)).erase i =
          Finset.range i ∪ Finset.Ico (i + 1) (r + 1) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdis : Disjoint (Finset.range i) (Finset.Ico (i + 1) (r + 1)) := by
        rw [Finset.disjoint_left]
        intro j hj
        simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
        omega
      rw [hsplit, Finset.prod_union hdis]
      have h1 : ∏ j ∈ Finset.range i, |(i : ℝ) - (j : ℝ)| = ((Nat.factorial i : ℕ) : ℝ) := by
        have hid : ∀ j ∈ Finset.range i, |(i : ℝ) - (j : ℝ)| = ((i - j : ℕ) : ℝ) := fun j hj => by
          have hji : j ≤ i := (Finset.mem_range.mp hj).le
          have hji_r : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
          rw [abs_of_nonneg (sub_nonneg.mpr hji_r), Nat.cast_sub hji]
        rw [Finset.prod_congr rfl hid, ← Nat.cast_prod, prod_range_left_sub_factorial i]
      have h2 : ∏ j ∈ Finset.Ico (i + 1) (r + 1), |(i : ℝ) - (j : ℝ)| =
          ((Nat.factorial (r - i) : ℕ) : ℝ) := by
        have hid : ∀ j ∈ Finset.Ico (i + 1) (r + 1),
            |(i : ℝ) - (j : ℝ)| = ((j - i : ℕ) : ℝ) := fun j hj => by
          have hij : i ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
          have hij_r : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
          rw [abs_of_nonpos (sub_nonpos.mpr hij_r), neg_sub, Nat.cast_sub hij]
        rw [Finset.prod_congr rfl hid, ← Nat.cast_prod]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hir
        rw [hd, show i + d - i = d by omega, show i + d + 1 = i + 1 + d by omega,
          prod_Ico_sub_factorial i d]
      rw [h1, h2, Nat.cast_mul]
    calc
      ∏ j ∈ (Finset.range (r + 1)).erase i, |gridPt n i - gridPt n j|
        = ∏ j ∈ (Finset.range (r + 1)).erase i, ((2 / (n : ℝ)) * |(i : ℝ) - (j : ℝ)|) :=
          Finset.prod_congr rfl fun j _ => hdiff_grid j
      _ = (2 / (n : ℝ)) ^ r * ∏ j ∈ (Finset.range (r + 1)).erase i, |(i : ℝ) - (j : ℝ)| := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      _ = (2 / (n : ℝ)) ^ r * ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ) := by
          rw [hnat_prod]

private theorem cr_r_bounds {d n : ℕ} (hd : 1 ≤ d) (hdn : 20 * d < n) :
    let r := 24 * d ^ 2 / n + 3
    2 * r ≤ n ∧ 24 * (d : ℝ) ^ 2 / (n : ℝ) < ((r + 1 : ℕ) : ℝ) := by
  intro r
  have hn : 21 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : 400 * d ^ 2 < n ^ 2 := by
    have h20 : (20 * d) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hdn (by norm_num)
    linarith
  have hmul : 25 * (48 * d ^ 2) < 25 * ((n - 5) * n) := by
    have h1 : 25 * (48 * d ^ 2) = 3 * (400 * d ^ 2) := by ring
    have h2 : 3 * n ^ 2 ≤ 25 * ((n - 5) * n) := by
      zify [show 5 ≤ n by omega]
      nlinarith
    linarith
  have h48_lt : 48 * d ^ 2 < (n - 5) * n := by omega
  have hdiv : 24 * d ^ 2 / n * n ≤ 24 * d ^ 2 := Nat.div_mul_le_self _ _
  have h2div : 2 * (24 * d ^ 2 / n) < n - 5 := by
    by_contra hc
    have hge : n - 5 ≤ 2 * (24 * d ^ 2 / n) := by omega
    have hle1 : (n - 5) * n ≤ 2 * (24 * d ^ 2 / n) * n := Nat.mul_le_mul_right n hge
    have hle2 : 2 * (24 * d ^ 2 / n) * n ≤ 48 * d ^ 2 := by
      calc
        2 * (24 * d ^ 2 / n) * n = 2 * (24 * d ^ 2 / n * n) := by ring
        _ ≤ 2 * (24 * d ^ 2) := Nat.mul_le_mul_left 2 hdiv
        _ = 48 * d ^ 2 := by ring
    omega
  refine ⟨by omega, ?_⟩
  have hlt_nat : 24 * d ^ 2 < n * (24 * d ^ 2 / n + 1) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hlt_r : 24 * (d : ℝ) ^ 2 < (n : ℝ) * (((24 * d ^ 2 / n + 1 : ℕ) : ℝ)) := by
    exact_mod_cast hlt_nat
  rw [div_lt_iff₀ hnpos]
  have hle_cast : (((24 * d ^ 2 / n + 1 : ℕ) : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 24 * d ^ 2 / n + 1 ≤ r + 1)
  linarith [mul_le_mul_of_nonneg_left hle_cast hnpos.le, hlt_r]

private theorem cr_left_boundary {d n r : ℕ} (hn : 1 ≤ n) (hr_ge : 3 ≤ r) (hr_le_n : r ≤ n)
    (hr_gt : 24 * (d : ℝ) ^ 2 / (n : ℝ) < ((r + 1 : ℕ) : ℝ))
    {P : Polynomial ℝ} (hPdeg : P.natDegree ≤ d) {M Mstar : ℝ}
    (hPM : ∀ j ≤ n, |P.eval (gridPt n j)| ≤ M)
    (hPmax : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ Mstar)
    {y : ℝ} (hlo : -1 ≤ y) (hhi : y ≤ gridPt n r) :
    |P.eval y| ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M + Mstar / 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hPM 0 (Nat.zero_le n))
  have hMstar_nn : 0 ≤ Mstar := le_trans (abs_nonneg _) (hPmax 0 ⟨by norm_num, by norm_num⟩)
  by_cases hnode : ∃ j ≤ r, y = gridPt n j
  · obtain ⟨j, hjr, rfl⟩ := hnode
    have h1 := hPM j (hjr.trans hr_le_n)
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos r) (pow_pos (by omega) r)
    nlinarith
  · push Not at hnode
    let L := Lagrange.interpolate (Finset.range (r + 1)) (gridPt n) (fun j => P.eval (gridPt n j))
    have hL_le : |L.eval y| ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M := by
      dsimp only [L]
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have heq_prod := (equispaced_nodal_products hn hr_le_n hlo hhi).2
      have hterm : ∀ i ∈ Finset.range (r + 1),
          |(Polynomial.C (P.eval (gridPt n i)) *
            Lagrange.basis (Finset.range (r + 1)) (gridPt n) i).eval y| ≤
            ((r + 1 : ℕ) : ℝ) * (r.choose i : ℝ) * M := by
        intro i hi
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        obtain ⟨hnum, hden⟩ := heq_prod i hi
        have hbasis_eval : (Lagrange.basis (Finset.range (r + 1)) (gridPt n) i).eval y =
            (∏ j ∈ (Finset.range (r + 1)).erase i, (y - gridPt n j)) /
              (∏ j ∈ (Finset.range (r + 1)).erase i, (gridPt n i - gridPt n j)) := by
          simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
            div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
          ring
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, hbasis_eval, abs_div,
          abs_prod_real, abs_prod_real, hden]
        have hden_pos :
            0 < (2 / (n : ℝ)) ^ r * ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ) := by
          have : 0 < Nat.factorial i * Nat.factorial (r - i) :=
            Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (r - i))
          positivity
        have hratio : ((2 / (n : ℝ)) ^ r * ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℕ) : ℝ)) /
            ((2 / (n : ℝ)) ^ r * ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ)) =
            ((r + 1 : ℕ) : ℝ) * (r.choose i : ℝ) := by
          have h2n_ne : (2 / (n : ℝ)) ^ r ≠ 0 := by positivity
          have hfac_id : ((Nat.factorial r : ℕ) : ℝ) =
              ((r.choose i : ℕ) : ℝ) * ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ) := by
            have hnat := (Nat.choose_mul_factorial_mul_factorial hir).symm
            rw [mul_assoc] at hnat
            exact_mod_cast hnat
          rw [hfac_id]
          have hfi_ne : ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ) ≠ 0 := by
            have : 0 < Nat.factorial i * Nat.factorial (r - i) :=
              Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (r - i))
            positivity
          field_simp [h2n_ne, hfi_ne]
        have hbasis_le : (∏ j ∈ (Finset.range (r + 1)).erase i, |y - gridPt n j|) /
            ((2 / (n : ℝ)) ^ r * ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ)) ≤
            ((r + 1 : ℕ) : ℝ) * (r.choose i : ℝ) := by
          rw [← hratio]
          exact div_le_div_of_nonneg_right hnum hden_pos.le
        calc
          |P.eval (gridPt n i)| * ((∏ j ∈ (Finset.range (r + 1)).erase i, |y - gridPt n j|) /
              ((2 / (n : ℝ)) ^ r * ((Nat.factorial i * Nat.factorial (r - i) : ℕ) : ℝ)))
            ≤ M * (((r + 1 : ℕ) : ℝ) * (r.choose i : ℝ)) :=
              mul_le_mul (hPM i (hir.trans hr_le_n)) hbasis_le (by positivity) hM_nn
          _ = ((r + 1 : ℕ) : ℝ) * (r.choose i : ℝ) * M := by ring
      calc
        ∑ i ∈ Finset.range (r + 1),
            |(Polynomial.C (P.eval (gridPt n i)) *
              Lagrange.basis (Finset.range (r + 1)) (gridPt n) i).eval y|
          ≤ ∑ i ∈ Finset.range (r + 1), ((r + 1 : ℕ) : ℝ) * (r.choose i : ℝ) * M :=
            Finset.sum_le_sum hterm
        _ = ((r + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * M := by
            rw [← Finset.sum_mul, Finset.mul_sum]
        _ = ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M := by
            have hsum : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
              exact_mod_cast Nat.sum_range_choose r
            rw [hsum]
    have hy_lo : gridPt n 0 ≤ y := by simpa [gridPt] using hlo
    obtain ⟨ξ, hξ_mem, hrem⟩ := cauchy_interpolation_remainder P r (gridPt n)
      (gridPt_strictMono hn) hy_lo hhi hnode
    have hξ_icc : ξ ∈ Set.Icc (-1 : ℝ) 1 := by
      have h0 : gridPt n 0 = -1 := by simp [gridPt]
      have hr_mem := gridPt_mem_Icc hn hr_le_n
      exact ⟨h0 ▸ hξ_mem.1, le_trans hξ_mem.2 hr_mem.2⟩
    have hmark := iterated_markov_bound hPdeg hPmax (r + 1) hξ_icc
    have hT := (chebyshev_iterate_deriv_eval_one_le d (r + 1)).2
    have hnod_le := (equispaced_nodal_products hn hr_le_n hlo hhi).1
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (r + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (r + 1))
    have hrem_abs : |P.eval y - L.eval y| ≤ Mstar / 4 := by
      have hrem_abs_eq := congrArg abs hrem
      have h1 : |P.eval y - L.eval y| =
          (|(Polynomial.derivative^[r + 1] P).eval ξ| / ((Nat.factorial (r + 1) : ℕ) : ℝ)) *
            ∏ j ∈ Finset.range (r + 1), |y - gridPt n j| := by
        rw [hrem_abs_eq, abs_mul, abs_div, abs_of_pos hfac_pos, abs_prod_real]
      rw [h1]
      have hderiv_bnd : |(Polynomial.derivative^[r + 1] P).eval ξ| ≤
          (2 : ℝ) ^ (r + 1) * ((d : ℝ) ^ (2 * (r + 1)) / ((Nat.factorial (r + 1) : ℕ) : ℝ)) *
            Mstar :=
        hmark.trans (by gcongr)
      have hratio_bnd : (12 * (d : ℝ) ^ 2 / ((n : ℝ) * ((r + 1 : ℕ) : ℝ))) ≤ 1 / 2 := by
        have hrp_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ (by positivity)]
        have hlt_mul : 24 * (d : ℝ) ^ 2 < ((r + 1 : ℕ) : ℝ) * (n : ℝ) :=
          (div_lt_iff₀ hnpos).mp hr_gt
        linarith
      have hpow_3 : ((r + 1 : ℕ) : ℝ) ^ (r + 1) ≤
          (3 : ℝ) ^ (r + 1) * ((Nat.factorial (r + 1) : ℕ) : ℝ) :=
        pow_le_three_pow_mul_factorial (r + 1)
      have hinv_fac : (((Nat.factorial (r + 1) : ℕ) : ℝ))⁻¹ ≤
          (3 : ℝ) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by
        have hrp_pow_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by positivity
        rw [le_div_iff₀ hrp_pow_pos]
        calc
          (((Nat.factorial (r + 1) : ℕ) : ℝ))⁻¹ * ((r + 1 : ℕ) : ℝ) ^ (r + 1)
            ≤ (((Nat.factorial (r + 1) : ℕ) : ℝ))⁻¹ *
                ((3 : ℝ) ^ (r + 1) * ((Nat.factorial (r + 1) : ℕ) : ℝ)) := by gcongr
          _ = (3 : ℝ) ^ (r + 1) := by field_simp [hfac_pos.ne']
      have hA_bnd : ((2 : ℝ) ^ (r + 1) * (d : ℝ) ^ (2 * (r + 1)) /
          ((Nat.factorial (r + 1) : ℕ) : ℝ)) * ((2 / (n : ℝ)) ^ (r + 1)) ≤ 1 / 4 := by
        calc
          ((2 : ℝ) ^ (r + 1) * (d : ℝ) ^ (2 * (r + 1)) /
              ((Nat.factorial (r + 1) : ℕ) : ℝ)) * ((2 / (n : ℝ)) ^ (r + 1))
            = (4 * (d : ℝ) ^ 2 / (n : ℝ)) ^ (r + 1) * (((Nat.factorial (r + 1) : ℕ) : ℝ))⁻¹ := by
                rw [show (4 : ℝ) = 2 * 2 by norm_num]
                simp only [div_pow, mul_pow, pow_mul]
                ring
          _ ≤ (4 * (d : ℝ) ^ 2 / (n : ℝ)) ^ (r + 1) *
                ((3 : ℝ) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) := by gcongr
          _ = (12 * (d : ℝ) ^ 2 / ((n : ℝ) * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) := by
                rw [← div_pow (3 : ℝ), ← mul_pow]
                congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ (r + 1) := pow_le_pow_left₀ (by positivity) hratio_bnd (r + 1)
          _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      calc
        (|(Polynomial.derivative^[r + 1] P).eval ξ| / ((Nat.factorial (r + 1) : ℕ) : ℝ)) *
            ∏ j ∈ Finset.range (r + 1), |y - gridPt n j|
          ≤ (((2 : ℝ) ^ (r + 1) * ((d : ℝ) ^ (2 * (r + 1)) /
                ((Nat.factorial (r + 1) : ℕ) : ℝ)) * Mstar) /
                ((Nat.factorial (r + 1) : ℕ) : ℝ)) *
                ((2 / (n : ℝ)) ^ (r + 1) * ((Nat.factorial (r + 1) : ℕ) : ℝ)) := by gcongr
        _ = (((2 : ℝ) ^ (r + 1) * (d : ℝ) ^ (2 * (r + 1)) /
                ((Nat.factorial (r + 1) : ℕ) : ℝ)) * (2 / (n : ℝ)) ^ (r + 1)) * Mstar := by
              field_simp [hfac_pos.ne']
        _ ≤ (1 / 4) * Mstar := by gcongr
        _ = Mstar / 4 := by ring
    calc
      |P.eval y| = |L.eval y + (P.eval y - L.eval y)| := by ring_nf
      _ ≤ |L.eval y| + |P.eval y - L.eval y| := abs_add_le _ _
      _ ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M + Mstar / 4 := add_le_add hL_le hrem_abs

private theorem cr_interior {d n r : ℕ} (hn : 1 ≤ n) (hr_ge : 3 ≤ r) (hr_le_n : r ≤ n)
    (hr_gt : 24 * (d : ℝ) ^ 2 / (n : ℝ) < ((r + 1 : ℕ) : ℝ))
    {P : Polynomial ℝ} (hPdeg : P.natDegree ≤ d) {M Mstar : ℝ}
    (hPM : ∀ j ≤ n, |P.eval (gridPt n j)| ≤ M) (hPmax : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ Mstar)
    {y : ℝ} (hy_lo : gridPt n r < y) (hy_hi : y ≤ gridPt n (n - r)) : |P.eval y| ≤ M + Mstar / 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hMstar_nn : 0 ≤ Mstar := le_trans (abs_nonneg _) (hPmax 0 ⟨by norm_num, by norm_num⟩)
  have hy_icc : y ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_trans (gridPt_mem_Icc hn hr_le_n).1 hy_lo.le, le_trans hy_hi (gridPt_mem_Icc hn (Nat.sub_le n r)).2⟩
  obtain ⟨j, hj_le, hdist⟩ := exists_nearest_gridPt hn hy_icc
  have h_gap_pos : 0 < (2 * (r : ℝ) - 1) / (n : ℝ) := by
    have : (1 : ℝ) < 2 * (r : ℝ) := by exact_mod_cast (by omega : 1 < 2 * r)
    exact div_pos (by linarith) hnpos
  have hsqrt_pos : 0 < Real.sqrt ((2 * (r : ℝ) - 1) / (n : ℝ)) := Real.sqrt_pos.mpr h_gap_pos
  have hlip := poly_sub_gridPt_le hn hy_icc hj_le (D := (d : ℝ) * Mstar / Real.sqrt ((2 * (r : ℝ) - 1) / (n : ℝ)))
    (by positivity) (fun z _ hmin hmax => by
    have hy_j_lo : y - 1 / (n : ℝ) ≤ gridPt n j := by linarith [(abs_le.mp hdist).2]
    have hy_j_hi : gridPt n j ≤ y + 1 / (n : ℝ) := by linarith [(abs_le.mp hdist).1]
    have hid_lo : gridPt n r - 1 / (n : ℝ) = -1 + (2 * (r : ℝ) - 1) / (n : ℝ) := by
      unfold gridPt; field_simp [hnpos.ne']; ring
    have hid_hi : gridPt n (n - r) + 1 / (n : ℝ) = 1 - (2 * (r : ℝ) - 1) / (n : ℝ) := by
      unfold gridPt; rw [Nat.cast_sub hr_le_n]; field_simp [hnpos.ne']; ring
    have hz_lo : -1 + (2 * (r : ℝ) - 1) / (n : ℝ) ≤ z := by
      linarith [le_min (by linarith [show (0 : ℝ) < 1 / n by positivity] : gridPt n r - 1 / n ≤ y)
        (by linarith : gridPt n r - 1 / n ≤ gridPt n j)]
    have hz_hi : z ≤ 1 - (2 * (r : ℝ) - 1) / (n : ℝ) := by
      linarith [max_le (by linarith [show (0 : ℝ) < 1 / n by positivity] : y ≤ gridPt n (n - r) + 1 / n)
        (by linarith : gridPt n j ≤ gridPt n (n - r) + 1 / n)]
    have h1_sq : (2 * (r : ℝ) - 1) / (n : ℝ) ≤ 1 - z ^ 2 := by
      have h1p : (2 * (r : ℝ) - 1) / (n : ℝ) ≤ 1 + z := by linarith
      have h1m : (2 * (r : ℝ) - 1) / (n : ℝ) ≤ 1 - z := by linarith
      rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]; by_cases hz0 : 0 ≤ z <;> nlinarith
    exact (bernstein_deriv_bound hPdeg hPmax ⟨by linarith, by linarith⟩).trans
      (div_le_div_of_nonneg_left (by positivity) hsqrt_pos (Real.sqrt_le_sqrt h1_sq)))
  have hd_ratio : (d : ℝ) / ((n : ℝ) * Real.sqrt ((2 * (r : ℝ) - 1) / (n : ℝ))) ≤ 1 / 4 := by
    have h48 : 16 * (d : ℝ) ^ 2 ≤ (n : ℝ) * (2 * (r : ℝ) - 1) := by
      have hlt : 24 * (d : ℝ) ^ 2 < (n : ℝ) * ((r + 1 : ℕ) : ℝ) := by
        rw [mul_comm (n : ℝ)]; exact (div_lt_iff₀ hnpos).mp hr_gt
      have hr2 : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
        rw [Nat.cast_add, Nat.cast_one]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hr2 hnpos.le]
    have hsq_rhs : (4 * (d : ℝ)) ^ 2 ≤ ((n : ℝ) * Real.sqrt ((2 * (r : ℝ) - 1) / (n : ℝ))) ^ 2 := by
      conv_rhs => rw [mul_pow, Real.sq_sqrt h_gap_pos.le]
      calc (4 * (d : ℝ)) ^ 2 = 16 * (d : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) * (2 * (r : ℝ) - 1) := h48
        _ = (n : ℝ) ^ 2 * ((2 * (r : ℝ) - 1) / (n : ℝ)) := by field_simp [hnpos.ne']
    have hle_abs : 4 * (d : ℝ) ≤ (n : ℝ) * Real.sqrt ((2 * (r : ℝ) - 1) / (n : ℝ)) := by
      nlinarith [mul_pos hnpos hsqrt_pos]
    rw [div_le_iff₀ (mul_pos hnpos hsqrt_pos)]; linarith
  have hdiff_bnd : |P.eval y - P.eval (gridPt n j)| ≤ Mstar / 4 := by
    calc |P.eval y - P.eval (gridPt n j)|
        ≤ ((d : ℝ) * Mstar / Real.sqrt ((2 * (r : ℝ) - 1) / (n : ℝ))) * |y - gridPt n j| := hlip
      _ ≤ ((d : ℝ) * Mstar / Real.sqrt ((2 * (r : ℝ) - 1) / (n : ℝ))) * (1 / (n : ℝ)) := by gcongr
      _ = ((d : ℝ) / ((n : ℝ) * Real.sqrt ((2 * (r : ℝ) - 1) / (n : ℝ)))) * Mstar := by ring
      _ ≤ (1 / 4) * Mstar := by gcongr
      _ = Mstar / 4 := by ring
  have htri : |P.eval y| ≤ |P.eval (gridPt n j)| + |P.eval y - P.eval (gridPt n j)| := by
    have h1 := abs_add_le (P.eval (gridPt n j)) (P.eval y - P.eval (gridPt n j))
    simpa [add_sub_cancel] using h1
  linarith [hPM j hj_le]

/-- **Coppersmith–Rivlin (1992) Discrete-to-Continuous Bound (`coppersmith_rivlin_discrete_sup_bound`):**
If `1 ≤ d`, `20 * d < n`, `Q : ℝ[X]` has `natDegree ≤ d`, and `|Q(gridPt n j)| ≤ M` for all
`j ≤ n`, then `|Q(x)| ≤ 2 ^ (48 * d ^ 2 / n + 8) * M` on all of `[-1, 1]`. -/
theorem coppersmith_rivlin_discrete_sup_bound {d n : ℕ} (hd : 1 ≤ d) (hdn : 20 * d < n)
    {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ d) {M : ℝ} (hM : ∀ j ≤ n, |Q.eval (gridPt n j)| ≤ M) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ (2 : ℝ) ^ (48 * d ^ 2 / n + 8) * M := by
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (Nat.zero_le n))
  let r : ℕ := 24 * d ^ 2 / n + 3
  obtain ⟨hr_2n, hr_gt_real⟩ := cr_r_bounds hd hdn
  have hr_ge : 3 ≤ r := Nat.le_add_left 3 _
  have hr_le_n : r ≤ n := by omega
  obtain ⟨xstar, hxstar_mem, hxstar_max⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ (poly_continuous Q).abs.continuousOn
  let Mstar : ℝ := |Q.eval xstar|
  have hQ_max : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤ Mstar := fun y hy => hxstar_max hy
  have hleft_mid : ∀ (P : Polynomial ℝ), P.natDegree ≤ d →
      (∀ j ≤ n, |P.eval (gridPt n j)| ≤ M) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ Mstar) →
      ∀ y ∈ Set.Icc (-1 : ℝ) (gridPt n (n - r)),
        |P.eval y| ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M + Mstar / 4 := by
    intro P hPdeg hPM hPmax y hy
    by_cases hleft : y ≤ gridPt n r
    · exact cr_left_boundary hn hr_ge hr_le_n hr_gt_real hPdeg hPM hPmax hy.1 hleft
    · have h1 := cr_interior hn hr_ge hr_le_n hr_gt_real hPdeg hPM hPmax (lt_of_not_ge hleft) hy.2
      have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos r) (pow_pos (by omega) r)
      nlinarith
  have hQ_all : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |Q.eval y| ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M + Mstar / 4 := by
    intro y hy
    by_cases hmid : y ≤ gridPt n (n - r)
    · exact hleft_mid Q hQ hM hQ_max y ⟨hy.1, hmid⟩
    · have hgt : gridPt n (n - r) < y := lt_of_not_ge hmid
      let Q_flip : Polynomial ℝ := Q.comp (-Polynomial.X)
      have hQf_deg : Q_flip.natDegree ≤ d := (Polynomial.natDegree_comp_le).trans (by simpa using hQ)
      have hQf_M : ∀ j ≤ n, |Q_flip.eval (gridPt n j)| ≤ M := fun j hj => by
        have hid : -gridPt n j = gridPt n (n - j) := by
          unfold gridPt; rw [Nat.cast_sub hj]; field_simp [hnpos.ne']; ring
        simp only [Q_flip, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hid]
        exact hM (n - j) (Nat.sub_le n j)
      have hQf_max : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |Q_flip.eval z| ≤ Mstar := fun z hz => by
        simp only [Q_flip, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
        exact hQ_max (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have hneg_y : -y ∈ Set.Icc (-1 : ℝ) (gridPt n (n - r)) := by
        have hid : -gridPt n (n - r) = gridPt n r := by
          unfold gridPt; rw [Nat.cast_sub hr_le_n]; field_simp [hnpos.ne']; ring
        have hrr : gridPt n r ≤ gridPt n (n - r) :=
          (gridPt_strictMono hn).monotone (by omega)
        constructor
        · linarith [hy.2]
        · have : -y < -gridPt n (n - r) := neg_lt_neg hgt
          rw [hid] at this
          exact le_trans this.le hrr
      have hres := hleft_mid Q_flip hQf_deg hQf_M hQf_max (-y) hneg_y
      simpa [Q_flip] using hres
  have hMstar_bnd : Mstar ≤ 2 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M := by
    have hst : Mstar ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M + Mstar / 4 := hQ_all xstar hxstar_mem
    have hnn : 0 ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M := by positivity
    linarith
  have hpow_bnd : 2 * (r + 1) * 2 ^ r ≤ 2 ^ (48 * d ^ 2 / n + 8) := by
    have h1 : ∀ m : ℕ, m + 1 ≤ 2 ^ (m + 1) := fun m => by
      induction m with
      | zero => norm_num
      | succ m ih => rw [pow_succ]; omega
    have h2 : 2 * (r + 1) * 2 ^ r ≤ 2 ^ (2 * r + 2) := by
      calc
        2 * (r + 1) * 2 ^ r ≤ 2 * 2 ^ (r + 1) * 2 ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (h1 r))
        _ = 2 ^ (2 * r + 2) := by rw [← pow_succ', ← pow_add]; ring_nf
    have h3 : 2 * r + 2 ≤ 48 * d ^ 2 / n + 8 := by
      have h24 : 2 * (24 * d ^ 2 / n) ≤ 48 * d ^ 2 / n := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc
          2 * (24 * d ^ 2 / n) * n = 2 * (24 * d ^ 2 / n * n) := by ring
          _ ≤ 2 * (24 * d ^ 2) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
          _ = 48 * d ^ 2 := by ring
      omega
    exact h2.trans (Nat.pow_le_pow_right (by omega) h3)
  intro x hx
  calc
    |Q.eval x| ≤ Mstar := hQ_max x hx
    _ ≤ 2 * ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * M := hMstar_bnd
    _ = ((2 * (r + 1) * 2 ^ r : ℕ) : ℝ) * M := by push_cast; ring
    _ ≤ (2 : ℝ) ^ (48 * d ^ 2 / n + 8) * M := by
        gcongr
        exact_mod_cast hpow_bnd

/-! ## Section 4: Fejér Kernel and Paturi's $\Omega(\sqrt{n \cdot m(f)})$ Lower Bound -/

/-- Formal finite cosine sum `∑ j, c_j cos(j u)` represented as `ℕ →₀ ℝ`. -/
abbrev CosSum : Type := ℕ →₀ ℝ

/-- Evaluation of a formal cosine sum `c` at angle `u : ℝ`: `∑ j ∈ c.support, c j * cos (j * u)`. -/
noncomputable def cosEval (c : CosSum) (u : ℝ) : ℝ :=
  ∑ j ∈ c.support, c j * Real.cos ((j : ℝ) * u)

private theorem cosEval_eq_finsupp_sum (c : CosSum) (u : ℝ) :
    cosEval c u = c.sum fun j a => a * Real.cos ((j : ℝ) * u) := rfl

@[simp]
private theorem cosEval_single (k : ℕ) (a u : ℝ) :
    cosEval (Finsupp.single k a) u = a * Real.cos ((k : ℝ) * u) := by
  rw [cosEval_eq_finsupp_sum, Finsupp.sum_single_index (by ring)]

private theorem cosEval_add (c₁ c₂ : CosSum) (u : ℝ) :
    cosEval (c₁ + c₂) u = cosEval c₁ u + cosEval c₂ u := by
  rw [cosEval_eq_finsupp_sum, cosEval_eq_finsupp_sum, cosEval_eq_finsupp_sum]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem cosEval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → CosSum) (u : ℝ) :
    cosEval (∑ i ∈ s, f i) u = ∑ i ∈ s, cosEval (f i) u := by
  classical
  induction s using Finset.induction with
  | empty => simp [cosEval]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cosEval_add, ih]

private theorem support_finset_sum_subset {ι : Type*} (s : Finset ι) (f : ι → CosSum)
    {t : Finset ℕ} (ht : ∀ i ∈ s, (f i).support ⊆ t) : (∑ i ∈ s, f i).support ⊆ t := by
  intro x hx; by_contra hxt
  rw [Finsupp.mem_support_iff, Finsupp.coe_finsetSum, Finset.sum_apply] at hx
  exact hx (Finset.sum_eq_zero fun i hi => by
    by_contra hne; exact hxt (ht i hi (Finsupp.mem_support_iff.mpr hne)))

private theorem support_add_subset {c₁ c₂ : CosSum} {t : Finset ℕ}
    (h₁ : c₁.support ⊆ t) (h₂ : c₂.support ⊆ t) : (c₁ + c₂).support ⊆ t := fun _ hx =>
  (Finset.mem_union.mp (Finsupp.support_add hx)).elim (fun h => h₁ h) (fun h => h₂ h)

private theorem cos_mul_cos_dist (j k : ℕ) (u : ℝ) :
    Real.cos ((j : ℝ) * u) * Real.cos ((k : ℝ) * u) =
      (Real.cos (((j + k : ℕ) : ℝ) * u) +
        Real.cos (((if k ≤ j then j - k else k - j : ℕ) : ℝ) * u)) / 2 := by
  split_ifs with h
  · rw [Nat.cast_add, Nat.cast_sub h, add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  · have hk : j ≤ k := by omega
    rw [Nat.cast_add, Nat.cast_sub hk, add_mul, sub_mul,
      ← Real.cos_neg ((k : ℝ) * u - (j : ℝ) * u), neg_sub, Real.cos_add, Real.cos_sub]; ring

/-- Product of two formal cosine sums via `cos α * cos β = (cos(α+β) + cos(α-β))/2`. -/
noncomputable def cosMul (c₁ c₂ : CosSum) : CosSum :=
  ∑ j ∈ c₁.support, ∑ k ∈ c₂.support,
    (Finsupp.single (j + k) (c₁ j * c₂ k / 2) +
      Finsupp.single (if k ≤ j then j - k else k - j) (c₁ j * c₂ k / 2))

private theorem cosEval_cosMul (c₁ c₂ : CosSum) (u : ℝ) :
    cosEval (cosMul c₁ c₂) u = cosEval c₁ u * cosEval c₂ u := by
  unfold cosMul; rw [cosEval_finset_sum]
  simp_rw [cosEval_finset_sum, cosEval_add, cosEval_single]
  have hterm : ∀ j k : ℕ,
      c₁ j * c₂ k / 2 * Real.cos (((j + k : ℕ) : ℝ) * u) +
        c₁ j * c₂ k / 2 * Real.cos (((if k ≤ j then j - k else k - j : ℕ) : ℝ) * u) =
        (c₁ j * Real.cos ((j : ℝ) * u)) * (c₂ k * Real.cos ((k : ℝ) * u)) := fun j k => by
    calc c₁ j * c₂ k / 2 * Real.cos (((j + k : ℕ) : ℝ) * u) +
          c₁ j * c₂ k / 2 * Real.cos (((if k ≤ j then j - k else k - j : ℕ) : ℝ) * u)
        = c₁ j * c₂ k * ((Real.cos (((j + k : ℕ) : ℝ) * u) +
            Real.cos (((if k ≤ j then j - k else k - j : ℕ) : ℝ) * u)) / 2) := by ring
      _ = c₁ j * c₂ k * (Real.cos ((j : ℝ) * u) * Real.cos ((k : ℝ) * u)) := by
          rw [← cos_mul_cos_dist j k u]
      _ = (c₁ j * Real.cos ((j : ℝ) * u)) * (c₂ k * Real.cos ((k : ℝ) * u)) := by ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]; rfl

private theorem cosMul_support_subset {c₁ c₂ : CosSum} {d₁ d₂ : ℕ}
    (h₁ : c₁.support ⊆ Finset.range (d₁ + 1)) (h₂ : c₂.support ⊆ Finset.range (d₂ + 1)) :
    (cosMul c₁ c₂).support ⊆ Finset.range (d₁ + d₂ + 1) := by
  refine support_finset_sum_subset _ _ fun j hj => support_finset_sum_subset _ _ fun k hk => ?_
  have hj1 : j ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (h₁ hj))
  have hk2 : k ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (h₂ hk))
  refine support_add_subset
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))))
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr ?_)))
  split_ifs <;> omega

/-- Formal `q`-th power of a cosine sum `c : CosSum`. -/
noncomputable def cosPow (c : CosSum) : ℕ → CosSum
  | 0 => Finsupp.single 0 1
  | q + 1 => cosMul (cosPow c q) c

private theorem cosEval_cosPow (c : CosSum) (q : ℕ) (u : ℝ) :
    cosEval (cosPow c q) u = (cosEval c u) ^ q := by
  induction q with
  | zero => simp [cosPow]
  | succ q ih => rw [cosPow, cosEval_cosMul, ih, pow_succ]

private theorem cosPow_support_subset {c : CosSum} {d : ℕ}
    (hc : c.support ⊆ Finset.range (d + 1)) (q : ℕ) :
    (cosPow c q).support ⊆ Finset.range (q * d + 1) := by
  induction q with
  | zero =>
      simp only [cosPow, zero_mul, zero_add]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
  | succ q ih =>
      rw [cosPow, show (q + 1) * d + 1 = q * d + d + 1 by ring]; exact cosMul_support_subset ih hc

/-- Symmetric cosine localization polynomial `W(x)` constructed from `c : CosSum` and angle `θ₀`:
at `x = cos θ`, `W(cos θ) = cosEval c (θ - θ₀) + cosEval c (θ + θ₀)`. -/
noncomputable def toEvenSymPoly (c : CosSum) (θ₀ : ℝ) : Polynomial ℝ :=
  ∑ j ∈ c.support,
    Polynomial.C (2 * c j * Real.cos ((j : ℝ) * θ₀)) * Polynomial.Chebyshev.T ℝ (j : ℤ)

/-- Degree bound: if `c.support ⊆ Finset.range (D + 1)`, then `(toEvenSymPoly c θ₀).natDegree ≤ D`. -/
theorem natDegree_toEvenSymPoly_le {c : CosSum} {D : ℕ}
    (hc : c.support ⊆ Finset.range (D + 1)) (θ₀ : ℝ) : (toEvenSymPoly c θ₀).natDegree ≤ D := by
  unfold toEvenSymPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
  rw [Polynomial.Chebyshev.natDegree_T ℝ (j : ℤ), Int.natAbs_natCast]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc hj))

/-- Evaluation identity: `(toEvenSymPoly c θ₀).eval (cos θ) = cosEval c (θ - θ₀) + cosEval c (θ + θ₀)`. -/
theorem eval_toEvenSymPoly (c : CosSum) (θ₀ θ : ℝ) :
    (toEvenSymPoly c θ₀).eval (Real.cos θ) = cosEval c (θ - θ₀) + cosEval c (θ + θ₀) := by
  unfold toEvenSymPoly cosEval; rw [Polynomial.eval_finsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast,
    mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring

/-- Order-`s` Fejér cosine kernel `Φ_s(u) = 1/s + ∑_{j=1}^{s-1} (2/s)(1 - j/s) cos(j u)`. -/
noncomputable def fejerCosSum (s : ℕ) : CosSum :=
  if s = 0 then Finsupp.single 0 1
  else Finsupp.single 0 (1 / (s : ℝ)) +
    ∑ j ∈ Finset.Ico 1 s, Finsupp.single j ((2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)))

private theorem fejerCosSum_support_subset {s : ℕ} (hs : 1 ≤ s) :
    (fejerCosSum s).support ⊆ Finset.range ((s - 1) + 1) := by
  have hs0 : s ≠ 0 := by omega
  simp only [fejerCosSum, hs0, ↓reduceIte]
  refine support_add_subset
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))))
    (support_finset_sum_subset _ _ fun j hj => by
      have hj_lt : j < s := (Finset.mem_Ico.mp hj).2
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))))

private theorem cosEval_fejerCosSum_formula {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    cosEval (fejerCosSum s) u = 1 / (s : ℝ) + ∑ j ∈ Finset.Ico 1 s,
      (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * u) := by
  have hs0 : s ≠ 0 := by omega
  simp only [fejerCosSum, hs0, ↓reduceIte, cosEval_add, cosEval_finset_sum, cosEval_single,
    Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]

private theorem fejer_eval_zero_aux (s : ℕ) :
    (s : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 s, ((s : ℝ) - (j : ℝ)) = (s : ℝ) ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
      rcases eq_or_ne s 0 with rfl | hs0
      · simp
      · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        rw [Finset.sum_Ico_succ_top hs1]
        have hstep : ∑ j ∈ Finset.Ico 1 s, (((s + 1 : ℕ) : ℝ) - (j : ℝ)) =
            (∑ j ∈ Finset.Ico 1 s, ((s : ℝ) - (j : ℝ))) + ((s : ℝ) - 1) := by
          rw [Finset.sum_congr rfl (fun j _ => by push_cast; ring :
              ∀ j ∈ Finset.Ico 1 s, (((s + 1 : ℕ) : ℝ) - j) = ((s : ℝ) - j) + 1),
            Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
            Nat.cast_sub hs1, Nat.cast_one]
        rw [hstep, show ((s + 1 : ℕ) : ℝ) - (s : ℝ) = 1 by push_cast; ring]; push_cast; linarith

/-- Normalization: `cosEval (fejerCosSum s) 0 = 1` for every `s ≥ 1`. -/
theorem fejer_eval_zero {s : ℕ} (hs : 1 ≤ s) : cosEval (fejerCosSum s) 0 = 1 := by
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  rw [cosEval_fejerCosSum_formula hs]
  have hmul : (s : ℝ) ^ 2 * (1 / (s : ℝ) + ∑ j ∈ Finset.Ico 1 s,
      (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * 0)) = (s : ℝ) ^ 2 := by
    simp only [mul_zero, Real.cos_zero, mul_one, mul_add, Finset.mul_sum]
    have hid : ∀ j ∈ Finset.Ico 1 s,
        (s : ℝ) ^ 2 * ((2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ))) = 2 * ((s : ℝ) - (j : ℝ)) :=
      fun j _ => by field_simp [hspos.ne']
    rw [Finset.sum_congr rfl hid, ← Finset.mul_sum, show (s : ℝ) ^ 2 * (1 / (s : ℝ)) = s by
      field_simp [hspos.ne']]
    exact fejer_eval_zero_aux s
  exact mul_left_cancel₀ (pow_ne_zero 2 hspos.ne') (hmul.trans (mul_one _).symm)

private theorem dirichlet_sum_identity {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    Real.sin (u / 2) * (1 + 2 * ∑ j ∈ Finset.Ico 1 m, Real.cos ((j : ℝ) * u)) =
      Real.sin (((2 * (m : ℝ) - 1) / 2) * u) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction k with
  | zero => simp; ring_nf
  | succ k ih =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have htrig : 2 * Real.sin (u / 2) * Real.cos (((1 + k : ℕ) : ℝ) * u) =
          Real.sin (((2 * ((1 + (k + 1) : ℕ) : ℝ) - 1) / 2) * u) -
            Real.sin (((2 * ((1 + k : ℕ) : ℝ) - 1) / 2) * u) := by
        rw [show (((2 * ((1 + (k + 1) : ℕ) : ℝ) - 1) / 2) * u) = ((1 + k : ℕ) : ℝ) * u + u / 2 by
            push_cast; ring,
          show (((2 * ((1 + k : ℕ) : ℝ) - 1) / 2) * u) = ((1 + k : ℕ) : ℝ) * u - u / 2 by
            push_cast; ring, Real.sin_add, Real.sin_sub]; ring
      have hlhs : Real.sin (u / 2) * (1 + 2 * ((∑ j ∈ Finset.Ico 1 (1 + k), Real.cos ((j : ℝ) * u)) +
            Real.cos (((1 + k : ℕ) : ℝ) * u))) =
          Real.sin (u / 2) * (1 + 2 * ∑ j ∈ Finset.Ico 1 (1 + k), Real.cos ((j : ℝ) * u)) +
            2 * Real.sin (u / 2) * Real.cos (((1 + k : ℕ) : ℝ) * u) := by ring
      rw [hlhs, ih, htrig]; ring

private theorem fejer_scaled_identity (s : ℕ) (u : ℝ) :
    2 * Real.sin (u / 2) ^ 2 * ((s : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 s,
      ((s : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * u)) = 1 - Real.cos ((s : ℝ) * u) := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hdiff : ((s + 1 : ℕ) : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 (s + 1),
          (((s + 1 : ℕ) : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * u) =
          ((s : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 s, ((s : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * u)) +
            (1 + 2 * ∑ j ∈ Finset.Ico 1 (s + 1), Real.cos ((j : ℝ) * u)) := by
        rcases eq_or_ne s 0 with rfl | hs0
        · simp
        · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
          rw [Finset.sum_Ico_succ_top hs1, Finset.sum_Ico_succ_top hs1]
          have hsub : ∑ j ∈ Finset.Ico 1 s, (((s + 1 : ℕ) : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * u) =
              (∑ j ∈ Finset.Ico 1 s, ((s : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * u)) +
                ∑ j ∈ Finset.Ico 1 s, Real.cos ((j : ℝ) * u) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
          rw [hsub, show (((s + 1 : ℕ) : ℝ) - (s : ℝ)) * Real.cos ((s : ℝ) * u) =
            Real.cos ((s : ℝ) * u) by push_cast; ring]; push_cast; ring
      have hdir := dirichlet_sum_identity (Nat.succ_pos s) u; rw [Nat.succ_eq_add_one] at hdir
      have hcos_diff : 2 * Real.sin (u / 2) * Real.sin (((2 * ((s + 1 : ℕ) : ℝ) - 1) / 2) * u) =
          Real.cos ((s : ℝ) * u) - Real.cos (((s + 1 : ℕ) : ℝ) * u) := by
        rw [show (s : ℝ) * u = ((s : ℝ) + 1 / 2) * u - u / 2 by ring,
          show ((s + 1 : ℕ) : ℝ) * u = ((s : ℝ) + 1 / 2) * u + u / 2 by push_cast; ring,
          show ((2 * ((s + 1 : ℕ) : ℝ) - 1) / 2) * u = ((s : ℝ) + 1 / 2) * u by push_cast; ring,
          Real.cos_sub, Real.cos_add]; ring
      have h2dir : 2 * Real.sin (u / 2) ^ 2 * (1 + 2 * ∑ j ∈ Finset.Ico 1 (s + 1), Real.cos ((j : ℝ) * u)) =
          Real.cos ((s : ℝ) * u) - Real.cos (((s + 1 : ℕ) : ℝ) * u) := by
        calc 2 * Real.sin (u / 2) ^ 2 * (1 + 2 * ∑ j ∈ Finset.Ico 1 (s + 1), Real.cos ((j : ℝ) * u))
            = 2 * Real.sin (u / 2) * (Real.sin (u / 2) *
                (1 + 2 * ∑ j ∈ Finset.Ico 1 (s + 1), Real.cos ((j : ℝ) * u))) := by ring
          _ = 2 * Real.sin (u / 2) * Real.sin (((2 * ((s + 1 : ℕ) : ℝ) - 1) / 2) * u) := by rw [hdir]
          _ = _ := hcos_diff
      rw [hdiff, mul_add, ih, h2dir]; ring

/-- Closed-form Fejér kernel identity:
`sin (u / 2) ^ 2 * cosEval (fejerCosSum s) u = (sin (s * u / 2) / s) ^ 2`. -/
theorem fejer_kernel_identity {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    Real.sin (u / 2) ^ 2 * cosEval (fejerCosSum s) u = (Real.sin ((s : ℝ) * u / 2) / (s : ℝ)) ^ 2 := by
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  rw [cosEval_fejerCosSum_formula hs]
  have hid_sum : 1 / (s : ℝ) + ∑ j ∈ Finset.Ico 1 s,
      (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * u) =
      ((s : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 s, ((s : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * u)) / (s : ℝ) ^ 2 := by
    have ht : ∀ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * u) =
        (2 * (((s : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * u))) * ((s : ℝ) ^ 2)⁻¹ := fun j _ => by
      field_simp [hspos.ne']
    rw [Finset.sum_congr rfl ht, ← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv, add_div,
      show (s : ℝ) / (s : ℝ) ^ 2 = 1 / (s : ℝ) by field_simp [hspos.ne']]
  rw [hid_sum]
  have hsc := fejer_scaled_identity s u
  have hhalf : 1 - Real.cos ((s : ℝ) * u) = 2 * Real.sin ((s : ℝ) * u / 2) ^ 2 := by
    have hsq := Real.sin_sq_eq_half_sub ((s : ℝ) * u / 2)
    rw [show 2 * ((s : ℝ) * u / 2) = (s : ℝ) * u by ring] at hsq; linarith
  rw [hhalf] at hsc
  rw [mul_div_assoc', show Real.sin (u / 2) ^ 2 * ((s : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 s,
    ((s : ℝ) - (j : ℝ)) * Real.cos ((j : ℝ) * u)) = Real.sin ((s : ℝ) * u / 2) ^ 2 by linarith, div_pow]

/-- Nonnegativity of the Fejér kernel (`0 ≤ cosEval (fejerCosSum s) u` for all `u : ℝ`). -/
theorem fejer_nonneg {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : 0 ≤ cosEval (fejerCosSum s) u := by
  by_cases hsin : Real.sin (u / 2) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hu : u = (k : ℝ) * (2 * Real.pi) := by linarith
    have hcos_one : ∀ j : ℕ, Real.cos ((j : ℝ) * u) = 1 := fun j => by
      rw [hu, show (j : ℝ) * ((k : ℝ) * (2 * Real.pi)) = 0 + (((j : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    rw [cosEval_fejerCosSum_formula hs]
    have h0 := fejer_eval_zero hs; rw [cosEval_fejerCosSum_formula hs] at h0
    have heq : ∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * u) =
        ∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * 0) :=
      Finset.sum_congr rfl fun j _ => by rw [hcos_one j, mul_zero, Real.cos_zero]
    linarith
  · have hid := fejer_kernel_identity hs u; have hsq : 0 < Real.sin (u / 2) ^ 2 := sq_pos_iff.mpr hsin
    have hval : cosEval (fejerCosSum s) u =
        (Real.sin ((s : ℝ) * u / 2) / (s : ℝ)) ^ 2 / Real.sin (u / 2) ^ 2 := by
      rw [eq_div_iff hsq.ne', mul_comm]; exact hid
    rw [hval]; positivity

/-- Uniform upper bound: `cosEval (fejerCosSum s) u ≤ 1` for all `u : ℝ`. -/
theorem fejer_le_one {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : cosEval (fejerCosSum s) u ≤ 1 := by
  rw [cosEval_fejerCosSum_formula hs]; have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hle : ∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * u) ≤
      ∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * 1 :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (Real.cos_le_one _)
      (by have hj_lt : (j : ℝ) < s := by exact_mod_cast (Finset.mem_Ico.mp hj).2
          have := (div_le_one hspos).mpr hj_lt.le; positivity)
  have h0 := fejer_eval_zero hs; rw [cosEval_fejerCosSum_formula hs] at h0
  simp only [mul_zero, Real.cos_zero] at h0; linarith

/-- Decay bound for the Fejér kernel: whenever `sin (u / 2) ≠ 0`,
`cosEval (fejerCosSum s) u ≤ 1 / ((s : ℝ) * sin (u / 2)) ^ 2`. -/
theorem fejer_decay {s : ℕ} (hs : 1 ≤ s) {u : ℝ} (hsin : Real.sin (u / 2) ≠ 0) :
    cosEval (fejerCosSum s) u ≤ 1 / ((s : ℝ) * Real.sin (u / 2)) ^ 2 := by
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  rw [le_div_iff₀ (by positivity)]
  calc cosEval (fejerCosSum s) u * ((s : ℝ) * Real.sin (u / 2)) ^ 2
      = (s : ℝ) ^ 2 * (Real.sin (u / 2) ^ 2 * cosEval (fejerCosSum s) u) := by ring
    _ = (s : ℝ) ^ 2 * (Real.sin ((s : ℝ) * u / 2) / (s : ℝ)) ^ 2 := by rw [fejer_kernel_identity hs u]
    _ = Real.sin ((s : ℝ) * u / 2) ^ 2 := by field_simp [hspos.ne']
    _ ≤ 1 := Real.sin_sq_le_one _

/-- Local quadratic flatness: `1 - cosEval (fejerCosSum s) u ≤ s ^ 2 * u ^ 2` for all `u : ℝ`. -/
theorem fejer_one_sub_le {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    1 - cosEval (fejerCosSum s) u ≤ (s : ℝ) ^ 2 * u ^ 2 := by
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hf0 := fejer_eval_zero hs; rw [cosEval_fejerCosSum_formula hs] at hf0 ⊢
  simp only [mul_zero, Real.cos_zero, mul_one] at hf0
  have hid : 1 - (1 / (s : ℝ) + ∑ j ∈ Finset.Ico 1 s,
      (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * u)) =
      ∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * (1 - Real.cos ((j : ℝ) * u)) := by
    have hsum : ∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * (1 - Real.cos ((j : ℝ) * u)) =
        (∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ))) -
          ∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * Real.cos ((j : ℝ) * u) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  rw [hid]
  have hterm : ∀ j ∈ Finset.Ico 1 s,
      (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * (1 - Real.cos ((j : ℝ) * u)) ≤
        ((2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ))) * ((s : ℝ) ^ 2 * u ^ 2) := fun j hj => by
    have hj_lt : (j : ℝ) < s := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hcoeff : 0 ≤ (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) := by
      have := (div_le_one hspos).mpr hj_lt.le; positivity
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (j : ℝ) * u)
    have hju : ((j : ℝ) * u) ^ 2 ≤ (s : ℝ) ^ 2 * u ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith [hj_lt]) (sq_nonneg u)
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ ((j : ℝ) * u) ^ 2 by positivity]) hcoeff
  calc ∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ)) * (1 - Real.cos ((j : ℝ) * u))
      ≤ ∑ j ∈ Finset.Ico 1 s, ((2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ))) * ((s : ℝ) ^ 2 * u ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.Ico 1 s, (2 / (s : ℝ)) * (1 - (j : ℝ) / (s : ℝ))) * ((s : ℝ) ^ 2 * u ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ((s : ℝ) ^ 2 * u ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 1 / (s : ℝ) by positivity]) (by positivity)
    _ = (s : ℝ) ^ 2 * u ^ 2 := one_mul _

private theorem cos_sub_cos_sq_chord {θ θ₀ : ℝ} (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hθ0_pos : 0 < θ₀) (hθ0_hi : θ₀ ≤ Real.pi / 2) :
    (2 / Real.pi ^ 2) * Real.sin θ₀ * |θ - θ₀| ≤ |Real.cos θ - Real.cos θ₀| := by
  have hid : Real.cos θ - Real.cos θ₀ = -2 * Real.sin ((θ + θ₀) / 2) * Real.sin ((θ - θ₀) / 2) := by
    conv_lhs => rw [show θ = (θ + θ₀) / 2 + (θ - θ₀) / 2 by ring,
      show θ₀ = (θ + θ₀) / 2 - (θ - θ₀) / 2 by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [hid, abs_mul, abs_mul, show |-2| = (2 : ℝ) by norm_num]
  have hsum_bnd : θ₀ / Real.pi ≤ |Real.sin ((θ + θ₀) / 2)| := by
    by_cases hle : (θ + θ₀) / 2 ≤ Real.pi / 2
    · have h1 := Real.mul_le_sin (by linarith) hle
      have h2 : θ₀ / Real.pi ≤ (2 / Real.pi) * ((θ + θ₀) / 2) := by
        rw [show (2 / Real.pi) * ((θ + θ₀) / 2) = (θ + θ₀) / Real.pi by ring]; gcongr; linarith
      exact (h2.trans h1).trans (le_abs_self _)
    · have hgt : Real.pi / 2 < (θ + θ₀) / 2 := lt_of_not_ge hle
      have h1 := Real.mul_le_sin (by linarith [Real.pi_pos] : 0 ≤ Real.pi - (θ + θ₀) / 2) (by linarith)
      rw [Real.sin_pi_sub] at h1
      have h2 : θ₀ / Real.pi ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_pos]
      have h3 : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (Real.pi - (θ + θ₀) / 2) :=
        (by field_simp [Real.pi_pos.ne']; norm_num : (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi / 4)).trans_le
          (by gcongr; linarith)
      exact (h2.trans (h3.trans h1)).trans (le_abs_self _)
  have hsin_sum_ge : Real.sin θ₀ / Real.pi ≤ |Real.sin ((θ + θ₀) / 2)| :=
    (div_le_div_of_nonneg_right (Real.sin_le hθ0_pos.le) Real.pi_pos.le).trans hsum_bnd
  have hdiff_half : |(θ - θ₀) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num), abs_le]; constructor <;> linarith
  have hdiff_bnd : |θ - θ₀| / Real.pi ≤ |Real.sin ((θ - θ₀) / 2)| := by
    have h1 := Real.mul_abs_le_abs_sin hdiff_half
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show (2 / Real.pi) * (|θ - θ₀| / 2) = |θ - θ₀| / Real.pi by ring] at h1
  calc (2 / Real.pi ^ 2) * Real.sin θ₀ * |θ - θ₀| = 2 * (Real.sin θ₀ / Real.pi) * (|θ - θ₀| / Real.pi) := by ring
    _ ≤ 2 * |Real.sin ((θ + θ₀) / 2)| * |Real.sin ((θ - θ₀) / 2)| := by gcongr

private theorem boundary_angle_sep {n m : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m) (hmn : m ≤ n)
    {ξ₀ x : ℝ} (hξ0 : 0 ≤ ξ₀) (hξ1 : ξ₀ < 1) (hξm : (m : ℝ) / (n : ℝ) ≤ 1 - ξ₀ ^ 2)
    (_hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxb : 1 - x ^ 2 ≤ (m : ℝ) / (16 * (n : ℝ))) :
    (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ |Real.arccos x - Real.arccos ξ₀| := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_le1 : Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ 1 :=
    (Real.sqrt_le_sqrt ((div_le_one hnpos).mpr (by exact_mod_cast hmn))).trans_eq Real.sqrt_one
  have hsin0 : Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ Real.arccos ξ₀ :=
    (Real.sqrt_le_sqrt hξm).trans (by rw [← Real.sin_arccos]; exact Real.sin_le (Real.arccos_pos.mpr hξ1).le)
  have hθ0_hi : Real.arccos ξ₀ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hξ0
  have hsq_bnd : 1 - x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) := by
    linarith [show (1 / 4 : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) = (m : ℝ) / (16 * (n : ℝ)) by ring]
  have hsqrt_bnd : Real.sqrt (1 - x ^ 2) ≤ (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
    (Real.sqrt_le_sqrt hsq_bnd).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)])
  have hpi8 : (Real.pi / 2) * (1 / 4 : ℝ) ≤ 1 / 2 := by linarith [Real.pi_lt_four]
  by_cases hx0 : 0 ≤ x
  · have hmul := Real.mul_le_sin (Real.arccos_nonneg x) (Real.arccos_le_pi_div_two.mpr hx0)
    rw [Real.sin_arccos] at hmul
    have hθ_le : Real.arccos x ≤ (Real.pi / 2) * Real.sqrt (1 - x ^ 2) :=
      (by field_simp [Real.pi_pos.ne'] : Real.arccos x = (Real.pi / 2) * ((2 / Real.pi) * Real.arccos x)).trans_le
        (by gcongr)
    have hθ_lt : Real.arccos x ≤ (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
      (hθ_le.trans (mul_le_mul_of_nonneg_left hsqrt_bnd (by positivity))).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpi8 (Real.sqrt_nonneg _))
    exact (by linarith : (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ Real.arccos ξ₀ - Real.arccos x).trans
      (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  · have hx_neg : x ≤ 0 := (not_le.mp hx0).le
    have hpi2_le : Real.pi / 2 ≤ Real.arccos x :=
      not_lt.mp fun hlt => by have := Real.arccos_lt_pi_div_two.mp hlt; linarith
    have hmul := Real.mul_le_sin (by linarith [Real.arccos_le_pi x] : 0 ≤ Real.pi - Real.arccos x) (by linarith)
    rw [Real.sin_pi_sub, Real.sin_arccos] at hmul
    have hpi_sub : Real.pi - Real.arccos x ≤ (Real.pi / 2) * Real.sqrt (1 - x ^ 2) :=
      (by field_simp [Real.pi_pos.ne'] : Real.pi - Real.arccos x =
        (Real.pi / 2) * ((2 / Real.pi) * (Real.pi - Real.arccos x))).trans_le (by gcongr)
    have hsub_le : Real.pi - Real.arccos x ≤ 1 / 2 :=
      (hpi_sub.trans (mul_le_mul_of_nonneg_left hsqrt_bnd (by positivity))).trans
        (by nlinarith [Real.sqrt_nonneg ((m : ℝ) / (n : ℝ))])
    have h2 : (1 / 2 : ℝ) ≤ Real.pi / 2 - 1 / 2 := by linarith [Real.two_le_pi]
    exact (by linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 / 2) hsqrt_le1] :
      (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ Real.arccos x - Real.arccos ξ₀).trans (le_abs_self _)

private theorem bernoulli_four_pow (q : ℕ) : (1 : ℝ) + 3 * (q : ℝ) ≤ (4 : ℝ) ^ q := by
  induction q with | zero => simp | succ q ih => rw [pow_succ']; push_cast; linarith

private theorem bernoulli_one_sub {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (q : ℕ) :
    1 - (q : ℝ) * u ≤ (1 - u) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [pow_succ]
      have : 1 - ((q + 1 : ℕ) : ℝ) * u = (1 - (q : ℝ) * u) * (1 - u) - (q : ℝ) * u ^ 2 := by push_cast; ring
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - u), show 0 ≤ (q : ℝ) * u ^ 2 by positivity]

private theorem fejer_amp_decay_quarter {s : ℕ} {m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hs_ge : 16 * Real.sqrt ((n : ℝ) / (m : ℝ)) ≤ (s : ℝ))
    {u : ℝ} (hu_abs : (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ |u|) (hu_pi : |u| ≤ 3 * Real.pi / 2) :
    cosEval (fejerCosSum s) u ≤ 1 / 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hs1 : 1 ≤ s := by
    have hrt : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (m : ℝ)) :=
      Real.one_le_sqrt.mpr ((one_le_div hmpos).mpr (by exact_mod_cast hmn))
    exact_mod_cast (by linarith : (1 : ℝ) ≤ s)
  have hsin_lower : (1 / 8 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ |Real.sin (u / 2)| := by
    by_cases hle : |u / 2| ≤ Real.pi / 2
    · have h1 := Real.mul_abs_le_abs_sin hle
      have h2 : (2 / Real.pi) * ((1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) ≤ (2 / Real.pi) * |u / 2| := by
        gcongr; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hpi4 : (1 / 8 : ℝ) ≤ (2 / Real.pi) * (1 / 4 : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [Real.pi_lt_four]
      calc (1 / 8 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))
          ≤ ((2 / Real.pi) * (1 / 4 : ℝ)) * Real.sqrt ((m : ℝ) / (n : ℝ)) := by gcongr
        _ = (2 / Real.pi) * ((1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) := by ring
        _ ≤ _ := h2.trans h1
    · have hgt : Real.pi / 2 < |u / 2| := lt_of_not_ge hle
      have hub : |u / 2| ≤ 3 * Real.pi / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hsin_eq : |Real.sin (u / 2)| = |Real.sin (Real.pi - |u / 2|)| := by
        rcases abs_cases (u / 2) with ⟨hp, _⟩ | ⟨hn, _⟩
        · rw [hp, Real.sin_pi_sub]
        · rw [hn, Real.sin_pi_sub, Real.sin_neg, abs_neg]
      have h1 := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - |u / 2|) (by linarith)
      have hsin_ge : (1 / 2 : ℝ) ≤ |Real.sin (u / 2)| := by
        rw [hsin_eq]
        have h12 : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (Real.pi - |u / 2|) :=
          (by field_simp [Real.pi_pos.ne']; norm_num : (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi / 4)).trans_le
            (by gcongr; linarith)
        exact h12.trans (h1.trans (le_abs_self _))
      have hmn1 : Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ 1 :=
        (Real.sqrt_le_sqrt ((div_le_one hnpos).mpr (by exact_mod_cast hmn))).trans_eq Real.sqrt_one
      linarith
  have hsin_ne : Real.sin (u / 2) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_lower)
  have hs_mul : (2 : ℝ) ≤ (s : ℝ) * |Real.sin (u / 2)| := by
    calc (2 : ℝ) = (16 * Real.sqrt ((n : ℝ) / (m : ℝ))) * ((1 / 8 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) := by
          rw [show (16 * Real.sqrt ((n : ℝ) / (m : ℝ))) * ((1 / 8 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) =
            2 * (Real.sqrt ((n : ℝ) / (m : ℝ)) * Real.sqrt ((m : ℝ) / (n : ℝ))) by ring,
            ← Real.sqrt_mul (by positivity), show ((n : ℝ) / (m : ℝ)) * ((m : ℝ) / (n : ℝ)) = 1 by
            field_simp [hnpos.ne', hmpos.ne'], Real.sqrt_one, mul_one]
      _ ≤ (s : ℝ) * |Real.sin (u / 2)| := mul_le_mul hs_ge hsin_lower (by positivity) (by positivity)
  have hsq : (4 : ℝ) ≤ ((s : ℝ) * Real.sin (u / 2)) ^ 2 := by
    have h4 := pow_le_pow_left₀ (by norm_num) hs_mul 2; rw [mul_pow, sq_abs] at h4; norm_num at h4
    linarith [show ((s : ℝ) * Real.sin (u / 2)) ^ 2 = (s : ℝ) ^ 2 * Real.sin (u / 2) ^ 2 by ring]
  exact (fejer_decay hs1 hsin_ne).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq)

/-- Paturi `K_0(ε)` auxiliary parameter depending only on `ε < 1/2`. -/
noncomputable def paturiK0 (ε : ℝ) : ℕ := Nat.ceil (40 / (1 - 2 * ε)) + 10

/-- Paturi `M_0(ε)` margin threshold depending only on `ε < 1/2`. -/
noncomputable def paturiM0 (ε : ℝ) : ℕ :=
  8 * (18 * paturiK0 ε) ^ 2 + Nat.ceil (2000000 * ((paturiK0 ε : ℝ) + 24) / (1 - 2 * ε)) + 200

/-- Explicit constant `c(ε) > 0` in Paturi's `Ω(√(n · m(f)))` lower bound. -/
noncomputable def paturiLowerConst (ε : ℝ) : ℝ := 1 / (2 * (paturiM0 ε : ℝ))

private theorem paturiK0_ge10 (ε : ℝ) : 10 ≤ paturiK0 ε := by unfold paturiK0; omega

private theorem paturiK0_ceil_le {ε : ℝ} (_hε_lt : ε < 1 / 2) : 40 / (1 - 2 * ε) ≤ (paturiK0 ε : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast (by unfold paturiK0; omega : Nat.ceil (40 / (1 - 2 * ε)) ≤ paturiK0 ε))

private theorem paturiM0_ge200 (ε : ℝ) : 200 ≤ paturiM0 ε := by unfold paturiM0; omega

private theorem paturiM0_pos (ε : ℝ) : 0 < (paturiM0 ε : ℝ) := by
  exact_mod_cast (by have := paturiM0_ge200 ε; omega : 0 < paturiM0 ε)

private theorem paturiM0_sq_le (ε : ℝ) : 8 * (18 * paturiK0 ε) ^ 2 ≤ paturiM0 ε := by unfold paturiM0; omega

private theorem paturiM0_ceil_le (ε : ℝ) :
    Nat.ceil (2000000 * ((paturiK0 ε : ℝ) + 24) / (1 - 2 * ε)) ≤ paturiM0 ε := by unfold paturiM0; omega

private theorem sqrt_n_mul_mn {n m : ℕ} (hn : (0 : ℝ) ≤ n) (hne : (n : ℝ) ≠ 0) :
    (n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) = Real.sqrt ((n : ℝ) * (m : ℝ)) := by
  have hid : (n : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ)) = (n : ℝ) * (m : ℝ) := by field_simp [hne]
  conv_lhs => arg 1; rw [← Real.sqrt_sq hn]
  rw [← Real.sqrt_mul (sq_nonneg _), hid]

private theorem four_pow_le_delta_div16 {ε : ℝ} {q : ℕ} (hε_lt : ε < 1 / 2) (hq : paturiK0 ε ≤ q) :
    (1 / 4 : ℝ) ^ q ≤ (1 - 2 * ε) / 16 := by
  have hΔ_pos : 0 < 1 - 2 * ε := by linarith
  have hΔK : 40 ≤ (1 - 2 * ε) * (paturiK0 ε : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hΔ_pos).mp (paturiK0_ceil_le hε_lt)
  have hq_r : (paturiK0 ε : ℝ) ≤ q := by exact_mod_cast hq
  have h3q : 3 * (paturiK0 ε : ℝ) ≤ (4 : ℝ) ^ q := by linarith [bernoulli_four_pow q]
  have h4_ge : 16 ≤ (1 - 2 * ε) * (4 : ℝ) ^ q := by nlinarith only [hΔ_pos, hΔK, h3q]
  rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- Positivity of `paturiLowerConst ε`. -/
theorem paturiLowerConst_pos (ε : ℝ) : 0 < paturiLowerConst ε := by
  unfold paturiLowerConst; have := paturiM0_pos ε; positivity

private theorem paturiLowerConst_le_bounds {ε : ℝ} (_hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 2) :
    let Δ := 1 - 2 * ε
    paturiLowerConst ε ≤ Δ / 2000 ∧ paturiLowerConst ε ≤ 1 / Real.sqrt (2 * (paturiM0 ε : ℝ)) := by
  intro Δ; have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hM0_pos : 0 < (paturiM0 ε : ℝ) := paturiM0_pos ε
  have hK : (10 : ℝ) ≤ (paturiK0 ε : ℝ) := by exact_mod_cast paturiK0_ge10 ε
  have hM0_ge : 2000000 * 34 / Δ ≤ (paturiM0 ε : ℝ) := by
    have hceil : 2000000 * ((paturiK0 ε : ℝ) + 24) / Δ ≤
        (Nat.ceil (2000000 * ((paturiK0 ε : ℝ) + 24) / (1 - 2 * ε)) : ℝ) := Nat.le_ceil _
    have hM : (Nat.ceil (2000000 * ((paturiK0 ε : ℝ) + 24) / (1 - 2 * ε)) : ℝ) ≤ (paturiM0 ε : ℝ) := by
      exact_mod_cast paturiM0_ceil_le ε
    exact ((by gcongr; linarith : 2000000 * 34 / Δ ≤ 2000000 * ((paturiK0 ε : ℝ) + 24) / Δ)).trans (hceil.trans hM)
  refine ⟨?_, ?_⟩
  · unfold paturiLowerConst; rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 2000000 * 34 ≤ (paturiM0 ε : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp hM0_ge; linarith
  · unfold paturiLowerConst
    have hM0_200 : (1 : ℝ) ≤ 2 * (paturiM0 ε : ℝ) := by
      exact_mod_cast (by have := paturiM0_ge200 ε; omega : 1 ≤ 2 * paturiM0 ε)
    have hsqrt_le : Real.sqrt (2 * (paturiM0 ε : ℝ)) ≤ 2 * (paturiM0 ε : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hsqrt_le

private theorem grid_affine_shift {g : ℕ → Bool} {n k d : ℕ} (hn : 1 ≤ n) (hk : k < n)
    (hjump : HasJump g n k) {ε : ℝ} (_hε_lt : ε < 1 / 2)
    {q : Polynomial ℝ} (hq : q.natDegree ≤ d) (happ : UnivariateApproxPoly q g n ε) :
    let m := jumpMargin n k; let Δ := 1 - 2 * ε
    ∃ (Q₀ : Polynomial ℝ) (k₀ : ℕ) (ξ₀ : ℝ),
      Q₀.natDegree ≤ d ∧ k₀ < n ∧ (∀ j ≤ n, |Q₀.eval (gridPt n j)| ≤ 2) ∧
      Δ * 2 ≤ |Q₀.eval (gridPt n k₀) - Q₀.eval (gridPt n (k₀ + 1))| ∧
      ξ₀ ∈ Set.Ioo (gridPt n k₀) (gridPt n (k₀ + 1)) ∧ 0 ≤ ξ₀ ∧ ξ₀ < 1 ∧
      (n : ℝ) * Δ ≤ |Q₀.derivative.eval ξ₀| ∧ (2 ≤ m → (m : ℝ) / (n : ℝ) ≤ 1 - ξ₀ ^ 2) := by
  intro m Δ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let Q : Polynomial ℝ := 2 * q.comp (Polynomial.C ((n : ℝ) / 2) * (Polynomial.X + 1)) - 1
  have hQ_deg : Q.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_C).trans_le ((Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_comp_le.trans ?_))
    have harg : (Polynomial.C ((n : ℝ) / 2) * (Polynomial.X + 1)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))
    exact (Nat.mul_le_mul_left _ harg).trans (by simpa using hq)
  have hQ_grid : ∀ j ≤ n, Q.eval (gridPt n j) = 2 * q.eval (j : ℝ) - 1 := fun j _ => by
    have hpt : ((n : ℝ) / 2) * (gridPt n j + 1) = (j : ℝ) := by unfold gridPt; field_simp [hnpos.ne']; ring
    simp [Q, hpt]
  have hQ_bnd : ∀ j ≤ n, |Q.eval (gridPt n j)| ≤ 2 := fun j hj => by
    rw [hQ_grid j hj]
    have h2 : |2 * (q.eval (j : ℝ) - if g j then 1 else 0)| ≤ 2 * ε := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [happ j hj]
    have hdif : |2 * q.eval (j : ℝ) - 1 - (if g j then (1 : ℝ) else -1)| ≤ 2 * ε := by
      cases hb : g j <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, sub_zero] at h2 ⊢ <;>
        convert h2 using 2 <;> ring
    have hsign : |(if g j then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    have htri := abs_add_le (2 * q.eval (j : ℝ) - 1 - if g j then (1 : ℝ) else -1)
      (if g j then (1 : ℝ) else -1)
    rw [sub_add_cancel] at htri; linarith
  have hjump_gap : Δ * 2 ≤ |Q.eval (gridPt n k) - Q.eval (gridPt n (k + 1))| := by
    rw [hQ_grid k hk.le, hQ_grid (k + 1) hk]
    have h1 := happ k hk.le; have h2 := happ (k + 1) hk
    have hq_gap : Δ ≤ |q.eval (k : ℝ) - q.eval ((k + 1 : ℕ) : ℝ)| := by
      cases hgk : g k <;> cases hgk1 : g (k + 1)
      · exact absurd (hgk.trans hgk1.symm) hjump.2
      · simp only [hgk, hgk1, Bool.false_eq_true, ↓reduceIte, sub_zero] at h1 h2; rw [abs_le] at h1 h2
        rw [abs_sub_comm]; exact le_trans (by dsimp [Δ]; linarith) (le_abs_self _)
      · simp only [hgk, hgk1, Bool.false_eq_true, ↓reduceIte, sub_zero] at h1 h2; rw [abs_le] at h1 h2
        exact le_trans (by dsimp [Δ]; linarith) (le_abs_self _)
      · exact absurd (hgk.trans hgk1.symm) hjump.2
    rw [show 2 * q.eval (k : ℝ) - 1 - (2 * q.eval ((k + 1 : ℕ) : ℝ) - 1) =
      2 * (q.eval (k : ℝ) - q.eval ((k + 1 : ℕ) : ℝ)) by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hlt_grid : gridPt n k < gridPt n (k + 1) := gridPt_strictMono hn (Nat.lt_succ_self k)
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun z => Q.eval z)
    (fun z => Q.derivative.eval z) hlt_grid (poly_continuous Q).continuousOn (fun z _ => Q.hasDerivAt z)
  have hgap_width : gridPt n (k + 1) - gridPt n k = 2 / (n : ℝ) := by
    unfold gridPt; push_cast; field_simp [hnpos.ne']; ring
  have hderiv_bnd : (n : ℝ) * Δ ≤ |Q.derivative.eval ξ| := by
    have hgp : 0 < gridPt n (k + 1) - gridPt n k := sub_pos.mpr hlt_grid
    rw [hξ_slope, abs_div, abs_of_pos hgp, hgap_width, le_div_iff₀ (by positivity), abs_sub_comm]
    calc (n : ℝ) * Δ * (2 / (n : ℝ)) = Δ * 2 := by field_simp [hnpos.ne']
      _ ≤ _ := hjump_gap
  have h1_sq_margin : 2 ≤ m → (m : ℝ) / (n : ℝ) ≤ 1 - ξ ^ 2 := fun hm2 => by
    have h1p : (m : ℝ) / (n : ℝ) ≤ 1 + ξ := by
      have hm2k : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by dsimp [m, jumpMargin] at hm2 ⊢; omega : m ≤ 2 * k)
      have : (m : ℝ) / (n : ℝ) ≤ 1 + gridPt n k := by
        rw [show 1 + gridPt n k = 2 * (k : ℝ) / (n : ℝ) by unfold gridPt; ring]
        exact div_le_div_of_nonneg_right hm2k hnpos.le
      linarith [hξ_mem.1]
    have h1m : (m : ℝ) / (n : ℝ) ≤ 1 - ξ := by
      have hgrid : 1 - gridPt n (k + 1) = 2 * ((n - k - 1 : ℕ) : ℝ) / (n : ℝ) := by
        unfold gridPt; rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub hk.le]
        push_cast; field_simp [hnpos.ne']; ring
      have hm2n : (m : ℝ) ≤ 2 * ((n - k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [m, jumpMargin] at hm2 ⊢; omega : m ≤ 2 * (n - k - 1))
      have : (m : ℝ) / (n : ℝ) ≤ 1 - gridPt n (k + 1) := by
        rw [hgrid]; exact div_le_div_of_nonneg_right hm2n hnpos.le
      linarith [hξ_mem.2]
    have hξ_icc : ξ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_trans (gridPt_mem_Icc hn hk.le).1 hξ_mem.1.le, le_trans hξ_mem.2.le (gridPt_mem_Icc hn hk).2⟩
    rw [show 1 - ξ ^ 2 = (1 + ξ) * (1 - ξ) by ring]
    by_cases hξ0 : 0 ≤ ξ <;> nlinarith [hξ_icc.1, hξ_icc.2]
  by_cases hξ0 : 0 ≤ ξ
  · exact ⟨Q, k, ξ, hQ_deg, hk, hQ_bnd, hjump_gap, hξ_mem, hξ0,
      lt_of_lt_of_le hξ_mem.2 (gridPt_mem_Icc hn hk).2, hderiv_bnd, h1_sq_margin⟩
  · let Q_flip : Polynomial ℝ := Q.comp (-Polynomial.X)
    have hQf_deg : Q_flip.natDegree ≤ d := (Polynomial.natDegree_comp_le).trans (by simpa using hQ_deg)
    have hQf_bnd : ∀ j ≤ n, |Q_flip.eval (gridPt n j)| ≤ 2 := fun j hj => by
      have hid : -gridPt n j = gridPt n (n - j) := by
        unfold gridPt; rw [Nat.cast_sub hj]; field_simp [hnpos.ne']; ring
      simp only [Q_flip, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hid]
      exact hQ_bnd (n - j) (Nat.sub_le n j)
    let k₀ := n - (k + 1)
    have hgrid1 : -gridPt n (k + 1) = gridPt n k₀ := by
      unfold gridPt; rw [Nat.cast_sub hk]; push_cast; field_simp [hnpos.ne']; ring
    have hgrid2 : -gridPt n k = gridPt n (k₀ + 1) := by
      have hkeq : k₀ + 1 = n - k := by dsimp [k₀]; omega
      unfold gridPt; rw [hkeq, Nat.cast_sub hk.le]; field_simp [hnpos.ne']; ring
    have hQf_gap : Δ * 2 ≤ |Q_flip.eval (gridPt n k₀) - Q_flip.eval (gridPt n (k₀ + 1))| := by
      simp only [Q_flip, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
        ← hgrid1, ← hgrid2, neg_neg]
      rwa [abs_sub_comm]
    have hQf_deriv : Q_flip.derivative.eval (-ξ) = -Q.derivative.eval ξ := by
      have hid : Q_flip.derivative = Q.derivative.comp (-Polynomial.X) * (-1) := by
        simp [Q_flip, Polynomial.derivative_comp]
      rw [hid, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg,
        Polynomial.eval_X, neg_neg, Polynomial.eval_neg, Polynomial.eval_one]; ring
    exact ⟨Q_flip, k₀, -ξ, hQf_deg, by omega, hQf_bnd, hQf_gap,
      ⟨by linarith [hξ_mem.2, hgrid1], by linarith [hξ_mem.1, hgrid2]⟩,
      by linarith [not_le.mp hξ0], by linarith [(gridPt_mem_Icc hn hk.le).1, hξ_mem.1],
      by rwa [hQf_deriv, abs_neg], fun hm2 => by simpa [sq] using h1_sq_margin hm2⟩

private theorem paturi_fejer_deg_le {d n m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (_hε_lt : ε < 1 / 2)
    (hd_gt : (n : ℝ) / 2 < (d : ℝ) ^ 2) (hm_gt : paturiM0 ε < m) (hm_le : m ≤ n) (hm1 : 1 ≤ m)
    (hd_small : (d : ℝ) < ((1 - 2 * ε) / 2000) * Real.sqrt ((n : ℝ) * (m : ℝ))) :
    let s := Nat.ceil (16 * Real.sqrt ((n : ℝ) / (m : ℝ))) + 1
    (24 * d ^ 2 / n + paturiK0 ε) * (s - 1) ≤ d := by
  intro s
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (hm1.trans hm_le)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 : ((s - 1 : ℕ) : ℝ) ≤ 17 * Real.sqrt ((n : ℝ) / (m : ℝ)) := by
    have h1_nm : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (m : ℝ)) :=
      Real.one_le_sqrt.mpr ((one_le_div hmpos).mpr (by exact_mod_cast hm_le))
    dsimp only [s]; rw [Nat.add_sub_cancel]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.sqrt ((n : ℝ) / (m : ℝ)) by positivity)]
  have hq_div : ((24 * d ^ 2 / n : ℕ) : ℝ) ≤ 24 * (d : ℝ) ^ 2 / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]; exact_mod_cast Nat.div_mul_le_self (24 * d ^ 2) n
  have hterm1 : ((24 * d ^ 2 / n : ℕ) : ℝ) * ((s - 1 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
    have hsqrt_id : Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.sqrt ((n : ℝ) / (m : ℝ)) = (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), show ((n : ℝ) * (m : ℝ)) * ((n : ℝ) / (m : ℝ)) =
        (n : ℝ) ^ 2 by field_simp [hmpos.ne'], Real.sqrt_sq hnpos.le]
    have hnm_pos : 0 < Real.sqrt ((n : ℝ) * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hdiv_eq : (d : ℝ) / (n : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ)) =
        (d : ℝ) / Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hnpos.ne' hnm_pos.ne']
      calc (d : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ)) * Real.sqrt ((n : ℝ) * (m : ℝ))
          = (d : ℝ) * (Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.sqrt ((n : ℝ) / (m : ℝ))) := by ring
        _ = (d : ℝ) * (n : ℝ) := by rw [hsqrt_id]
    have hd_ratio : (d : ℝ) / Real.sqrt ((n : ℝ) * (m : ℝ)) < 1 / 2000 := by
      rw [div_lt_iff₀ hnm_pos]
      exact hd_small.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc ((24 * d ^ 2 / n : ℕ) : ℝ) * ((s - 1 : ℕ) : ℝ)
        ≤ (24 * (d : ℝ) ^ 2 / (n : ℝ)) * (17 * Real.sqrt ((n : ℝ) / (m : ℝ))) :=
          mul_le_mul hq_div h1 (by positivity) (by positivity)
      _ = 408 * ((d : ℝ) / (n : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ))) * (d : ℝ) := by ring
      _ = 408 * ((d : ℝ) / Real.sqrt ((n : ℝ) * (m : ℝ))) * (d : ℝ) := by rw [hdiv_eq]
      _ ≤ 408 * (1 / 2000 : ℝ) * (d : ℝ) := by gcongr
      _ ≤ (d : ℝ) / 2 := by linarith
  have hterm2 : (paturiK0 ε : ℝ) * ((s - 1 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
    have hm_big : 8 * (18 * (paturiK0 ε : ℝ)) ^ 2 ≤ (m : ℝ) := by
      exact_mod_cast (paturiM0_sq_le ε).trans hm_gt.le
    have hsq_rt : ((paturiK0 ε : ℝ) * (17 * Real.sqrt ((n : ℝ) / (m : ℝ)))) ^ 2 ≤ (n : ℝ) / 8 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc, ← mul_div_assoc, div_le_iff₀ hmpos]
      have hK2 : 8 * (18 * (paturiK0 ε : ℝ)) ^ 2 * (n : ℝ) ≤ (m : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hm_big hnpos.le
      nlinarith [sq_nonneg (paturiK0 ε : ℝ)]
    have hrt_le : (paturiK0 ε : ℝ) * (17 * Real.sqrt ((n : ℝ) / (m : ℝ))) ≤ Real.sqrt ((n : ℝ) / 8) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_rt)
    have hd_half : Real.sqrt ((n : ℝ) / 8) < (d : ℝ) / 2 :=
      (Real.sqrt_lt_sqrt (by positivity) (by linarith : (n : ℝ) / 8 < ((d : ℝ) / 2) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
    exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hrt_le).trans hd_half.le
  exact_mod_cast (by rw [Nat.cast_mul, Nat.cast_add, add_mul]; linarith :
    (((24 * d ^ 2 / n + paturiK0 ε) * (s - 1) : ℕ) : ℝ) ≤ d)

private theorem paturi_fejer_R_sup_le8 {d n m s q : ℕ} {θ₀ ξ₀ : ℝ}
    (hn : 1 ≤ n) (hm : 64 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d) (hdn : 20 * d < n)
    (hs_ge : 16 * Real.sqrt ((n : ℝ) / (m : ℝ)) ≤ (s : ℝ)) (hs1 : 1 ≤ s)
    (hq_def : 24 * d ^ 2 / n + 10 ≤ q) (hd_small : (d : ℝ) < (1 / 2000 : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ)))
    (hξ0 : 0 ≤ ξ₀) (hξ1 : ξ₀ < 1) (hξm : (m : ℝ) / (n : ℝ) ≤ 1 - ξ₀ ^ 2) (hθ0_eq : θ₀ = Real.arccos ξ₀)
    {Q₀ W : Polynomial ℝ} (hQ_deg : Q₀.natDegree ≤ d) (hW_deg : W.natDegree ≤ d)
    (hQ_bnd : ∀ j ≤ n, |Q₀.eval (gridPt n j)| ≤ 2)
    (hW_eval : ∀ θ : ℝ, W.eval (Real.cos θ) =
      (cosEval (fejerCosSum s) (θ - θ₀)) ^ q + (cosEval (fejerCosSum s) (θ + θ₀)) ^ q)
    (hPhi_plus : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, cosEval (fejerCosSum s) (θ + θ₀) ≤ 1 / 4)
    (hW_unif : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ W.eval x ∧ W.eval x ≤ 2) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(Q₀ * W).eval x| ≤ 8 := by
  have hm1 : 1 ≤ m := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let R := Q₀ * W
  have hR_deg : R.natDegree ≤ 2 * d := (Polynomial.natDegree_mul_le).trans (by omega)
  have hR_grid : ∀ j ≤ n, |R.eval (gridPt n j)| ≤ 4 := fun j hj => by
    have hWj := hW_unif (gridPt n j) (gridPt_mem_Icc hn hj)
    rw [Polynomial.eval_mul, abs_mul, abs_of_nonneg hWj.1]
    exact (mul_le_mul (hQ_bnd j hj) hWj.2 hWj.1 (by norm_num)).trans_eq (by norm_num)
  obtain ⟨xstar, hxstar_mem, hxstar_max⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ (poly_continuous R).abs.continuousOn
  let M_R : ℝ := |R.eval xstar|
  have hMR_nn : 0 ≤ M_R := abs_nonneg _
  have hR_max : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |R.eval y| ≤ M_R := fun y hy => hxstar_max hy
  have hM_le8 : M_R ≤ 8 := by
    by_cases hbd : 1 - xstar ^ 2 ≤ (m : ℝ) / (16 * (n : ℝ))
    · let θ := Real.arccos xstar
      have hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hθ0_pos : 0 < θ₀ := hθ0_eq ▸ Real.arccos_pos.mpr hξ1
      have hθ0_hi : θ₀ ≤ Real.pi / 2 := hθ0_eq ▸ Real.arccos_le_pi_div_two.mpr hξ0
      have hsep := boundary_angle_sep hn hm1 hmn hξ0 hξ1 hξm hxstar_mem hbd
      rw [← hθ0_eq] at hsep
      have hm_dec : cosEval (fejerCosSum s) (θ - θ₀) ≤ 1 / 4 :=
        fejer_amp_decay_quarter hn hm1 hmn hs_ge hsep
          (abs_le.mpr ⟨by linarith [hθ.1, hθ0_hi, Real.pi_pos], by linarith [hθ.2, hθ0_pos, Real.pi_pos]⟩)
      have hW_sm : W.eval xstar ≤ 2 * (1 / 4 : ℝ) ^ q := by
        rw [← Real.cos_arccos hxstar_mem.1 hxstar_mem.2, hW_eval θ]
        linarith [pow_le_pow_left₀ (fejer_nonneg hs1 (θ - θ₀)) hm_dec q,
          pow_le_pow_left₀ (fejer_nonneg hs1 (θ + θ₀)) (hPhi_plus θ hθ) q]
      have hQ_cr := coppersmith_rivlin_discrete_sup_bound hd hdn hQ_deg hQ_bnd xstar hxstar_mem
      have h4q : (1 / 4 : ℝ) ^ q = ((2 : ℝ) ^ (2 * q))⁻¹ := by
        rw [one_div, inv_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have hexp : 48 * d ^ 2 / n + 10 ≤ 2 * q := by
        have hlt : 24 * d ^ 2 < n * (24 * d ^ 2 / n + 1) := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ (by omega)
        have hdiv : 48 * d ^ 2 / n < 2 * (24 * d ^ 2 / n) + 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
        omega
      have hWnn := (hW_unif xstar hxstar_mem).1
      have hprod : M_R ≤ 2 := by
        change |R.eval xstar| ≤ 2; rw [Polynomial.eval_mul, abs_mul, abs_of_nonneg hWnn]
        calc |Q₀.eval xstar| * W.eval xstar
            ≤ ((2 : ℝ) ^ (48 * d ^ 2 / n + 8) * 2) * (2 * (1 / 4 : ℝ) ^ q) :=
              mul_le_mul hQ_cr hW_sm hWnn (by positivity)
          _ = (2 : ℝ) ^ (48 * d ^ 2 / n + 10) * ((2 : ℝ) ^ (2 * q))⁻¹ := by
              rw [h4q, show 48 * d ^ 2 / n + 10 = (48 * d ^ 2 / n + 8) + 2 by omega, pow_add]; ring
          _ ≤ (2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (2 * q))⁻¹ := by gcongr; norm_num
          _ = 1 := mul_inv_cancel₀ (by positivity)
          _ ≤ 2 := by norm_num
      linarith
    · have hint : (m : ℝ) / (16 * (n : ℝ)) < 1 - xstar ^ 2 := not_le.mp hbd
      obtain ⟨j, hj_le, hdist⟩ := exists_nearest_gridPt hn hxstar_mem
      have hgap_pos : 0 < (m : ℝ) / (32 * (n : ℝ)) := by positivity
      have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) / (32 * (n : ℝ))) := Real.sqrt_pos.mpr hgap_pos
      have hlip := poly_sub_gridPt_le hn hxstar_mem hj_le
        (D := 2 * (d : ℝ) * M_R / Real.sqrt ((m : ℝ) / (32 * (n : ℝ)))) (by positivity) (fun z _ hmin hmax => by
        have hx_lo : xstar - 1 / (n : ℝ) ≤ gridPt n j := by linarith [(abs_le.mp hdist).2]
        have hx_hi : gridPt n j ≤ xstar + 1 / (n : ℝ) := by linarith [(abs_le.mp hdist).1]
        have hz_dist : |z - xstar| ≤ 1 / (n : ℝ) := by
          have hz_lo : xstar - 1 / (n : ℝ) ≤ z :=
            (le_min (by linarith [show (0 : ℝ) < 1 / n by positivity]) hx_lo).trans hmin.le
          have hz_hi : z ≤ xstar + 1 / (n : ℝ) :=
            hmax.le.trans (max_le (by linarith [show (0 : ℝ) < 1 / n by positivity]) hx_hi)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hz_icc : z ∈ Set.Icc (-1 : ℝ) 1 := by
          have hj_mem := gridPt_mem_Icc hn hj_le
          rcases le_total xstar (gridPt n j) with hle | hle
          · rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
            exact ⟨le_trans hxstar_mem.1 hmin.le, le_trans hmax.le hj_mem.2⟩
          · rw [min_eq_right hle] at hmin; rw [max_eq_left hle] at hmax
            exact ⟨le_trans hj_mem.1 hmin.le, le_trans hmax.le hxstar_mem.2⟩
        have hzx2 : |z + xstar| ≤ 2 :=
          abs_le.mpr ⟨by linarith [hz_icc.1, hxstar_mem.1], by linarith [hz_icc.2, hxstar_mem.2]⟩
        have hz_sq : |z ^ 2 - xstar ^ 2| ≤ 2 / (n : ℝ) := by
          calc |z ^ 2 - xstar ^ 2| = |z - xstar| * |z + xstar| := by rw [← abs_mul]; ring_nf
            _ ≤ (1 / (n : ℝ)) * 2 := mul_le_mul hz_dist hzx2 (abs_nonneg _) (by positivity)
            _ = 2 / (n : ℝ) := by ring
        have hm64 : (2 / (n : ℝ)) ≤ (m : ℝ) / (32 * (n : ℝ)) := by
          have : (64 : ℝ) ≤ m := by exact_mod_cast hm
          rw [div_le_div_iff₀ hnpos (by positivity)]; nlinarith
        have hhalf : (m : ℝ) / (16 * (n : ℝ)) = 2 * ((m : ℝ) / (32 * (n : ℝ))) := by ring
        have h1z : (m : ℝ) / (32 * (n : ℝ)) < 1 - z ^ 2 := by linarith [(abs_le.mp hz_sq).2]
        have hz_oo : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
        calc |R.derivative.eval z| ≤ ((2 * d : ℕ) : ℝ) * M_R / Real.sqrt (1 - z ^ 2) :=
              bernstein_deriv_bound hR_deg hR_max hz_oo
          _ = 2 * (d : ℝ) * M_R / Real.sqrt (1 - z ^ 2) := by push_cast; rfl
          _ ≤ 2 * (d : ℝ) * M_R / Real.sqrt ((m : ℝ) / (32 * (n : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) hsqrt_pos (Real.sqrt_le_sqrt h1z.le))
      have hden_eq : (n : ℝ) * Real.sqrt ((m : ℝ) / (32 * (n : ℝ))) =
          Real.sqrt ((n : ℝ) * (m : ℝ)) / Real.sqrt 32 := by
        have hid : (n : ℝ) ^ 2 * ((m : ℝ) / (32 * (n : ℝ))) = (n : ℝ) * (m : ℝ) / 32 := by
          field_simp [hnpos.ne']
        conv_lhs => arg 1; rw [← Real.sqrt_sq hnpos.le]
        rw [← Real.sqrt_mul (sq_nonneg _), hid, Real.sqrt_div (by positivity)]
      have hcoeff : (2 * (d : ℝ)) / ((n : ℝ) * Real.sqrt ((m : ℝ) / (32 * (n : ℝ)))) ≤ 1 / 2 := by
        rw [hden_eq, div_div_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hs32 : Real.sqrt 32 ≤ 6 := (Real.sqrt_le_sqrt (by norm_num : (32 : ℝ) ≤ 6 ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num))
        have hlt2 : 2 * (d : ℝ) ≤ (1 / 1000 : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ)) := by linarith
        nlinarith [Real.sqrt_nonneg ((n : ℝ) * (m : ℝ))]
      have hdiff : |R.eval xstar - R.eval (gridPt n j)| ≤ M_R / 2 := by
        calc |R.eval xstar - R.eval (gridPt n j)|
            ≤ (2 * (d : ℝ) * M_R / Real.sqrt ((m : ℝ) / (32 * (n : ℝ)))) * |xstar - gridPt n j| := hlip
          _ ≤ (2 * (d : ℝ) * M_R / Real.sqrt ((m : ℝ) / (32 * (n : ℝ)))) * (1 / (n : ℝ)) := by gcongr
          _ = ((2 * (d : ℝ)) / ((n : ℝ) * Real.sqrt ((m : ℝ) / (32 * (n : ℝ))))) * M_R := by ring
          _ ≤ (1 / 2) * M_R := by gcongr
          _ = M_R / 2 := by ring
      have htri : M_R ≤ |R.eval (gridPt n j)| + |R.eval xstar - R.eval (gridPt n j)| := by
        have h1 := abs_add_le (R.eval (gridPt n j)) (R.eval xstar - R.eval (gridPt n j))
        simpa [add_sub_cancel] using h1
      linarith [hR_grid j hj_le]
  exact fun x hx => (hR_max x hx).trans hM_le8

private theorem paturi_fejer_close_bnd {d n m s q : ℕ} {ε θ₀ ξ₀ x : ℝ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hm_gt : paturiM0 ε < m) (hd_lt_rt : (d : ℝ) < Real.sqrt ((n : ℝ) * (m : ℝ)))
    (hs1 : 1 ≤ s) (hs_le : (s : ℝ) ≤ 18 * Real.sqrt ((n : ℝ) / (m : ℝ)))
    (hq_eq : q = 24 * d ^ 2 / n + paturiK0 ε) (hε_lt : ε < 1 / 2) (hξ0 : 0 ≤ ξ₀) (hξ1 : ξ₀ < 1)
    (hθ0_eq : θ₀ = Real.arccos ξ₀) (hsin_ge : Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ Real.sin θ₀)
    {Q₀ W : Polynomial ℝ} (hW_eval : ∀ θ : ℝ, W.eval (Real.cos θ) =
      (cosEval (fejerCosSum s) (θ - θ₀)) ^ q + (cosEval (fejerCosSum s) (θ + θ₀)) ^ q)
    (hPhi_plus : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, cosEval (fejerCosSum s) (θ + θ₀) ≤ 1 / 4)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxd : |x - ξ₀| ≤ 2 / (n : ℝ)) (hQx : |Q₀.eval x| ≤ 2) :
    |(Q₀ * W).eval x - Q₀.eval x| ≤ (1 - 2 * ε) / 4 := by
  let Δ := 1 - 2 * ε
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  let θ := Real.arccos x
  have hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hθ0_pos : 0 < θ₀ := hθ0_eq ▸ Real.arccos_pos.mpr hξ1
  have hθ0_hi : θ₀ ≤ Real.pi / 2 := hθ0_eq ▸ Real.arccos_le_pi_div_two.mpr hξ0
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hcos_θ₀ : Real.cos θ₀ = ξ₀ := hθ0_eq ▸ Real.cos_arccos (by linarith) hξ1.le
  have hch := cos_sub_cos_sq_chord hθ.1 hθ.2 hθ0_pos hθ0_hi
  rw [hcos, hcos_θ₀] at hch
  have hpi16 : (1 / 8 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    have : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hrt_pos : 0 < Real.sqrt ((n : ℝ) * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hnm_eq := sqrt_n_mul_mn (m := m) hnpos.le hnpos.ne'
  have hangle : |θ - θ₀| ≤ 16 / Real.sqrt ((n : ℝ) * (m : ℝ)) := by
    have h1 : (1 / 8 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) * |θ - θ₀| ≤ 2 / (n : ℝ) :=
      calc (1 / 8 : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) * |θ - θ₀|
          ≤ (2 / Real.pi ^ 2) * Real.sin θ₀ * |θ - θ₀| := by gcongr
        _ ≤ |x - ξ₀| := hch
        _ ≤ 2 / (n : ℝ) := hxd
    rw [mul_assoc] at h1
    have h2 : Real.sqrt ((m : ℝ) / (n : ℝ)) * |θ - θ₀| ≤ 16 / (n : ℝ) := by
      calc Real.sqrt ((m : ℝ) / (n : ℝ)) * |θ - θ₀|
          = 8 * (1 / 8 * (Real.sqrt ((m : ℝ) / (n : ℝ)) * |θ - θ₀|)) := by ring
        _ ≤ 8 * (2 / (n : ℝ)) := by gcongr
        _ = 16 / (n : ℝ) := by ring
    rw [le_div_iff₀ hrt_pos]
    calc |θ - θ₀| * Real.sqrt ((n : ℝ) * (m : ℝ))
        = (n : ℝ) * (Real.sqrt ((m : ℝ) / (n : ℝ)) * |θ - θ₀|) := by rw [← hnm_eq]; ring
      _ ≤ (n : ℝ) * (16 / (n : ℝ)) := by gcongr
      _ = 16 := by field_simp [hnpos.ne']
  let u := 1 - cosEval (fejerCosSum s) (θ - θ₀)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [fejer_le_one hs1 (θ - θ₀)]
  have hu1 : u ≤ 1 := by dsimp [u]; linarith [fejer_nonneg hs1 (θ - θ₀)]
  have hs_prod : (s : ℝ) * |θ - θ₀| ≤ 288 / (m : ℝ) := by
    have hid : Real.sqrt ((n : ℝ) / (m : ℝ)) / Real.sqrt ((n : ℝ) * (m : ℝ)) = 1 / (m : ℝ) := by
      rw [← Real.sqrt_div (by positivity), show ((n : ℝ) / (m : ℝ)) / ((n : ℝ) * (m : ℝ)) =
        (1 / (m : ℝ)) ^ 2 by field_simp [hnpos.ne', hmpos.ne'], Real.sqrt_sq (by positivity)]
    calc (s : ℝ) * |θ - θ₀|
        ≤ (18 * Real.sqrt ((n : ℝ) / (m : ℝ))) * (16 / Real.sqrt ((n : ℝ) * (m : ℝ))) :=
          mul_le_mul hs_le hangle (abs_nonneg _) (by positivity)
      _ = 288 * (Real.sqrt ((n : ℝ) / (m : ℝ)) / Real.sqrt ((n : ℝ) * (m : ℝ))) := by ring
      _ = 288 / (m : ℝ) := by rw [hid]; ring
  have hu_le : u ≤ 82944 / (m : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hs_prod 2; rw [mul_pow, sq_abs] at hsq
    have : (288 / (m : ℝ)) ^ 2 = 82944 / (m : ℝ) ^ 2 := by rw [div_pow]; norm_num
    exact (fejer_one_sub_le hs1 (θ - θ₀)).trans (by linarith)
  have hq_le : (q : ℝ) ≤ ((paturiK0 ε : ℝ) + 24) * (m : ℝ) := by
    have hd2_lt : (d : ℝ) ^ 2 < (n : ℝ) * (m : ℝ) :=
      (pow_lt_pow_left₀ hd_lt_rt (by positivity) (by norm_num : 2 ≠ 0)).trans_eq (Real.sq_sqrt (by positivity))
    have h24_le : ((24 * d ^ 2 / n : ℕ) : ℝ) ≤ 24 * (m : ℝ) := by
      have hnat : ((24 * d ^ 2 / n : ℕ) : ℝ) * (n : ℝ) ≤ 24 * (d : ℝ) ^ 2 := by
        exact_mod_cast Nat.div_mul_le_self (24 * d ^ 2) n
      have hnm : 24 * (d : ℝ) ^ 2 ≤ (24 * (m : ℝ)) * (n : ℝ) := by nlinarith only [hd2_lt]
      exact le_of_mul_le_mul_right (hnat.trans hnm) hnpos
    have hm_1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hq_r : (q : ℝ) = ((24 * d ^ 2 / n : ℕ) : ℝ) + (paturiK0 ε : ℝ) := by rw [hq_eq]; push_cast; rfl
    nlinarith only [h24_le, hm_1, hq_r]
  have hqu : (q : ℝ) * u ≤ Δ / 16 := by
    have hM0_ceil_le : Nat.ceil (2000000 * ((paturiK0 ε : ℝ) + 24) / (1 - 2 * ε)) ≤ m :=
      (paturiM0_ceil_le ε).trans hm_gt.le
    have hm_ceil : 2000000 * ((paturiK0 ε : ℝ) + 24) / Δ ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hM0_ceil_le)
    have hmul : 2000000 * ((paturiK0 ε : ℝ) + 24) ≤ (m : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp hm_ceil
    calc (q : ℝ) * u ≤ (((paturiK0 ε : ℝ) + 24) * (m : ℝ)) * (82944 / (m : ℝ) ^ 2) :=
          mul_le_mul hq_le hu_le hu0 (by positivity)
      _ = ((paturiK0 ε : ℝ) + 24) * 82944 / (m : ℝ) := by field_simp [hmpos.ne']
      _ ≤ Δ / 16 := by
          rw [div_le_div_iff₀ hmpos (by norm_num)]
          have hKp : (0 : ℝ) ≤ (paturiK0 ε : ℝ) + 24 := by positivity
          nlinarith only [hmul, hKp]
  have hphi_q_ge : 1 - Δ / 16 ≤ (cosEval (fejerCosSum s) (θ - θ₀)) ^ q := by
    have hb := bernoulli_one_sub hu0 hu1 q
    have hsub : 1 - u = cosEval (fejerCosSum s) (θ - θ₀) := by dsimp only [u]; ring
    rw [hsub] at hb; linarith only [hb, hqu]
  have hphi_q_le : (cosEval (fejerCosSum s) (θ - θ₀)) ^ q ≤ 1 :=
    pow_le_one₀ (fejer_nonneg hs1 _) (fejer_le_one hs1 _)
  have hplus_q : (cosEval (fejerCosSum s) (θ + θ₀)) ^ q ≤ Δ / 16 :=
    (pow_le_pow_left₀ (fejer_nonneg hs1 _) (hPhi_plus θ hθ) q).trans
      (four_pow_le_delta_div16 hε_lt (hq_eq ▸ Nat.le_add_left _ _))
  have hW_dif : |W.eval x - 1| ≤ Δ / 8 := by
    rw [← hcos, hW_eval θ]
    have h1 : 0 ≤ (cosEval (fejerCosSum s) (θ + θ₀)) ^ q := pow_nonneg (fejer_nonneg hs1 _) q
    rw [abs_le]; constructor <;> linarith only [hphi_q_ge, hphi_q_le, hplus_q, h1]
  rw [Polynomial.eval_mul, show Q₀.eval x * W.eval x - Q₀.eval x = Q₀.eval x * (W.eval x - 1) by ring, abs_mul]
  exact (mul_le_mul hQx hW_dif (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem paturi_fejer_case_contradiction {d n m : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 2) (hd_gt : (n : ℝ) / 2 < (d : ℝ) ^ 2) (hdn : 20 * d < n)
    (hm_gt : paturiM0 ε < m) (hm_le : m ≤ (n + 1) / 2)
    (hd_small : (d : ℝ) < ((1 - 2 * ε) / 2000) * Real.sqrt ((n : ℝ) * (m : ℝ)))
    {Q₀ : Polynomial ℝ} (hQ_deg : Q₀.natDegree ≤ d) {k₀ : ℕ} (hk₀ : k₀ < n)
    (hQ_bnd : ∀ j ≤ n, |Q₀.eval (gridPt n j)| ≤ 2)
    (hQ_gap : (1 - 2 * ε) * 2 ≤ |Q₀.eval (gridPt n k₀) - Q₀.eval (gridPt n (k₀ + 1))|)
    {ξ₀ : ℝ} (hξ_mem : ξ₀ ∈ Set.Ioo (gridPt n k₀) (gridPt n (k₀ + 1)))
    (hξ0 : 0 ≤ ξ₀) (hξ1 : ξ₀ < 1) (hξm : (m : ℝ) / (n : ℝ) ≤ 1 - ξ₀ ^ 2) : False := by
  let Δ := 1 - 2 * ε
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hm200 : 200 < m := lt_of_le_of_lt (paturiM0_ge200 ε) hm_gt
  have hmn : m ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hd1 : 1 ≤ d := by
    by_contra hd0; have h0 : d = 0 := by omega
    rw [h0, Nat.cast_zero, zero_pow (by norm_num)] at hd_gt; linarith
  let θ₀ := Real.arccos ξ₀
  have hθ0_pos : 0 < θ₀ := Real.arccos_pos.mpr hξ1
  have hθ0_hi : θ₀ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hξ0
  have hsin_ge : Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ Real.sin θ₀ := by
    rw [Real.sin_arccos]; exact Real.sqrt_le_sqrt hξm
  let s := Nat.ceil (16 * Real.sqrt ((n : ℝ) / (m : ℝ))) + 1
  let K₀ := paturiK0 ε
  let q := 24 * d ^ 2 / n + K₀
  have hs_ge : 16 * Real.sqrt ((n : ℝ) / (m : ℝ)) ≤ (s : ℝ) := by
    dsimp [s]; push_cast; linarith [Nat.le_ceil (16 * Real.sqrt ((n : ℝ) / (m : ℝ)))]
  have hs_le : (s : ℝ) ≤ 18 * Real.sqrt ((n : ℝ) / (m : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (m : ℝ)) :=
      Real.one_le_sqrt.mpr ((one_le_div hmpos).mpr (by exact_mod_cast hmn))
    dsimp [s]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.sqrt ((n : ℝ) / (m : ℝ)) by positivity)]
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hK10 : 10 ≤ K₀ := paturiK0_ge10 ε
  have hW_deg_le := paturi_fejer_deg_le hε0 hε_lt hd_gt hm_gt hmn hm1 hd_small
  let W : Polynomial ℝ := toEvenSymPoly (cosPow (fejerCosSum s) q) θ₀
  have hW_deg : W.natDegree ≤ d :=
    (natDegree_toEvenSymPoly_le (cosPow_support_subset (fejerCosSum_support_subset hs1) q) θ₀).trans hW_deg_le
  have hW_eval : ∀ θ : ℝ, W.eval (Real.cos θ) =
      (cosEval (fejerCosSum s) (θ - θ₀)) ^ q + (cosEval (fejerCosSum s) (θ + θ₀)) ^ q := fun θ => by
    dsimp [W]; rw [eval_toEvenSymPoly, cosEval_cosPow, cosEval_cosPow]
  have hPhi_plus : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, cosEval (fejerCosSum s) (θ + θ₀) ≤ 1 / 4 := fun θ hθ =>
    fejer_amp_decay_quarter hn1 hm1 hmn hs_ge
      (by have hth0 : Real.sqrt ((m : ℝ) / (n : ℝ)) ≤ θ₀ := hsin_ge.trans (Real.sin_le hθ0_pos.le)
          have hth1 : 0 ≤ θ := hθ.1
          rw [abs_of_nonneg (by linarith)]; linarith [Real.sqrt_nonneg ((m : ℝ) / (n : ℝ))])
      (by have hth1 : 0 ≤ θ := hθ.1; have hth2 : θ ≤ Real.pi := hθ.2
          rw [abs_of_nonneg (by linarith)]; linarith)
  have hW_unif : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ W.eval x ∧ W.eval x ≤ 2 := fun x hx => by
    let θ := Real.arccos x; rw [← Real.cos_arccos hx.1 hx.2, hW_eval θ]
    exact ⟨add_nonneg (pow_nonneg (fejer_nonneg hs1 _) q) (pow_nonneg (fejer_nonneg hs1 _) q),
      by linarith [pow_le_one₀ (fejer_nonneg hs1 (θ - θ₀)) (fejer_le_one hs1 (θ - θ₀)) (n := q),
        pow_le_one₀ (fejer_nonneg hs1 (θ + θ₀)) (fejer_le_one hs1 (θ + θ₀)) (n := q)]⟩
  have hrt_nn := Real.sqrt_nonneg ((n : ℝ) * (m : ℝ))
  have hd_sm1 : (d : ℝ) < (1 / 2000 : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ)) := by
    have hcoeff : Δ / 2000 ≤ 1 / 2000 := by dsimp [Δ]; linarith
    exact hd_small.trans_le (mul_le_mul_of_nonneg_right hcoeff hrt_nn)
  have hd_lt_rt : (d : ℝ) < Real.sqrt ((n : ℝ) * (m : ℝ)) := by nlinarith only [hd_sm1, hrt_nn]
  have hR_unif := paturi_fejer_R_sup_le8 hn1 (by omega) hmn hd1 hdn hs_ge hs1 (by omega)
    hd_sm1 hξ0 hξ1 hξm rfl hQ_deg hW_deg hQ_bnd hW_eval hPhi_plus hW_unif
  let x₁ := gridPt n k₀; let x₂ := gridPt n (k₀ + 1)
  have hx1_mem := gridPt_mem_Icc hn1 hk₀.le; have hx2_mem := gridPt_mem_Icc hn1 hk₀
  have hwidth : x₂ - x₁ = 2 / (n : ℝ) := by unfold x₁ x₂ gridPt; push_cast; field_simp [hnpos.ne']; ring
  have hc1 := paturi_fejer_close_bnd hn1 hm1 hm_gt hd_lt_rt hs1 hs_le rfl hε_lt hξ0 hξ1 rfl hsin_ge
    hW_eval hPhi_plus hx1_mem (by rw [abs_le]; constructor <;> linarith [hξ_mem.1, hξ_mem.2]) (hQ_bnd k₀ hk₀.le)
  have hc2 := paturi_fejer_close_bnd hn1 hm1 hm_gt hd_lt_rt hs1 hs_le rfl hε_lt hξ0 hξ1 rfl hsin_ge
    hW_eval hPhi_plus hx2_mem (by rw [abs_le]; constructor <;> linarith [hξ_mem.1, hξ_mem.2]) (hQ_bnd (k₀ + 1) hk₀)
  have hR_gap : Δ ≤ |(Q₀ * W).eval x₁ - (Q₀ * W).eval x₂| := by
    have h1 := abs_add_le ((Q₀ * W).eval x₁ - (Q₀ * W).eval x₂)
      (-((Q₀ * W).eval x₁ - Q₀.eval x₁) + ((Q₀ * W).eval x₂ - Q₀.eval x₂))
    have h2 := abs_add_le (-((Q₀ * W).eval x₁ - Q₀.eval x₁)) ((Q₀ * W).eval x₂ - Q₀.eval x₂)
    rw [abs_neg] at h2
    have hq_gap' : 2 * Δ ≤ |Q₀.eval x₁ - Q₀.eval x₂| := by dsimp [x₁, x₂, Δ]; linarith
    have hid : Q₀.eval x₁ - Q₀.eval x₂ = ((Q₀ * W).eval x₁ - (Q₀ * W).eval x₂) +
        (-((Q₀ * W).eval x₁ - Q₀.eval x₁) + ((Q₀ * W).eval x₂ - Q₀.eval x₂)) := by ring
    rw [← hid] at h1; dsimp [Δ] at hc1 hc2; linarith
  have hlt12 : x₁ < x₂ := gridPt_strictMono hn1 (Nat.lt_succ_self k₀)
  obtain ⟨η, hη_mem, hη_slope⟩ := exists_hasDerivAt_eq_slope (fun z => (Q₀ * W).eval z)
    (fun z => (Q₀ * W).derivative.eval z) hlt12 (poly_continuous (Q₀ * W)).continuousOn
    (fun z _ => (Q₀ * W).hasDerivAt z)
  have hR_deriv : (n : ℝ) * Δ / 2 ≤ |(Q₀ * W).derivative.eval η| := by
    rw [hη_slope, abs_div, abs_of_pos (sub_pos.mpr hlt12), hwidth, le_div_iff₀ (by positivity), abs_sub_comm]
    calc (n : ℝ) * Δ / 2 * (2 / (n : ℝ)) = Δ := by field_simp [hnpos.ne']
      _ ≤ _ := hR_gap
  have hη_sq : (m : ℝ) / (2 * (n : ℝ)) ≤ 1 - η ^ 2 := by
    have hη_icc : η ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hx1_mem.1 hη_mem.1.le, le_trans hη_mem.2.le hx2_mem.2⟩
    have hdif : |η - ξ₀| ≤ 2 / (n : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hη_mem.1, hη_mem.2, hξ_mem.1, hξ_mem.2]
    have hsum : |η + ξ₀| ≤ 2 := abs_le.mpr ⟨by linarith [hη_icc.1, hξ0], by linarith [hη_icc.2, hξ1]⟩
    have hsqd : |η ^ 2 - ξ₀ ^ 2| ≤ 4 / (n : ℝ) := by
      calc |η ^ 2 - ξ₀ ^ 2| = |η - ξ₀| * |η + ξ₀| := by rw [← abs_mul]; ring_nf
        _ ≤ (2 / (n : ℝ)) * 2 := mul_le_mul hdif hsum (abs_nonneg _) (by positivity)
        _ = 4 / (n : ℝ) := by ring
    have hm8 : 4 / (n : ℝ) ≤ (m : ℝ) / (2 * (n : ℝ)) := by
      have : (8 : ℝ) ≤ m := by exact_mod_cast (by omega : 8 ≤ m)
      rw [div_le_div_iff₀ hnpos (by positivity)]; nlinarith only [this, hnpos]
    have hsub_half : (m : ℝ) / (n : ℝ) - (m : ℝ) / (2 * (n : ℝ)) = (m : ℝ) / (2 * (n : ℝ)) := by ring
    have hsq_hi : η ^ 2 - ξ₀ ^ 2 ≤ 4 / (n : ℝ) := (abs_le.mp hsqd).2
    linarith only [hsq_hi, hξm, hm8, hsub_half]
  have hη_oo : η ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hpos : 0 < (m : ℝ) / (2 * (n : ℝ)) := by positivity
    exact ⟨by nlinarith only [hη_sq, hpos], by nlinarith only [hη_sq, hpos]⟩
  have hR_deg : (Q₀ * W).natDegree ≤ 2 * d := (Polynomial.natDegree_mul_le).trans (by omega)
  have hbern := bernstein_deriv_bound hR_deg hR_unif hη_oo
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) / (2 * (n : ℝ))) := Real.sqrt_pos.mpr (by positivity)
  have hbern2 : |(Q₀ * W).derivative.eval η| ≤ (16 * (d : ℝ)) / Real.sqrt ((m : ℝ) / (2 * (n : ℝ))) := by
    calc |(Q₀ * W).derivative.eval η|
        ≤ ((2 * d : ℕ) : ℝ) * 8 / Real.sqrt (1 - η ^ 2) := hbern
      _ = (16 * (d : ℝ)) / Real.sqrt (1 - η ^ 2) := by push_cast; ring
      _ ≤ (16 * (d : ℝ)) / Real.sqrt ((m : ℝ) / (2 * (n : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hsqrt_pos (Real.sqrt_le_sqrt hη_sq)
  have hmul_rt : (n : ℝ) * Real.sqrt ((m : ℝ) / (2 * (n : ℝ))) =
      Real.sqrt ((n : ℝ) * (m : ℝ)) / Real.sqrt 2 := by
    have hid : (n : ℝ) ^ 2 * ((m : ℝ) / (2 * (n : ℝ))) = (n : ℝ) * (m : ℝ) / 2 := by field_simp [hnpos.ne']
    conv_lhs => arg 1; rw [← Real.sqrt_sq hnpos.le]
    rw [← Real.sqrt_mul (sq_nonneg _), hid, Real.sqrt_div (by positivity)]
  have hfin : Δ * Real.sqrt ((n : ℝ) * (m : ℝ)) ≤ 64 * (d : ℝ) := by
    have h1 := hR_deriv.trans hbern2
    rw [le_div_iff₀ hsqrt_pos] at h1
    have h2 : Δ * Real.sqrt ((n : ℝ) * (m : ℝ)) / (2 * Real.sqrt 2) ≤ 16 * (d : ℝ) := by
      have hid : Δ * Real.sqrt ((n : ℝ) * (m : ℝ)) / (2 * Real.sqrt 2) =
          (n : ℝ) * Δ / 2 * Real.sqrt ((m : ℝ) / (2 * (n : ℝ))) := by
        calc Δ * Real.sqrt ((n : ℝ) * (m : ℝ)) / (2 * Real.sqrt 2)
            = Δ / 2 * (Real.sqrt ((n : ℝ) * (m : ℝ)) / Real.sqrt 2) := by ring
          _ = Δ / 2 * ((n : ℝ) * Real.sqrt ((m : ℝ) / (2 * (n : ℝ)))) := by rw [hmul_rt]
          _ = _ := by ring
      linarith
    have hs2 : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    calc Δ * Real.sqrt ((n : ℝ) * (m : ℝ))
        ≤ 16 * (d : ℝ) * (2 * Real.sqrt 2) := (div_le_iff₀ (by positivity)).mp h2
      _ ≤ 16 * (d : ℝ) * (2 * 2) := by gcongr
      _ = 64 * (d : ℝ) := by ring
  dsimp only [Δ] at hfin; linarith

/-- **Paturi (1992) Unconditional Univariate Lower Bound (`paturi_univariate_lower_bound`):**
For every `0 ≤ ε < 1/2`, `1 ≤ n`, jump `HasJump g n k` with margin `m = jumpMargin n k`, and
`ε`-approximator `q` of degree `≤ d` on `{0, ..., n}`, `paturiLowerConst ε * √(n · m) ≤ d`. -/
theorem paturi_univariate_lower_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 2)
    {g : ℕ → Bool} {n k d : ℕ} (hn : 1 ≤ n) (hjump : HasJump g n k)
    {q : Polynomial ℝ} (hq : q.natDegree ≤ d) (happ : UnivariateApproxPoly q g n ε) :
    paturiLowerConst ε * Real.sqrt ((n : ℝ) * (jumpMargin n k : ℝ)) ≤ (d : ℝ) := by
  let m := jumpMargin n k; let Δ := 1 - 2 * ε
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  obtain ⟨hm1, hm_half⟩ := jumpMargin_bounds hjump.1
  have hmn : m ≤ n := hm_half.trans (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hrt_nn : 0 ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) := Real.sqrt_nonneg _
  obtain ⟨hc1, hc2⟩ := paturiLowerConst_le_bounds hε0 hε_lt
  obtain ⟨Q₀, k₀, ξ₀, hQ_deg, hk₀, hQ_bnd, hQ_gap, hξ_mem, hξ0, hξ1, hQ_deriv, hξm⟩ :=
    grid_affine_shift hn hjump.1 hjump hε_lt hq happ
  by_cases h1 : d ^ 2 ≤ n / 2
  · have h4 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q₀.eval y| ≤ 4 := fun y hy =>
      (ehlich_zeller_discrete_sup_bound hn h1 hQ_deg hQ_bnd y hy).trans (by norm_num)
    by_cases hm_eq : m = 1
    · have hmark := markov_brothers_bound hQ_deg h4
        ⟨le_trans (gridPt_mem_Icc hn hk₀.le).1 hξ_mem.1.le, le_trans hξ_mem.2.le (gridPt_mem_Icc hn hk₀).2⟩
      have hsq : Δ * (n : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by linarith
      have h1_le : (paturiLowerConst ε * Real.sqrt ((n : ℝ) * (m : ℝ))) ^ 2 ≤ (d : ℝ) ^ 2 := by
        rw [hm_eq, Nat.cast_one, mul_one, mul_pow, Real.sq_sqrt hnpos.le]
        have hc_sq : (paturiLowerConst ε) ^ 2 ≤ Δ / 4 := by
          have : paturiLowerConst ε ≤ Δ / 2000 := hc1; nlinarith [paturiLowerConst_pos ε]
        calc paturiLowerConst ε ^ 2 * (n : ℝ) ≤ (Δ / 4) * (n : ℝ) := by gcongr
          _ ≤ (d : ℝ) ^ 2 := by linarith
      exact le_of_sq_le_sq h1_le (by positivity)
    · have hm2 : 2 ≤ m := by omega
      have hξm' := hξm hm2
      have hbern := bernstein_deriv_bound hQ_deg h4 ⟨by linarith, hξ1⟩
      have hsq_pos : 0 < Real.sqrt ((m : ℝ) / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hbern2 : (n : ℝ) * Δ ≤ 4 * (d : ℝ) / Real.sqrt ((m : ℝ) / (n : ℝ)) :=
        hQ_deriv.trans (hbern.trans (by
          simpa [mul_comm 4 (d : ℝ)] using div_le_div_of_nonneg_left (by positivity) hsq_pos
            (Real.sqrt_le_sqrt hξm')))
      rw [le_div_iff₀ hsq_pos] at hbern2
      have hnm_eq := sqrt_n_mul_mn (m := m) hnpos.le hnpos.ne'
      have hd_lb : (Δ / 4) * Real.sqrt ((n : ℝ) * (m : ℝ)) ≤ (d : ℝ) := by
        calc (Δ / 4) * Real.sqrt ((n : ℝ) * (m : ℝ))
            = (Δ / 4) * ((n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))) := by rw [hnm_eq]
          _ = ((n : ℝ) * Δ * Real.sqrt ((m : ℝ) / (n : ℝ))) / 4 := by ring
          _ ≤ (4 * (d : ℝ)) / 4 := by gcongr
          _ = (d : ℝ) := by ring
      exact (mul_le_mul_of_nonneg_right (hc1.trans (by linarith)) hrt_nn).trans hd_lb
  · have hdn_half : (n : ℝ) / 2 < (d : ℝ) ^ 2 := by
      set d2 := d ^ 2
      have hltr : (n : ℝ) < 2 * (d2 : ℝ) := by exact_mod_cast (by omega : n < 2 * d2)
      dsimp only [d2] at hltr; push_cast at hltr; linarith
    by_cases h2 : n ≤ 20 * d
    · have hrt_le_n : Real.sqrt ((n : ℝ) * (m : ℝ)) ≤ (n : ℝ) :=
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hnpos.le)).trans_eq
          (by rw [← sq, Real.sqrt_sq hnpos.le])
      have h20 : (n : ℝ) ≤ 20 * (d : ℝ) := by exact_mod_cast h2
      have hc20 : paturiLowerConst ε ≤ 1 / 20 := hc1.trans (by linarith)
      calc paturiLowerConst ε * Real.sqrt ((n : ℝ) * (m : ℝ))
          ≤ (1 / 20) * (n : ℝ) := mul_le_mul hc20 hrt_le_n hrt_nn (by norm_num)
        _ ≤ (d : ℝ) := by linarith
    · have hdn : 20 * d < n := by omega
      by_cases h3 : m ≤ paturiM0 ε
      · have hm_r : (m : ℝ) ≤ (paturiM0 ε : ℝ) := by exact_mod_cast h3
        have hM0_pos : 0 < (paturiM0 ε : ℝ) := paturiM0_pos ε
        have hlt_sq : ((n : ℝ) * (m : ℝ)) / (2 * (paturiM0 ε : ℝ)) < (d : ℝ) ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]
          calc (n : ℝ) * (m : ℝ) ≤ (n : ℝ) * (paturiM0 ε : ℝ) := by gcongr
            _ = ((n : ℝ) / 2) * (2 * (paturiM0 ε : ℝ)) := by ring
            _ < (d : ℝ) ^ 2 * (2 * (paturiM0 ε : ℝ)) := by gcongr
        have hsq : Real.sqrt ((n : ℝ) * (m : ℝ)) / Real.sqrt (2 * (paturiM0 ε : ℝ)) < (d : ℝ) :=
          (Real.sqrt_lt_sqrt (by positivity) hlt_sq).trans_eq
            (Real.sqrt_sq (by positivity)) |>.trans_eq' (by rw [Real.sqrt_div (by positivity)])
        calc paturiLowerConst ε * Real.sqrt ((n : ℝ) * (m : ℝ))
            ≤ (1 / Real.sqrt (2 * (paturiM0 ε : ℝ))) * Real.sqrt ((n : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hc2 hrt_nn
          _ = Real.sqrt ((n : ℝ) * (m : ℝ)) / Real.sqrt (2 * (paturiM0 ε : ℝ)) := by ring
          _ ≤ (d : ℝ) := hsq.le
      · have hm_gt : paturiM0 ε < m := by omega
        have hm_ge2 : 2 ≤ m := by have := paturiM0_ge200 ε; omega
        by_contra hlt; push Not at hlt
        exact paturi_fejer_case_contradiction hε0 hε_lt hdn_half hdn hm_gt hm_half
          (hlt.trans_le (mul_le_mul_of_nonneg_right hc1 hrt_nn))
          hQ_deg hk₀ hQ_bnd hQ_gap hξ_mem hξ0 hξ1 (hξm hm_ge2)

/-- **Paturi (1992) Symmetric Lower Bound (`paturi_symmetric_lower_bound`):**
For every `0 ≤ ε < 1/2`, `1 ≤ n`, and non-constant symmetric `f : (Fin n → Bool) → Bool`,
`paturiLowerConst ε * √(n · jumpRadius (symProfile f) n) ≤ approxDeg f ε`. -/
theorem paturi_symmetric_lower_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool} (hf : IsSymmetric f)
    (hpos : 0 < jumpRadius (symProfile f) n) :
    paturiLowerConst ε * Real.sqrt ((n : ℝ) * (jumpRadius (symProfile f) n : ℝ)) ≤
      (approxDeg f ε : ℝ) := by
  obtain ⟨k, hjump, hmargin⟩ := exists_jump_eq_jumpRadius hpos
  have heq : f = evalSym (symProfile f) := funext (evalSym_symProfile hf)
  have hdeg_eq : approxDeg f ε = univariateApproxDeg (symProfile f) n ε := by
    conv_lhs => rw [heq, approxDeg_eq_univariateApproxDeg (symProfile f) n hε0]
  have hnonempty : {d : ℕ | HasUnivariateApproxDeg (symProfile f) n ε d}.Nonempty :=
    ⟨n, (univariateApproxDeg_le_n (symProfile f) n hε0).1⟩
  obtain ⟨q, hq_deg, hq_app⟩ := Nat.sInf_mem hnonempty
  have hlb := paturi_univariate_lower_bound hε0 hε_lt hn hjump hq_deg hq_app
  unfold univariateApproxDeg at hdeg_eq; rw [hmargin, ← hdeg_eq] at hlb; exact hlb

end PNP.PaturiSymApprox
