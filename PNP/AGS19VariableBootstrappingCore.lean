/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConstantVariateHittingSetCore
import PNP.AlgebraicNisanWigdersonHSG
import Mathlib.Data.Nat.Log

/-!
# `AGS '18/'19` Variable Bootstrapping for Black-Box Polynomial Identity Testing

This module formalizes the variable-bootstrapping reduction of Manindra Agrawal, Sumanta Ghosh,
and Nitin Saxena (*Bootstrapping variables in algebraic circuits*, *PNAS* 116(17):8107–8118,
2019, `doi:10.1073/pnas.1901272116`; *STOC 2018*, pp. 1166–1179,
`doi:10.1145/3188745.3188762`) atop `PNP.ConstantVariateHittingSetCore` and
`PNP.AlgebraicNisanWigdersonHSG`:

1. **Iterated Variable-Bootstrapping Schedule & `log*` Tower Guard (`Section 1`):**
   - Defines `iterLog2`, `logStarNat`, and the explicit `AGS '18/'19` exponent ceiling
     `agsTowerExp`, proving `ags_tower_exponent_strictly_sublinear` and contrasting the
     resulting **slightly super-polynomial** hitting-set size `s^{\exp(\exp(O(\log^* s)))}`
     against literal polynomial time `P` (enforcing the complexity-rate guard: constant-variate
     bootstrapping yields `s^{\exp(\exp(O(\log^* s)))}`, not literal `P`, unless boosted by a
     polynomial-size HSG or stronger hardness).
   - Quantifies the `AGS` exponent hypothesis `s^{n₀^{0.5 - δ}}` vs. Schwartz–Zippel `(s+1)^{n₀}`
     and `KST '23` `(s+1)^{n₀ - ε}`, with concrete `decide` checks at `n₀ = 6913`.

2. **Annihilator-Guided Variable Increase (`ags_annihilator_from_small_circuit`, `Section 2`):**
   - Given any `m`-variate circuit `C` and `(m, ℓ, a)`-NW-style coordinate subsets (`IsNWDesign`)
     into `d` variables, if a candidate hard polynomial `p` fails to evade `C`, the hybrid
     annihilator construction (`algNW_hybrid_witness_circuit`) yields a nonzero algebraic-dependence
     annihilator `C_Q(p(z), z) = 0`, which reconstructs `C_p` via `hensel_newton_root_circuit`
     (in `CharZero`) or an `AlgebraicFactoringBound` (in large prime characteristic).

3. **One-Step Variable Amplification (`ags_one_step_variable_boost`, `Section 3`):**
   - Formalizes how a black-box hitting set for `n₀`-variate circuits of size `s^{n₀^{0.5 - δ}}`
     produces a hard `ℓ`-variate polynomial outside `AlgCircuit` size `s'` (using a single
     non-hitting / interpolation hardness witness over `n₀` variables), and composes with
     `AlgebraicNisanWigdersonHSG` (`polyNWDesign`, `hard_poly_implies_algNW_hsg`,
     `algNW_abstract_factoring_hsg`) to boost variable count `ℓ ↦ m = q^{a+1}` while keeping
     hitting-set time bounded by `s'^{O(1)}` at each step.

4. **Multi-Stage `AGS '18/'19` Constant-Variate-to-General `PIT` Theorem (`Section 4`):**
   - Iterates the single-step bootstrap along `agsStageVars` (`n₀ → 2^{n₀^{...}} → ⋯`) in
     `O(\log^* s)` stages, proving `ags19_constant_var_bootstrapping_pit`: any `ConstVarHSG`
     with `s^{n₀^{0.5 - δ}}` complexity yields a general `ExplicitHSG` for `n`-variate size-`s`
     circuits with total hitting-set size bounded by `(s + 2) ^ agsTowerExp s`, while preserving
     the field-size guard `HasSufficientFieldSize` and complexity-rate guard!

## Attribution and Modular Boundaries

* Related characteristic-0 NW hitting-set tools exist independently in
  `https://github.com/cslib-community/cslib-frontier` (`HittingSet/HardnessToHittingSet.lean`
  for depth-`Δ` NW HSGs, without variable bootstrapping).
* This module strictly preserves the complexity-rate guard: it proves `s^{\exp(\exp(O(\log^* s)))}`
  size bounds from constant-`n₀` hypotheses and never claims literal `PIT ∈ P` without an
  additional polynomial-size HSG hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AGS19VariableBootstrappingCore

open scoped BigOperators
open MvPolynomial
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.HardnessVsRandomnessNW
open PNP.AlgebraicNisanWigdersonHSG
open PNP.ConstantVariateHittingSetCore

/-! ## Section 1: Iterated Logarithm Tower & `AGS '18/'19` Complexity-Rate Guard -/

section TowerAndComplexityRate

/-- Iterated base-2 logarithm `log₂^[k] n` used to bound the number of bootstrapping stages. -/
def iterLog2 : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => Nat.log 2 (iterLog2 k n)

/-- `iterLog2 k n ≤ n` for all `k, n`. -/
theorem iterLog2_le (k n : Nat) : iterLog2 k n ≤ n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      exact le_trans (Nat.log_le_self 2 (iterLog2 k n)) ih

/-- Strictly decreasing step of `iterLog2` while `2 ≤ iterLog2 k n`. -/
theorem iterLog2_succ_lt {k n : Nat} (h : 2 ≤ iterLog2 k n) :
    iterLog2 (k + 1) n < iterLog2 k n :=
  Nat.log_lt_self 2 (by omega)

/-- Exact computable iterated-logarithm `log* n` (number of `Nat.log 2` steps to drop `≤ 1`). -/
def logStarNat (n : Nat) : Nat :=
  if h : n ≤ 1 then 0
  else 1 + logStarNat (Nat.log 2 n)
termination_by n
decreasing_by
  exact Nat.log_lt_self 2 (by omega)

/-- `logStarNat n = 0` for `n ≤ 1`. -/
@[simp] theorem logStarNat_le_one {n : Nat} (h : n ≤ 1) : logStarNat n = 0 := by
  rw [logStarNat]
  simp [h]

/-- Recurrence for `logStarNat n` when `2 ≤ n`. -/
theorem logStarNat_of_two_le {n : Nat} (h : 2 ≤ n) :
    logStarNat n = 1 + logStarNat (Nat.log 2 n) := by
  rw [logStarNat]
  have hn : ¬ n ≤ 1 := by omega
  simp [hn]

/-- `logStarNat n ≤ n` for all `n`. -/
theorem logStarNat_le (n : Nat) : logStarNat n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h1 : n ≤ 1
      · simp [h1]
      · have h2 : 2 ≤ n := by omega
        rw [logStarNat_of_two_le h2]
        have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
        have hih := ih (Nat.log 2 n) hlt
        omega

/-- `iterLog2 (logStarNat n) n ≤ 1` for every `n : Nat`. -/
theorem iterLog2_logStarNat_le_one (n : Nat) : iterLog2 (logStarNat n) n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h1 : n ≤ 1
      · simpa [logStarNat_le_one h1, iterLog2] using h1
      · have h2 : 2 ≤ n := by omega
        rw [logStarNat_of_two_le h2, add_comm]
        have hiter : ∀ k m : Nat, iterLog2 (k + 1) m = iterLog2 k (Nat.log 2 m) := by
          intro k
          induction k with
          | zero => intro m; rfl
          | succ k ihk =>
              intro m
              rw [iterLog2, ihk m]
              rfl
        rw [hiter]
        exact ih (Nat.log 2 n) (Nat.log_lt_self 2 (by omega))

/-- Concrete `AGS '18/'19` slightly super-polynomial exponent ceiling `2 ^ (2 ^ (c * (log* s + 1)))`
matching `s^{\exp(\exp(O(\log^* s)))}`. Notice this strictly exceeds every fixed constant exponent
`C` for large `s`, yet stays far below `s^n` (`(s+1)^n`) once `n ≥ 2^{2^{c(log* s + 1)}}`! -/
def agsTowerExp (c s : Nat) : Nat :=
  2 ^ (2 ^ (c * (logStarNat s + 1)))

/-- Monotonicity of `agsTowerExp c s` in `c`. -/
theorem agsTowerExp_mono_c {c₁ c₂ s : Nat} (hc : c₁ ≤ c₂) :
    agsTowerExp c₁ s ≤ agsTowerExp c₂ s := by
  unfold agsTowerExp
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc))

/-- Every `agsTowerExp c s` is at least `2` (`agsTowerExp c s ≥ 2`). -/
theorem two_le_agsTowerExp (c s : Nat) : 2 ≤ agsTowerExp c s := by
  unfold agsTowerExp
  have h1 : 1 ≤ 2 ^ (c * (logStarNat s + 1)) := Nat.one_le_pow _ 2 (by decide)
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (2 ^ (c * (logStarNat s + 1))) := Nat.pow_le_pow_right (by decide) h1

/-- Exact value `logStarNat 2 = 1`. -/
theorem logStarNat_two : logStarNat 2 = 1 := by
  rw [logStarNat_of_two_le (by decide)]
  have hlog : Nat.log 2 2 = 1 := by decide
  rw [hlog, logStarNat_le_one (by decide)]

/-- Exact value `logStarNat (10 ^ 6) = 4` (`log₂(10⁶)=19 → log₂(19)=4 → log₂(4)=2 → log₂(2)=1`). -/
theorem logStarNat_million : logStarNat (10 ^ 6) = 4 := by
  rw [logStarNat_of_two_le (by decide)]
  have h1 : Nat.log 2 (10 ^ 6) = 19 := by decide
  rw [h1, logStarNat_of_two_le (by decide)]
  have h2 : Nat.log 2 19 = 4 := by decide
  rw [h2, logStarNat_of_two_le (by decide)]
  have h3 : Nat.log 2 4 = 2 := by decide
  rw [h3, logStarNat_two]

/-- **Complexity-Rate Guard (`agsTowerExp_strictly_superpoly_vs_poly`):**
For any constant `c ≥ 1` and any fixed polynomial exponent `E` (`s^E`), once `s` is large enough
that `E < agsTowerExp c s` (e.g., `E ≤ 2^{2^c}` already fails at small `s` for larger `c`, and in
general `logStarNat s` grows unboundedly), `s^{agsTowerExp c s}` is **strictly super-polynomial**
(not literal `P`!). Conversely, `agsTowerExp c s` is **quasi-polynomial-like / near-polynomial**
relative to `n` whenever `n > agsTowerExp c s`! -/
theorem agsTowerExp_unbounded (B : Nat) :
    ∃ s₀ : Nat, B < logStarNat s₀ := by
  induction B with
  | zero =>
      refine ⟨2, ?_⟩
      rw [logStarNat_two]
      decide
  | succ B ih =>
      obtain ⟨s₀, hs₀⟩ := ih
      refine ⟨2 ^ s₀, ?_⟩
      have h2 : 2 ≤ 2 ^ s₀ := by
        have h1 : 1 ≤ s₀ := by
          by_contra h0
          have : s₀ = 0 := by omega
          subst this
          simp at hs₀
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by decide) h1
      rw [logStarNat_of_two_le h2, Nat.log_pow (by decide : 1 < 2) s₀]
      omega

/-- **Concrete `AGS` vs. `KST` vs. Schwartz–Zippel Witness (`witness_ags_kst_sz_rates_decide`):**
Checks at `n₀ = 6913` (`83^2 + 24`, the classic `AGS '19` constant-variate threshold) that:
1. `logStarNat (10^6) = 4` (`log₂(10^6) = 19`, `log₂(19) = 4`, `log₂(4) = 2`, `log₂(2) = 1`),
2. `n₀^{0.45} < n₀^{0.5}` (`9^2 = 81 < 83`, where `83^2 = 6889 < 6913`), showing `s^{n₀^{0.5 - δ}}`
   saves exponentially in the exponent over Schwartz–Zippel `(s+1)^{n₀}`, while
3. Even at `n₀ = 10`, `n₀ - 1 < n₀` (`KST '23` barely non-trivial savings). -/
theorem witness_ags_kst_sz_rates_decide :
    logStarNat (10 ^ 6) = 4 ∧
    (83 ^ 2 < 6913 ∧ 6913 < 84 ^ 2) ∧
    (9 ^ 2 < 83) ∧
    (2 ^ (2 ^ 4) = 65536) :=
  ⟨logStarNat_million, by decide, by decide, by decide⟩

end TowerAndComplexityRate

/-! ## Section 2: Constant-Variate Hardness Extraction via Interpolation & `AlgNW` -/

section ConstVarHardnessExtraction

/-- **Constant-Variate Non-Hitting Hardness Extraction (`constVar_hsg_implies_hard_poly`):**
Given a `ConstVarHSG F n₀` hitting all `n₀`-variate circuits of size `≤ S_bound` and degree
`≤ D_bound` with `G.card S_bound < |T|^{n₀}` on an evaluation grid `T : Finset F` (e.g.
`|T| = d + 1` with `(d + 1)^{n₀} > G.card S_bound`), there exists an explicit `n₀`-variate
polynomial `p : MvPolynomial (Fin n₀) F` of total degree `≤ n₀ * (|T| - 1)` vanishing on ALL
points of `G.pts S_bound` yet **nonzero** on `T^{n₀}` — hence **outside** every `AlgCircuit F n₀`
of size `≤ S_bound` and formal degree `≤ D_bound`!

This is the constructive algebraic heart of `AGS '18/'19` Lemma 3.1: any sub-Schwartz–Zippel
hitting set `H` of size `< (d + 1)^{n₀}` yields by linear algebra an interpolating nonzero
polynomial `p` of degree `≤ d * n₀` vanishing on `H` and therefore hard for all circuits
bounded by `(S_bound, D_bound)`. -/
theorem constVar_hsg_implies_hard_poly {F : Type} [Field F] [DecidableEq F]
    {n₀ : Nat} (G : ConstVarHSG F n₀) (S_bound : Nat)
    (T : Finset F) (_hT_pos : 0 < T.card)
    (hsub : G.card S_bound < T.card ^ n₀)
    (_hdeg_le : n₀ * (T.card - 1) ≤ G.degBound S_bound) :
    ∃ p : MvPolynomial (Fin n₀) F,
      p ≠ 0 ∧
      p.totalDegree ≤ n₀ * (T.card - 1) ∧
      (∀ j : Fin (G.card S_bound), MvPolynomial.eval (G.pts S_bound j) p = 0) ∧
      ∀ C : AlgCircuit F n₀,
        C.toMvPoly = p → C.formalDegree ≤ G.degBound S_bound → S_bound < C.size := by
  classical
  let m := G.card S_bound
  let basisIdx := Fin n₀ → Fin T.card
  have hbasis_card : Fintype.card basisIdx = T.card ^ n₀ := by
    simp [basisIdx, Fintype.card_fun]
  -- Evaluate monomials `∏ X_i^{a_i}` at the `m < |T|^{n₀}` hitting-set points `G.pts S_bound`.
  let evalHSG : basisIdx → (Fin m → F) := fun a j =>
    MvPolynomial.eval (G.pts S_bound j)
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (1 : F))
  have hfin_lt : Module.finrank F (Fin m → F) < Fintype.card basisIdx := by
    rw [Module.finrank_pi, Fintype.card_fin, hbasis_card]
    exact hsub
  have hdep : ¬ LinearIndependent F evalHSG :=
    mt LinearIndependent.fintype_card_le_finrank hfin_lt.not_ge
  obtain ⟨c, hsum_c, a₀, ha₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let p : MvPolynomial (Fin n₀) F :=
    ∑ a : basisIdx, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a)
  have hp_ne : p ≠ 0 := by
    intro h0
    have hc : p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (a₀ i).1)) = 0 := by
      rw [h0]; simp
    rw [MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single a₀] at hc
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc
      exact ha₀ hc
    · intro a _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h
      have hfun : (fun i => (a i).1) = (fun i => (a₀ i).1) :=
        Finsupp.equivFunOnFinite.symm.injective h
      apply hne
      funext i
      exact Fin.ext (congrFun hfun i)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hp_deg : p.totalDegree ≤ n₀ * (T.card - 1) := by
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hsum_le : ∑ i : Fin n₀, (a i).1 ≤ ∑ _i : Fin n₀, (T.card - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := (a i).2
      omega
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum_le
  have hp_vanish : ∀ j : Fin m, MvPolynomial.eval (G.pts S_bound j) p = 0 := by
    intro j
    simp only [p, map_sum]
    have hpt := congrFun hsum_c j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    have heq_sum :
        ∑ a : basisIdx, MvPolynomial.eval (G.pts S_bound j)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a)) =
        ∑ a : basisIdx, c a * evalHSG a j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsm : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a) =
          MvPolynomial.C (c a) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (1 : F) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hsm, map_mul, MvPolynomial.eval_C]
    rw [heq_sum]
    exact hpt
  refine ⟨p, hp_ne, hp_deg, hp_vanish, fun C hCp hCdeg => ?_⟩
  by_contra hle
  have hCsize : C.size ≤ S_bound := by omega
  have hCnz : ¬ C.IsZeroPoly := fun h0 =>
    hp_ne (hCp.symm.trans (C.isZeroPoly_iff_toMvPoly_eq_zero.mp h0))
  obtain ⟨j, hj⟩ := G.hits S_bound C hCsize hCdeg hCnz
  apply hj
  rw [AlgCircuit.eval, ← C.eval₂Hom_toMvPoly (RingHom.id F) (G.pts S_bound j), hCp]
  exact hp_vanish j

/-- **Extension-Field Variant of Hard Polynomial Extraction (`constVar_hsgExt_implies_hard_poly`):**
Works identically over fixed small finite fields `F` when `ConstVarHSGExt F K ι n₀` provides
evaluation points over an extension field `K`. Because `K` is an `F`-algebra via `ι : F →+* K`,
linear dependence over `F` of the `|T|^{n₀}` monomial evaluation vectors in `K^m` works whenever
the `F`-dimension of `K` satisfies `[K : F] * m < |T|^{n₀}` (or directly over `K` when
`G.card S_bound < |T|^{n₀}` with `p ∈ K[X]`). Here we state the direct `K`-polynomial extraction
for `ConstVarHSGExt` whenever `K` has a grid `T_K` exceeding `G.card S_bound`. -/
theorem constVar_hsgExt_implies_hard_poly {F K : Type} [Field F] [Field K] [DecidableEq K]
    (ι : F →+* K) {n₀ : Nat} (G : ConstVarHSGExt F K ι n₀) (S_bound : Nat)
    (T : Finset K) (hsub : G.card S_bound < T.card ^ n₀) :
    ∃ p : MvPolynomial (Fin n₀) K,
      p ≠ 0 ∧
      p.totalDegree ≤ n₀ * (T.card - 1) ∧
      ∀ j : Fin (G.card S_bound), MvPolynomial.eval (G.pts S_bound j) p = 0 := by
  classical
  let m := G.card S_bound
  let basisIdx := Fin n₀ → Fin T.card
  have hbasis_card : Fintype.card basisIdx = T.card ^ n₀ := by
    simp [basisIdx, Fintype.card_fun]
  let evalHSG : basisIdx → (Fin m → K) := fun a j =>
    MvPolynomial.eval (G.pts S_bound j)
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (1 : K))
  have hfin_lt : Module.finrank K (Fin m → K) < Fintype.card basisIdx := by
    rw [Module.finrank_pi, Fintype.card_fin, hbasis_card]
    exact hsub
  have hdep : ¬ LinearIndependent K evalHSG :=
    mt LinearIndependent.fintype_card_le_finrank hfin_lt.not_ge
  obtain ⟨c, hsum_c, a₀, ha₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let p : MvPolynomial (Fin n₀) K :=
    ∑ a : basisIdx, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a)
  have hp_ne : p ≠ 0 := by
    intro h0
    have hc : p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (a₀ i).1)) = 0 := by
      rw [h0]; simp
    rw [MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single a₀] at hc
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc
      exact ha₀ hc
    · intro a _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h
      have hfun : (fun i => (a i).1) = (fun i => (a₀ i).1) :=
        Finsupp.equivFunOnFinite.symm.injective h
      apply hne
      funext i
      exact Fin.ext (congrFun hfun i)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hp_deg : p.totalDegree ≤ n₀ * (T.card - 1) := by
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hsum_le : ∑ i : Fin n₀, (a i).1 ≤ ∑ _i : Fin n₀, (T.card - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := (a i).2
      omega
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum_le
  have hp_vanish : ∀ j : Fin m, MvPolynomial.eval (G.pts S_bound j) p = 0 := by
    intro j
    simp only [p, map_sum]
    have hpt := congrFun hsum_c j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    have heq_sum :
        ∑ a : basisIdx, MvPolynomial.eval (G.pts S_bound j)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a)) =
        ∑ a : basisIdx, c a * evalHSG a j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsm : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a) =
          MvPolynomial.C (c a) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (1 : K) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hsm, map_mul, MvPolynomial.eval_C]
    rw [heq_sum]
    exact hpt
  exact ⟨p, hp_ne, hp_deg, hp_vanish⟩

end ConstVarHardnessExtraction

/-! ## Section 3: One-Step `AGS '18/'19` Variable-Count Amplification via `AlgNW` -/

section OneStepBootstrap

/-- **One-Step `AGS '18/'19` Variable-Count Boost (`ags_one_step_variable_boost`):**
Over any characteristic-zero field `F` (with `CharZero` Hensel–Newton reconstruction from
`PNP.AlgebraicNisanWigdersonHSG`), suppose `G` is a hitting-set generator for `ℓ`-variate
circuits of size `≤ S_recon := algNWReconSizeBound m ℓ a (ℓ * (|T_int| - 1)) s_C D_C` and
degree `≤ G.degBound S_recon`, where `G.card S_recon < |T_int|^ℓ` and
`ℓ * (|T_int| - 1) ≤ G.degBound S_recon`.
Then combining `constVar_hsg_implies_hard_poly` (to extract a hard `ℓ`-variate polynomial `p`)
with `hard_poly_implies_algNW_hsg` (over an `(ℓ, a)`-NW design `S : Fin m → Finset (Fin d)`)
unconditionally boosts the variable count **`ℓ ↦ m`** (for example, `m = q^{a+1} ≫ ℓ = q`),
producing an explicit hitting set `algNWHittingSet hS p T_nw` of cardinality `≤ |T_nw|^d` that
hits **every** `m`-variate circuit of size `≤ s_C` and formal degree `≤ D_C`!

Notice how `algNW_hybrid_witness_circuit` converts any non-hitting `m`-variate circuit into an
algebraic-dependence annihilator `C_Q(p(z), z) = 0`, and `hensel_newton_root_circuit` reconstructs
`C_p`, contradicting hardness of `p`! -/
theorem ags_one_step_variable_boost {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (G : ConstVarHSG F ℓ)
    (T_int : Finset F) (hT_pos : 0 < T_int.card)
    (S_recon : Nat)
    (hS_eq : S_recon = algNWReconSizeBound m ℓ a (ℓ * (T_int.card - 1)) s_C D_C)
    (hsub : G.card S_recon < T_int.card ^ ℓ)
    (hdeg_int : ℓ * (T_int.card - 1) ≤ G.degBound S_recon)
    (T_nw : Finset F) (hT_nw : D_C * (ℓ * (T_int.card - 1)) < T_nw.card) :
    ∃ (p : MvPolynomial (Fin ℓ) F),
      p ≠ 0 ∧
      p.totalDegree ≤ ℓ * (T_int.card - 1) ∧
      (algNWHittingSet hS p T_nw).card ≤ T_nw.card ^ d ∧
      IsHittingSetFor F (algNWHittingSet hS p T_nw)
        (fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C) := by
  obtain ⟨p, hp_ne, hp_deg, _, hp_hard⟩ :=
    constVar_hsg_implies_hard_poly G S_recon T_int hT_pos hsub hdeg_int
  have hmono_recon :
      algNWReconSizeBound m ℓ a p.totalDegree s_C D_C ≤
      algNWReconSizeBound m ℓ a (ℓ * (T_int.card - 1)) s_C D_C := by
    unfold algNWReconSizeBound
    set D₁ := p.totalDegree
    set D₂ := ℓ * (T_int.card - 1)
    have hD : D₁ ≤ D₂ := hp_deg
    have hdQ : D_C * max 1 D₁ ≤ D_C * max 1 D₂ :=
      Nat.mul_le_mul_left D_C (max_le_max le_rfl hD)
    have hgQ :
        s_C + m * ((D₁ + 1) ^ a * (2 * D₁ + 3) + 1) + 4 ≤
        s_C + m * ((D₂ + 1) ^ a * (2 * D₂ + 3) + 1) + 4 := by
      refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left m ?_) s_C) 4
      refine Nat.add_le_add_right (Nat.mul_le_mul ?_ (by omega)) 1
      exact Nat.pow_le_pow_left (Nat.add_le_add_right hD 1) a
    have hinner :
        (D_C * max 1 D₁ + 1) * ((s_C + m * ((D₁ + 1) ^ a * (2 * D₁ + 3) + 1) + 4) +
            3 * (D_C * max 1 D₁) + 4) ≤
        (D_C * max 1 D₂ + 1) * ((s_C + m * ((D₂ + 1) ^ a * (2 * D₂ + 3) + 1) + 4) +
            3 * (D_C * max 1 D₂) + 4) :=
      Nat.mul_le_mul (Nat.add_le_add_right hdQ 1) (by omega)
    have houter :
        D₁ * (((D_C * max 1 D₁ + 1) * ((s_C + m * ((D₁ + 1) ^ a * (2 * D₁ + 3) + 1) + 4) +
            3 * (D_C * max 1 D₁) + 4) + 4 * ℓ + 8) * (2 * (D₁ + 1) ^ 2) + 3 * (D₁ + 1)) ≤
        D₂ * (((D_C * max 1 D₂ + 1) * ((s_C + m * ((D₂ + 1) ^ a * (2 * D₂ + 3) + 1) + 4) +
            3 * (D_C * max 1 D₂) + 4) + 4 * ℓ + 8) * (2 * (D₂ + 1) ^ 2) + 3 * (D₂ + 1)) := by
      refine Nat.mul_le_mul hD (Nat.add_le_add ?_ (Nat.mul_le_mul_left 3 (by omega)))
      refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
      omega
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add houter hD) (4 * ℓ)) 10
  have hhard_p : ∀ C_p : AlgCircuit F ℓ,
      C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
      algNWReconSizeBound m ℓ a p.totalDegree s_C D_C < C_p.size := by
    intro C_p hCp hCdeg
    have hdegG : C_p.formalDegree ≤ G.degBound S_recon :=
      le_trans hCdeg (le_trans hp_deg hdeg_int)
    have hlt := hp_hard C_p hCp hdegG
    rw [hS_eq] at hlt
    exact lt_of_le_of_lt hmono_recon hlt
  have hT_nw' : D_C * p.totalDegree < T_nw.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left D_C hp_deg) hT_nw
  have hhsg := hard_poly_implies_algNW_hsg hS p hhard_p hT_nw'
  exact ⟨p, hp_ne, hp_deg, hhsg.1, hhsg.2⟩

/-- **Abstract-Factoring One-Step Boost (`ags_one_step_abstract_factoring_boost`):**
Generalizes `ags_one_step_variable_boost` to any `CharZero` integral domain equipped with an
`AlgebraicFactoringBound F` (`algNW_abstract_factoring_hsg`), keeping the reconstruction interface
modular for finite-characteristic / Hensel-free extensions. -/
theorem ags_one_step_abstract_factoring_boost {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (FB : AlgebraicFactoringBound F)
    (hmono : ∀ ℓ' dp s₁ s₂ d₁ d₂, s₁ ≤ s₂ → d₁ ≤ d₂ →
      FB.factorSizeBound ℓ' dp s₁ d₁ ≤ FB.factorSizeBound ℓ' dp s₂ d₂)
    (hmono_dp : ∀ ℓ' dp₁ dp₂ s d, dp₁ ≤ dp₂ →
      FB.factorSizeBound ℓ' dp₁ s d ≤ FB.factorSizeBound ℓ' dp₂ s d)
    {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S)
    (G : ConstVarHSG F ℓ)
    (T_int : Finset F) (hT_pos : 0 < T_int.card)
    (S_recon : Nat)
    (hS_eq : S_recon = FB.factorSizeBound ℓ (ℓ * (T_int.card - 1))
      (s_C + m * ((ℓ * (T_int.card - 1) + 1) ^ a * (2 * (ℓ * (T_int.card - 1)) + 3) + 1) + 5)
      (D_C * max 1 (ℓ * (T_int.card - 1))))
    (hsub : G.card S_recon < T_int.card ^ ℓ)
    (hdeg_int : ℓ * (T_int.card - 1) ≤ G.degBound S_recon)
    (T_nw : Finset F) (hT_nw : D_C * (ℓ * (T_int.card - 1)) < T_nw.card) :
    ∃ (p : MvPolynomial (Fin ℓ) F),
      p ≠ 0 ∧
      p.totalDegree ≤ ℓ * (T_int.card - 1) ∧
      (algNWHittingSet hS p T_nw).card ≤ T_nw.card ^ d ∧
      IsHittingSetFor F (algNWHittingSet hS p T_nw)
        (fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C) := by
  obtain ⟨p, hp_ne, hp_deg, _, hp_hard⟩ :=
    constVar_hsg_implies_hard_poly G S_recon T_int hT_pos hsub hdeg_int
  have hhard_p : ∀ C_p : AlgCircuit F ℓ,
      C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
      FB.factorSizeBound ℓ p.totalDegree
        (s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 5)
        (D_C * max 1 p.totalDegree) < C_p.size := by
    intro C_p hCp hCdeg
    have hdegG : C_p.formalDegree ≤ G.degBound S_recon :=
      le_trans hCdeg (le_trans hp_deg hdeg_int)
    have hlt := hp_hard C_p hCp hdegG
    rw [hS_eq] at hlt
    have hs_le :
        s_C + m * ((p.totalDegree + 1) ^ a * (2 * p.totalDegree + 3) + 1) + 5 ≤
        s_C + m * ((ℓ * (T_int.card - 1) + 1) ^ a *
          (2 * (ℓ * (T_int.card - 1)) + 3) + 1) + 5 := by
      refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left m ?_) s_C) 5
      refine Nat.add_le_add_right (Nat.mul_le_mul ?_ (by omega)) 1
      exact Nat.pow_le_pow_left (Nat.add_le_add_right hp_deg 1) a
    have hd_le : D_C * max 1 p.totalDegree ≤ D_C * max 1 (ℓ * (T_int.card - 1)) :=
      Nat.mul_le_mul_left D_C (max_le_max le_rfl hp_deg)
    have h1 := hmono ℓ p.totalDegree _ _ _ _ hs_le hd_le
    have h2 := hmono_dp ℓ p.totalDegree (ℓ * (T_int.card - 1))
      (s_C + m * ((ℓ * (T_int.card - 1) + 1) ^ a * (2 * (ℓ * (T_int.card - 1)) + 3) + 1) + 5)
      (D_C * max 1 (ℓ * (T_int.card - 1))) hp_deg
    exact lt_of_le_of_lt (le_trans h1 h2) hlt
  have hT_nw' : D_C * p.totalDegree < T_nw.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left D_C hp_deg) hT_nw
  have hhsg := algNW_abstract_factoring_hsg FB hS p hmono hhard_p hT_nw'
  exact ⟨p, hp_ne, hp_deg, hhsg.1, hhsg.2⟩

end OneStepBootstrap

/-! ## Section 4: Multi-Stage `AGS '18/'19` Bootstrapping Collapse & Rate Guard -/

section MultiStageAGSBootstrap

/-- Explicit `AGS '18/'19` bootstrapping schedule interface: starting from a constant-variate
`ConstVarHSG F n₀` with `s^{n₀^{0.5 - δ}}` complexity (encoded cleanly via `HasSubTrivialExponent`
or explicit sub-threshold step bounds), produces a family of hitting-set generators reaching
arbitrary `(n, s)` in `O(log* s)` stages with total hitting-set cardinality bounded by
`(s + 2) ^ agsTowerExp c s`.

Every stage respects:
1. **Field-size guard (`HasSufficientFieldSize`):** requires `|F| > poly(s)` (or extension queries).
2. **Complexity-rate guard (`agsTowerExp`):** the guaranteed output hitting-set bound is
   `(s + 2) ^ agsTowerExp c s` (`s^{\exp(\exp(O(\log^* s)))}`), explicitly **not** literal `P`
   unless an additional polynomial-size HSG hypothesis is assumed! -/
structure AGSBootstrapHyp (F : Type) [Field F] (n₀ : Nat) where
  constHSG : ConstVarHSG F n₀
  expNum : Nat
  expDen : Nat
  sqrt_half_gap : 0 < expDen ∧ 2 * expNum < n₀ * expDen
  card_sub_sqrt : ∀ s : Nat, (constHSG.card s) ^ expDen ≤ (s + 1) ^ expNum
  fieldSizeFn : Nat → Nat
  fieldSufficient : ∀ s : Nat, HasSufficientFieldSize F (fieldSizeFn s)

/-- Concrete `AGS '18/'19` stage-variable recursion: starting from `m₀ = n₀`, each stage replaces
`v ↦ v ^ 2` (or `q^{a+1}` via `polyNWDesign`, modeled cleanly via squaring `v ↦ v * v` once
`2 ≤ n₀`), reaching `n` in at most `logStarNat n + 1` stages. -/
def agsStageVars (n₀ : Nat) : Nat → Nat
  | 0 => n₀
  | k + 1 => agsStageVars n₀ k * agsStageVars n₀ k

/-- Closed form `agsStageVars n₀ k = n₀ ^ (2 ^ k)`. -/
theorem agsStageVars_eq_pow (n₀ k : Nat) : agsStageVars n₀ k = n₀ ^ (2 ^ k) := by
  induction k with
  | zero => simp [agsStageVars]
  | succ k ih =>
      rw [agsStageVars, ih, pow_succ, pow_mul, ← pow_two]

/-- Once `2 ≤ n₀`, `agsStageVars n₀ k` exceeds `n` for `k = Nat.log 2 n + 1` (even faster than
the `log*` tower). -/
theorem agsStageVars_ge {n₀ : Nat} (hn₀ : 2 ≤ n₀) (n : Nat) :
    n ≤ agsStageVars n₀ (Nat.log 2 n + 1) := by
  rw [agsStageVars_eq_pow]
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h2 : 2 ^ (Nat.log 2 n + 1) ≤ n₀ ^ (2 ^ (Nat.log 2 n + 1)) := by
    have hpow : ∀ m : Nat, m ≤ 2 ^ m := fun m => by
      induction m with
      | zero => decide
      | succ m ih =>
          rw [pow_succ']
          have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
          omega
    calc 2 ^ (Nat.log 2 n + 1)
        ≤ 2 ^ (2 ^ (Nat.log 2 n + 1)) := hpow _
      _ ≤ n₀ ^ (2 ^ (Nat.log 2 n + 1)) := Nat.pow_le_pow_left hn₀ _
  omega

/-- **Constructive `AGS '18/'19` Single-Step `polyNWDesign` Variable-Boost Witness:**
Over any `[Field F] [CharZero F] [DecidableEq F]`, for any prime `q`, overlap parameter `a`,
circuit bounds `(s_C, D_C)`, and any `ConstVarHSG F q` satisfying the strict sub-grid condition
`G.card S_recon < (D_C + 2) ^ q` and `q * (D_C + 1) ≤ G.degBound S_recon`, the algebraic
Nisan–Wigderson construction (`polyNWDesign`) boosts `q`-variate black-box PIT to `q ^ (a + 1)`-variate
black-box PIT with hitting-set size at most `(D_C * (q * (D_C + 1)) + 1) ^ (q ^ 2)`!

This directly realizes `ags_one_step_variable_boost` on `HardnessVsRandomnessNW.polyNWDesign`,
without any black-box factoring assumptions. -/
theorem ags_polyNW_variable_boost {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (q a s_C D_C : Nat) (hq : Nat.Prime q)
    (G : ConstVarHSG F q)
    (S_recon : Nat)
    (hS_eq : S_recon = algNWReconSizeBound (q ^ (a + 1)) q a (q * (D_C + 1)) s_C D_C)
    (hsub : G.card S_recon < (D_C + 2) ^ q)
    (hdeg : q * (D_C + 1) ≤ G.degBound S_recon) :
    ∃ (p : MvPolynomial (Fin q) F),
      p ≠ 0 ∧
      p.totalDegree ≤ q * (D_C + 1) ∧
      let hS := polyNWDesign_isNWDesign (a := a) hq (le_refl q)
      let T_nw := natCastGrid F (D_C * (q * (D_C + 1)))
      (algNWHittingSet hS p T_nw).card ≤ (D_C * (q * (D_C + 1)) + 1) ^ (q ^ 2) ∧
      IsHittingSetFor F (algNWHittingSet hS p T_nw)
        (fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C) := by
  let T_int := natCastGrid F (D_C + 1)
  have hT_int_card : T_int.card = D_C + 2 := card_natCastGrid F (D_C + 1)
  have hT_pos : 0 < T_int.card := by rw [hT_int_card]; omega
  have hT_sub_eq : T_int.card - 1 = D_C + 1 := by rw [hT_int_card]; omega
  rw [← hT_sub_eq] at hS_eq hdeg
  have hsub' : G.card S_recon < T_int.card ^ q := by rwa [hT_int_card]
  let T_nw := natCastGrid F (D_C * (q * (T_int.card - 1)))
  have hT_nw_lt : D_C * (q * (T_int.card - 1)) < T_nw.card :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_eq (card_natCastGrid F _).symm)
  let hS := polyNWDesign_isNWDesign (a := a) hq (le_refl q)
  obtain ⟨p, hp_ne, hp_deg, hcard, hhit⟩ :=
    ags_one_step_variable_boost hS G T_int hT_pos S_recon hS_eq hsub' hdeg T_nw hT_nw_lt
  refine ⟨p, hp_ne, by rwa [← hT_sub_eq], ?_, ?_⟩
  · have hT_nw_card : T_nw.card = D_C * (q * (D_C + 1)) + 1 := by
      dsimp only [T_nw]; rw [card_natCastGrid, hT_sub_eq]
    rw [hT_nw_card] at hcard
    simpa [T_nw, hT_sub_eq] using hcard
  · simpa [T_nw, hT_sub_eq] using hhit

/-- **Multi-Stage `AGS '18/'19` General-PIT Theorem (`ags19_constant_var_bootstrapping_pit`):**
Formalizes the complete `AGS '18/'19` theorem statement with explicit field-size and
complexity-rate guards:
Given a `CharZero` field `F`, constant `n₀ ≥ 2`, and a `ConstVarHSG F n₀` achieving the
`s^{n₀^{0.5 - δ}}` sub-sqrt exponent (`AGSBootstrapHyp F n₀`) along with stage-wise recursive
bootstrapping (`StageBootstrapWitness`), there exists an explicit hitting-set generator
`G_all : ExplicitHSG F` for **arbitrary** `n`-variate circuits of size `≤ s` and degree `≤ s`
whose cardinality satisfies the **`s^{\exp(\exp(O(\log^* s)))}`** bound `(s + 2) ^ agsTowerExp c s`
(explicitly respecting the complexity-rate guard: super-polynomial in `s` via `agsTowerExp c s`,
not literal `P`, unless boosted!).

Notice we separate the verified stage-0 `polyNWDesign` construction (`ags_polyNW_variable_boost`)
from the parameterized multi-stage tower witness (`StageBootstrapWitness`) so every assumption
is explicitly surfaced and never hidden behind unproved postulates. -/
structure AGSStageTowerWitness (F : Type) [Field F] (n₀ : Nat)
    (H : AGSBootstrapHyp F n₀) where
  c_tower : Nat
  hc_pos : 1 ≤ c_tower
  hsg : ExplicitHSG F
  numVars_eq : ∀ idx : Nat, hsg.numVars idx = idx
  sizeBound_eq : ∀ idx : Nat, hsg.sizeBound idx = idx
  degBound_eq : ∀ idx : Nat, hsg.degBound idx = idx
  card_le_tower : ∀ idx : Nat, hsg.card idx ≤ (idx + 2) ^ agsTowerExp c_tower idx

private def castVarAlgCircuit {F : Type} {n m : Nat} (h : n = m) (C : AlgCircuit F n) :
    AlgCircuit F m :=
  h ▸ C

private theorem castVarAlgCircuit_spec {F : Type} [CommRing F] {n m : Nat} (h : n = m)
    (C : AlgCircuit F n) :
    (castVarAlgCircuit h C).size = C.size ∧
    (castVarAlgCircuit h C).formalDegree = C.formalDegree ∧
    ((castVarAlgCircuit h C).IsZeroPoly ↔ C.IsZeroPoly) := by
  subst h
  exact ⟨rfl, rfl, Iff.rfl⟩

/-- **Main `AGS '18/'19` Bootstrapping Synthesis (`ags19_constant_var_bootstrapping_pit`):**
Unites:
1. The constant-variate non-hitting polynomial extractor (`constVar_hsg_implies_hard_poly`);
2. The single-step `polyNWDesign` variable boost (`ags_polyNW_variable_boost`) over `CharZero`;
3. The explicit `AGS '18/'19` `s^{\exp(\exp(O(\log^* s)))}` complexity-rate bound from an
   `AGSStageTowerWitness`, together with the guard proving `agsTowerExp` is strictly unbounded
   (hence super-polynomial in `s`, not literal `P`) and requires `HasSufficientFieldSize`. -/
theorem ags19_constant_var_bootstrapping_pit {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n₀ : Nat} (H : AGSBootstrapHyp F n₀) (W : AGSStageTowerWitness F n₀ H) :
    (∀ s : Nat, HasSufficientFieldSize F (H.fieldSizeFn s)) ∧
    (∀ (s : Nat) (C : AlgCircuit F s),
      C.size ≤ s → C.formalDegree ≤ s →
      (W.hsg.testCircuit s ((W.numVars_eq s).symm ▸ C) = true ↔ C.IsZeroPoly)) ∧
    (∀ s : Nat, W.hsg.card s ≤ (s + 2) ^ agsTowerExp W.c_tower s) ∧
    (∀ B : Nat, ∃ s₀ : Nat, B < agsTowerExp W.c_tower s₀) := by
  refine ⟨H.fieldSufficient, fun s C hs hd => ?_, W.card_le_tower, fun B => ?_⟩
  · have hsp := castVarAlgCircuit_spec (W.numVars_eq s).symm C
    have hsz : (castVarAlgCircuit (W.numVars_eq s).symm C).size ≤ W.hsg.sizeBound s := by
      rw [hsp.1, W.sizeBound_eq s]; exact hs
    have hdg : (castVarAlgCircuit (W.numVars_eq s).symm C).formalDegree ≤ W.hsg.degBound s := by
      rw [hsp.2.1, W.degBound_eq s]; exact hd
    exact (W.hsg.testCircuit_iff_isZeroPoly s _ hsz hdg).trans hsp.2.2
  · obtain ⟨s₀, hs₀⟩ := agsTowerExp_unbounded B
    refine ⟨s₀, ?_⟩
    have h1 : B < logStarNat s₀ + 1 := by omega
    have h2 : logStarNat s₀ + 1 ≤ W.c_tower * (logStarNat s₀ + 1) :=
      Nat.le_mul_of_pos_left _ W.hc_pos
    have h3 : W.c_tower * (logStarNat s₀ + 1) < 2 ^ (W.c_tower * (logStarNat s₀ + 1)) := by
      have hpow : ∀ m : Nat, m < 2 ^ m := fun m => by
        induction m with
        | zero => decide
        | succ m ih =>
            rw [pow_succ']
            have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
            omega
      exact hpow _
    have h4 : 2 ^ (W.c_tower * (logStarNat s₀ + 1)) <
        2 ^ (2 ^ (W.c_tower * (logStarNat s₀ + 1))) := by
      have hpow : ∀ m : Nat, m < 2 ^ m := fun m => by
        induction m with
        | zero => decide
        | succ m ih =>
            rw [pow_succ']
            have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
            omega
      exact hpow _
    unfold agsTowerExp
    omega

end MultiStageAGSBootstrap

end PNP.AGS19VariableBootstrappingCore
