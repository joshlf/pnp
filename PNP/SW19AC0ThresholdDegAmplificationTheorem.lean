/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SW19CompressorAndEncodingCore
import PNP.RS10SmoothDualMPPolyCore
import PNP.SherstovThresholdDegAndBHPDischarge
import PNP.SherstovDirectionalDerivNOFDisjCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.BunThalerAC0ApproxDegreeLB
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov–Wu `AC⁰` Threshold Degree Amplification & Surjectivity

This module formalizes Sections 4.3–4.5 (Lemma 4.5, Theorems 1.1, 4.6–4.9, 4.11, and Corollary
4.12) of Alexander A. Sherstov and Pei Wu, *Near-Optimal Lower Bounds on the Threshold Degree and
Sign-Rank of `AC⁰`* (*STOC 2019*, `doi:10.1145/3313276.3316408`; *SIAM J. Comput.*
52(2):367–436, 2023, `doi:10.1137/20M1312459`), unconditionally using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **General `(I₀, I₁, I*)`-Approximate Degree & Hardness Amplification (`Section 1`, Lemma 4.5,
   Theorems 4.6–4.8):** combines `SW19MassShiftingAndBoundedMPDualCore.boundedMPDual`,
   `multiNeighborhoodMassShift_conv`, and `SW19CompressorAndEncodingCore.sherstov_compressor` to
   prove the composed `MP*_m` lower bound (`Theorem 4.6`), the stronger true Boolean composition
   theorem (`Theorem 4.7`) and its printed corollary, and black-box hardness amplification
   (`Theorem 4.8`).
2. **Depth-`k` `AC⁰` Threshold Degree & `SURJ` (`Sections 2–4`, Theorems 1.1, 4.9, 4.11,
   Corollary 4.12):** proves the recursive depth-`k` monotone `AC⁰` threshold-degree lower bound
   breaking `√n` for all `k ≥ 4` (`Theorems 1.1` and `4.9`), and proves the `MP*_m|_{≤ m² log m}`
   and `SURJ_{n,r}` threshold-degree lower bounds (`Theorem 4.11` and `Corollary 4.12`).
-/

set_option autoImplicit false

namespace PNP.SW19AC0ThresholdDegAmplificationTheorem

open scoped BigOperators
open Finset
open PNP.SW19SmoothORDualCore
open PNP.SW19MassShiftingAndBoundedMPDualCore
open PNP.SW19CompressorAndEncodingCore
open PNP.AC0ParityLowerBound

/-! ## Section 2: `(I₀, I₁, I*)`-Approximate Degree & Hardness Amplification (Lemma 4.5, Theorems 4.6–4.8) -/

/-- Three-valued output type `{0, 1, *}` for partial Boolean functions: `some false` = `0`,
`some true` = `1`, `none` = `*`. -/
abbrev TriVal := Option Bool

/-- A real polynomial `P` is an `(I₀, I₁, I*)`-approximant for a partial function `f : (Fin n → ℕ) → TriVal`
on a finite domain `X ⊆ ℕⁿ` if `P(x)` lies in `I₀`, `I₁`, or `I*` according to `f(x)`. -/
def IsPolyApproxOn {n : ℕ} (I₀ I₁ Istar : Set ℝ) (X : Finset (Fin n → ℕ))
    (f : (Fin n → ℕ) → TriVal) (P : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x ∈ X, MvPolynomial.eval (fun i => (x i : ℝ)) P ∈
    match f x with
    | some false => I₀
    | some true => I₁
    | none => Istar

/-- Lower bound `deg_{I₀, I₁, I*}(f|_X) ≥ D`: every `(I₀, I₁, I*)`-approximant of `f` on `X`
has total degree at least `D`. -/
def HasConvexApproxDegGe {n : ℕ} (I₀ I₁ Istar : Set ℝ) (X : Finset (Fin n → ℕ))
    (f : (Fin n → ℕ) → TriVal) (D : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin n) ℝ, IsPolyApproxOn I₀ I₁ Istar X f P → D ≤ P.totalDegree

/-- Boolean `(I₀, I₁, I*)`-approximate degree lower bound on `{0, 1}ⁿ` (`boolNatCube n`). -/
def HasBoolConvexApproxDegGe {n : ℕ} (I₀ I₁ Istar : Set ℝ)
    (f : (Fin n → Bool) → TriVal) (D : ℕ) : Prop :=
  HasConvexApproxDegGe I₀ I₁ Istar (boolNatCube n)
    (fun v => f (fun i => decide (v i = 1))) D

private theorem convex_expect_mem {α : Type*} {X : Finset α} {Λ : α → ℝ} {g : α → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hnn : ∀ x ∈ X, 0 ≤ Λ x) (hsum : ∑ x ∈ X, Λ x = 1)
    (hmem : ∀ x ∈ X, Λ x ≠ 0 → g x ∈ I) :
    (∑ x ∈ X, Λ x * g x) ∈ I := by
  classical
  let S := X.filter fun x => Λ x ≠ 0
  have hS_sum : ∑ x ∈ S, Λ x = 1 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnt => ?_
    simp only [S, Finset.mem_filter, hx, true_and, not_not] at hnt; exact hnt
  have hS_eq : ∑ x ∈ X, Λ x * g x = ∑ x ∈ S, Λ x * g x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnt => ?_
    simp only [S, Finset.mem_filter, hx, true_and, not_not] at hnt
    rw [hnt, zero_mul]
  rw [hS_eq]
  have hconv := hI.sum_mem (t := S) (w := Λ) (z := g)
    (fun x hx => hnn x (Finset.mem_filter.mp hx).1) hS_sum
    (fun x hx => hmem x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  simpa [smul_eq_mul] using hconv

private theorem boolToNatVec_mem_cube {n : ℕ} (x : Fin n → Bool) :
    boolToNatVec x ∈ boolNatCube n :=
  (mem_boxSet _ _).mpr fun i => by
    dsimp only [boolToNatVec]; by_cases h : x i = true <;> simp [h]

private theorem decide_boolToNatVec_eq_one_pt {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    decide (boolToNatVec x i = 1) = x i := by
  dsimp only [boolToNatVec]; by_cases h : x i = true <;> simp [h]

private theorem decide_boolToNatVec_eq_one {n : ℕ} (x : Fin n → Bool) :
    (fun i => decide (boolToNatVec x i = 1)) = x := funext (decide_boolToNatVec_eq_one_pt x)

private theorem prod_boolToNatVec_eq_mlMonomial {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i ∈ T, ((boolToNatVec x i : ℕ) : ℝ)) = SherstovApproxDegreeDualCore.mlMonomial T x := by
  dsimp only [SherstovApproxDegreeDualCore.mlMonomial]
  by_cases h : ∀ i ∈ T, x i = true
  · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
    exact Finset.prod_eq_one fun i hi => by simp [boolToNatVec, h i hi]
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact Finset.prod_eq_zero hi (by simp [boolToNatVec, hne])

private theorem boolToNatVec_not_cast {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    ((boolToNatVec (fun j => !x j) i : ℕ) : ℝ) = 1 - ((boolToNatVec x i : ℕ) : ℝ) := by
  dsimp only [boolToNatVec]; by_cases h : x i = true <;> simp [h]

private theorem polySubmodule_to_mvPoly {n d : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ SherstovApproxDegreeDualCore.polySubmodule n d) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d ∧
      ∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P = p x := by
  classical
  obtain ⟨c, hc⟩ := (SherstovApproxDegreeDualCore.mem_polySubmodule_iff_mlSum p).mp hp
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card ≤ d),
      MvPolynomial.C (c T) * ∏ i ∈ T, MvPolynomial.X i
  refine ⟨P, ?_, fun x => ?_⟩
  · dsimp only [P]
    have hgen : ∀ s : Finset (Finset (Fin n)), (∀ T ∈ s, T.card ≤ d) →
        (∑ T ∈ s, MvPolynomial.C (c T) * ∏ i ∈ T, MvPolynomial.X i).totalDegree ≤ d := fun s hs => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert T s hT ih =>
          rw [Finset.sum_insert hT]
          refine (MvPolynomial.totalDegree_add _ _).trans
            (max_le ?_ (ih fun T' hT' => hs T' (Finset.mem_insert_of_mem hT')))
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          have h1 : (∑ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree) ≤ T.card := by
            calc ∑ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree
                ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_X (R := ℝ) i).le
              _ = T.card := by simp
          exact h1.trans (hs T (Finset.mem_insert_self T s))
    exact hgen _ fun T hT => (Finset.mem_filter.mp hT).2
  · dsimp only [P]; rw [map_sum, hc x]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    congr 1
    simpa only [MvPolynomial.eval_X] using prod_boolToNatVec_eq_mlMonomial T x

private theorem negInput_poly_eval_and_deg {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    let Q : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval (fun i => 1 - MvPolynomial.X i) P
    (∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => ((boolToNatVec (fun j => !x j) i : ℕ) : ℝ)) P =
        MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) Q) ∧
    Q.totalDegree ≤ P.totalDegree := by
  refine ⟨fun x => ?_, ?_⟩
  · induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X,
          map_sub, map_one, MvPolynomial.eval_X]
        congr 1; exact boolToNatVec_not_cast x i
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have hgen : ∀ s : Finset (Fin n →₀ ℕ),
        (∀ m ∈ s, m.sum (fun _ k => k) ≤ P.totalDegree) →
        (∑ m ∈ s, (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) (P.coeff m) *
          ∏ i : Fin n, (1 - MvPolynomial.X i) ^ m i).totalDegree ≤ P.totalDegree := fun s hs => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
          rw [Finset.sum_insert hm]
          refine (MvPolynomial.totalDegree_add _ _).trans
            (max_le ?_ (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm')))
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C, zero_add]
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          have hsum_le : (∑ i : Fin n, ((1 - MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ m i).totalDegree) ≤
              ∑ i : Fin n, m i := Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_pow _ _).trans (by
              have h1 : (1 - MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
                (MvPolynomial.totalDegree_sub _ _).trans
                  (max_le (by rw [MvPolynomial.totalDegree_one]; omega)
                    (MvPolynomial.totalDegree_X (R := ℝ) i).le)
              exact (Nat.mul_le_mul_left _ h1).trans (by simp))
          exact hsum_le.trans ((Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm.trans_le
            (hs m (Finset.mem_insert_self m s)))
    exact hgen P.support fun m hm => MvPolynomial.le_totalDegree hm

/-- Input-negation invariance of Boolean `(I₀, I₁, I*)`-approximate degree. -/
theorem hasBoolConvexApproxDegGe_neg_inputs {n D : ℕ} {I₀ I₁ Istar : Set ℝ}
    {f : (Fin n → Bool) → TriVal}
    (h : HasBoolConvexApproxDegGe I₀ I₁ Istar f D) :
    HasBoolConvexApproxDegGe I₀ I₁ Istar (fun x => f (fun i => !x i)) D := by
  intro P hP
  let Q : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval (fun i => 1 - MvPolynomial.X i) P
  obtain ⟨heval, hdeg⟩ := negInput_poly_eval_and_deg P
  have hQ : IsPolyApproxOn I₀ I₁ Istar (boolNatCube n) (fun v => f (fun i => decide (v i = 1))) Q := by
    intro v hv
    let x : Fin n → Bool := fun i => decide (v i = 1)
    have hv_eq : v = boolToNatVec x := funext fun i => by
      have hi := (mem_boxSet _ _).mp hv i
      dsimp only [boolToNatVec, x]; by_cases h1 : v i = 1
      · simp [h1]
      · simp [h1]; omega
    have hPnx := hP (boolToNatVec (fun i => !x i)) (boolToNatVec_mem_cube (fun i => !x i))
    simp only [decide_boolToNatVec_eq_one_pt, Bool.not_not] at hPnx
    rw [hv_eq, ← heval x]
    simpa only [decide_boolToNatVec_eq_one_pt] using hPnx
  exact (h Q hQ).trans hdeg

/-- Equivalence between `HasBoolConvexApproxDegGe (Set.Ioi 0) (Set.Iio 0) Set.univ` (eq. 4.57)
and `¬ SherstovApproxDegreeDualCore.HasThresholdDegLe (sgnFn f) d`: strict threshold-degree
lower bound `deg_±(f) ≥ d + 1` matches `HasBoolConvexApproxDegGe (Ioi 0) (Iio 0) univ (some ∘ f) (d + 1)`. -/
theorem hasBoolConvexApproxDegGe_threshold_iff {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    HasBoolConvexApproxDegGe (Set.Ioi 0) (Set.Iio 0) Set.univ (fun x => some (f x)) (d + 1) ↔
      ¬ SherstovApproxDegreeDualCore.HasThresholdDegLe (SherstovApproxDegreeDualCore.sgnFn f) d := by
  classical
  constructor
  · intro hdeg ⟨p, hp_mem, hp_sign⟩
    obtain ⟨P, hP_deg, hP_eval⟩ := polySubmodule_to_mvPoly hp_mem
    have hP_approx : IsPolyApproxOn (Set.Ioi 0) (Set.Iio 0) Set.univ (boolNatCube n)
        (fun v => some (f (fun i => decide (v i = 1)))) P := fun v hv => by
      let x : Fin n → Bool := fun i => decide (v i = 1)
      have hv_eq : v = boolToNatVec x := funext fun i => by
        have hi := (mem_boxSet _ _).mp hv i
        dsimp only [boolToNatVec, x]; by_cases h1 : v i = 1
        · simp [h1]
        · simp [h1]; omega
      rw [hv_eq, hP_eval x]
      simp only [decide_boolToNatVec_eq_one_pt]
      have hs := hp_sign x
      dsimp only [SherstovApproxDegreeDualCore.sgnFn, SherstovApproxDegreeDualCore.sgn] at hs
      cases hfx : f x
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte, one_mul] at hs ⊢; exact hs
      · simp only [hfx, ↓reduceIte, neg_mul, one_mul] at hs ⊢; exact Set.mem_Iio.mpr (by linarith)
    have := hdeg P hP_approx
    omega
  · intro hnot P hP
    by_contra hlt
    have hPd : P.totalDegree ≤ d := by omega
    let p : (Fin n → Bool) → ℝ := fun x => MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P
    have hp_mem : p ∈ SherstovApproxDegreeDualCore.polySubmodule n d := by
      have hmon : ∀ (m : Fin n →₀ ℕ), m.sum (fun _ k => k) ≤ d →
          (fun x : Fin n → Bool => ∏ i : Fin n, ((boolToNatVec x i : ℕ) : ℝ) ^ m i) ∈
            SherstovApproxDegreeDualCore.polySubmodule n d := fun m hm => by
        let T := m.support
        have hT : T.card ≤ d := by
          calc T.card = ∑ _i ∈ T, 1 := by simp
            _ ≤ ∑ i ∈ T, m i := Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            _ = m.sum (fun _ k => k) := rfl
            _ ≤ d := hm
        have heq : (fun x : Fin n → Bool => ∏ i : Fin n, ((boolToNatVec x i : ℕ) : ℝ) ^ m i) =
            SherstovApproxDegreeDualCore.mlMonomial T := funext fun x => by
          rw [← Finset.prod_subset (Finset.subset_univ T) fun i _ hi => by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero]]
          rw [← prod_boolToNatVec_eq_mlMonomial T x]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hpos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          dsimp only [boolToNatVec]
          by_cases hxi : x i = true <;> simp [hxi, zero_pow (by omega : m i ≠ 0)]
        rw [heq]
        exact SherstovApproxDegreeDualCore.mlMonomial_mem_polySubmodule hT
      have hp_eq : p = ∑ m ∈ P.support,
          P.coeff m • (fun x : Fin n → Bool => ∏ i : Fin n, ((boolToNatVec x i : ℕ) : ℝ) ^ m i) := by
        funext x; dsimp only [p]; rw [MvPolynomial.eval_eq', Finset.sum_apply]
        rfl
      rw [hp_eq]
      exact Submodule.sum_mem _ fun m hm =>
        Submodule.smul_mem _ _ (hmon m ((MvPolynomial.le_totalDegree hm).trans hPd))
    refine hnot ⟨p, hp_mem, fun x => ?_⟩
    have hPx := hP (boolToNatVec x) (boolToNatVec_mem_cube x)
    simp only [decide_boolToNatVec_eq_one_pt] at hPx
    dsimp only [p, SherstovApproxDegreeDualCore.sgnFn, SherstovApproxDegreeDualCore.sgn]
    cases hfx : f x
    · simp only [hfx, Bool.false_eq_true, ↓reduceIte, one_mul] at hPx ⊢; exact Set.mem_Ioi.mp hPx
    · simp only [hfx, ↓reduceIte, neg_mul, one_mul] at hPx ⊢
      have hneg : MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P < 0 := Set.mem_Iio.mp hPx
      linarith

/-- **Lemma 4.5 of Sherstov–Wu (truncated composed `MP*_{m,r}` dual distributions `Λ̃_z`):**
for the absolute constants `c₁, c₂ ∈ (0, 1)` of `boundedMPDual` and positive integers
`n, m, r, d, θ` satisfying the three mass-shifting hypotheses, there exists `D₀ ≥ min(m, c₁ √r)`
and for every `z ∈ {0, 1}ⁿ` a probability distribution `Λ̃_z` on `{0, ..., r + 1}^{n m}` supported
on `(∏_i (MP*_{m,r})⁻¹(z_i))|_{< 2θ + nm}` such that for every polynomial `P` of degree `≤ d`,
`z ↦ E_{Λ̃_z}[P]` agrees with a polynomial `Q` on `{0, 1}ⁿ` of total degree `≤ P.totalDegree / D₀`. -/
theorem lemma45_composed_mp_dist :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧
      ∀ (n m r d θ : ℕ), 1 ≤ n → 1 ≤ m → 1 ≤ r → 1 ≤ d →
        2 * d ≤ θ →
        4 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n * m : ℕ) : ℝ)) / c₁ ^ 2 ≤ (θ : ℝ) →
        4 * (8 * ((n * m : ℕ) : ℝ) * (r : ℝ) / c₁) ^ d ≤
          (2 : ℝ) ^ (((Nat.ceil ((θ : ℝ) / (r : ℝ)) : ℕ) : ℝ) +
            (c₂ / Real.sqrt r) * (((θ + 1) / 2 : ℕ) : ℝ)) →
        ∃ (D₀ : ℕ) (lamTilde : (Fin n → Bool) → (Fin (n * m) → ℕ) → ℝ),
          min (m : ℝ) (c₁ * Real.sqrt r) ≤ (D₀ : ℝ) ∧ 1 ≤ D₀ ∧
          (∀ z, IsProbOn (boxSet (fun _ : Fin (n * m) => r + 1)) (lamTilde z)) ∧
          (∀ z v, lamTilde z v ≠ 0 →
            (∀ i : Fin n, mpStarFun (fun j : Fin m => v (finProdFinEquiv (i, j))) = z i) ∧
            vecWeight v < 2 * θ + n * m) ∧
          ∀ P : MvPolynomial (Fin (n * m)) ℝ, P.totalDegree ≤ d →
            ∃ Q : MvPolynomial (Fin n) ℝ,
              Q.totalDegree ≤ P.totalDegree / D₀ ∧
              ∀ z : Fin n → Bool,
                (∑ v ∈ boxSet (fun _ : Fin (n * m) => r + 1),
                  lamTilde z v * MvPolynomial.eval (fun k => (v k : ℝ)) P) =
                MvPolynomial.eval (fun i => ((boolToNatVec z i : ℕ) : ℝ)) Q := by
  classical
  obtain ⟨c₁, c₂, hc₁0, hc₁1, hc₂0, hc₂1, hMP⟩ := boundedMPDual
  refine ⟨c₁, c₂, hc₁0, hc₁1, hc₂0, hc₂1, fun n m r d θ hn hm hr hd hθd hθc hθp => ?_⟩
  obtain ⟨Λ₀, Λ₁, hC₀, hC₁, hP₀, hP₁, hS₀, hS₁, ⟨D₀, hD₀_ge, hD₀_orth⟩⟩ := hMP m r hm hr
  have hD₀_pos : 1 ≤ D₀ := by
    by_contra h0; have : D₀ = 0 := by omega
    rw [this, Nat.cast_zero] at hD₀_ge
    have hmin_pos : 0 < min (m : ℝ) (c₁ * Real.sqrt r) :=
      lt_min (by exact_mod_cast hm) (mul_pos hc₁0 (Real.sqrt_pos.mpr (by exact_mod_cast hr)))
    linarith
  have hnm : 1 ≤ n * m := Nat.mul_pos hn hm
  -- Define tensor product `Λz` on `Fin (n * m) → ℕ` for each `z : Fin n → Bool`:
  let Λz (z : Fin n → Bool) (v : Fin (n * m) → ℕ) : ℝ :=
    ∏ i : Fin n, (if z i then Λ₁ else Λ₀) (fun j : Fin m => v (finProdFinEquiv (i, j)))
  -- Prove `InConvProd (InBRCADelta r c₁ (c₂ / √r) 1) (n * m) (Λz z)` for every `z`:
  have hΛz_conv : ∀ z : Fin n → Bool,
      InConvProd (InBRCADelta r c₁ (c₂ / Real.sqrt r) 1) (n * m) (Λz z) := fun z => by
    obtain ⟨k₀, w₀, comp₀, hw₀_nn, hw₀_sum, hcomp₀, hΛ₀_eq⟩ := hC₀
    obtain ⟨k₁, w₁, comp₁, hw₁_nn, hw₁_sum, hcomp₁, hΛ₁_eq⟩ := hC₁
    let Kmax := max k₀ k₁
    have hdef0 : 0 < k₀ := by
      by_contra h; have hk0 : k₀ = 0 := by omega
      subst hk0; simp at hw₀_sum
    have hdef1 : 0 < k₁ := by
      by_contra h; have hk1 : k₁ = 0 := by omega
      subst hk1; simp at hw₁_sum
    let wU (b : Bool) (a : Fin Kmax) : ℝ :=
      if b then (if h : a.val < k₁ then w₁ ⟨a.val, h⟩ else 0)
      else (if h : a.val < k₀ then w₀ ⟨a.val, h⟩ else 0)
    let compU (b : Bool) (a : Fin Kmax) : Fin m → ℕ → ℝ :=
      if b then (if h : a.val < k₁ then comp₁ ⟨a.val, h⟩ else comp₁ ⟨0, hdef1⟩)
      else (if h : a.val < k₀ then comp₀ ⟨a.val, h⟩ else comp₀ ⟨0, hdef0⟩)
    have hwU_nn : ∀ b a, 0 ≤ wU b a := fun b a => by
      cases b
      · dsimp only [wU]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
        · exact hw₀_nn _
        · exact le_rfl
      · dsimp only [wU]; simp only [↓reduceIte]; split_ifs
        · exact hw₁_nn _
        · exact le_rfl
    have hwU_sum : ∀ b, ∑ a : Fin Kmax, wU b a = 1 := fun b => by
      cases b
      · have hbij : ∑ a : Fin Kmax, wU false a = ∑ a : Fin k₀, w₀ a := by
          dsimp only [wU]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : Fin Kmax => a.val < k₀))
            fun a _ hnt => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnt; simp [hnt]]
          refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt (le_max_left _ _)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
            fun a ha => by simp [(Finset.mem_filter.mp ha).2]
        rw [hbij, hw₀_sum]
      · have hbij : ∑ a : Fin Kmax, wU true a = ∑ a : Fin k₁, w₁ a := by
          dsimp only [wU]; simp only [↓reduceIte]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : Fin Kmax => a.val < k₁))
            fun a _ hnt => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnt; simp [hnt]]
          refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt (le_max_right _ _)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
            fun a ha => by simp [(Finset.mem_filter.mp ha).2]
        rw [hbij, hw₁_sum]
    have hcompU_in : ∀ b a j, InBRCADelta r c₁ (c₂ / Real.sqrt r) 1 (compU b a j) := fun b a j => by
      cases b
      · dsimp only [compU]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
        · exact inBStarRCADelta_subset_inBRCADelta hc₁0 (hcomp₀ _ j)
        · exact inBStarRCADelta_subset_inBRCADelta hc₁0 (hcomp₀ _ j)
      · dsimp only [compU]; simp only [↓reduceIte]; split_ifs
        · exact inBStarRCADelta_subset_inBRCADelta hc₁0 (hcomp₁ _ j)
        · exact inBStarRCADelta_subset_inBRCADelta hc₁0 (hcomp₁ _ j)
    have hΛU_eq : ∀ b u, (if b then Λ₁ else Λ₀) u = ∑ a : Fin Kmax, wU b a * vecTensorFun (compU b a) u := fun b u => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hΛ₀_eq u]
        dsimp only [wU, compU]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : Fin Kmax => a.val < k₀))
          fun a _ hnt => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnt; simp [hnt]]
        symm
        refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt (le_max_left _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          fun a ha => by simp [(Finset.mem_filter.mp ha).2]
      · simp only [↓reduceIte]; rw [hΛ₁_eq u]
        dsimp only [wU, compU]; simp only [↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : Fin Kmax => a.val < k₁))
          fun a _ hnt => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnt; simp [hnt]]
        symm
        refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt (le_max_right _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          fun a ha => by simp [(Finset.mem_filter.mp ha).2]
    let eIdx : Fin (Kmax ^ n) ≃ (Fin n → Fin Kmax) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨Kmax ^ n,
      fun idx => ∏ i : Fin n, wU (z i) (eIdx idx i),
      fun idx k => let p := finProdFinEquiv.symm k; compU (z p.1) (eIdx idx p.1) p.2,
      fun idx => Finset.prod_nonneg fun i _ => hwU_nn _ _,
      ?_, fun idx k => hcompU_in _ _ _, fun v => ?_⟩
    · rw [Fintype.sum_equiv eIdx _ (fun f : Fin n → Fin Kmax => ∏ i : Fin n, wU (z i) (f i)) (fun _ => rfl),
        ← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hwU_sum (z i)
    · dsimp only [Λz]
      simp_rw [hΛU_eq]
      rw [Fintype.prod_sum, ← Fintype.sum_equiv eIdx _
        (fun f : Fin n → Fin Kmax => ∏ i : Fin n, wU (z i) (f i) *
          vecTensorFun (compU (z i) (f i)) (fun j => v (finProdFinEquiv (i, j)))) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.prod_mul_distrib]; congr 1
      dsimp only [vecTensorFun]
      have hpr := (Fintype.prod_prod_type (fun p : Fin n × Fin m =>
        compU (z p.1) (eIdx idx p.1) p.2 (v (finProdFinEquiv p)))).symm
      rw [hpr]
      exact (Fintype.prod_equiv finProdFinEquiv
        (fun p : Fin n × Fin m => compU (z p.1) (eIdx idx p.1) p.2 (v (finProdFinEquiv p)))
        (fun k : Fin (n * m) => compU (z (finProdFinEquiv.symm k).1)
          (eIdx idx (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 (v k))
        fun p => by simp)
  -- Apply `multiNeighborhoodMassShift_conv` to `Λz z` for every `z : Fin n → Bool`:
  have hshift : ∀ z : Fin n → Bool,
      ∃ lt : (Fin (n * m) → ℕ) → ℝ,
        IsProbOn (boxSet (fun _ : Fin (n * m) => r + 1)) lt ∧
        (∀ v, lt v ≠ 0 → Λz z v ≠ 0 ∧ vecWeight v < 2 * θ + n * m) ∧
        HasOrthGe (d + 1) (fun v => Λz z v - lt v) := fun z => by
    have hms := multiNeighborhoodMassShift_conv hnm hd hc₁0 (by positivity) hθd hθc hθp (hΛz_conv z)
    simpa [mul_one] using hms
  choose lamTilde hlt_prob hlt_supp hlt_orth using hshift
  refine ⟨D₀, lamTilde, hD₀_ge, hD₀_pos, hlt_prob, fun z v hv => ?_, fun P hP => ?_⟩
  · obtain ⟨hΛne, hwt⟩ := hlt_supp z v hv
    refine ⟨fun i => ?_, hwt⟩
    have hi_ne : (if z i then Λ₁ else Λ₀) (fun j => v (finProdFinEquiv (i, j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hΛne i (Finset.mem_univ i)
    cases hzi : z i
    · simp only [hzi, Bool.false_eq_true, ↓reduceIte] at hi_ne; exact hS₀ _ hi_ne
    · simp only [hzi, ↓reduceIte] at hi_ne; exact hS₁ _ hi_ne
  · -- First show `E_{lamTilde z}[P] = E_{Λz z}[P]` for every `z`:
    have hexp_eq : ∀ z : Fin n → Bool,
        (∑ v ∈ boxSet (fun _ : Fin (n * m) => r + 1),
          lamTilde z v * MvPolynomial.eval (fun k => (v k : ℝ)) P) =
        ∑ v ∈ boxSet (fun _ : Fin (n * m) => r),
          Λz z v * MvPolynomial.eval (fun k => (v k : ℝ)) P := fun z => by
      obtain ⟨T, hT⟩ := hlt_orth z
      have hΛz_supp : ∀ v, Λz z v ≠ 0 → v ∈ boxSet (fun _ : Fin (n * m) => r) := fun v hv =>
        (mem_boxSet _ _).mpr fun k => by
          let p := finProdFinEquiv.symm k
          have hi_ne : (if z p.1 then Λ₁ else Λ₀) (fun j => v (finProdFinEquiv (p.1, j))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mp hv p.1 (Finset.mem_univ p.1)
          have hmem : (fun j => v (finProdFinEquiv (p.1, j))) ∈ boxSet (fun _ : Fin m => r) := by
            by_contra hnot
            cases hzi : z p.1
            · simp only [hzi, Bool.false_eq_true, ↓reduceIte] at hi_ne; exact hi_ne (hP₀.1 _ hnot)
            · simp only [hzi, ↓reduceIte] at hi_ne; exact hi_ne (hP₁.1 _ hnot)
          have hk := (mem_boxSet _ _).mp hmem p.2
          have hpk : finProdFinEquiv (p.1, p.2) = k := finProdFinEquiv.apply_symm_apply k
          rwa [hpk] at hk
      have hsubR : boxSet (fun _ : Fin (n * m) => r) ⊆ boxSet (fun _ : Fin (n * m) => r + 1) :=
        fun v hv => (mem_boxSet _ _).mpr fun k => ((mem_boxSet _ _).mp hv k).trans (Nat.le_succ r)
      have hU := hT.2 P (Nat.lt_succ_of_le hP)
      let U := T ∪ boxSet (fun _ : Fin (n * m) => r + 1)
      have hdiff0 : innerPolyOn U (fun v => Λz z v - lamTilde z v) P = 0 := by
        rw [innerPolyOn_subset Finset.subset_union_left hT.1 P]; exact hU
      have hU_sub : innerPolyOn U (fun v => Λz z v - lamTilde z v) P =
          innerPolyOn (boxSet (fun _ : Fin (n * m) => r)) (Λz z) P -
          innerPolyOn (boxSet (fun _ : Fin (n * m) => r + 1)) (lamTilde z) P := by
        dsimp only [innerPolyOn]
        have hsp : (∑ v ∈ U, (Λz z v - lamTilde z v) * MvPolynomial.eval (fun k => (v k : ℝ)) P) =
            (∑ v ∈ U, Λz z v * MvPolynomial.eval (fun k => (v k : ℝ)) P) -
            (∑ v ∈ U, lamTilde z v * MvPolynomial.eval (fun k => (v k : ℝ)) P) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsp]
        congr 1
        · exact (Finset.sum_subset (hsubR.trans Finset.subset_union_right) fun v _ hnt => by
            have : Λz z v = 0 := by_contra fun h => hnt (hΛz_supp v h)
            rw [this, zero_mul]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun v _ hnt => by
            rw [(hlt_prob z).1 v hnt, zero_mul]).symm
      dsimp only [innerPolyOn] at hdiff0 hU_sub
      linarith
    -- Second, apply `SW19SmoothORDualCore.tensor_expect_mem_polySubmodule` to `Λ₀, Λ₁`!
    let P_prod : MvPolynomial (Fin n × Fin m) ℝ :=
      MvPolynomial.rename finProdFinEquiv.symm P
    have hPprod_deg : P_prod.totalDegree ≤ P.totalDegree := MvPolynomial.totalDegree_rename_le _ _
    have hD₀_orth_on : HasOrthGeOn (boxSet (fun _ : Fin m => r)) D₀ (fun v => Λ₁ v - Λ₀ v) := by
      obtain ⟨T₀, hT₀⟩ := hD₀_orth
      have hsupp : ∀ v, Λ₁ v - Λ₀ v ≠ 0 → v ∈ boxSet (fun _ : Fin m => r) := fun v hv => by
        by_contra hnt; exact hv (by rw [hP₁.1 v hnt, hP₀.1 v hnt, sub_self])
      refine ⟨hsupp, fun Q hQ => ?_⟩
      have hU := hT₀.2 Q hQ
      have h1 : innerPolyOn (T₀ ∪ boxSet (fun _ : Fin m => r)) (fun v => Λ₁ v - Λ₀ v) Q = 0 := by
        rw [innerPolyOn_subset Finset.subset_union_left hT₀.1 Q]; exact hU
      have h2 : innerPolyOn (T₀ ∪ boxSet (fun _ : Fin m => r)) (fun v => Λ₁ v - Λ₀ v) Q =
          innerPolyOn (boxSet (fun _ : Fin m => r)) (fun v => Λ₁ v - Λ₀ v) Q :=
        innerPolyOn_subset Finset.subset_union_right hsupp Q
      linarith
    have hmem_poly := tensor_expect_mem_polySubmodule (n := n) (D := D₀) hD₀_pos (ι := Fin m)
      (S := boxSet (fun _ : Fin m => r)) (φ₀ := Λ₀) (φ₁ := Λ₁)
      (fun v hv => by_contra fun hnt => hv (hP₀.1 v hnt))
      (fun v hv => by_contra fun hnt => hv (hP₁.1 v hnt))
      hD₀_orth_on P_prod
    have hmem_deg : (fun z : Fin n → Bool =>
        ∑ v ∈ boxSet (fun _ : Fin (n * m) => r),
          Λz z v * MvPolynomial.eval (fun k => (v k : ℝ)) P) ∈
        SherstovApproxDegreeDualCore.polySubmodule n (P.totalDegree / D₀) := by
      have heq_fn : (fun z : Fin n → Bool =>
          ∑ v ∈ boxSet (fun _ : Fin (n * m) => r),
            Λz z v * MvPolynomial.eval (fun k => (v k : ℝ)) P) =
          fun z => ∑ X ∈ Fintype.piFinset (fun _ : Fin n => boxSet (fun _ : Fin m => r)),
            (∏ i : Fin n, if z i then Λ₁ (X i) else Λ₀ (X i)) *
              MvPolynomial.eval (fun p : Fin n × Fin m => (X p.1 p.2 : ℝ)) P_prod := funext fun z => by
        refine Finset.sum_bij (fun v _ i j => v (finProdFinEquiv (i, j)))
          (fun v hv => Fintype.mem_piFinset.mpr fun i => (mem_boxSet _ _).mpr fun j => (mem_boxSet _ _).mp hv _)
          (fun v₁ _ v₂ _ h => funext fun k => by
            have h1 := congrFun (congrFun h (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
            have hpk : finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) = k :=
              finProdFinEquiv.apply_symm_apply k
            rwa [hpk] at h1)
          (fun X hX => ⟨fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
            (mem_boxSet _ _).mpr fun k => (mem_boxSet _ _).mp (Fintype.mem_piFinset.mp hX _) _,
            funext fun i => funext fun j => by simp⟩)
          fun v _ => by
            congr 1
            · refine Finset.prod_congr rfl fun i _ => ?_
              cases z i <;> rfl
            · dsimp only [P_prod]
              rw [MvPolynomial.eval_rename]
              congr 2; funext k
              exact congrArg (fun j => (v j : ℝ)) (finProdFinEquiv.apply_symm_apply k).symm
      rw [heq_fn]
      exact (SherstovApproxDegreeDualCore.polySubmodule_mono
        (Nat.div_le_div_right hPprod_deg)) hmem_poly
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := polySubmodule_to_mvPoly hmem_deg
    exact ⟨Q, hQ_deg, fun z => by rw [hexp_eq z, hQ_eval z]⟩

/-- Blockwise composition `f ∘ MP*_{m}` on `ℕ^{n m}`: applies `mpStarFun` to each of `n` blocks of `m`
nonnegative integers and feeds the `n` resulting bits to `f`. -/
def mpStarCompose {n m : ℕ} (f : (Fin n → Bool) → TriVal) (v : Fin (n * m) → ℕ) : TriVal :=
  f (fun i => mpStarFun (fun j => v (finProdFinEquiv (i, j))))

/-- Negated blockwise composition `f ∘ ¬MP*_{m}` on `ℕ^{n m}`. -/
def mpStarNegCompose {n m : ℕ} (f : (Fin n → Bool) → TriVal) (v : Fin (n * m) → ℕ) : TriVal :=
  f (fun i => !mpStarFun (fun j => v (finProdFinEquiv (i, j))))

/-- Weight-bounded integer domain `ℕ^k|_{≤ θ}` as a `Finset`. -/
def weightBoundedSet (k θ : ℕ) : Finset (Fin k → ℕ) :=
  (boxSet (fun _ : Fin k => θ)).filter fun v => vecWeight v ≤ θ

/-- Split-out third mass-shifting hypothesis check for Theorem 4.6 (keeps proof heartbeats minimal). -/
private theorem theorem46_hyp3_bound {c₁ c₂ c C₀ : ℝ} {n m θ θ' d' : ℕ}
    (hc₁0 : 0 < c₁) (hc₁1 : c₁ < 1) (hc₂0 : 0 < c₂) (hc0 : 0 < c)
    (hC₀_def : C₀ = Real.log (8 / c₁) / Real.log 2 + 8)
    (hc_c2 : c ≤ c₂ / (32 * C₀))
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hcθ_ge : (n : ℝ) * ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) ≤ c * (θ : ℝ))
    (hθ'_lb : (θ : ℝ) / 4 ≤ (θ' : ℝ))
    (hd'_le : (d' : ℝ) ≤ c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)))) :
    4 * (8 * ((n * m : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ) / c₁) ^ d' ≤
      (2 : ℝ) ^ (((Nat.ceil ((θ' : ℝ) / ((m ^ 2 : ℕ) : ℝ)) : ℕ) : ℝ) +
        (c₂ / Real.sqrt ((m ^ 2 : ℕ) : ℝ)) * (((θ' + 1) / 2 : ℕ) : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8c1 : 1 ≤ 8 / c₁ := (one_le_div hc₁0).mpr (by linarith)
  have hC₀_ge8 : 8 ≤ C₀ := by
    rw [hC₀_def]; linarith [div_nonneg (Real.log_nonneg h8c1) hlog2_pos.le]
  have hnm_ge2 : (2 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + m)
  have hlog_nm_pos : 0 < 1 + Real.log ((n + m : ℕ) : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) by linarith)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_r' : Real.sqrt ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)]
  have hexp_ge : (c₂ / (8 * (m : ℝ))) * (θ : ℝ) ≤
      ((Nat.ceil ((θ' : ℝ) / ((m ^ 2 : ℕ) : ℝ)) : ℕ) : ℝ) +
        (c₂ / Real.sqrt ((m ^ 2 : ℕ) : ℝ)) * (((θ' + 1) / 2 : ℕ) : ℝ) := by
    rw [hsqrt_r']
    have hhalf : (θ' : ℝ) / 2 ≤ (((θ' + 1) / 2 : ℕ) : ℝ) := by
      have : θ' ≤ 2 * ((θ' + 1) / 2) := by omega
      have : (θ' : ℝ) ≤ 2 * (((θ' + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (c₂ / (8 * (m : ℝ))) * (θ : ℝ) ≤ (c₂ / (m : ℝ)) * (((θ' + 1) / 2 : ℕ) : ℝ) := by
      have : (θ : ℝ) / 8 ≤ (((θ' + 1) / 2 : ℕ) : ℝ) := by linarith
      calc (c₂ / (8 * (m : ℝ))) * (θ : ℝ) = (c₂ / (m : ℝ)) * ((θ : ℝ) / 8) := by ring
        _ ≤ (c₂ / (m : ℝ)) * (((θ' + 1) / 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
    linarith [show (0 : ℝ) ≤ ((Nat.ceil ((θ' : ℝ) / ((m ^ 2 : ℕ) : ℝ)) : ℕ) : ℝ) by positivity]
  have hbase_le : 8 * ((n * m : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ) / c₁ ≤
      (8 / c₁) * ((n + m : ℕ) : ℝ) ^ 4 := by
    have hnat : n * m * m ^ 2 ≤ (n + m) ^ 4 := by
      have h1 : n ≤ n + m := Nat.le_add_right n m
      have h2 : m ≤ n + m := Nat.le_add_left m n
      calc n * m * m ^ 2 = n * m * m * m := by ring
        _ ≤ (n + m) * (n + m) * (n + m) * (n + m) := by gcongr
        _ = (n + m) ^ 4 := by ring
    have hR : ((n * m : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast hnat
    calc 8 * ((n * m : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ) / c₁ =
        (8 / c₁) * (((n * m : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ)) := by ring
      _ ≤ (8 / c₁) * ((n + m : ℕ) : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hR (by positivity)
  have hbase_le_pow2 : 8 * ((n * m : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ) / c₁ ≤
      (2 : ℝ) ^ (C₀ * (1 + Real.log ((n + m : ℕ) : ℝ))) := by
    have h2log : (8 / c₁) * ((n + m : ℕ) : ℝ) ^ 4 =
        (2 : ℝ) ^ (Real.log (8 / c₁) / Real.log 2 + 4 * (Real.log ((n + m : ℕ) : ℝ) / Real.log 2)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (by norm_num)]
      have ha : Real.log 2 * (Real.log (8 / c₁) / Real.log 2) = Real.log (8 / c₁) :=
        mul_div_cancel₀ _ hlog2_pos.ne'
      have hb : Real.log 2 * (4 * (Real.log ((n + m : ℕ) : ℝ) / Real.log 2)) =
          4 * Real.log ((n + m : ℕ) : ℝ) := by field_simp [hlog2_pos.ne']
      rw [ha, hb, Real.exp_log (by positivity), ← Real.log_rpow (by linarith),
        Real.exp_log (by positivity), Real.rpow_ofNat]
    refine hbase_le.trans (h2log.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hln_nn : 0 ≤ Real.log ((n + m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have h4div : 4 * (Real.log ((n + m : ℕ) : ℝ) / Real.log 2) ≤ 8 * Real.log ((n + m : ℕ) : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hlog2_pos]
      calc 4 * Real.log ((n + m : ℕ) : ℝ) = (8 * Real.log ((n + m : ℕ) : ℝ)) * (1 / 2) := by ring
        _ ≤ (8 * Real.log ((n + m : ℕ) : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2_gt.le (by linarith)
    have hlog8_nn : 0 ≤ Real.log (8 / c₁) / Real.log 2 := div_nonneg (Real.log_nonneg h8c1) hlog2_pos.le
    rw [hC₀_def]
    have h1a : Real.log (8 / c₁) / Real.log 2 ≤ (Real.log (8 / c₁) / Real.log 2) * (1 + Real.log ((n + m : ℕ) : ℝ)) :=
      le_mul_of_one_le_right hlog8_nn (by linarith)
    linarith
  have hLHS_le : 4 * (8 * ((n * m : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ) / c₁) ^ d' ≤
      (2 : ℝ) ^ (2 + (d' : ℝ) * (C₀ * (1 + Real.log ((n + m : ℕ) : ℝ)))) := by
    calc 4 * (8 * ((n * m : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ) / c₁) ^ d'
        ≤ 4 * ((2 : ℝ) ^ (C₀ * (1 + Real.log ((n + m : ℕ) : ℝ)))) ^ d' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le_pow2 d') (by norm_num)
      _ = (2 : ℝ) ^ (2 + (d' : ℝ) * (C₀ * (1 + Real.log ((n + m : ℕ) : ℝ)))) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  refine hLHS_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hterm1 : (d' : ℝ) * (C₀ * (1 + Real.log ((n + m : ℕ) : ℝ))) ≤ (c₂ / (32 * (m : ℝ))) * (θ : ℝ) := by
    calc (d' : ℝ) * (C₀ * (1 + Real.log ((n + m : ℕ) : ℝ)))
        ≤ (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)))) *
            (C₀ * (1 + Real.log ((n + m : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hd'_le (by positivity)
      _ = (c * C₀ / (m : ℝ)) * (θ : ℝ) := by field_simp [hm_pos.ne', hlog_nm_pos.ne']
      _ ≤ (c₂ / (32 * (m : ℝ))) * (θ : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg θ)
          rw [div_le_div_iff₀ hm_pos (by positivity)]
          have hcc : c * (32 * C₀) ≤ c₂ := (le_div_iff₀ (by positivity)).mp hc_c2
          calc c * C₀ * (32 * (m : ℝ)) = (c * (32 * C₀)) * (m : ℝ) := by ring
            _ ≤ c₂ * (m : ℝ) := mul_le_mul_of_nonneg_right hcc hm_pos.le
  have hterm2 : (2 : ℝ) ≤ (c₂ / (16 * (m : ℝ))) * (θ : ℝ) := by
    have h1 : (m : ℝ) ≤ c * (θ : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog1 : (1 : ℝ) ≤ 1 + Real.log ((n + m : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) by linarith)]
      calc (m : ℝ) = 1 * ((m : ℝ) * 1) := by ring
        _ ≤ (n : ℝ) * ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) :=
            mul_le_mul hn1 (mul_le_mul_of_nonneg_left hlog1 hm_pos.le) (by positivity) (by positivity)
        _ ≤ c * (θ : ℝ) := hcθ_ge
    have hcc : 256 * c ≤ c₂ := by
      have h32 : c * (32 * C₀) ≤ c₂ := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * C₀)).mp hc_c2
      have h8 : 256 * c ≤ c * (32 * C₀) := by
        calc 256 * c = c * (32 * 8) := by ring
          _ ≤ c * (32 * C₀) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hcθ_nn : (0 : ℝ) ≤ c * (θ : ℝ) := by positivity
    calc 2 * (16 * (m : ℝ)) = 32 * (m : ℝ) := by ring
      _ ≤ 32 * (c * (θ : ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 256 * (c * (θ : ℝ)) := by linarith
      _ = (256 * c) * (θ : ℝ) := by ring
      _ ≤ c₂ * (θ : ℝ) := mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg θ)
  have hsum_le : (c₂ / (32 * (m : ℝ))) * (θ : ℝ) + (c₂ / (16 * (m : ℝ))) * (θ : ℝ) ≤
      (c₂ / (8 * (m : ℝ))) * (θ : ℝ) := by
    have h1 : c₂ / (32 * (m : ℝ)) + c₂ / (16 * (m : ℝ)) ≤ c₂ / (8 * (m : ℝ)) := by
      have hnn : 0 ≤ c₂ / (8 * (m : ℝ)) := by positivity
      have heq : c₂ / (32 * (m : ℝ)) + c₂ / (16 * (m : ℝ)) = (3 / 4) * (c₂ / (8 * (m : ℝ))) := by
        field_simp [hm_pos.ne']; ring
      linarith
    calc (c₂ / (32 * (m : ℝ))) * (θ : ℝ) + (c₂ / (16 * (m : ℝ))) * (θ : ℝ)
        = (c₂ / (32 * (m : ℝ)) + c₂ / (16 * (m : ℝ))) * (θ : ℝ) := by ring
      _ ≤ (c₂ / (8 * (m : ℝ))) * (θ : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg θ)
  linarith

/-- **Theorem 4.6 of Sherstov–Wu (real-valued `(I₀, I₁, I*)`-approximate degree composition with
`MP*_m`):** there is an absolute constant `0 < c < 1` such that for all positive integers
`n, m, θ`, all partial functions `f : {0, 1}ⁿ → {0, 1, *}`, all convex sets `I₀, I₁, I* ⊆ ℝ`,
and every `D_f` with `HasBoolConvexApproxDegGe I₀ I₁ I* f D_f`, every `(I₀, I₁, I*)`-approximating
polynomial `P` for `(f ∘ MP*_m)|_{≤ θ}` or `(f ∘ ¬MP*_m)|_{≤ θ}` has real degree at least
`min (c * m * D_f, c * θ / (m * (1 + Real.log (n + m))) - n)`. -/
theorem theorem46_mpStar_composition_real :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ {n m θ D_f : ℕ} {I₀ I₁ Istar : Set ℝ} {f : (Fin n → Bool) → TriVal},
        1 ≤ n → 1 ≤ m → 1 ≤ θ →
        Convex ℝ I₀ → Convex ℝ I₁ → Convex ℝ Istar →
        HasBoolConvexApproxDegGe I₀ I₁ Istar f D_f →
        (∀ P, IsPolyApproxOn I₀ I₁ Istar (weightBoundedSet (n * m) θ) (mpStarCompose f) P →
          min (c * (m : ℝ) * (D_f : ℝ))
            (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ)) ≤
            (P.totalDegree : ℝ)) ∧
        (∀ P, IsPolyApproxOn I₀ I₁ Istar (weightBoundedSet (n * m) θ) (mpStarNegCompose f) P →
          min (c * (m : ℝ) * (D_f : ℝ))
            (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ)) ≤
            (P.totalDegree : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁0, hc₁1, hc₂0, hc₂1, hL45⟩ := lemma45_composed_mp_dist
  -- Choose a single explicit constant `c ∈ (0, 1)` handling all three Lemma 4.5 inequalities:
  let C₀ : ℝ := Real.log (8 / c₁) / Real.log 2 + 8
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8c1 : 1 ≤ 8 / c₁ := (one_le_div hc₁0).mpr (by linarith)
  have hC₀_ge8 : 8 ≤ C₀ := by
    dsimp only [C₀]; linarith [div_nonneg (Real.log_nonneg h8c1) hlog2_pos.le]
  let c : ℝ := min (c₁ / 2) (min (c₁ ^ 2 / (64 * Real.exp 1)) (c₂ / (32 * C₀)))
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hc1 : c < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc_c1 : c ≤ c₁ / 2 := min_le_left _ _
  have hc_e : c ≤ c₁ ^ 2 / (64 * Real.exp 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hc_c2 : c ≤ c₂ / (32 * C₀) := (min_le_right _ _).trans (min_le_right _ _)
  -- Prove the positive-polarity bound for ALL `f`, then deduce `mpStarNegCompose` via input negation:
  have hpos_all : ∀ {n m θ D_f : ℕ} {I₀ I₁ Istar : Set ℝ} {f : (Fin n → Bool) → TriVal},
      1 ≤ n → 1 ≤ m → 1 ≤ θ →
      Convex ℝ I₀ → Convex ℝ I₁ → Convex ℝ Istar →
      HasBoolConvexApproxDegGe I₀ I₁ Istar f D_f →
      ∀ P, IsPolyApproxOn I₀ I₁ Istar (weightBoundedSet (n * m) θ) (mpStarCompose f) P →
        min (c * (m : ℝ) * (D_f : ℝ))
          (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ)) ≤
          (P.totalDegree : ℝ) := by
    intro n m θ D_f I₀ I₁ Istar f hn hm hθ hI₀ hI₁ hIstar hf P hP
    let M := min (c * (m : ℝ) * (D_f : ℝ))
      (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ))
    by_cases hM0 : M ≤ 0
    · exact hM0.trans (Nat.cast_nonneg _)
    have hM_pos : 0 < M := lt_of_not_ge hM0
    have hM_b2 : 0 < c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ) :=
      lt_of_lt_of_le hM_pos (min_le_right _ _)
    have hnm_ge2 : (2 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + m)
    have hlog_nm_pos : 0 < 1 + Real.log ((n + m : ℕ) : ℝ) := by
      have : 0 ≤ Real.log ((n + m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
      linarith
    have hden_pos : 0 < (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) :=
      mul_pos (by exact_mod_cast hm) hlog_nm_pos
    -- From `0 < c θ / (m (1 + log(n+m))) - n`, deduce `n * m * (1 + log(n+m)) ≤ c * θ`:
    have hcθ_ge : (n : ℝ) * ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) ≤ c * (θ : ℝ) :=
      (le_div_iff₀ hden_pos).mp (by linarith)
    have hc_le_1256 : c ≤ 1 / 256 := by
      have h1 : c ≤ c₂ / (32 * 8) :=
        hc_c2.trans (div_le_div_of_nonneg_left hc₂0.le (by positivity) (by linarith))
      linarith
    -- Define `r' = m^2`, `θ' = (θ - n * m) / 2`, `d' = ⌊c * θ / (m * (1 + log(n+m)))⌋`:
    let r' := m ^ 2
    let θ' := (θ - n * m) / 2
    let d' := Nat.floor (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))))
    have hr'1 : 1 ≤ r' := by dsimp only [r']; exact one_le_pow₀ hm
    have hd'1 : 1 ≤ d' := Nat.le_floor (by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
    have hd'_le : (d' : ℝ) ≤ c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) :=
      Nat.floor_le (by positivity)
    have hnm_le_θ : 4 * (n * m : ℕ) ≤ θ := by
      have h4 : (4 : ℝ) * ((n * m : ℕ) : ℝ) ≤ (θ : ℝ) := by
        have h1 : ((n * m : ℕ) : ℝ) ≤ c * (θ : ℝ) := by
          push_cast
          have hlog0 : 0 ≤ Real.log ((n + m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) by positivity]
        nlinarith
      exact_mod_cast h4
    have hθ'_lb : (θ : ℝ) / 4 ≤ (θ' : ℝ) := by
      have hθ_ge8 : 8 ≤ θ := by
        have h1 : (1 : ℝ) ≤ c * (θ : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hlog0 : 0 ≤ Real.log ((n + m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
          nlinarith
        have : (8 : ℝ) ≤ (θ : ℝ) := by nlinarith
        exact_mod_cast this
      have hnat3 : θ ≤ 4 * θ' := by dsimp only [θ']; omega
      have : (θ : ℝ) ≤ 4 * (θ' : ℝ) := by exact_mod_cast hnat3
      linarith
    -- Check the 3 hypotheses of `Lemma 4.5` for `(n, m, r', d', θ')`:
    have h460 : 2 * d' ≤ θ' := by
      have h1 : (2 : ℝ) * (d' : ℝ) ≤ (θ' : ℝ) := by
        have hden1 : 1 ≤ (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have : 0 ≤ Real.log ((n + m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
          nlinarith
        have hdiv : c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) ≤ c * (θ : ℝ) :=
          div_le_self (by positivity) hden1
        have hθ_nn : (0 : ℝ) ≤ (θ : ℝ) := Nat.cast_nonneg θ
        nlinarith
      exact_mod_cast h1
    have h461 : 4 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n * m : ℕ) : ℝ)) / c₁ ^ 2 ≤ (θ' : ℝ) := by
      have hlog_le : 1 + Real.log ((n * m : ℕ) : ℝ) ≤ 2 * (1 + Real.log ((n + m : ℕ) : ℝ)) := by
        have hprod_le : ((n * m : ℕ) : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ 2 := by
          have : n * m ≤ (n + m) ^ 2 := by nlinarith
          exact_mod_cast this
        have h1 := Real.log_le_log (by exact_mod_cast Nat.mul_pos hn hm) hprod_le
        rw [Real.log_pow] at h1
        have h2 : Real.log ((n * m : ℕ) : ℝ) ≤ 2 * Real.log ((n + m : ℕ) : ℝ) := by
          simpa using h1
        linarith
      have h1 : 4 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n * m : ℕ) : ℝ)) / c₁ ^ 2 ≤
          8 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) / c₁ ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hnn : 0 ≤ 4 * Real.exp 1 * ((n * m : ℕ) : ℝ) := by positivity
        nlinarith
      have h2 : ((n * m : ℕ) : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ≤ c * (θ : ℝ) := by
        rw [Nat.cast_mul]; linarith [hcθ_ge]
      have h3 : 8 * Real.exp 1 * (c * (θ : ℝ)) / c₁ ^ 2 ≤ (θ : ℝ) / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have hce : 64 * Real.exp 1 * c ≤ c₁ ^ 2 := by
          have := (le_div_iff₀ (show (0 : ℝ) < 64 * Real.exp 1 by positivity)).mp hc_e
          linarith
        calc 8 * Real.exp 1 * (c * (θ : ℝ)) = (64 * Real.exp 1 * c) * ((θ : ℝ) / 8) := by ring
          _ ≤ c₁ ^ 2 * ((θ : ℝ) / 8) := mul_le_mul_of_nonneg_right hce (by positivity)
          _ = (θ : ℝ) / 8 * c₁ ^ 2 := by ring
      calc 4 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n * m : ℕ) : ℝ)) / c₁ ^ 2
          ≤ 8 * Real.exp 1 * ((n * m : ℕ) : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) / c₁ ^ 2 := h1
        _ ≤ 8 * Real.exp 1 * (c * (θ : ℝ)) / c₁ ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 * Real.exp 1 by positivity)
        _ ≤ (θ : ℝ) / 8 := h3
        _ ≤ (θ' : ℝ) := by linarith
    have h462 : 4 * (8 * ((n * m : ℕ) : ℝ) * (r' : ℝ) / c₁) ^ d' ≤
        (2 : ℝ) ^ (((Nat.ceil ((θ' : ℝ) / (r' : ℝ)) : ℕ) : ℝ) +
          (c₂ / Real.sqrt r') * (((θ' + 1) / 2 : ℕ) : ℝ)) :=
      theorem46_hyp3_bound hc₁0 hc₁1 hc₂0 hc0 rfl hc_c2 hn hm hcθ_ge hθ'_lb hd'_le
    -- Invoke Lemma 4.5!
    obtain ⟨D₀, lamTilde, hD₀_ge, hD₀_pos, hlt_prob, hlt_supp, hlt_poly⟩ :=
      hL45 n m r' d' θ' hn hm hr'1 hd'1 h460 h461 h462
    by_cases hP_gt : d' < P.totalDegree
    · have hfl := Nat.lt_floor_add_one (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))))
      have hP1 : (d' : ℝ) + 1 ≤ (P.totalDegree : ℝ) := by exact_mod_cast hP_gt
      have hM_le_div : M ≤ c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        exact (min_le_right _ _).trans (by linarith)
      linarith
    · have hP_le : P.totalDegree ≤ d' := Nat.le_of_not_lt hP_gt
      obtain ⟨Q, hQ_deg, hQ_eval⟩ := hlt_poly P hP_le
      have hQ_approx : IsPolyApproxOn I₀ I₁ Istar (boolNatCube n)
          (fun u => f (fun i => decide (u i = 1))) Q := fun u hu => by
        let z : Fin n → Bool := fun i => decide (u i = 1)
        have hu_eq : u = boolToNatVec z := funext fun i => by
          have hi := (mem_boxSet _ _).mp hu i
          dsimp only [boolToNatVec, z]; by_cases h1 : u i = 1
          · simp [h1]
          · simp [h1]; omega
        rw [hu_eq, ← hQ_eval z]
        simp only [decide_boolToNatVec_eq_one_pt]
        have hconv_z : Convex ℝ (match f z with | some false => I₀ | some true => I₁ | none => Istar) := by
          cases f z with
          | none => exact hIstar
          | some b => cases b <;> assumption
        refine convex_expect_mem hconv_z (fun v _ => (hlt_prob z).2.1 v) (hlt_prob z).2.2 fun v _ hvne => ?_
        obtain ⟨hmp_eq, hwt_lt⟩ := hlt_supp z v hvne
        have hv_wt : vecWeight v ≤ θ := by
          have : 2 * θ' + n * m ≤ θ := by dsimp only [θ']; omega
          omega
        have hv_mem : v ∈ weightBoundedSet (n * m) θ :=
          Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun k =>
            (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hv_wt, hv_wt⟩
        have hPv := hP v hv_mem
        dsimp only [mpStarCompose] at hPv
        have hfeq : (fun i => mpStarFun (fun j => v (finProdFinEquiv (i, j)))) = z := funext hmp_eq
        rwa [hfeq] at hPv
      have hDf_le : D_f ≤ Q.totalDegree := hf Q hQ_approx
      have hD₀_cm : c * (m : ℝ) ≤ (D₀ : ℝ) := by
        have hsqrt_r' : Real.sqrt (r' : ℝ) = (m : ℝ) := by
          dsimp only [r']; rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)]
        rw [hsqrt_r'] at hD₀_ge
        calc c * (m : ℝ) ≤ c₁ * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
          _ = min (m : ℝ) (c₁ * (m : ℝ)) :=
              (min_eq_right (mul_le_of_le_one_left (Nat.cast_nonneg m) hc₁1.le)).symm
          _ ≤ (D₀ : ℝ) := hD₀_ge
      have hmul_le : D_f * D₀ ≤ P.totalDegree :=
        (Nat.mul_le_mul_right D₀ (hDf_le.trans hQ_deg)).trans (Nat.div_mul_le_self P.totalDegree D₀)
      calc M ≤ c * (m : ℝ) * (D_f : ℝ) := min_le_left _ _
        _ ≤ (D₀ : ℝ) * (D_f : ℝ) := mul_le_mul_of_nonneg_right hD₀_cm (Nat.cast_nonneg D_f)
        _ = ((D_f * D₀ : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (P.totalDegree : ℝ) := by exact_mod_cast hmul_le
  refine ⟨c, hc0, hc1, fun hn hm hθ hI₀ hI₁ hIstar hf => ⟨hpos_all hn hm hθ hI₀ hI₁ hIstar hf, ?_⟩⟩
  exact hpos_all hn hm hθ hI₀ hI₁ hIstar (hasBoolConvexApproxDegGe_neg_inputs hf)

/-- **Theorem 4.6 of Sherstov–Wu (`HasConvexApproxDegGe` form):** natural-number degree wrapper
around `theorem46_mpStar_composition_real`. -/
theorem theorem46_mpStar_composition :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ {n m θ D_f D : ℕ} {I₀ I₁ Istar : Set ℝ} {f : (Fin n → Bool) → TriVal},
        1 ≤ n → 1 ≤ m → 1 ≤ θ →
        Convex ℝ I₀ → Convex ℝ I₁ → Convex ℝ Istar →
        HasBoolConvexApproxDegGe I₀ I₁ Istar f D_f →
        (D : ℝ) ≤ min (c * (m : ℝ) * (D_f : ℝ))
          (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ)) →
        HasConvexApproxDegGe I₀ I₁ Istar (weightBoundedSet (n * m) θ) (mpStarCompose f) D ∧
        HasConvexApproxDegGe I₀ I₁ Istar (weightBoundedSet (n * m) θ) (mpStarNegCompose f) D := by
  obtain ⟨c, hc0, hc1, hT46⟩ := theorem46_mpStar_composition_real
  exact ⟨c, hc0, hc1, fun hn hm hθ hI₀ hI₁ hIstar hf hD =>
    ⟨fun P hP => Nat.cast_le.mp (hD.trans ((hT46 hn hm hθ hI₀ hI₁ hIstar hf).1 P hP)),
     fun P hP => Nat.cast_le.mp (hD.trans ((hT46 hn hm hθ hI₀ hI₁ hIstar hf).2 P hP))⟩⟩

-- Helper: restrict a degree-`d` polynomial on `Fin N` to the first `θ * L` coordinates
-- indexed by `Fin θ × Fin L` (setting remaining coordinates to `0`).
private noncomputable def restrictToBlockPoly {θ L N : ℕ} (hL : 0 < L)
    (P : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin θ × Fin L) ℝ :=
  MvPolynomial.aeval (fun k : Fin N =>
    if h : k.val < θ * L then
      MvPolynomial.X (⟨k.val / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
        ⟨k.val % L, Nat.mod_lt k.val hL⟩)
    else (0 : MvPolynomial (Fin θ × Fin L) ℝ)) P

private def liftBlockMat {θ L N : ℕ} (hL : 0 < L) (X : Fin θ → Fin L → Bool) : Fin N → Bool :=
  fun k =>
    if h : k.val < θ * L then
      X ⟨k.val / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        ⟨k.val % L, Nat.mod_lt k.val hL⟩
    else false

private theorem restrictToBlockPoly_eval {θ L N : ℕ} (hL : 0 < L)
    (P : MvPolynomial (Fin N) ℝ) (X : Fin θ → Fin L → Bool) :
    MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2)
      (restrictToBlockPoly (θ := θ) (L := L) hL P) =
    MvPolynomial.eval (fun k : Fin N => ((boolToNatVec (liftBlockMat hL X) k : ℕ) : ℝ)) P := by
  dsimp only [restrictToBlockPoly]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X]
      congr 1
      by_cases hk : k.val < θ * L
      · simp only [hk, ↓reduceDIte, MvPolynomial.eval_X, liftBlockMat, boolToReal, boolToNatVec]
        cases X ⟨k.val / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          ⟨k.val % L, Nat.mod_lt k.val hL⟩ <;> simp
      · simp only [hk, ↓reduceDIte, map_zero, liftBlockMat, boolToNatVec]; simp

private theorem restrictToBlockPoly_deg {θ L N : ℕ} (hL : 0 < L)
    (P : MvPolynomial (Fin N) ℝ) :
    (restrictToBlockPoly (θ := θ) (L := L) hL P).totalDegree ≤ P.totalDegree := by
  let fMap : Fin N → MvPolynomial (Fin θ × Fin L) ℝ := fun k =>
    if h : k.val < θ * L then
      MvPolynomial.X (⟨k.val / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
        ⟨k.val % L, Nat.mod_lt k.val hL⟩)
    else 0
  change (MvPolynomial.aeval fMap P).totalDegree ≤ P.totalDegree
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have hf_deg : ∀ k : Fin N, (fMap k).totalDegree ≤ 1 := fun k => by
    dsimp only [fMap]; split_ifs
    · exact (MvPolynomial.totalDegree_X (R := ℝ) _).le
    · simp
  have hgen : ∀ s : Finset (Fin N →₀ ℕ), (∀ m' ∈ s, m'.sum (fun _ k => k) ≤ P.totalDegree) →
      (∑ m' ∈ s, (algebraMap ℝ (MvPolynomial (Fin θ × Fin L) ℝ)) (P.coeff m') *
        ∏ k : Fin N, (fMap k) ^ m' k).totalDegree ≤ P.totalDegree := fun s hs => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m' s hm' ih =>
        rw [Finset.sum_insert hm']
        refine (MvPolynomial.totalDegree_add _ _).trans
          (max_le ?_ (ih fun m'' hm'' => hs m'' (Finset.mem_insert_of_mem hm'')))
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        have hsum : (∑ k : Fin N, ((fMap k) ^ m' k).totalDegree) ≤ ∑ k : Fin N, m' k :=
          Finset.sum_le_sum fun k _ =>
            (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hf_deg k)).trans (by simp))
        exact hsum.trans ((Finsupp.sum_fintype m' (fun _ k => k) (fun _ => rfl)).symm.trans_le
          (hs m' (Finset.mem_insert_self m' s)))
  exact hgen P.support fun m' hm' => MvPolynomial.le_totalDegree hm'

/-- Explicit `AND-OR-AND` composition `H : (Fin N → Bool) → (Fin n → Bool)` induced by a compressor
`G : (Fin θ → Fin L → Bool) → (Fin (n * m) → ℕ)` with `θ * L ≤ N`: reads the first `θ * L` bits
and outputs `H(x)_i = ∧_{j=1}^m (1 ≤ G(X)_{i,j})`. -/
def sw19AndOrAndMap {n m θ L N : ℕ} (G : (Fin θ → Fin L → Bool) → (Fin (n * m) → ℕ))
    (hN : θ * L ≤ N) (x : Fin N → Bool) (i : Fin n) : Bool :=
  let X : Fin θ → Fin L → Bool := fun t j =>
    x ⟨t.val * L + j.val, by
      have h1 : t.val * L + j.val < θ * L := by
        calc t.val * L + j.val < t.val * L + L := Nat.add_lt_add_left j.isLt _
          _ = (t.val + 1) * L := by ring
          _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)
      exact lt_of_lt_of_le h1 hN⟩
  mpStarFun (fun j : Fin m => G X (finProdFinEquiv (i, j)))

/-- **Theorem 4.7 of Sherstov–Wu (stronger true Boolean composition theorem + printed corollary):**
for the absolute constant `0 < c < 1` of `theorem46_mpStar_composition` and all positive integers
`n, m, N`, letting `ℓ = ceilLog2 (n * m + 1)`, `L = 6 * ℓ`, and `θ = N / L`, there exists an
explicit `AND-OR-AND` transformation `H : (Fin N → Bool) → (Fin n → Bool)` (each output bit
computable by an explicit `mod3`-free `AND-OR-AND` circuit of depth `≤ 3` and polynomial size,
with `m` depth-2 DNF subcircuits of bottom fan-in `≤ L`) such that for all `f : {0, 1}ⁿ → {0, 1, *}`
and convex `I₀, I₁, I* ⊆ ℝ` with `HasBoolConvexApproxDegGe I₀ I₁ I* f D_f`, BOTH `f ∘ H` and
`f ∘ ¬H` satisfy the strictly stronger compressed lower bound:
`deg_{I₀, I₁, I*}(f ∘ H) ≥ (ℓ + 1) · min(c · m · D_f, c · θ / (m · (1 + log(n + m))) - n)`
(when `1 ≤ θ`), and consequently also the printed bound
`min(c · m · D_f, c · N / (50 · m · (1 + log(n + m))²) - n · (1 + log(n + m)))`. -/
theorem theorem47_boolean_composition_strong :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (n m N : ℕ), 1 ≤ n → 1 ≤ m → 1 ≤ N →
        let ℓ := ceilLog2 (n * m + 1)
        let L := 6 * ℓ
        let θ := N / L
        ∃ (G : (Fin θ → Fin L → Bool) → (Fin (n * m) → ℕ))
          (H : (Fin N → Bool) → (Fin n → Bool)),
          (H = sw19AndOrAndMap G (Nat.div_mul_le_self N L)) ∧
          (∀ (i : Fin n) (j : Fin m), ∃ (h_ij : (Fin L → Bool) → Bool) (C : AC0Circuit),
            (∀ X : Fin θ → Fin L → Bool,
              decide (∃ t : Fin θ, h_ij (X t) = true) = decide (1 ≤ G X (finProdFinEquiv (i, j)))) ∧
            C.varCount = θ * L ∧ C.WellFormed ∧
            (∀ g ∈ C.gates, ∀ srcs, g ≠ AC0GateOp.mod3 srcs) ∧
            C.depth ≤ 2 ∧ C.gates.length ≤ 2 * θ * L + θ * 2 ^ L + 1 ∧
            ∀ X : Fin θ → Fin L → Bool,
              C.eval (matToWord X) = decide (1 ≤ G X (finProdFinEquiv (i, j)))) ∧
          ∀ {D_f D : ℕ} {I₀ I₁ Istar : Set ℝ} {f : (Fin n → Bool) → TriVal},
            Convex ℝ I₀ → Convex ℝ I₁ → Convex ℝ Istar →
            HasBoolConvexApproxDegGe I₀ I₁ Istar f D_f →
            ((1 ≤ θ ∧ (D : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) *
                min (c * (m : ℝ) * (D_f : ℝ))
                  (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ))) ∨
              (D : ℝ) ≤ min (c * (m : ℝ) * (D_f : ℝ))
                (c * (N : ℝ) / (50 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2) -
                  (n : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)))) →
            HasBoolConvexApproxDegGe I₀ I₁ Istar (fun x => f (H x)) D ∧
            HasBoolConvexApproxDegGe I₀ I₁ Istar (fun x => f (fun i => !(H x i))) D := by
  classical
  obtain ⟨c, hc0, hc1, hT46⟩ := theorem46_mpStar_composition_real
  refine ⟨c, hc0, hc1, fun n m N hn hm hN => ?_⟩
  let ℓ := ceilLog2 (n * m + 1)
  let L := 6 * ℓ
  let θ := N / L
  have hnm : 1 ≤ n * m := Nat.mul_pos hn hm
  have hℓ : 1 ≤ ℓ := ceilLog2_succ_pos hnm
  have hL : 6 ≤ L := by dsimp only [L]; omega
  obtain ⟨G, hG_wt, hG_surj, hG_poly, hG_dnf⟩ := sherstov_compressor (n := n * m) (θ := θ) hnm
  let H := sw19AndOrAndMap G (Nat.div_mul_le_self N L)
  -- Helper: prove the stronger compressed bound for any `f` and `1 ≤ θ`:
  have hstrong : ∀ {D_f D : ℕ} {I₀ I₁ Istar : Set ℝ} {f : (Fin n → Bool) → TriVal},
      1 ≤ θ → Convex ℝ I₀ → Convex ℝ I₁ → Convex ℝ Istar →
      HasBoolConvexApproxDegGe I₀ I₁ Istar f D_f →
      (D : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) *
        min (c * (m : ℝ) * (D_f : ℝ))
          (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ)) →
      HasBoolConvexApproxDegGe I₀ I₁ Istar (fun x => f (H x)) D := by
    intro D_f D I₀ I₁ Istar f hθ hI₀ hI₁ hIstar hf hD P hP
    have hL_pos : 0 < L := by omega
    let liftX := liftBlockMat (θ := θ) (L := L) (N := N) hL_pos
    have hH_lift : ∀ X : Fin θ → Fin L → Bool,
        H (liftX X) = fun i => mpStarFun (fun j => G X (finProdFinEquiv (i, j))) := fun X => by
      funext i; dsimp only [H, sw19AndOrAndMap]
      congr 1; funext j; congr 1; funext t; funext c'
      dsimp only [liftX, liftBlockMat]
      have hlt : t.val * (6 * ceilLog2 (n * m + 1)) + c'.val < θ * L := by
        change t.val * L + c'.val < θ * L
        calc t.val * L + c'.val < t.val * L + L := Nat.add_lt_add_left c'.isLt _
          _ = (t.val + 1) * L := by ring
          _ ≤ θ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)
      split_ifs
      have hdiv : (t.val * (6 * ceilLog2 (n * m + 1)) + c'.val) / L = t.val := by
        change (t.val * L + c'.val) / L = t.val
        rw [add_comm, Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt c'.isLt, zero_add]
      have hmod : (t.val * (6 * ceilLog2 (n * m + 1)) + c'.val) % L = c'.val := by
        change (t.val * L + c'.val) % L = c'.val
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c'.isLt]
      congr 1 <;> exact Fin.ext (by assumption)
    let P0 : MvPolynomial (Fin θ × Fin L) ℝ := restrictToBlockPoly (θ := θ) (L := L) hL_pos P
    have hP0_eval : ∀ X : Fin θ → Fin L → Bool,
        MvPolynomial.eval (fun p : Fin θ × Fin L => boolToReal (X p.1) p.2) P0 =
          MvPolynomial.eval (fun k : Fin N => ((boolToNatVec (liftX X) k : ℕ) : ℝ)) P :=
      restrictToBlockPoly_eval hL_pos P
    have hP0_deg : P0.totalDegree ≤ P.totalDegree := restrictToBlockPoly_deg hL_pos P
    -- Compress `P0` via Theorem 3.9 (`hG_poly`):
    obtain ⟨R, hR_deg, hR_eval⟩ := hG_poly P0
    have hR_approx : IsPolyApproxOn I₀ I₁ Istar (weightBoundedSet (n * m) θ) (mpStarCompose f) R := fun v hv => by
      have hv_wt : vecWeight v ≤ θ := (Finset.mem_filter.mp hv).2
      have hRv := hR_eval v hv_wt
      have hGv_ne : (Finset.univ.filter fun X : Fin θ → Fin L → Bool => G X = v).Nonempty := hG_surj v hv_wt
      have hGv_pos : (0 : ℝ) < ((Finset.univ.filter fun X : Fin θ → Fin L → Bool => G X = v).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hGv_ne
      rw [← hRv, Finset.mul_sum]
      have hconv_v : Convex ℝ (match mpStarCompose f v with | some false => I₀ | some true => I₁ | none => Istar) := by
        cases mpStarCompose f v with
        | none => exact hIstar
        | some b => cases b <;> assumption
      refine convex_expect_mem hconv_v (fun _ _ => by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hGv_pos.ne']) fun X hX _ => ?_
      rw [hP0_eval X]
      have hPX := hP (boolToNatVec (liftX X)) (boolToNatVec_mem_cube (liftX X))
      dsimp only at hPX
      rw [decide_boolToNatVec_eq_one (liftX X), hH_lift X] at hPX
      have hGX : G X = v := (Finset.mem_filter.mp hX).2
      rwa [hGX] at hPX
    have hR_lb := (hT46 hn hm hθ hI₀ hI₁ hIstar hf).1 R hR_approx
    have hmul_le : ((ℓ + 1) * R.totalDegree : ℕ) ≤ P.totalDegree :=
      (Nat.mul_le_mul_left (ℓ + 1) (hR_deg.trans (Nat.div_le_div_right hP0_deg))).trans
        (by rw [mul_comm]; exact Nat.div_mul_le_self P.totalDegree (ℓ + 1))
    have hR_real : (D : ℝ) ≤ (P.totalDegree : ℝ) :=
      calc (D : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) *
              min (c * (m : ℝ) * (D_f : ℝ))
                (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ)) := hD
        _ ≤ ((ℓ + 1 : ℕ) : ℝ) * (R.totalDegree : ℝ) :=
            mul_le_mul_of_nonneg_left hR_lb (Nat.cast_nonneg _)
        _ = (((ℓ + 1) * R.totalDegree : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (P.totalDegree : ℝ) := by exact_mod_cast hmul_le
    exact_mod_cast hR_real
  refine ⟨G, H, rfl, fun i j => hG_dnf (finProdFinEquiv (i, j)),
    fun {D_f D I₀ I₁ Istar f} hI₀ hI₁ hIstar hf hD => ?_⟩
  rcases hD with ⟨hθ, hD_str⟩ | hD_pr
  · exact ⟨hstrong hθ hI₀ hI₁ hIstar hf hD_str,
      hstrong hθ hI₀ hI₁ hIstar (hasBoolConvexApproxDegGe_neg_inputs hf) hD_str⟩
  · -- Printed corollary: if `D = 0` trivial; if `1 ≤ D`, then `N ≥ 50 m n (1 + log(n+m))³` gives `1 ≤ θ`!
    have hD_imp : ∀ {g : (Fin n → Bool) → TriVal},
        HasBoolConvexApproxDegGe I₀ I₁ Istar g D_f →
        HasBoolConvexApproxDegGe I₀ I₁ Istar (fun x => g (H x)) D := fun {g} hg => by
      by_cases hD0 : D = 0
      · subst hD0; intro P _; exact Nat.zero_le _
      have hD_b1 : (D : ℝ) ≤ c * (m : ℝ) * (D_f : ℝ) := hD_pr.trans (min_le_left _ _)
      have hD_b2 : (D : ℝ) ≤ c * (N : ℝ) / (50 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2) -
          (n : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) := hD_pr.trans (min_le_right _ _)
      have hnm_ge2 : (2 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + m)
      have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log ((n + m : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) by linarith)]
      have hL_le : (L : ℝ) ≤ 24 * (1 + Real.log ((n + m : ℕ) : ℝ)) := by
        have hℓ_le : (ℓ : ℝ) ≤ 4 * (1 + Real.log ((n + m : ℕ) : ℝ)) := by
          have hpow : 2 ^ (ℓ - 1) < n * m + 1 := Nat.pow_pred_clog_lt_self (by omega) (by omega)
          have hnm_sq : n * m + 1 ≤ (n + m) ^ 2 := by nlinarith
          have hlt2 : ((2 : ℝ) ^ (ℓ - 1)) < ((n + m : ℕ) : ℝ) ^ 2 :=
            by exact_mod_cast (lt_of_lt_of_le hpow hnm_sq)
          have hlog := Real.log_lt_log (by positivity) hlt2
          rw [Real.log_pow, Real.log_pow] at hlog
          have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hℓm1_nn : (0 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hlog' : ((ℓ - 1 : ℕ) : ℝ) * Real.log 2 < 2 * Real.log ((n + m : ℕ) : ℝ) := by
            simpa using hlog
          have hℓm1 : ((ℓ - 1 : ℕ) : ℝ) ≤ 4 * Real.log ((n + m : ℕ) : ℝ) := by
            have h2a : ((ℓ - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((ℓ - 1 : ℕ) : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2_gt.le hℓm1_nn
            linarith
          have hℓeq : (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) + 1 :=
            by exact_mod_cast (by omega : ℓ = (ℓ - 1) + 1)
          linarith
        have hLeq : (L : ℝ) = 6 * (ℓ : ℝ) := by dsimp only [L]; rw [Nat.cast_mul]; norm_num
        linarith
      have hN_ge : 50 * (m : ℝ) * (n : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 3 ≤ c * (N : ℝ) := by
        have h1 : (n : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ≤
            c * (N : ℝ) / (50 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2) := by
          have : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; linarith
        have := (le_div_iff₀
          (show (0 : ℝ) < 50 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2 by positivity)).mp h1
        linarith
      have hL_le_halfN : 2 * L ≤ N := by
        have h1 : 48 * (1 + Real.log ((n + m : ℕ) : ℝ)) ≤ (N : ℝ) := by
          have hmn1 : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast (Nat.mul_pos hm hn)
          have hpow3 : 1 + Real.log ((n + m : ℕ) : ℝ) ≤ (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 3 := by
            have := pow_le_pow_right₀ hlog_ge1 (show 1 ≤ 3 by omega)
            simpa using this
          have h50 : 50 * (1 + Real.log ((n + m : ℕ) : ℝ)) ≤
              50 * (m : ℝ) * (n : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 3 := by
            have h1a : 50 * (1 + Real.log ((n + m : ℕ) : ℝ)) ≤
                50 * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 3 := by linarith
            have h1b : 50 * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 3 ≤
                50 * ((m : ℝ) * (n : ℝ)) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 3 := by
              have hnn : 0 ≤ (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 3 := by positivity
              nlinarith
            linarith
          have hcN : c * (N : ℝ) ≤ (N : ℝ) := by nlinarith [hc1, show (0 : ℝ) ≤ (N : ℝ) by positivity]
          linarith
        have : (2 * L : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast this
      have hθ1 : 1 ≤ θ := Nat.div_pos (by omega) (by omega)
      have hθ_ge : (N : ℝ) / (48 * (1 + Real.log ((n + m : ℕ) : ℝ))) ≤ (θ : ℝ) := by
        have hdiv : N ≤ 2 * (θ * L) := by
          have h1 : θ * L + N % L = N := by
            dsimp only [θ]; rw [mul_comm]; exact Nat.div_add_mod N L
          have h2 := Nat.mod_lt N (by omega : 0 < L)
          have h3 : L ≤ θ * L := Nat.le_mul_of_pos_left L hθ1
          omega
        have hdivR : (N : ℝ) ≤ 2 * ((θ : ℝ) * (L : ℝ)) := by exact_mod_cast hdiv
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (θ : ℝ) by positivity]
      have hℓ1_ge : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 1)
      refine hstrong hθ1 hI₀ hI₁ hIstar hg ?_
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ?_ ?_
      · exact hD_b1.trans (le_mul_of_one_le_left
          (show (0 : ℝ) ≤ c * (m : ℝ) * (D_f : ℝ) by positivity) hℓ1_ge)
      · have hstep1 : c * (N : ℝ) / (50 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2) -
            (n : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ≤
            c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ) := by
          have h1 : c * (N : ℝ) / (50 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2) ≤
              c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) := by
            have h48 : c * (N : ℝ) / (50 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2) ≤
                c * (N : ℝ) / (48 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2) :=
              div_le_div_of_nonneg_left (show (0 : ℝ) ≤ c * (N : ℝ) by positivity)
                (show (0 : ℝ) < 48 * (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2 by positivity)
                (by nlinarith [show (0 : ℝ) < (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2 by positivity])
            have hstep := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_ge hc0.le)
              (show (0 : ℝ) ≤ (m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) by positivity)
            refine h48.trans (le_trans ?_ hstep)
            apply le_of_eq
            field_simp [show (m : ℝ) ≠ 0 by positivity,
              show 1 + Real.log ((n + m : ℕ) : ℝ) ≠ 0 by positivity]
          have h2 : (n : ℝ) ≤ (n : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) :=
            le_mul_of_one_le_right (Nat.cast_nonneg n) hlog_ge1
          linarith
        have hnonneg : 0 ≤ c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ) := by
          have : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; linarith
        exact (hD_b2.trans hstep1).trans (le_mul_of_one_le_left hnonneg hℓ1_ge)
    exact ⟨hD_imp hf, hD_imp (hasBoolConvexApproxDegGe_neg_inputs hf)⟩

/-! ## Section 2: Layered Monotone `AC⁰` Circuits, Theorem 4.8, and Theorems 1.1 / 4.9 -/


/-- Monotone depth-2 `OR_m ∘ AND_{4 m²}` circuit on `n ≥ 4 m³` variables (De Morgan dual of
Minsky–Papert `AND_m ∘ OR_{4 m²}`): `IsBottomAndMonotone` with `depth = 2` and `size = n + m + 1`. -/
def mpDualLayeredCircuit (n m : ℕ) : LayeredCircuit :=
  let k := 4 * m ^ 2
  let andLayer : List (List ℕ) := (List.range m).map fun i => (List.range k).map fun j => i * k + j
  let orLayer : List (List ℕ) := [(List.range m).map fun i => n + i]
  { varCount := n
    negated := false
    layers := [(true, andLayer), (false, orLayer)]
    output := n + m }

/-- `mpDualLayeredCircuit n m` (`m * (4 * m ^ 2) ≤ n`) is `IsBottomAndMonotone` of depth `2`,
size `n + m + 1`, and computes `!(mpBool m (fun p => !x ⟨p.val, _⟩))` = `minskyPapertBool m`
(with negated inputs, having identical threshold degree `≥ m`). -/
theorem mpDualLayeredCircuit_spec {n m : ℕ} (hmn : m * (4 * m ^ 2) ≤ n) :
    (mpDualLayeredCircuit n m).IsBottomAndMonotone ∧
    (mpDualLayeredCircuit n m).layers.length = 2 ∧
    LayeredCircuit.wiresAfter (mpDualLayeredCircuit n m).baseWires
      (mpDualLayeredCircuit n m).layers = n + m + 1 ∧
    ∀ x : Fin n → Bool,
      (mpDualLayeredCircuit n m).eval (List.ofFn x) =
        !(RS10SmoothDualMPPolyCore.mpBool m fun p => !x ⟨p.val, lt_of_lt_of_le p.isLt hmn⟩) := by
  let k := 4 * m ^ 2
  have hV : (mpDualLayeredCircuit n m).Valid := by
    refine ⟨⟨fun srcs hs s hmem => ?_, ⟨fun srcs hs s hmem => ?_, trivial⟩⟩, ?_⟩
    · simp only [List.mem_map, List.mem_range] at hs
      obtain ⟨i, hi, rfl⟩ := hs
      simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, rfl⟩ := hmem
      have h1 : i * k + j < m * k := by
        calc i * k + j < i * k + k := Nat.add_lt_add_left hj _
          _ = (i + 1) * k := by ring
          _ ≤ m * k := Nat.mul_le_mul_right k hi
      simpa [mpDualLayeredCircuit, LayeredCircuit.baseWires] using lt_of_lt_of_le h1 hmn
    · simp only [List.mem_singleton] at hs; subst hs
      simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      simp only [mpDualLayeredCircuit, LayeredCircuit.baseWires, Bool.false_eq_true, ↓reduceIte,
        List.length_map, List.length_range]
      omega
    · simp [mpDualLayeredCircuit, LayeredCircuit.wiresAfter, LayeredCircuit.baseWires]
  refine ⟨⟨rfl, hV, Nat.le_add_right n m, ⟨rfl, fun L hL srcs hs s hmem => ?_⟩⟩, rfl,
    by simp [mpDualLayeredCircuit, LayeredCircuit.wiresAfter, LayeredCircuit.baseWires], fun x => ?_⟩
  · simp only [List.mem_singleton] at hL; subst hL
    simp only [List.mem_singleton] at hs; subst hs
    simp only [List.mem_map, List.mem_range] at hmem
    obtain ⟨i, _, rfl⟩ := hmem; dsimp only [mpDualLayeredCircuit]; omega
  · -- Evaluate the two layers directly:
    dsimp only [LayeredCircuit.eval, mpDualLayeredCircuit, LayeredCircuit.evalLayers,
      LayeredCircuit.evalBase]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set base := (List.range n).map (OracleCircuit.lookup (List.ofFn x))
    have hbase_len : base.length = n := by simp [base]
    have hbase_at : ∀ r (hr : r < n), OracleCircuit.lookup base r = x ⟨r, hr⟩ := fun r hr => by
      dsimp only [base, OracleCircuit.lookup]
      rw [List.getElem?_eq_getElem (by simp; exact hr), Option.getD_some,
        List.getElem_map, List.getElem_range, lookup_ofFn x r hr]
    set l1 := ((List.range m).map fun i => (List.range k).map fun j => i * k + j).map
      fun srcs => srcs.all (OracleCircuit.lookup base)
    have hl1_len : l1.length = m := by simp [l1]
    set l2 := [(List.range m).map fun i => n + i].map fun srcs => srcs.any (OracleCircuit.lookup (base ++ l1))
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [List.length_append, hbase_len, hl1_len]),
      show n + m - (base ++ l1).length = 0 by rw [List.length_append, hbase_len, hl1_len]; omega]
    simp only [l2, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some]
    rw [Bool.eq_iff_iff, List.any_eq_true]
    dsimp only [RS10SmoothDualMPPolyCore.mpBool, SherstovApproxDegreeDualCore.blockUnflatten]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_forall, not_exists,
      List.mem_map, List.mem_range]
    constructor
    · rintro ⟨w, ⟨i, hi, rfl⟩, hwt⟩
      have hw_val : OracleCircuit.lookup (base ++ l1) (n + i) =
          ((List.range k).map fun j => i * k + j).all (OracleCircuit.lookup base) := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega),
          show n + i - base.length = i by omega,
          List.getElem?_eq_getElem (by omega : i < l1.length), Option.getD_some]
        simp [l1]
      rw [hw_val, List.all_eq_true] at hwt
      refine ⟨⟨i, hi⟩, fun j => ?_⟩
      have hj := hwt (i * k + j.val) (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
      have hlt : i * k + j.val < n := lt_of_lt_of_le (by
        calc i * k + j.val < i * k + k := Nat.add_lt_add_left j.isLt _
          _ = (i + 1) * k := by ring
          _ ≤ m * k := Nat.mul_le_mul_right k hi) hmn
      rw [hbase_at _ hlt] at hj
      simpa [k] using hj
    · rintro ⟨i, hi⟩
      refine ⟨n + i.val, ⟨i.val, i.isLt, rfl⟩, ?_⟩
      have hw_val : OracleCircuit.lookup (base ++ l1) (n + i.val) =
          ((List.range k).map fun j => i.val * k + j).all (OracleCircuit.lookup base) := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega),
          show n + i.val - base.length = i.val by omega,
          List.getElem?_eq_getElem (by omega : i.val < l1.length), Option.getD_some]
        simp [l1]
      rw [hw_val, List.all_eq_true]
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      rw [List.mem_range] at hj
      have hlt : i.val * k + j < n := lt_of_lt_of_le (by
        calc i.val * k + j < i.val * k + k := Nat.add_lt_add_left hj _
          _ = (i.val + 1) * k := by ring
          _ ≤ m * k := Nat.mul_le_mul_right k i.isLt) hmn
      rw [hbase_at _ hlt]
      have hspec := hi ⟨j, hj⟩
      simpa [k] using hspec


/-- Shared degree bound for affine/linear `MvPolynomial.aeval` substitution: if every coordinate
polynomial `subMap j` has `totalDegree ≤ 1`, then `(MvPolynomial.aeval subMap P).totalDegree ≤ P.totalDegree`. -/
private theorem aeval_totalDegree_le_of_deg_le_one {σ τ : Type*} [Fintype σ]
    (subMap : σ → MvPolynomial τ ℝ) (hsub : ∀ j, (subMap j).totalDegree ≤ 1)
    (P : MvPolynomial σ ℝ) : (MvPolynomial.aeval subMap P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have hgen : ∀ s : Finset (σ →₀ ℕ), (∀ m' ∈ s, m'.sum (fun _ k => k) ≤ P.totalDegree) →
      (∑ m' ∈ s, (algebraMap ℝ (MvPolynomial τ ℝ)) (P.coeff m') *
        ∏ j : σ, (subMap j) ^ m' j).totalDegree ≤ P.totalDegree := fun s hs => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m' s hm' ih =>
        rw [Finset.sum_insert hm']
        refine (MvPolynomial.totalDegree_add _ _).trans
          (max_le ?_ (ih fun m'' hm'' => hs m'' (Finset.mem_insert_of_mem hm'')))
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        have hsum : (∑ j : σ, ((subMap j) ^ m' j).totalDegree) ≤ ∑ j : σ, m' j :=
          Finset.sum_le_sum fun j _ =>
            (MvPolynomial.totalDegree_pow _ _).trans
              ((Nat.mul_le_mul_left _ (hsub j)).trans (by simp))
        exact hsum.trans ((Finsupp.sum_fintype m' (fun _ k => k) (fun _ => rfl)).symm.trans_le
          (hs m' (Finset.mem_insert_self m' s)))
  exact hgen P.support fun m' hm' => MvPolynomial.le_totalDegree hm'

/-- Monotonizing a Boolean function by adding `N` negated input wires `xMon k = if k < N then x k
else !x (k - N)` cannot decrease `(I₀, I₁, I*)`-approximate degree. -/
theorem hasBoolConvexApproxDegGe_of_monotonize {N D : ℕ} {I₀ I₁ Istar : Set ℝ}
    {f : (Fin N → Bool) → TriVal} {F : (Fin (2 * N) → Bool) → TriVal}
    (hF : ∀ x : Fin N → Bool,
      F (fun k => if hk : k.val < N then x ⟨k.val, hk⟩ else !(x ⟨k.val - N, by omega⟩)) = f x)
    (hf : HasBoolConvexApproxDegGe I₀ I₁ Istar f D) :
    HasBoolConvexApproxDegGe I₀ I₁ Istar F D := by
  intro P hP
  let subMap : Fin (2 * N) → MvPolynomial (Fin N) ℝ := fun k =>
    if hk : k.val < N then MvPolynomial.X ⟨k.val, hk⟩ else 1 - MvPolynomial.X ⟨k.val - N, by omega⟩
  let Q : MvPolynomial (Fin N) ℝ := MvPolynomial.aeval subMap P
  have hQ_eval : ∀ x : Fin N → Bool,
      MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) Q =
      MvPolynomial.eval (fun k : Fin (2 * N) =>
        ((boolToNatVec (fun k => if hk : k.val < N then x ⟨k.val, hk⟩
          else !(x ⟨k.val - N, by omega⟩)) k : ℕ) : ℝ)) P := fun x => by
    dsimp only [Q]
    clear hP hF hf
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X]
        congr 1; dsimp only [subMap]
        by_cases hk : k.val < N
        · simp only [hk, ↓reduceDIte, MvPolynomial.eval_X, boolToNatVec]
        · simp only [hk, ↓reduceDIte, map_sub, map_one, MvPolynomial.eval_X]
          have := boolToNatVec_not_cast x ⟨k.val - N, by omega⟩
          simpa [boolToNatVec, hk] using this.symm
  have hQ_deg : Q.totalDegree ≤ P.totalDegree :=
    aeval_totalDegree_le_of_deg_le_one subMap (fun k => by
      dsimp only [subMap]; split_ifs
      · exact (MvPolynomial.totalDegree_X (R := ℝ) _).le
      · exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (by rw [MvPolynomial.totalDegree_one]; omega)
            (MvPolynomial.totalDegree_X (R := ℝ) _).le)) P
  have hQ_approx : IsPolyApproxOn I₀ I₁ Istar (boolNatCube N)
      (fun v => f (fun i => decide (v i = 1))) Q := fun v hv => by
    let x : Fin N → Bool := fun i => decide (v i = 1)
    have hv_eq : v = boolToNatVec x := funext fun i => by
      have hi := (mem_boxSet _ _).mp hv i
      dsimp only [boolToNatVec, x]; by_cases h1 : v i = 1
      · simp [h1]
      · simp [h1]; omega
    let xMon : Fin (2 * N) → Bool := fun k =>
      if hk : k.val < N then x ⟨k.val, hk⟩ else !(x ⟨k.val - N, by omega⟩)
    have hPx := hP (boolToNatVec xMon) (boolToNatVec_mem_cube xMon)
    simp only [decide_boolToNatVec_eq_one_pt] at hPx
    have hFx : F xMon = f x := hF x
    change MvPolynomial.eval (fun i => ((boolToNatVec xMon i : ℕ) : ℝ)) P ∈
      match F xMon with | some false => I₀ | some true => I₁ | none => Istar at hPx
    rw [hFx] at hPx
    rw [hv_eq, hQ_eval x]
    simpa only [decide_boolToNatVec_eq_one_pt] using hPx
  exact (hf Q hQ_approx).trans hQ_deg

/-- Padding a Boolean function with unused trailing variables (`n ≤ N`) cannot decrease its
`(I₀, I₁, I*)`-approximate degree. -/
theorem hasBoolConvexApproxDegGe_of_pad {n N D : ℕ} (hnN : n ≤ N) {I₀ I₁ Istar : Set ℝ}
    {f : (Fin n → Bool) → TriVal} {F : (Fin N → Bool) → TriVal}
    (hF : ∀ x : Fin N → Bool, F x = f (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩))
    (hf : HasBoolConvexApproxDegGe I₀ I₁ Istar f D) :
    HasBoolConvexApproxDegGe I₀ I₁ Istar F D := by
  intro P hP
  let subMap : Fin N → MvPolynomial (Fin n) ℝ := fun k =>
    if hk : k.val < n then MvPolynomial.X ⟨k.val, hk⟩ else 0
  let Q : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval subMap P
  have hQ_eval : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) Q =
      MvPolynomial.eval (fun k : Fin N =>
        ((boolToNatVec (fun k => if hk : k.val < n then x ⟨k.val, hk⟩ else false) k : ℕ) : ℝ)) P := fun x => by
    dsimp only [Q]; clear hP hF hf
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X]
        congr 1; dsimp only [subMap]
        by_cases hk : k.val < n
        · simp only [hk, ↓reduceDIte, MvPolynomial.eval_X, boolToNatVec]
        · simp only [hk, ↓reduceDIte, map_zero, boolToNatVec]; simp
  have hQ_deg : Q.totalDegree ≤ P.totalDegree :=
    aeval_totalDegree_le_of_deg_le_one subMap (fun k => by
      dsimp only [subMap]; split_ifs
      · exact (MvPolynomial.totalDegree_X (R := ℝ) _).le
      · simp) P
  have hQ_approx : IsPolyApproxOn I₀ I₁ Istar (boolNatCube n)
      (fun v => f (fun i => decide (v i = 1))) Q := fun v hv => by
    let x : Fin n → Bool := fun i => decide (v i = 1)
    have hv_eq : v = boolToNatVec x := funext fun i => by
      have hi := (mem_boxSet _ _).mp hv i
      dsimp only [boolToNatVec, x]; by_cases h1 : v i = 1
      · simp [h1]
      · simp [h1]; omega
    let xPad : Fin N → Bool := fun k => if hk : k.val < n then x ⟨k.val, hk⟩ else false
    have hPx := hP (boolToNatVec xPad) (boolToNatVec_mem_cube xPad)
    simp only [decide_boolToNatVec_eq_one_pt, hF xPad] at hPx
    have hxPad : (fun i : Fin n => xPad ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩) = x := funext fun i => by
      dsimp only [xPad]; simp [i.isLt]
    rw [hxPad] at hPx
    rw [hv_eq, hQ_eval x]
    simpa only [decide_boolToNatVec_eq_one_pt] using hPx
  exact (hf Q hQ_approx).trans hQ_deg


/-- Elementary polylog-vs-power bound: for every `ε > 0`, `C > 0`, and `B : ℕ`, there exists
`X₀ : ℕ` (`2 ≤ X₀`) such that `C * (1 + Real.log x) ^ B ≤ x ^ ε` for all `x ≥ X₀`. -/
private theorem exists_rpow_ge_mul_log_pow {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (B : ℕ) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ x : ℝ, (X₀ : ℝ) ≤ x → C * (1 + Real.log x) ^ B ≤ x ^ ε := by
  let δ : ℝ := ε / (2 * ((B : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hlog_bd : ∀ x : ℝ, 1 ≤ x → 1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := fun x hx => by
    have hx_pos : 0 < x := by linarith
    have h1 : δ * Real.log x ≤ x ^ δ := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
      rw [Real.log_rpow hx_pos] at this; linarith
    have h2 : Real.log x ≤ x ^ δ / δ := (le_div_iff₀' hδ).mpr h1
    have h3 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
    calc 1 + Real.log x ≤ x ^ δ + x ^ δ / δ := by linarith
      _ = (1 + 1 / δ) * x ^ δ := by ring
  let K : ℝ := C * (1 + 1 / δ) ^ B
  have hK : 0 < K := by positivity
  let X₀ : ℕ := max 2 (Nat.ceil (K ^ (2 / ε)))
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by
    have : (2 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast le_max_left 2 _
    linarith
  have hx_pos : 0 < x := by linarith
  have hpow_le : (1 + Real.log x) ^ B ≤ (1 + 1 / δ) ^ B * x ^ ((B : ℝ) * δ) := by
    calc (1 + Real.log x) ^ B ≤ ((1 + 1 / δ) * x ^ δ) ^ B :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg hx1]) (hlog_bd x hx1) B
      _ = (1 + 1 / δ) ^ B * (x ^ δ) ^ B := mul_pow _ _ B
      _ = (1 + 1 / δ) ^ B * x ^ ((B : ℝ) * δ) := by
          rw [← Real.rpow_natCast (x ^ δ) B, ← Real.rpow_mul hx_pos.le, mul_comm δ]
  have hK_le : K ≤ x ^ (ε / 2) := by
    have hce : K ^ (2 / ε) ≤ x :=
      (Nat.le_ceil _).trans ((by exact_mod_cast le_max_right 2 _ : (Nat.ceil (K ^ (2 / ε)) : ℝ) ≤ (X₀ : ℝ)).trans hx)
    have hr := Real.rpow_le_rpow (by positivity) hce (show (0 : ℝ) ≤ ε / 2 by positivity)
    rw [← Real.rpow_mul hK.le] at hr
    have hmul : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
    rw [hmul, Real.rpow_one] at hr; exact hr
  have hexp_le : ε / 2 + (B : ℝ) * δ ≤ ε := by
    dsimp only [δ]
    have hle : (B : ℝ) / ((B : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc ε / 2 + (B : ℝ) * (ε / (2 * ((B : ℝ) + 1)))
        = ε / 2 + (ε / 2) * ((B : ℝ) / ((B : ℝ) + 1)) := by
          field_simp [show (B : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ ε / 2 + (ε / 2) * 1 := by linarith [mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ ε / 2 by positivity)]
      _ = ε := by ring
  calc C * (1 + Real.log x) ^ B ≤ C * ((1 + 1 / δ) ^ B * x ^ ((B : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left hpow_le hC.le
    _ = K * x ^ ((B : ℝ) * δ) := by dsimp only [K]; ring
    _ ≤ x ^ (ε / 2) * x ^ ((B : ℝ) * δ) := mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = x ^ (ε / 2 + (B : ℝ) * δ) := (Real.rpow_add hx_pos _ _).symm
    _ ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le

/-- **Theorem 4.8 of Sherstov–Wu (black-box `(I₀, I₁, I*)`-approximate degree hardness amplification):**
there are absolute constants `0 < c < 1` and `0 < c'` such that for every `k ≥ 1`, `n ≥ 2`,
partial function `f : {0, 1}ⁿ → {0, 1, *}`, and convex `I₀, I₁, I* ⊆ ℝ` with
`HasBoolConvexApproxDegGe I₀ I₁ Istar f D_f` and `n^{(k - 1) / k} ≤ D_f`, setting
`m = ⌈n^{1 / k}⌉` and `N = ⌈(100 / c) * m * n * (1 + log(n + m))²⌉`, there exists an explicit
`AND-OR-AND` map `H : {0, 1}^N → {0, 1}ⁿ` (merging to monotone depth `d + 2` with any
`IsBottomAndMonotone` circuit of depth `d` and bottom fan-in `≤ 6 ⌈log₂(nm + 1)⌉`) such that BOTH
`f ∘ H` and `f ∘ ¬H` have `(I₀, I₁, I*)`-approximate degree at least
`c' * N^{k / (k + 1)} / (1 + log N)^{1 - 2 / (k + 1)}`. -/
theorem theorem48_hardness_amplification :
    ∃ c c' : ℝ, 0 < c ∧ c < 1 ∧ 0 < c' ∧
      ∀ {k n D_f D : ℕ} {I₀ I₁ Istar : Set ℝ} {f : (Fin n → Bool) → TriVal},
        1 ≤ k → 2 ≤ n →
        Convex ℝ I₀ → Convex ℝ I₁ → Convex ℝ Istar →
        HasBoolConvexApproxDegGe I₀ I₁ Istar f D_f →
        (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (D_f : ℝ) →
        let m := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
        let N := Nat.ceil ((100 / c) * (m : ℝ) * (n : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ)) ^ 2)
        ∃ (H : (Fin N → Bool) → (Fin n → Bool)),
          (∀ (C : LayeredCircuit), C.varCount = n → C.IsBottomAndMonotone →
            (∀ x, f x = some (C.eval (List.ofFn x))) →
            ∃ C' : LayeredCircuit, C'.varCount = 2 * N ∧ C'.IsBottomAndMonotone ∧
              C'.layers.length = C.layers.length + 2 ∧
              C'.bottomFanIn ≤ 6 * ceilLog2 (n * m + 1) ∧
              ∀ x : Fin N → Bool,
                C'.eval (List.ofFn fun idx : Fin (2 * N) =>
                  if h : idx.val < N then x ⟨idx.val, h⟩ else !(x ⟨idx.val - N, by omega⟩)) =
                C.eval (List.ofFn (H x))) ∧
          ((D : ℝ) ≤ c' * (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) /
              (1 + Real.log (N : ℝ)) ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) →
            HasBoolConvexApproxDegGe I₀ I₁ Istar (fun x => f (H x)) D ∧
            HasBoolConvexApproxDegGe I₀ I₁ Istar (fun x => f (fun i => !(H x i))) D) := by
  classical
  obtain ⟨c, hc0, hc1, hT47⟩ := theorem47_boolean_composition_strong
  refine ⟨c, c ^ 2 / 800, hc0, hc1, by positivity, fun {k n D_f D I₀ I₁ Istar f} hk hn hI₀ hI₁ hIstar hf hDf => ?_⟩
  let m := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
  let Lnm : ℝ := 1 + Real.log ((n + m : ℕ) : ℝ)
  let N := Nat.ceil ((100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hrp_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := hrp_ge1.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hm_le_2 : (m : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) by positivity)
    linarith
  have hm_le_n : m ≤ n := by
    have hrp_le : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) := by
      have : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hk)
      calc (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) this
        _ = (n : ℝ) := Real.rpow_one _
    exact Nat.ceil_le.mpr hrp_le
  have hLnm_ge1 : 1 ≤ Lnm := by
    have : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + m)
    dsimp only [Lnm]; linarith [Real.log_nonneg this]
  have hN_ge100 : (100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN1_real : (1 : ℝ) ≤ (100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by
    have h1 : (1 : ℝ) ≤ 100 / c := (one_le_div hc0).mpr (by linarith)
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h3 : (1 : ℝ) ≤ Lnm ^ 2 := one_le_pow₀ hLnm_ge1
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ (100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by gcongr; linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (hN1_real.trans hN_ge100)
  obtain ⟨G, H, hH_eq, hG_dnf, hT47_deg⟩ := hT47 n m N (by omega) hm1 hN1
  refine ⟨H, fun C hC_var hC_mono _ => ?_, fun hD => ?_⟩
  · choose h_ij _ h_ij_eq _ using hG_dnf
    let ℓ := ceilLog2 (n * m + 1)
    let L := 6 * ℓ
    let θ := N / L
    let C' := composeMonotoneAndOrAnd (θ := θ) (N := N) C h_ij
    obtain ⟨hC'_mono, hC'_dep, hC'_bf, _, hC'_ev⟩ :=
      composeMonotoneAndOrAnd_spec (θ := θ) (N := N) (Nat.div_mul_le_self N L) C hC_var hC_mono h_ij
    refine ⟨C', rfl, hC'_mono, hC'_dep, hC'_bf, fun x => ?_⟩
    rw [hC'_ev x, hH_eq]
    congr 2; funext i; dsimp only [sw19AndOrAndMap, mpStarFun]
    congr 1; refine propext ?_
    constructor
    · intro hall j; exact of_decide_eq_true ((h_ij_eq i j _).symm.trans (decide_eq_true (hall j)))
    · intro hall j; exact of_decide_eq_true ((h_ij_eq i j _).trans (decide_eq_true (hall j)))
  · -- Invoke the stronger left branch of `theorem47_boolean_composition_strong`:
    let ℓ := ceilLog2 (n * m + 1)
    let L := 6 * ℓ
    let θ := N / L
    have hnm_pos : 1 ≤ n * m := Nat.mul_pos (by omega) hm1
    have hℓ1 : 1 ≤ ℓ := ceilLog2_succ_pos hnm_pos
    have hL_le : (L : ℝ) ≤ 24 * Lnm := by
      have hℓ_le : (ℓ : ℝ) ≤ 4 * Lnm := by
        have hpow : 2 ^ (ℓ - 1) < n * m + 1 := Nat.pow_pred_clog_lt_self (by omega) (by omega)
        have hnm_sq : n * m + 1 ≤ (n + m) ^ 2 := by nlinarith
        have hlt2 : ((2 : ℝ) ^ (ℓ - 1)) < ((n + m : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (lt_of_lt_of_le hpow hnm_sq)
        have hlog := Real.log_lt_log (by positivity) hlt2
        rw [Real.log_pow, Real.log_pow] at hlog
        have hlog' : ((ℓ - 1 : ℕ) : ℝ) * Real.log 2 < 2 * Real.log ((n + m : ℕ) : ℝ) := by simpa using hlog
        have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h2a : ((ℓ - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((ℓ - 1 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg _)
        have hℓeq : (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : ℓ = (ℓ - 1) + 1)
        dsimp only [Lnm]; linarith
      have hLeq : (L : ℝ) = 6 * (ℓ : ℝ) := by dsimp only [L]; rw [Nat.cast_mul]; norm_num
      linarith
    have h2L_le_N : 2 * L ≤ N := by
      have h1 : (48 : ℝ) * Lnm ≤ (N : ℝ) := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h100 : 100 ≤ 100 / c := (le_div_iff₀ hc0).mpr (by linarith)
        have hsq : Lnm ≤ Lnm ^ 2 := by
          calc Lnm = Lnm * 1 := by ring
            _ ≤ Lnm * Lnm := mul_le_mul_of_nonneg_left hLnm_ge1 (by linarith)
            _ = Lnm ^ 2 := (sq Lnm).symm
        have hmn : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (m : ℝ) * (n : ℝ) := mul_le_mul hm1R (by linarith) zero_le_one (by positivity)
        have hmul : 100 * Lnm ≤ (100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by
          calc 100 * Lnm ≤ (100 / c) * (1 * Lnm ^ 2) :=
                mul_le_mul h100 (by linarith) (by positivity) (by positivity)
            _ ≤ (100 / c) * (((m : ℝ) * (n : ℝ)) * Lnm ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmn (by positivity)) (by positivity)
            _ = (100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by ring
        linarith
      have h2L : (2 * L : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast h2L
    have hθ1 : 1 ≤ θ := Nat.div_pos (by omega) (by omega)
    have hθ_ge : (N : ℝ) / (48 * Lnm) ≤ (θ : ℝ) := by
      have hdiv : N ≤ 2 * (θ * L) := by
        have h1 : θ * L + N % L = N := by dsimp only [θ]; rw [mul_comm]; exact Nat.div_add_mod N L
        have h2 := Nat.mod_lt N (by omega : 0 < L)
        have h3 : L ≤ θ * L := Nat.le_mul_of_pos_left L hθ1
        omega
      have hdivR : (N : ℝ) ≤ 2 * ((θ : ℝ) * (L : ℝ)) := by exact_mod_cast hdiv
      rw [div_le_iff₀ (by positivity)]
      calc (N : ℝ) ≤ (θ : ℝ) * (2 * (L : ℝ)) := by linarith
        _ ≤ (θ : ℝ) * (48 * Lnm) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg θ)
        _ = (θ : ℝ) * (48 * Lnm) := rfl
    have hℓ1_ge_half : Lnm / 2 ≤ ((ℓ + 1 : ℕ) : ℝ) := by
      have h2ℓ : n * m + 1 ≤ 2 ^ ℓ := succ_le_two_pow_ceilLog2 (n * m)
      have hle2 : ((n + m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
        have : n + m ≤ 2 ^ (ℓ + 1) := by
          have : n + m ≤ 2 * (n * m) := by nlinarith
          calc n + m ≤ 2 * (n * m) := this
            _ ≤ 2 * (n * m + 1) := by omega
            _ ≤ 2 * 2 ^ ℓ := Nat.mul_le_mul_left 2 h2ℓ
            _ = 2 ^ (ℓ + 1) := by rw [pow_succ, mul_comm]
        exact_mod_cast this
      have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < n + m)) hle2
      rw [Real.log_pow] at hlog
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h1 : ((ℓ + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((ℓ + 1 : ℕ) : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
      have h2 : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 1)
      dsimp only [Lnm]; linarith
    have hbr1 : c * (n : ℝ) ≤ c * (m : ℝ) * (D_f : ℝ) := by
      have h1 : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        have hk1 : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : 1 + (k - 1) = k)
        rw [← add_div, hk1, div_self hk_pos.ne', Real.rpow_one]
      have hmn : (n : ℝ) ≤ (m : ℝ) * (D_f : ℝ) := by
        calc (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := h1.symm
          _ ≤ (m : ℝ) * (D_f : ℝ) := mul_le_mul (Nat.le_ceil _) hDf (by positivity) (by positivity)
      calc c * (n : ℝ) ≤ c * ((m : ℝ) * (D_f : ℝ)) := mul_le_mul_of_nonneg_left hmn hc0.le
        _ = c * (m : ℝ) * (D_f : ℝ) := by ring
    have hbr2 : c * (n : ℝ) ≤ c * (θ : ℝ) / ((m : ℝ) * Lnm) - (n : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have h1 : 2 * (n : ℝ) ≤ c * (θ : ℝ) / ((m : ℝ) * Lnm) := by
        rw [le_div_iff₀ (by positivity)]
        have hstep := mul_le_mul_of_nonneg_left hθ_ge hc0.le
        have h2 : 2 * (n : ℝ) * ((m : ℝ) * Lnm) ≤ c * ((N : ℝ) / (48 * Lnm)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have h100 := mul_le_mul_of_nonneg_left hN_ge100 hc0.le
          have hsimp : c * ((100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2) =
              100 * (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by field_simp [hc0.ne']
          have h96 : 2 * (n : ℝ) * ((m : ℝ) * Lnm) * (48 * Lnm) =
              96 * (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by ring
          have hnn : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by positivity
          linarith
        linarith
      have hcn_le_n : c * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left hn_pos.le hc1.le
      linarith
    have hbound : (c ^ 2 / 800) * (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) /
        (1 + Real.log (N : ℝ)) ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
        ((ℓ + 1 : ℕ) : ℝ) * min (c * (m : ℝ) * (D_f : ℝ)) (c * (θ : ℝ) / ((m : ℝ) * Lnm) - (n : ℝ)) := by
      let A : ℝ := 400 / c
      have hA_ge1 : 1 ≤ A := (one_le_div hc0).mpr (by linarith)
      have hN_le : (N : ℝ) ≤ A * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * Lnm ^ 2 := by
        have hlt := Nat.ceil_lt_add_one
          (show (0 : ℝ) ≤ (100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2 by positivity)
        have hmn_pow : (m : ℝ) * (n : ℝ) ≤ 2 * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have hexp : (1 : ℝ) / (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
            push_cast; field_simp [hk_pos.ne']; ring
          calc (m : ℝ) * (n : ℝ) ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hm_le_2 hn_pos.le
            _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (n : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 2 * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by rw [← Real.rpow_add hn_pos, hexp]
        calc (N : ℝ) ≤ 2 * ((100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2) := by linarith
          _ = (200 / c) * ((m : ℝ) * (n : ℝ)) * Lnm ^ 2 := by ring
          _ ≤ (200 / c) * (2 * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (k : ℝ))) * Lnm ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn_pow (by positivity)) (by positivity)
          _ = A * (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * Lnm ^ 2 := by dsimp only [A]; ring
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have heq_pow : (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          A * (n : ℝ) * Lnm ^ ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
        have hr := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le
          (show (0 : ℝ) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hr
        have hA_p : A ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ A := by
          have hle1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hk1_pos).mpr (by push_cast; linarith)
          calc A ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA_ge1 hle1
            _ = A := Real.rpow_one A
        have hn_p : ((n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (k : ℝ))) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = (n : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le,
            show (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 by
              field_simp [hk_pos.ne', hk1_pos.ne'], Real.rpow_one]
        have hL_p : (Lnm ^ 2) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = Lnm ^ ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast Lnm 2, ← Real.rpow_mul (by linarith)]
          congr 1; push_cast; ring
        rw [hn_p, hL_p] at hr
        exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_p hn_pos.le) (by positivity))
      have hnm_le_N : ((n + m : ℕ) : ℝ) ≤ (N : ℝ) := by
        have h2n : ((n + m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + m ≤ 2 * n)
        have h100 : (2 : ℝ) ≤ (100 / c) * (m : ℝ) * Lnm ^ 2 := by
          have h1 : (2 : ℝ) ≤ 100 / c := (le_div_iff₀ hc0).mpr (by linarith)
          have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hsq : (1 : ℝ) ≤ Lnm ^ 2 := one_le_pow₀ hLnm_ge1
          calc (2 : ℝ) = 2 * 1 * 1 := by ring
            _ ≤ (100 / c) * (m : ℝ) * Lnm ^ 2 := by gcongr
        have hmul : 2 * (n : ℝ) ≤ (100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by
          calc 2 * (n : ℝ) ≤ ((100 / c) * (m : ℝ) * Lnm ^ 2) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right h100 hn_pos.le
            _ = (100 / c) * (m : ℝ) * (n : ℝ) * Lnm ^ 2 := by ring
        linarith
      have hLnm_le_LN : Lnm ≤ 1 + Real.log (N : ℝ) := by
        dsimp only [Lnm]
        linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < n + m)) hnm_le_N]
      have hexp_nn : 0 ≤ 1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hk1_pos).mpr (by push_cast; linarith)
        linarith
      have hL_pow_le : Lnm ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (1 + Real.log (N : ℝ)) ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by linarith) hLnm_le_LN hexp_nn
      have hN_over_L : (c ^ 2 / 800) * (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) /
          (1 + Real.log (N : ℝ)) ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (c / 2) * (n : ℝ) * Lnm := by
        have hstep1 := div_le_div_of_nonneg_left
          (show (0 : ℝ) ≤ (c ^ 2 / 800) * (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) by positivity)
          (Real.rpow_pos_of_pos (by linarith : 0 < Lnm) _) hL_pow_le
        refine hstep1.trans ?_
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < Lnm) _)]
        have hL_combine : Lnm * Lnm ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
            Lnm ^ ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
          calc Lnm * Lnm ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ))
              = Lnm ^ (1 : ℝ) * Lnm ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
            _ = Lnm ^ (1 + (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ))) :=
                (Real.rpow_add (by linarith : 0 < Lnm) _ _).symm
            _ = Lnm ^ ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
                congr 1; push_cast; field_simp [hk1_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left heq_pow (show (0 : ℝ) ≤ c ^ 2 / 800 by positivity)
        have hsimp : (c ^ 2 / 800) * (A * (n : ℝ) * Lnm ^ ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ))) =
            (c / 2) * (n : ℝ) * Lnm * Lnm ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc ((c / 2) * (n : ℝ)), hL_combine]; dsimp only [A]; field_simp [hc0.ne']; ring
        linarith
      calc (c ^ 2 / 800) * (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) /
              (1 + Real.log (N : ℝ)) ^ (1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ))
          ≤ (c / 2) * (n : ℝ) * Lnm := hN_over_L
        _ = (Lnm / 2) * (c * (n : ℝ)) := by ring
        _ ≤ ((ℓ + 1 : ℕ) : ℝ) * min (c * (m : ℝ) * (D_f : ℝ)) (c * (θ : ℝ) / ((m : ℝ) * Lnm) - (n : ℝ)) :=
            mul_le_mul hℓ1_ge_half (le_min hbr1 hbr2) (by positivity) (Nat.cast_nonneg _)
    exact hT47_deg hI₀ hI₁ hIstar hf (Or.inl ⟨hθ1, hD.trans hbound⟩)

/-! ## Section 3: Depth-`k` Monotone `AC⁰` Threshold Degree (Theorems 4.9 and 1.1) -/

/-- Monotone depth-`k` (`k ≥ 1`) dictator `LayeredCircuit` on `n ≥ 1` variables computing `x₀` via
a bottom unary `AND` gate followed by `k - 1` alternating unary identity gates. -/
def dictatorLayeredCircuit (n k : ℕ) : LayeredCircuit :=
  { varCount := n
    negated := false
    layers := (true, [[0]]) :: (List.range (k - 1)).map fun j => (decide (Even j), [[n + j]])
    output := n + k - 1 }

/-- `dictatorLayeredCircuit n k` (`1 ≤ n`, `1 ≤ k`) is `IsBottomAndMonotone`, has exact depth `k`,
bottom fan-in `1`, `n + k` total wires, and computes the coordinate projection `x ↦ x₀`. -/
theorem dictatorLayeredCircuit_spec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (dictatorLayeredCircuit n k).varCount = n ∧
    (dictatorLayeredCircuit n k).IsBottomAndMonotone ∧
    (dictatorLayeredCircuit n k).layers.length = k ∧
    (dictatorLayeredCircuit n k).bottomFanIn = 1 ∧
    LayeredCircuit.wiresAfter (dictatorLayeredCircuit n k).baseWires
      (dictatorLayeredCircuit n k).layers = n + k ∧
    ∀ x : Fin n → Bool,
      (dictatorLayeredCircuit n k).eval (List.ofFn x) = x ⟨0, hn⟩ := by
  have hwa_tail : ∀ (t s : ℕ),
      LayeredCircuit.wiresAfter (n + 1 + s)
        ((List.range t).map fun j => (decide (Even (s + j)), [[n + s + j]])) = n + 1 + s + t := by
    intro t
    induction t with
    | zero => intro s; simp [LayeredCircuit.wiresAfter]
    | succ t ih =>
        intro s
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        dsimp only [LayeredCircuit.wiresAfter, List.length_singleton]
        have hcong : ((List.range t).map ((fun j => (decide (Even (s + j)), [[n + s + j]])) ∘ Nat.succ)) =
            (List.range t).map (fun j => (decide (Even ((s + 1) + j)), [[n + (s + 1) + j]])) :=
          List.map_congr_left fun j _ => by
            dsimp only [Function.comp_apply]
            have h1 : s + (j + 1) = s + 1 + j := by omega
            have h2 : n + s + (j + 1) = n + (s + 1) + j := by omega
            rw [h1, h2]
        rw [hcong, show n + 1 + s + 1 = n + 1 + (s + 1) by omega, ih (s + 1)]
        omega
  have hlv_tail : ∀ (t s : ℕ),
      LayeredCircuit.LayersValid (n + 1 + s)
        ((List.range t).map fun j => (decide (Even (s + j)), [[n + s + j]])) := by
    intro t
    induction t with
    | zero => intro _; trivial
    | succ t ih =>
        intro s
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine ⟨fun srcs hs s' hm => ?_, ?_⟩
        · simp only [List.mem_singleton] at hs; subst hs
          simp only [List.mem_singleton] at hm; subst hm; omega
        · dsimp only [List.length_singleton]
          have hcong : ((List.range t).map ((fun j => (decide (Even (s + j)), [[n + s + j]])) ∘ Nat.succ)) =
              (List.range t).map (fun j => (decide (Even ((s + 1) + j)), [[n + (s + 1) + j]])) :=
            List.map_congr_left fun j _ => by
              dsimp only [Function.comp_apply]
              have h1 : s + (j + 1) = s + 1 + j := by omega
              have h2 : n + s + (j + 1) = n + (s + 1) + j := by omega
              rw [h1, h2]
          rw [hcong, show n + 1 + s + 1 = n + 1 + (s + 1) by omega]
          exact ih (s + 1)
  have htail_eq : (List.range (k - 1)).map (fun j => (decide (Even j), [[n + j]])) =
      (List.range (k - 1)).map (fun j => (decide (Even (0 + j)), [[n + 0 + j]])) :=
    List.map_congr_left fun j _ => by simp
  have hwa : LayeredCircuit.wiresAfter (dictatorLayeredCircuit n k).baseWires
      (dictatorLayeredCircuit n k).layers = n + k := by
    dsimp only [dictatorLayeredCircuit, LayeredCircuit.baseWires, LayeredCircuit.wiresAfter]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    rw [htail_eq, show n + 1 = n + 1 + 0 by omega, hwa_tail (k - 1) 0]; omega
  have hV : (dictatorLayeredCircuit n k).Valid := by
    refine ⟨?_, ?_⟩
    · dsimp only [dictatorLayeredCircuit, LayeredCircuit.baseWires, LayeredCircuit.LayersValid]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton]
      refine ⟨fun srcs hs s' hm => ?_, ?_⟩
      · simp only [List.mem_singleton] at hs; subst hs
        simp only [List.mem_singleton] at hm; subst hm; exact hn
      · rw [htail_eq, show n + 1 = n + 1 + 0 by omega]; exact hlv_tail (k - 1) 0
    · rw [hwa]; dsimp only [dictatorLayeredCircuit]; omega
  have hmono : (dictatorLayeredCircuit n k).IsBottomAndMonotone := by
    refine ⟨rfl, hV, by dsimp only [dictatorLayeredCircuit]; omega, ⟨rfl, fun L hL srcs hs s' hm => ?_⟩⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL
    simp only [List.mem_singleton] at hs; subst hs
    simp only [List.mem_singleton] at hm; subst hm; dsimp only [dictatorLayeredCircuit]; omega
  have hlen : (dictatorLayeredCircuit n k).layers.length = k := by
    simp [dictatorLayeredCircuit]; omega
  have hbf : (dictatorLayeredCircuit n k).bottomFanIn = 1 := by
    simp [dictatorLayeredCircuit, LayeredCircuit.bottomFanIn]
  refine ⟨rfl, hmono, hlen, hbf, hwa, fun x => ?_⟩
  have hev_tail : ∀ (t s : ℕ) (p : List Bool),
      p.length = n + 1 + s → OracleCircuit.lookup p (n + s) = x ⟨0, hn⟩ →
      let out := LayeredCircuit.evalLayers p
        ((List.range t).map fun j => (decide (Even (s + j)), [[n + s + j]]))
      out.length = n + 1 + s + t ∧ OracleCircuit.lookup out (n + s + t) = x ⟨0, hn⟩ := by
    intro t
    induction t with
    | zero => intro s p hp hval; exact ⟨hp, hval⟩
    | succ t ih =>
        intro s p hp hval
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        dsimp only [LayeredCircuit.evalLayers]
        have hcong : ((List.range t).map ((fun j => (decide (Even (s + j)), [[n + s + j]])) ∘ Nat.succ)) =
            (List.range t).map (fun j => (decide (Even ((s + 1) + j)), [[n + (s + 1) + j]])) :=
          List.map_congr_left fun j _ => by
            dsimp only [Function.comp_apply]
            have h1 : s + (j + 1) = s + 1 + j := by omega
            have h2 : n + s + (j + 1) = n + (s + 1) + j := by omega
            rw [h1, h2]
        rw [hcong]
        set p' := p ++ ([[n + s + 0]]).map fun srcs =>
          if decide (Even (s + 0)) then srcs.all (OracleCircuit.lookup p)
          else srcs.any (OracleCircuit.lookup p)
        have hp'_len : p'.length = n + 1 + (s + 1) := by dsimp only [p']; rw [List.length_append]; simp; omega
        have hp'_val : OracleCircuit.lookup p' (n + (s + 1)) = x ⟨0, hn⟩ := by
          dsimp only [p', OracleCircuit.lookup]
          rw [List.getElem?_append_right (by omega), show n + (s + 1) - p.length = 0 by omega]
          simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some,
            List.all_cons, List.all_nil, Bool.and_true, List.any_cons, List.any_nil, Bool.or_false,
            add_zero]
          split_ifs <;> exact hval
        have hres := ih (s + 1) p' hp'_len hp'_val
        refine ⟨by omega, ?_⟩
        rw [show n + s + (t + 1) = n + (s + 1) + t by omega]
        exact hres.2
  dsimp only [LayeredCircuit.eval, dictatorLayeredCircuit, LayeredCircuit.evalLayers, LayeredCircuit.evalBase]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [htail_eq]
  set b0 := (List.range n).map (OracleCircuit.lookup (List.ofFn x))
  set p0 := b0 ++ ([[0]]).map fun srcs => srcs.all (OracleCircuit.lookup b0)
  have hp0_len : p0.length = n + 1 + 0 := by simp [p0, b0]
  have hp0_val : OracleCircuit.lookup p0 (n + 0) = x ⟨0, hn⟩ := by
    dsimp only [p0, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by simp [b0]), show n + 0 - b0.length = 0 by simp [b0]]
    simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some,
      List.all_cons, List.all_nil, Bool.and_true]
    dsimp only [b0, OracleCircuit.lookup]
    rw [List.getElem?_eq_getElem (by simp; exact hn), Option.getD_some,
      List.getElem_map, List.getElem_range, lookup_ofFn x 0 hn]
  have hres := hev_tail (k - 1) 0 p0 hp0_len hp0_val
  rw [show n + k - 1 = n + 0 + (k - 1) by omega]
  exact hres.2

/-- Any coordinate projection `x ↦ x₀` (`1 ≤ n`) has threshold degree `≥ 1`. -/
theorem dictator_hasBoolConvexApproxDegGe_one {n : ℕ} (hn : 1 ≤ n) :
    HasBoolConvexApproxDegGe (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ
      (fun x : Fin n → Bool => some (x ⟨0, hn⟩)) 1 := by
  intro P hP
  by_contra hlt
  have h0 : P.totalDegree = 0 := by omega
  have hC : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hF := hP (boolToNatVec (fun _ : Fin n => false)) (boolToNatVec_mem_cube _)
  have hT := hP (boolToNatVec (fun _ : Fin n => true)) (boolToNatVec_mem_cube _)
  rw [hC] at hF hT
  simp only [decide_boolToNatVec_eq_one_pt, MvPolynomial.eval_C, Set.mem_Ioi, Set.mem_Iio] at hF hT
  linarith

/-- Numerator `⌈(k - 2) / 2⌉ · ⌊(k - 2) / 2⌋` of the polylogarithmic exponent in Sherstov–Wu
Theorem 4.9 (`0` for `k ≤ 2`, `((k - 1) / 2) * ((k - 2) / 2)` for `k ≥ 3`). -/
def sw19PolylogNum (k : ℕ) : ℕ :=
  if k ≤ 2 then 0 else ((k - 1) / 2) * ((k - 2) / 2)

/-- Exact polylogarithmic exponent `(1 / (k + 1)) · ⌈(k - 2) / 2⌉ · ⌊(k - 2) / 2⌋` in Sherstov–Wu
Theorem 4.9 and Theorem 1.1. -/
noncomputable def sw19PolylogExp (k : ℕ) : ℝ :=
  (sw19PolylogNum k : ℝ) / ((k + 1 : ℕ) : ℝ)

/-- Exact recurrence `sw19PolylogNum k = sw19PolylogNum (k - 2) + (k - 3)` for all `k ≥ 3`. -/
theorem sw19PolylogNum_rec {k : ℕ} (hk : 3 ≤ k) :
    sw19PolylogNum k = sw19PolylogNum (k - 2) + (k - 3) := by
  by_cases h3 : k = 3
  · subst h3; decide
  · by_cases h4 : k = 4
    · subst h4; decide
    · have hk5 : 5 ≤ k := by omega
      have h1 : ¬ k ≤ 2 := by omega
      have h2 : ¬ k - 2 ≤ 2 := by omega
      simp only [sw19PolylogNum, h1, h2, ↓reduceIte]
      have hmod := Nat.div_add_mod (k - 4) 2
      set q := (k - 4) / 2
      set r := (k - 4) % 2
      have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with hr0 | hr1
      · have hA : (k - 1) / 2 = q + 1 := by omega
        have hB : (k - 2) / 2 = q + 1 := by omega
        have hC : (k - 2 - 1) / 2 = q := by omega
        have hD : (k - 2 - 2) / 2 = q := by omega
        have hE : k - 3 = 2 * q + 1 := by omega
        rw [hA, hB, hC, hD, hE]; ring
      · have hA : (k - 1) / 2 = q + 2 := by omega
        have hB : (k - 2) / 2 = q + 1 := by omega
        have hC : (k - 2 - 1) / 2 = q + 1 := by omega
        have hD : (k - 2 - 2) / 2 = q := by omega
        have hE : k - 3 = 2 * q + 2 := by omega
        rw [hA, hB, hC, hD, hE]; ring

/-- Branch-matching helper for `theorem49_step_algebra`: combines the two branches of
`theorem47_boolean_composition_strong` and lifts from `N = M / 2` to `M`. -/
private theorem theorem49_step_combine {k M N n m ℓ θ D_f D : ℕ} (hk : 3 ≤ k)
    {c c_prev u v n_r m_r : ℝ} (hc0 : 0 < c) (hcp0 : 0 < c_prev)
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hN_le_M : (N : ℝ) ≤ (M : ℝ)) (hM_le_3N : (M : ℝ) ≤ 3 * (N : ℝ))
    (hLN_pos : 0 < 1 + Real.log (N : ℝ))
    (h1u : 1 - u = -sw19PolylogExp k)
    (hu_def : u = ((sw19PolylogNum (k - 2) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ))
    (hv_def : v = (4 - (sw19PolylogNum (k - 2) : ℝ)) / ((k + 1 : ℕ) : ℝ))
    (hnr_def : n_r = (c / 400) * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      (1 + Real.log (N : ℝ)) ^ (-u))
    (hmr_def : m_r = (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ (-v))
    (hn_ge_half : n_r / 2 ≤ (n : ℝ)) (hm_ge_half : m_r / 2 ≤ (m : ℝ))
    (hℓ1_ge_half : (1 + Real.log (N : ℝ)) / 2 ≤ ((ℓ + 1 : ℕ) : ℝ))
    (hbr2 : (n : ℝ) ≤ c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ))
    (hDf_ge : (min 1 c_prev / 2) * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
      (1 + Real.log (N : ℝ)) ^ (sw19PolylogExp (k - 2)) ≤ (D_f : ℝ))
    (hD : (D : ℝ) ≤ (min ((1 / 8) * c * (min 1 c_prev) *
        (c / 800) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ))) (c / 1600) / 3) *
      (M : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
      (1 + Real.log (M : ℝ)) ^ (sw19PolylogExp k)) :
    (D : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) * min (c * (m : ℝ) * (D_f : ℝ))
      (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ)) := by
  let LN := 1 + Real.log (N : ℝ)
  let Lnm := 1 + Real.log ((n + m : ℕ) : ℝ)
  let c_br1 : ℝ := (1 / 8) * c * (min 1 c_prev) * (c / 800) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ))
  let c_br2 : ℝ := c / 1600
  let c_base : ℝ := min c_br1 c_br2
  let c_step : ℝ := c_base / 3
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hc_step_pos : 0 < c_step := by dsimp only [c_step, c_base, c_br1, c_br2]; positivity
  have hnr_nn : 0 ≤ n_r := by rw [hnr_def]; positivity
  have hmr_nn : 0 ≤ m_r := by rw [hmr_def]; positivity
  have hL_pow_br1 : LN * LN ^ (-v) * (LN ^ (-u)) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
      LN ^ (sw19PolylogExp (k - 2)) = (LN ^ (sw19PolylogExp k))⁻¹ := by
    calc LN * LN ^ (-v) * (LN ^ (-u)) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
            LN ^ (sw19PolylogExp (k - 2))
        = LN ^ (1 : ℝ) * LN ^ (-v) * LN ^ ((-u) * (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ))) /
            LN ^ (sw19PolylogExp (k - 2)) := by
            rw [Real.rpow_one, ← Real.rpow_mul hLN_pos.le]
      _ = LN ^ (1 + -v + (-u) * (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) - sw19PolylogExp (k - 2)) := by
            rw [← Real.rpow_add hLN_pos, ← Real.rpow_add hLN_pos, ← Real.rpow_sub hLN_pos]
      _ = LN ^ (-sw19PolylogExp k) := by
            congr 1
            have hkm21 : (((k - 2 + 1 : ℕ) : ℝ)) = ((k - 1 : ℕ) : ℝ) := by
              have : k - 2 + 1 = k - 1 := by omega
              exact_mod_cast this
            dsimp only [sw19PolylogExp]
            rw [hu_def, hv_def, hkm21, sw19PolylogNum_rec hk, Nat.cast_add]
            have hnat1 : ((k + 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 2 := by
              have : k + 1 = (k - 1) + 2 := by omega
              exact_mod_cast this
            have hnat2 : ((k - 3 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) - 2 := by
              have : (k - 3) + 2 = k - 1 := by omega
              have hR : ((k - 3 : ℕ) : ℝ) + 2 = ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            have hnat1' : (k : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) + 2 := by
              push_cast at hnat1; exact hnat1
            field_simp [hk1_pos.ne', hkm1_pos.ne']
            push_cast
            rw [hnat1', hnat2]; ring
      _ = (LN ^ (sw19PolylogExp k))⁻¹ := Real.rpow_neg hLN_pos.le _
  have hN_pow_br1 : (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      ((N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) =
      (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1
    have hnat : ((k - 3 : ℕ) : ℝ) + 2 = ((k - 1 : ℕ) : ℝ) := by
      have : (k - 3) + 2 = k - 1 := by omega
      exact_mod_cast this
    calc (2 : ℝ) / ((k + 1 : ℕ) : ℝ) +
            (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ))
        = (2 : ℝ) / ((k + 1 : ℕ) : ℝ) + ((k - 3 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            congr 1; field_simp [hk1_pos.ne', hkm1_pos.ne']
      _ = (((k - 3 : ℕ) : ℝ) + 2) / ((k + 1 : ℕ) : ℝ) := by ring
      _ = ((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by rw [hnat]
  have hbr1_final : c_br1 * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) / LN ^ (sw19PolylogExp k) ≤
      ((ℓ + 1 : ℕ) : ℝ) * (c * (m : ℝ) * (D_f : ℝ)) := by
    have hnr_half : (c / 800) * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * LN ^ (-u) ≤ (n : ℝ) := by
      rw [hnr_def] at hn_ge_half; linarith
    have hn_rp := Real.rpow_le_rpow (by positivity) hnr_half
      (show (0 : ℝ) ≤ ((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at hn_rp
    have hDf_low : (min 1 c_prev / 2) *
        ((c / 800) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) *
          ((N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) *
          (LN ^ (-u)) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ))) / LN ^ (sw19PolylogExp (k - 2)) ≤ (D_f : ℝ) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_rp (by positivity))
        (Real.rpow_pos_of_pos hLN_pos _).le).trans hDf_ge
    have hinner : c * (m_r / 2) *
        ((min 1 c_prev / 2) *
          ((c / 800) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) *
            ((N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) *
            (LN ^ (-u)) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ))) / LN ^ (sw19PolylogExp (k - 2))) ≤
        c * (m : ℝ) * (D_f : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm_ge_half hc0.le) hDf_low (by positivity) (by positivity)
    have hprod_le := mul_le_mul hℓ1_ge_half hinner (by positivity) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) hprod_le
    dsimp only [c_br1]; rw [hmr_def]
    conv_lhs => rw [div_eq_mul_inv, ← hL_pow_br1, ← hN_pow_br1]
    ring
  have hbr2_final : c_br2 * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) / LN ^ (sw19PolylogExp k) ≤
      ((ℓ + 1 : ℕ) : ℝ) * (c * (θ : ℝ) / ((m : ℝ) * Lnm) - (n : ℝ)) := by
    have hprod : (LN / 2) * (n_r / 2) ≤ ((ℓ + 1 : ℕ) : ℝ) * (c * (θ : ℝ) / ((m : ℝ) * Lnm) - (n : ℝ)) :=
      mul_le_mul hℓ1_ge_half (hn_ge_half.trans hbr2) (by positivity) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) hprod
    dsimp only [c_br2]; rw [hnr_def]
    have hL_eq : LN * LN ^ (-u) = (LN ^ (sw19PolylogExp k))⁻¹ := by
      calc LN * LN ^ (-u) = LN ^ (1 : ℝ) * LN ^ (-u) := by rw [Real.rpow_one]
        _ = LN ^ (1 + -u) := (Real.rpow_add hLN_pos _ _).symm
        _ = LN ^ (-sw19PolylogExp k) := by rw [show (1 : ℝ) + -u = 1 - u by ring, h1u]
        _ = (LN ^ (sw19PolylogExp k))⁻¹ := Real.rpow_neg hLN_pos.le _
    rw [div_eq_mul_inv, ← hL_eq]; ring
  have hM_pow_le : (M : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
      3 * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_3N
      (show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
    rw [Real.mul_rpow (by positivity) hN_pos.le] at h1
    have h3_le : (3 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 3 := by
      calc (3 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((div_le_one hk1_pos).mpr (by exact_mod_cast (by omega : k - 1 ≤ k + 1)))
        _ = 3 := Real.rpow_one 3
    exact h1.trans (mul_le_mul_of_nonneg_right h3_le (by positivity))
  have hLN_le_LM : LN ≤ 1 + Real.log (M : ℝ) := by
    dsimp only [LN]; linarith [Real.log_le_log hN_pos hN_le_M]
  have hstep_to_N : c_step * (M : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
      (1 + Real.log (M : ℝ)) ^ (sw19PolylogExp k) ≤
      c_base * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) / LN ^ (sw19PolylogExp k) := by
    have hexp_nn : 0 ≤ sw19PolylogExp k := by dsimp only [sw19PolylogExp]; positivity
    have hden := Real.rpow_le_rpow hLN_pos.le hLN_le_LM hexp_nn
    have hnum_nn : 0 ≤ c_step * (M : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by positivity
    have h1 := div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos hLN_pos _) hden
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLN_pos _).le)
    have hmul := mul_le_mul_of_nonneg_left hM_pow_le hc_step_pos.le
    have hsimp : c_step * (3 * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) =
        c_base * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by dsimp only [c_step]; ring
    linarith
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  refine hD.trans (hstep_to_N.trans (le_min ?_ ?_))
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      (Real.rpow_pos_of_pos hLN_pos _).le).trans hbr1_final
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      (Real.rpow_pos_of_pos hLN_pos _).le).trans hbr2_final

/-- Helper for `theorem49_step_algebra`: lower-bounds `D_f = ⌊c_prev · n^{(k-3)/(k-1)} / L_n^{α_p}⌋`
by `(min 1 c_prev / 2) · n^{(k-3)/(k-1)} / LN^{α_p}` once `N` satisfies the `X7` threshold. -/
private theorem theorem49_step_Df_ge {k N n : ℕ} {c c_prev u : ℝ} (hk3 : 3 ≤ k)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hcp0 : 0 < c_prev) (hcp3 : k = 3 → 1 ≤ c_prev)
    (hN2 : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hu_pos : 0 < u)
    (hn_ge_half : ((c / 400) * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      (1 + Real.log (N : ℝ)) ^ (-u)) / 2 ≤ (n : ℝ))
    (hX7 : 1600 / (c * c_prev) *
      (1 + Real.log (N : ℝ)) ^ ((Nat.ceil |u| + 1) + (sw19PolylogNum (k - 2) + 1)) ≤
      (N : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) :
    let LN : ℝ := 1 + Real.log (N : ℝ)
    let D_f_r : ℝ := c_prev * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
      (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp (k - 2))
    (min 1 c_prev / 2) * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
      LN ^ (sw19PolylogExp (k - 2)) ≤ (Nat.floor D_f_r : ℝ) := by
  intro LN D_f_r
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hLN_ge1 : 1 ≤ LN := by dsimp only [LN]; linarith [Real.log_nonneg hN_ge1]
  have hLN_pos : 0 < LN := by linarith
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have hLn_le : 1 + Real.log (n : ℝ) ≤ LN := by
    dsimp only [LN]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith [Real.log_le_log hn_pos (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hnN)]
  have hLn_pos : 0 < 1 + Real.log (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith [Real.log_nonneg this]
  have hexp_nn : 0 ≤ sw19PolylogExp (k - 2) := by dsimp only [sw19PolylogExp]; positivity
  have hDfr_ge : c_prev * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
      LN ^ (sw19PolylogExp (k - 2)) ≤ D_f_r := by
    dsimp only [D_f_r]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLn_pos _)
      (Real.rpow_le_rpow hLn_pos.le hLn_le hexp_nn)
  by_cases hk3eq : k = 3
  · subst hk3eq
    have hzero : sw19PolylogExp 1 = 0 := by simp [sw19PolylogExp, sw19PolylogNum]
    have hDf_val : D_f_r = c_prev := by dsimp only [D_f_r]; simp [hzero]
    have h1_le : (1 : ℝ) ≤ D_f_r := by rw [hDf_val]; exact hcp3 rfl
    have hDf1 : (1 : ℝ) ≤ (Nat.floor D_f_r : ℝ) := by
      have : 1 ≤ Nat.floor D_f_r := Nat.one_le_iff_ne_zero.mpr (by
        intro hz; have hlt := Nat.lt_floor_add_one D_f_r
        rw [hz] at hlt; norm_num at hlt; linarith)
      exact_mod_cast this
    have hmin1 : min 1 c_prev ≤ 1 := min_le_left _ _
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one,
      show (3 - 2 : ℕ) = 1 by decide, hzero, div_one]
    linarith
  · have hk4 : 4 ≤ k := by omega
    have hkm3_pos : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 3)
    have hexp_le1 : ((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hkm1_pos).mpr (by exact_mod_cast (by omega : k - 3 ≤ k - 1))
    let B_u := Nat.ceil |u| + 1
    let B_p := sw19PolylogNum (k - 2) + 1
    have hDfr_ge2 : 2 ≤ D_f_r := by
      have hnr_half : (c / 800) * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * LN ^ (-u) ≤ (n : ℝ) := by
        dsimp only [LN]; linarith
      have hrp := Real.rpow_le_rpow (by positivity) hnr_half
        (show (0 : ℝ) ≤ ((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) by positivity)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at hrp
      have hc_rp : c / 800 ≤ (c / 800) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        have hc_le1 : c / 800 ≤ 1 := by linarith
        calc c / 800 = (c / 800) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (c / 800) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hc_le1 hexp_le1
      have hN_rp : (N : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          ((N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul hN_pos.le,
          show (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) =
            ((k - 3 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) by field_simp [hk1_pos.ne', hkm1_pos.ne']]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ k - 3)) hk1_pos.le)
      have hL_rp : (LN ^ B_u)⁻¹ ≤ (LN ^ (-u)) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul hLN_pos.le, ← Real.rpow_natCast LN B_u, ← Real.rpow_neg hLN_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hLN_ge1 ?_
        have hu_le : u ≤ (B_u : ℝ) := (le_abs_self u).trans
          ((Nat.le_ceil |u|).trans (by exact_mod_cast Nat.le_succ _))
        have hmul : u * (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ u :=
          mul_le_of_le_one_right hu_pos.le hexp_le1
        linarith
      have hpow_n : (c / 800) * (N : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (LN ^ B_u)⁻¹ ≤
          (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        refine le_trans ?_ hrp
        exact mul_le_mul (mul_le_mul hc_rp hN_rp (by positivity) (by positivity)) hL_rp
          (by positivity) (by positivity)
      have hLp : LN ^ (sw19PolylogExp (k - 2)) ≤ LN ^ B_p := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hLN_ge1 ?_
        dsimp only [sw19PolylogExp, B_p]
        have h1 : (sw19PolylogNum (k - 2) : ℝ) / (((k - 2 + 1 : ℕ) : ℝ)) ≤ (sw19PolylogNum (k - 2) : ℝ) :=
          div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ k - 2 + 1))
        push_cast at h1 ⊢; linarith
      have hlow : (c_prev * (c / 800)) * (N : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) / LN ^ (B_u + B_p) ≤
          c_prev * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) / LN ^ (sw19PolylogExp (k - 2)) := by
        have h1 : c_prev * ((c / 800) * (N : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (LN ^ B_u)⁻¹) / LN ^ B_p ≤
            c_prev * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) / LN ^ (sw19PolylogExp (k - 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow_n hcp0.le)
            (Real.rpow_pos_of_pos hLN_pos _) hLp
        refine le_trans (le_of_eq ?_) h1
        rw [pow_add]; field_simp [hLN_pos.ne']
      have hge2 : (2 : ℝ) ≤ (c_prev * (c / 800)) * (N : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) / LN ^ (B_u + B_p) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hX7 (show (0 : ℝ) ≤ c_prev * (c / 800) by positivity)
        have hsimp : c_prev * (c / 800) * (1600 / (c * c_prev) * LN ^ (B_u + B_p)) = 2 * LN ^ (B_u + B_p) := by
          field_simp [hc0.ne', hcp0.ne']; ring
        linarith
      exact hge2.trans (hlow.trans hDfr_ge)
    have hlt := Nat.lt_floor_add_one D_f_r
    have hhalf : D_f_r / 2 ≤ (Nat.floor D_f_r : ℝ) := by linarith
    have hmin : min 1 c_prev ≤ c_prev := min_le_right _ _
    calc (min 1 c_prev / 2) * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
            LN ^ (sw19PolylogExp (k - 2))
        ≤ (c_prev / 2) * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
            LN ^ (sw19PolylogExp (k - 2)) := by gcongr
      _ = (c_prev * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
            LN ^ (sw19PolylogExp (k - 2))) / 2 := by ring
      _ ≤ D_f_r / 2 := by linarith
      _ ≤ (Nat.floor D_f_r : ℝ) := hhalf

/-- Analytic step helper for Theorem 4.9 (`k ≥ 3`): given `c ∈ (0, 1)` and `c_prev > 0`, produces
a threshold `M₀ ≥ 16` and constant `c_step > 0` such that for every `M ≥ M₀` (`N = M / 2`), there
exist `(n, m, D_f)` satisfying all side conditions of `theorem47_boolean_composition_strong` and
matching the exact depth-`k` exponent `M^{(k - 1) / (k + 1)} / (1 + log M)^{sw19PolylogExp k}`. -/
private theorem theorem49_step_algebra {k : ℕ} (hk : 3 ≤ k) {c c_prev : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hcp0 : 0 < c_prev) (hcp3 : k = 3 → 1 ≤ c_prev) :
    ∃ (M₀ : ℕ) (c_step : ℝ), 16 ≤ M₀ ∧ 0 < c_step ∧
      ∀ M : ℕ, M₀ ≤ M →
        ∃ (n m D_f : ℕ),
          let N := M / 2
          let ℓ := ceilLog2 (n * m + 1)
          let θ := N / (6 * ℓ)
          2 ≤ n ∧ 1 ≤ m ∧ n + m ≤ N ∧ n * m ≤ N ∧ 1 ≤ θ ∧ 2 * (6 * ℓ) ≤ N ∧
          (D_f : ℝ) ≤ c_prev * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
            (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp (k - 2)) ∧
          (∀ D : ℕ, (D : ℝ) ≤ c_step * (M : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
              (1 + Real.log (M : ℝ)) ^ (sw19PolylogExp k) →
            (D : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) * min (c * (m : ℝ) * (D_f : ℝ))
              (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ))) := by
  let α_p : ℝ := (sw19PolylogNum (k - 2) : ℝ)
  let u : ℝ := (α_p + 2 * ((k - 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)
  let v : ℝ := (4 - α_p) / ((k + 1 : ℕ) : ℝ)
  let B_u : ℕ := Nat.ceil (|u|) + 1
  let B_v : ℕ := Nat.ceil (|v|) + 1
  let B_p : ℕ := sw19PolylogNum (k - 2) + 1
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ k - 1 := by omega
    exact_mod_cast (by omega : 0 < k - 1)
  have hu_pos : 0 < u := by dsimp only [u, α_p]; positivity
  have huv : u + v = 2 := by
    dsimp only [u, v]
    have hk_eq : ((k + 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 2 := by
      have : k + 1 = (k - 1) + 2 := by omega
      exact_mod_cast this
    field_simp [hk1_pos.ne']
    rw [hk_eq]; ring
  have h1u : 1 - u = -sw19PolylogExp k := by
    dsimp only [u, α_p, sw19PolylogExp]
    rw [sw19PolylogNum_rec hk, Nat.cast_add]
    have hk_sub : ((k + 1 : ℕ) : ℝ) - 2 * ((k - 1 : ℕ) : ℝ) = -(((k - 3 : ℕ) : ℝ)) := by
      have hnat : k + 1 + (k - 3) = 2 * (k - 1) := by omega
      have hR : ((k + 1 : ℕ) : ℝ) + ((k - 3 : ℕ) : ℝ) = 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hnum : ((k + 1 : ℕ) : ℝ) - ((sw19PolylogNum (k - 2) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ)) =
        -((sw19PolylogNum (k - 2) : ℝ) + ((k - 3 : ℕ) : ℝ)) := by linarith
    have h1 : 1 - ((sw19PolylogNum (k - 2) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) =
        -(((sw19PolylogNum (k - 2) : ℝ) + ((k - 3 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
      calc 1 - ((sw19PolylogNum (k - 2) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)
          = (((k + 1 : ℕ) : ℝ) - ((sw19PolylogNum (k - 2) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ))) /
              ((k + 1 : ℕ) : ℝ) := by field_simp [hk1_pos.ne']
        _ = -((sw19PolylogNum (k - 2) : ℝ) + ((k - 3 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by rw [hnum]
        _ = -(((sw19PolylogNum (k - 2) : ℝ) + ((k - 3 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by ring
    push_cast at h1 ⊢; exact h1
  -- Collect polynomial-vs-polylog thresholds via `exists_rpow_ge_mul_log_pow`:
  obtain ⟨X1, hX1_2, hX1⟩ := exists_rpow_ge_mul_log_pow
    (ε := ((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) (C := 1600 / c) (by positivity) (by positivity) B_u
  obtain ⟨X2, hX2_2, hX2⟩ := exists_rpow_ge_mul_log_pow
    (ε := (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) (C := 4) (by positivity) (by positivity) B_v
  obtain ⟨X3, hX3_2, hX3⟩ := exists_rpow_ge_mul_log_pow
    (ε := (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) (C := 2) (by positivity) (by positivity) B_u
  obtain ⟨X4, hX4_2, hX4⟩ := exists_rpow_ge_mul_log_pow
    (ε := ((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) (C := 2) (by positivity) (by positivity) B_v
  obtain ⟨X5, hX5_2, hX5⟩ := exists_rpow_ge_mul_log_pow
    (ε := (1 : ℝ) / 2) (C := 1600 / c) (by positivity) (by positivity) 2
  obtain ⟨X6, hX6_2, hX6⟩ := exists_rpow_ge_mul_log_pow
    (ε := (1 : ℝ)) (C := 48) (by positivity) (by positivity) 1
  obtain ⟨X7, hX7_2, hX7⟩ := exists_rpow_ge_mul_log_pow
    (ε := (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (C := 1600 / (c * c_prev)) (by positivity) (by positivity) (B_u + B_p)
  let N₀ := max (max (max X1 X2) (max X3 X4)) (max (max X5 X6) (max X7 16))
  let M₀ := 2 * N₀
  -- Branch 1 constant factor:
  let c_br1 : ℝ := (1 / 8) * c * (min 1 c_prev) * (c / 800) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ))
  let c_br2 : ℝ := c / 1600
  let c_base : ℝ := min c_br1 c_br2
  -- Relating `M` to `N = M / 2` (`M ≤ 3 * N` for `M ≥ 16`):
  let c_step : ℝ := c_base / (3 : ℝ)
  have hc_step_pos : 0 < c_step := by
    dsimp only [c_step, c_base, c_br1, c_br2]; positivity
  refine ⟨M₀, c_step, by dsimp only [M₀, N₀]; omega, hc_step_pos, fun M hM => ?_⟩
  let N := M / 2
  have hN_ge : N₀ ≤ N := by dsimp only [N, M₀] at *; omega
  have hN_ge16 : 16 ≤ N := le_trans (by dsimp only [N₀]; omega) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let LN := 1 + Real.log (N : ℝ)
  have hLN_ge1 : 1 ≤ LN := by dsimp only [LN]; linarith [Real.log_nonneg hN_ge1]
  have hLN_pos : 0 < LN := by linarith
  have hLN_u : LN ^ u ≤ LN ^ B_u := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hLN_ge1
      ((le_abs_self u).trans ((Nat.le_ceil |u|).trans (by exact_mod_cast Nat.le_succ _)))
  have hLN_v_pos : LN ^ v ≤ LN ^ B_v := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hLN_ge1
      ((le_abs_self v).trans ((Nat.le_ceil |v|).trans (by exact_mod_cast Nat.le_succ _)))
  have hLN_negv : LN ^ (-v) ≤ LN ^ B_v := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hLN_ge1
      ((neg_le_abs v).trans ((Nat.le_ceil |v|).trans (by exact_mod_cast Nat.le_succ _)))
  let n_r : ℝ := (c / 400) * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * LN ^ (-u)
  let m_r : ℝ := (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) * LN ^ (-v)
  let n := Nat.floor n_r
  let m := Nat.floor m_r
  -- 1. `4 ≤ n_r`, hence `2 ≤ n` and `n_r / 2 ≤ n ≤ n_r`:
  have hnr_ge4 : 4 ≤ n_r := by
    have h1 := hX1 (N : ℝ) (by exact_mod_cast (le_trans (by dsimp only [N₀]; omega) hN_ge : X1 ≤ N))
    have h2 : (1600 / c) * LN ^ u ≤ (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
      (mul_le_mul_of_nonneg_left hLN_u (by positivity)).trans h1
    have h3 : 4 ≤ (c / 400) * ((N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) / LN ^ u) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ c / 400 by positivity)
      have hsimp : (c / 400) * ((1600 / c) * LN ^ u) = 4 * LN ^ u := by field_simp [hc0.ne']; ring
      have h4 : 4 * LN ^ u ≤ (c / 400) * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by linarith
      rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hLN_pos u)]; linarith
    dsimp only [n_r]; rwa [Real.rpow_neg hLN_pos.le, ← div_eq_mul_inv, mul_div_assoc]
  have hn_le : (n : ℝ) ≤ n_r := Nat.floor_le (by linarith)
  have hn_ge_half : n_r / 2 ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one n_r; linarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  -- 2. `4 ≤ m_r`, hence `1 ≤ m` and `m_r / 2 ≤ m ≤ m_r`:
  have hmr_ge4 : 4 ≤ m_r := by
    have h1 := hX2 (N : ℝ) (by exact_mod_cast (le_trans (by dsimp only [N₀]; omega) hN_ge : X2 ≤ N))
    have h2 : 4 * LN ^ v ≤ (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
      (mul_le_mul_of_nonneg_left hLN_v_pos (by positivity)).trans h1
    dsimp only [m_r]; rw [Real.rpow_neg hLN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLN_pos v)]
    exact h2
  have hm_le : (m : ℝ) ≤ m_r := Nat.floor_le (by linarith)
  have hm_ge_half : m_r / 2 ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one m_r; linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  -- 3. `n + m ≤ N`:
  have hnm_le_N : n + m ≤ N := by
    have h1 := hX3 (N : ℝ) (by exact_mod_cast (le_trans (by dsimp only [N₀]; omega) hN_ge : X3 ≤ N))
    have h2 := hX4 (N : ℝ) (by exact_mod_cast (le_trans (by dsimp only [N₀]; omega) hN_ge : X4 ≤ N))
    have hnr_le_half : n_r ≤ (N : ℝ) / 2 := by
      have hLN_negu_le1 : LN ^ (-u) ≤ 1 := by
        rw [Real.rpow_neg hLN_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hLN_ge1 hu_pos.le)
      have hexp_sum : (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) + ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 := by
        have hnat : (k - 1) + 2 = k + 1 := by omega
        have hR : ((k - 1 : ℕ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        field_simp [hk1_pos.ne']; linarith
      have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLN_ge1)).trans h1
      have hN_fac : (N : ℝ) = (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hN_pos, hexp_sum, Real.rpow_one]
      have hmul : 2 * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (N : ℝ) := by
        conv_rhs => rw [hN_fac]
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left h2_le (by positivity)
      calc n_r ≤ 1 * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * 1 := by
            dsimp only [n_r]; gcongr; linarith
        _ ≤ (N : ℝ) / 2 := by linarith
    have hmr_le_half : m_r ≤ (N : ℝ) / 2 := by
      have hexp_sum : ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) + (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 := by
        have hnat : (k - 1) + 2 = k + 1 := by omega
        have hR : ((k - 1 : ℕ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        field_simp [hk1_pos.ne']; linarith
      have h2_le : 2 * LN ^ (-v) ≤ (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
        (mul_le_mul_of_nonneg_left hLN_negv (by positivity)).trans h2
      have hN_fac : (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hN_pos, hexp_sum, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_left h2_le
        (show (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) by positivity)
      have hmr2 : 2 * m_r ≤ (N : ℝ) := by
        dsimp only [m_r]; conv_rhs => rw [hN_fac]
        linarith
      linarith
    have hR : ((n + m : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  -- 4. Product identity `n_r * m_r = (c / 400) * N * LN ^ (-2)`:
  have hprod_nr_mr : n_r * m_r = (c / 400) * (N : ℝ) / LN ^ 2 := by
    dsimp only [n_r, m_r]
    have hN_add : (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
        (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      have hnat : (k - 1) + 2 = k + 1 := by omega
      have hR : ((k - 1 : ℕ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [show (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) + ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 by
        field_simp [hk1_pos.ne']; linarith, Real.rpow_one]
    have hL_add : LN ^ (-u) * LN ^ (-v) = (LN ^ 2)⁻¹ := by
      rw [← Real.rpow_add hLN_pos, show -u + -v = -((2 : ℕ) : ℝ) by push_cast; linarith,
        Real.rpow_neg hLN_pos.le, Real.rpow_natCast]
    calc (c / 400) * (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * LN ^ (-u) *
            ((N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) * LN ^ (-v))
        = (c / 400) * ((N : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            (N : ℝ) ^ ((2 : ℝ) / ((k + 1 : ℕ) : ℝ))) * (LN ^ (-u) * LN ^ (-v)) := by ring
      _ = (c / 400) * (N : ℝ) * (LN ^ 2)⁻¹ := by rw [hN_add, hL_add]
      _ = (c / 400) * (N : ℝ) / LN ^ 2 := by ring
  -- 5. Lower bound `N^(1/2) ≤ n * m`, giving `LN / 2 ≤ ℓ + 1` and `2 * (6 * ℓ) ≤ N`:
  let ℓ := ceilLog2 (n * m + 1)
  let L := 6 * ℓ
  let θ := N / L
  have hnm_pos1 : 1 ≤ n * m := Nat.mul_pos (by omega) (by omega)
  have hnm_ge_sqrt : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) * (m : ℝ) := by
    have h5 := hX5 (N : ℝ) (by exact_mod_cast (le_trans (by dsimp only [N₀]; omega) hN_ge : X5 ≤ N))
    have hN_sq : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have h4_le : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ n_r * m_r := by
      rw [hprod_nr_mr, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ (c / 400) * (N : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      have hlhs : (c / 400) * (N : ℝ) ^ ((1 : ℝ) / 2) * ((1600 / c) * LN ^ 2) =
          4 * (N : ℝ) ^ ((1 : ℝ) / 2) * LN ^ 2 := by field_simp [hc0.ne']; ring
      have hrhs : (c / 400) * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) =
          (c / 400) * (N : ℝ) := by rw [mul_assoc, ← hN_sq]
      linarith
    calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (n_r / 2) * (m_r / 2) := by linarith
      _ ≤ (n : ℝ) * (m : ℝ) := mul_le_mul hn_ge_half hm_ge_half (by positivity) (Nat.cast_nonneg _)
  have hℓ1_ge_half : LN / 2 ≤ ((ℓ + 1 : ℕ) : ℝ) := by
    have h2ℓ_nat : n * m + 1 ≤ 2 ^ ℓ := Nat.le_pow_clog (by decide : 1 < 2) (n * m + 1)
    have h2ℓ : ((n * m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h2ℓ_nat
    have hN_lt : (N : ℝ) ^ ((1 : ℝ) / 2) < (2 : ℝ) ^ ℓ := by
      have : (n : ℝ) * (m : ℝ) < ((n * m + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hlog := Real.log_lt_log (by positivity) hN_lt
    rw [Real.log_rpow hN_pos, Real.log_pow] at hlog
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
    have hℓ_ge : Real.log (N : ℝ) / 2 ≤ (ℓ : ℝ) := by
      have : (ℓ : ℝ) * Real.log 2 ≤ (ℓ : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hlog2_le1
      linarith
    push_cast; dsimp only [LN]; linarith
  have hLnm_le_LN : 1 + Real.log ((n + m : ℕ) : ℝ) ≤ LN := by
    dsimp only [LN]
    have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    linarith [Real.log_le_log hnm_pos (show ((n + m : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hnm_le_N)]
  have hL_le : (L : ℝ) ≤ 24 * LN := by
    have hnm_le_sq : n * m + 1 ≤ (n + m) ^ 2 := by
      have h1 : n * m + 1 ≤ n * m + n * m := by omega
      have h2 : (n + m) ^ 2 = n ^ 2 + 2 * (n * m) + m ^ 2 := by ring
      omega
    have h1 : ℓ ≤ 2 * (Nat.log 2 (n + m) + 1) := by
      dsimp only [ℓ, ceilLog2]
      have hclog : Nat.clog 2 (n * m + 1) ≤ Nat.clog 2 ((n + m) ^ 2) := Nat.clog_mono_right 2 hnm_le_sq
      have hpow : (n + m) ^ 2 < 2 ^ (2 * (Nat.log 2 (n + m) + 1)) := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + m)
        calc (n + m) ^ 2 < (2 ^ (Nat.log 2 (n + m) + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
          _ = 2 ^ (2 * (Nat.log 2 (n + m) + 1)) := by rw [← pow_mul, mul_comm]
      exact hclog.trans (Nat.clog_le_of_le_pow hpow.le)
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hnatlog : (Nat.log 2 (n + m) : ℝ) ≤ 2 * Real.log ((n + m : ℕ) : ℝ) := by
      have hle : ((2 ^ Nat.log 2 (n + m) : ℕ) : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + m ≠ 0)
      have hl := Real.log_le_log (by positivity) hle
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
      have : (Nat.log 2 (n + m) : ℝ) * (1 / 2) ≤ (Nat.log 2 (n + m) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
      linarith
    have hℓ_R : (ℓ : ℝ) ≤ 4 * (1 + Real.log ((n + m : ℕ) : ℝ)) := by
      have h1R : (ℓ : ℝ) ≤ 2 * ((Nat.log 2 (n + m) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    dsimp only [L]; push_cast; linarith
  have h48_le_N : 48 * LN ≤ (N : ℝ) := by
    have h6 := hX6 (N : ℝ) (by exact_mod_cast (le_trans (by dsimp only [N₀]; omega) hN_ge : X6 ≤ N))
    simpa [Real.rpow_one, pow_one] using h6
  have h2L_le_N : 2 * L ≤ N := by
    have : ((2 * L : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hL_pos : 1 ≤ L := by
    have hℓ1 : 1 ≤ ℓ := ceilLog2_succ_pos (Nat.mul_pos (by omega) (by omega))
    dsimp only [L]; omega
  have hθ1 : 1 ≤ θ := Nat.div_pos (by omega) hL_pos
  have hθ_ge : (N : ℝ) / (48 * LN) ≤ (θ : ℝ) := by
    have hdiv : N ≤ 2 * (θ * L) := by
      have hmod : θ * L + N % L = N := by
        dsimp only [θ]; rw [mul_comm]; exact Nat.div_add_mod N L
      have hrem : N % L < L := Nat.mod_lt N hL_pos
      have hL_le_θL : L ≤ θ * L := Nat.le_mul_of_pos_left L hθ1
      omega
    have hdivR : (N : ℝ) ≤ 2 * ((θ : ℝ) * (L : ℝ)) := by exact_mod_cast hdiv
    have hmul : (θ : ℝ) * (L : ℝ) ≤ (θ : ℝ) * (24 * LN) :=
      mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hnm_prod_le_N : n * m ≤ N := by
    have h1 : (n : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
      have h2 : (n : ℝ) * (m : ℝ) ≤ (c / 400) * (N : ℝ) / LN ^ 2 := by
        calc (n : ℝ) * (m : ℝ) ≤ n_r * m_r := mul_le_mul hn_le hm_le (Nat.cast_nonneg _) (by linarith)
          _ = (c / 400) * (N : ℝ) / LN ^ 2 := hprod_nr_mr
      have h3 : (c / 400) * (N : ℝ) / LN ^ 2 ≤ (c / 400) * (N : ℝ) :=
        div_le_self (by positivity) (one_le_pow₀ hLN_ge1)
      have h4 : (c / 400) * (N : ℝ) ≤ 1 * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith : c / 400 ≤ 1) hN_pos.le
      linarith
    exact_mod_cast h1
  let D_f_r : ℝ := c_prev * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
    (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp (k - 2))
  let D_f := Nat.floor D_f_r
  have hDfr_nn : 0 ≤ D_f_r := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hLn_pos : 0 < 1 + Real.log (n : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
    dsimp only [D_f_r]; positivity
  refine ⟨n, m, D_f, hn2, hm1, hnm_le_N, hnm_prod_le_N, hθ1, h2L_le_N, Nat.floor_le hDfr_nn, fun D hD => ?_⟩
  -- 6. Bound Branch 2: `c * θ / (m * Lnm) - n ≥ n`:
  let Lnm := 1 + Real.log ((n + m : ℕ) : ℝ)
  have hLnm_pos : 0 < Lnm := by
    have : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + m)
    dsimp only [Lnm]; linarith [Real.log_nonneg this]
  have hbr2 : (n : ℝ) ≤ c * (θ : ℝ) / ((m : ℝ) * Lnm) - (n : ℝ) := by
    have h1 : 2 * (n : ℝ) * ((m : ℝ) * Lnm) ≤ c * (θ : ℝ) := by
      have hnm_prod : (n : ℝ) * (m : ℝ) ≤ (c / 400) * (N : ℝ) / LN ^ 2 := by
        calc (n : ℝ) * (m : ℝ) ≤ n_r * m_r := mul_le_mul hn_le hm_le (Nat.cast_nonneg _) (by linarith)
          _ = (c / 400) * (N : ℝ) / LN ^ 2 := hprod_nr_mr
      have h2 : 2 * (n : ℝ) * ((m : ℝ) * Lnm) ≤ 2 * ((c / 400) * (N : ℝ) / LN ^ 2) * LN := by
        have := mul_le_mul hnm_prod hLnm_le_LN hLnm_pos.le (by positivity)
        linarith
      have h3 : 2 * ((c / 400) * (N : ℝ) / LN ^ 2) * LN = (c / 200) * ((N : ℝ) / LN) := by
        field_simp [hLN_pos.ne']; ring
      have h4 : (c / 200) * ((N : ℝ) / LN) ≤ c * ((N : ℝ) / (48 * LN)) := by
        have : c * ((N : ℝ) / (48 * LN)) = (c / 48) * ((N : ℝ) / LN) := by field_simp [hLN_pos.ne']
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith : c / 200 ≤ c / 48) (div_nonneg hN_pos.le hLN_pos.le)
      have h5 : c * ((N : ℝ) / (48 * LN)) ≤ c * (θ : ℝ) := mul_le_mul_of_nonneg_left hθ_ge hc0.le
      linarith
    have hdiv : 2 * (n : ℝ) ≤ c * (θ : ℝ) / ((m : ℝ) * Lnm) :=
      (le_div_iff₀ (by positivity)).mpr h1
    linarith
  -- 7. Bound Branch 1 via `theorem49_step_Df_ge`:
  have hDf_ge : (min 1 c_prev / 2) * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) /
      LN ^ (sw19PolylogExp (k - 2)) ≤ (D_f : ℝ) :=
    theorem49_step_Df_ge hk hc0 hc1.le hcp0 hcp3 (by omega) (by omega) (by omega) hu_pos hn_ge_half
      (hX7 (N : ℝ) (by exact_mod_cast (le_trans (by dsimp only [N₀]; omega) hN_ge : X7 ≤ N)))
  -- 8. Combine Branch 1 and Branch 2 via `theorem49_step_combine`:
  exact theorem49_step_combine hk hc0 hcp0 hN_pos
    (by exact_mod_cast (by dsimp only [N]; omega : N ≤ M))
    (by exact_mod_cast (by dsimp only [N]; omega : M ≤ 3 * N))
    hLN_pos h1u rfl rfl rfl rfl hn_ge_half hm_ge_half hℓ1_ge_half hbr2 hDf_ge hD

/-- Strong-induction engine for Sherstov–Wu Theorem 4.9 producing a `IsBottomAndMonotone`
`LayeredCircuit` of exact depth `k ≥ 1`, polynomial size `(n + 2) ^ E_k`, bottom fan-in
`O(log n)` (for `k ≠ 2`), and threshold degree
`Ω(n^{(k - 1) / (k + 1)} · (1 + log n)^{-(1 / (k + 1)) ⌈(k - 2) / 2⌉ ⌊(k - 2) / 2⌋})`. -/
theorem theorem49_layered_induction :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (c_k : ℝ) (E_k B_k : ℕ), 0 < c_k ∧ (k = 1 → 1 ≤ c_k) ∧ 1 ≤ E_k ∧ 1 ≤ B_k ∧
        ∀ n : ℕ, 2 ≤ n →
          ∃ C : LayeredCircuit,
            C.varCount = n ∧
            C.IsBottomAndMonotone ∧
            C.layers.length = k ∧
            (k ≠ 2 → C.bottomFanIn ≤ B_k * (Nat.log 2 n + 1)) ∧
            LayeredCircuit.wiresAfter C.baseWires C.layers ≤ (n + 2) ^ E_k ∧
            ∀ D : ℕ, (D : ℝ) ≤ c_k * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
                (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k) →
              HasBoolConvexApproxDegGe (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ
                (fun x : Fin n → Bool => some (C.eval (List.ofFn x))) D := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      by_cases hk1 : k = 1
      · subst hk1
        refine ⟨1, 2, 1, by norm_num, fun _ => le_rfl, by decide, by decide, fun n hn => ?_⟩
        obtain ⟨hv, hm, hl, hbf, hwa, hev⟩ := dictatorLayeredCircuit_spec (n := n) (k := 1) (by omega) le_rfl
        refine ⟨dictatorLayeredCircuit n 1, hv, hm, hl, fun _ => by omega, ?_, fun D hD => ?_⟩
        · rw [hwa]; nlinarith
        · have hzero : sw19PolylogExp 1 = 0 := by simp [sw19PolylogExp, sw19PolylogNum]
          simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, hzero, mul_one, div_one] at hD
          have hD1 : D ≤ 1 := by exact_mod_cast hD
          by_cases hD0 : D = 0
          · subst hD0; intro P _; exact Nat.zero_le _
          · have hDeq : D = 1 := by omega
            subst hDeq
            have hdict := dictator_hasBoolConvexApproxDegGe_one (n := n) (by omega)
            intro P hP
            refine hdict P (fun v hv => ?_)
            have hp := hP v hv
            simpa only [hev] using hp
      · by_cases hk2 : k = 2
        · subst hk2
          refine ⟨1 / 4, 2, 1, by norm_num, fun h => by omega, by decide, by decide, fun n hn => ?_⟩
          by_cases hn4 : n < 4
          · obtain ⟨hv, hm, hl, hbf, hwa, hev⟩ := dictatorLayeredCircuit_spec (n := n) (k := 2) (by omega) (by decide)
            refine ⟨dictatorLayeredCircuit n 2, hv, hm, hl, fun h => absurd rfl h, ?_, fun D hD => ?_⟩
            · rw [hwa]; nlinarith
            · have hzero : sw19PolylogExp 2 = 0 := by simp [sw19PolylogExp, sw19PolylogNum]
              simp only [show (2 - 1 : ℕ) = 1 by decide, show (2 + 1 : ℕ) = 3 by decide,
                Nat.cast_one, Nat.cast_ofNat, hzero, Real.rpow_zero, div_one] at hD
              have hn_le4 : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
              have hcube : (n : ℝ) ^ ((1 : ℝ) / 3) < 4 := by
                have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le4 (show (0 : ℝ) ≤ 1 / 3 by positivity)
                have h2 : (4 : ℝ) ^ ((1 : ℝ) / 3) < 4 := by
                  have hlt : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (4 : ℝ) ^ (3 : ℕ) := by
                    rw [← Real.rpow_natCast ((4 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
                    norm_num
                  by_contra hge
                  have hge' : (4 : ℝ) ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) := not_lt.mp hge
                  have := pow_le_pow_left₀ (by norm_num) hge' 3
                  linarith
                linarith
              have hD0 : D = 0 := by
                have : (D : ℝ) < 1 := by linarith
                have : D < 1 := by exact_mod_cast this
                omega
              subst hD0; intro P _; exact Nat.zero_le _
          · have hn_ge4 : 4 ≤ n := by omega
            let m := Nat.floor (((n : ℝ) / 4) ^ ((1 : ℝ) / 3))
            have hm_le_r : (m : ℝ) ≤ ((n : ℝ) / 4) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
            have hmn : m * (4 * m ^ 2) ≤ n := by
              have h1 : (m : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) / 4 := by
                calc (m : ℝ) ^ (3 : ℕ) ≤ (((n : ℝ) / 4) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
                      pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_r 3
                  _ = (n : ℝ) / 4 := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                      norm_num
              have h2 : ((m * (4 * m ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
              exact_mod_cast h2
            have h4r_ge1 : (1 : ℝ) ≤ ((n : ℝ) / 4) ^ ((1 : ℝ) / 3) :=
              Real.one_le_rpow (by
                have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
                linarith) (by positivity)
            have hm1 : 1 ≤ m := by
              have hlt := Nat.lt_floor_add_one (((n : ℝ) / 4) ^ ((1 : ℝ) / 3))
              by_contra h0; have hm0 : m = 0 := by omega
              change ((n : ℝ) / 4) ^ ((1 : ℝ) / 3) < (m : ℝ) + 1 at hlt
              rw [hm0] at hlt; norm_num at hlt; linarith
            have hm_ge : (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) := by
              have hlt := Nat.lt_floor_add_one (((n : ℝ) / 4) ^ ((1 : ℝ) / 3))
              have hhalf : (((n : ℝ) / 4) ^ ((1 : ℝ) / 3)) / 2 ≤ (m : ℝ) := by
                have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
                linarith
              have h4cube : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
                have hle : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                by_contra hgt
                have hgt' : (2 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := not_le.mp hgt
                have := pow_lt_pow_left₀ hgt' (by norm_num) (by decide : 3 ≠ 0)
                linarith
              have hdiv : (n : ℝ) ^ ((1 : ℝ) / 3) / 4 ≤ (((n : ℝ) / 4) ^ ((1 : ℝ) / 3)) / 2 := by
                rw [Real.div_rpow (Nat.cast_nonneg n) (by norm_num)]
                rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
                have := mul_le_mul_of_nonneg_left h4cube (show (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) by positivity)
                linarith
              linarith
            obtain ⟨hmono, hlen, hwa, hev⟩ := mpDualLayeredCircuit_spec hmn
            refine ⟨mpDualLayeredCircuit n m, rfl, hmono, hlen, fun h => absurd rfl h, ?_, fun D hD => ?_⟩
            · rw [hwa]
              have hm_le_n : m ≤ n := le_trans (Nat.le_mul_of_pos_right m (by positivity)) hmn
              nlinarith
            · have hzero : sw19PolylogExp 2 = 0 := by simp [sw19PolylogExp, sw19PolylogNum]
              simp only [show (2 - 1 : ℕ) = 1 by decide, show (2 + 1 : ℕ) = 3 by decide,
                Nat.cast_one, Nat.cast_ofNat, hzero, Real.rpow_zero, div_one] at hD
              have hD_le_m : D ≤ m := by exact_mod_cast (hD.trans hm_ge)
              have hmp_deg : HasBoolConvexApproxDegGe (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ
                  (fun z : Fin (m * (4 * m ^ 2)) → Bool =>
                    some (SherstovApproxDegreeDualCore.minskyPapertBool m z)) m := by
                have hmp' : HasBoolConvexApproxDegGe (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ
                    (fun z : Fin (m * (4 * m ^ 2)) → Bool =>
                      some (SherstovApproxDegreeDualCore.minskyPapertBool m z)) ((m - 1) + 1) :=
                  (hasBoolConvexApproxDegGe_threshold_iff _).mpr
                    (SherstovApproxDegreeDualCore.minskyPapert_thresholdDeg_lb hm1 (by omega))
                simpa [Nat.sub_add_cancel hm1] using hmp'
              have hpad := hasBoolConvexApproxDegGe_of_pad hmn
                (F := fun x : Fin n → Bool => some ((mpDualLayeredCircuit n m).eval (List.ofFn x)))
                (fun x => by
                  rw [hev x, RS10SmoothDualMPPolyCore.mpBool_eq_not_minskyPapertBool]
                  simp)
                hmp_deg
              exact fun P hP => hD_le_m.trans (hpad P hP)
        · -- Inductive step `k ≥ 3`:
          have hk3 : 3 ≤ k := by omega
          obtain ⟨c_prev, E_prev, B_prev, hcp0, hcp1, hEp1, hBp1, hprev⟩ :=
            ih (k - 2) (by omega) (by omega)
          obtain ⟨c, hc0, hc1, hT47⟩ := theorem47_boolean_composition_strong
          obtain ⟨M₀, c_step, hM₀16, hc_step0, hstep⟩ :=
            theorem49_step_algebra hk3 hc0 hc1 hcp0 (fun h3 => hcp1 (by omega))
          let E_k := max (max E_prev 10) (Nat.clog 2 k + 2)
          let B_k := 24
          -- Shrink constant so `M < M₀` gives `D ≤ 1` (covered by `dictatorLayeredCircuit M k`):
          let c_k : ℝ := min c_step (1 / ((M₀ : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))))
          have hc_k0 : 0 < c_k := by
            have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
            dsimp only [c_k]; positivity
          refine ⟨c_k, E_k, B_k, hc_k0, fun h => by omega,
            le_trans (by decide : 1 ≤ 10) (le_trans (le_max_right E_prev 10) (le_max_left _ _)),
            by dsimp only [B_k]; omega, fun M hM2 => ?_⟩
          by_cases hMbig : M₀ ≤ M
          · -- Large `M ≥ M₀`: compose `C_prev n` with `theorem47` compressor, then `padVars M`!
            obtain ⟨n, m, D_f, hn2, hm1, hnm_le_N, hnm_prod_le_N, hθ1, h2L_le_N, hDf_le, hD_step⟩ :=
              hstep M hMbig
            set N := M / 2
            set ℓ := ceilLog2 (n * m + 1)
            set L := 6 * ℓ
            set θ := N / L
            obtain ⟨C_p, hCp_var, hCp_mono, hCp_dep, _, hCp_sz, hCp_deg⟩ := hprev n hn2
            have hN1 : 1 ≤ N := by dsimp only [N]; omega
            obtain ⟨G, H, hH_eq, hG_dnf, hT47_deg⟩ := hT47 n m N (by omega) hm1 hN1
            -- Extract block predicates `h i j : (Fin L → Bool) → Bool`:
            let h : Fin n → Fin m → (Fin L → Bool) → Bool := fun i j =>
              Classical.choose (hG_dnf i j)
            have hh_spec : ∀ (i : Fin n) (j : Fin m) (X : Fin θ → Fin L → Bool),
                decide (∃ t : Fin θ, h i j (X t) = true) =
                  decide (1 ≤ G X (finProdFinEquiv (i, j))) := fun i j =>
              (Classical.choose_spec (Classical.choose_spec (hG_dnf i j))).1
            have hθL_le_N : θ * L ≤ N := Nat.div_mul_le_self N L
            let C_comp := composeMonotoneAndOrAnd (θ := θ) (N := N) C_p h
            obtain ⟨hCc_mono, hCc_dep, hCc_bf, hCc_sz, hCc_ev⟩ :=
              composeMonotoneAndOrAnd_spec hθL_le_N C_p hCp_var hCp_mono h
            have h2N_le_M : 2 * N ≤ M := by dsimp only [N]; omega
            let C_M := C_comp.padVars M
            obtain ⟨hCM_var, hCM_mono, hCM_dep, hCM_bf, hCM_sz, hCM_ev⟩ :=
              C_comp.padVars_spec (N := M) (by exact h2N_le_M) hCc_mono
            refine ⟨C_M, hCM_var, hCM_mono, by rw [hCM_dep, hCc_dep, hCp_dep]; omega, ?_, ?_, ?_⟩
            · -- Bottom fan-in `≤ 24 * (Nat.log 2 M + 1)`:
              intro _
              rw [hCM_bf]
              have hnm_le_M2 : n * m + 1 ≤ M ^ 2 := by
                have : n + m ≤ M := by omega
                nlinarith
              have hℓ_le : ℓ ≤ 2 * (Nat.log 2 M + 1) := by
                dsimp only [ℓ, ceilLog2]
                have hclog := Nat.clog_mono_right 2 hnm_le_M2
                have hpow : M ^ 2 < 2 ^ (2 * (Nat.log 2 M + 1)) := by
                  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
                  calc M ^ 2 < (2 ^ (Nat.log 2 M + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
                    _ = 2 ^ (2 * (Nat.log 2 M + 1)) := by rw [← pow_mul, mul_comm]
                exact hclog.trans (Nat.clog_le_of_le_pow hpow.le)
              calc C_comp.bottomFanIn ≤ L := hCc_bf
                _ = 6 * ℓ := rfl
                _ ≤ 6 * (2 * (Nat.log 2 M + 1)) := Nat.mul_le_mul_left 6 hℓ_le
                _ ≤ B_k * (Nat.log 2 M + 1) := by dsimp only [B_k]; omega
            · -- Polynomial size `≤ (M + 2) ^ E_k`:
              rw [hCM_sz]
              have h2L_pow : 2 ^ L ≤ (4 * N) ^ 6 := by
                have h2ℓ : 2 ^ ℓ ≤ 2 * (n * m + 1) := by
                  have hlt : 1 < n * m + 1 := by
                    have hnm1 : 1 ≤ n * m := Nat.mul_pos (by omega) (by omega)
                    omega
                  have hℓ_eq : ℓ = Nat.clog 2 (n * m + 1) := rfl
                  rw [hℓ_eq]
                  have hpos : 1 ≤ Nat.clog 2 (n * m + 1) := ceilLog2_succ_pos (Nat.mul_pos (by omega) (by omega))
                  have hprev_lt : 2 ^ (Nat.clog 2 (n * m + 1) - 1) < n * m + 1 :=
                    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlt
                  calc 2 ^ Nat.clog 2 (n * m + 1)
                      = 2 * 2 ^ (Nat.clog 2 (n * m + 1) - 1) := by
                          rw [← pow_succ', Nat.sub_add_cancel hpos]
                    _ ≤ 2 * (n * m + 1) := Nat.mul_le_mul_left 2 hprev_lt.le
                have h2ℓ_le : 2 ^ ℓ ≤ 4 * N := h2ℓ.trans (by omega)
                calc 2 ^ L = (2 ^ ℓ) ^ 6 := by dsimp only [L]; rw [← pow_mul, mul_comm]
                  _ ≤ (4 * N) ^ 6 := Nat.pow_le_pow_left h2ℓ_le 6
              have hθ_le_N : θ ≤ N := Nat.div_le_self N L
              have h4N_le : 4 * N ≤ 2 * (M + 2) := by dsimp only [N]; omega
              have hCp_le : LayeredCircuit.wiresAfter C_p.baseWires C_p.layers ≤ (M + 2) ^ E_prev :=
                hCp_sz.trans (Nat.pow_le_pow_left (by omega : n + 2 ≤ M + 2) E_prev)
              have hEk_ge10 : 10 ≤ E_k := le_trans (le_max_right E_prev 10) (le_max_left _ _)
              have hEk_geEp : E_prev ≤ E_k := le_trans (le_max_left E_prev 10) (le_max_left _ _)
              have hterm1 : θ * 2 ^ L ≤ 64 * (M + 2) ^ 7 := by
                calc θ * 2 ^ L ≤ (M + 2) * (4 * N) ^ 6 :=
                      Nat.mul_le_mul (by omega) h2L_pow
                  _ ≤ (M + 2) * (2 * (M + 2)) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4N_le 6)
                  _ = 64 * (M + 2) ^ 7 := by ring
              have hM2_ge18 : 18 ≤ M + 2 := by omega
              have hpow79 : 64 * (M + 2) ^ 7 ≤ (M + 2) ^ 9 := by
                have h64 : 64 ≤ (M + 2) ^ 2 :=
                  (by decide : 64 ≤ 18 ^ 2).trans (Nat.pow_le_pow_left hM2_ge18 2)
                calc 64 * (M + 2) ^ 7 ≤ (M + 2) ^ 2 * (M + 2) ^ 7 := Nat.mul_le_mul_right _ h64
                  _ = (M + 2) ^ 9 := by ring
              have hCcv : C_comp.varCount = 2 * N := rfl
              have hrest_le : 2 * N + n * m + (M - C_comp.varCount) ≤ (M + 2) ^ 9 := by
                rw [hCcv]
                have h1 : 2 * N + n * m + (M - 2 * N) ≤ 2 * (M + 2) := by omega
                have h2 : 2 * (M + 2) ≤ (M + 2) ^ 2 := by
                  rw [sq]; exact Nat.mul_le_mul_right (M + 2) (by omega)
                exact (h1.trans h2).trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 9))
              have hsum_all : LayeredCircuit.wiresAfter C_comp.baseWires C_comp.layers + (M - C_comp.varCount) ≤
                  (M + 2) ^ 9 + (M + 2) ^ 9 + LayeredCircuit.wiresAfter C_p.baseWires C_p.layers := by
                change LayeredCircuit.wiresAfter C_comp.baseWires C_comp.layers ≤ _ at hCc_sz
                have h2 : θ * 2 ^ L ≤ (M + 2) ^ 9 := hterm1.trans hpow79
                omega
              by_cases hEp9 : E_prev ≤ 9
              · have hCp9 : LayeredCircuit.wiresAfter C_p.baseWires C_p.layers ≤ (M + 2) ^ 9 :=
                  hCp_le.trans (Nat.pow_le_pow_right (by omega) hEp9)
                have h3 : 3 * (M + 2) ^ 9 ≤ (M + 2) ^ E_k := by
                  calc 3 * (M + 2) ^ 9 ≤ (M + 2) * (M + 2) ^ 9 := Nat.mul_le_mul_right _ (by omega)
                    _ = (M + 2) ^ 10 := by ring
                    _ ≤ (M + 2) ^ E_k := Nat.pow_le_pow_right (by omega) hEk_ge10
                exact hsum_all.trans (by omega)
              · have hEp10 : 10 ≤ E_prev := by omega
                have h3n : 3 * (n + 2) ≤ 2 * (M + 2) := by dsimp only [N] at hnm_le_N; omega
                have hpow_half : 2 * (n + 2) ^ E_prev ≤ (M + 2) ^ E_prev := by
                  have h1 : 3 ^ E_prev * (n + 2) ^ E_prev ≤ 2 ^ E_prev * (M + 2) ^ E_prev := by
                    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h3n E_prev
                  have h2 : 2 * 2 ^ E_prev ≤ 3 ^ E_prev := by
                    have h32 : 2 * 2 ^ 10 ≤ 3 ^ 10 := by decide
                    have hge : 2 ^ 10 * 3 ^ (E_prev - 10) ≥ 2 ^ E_prev := by
                      have : 2 ^ (E_prev - 10) ≤ 3 ^ (E_prev - 10) := Nat.pow_le_pow_left (by decide) _
                      calc 2 ^ E_prev = 2 ^ 10 * 2 ^ (E_prev - 10) := by rw [← pow_add, Nat.add_sub_of_le hEp10]
                        _ ≤ 2 ^ 10 * 3 ^ (E_prev - 10) := Nat.mul_le_mul_left _ this
                    calc 2 * 2 ^ E_prev ≤ 2 * (2 ^ 10 * 3 ^ (E_prev - 10)) := Nat.mul_le_mul_left 2 hge
                      _ = (2 * 2 ^ 10) * 3 ^ (E_prev - 10) := by ring
                      _ ≤ 3 ^ 10 * 3 ^ (E_prev - 10) := Nat.mul_le_mul_right _ h32
                      _ = 3 ^ E_prev := by rw [← pow_add, Nat.add_sub_of_le hEp10]
                  have h3 : 2 ^ E_prev * (2 * (n + 2) ^ E_prev) ≤ 2 ^ E_prev * (M + 2) ^ E_prev := by
                    calc 2 ^ E_prev * (2 * (n + 2) ^ E_prev)
                        = (2 * 2 ^ E_prev) * (n + 2) ^ E_prev := by ring
                      _ ≤ 3 ^ E_prev * (n + 2) ^ E_prev := Nat.mul_le_mul_right _ h2
                      _ ≤ 2 ^ E_prev * (M + 2) ^ E_prev := h1
                  exact Nat.le_of_mul_le_mul_left h3 (pow_pos (by decide) E_prev)
                have hCp_half : 2 * LayeredCircuit.wiresAfter C_p.baseWires C_p.layers ≤ (M + 2) ^ E_k :=
                  (Nat.mul_le_mul_left 2 hCp_sz).trans (hpow_half.trans
                    (Nat.pow_le_pow_right (by omega) hEk_geEp))
                have h4_le : 4 * (M + 2) ^ 9 ≤ (M + 2) ^ E_k := by
                  calc 4 * (M + 2) ^ 9 ≤ (M + 2) * (M + 2) ^ 9 := Nat.mul_le_mul_right _ (by omega)
                    _ = (M + 2) ^ 10 := by ring
                    _ ≤ (M + 2) ^ E_k := Nat.pow_le_pow_right (by omega) hEk_ge10
                exact hsum_all.trans (by omega)
            · -- Threshold degree lower bound:
              intro D hD
              have hD_step' : (D : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) * min (c * (m : ℝ) * (D_f : ℝ))
                  (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((n + m : ℕ) : ℝ))) - (n : ℝ)) := by
                refine hD_step D (hD.trans ?_)
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
              have hDf_deg : HasBoolConvexApproxDegGe (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ
                  (fun z : Fin n → Bool => some (C_p.eval (List.ofFn z))) D_f := by
                refine hCp_deg D_f ?_
                have h1 : k - 2 - 1 = k - 3 := by omega
                have h2 : k - 2 + 1 = k - 1 := by omega
                rw [h1, h2]; exact hDf_le
              have hcomp_deg := (hT47_deg (convex_Ioi (0 : ℝ)) (convex_Iio (0 : ℝ)) convex_univ
                hDf_deg (Or.inl ⟨hθ1, hD_step'⟩)).1
              have hmon_deg := hasBoolConvexApproxDegGe_of_monotonize
                (F := fun x : Fin (2 * N) → Bool => some (C_comp.eval (List.ofFn x)))
                (fun x => by
                  rw [hCc_ev x, hH_eq]
                  congr 1; congr 1; congr 1; funext i
                  dsimp only [sw19AndOrAndMap, mpStarFun]
                  congr 1; refine propext ?_
                  constructor
                  · intro hall j
                    have hj := decide_eq_true (hall j)
                    rw [hh_spec i j] at hj
                    exact of_decide_eq_true hj
                  · intro hall j
                    have hj := decide_eq_true (hall j)
                    rw [← hh_spec i j] at hj
                    exact of_decide_eq_true hj)
                hcomp_deg
              exact hasBoolConvexApproxDegGe_of_pad h2N_le_M
                (F := fun x : Fin M → Bool => some (C_M.eval (List.ofFn x)))
                (fun x => by rw [hCM_ev x]; rfl)
                hmon_deg
          · -- Small `2 ≤ M < M₀`: dictator circuit of depth `k`, where `D ≤ 1`:
            obtain ⟨hv, hm, hl, hbf, hwa, hev⟩ :=
              dictatorLayeredCircuit_spec (n := M) (k := k) (by omega) (by omega)
            refine ⟨dictatorLayeredCircuit M k, hv, hm, hl, fun _ => by dsimp only [B_k]; omega, ?_, fun D hD => ?_⟩
            · rw [hwa]
              have hM2_ge4 : 4 ≤ M + 2 := by omega
              have hEk_clog : Nat.clog 2 k + 2 ≤ E_k := le_max_right _ _
              have hk_le : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by decide : 1 < 2) k
              have hpow1 : (M + 2) * (M + 2) ^ (Nat.clog 2 k + 1) ≤ (M + 2) ^ E_k := by
                rw [← pow_succ']
                exact Nat.pow_le_pow_right (by omega) hEk_clog
              have h2_le : 2 ^ Nat.clog 2 k ≤ (M + 2) ^ Nat.clog 2 k :=
                Nat.pow_le_pow_left (by omega) _
              have hpow2 : M + k ≤ (M + 2) * (M + 2) ^ (Nat.clog 2 k + 1) := by
                have hge1 : 1 ≤ (M + 2) ^ Nat.clog 2 k := Nat.one_le_pow _ _ (by omega)
                have hmul : 2 * (M + 2) ^ Nat.clog 2 k ≤ (M + 2) ^ (Nat.clog 2 k + 1) := by
                  rw [pow_succ, mul_comm ((M + 2) ^ Nat.clog 2 k) (M + 2)]
                  exact Nat.mul_le_mul_right _ (by omega)
                calc M + k ≤ (M + 2) + 2 ^ Nat.clog 2 k := by omega
                  _ ≤ (M + 2) + (M + 2) ^ Nat.clog 2 k := by omega
                  _ ≤ (M + 2) * (M + 2) ^ Nat.clog 2 k + (M + 2) * (M + 2) ^ Nat.clog 2 k := by
                      have h1 : M + 2 ≤ (M + 2) * (M + 2) ^ Nat.clog 2 k :=
                        Nat.le_mul_of_pos_right (M + 2) hge1
                      have h2 : (M + 2) ^ Nat.clog 2 k ≤ (M + 2) * (M + 2) ^ Nat.clog 2 k :=
                        Nat.le_mul_of_pos_left _ (by omega)
                      omega
                  _ = (M + 2) * (2 * (M + 2) ^ Nat.clog 2 k) := by ring
                  _ ≤ (M + 2) * (M + 2) ^ (Nat.clog 2 k + 1) := Nat.mul_le_mul_left _ hmul
              exact hpow2.trans hpow1
            · have hM_lt : (M : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : M ≤ M₀)
              have hM_pow : (M : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
                  (M₀ : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow (Nat.cast_nonneg M) hM_lt (by positivity)
              have hLM_ge1 : (1 : ℝ) ≤ (1 + Real.log (M : ℝ)) ^ (sw19PolylogExp k) := by
                have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
                exact Real.one_le_rpow (by linarith [Real.log_nonneg hM1R])
                  (by dsimp only [sw19PolylogExp]; positivity)
              have hD_le1 : (D : ℝ) ≤ 1 := by
                have hM0_pos : (0 : ℝ) < (M₀ : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
                  have : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
                  positivity
                calc (D : ℝ) ≤ c_k * (M : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
                        (1 + Real.log (M : ℝ)) ^ (sw19PolylogExp k) := hD
                  _ ≤ c_k * (M : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
                      div_le_self (by positivity) hLM_ge1
                  _ ≤ (1 / (M₀ : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) *
                        (M₀ : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
                      mul_le_mul (min_le_right _ _) hM_pow (by positivity) (by positivity)
                  _ = 1 := by field_simp [hM0_pos.ne']
              have hD1 : D ≤ 1 := by exact_mod_cast hD_le1
              by_cases hD0 : D = 0
              · subst hD0; intro P _; exact Nat.zero_le _
              · have hDeq : D = 1 := by omega
                subst hDeq
                have hdict := dictator_hasBoolConvexApproxDegGe_one (n := M) (by omega)
                intro P hP
                exact hdict P (fun v hv => by simpa only [hev] using hP v hv)

/-- **Theorem 4.9 of Sherstov–Wu (Depth-`k` Monotone `AC⁰` Threshold Degree Lower Bound):**
For every fixed integer `k ≥ 1`, there exist constants `c_k > 0` and `E_k, B_k ≥ 1` such that for
every `n ≥ 2`, there is an explicit `mod3`-free monotone depth-`≤ k` `AC0Circuit` `C` on `n`
variables of polynomial size `C.gates.length ≤ (n + 2) ^ E_k` (and bottom fan-in
`≤ B_k * (Nat.log 2 n + 1)` when `k ≠ 2`) whose Boolean function `f x = C.eval (List.ofFn x)`
has threshold degree strictly greater than every integer
`d < ⌊c_k · n^{(k - 1) / (k + 1)} · (1 + log n)^{-(1 / (k + 1)) ⌈(k - 2) / 2⌉ ⌊(k - 2) / 2⌋}⌋`. -/
theorem sw19_theorem_4_9_ac0_threshold_deg (k : ℕ) (hk : 1 ≤ k) :
    ∃ (c_k : ℝ) (E_k B_k : ℕ), 0 < c_k ∧ 1 ≤ E_k ∧ 1 ≤ B_k ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ (C : AC0Circuit) (L_C : LayeredCircuit),
          C = L_C.toAC0Circuit ∧
          C.varCount = n ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          (∀ g ∈ C.gates, ∀ i : ℕ, g ≠ AC0GateOp.neg i) ∧
          C.depth ≤ k ∧
          C.gates.length ≤ (n + 2) ^ E_k ∧
          (k ≠ 2 → L_C.bottomFanIn ≤ B_k * (Nat.log 2 n + 1)) ∧
          ∀ d : ℕ, ((d + 1 : ℕ) : ℝ) ≤ c_k * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
              (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k) →
            ¬ SherstovApproxDegreeDualCore.HasThresholdDegLe
                (SherstovApproxDegreeDualCore.sgnFn fun x : Fin n → Bool => C.eval (List.ofFn x)) d := by
  obtain ⟨c_k, E_k, B_k, hck0, _, hEk1, hBk1, hfam⟩ := theorem49_layered_induction k hk
  refine ⟨c_k, E_k, B_k, hck0, hEk1, hBk1, fun n hn => ?_⟩
  obtain ⟨L_C, hvar, hmono, hdep, hbf, hsz, hdeg⟩ := hfam n hn
  obtain ⟨_, hwf, hnomod, hmon_ac0, hac0_dep, hac0_sz, hac0_ev⟩ := L_C.toAC0Circuit_spec hmono.2.1
  refine ⟨L_C.toAC0Circuit, L_C, rfl, by simp [LayeredCircuit.toAC0Circuit, hvar], hwf, hnomod,
    hmon_ac0 hmono.1, by omega, by rw [hac0_sz]; exact hsz, hbf, fun d hd => ?_⟩
  have hconv := hdeg (d + 1) hd
  rw [hasBoolConvexApproxDegGe_threshold_iff] at hconv
  have heq_f : (fun x : Fin n → Bool => L_C.toAC0Circuit.eval (List.ofFn x)) =
      (fun x : Fin n → Bool => L_C.eval (List.ofFn x)) := funext fun x => hac0_ev (List.ofFn x)
  rw [heq_f]
  exact hconv

/-- **Theorem 1.1 of Sherstov–Wu (Near-Linear `Ω(n^{1 - ε})` Threshold Degree in `AC⁰`):**
For every `ε > 0`, there exist a constant depth `k ≥ 1`, polynomial size exponent `E ≥ 1`, and
constant `c > 0` such that for all `n ≥ 2`, an explicit monotone depth-`≤ k` `AC0Circuit` on `n`
variables of size `≤ (n + 2) ^ E` has threshold degree `> ⌊c · n^{1 - ε}⌋` (breaking the `√n`
barrier as soon as `ε < 1 / 2`, i.e., for all `k ≥ 4`). -/
theorem sw19_theorem_1_1_ac0_near_linear_threshold_deg {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (k E : ℕ) (c : ℝ), 1 ≤ k ∧ 1 ≤ E ∧ 0 < c ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ C : AC0Circuit,
          C.varCount = n ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          (∀ g ∈ C.gates, ∀ i : ℕ, g ≠ AC0GateOp.neg i) ∧
          C.depth ≤ k ∧ C.gates.length ≤ (n + 2) ^ E ∧
          ∀ d : ℕ, ((d + 1 : ℕ) : ℝ) ≤ c * (n : ℝ) ^ (1 - ε) →
            ¬ SherstovApproxDegreeDualCore.HasThresholdDegLe
                (SherstovApproxDegreeDualCore.sgnFn fun x : Fin n → Bool => C.eval (List.ofFn x)) d := by
  let k := Nat.ceil (2 / ε) + 1
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  obtain ⟨c_k, E_k, B_k, hck0, hEk1, _, hfam⟩ := sw19_theorem_4_9_ac0_threshold_deg k hk1
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hgap_pos : 0 < ((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 - ε) := by
    have h2 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have hlt : 2 / ε < ((k + 1 : ℕ) : ℝ) := by dsimp only [k]; push_cast; linarith
    have h2lt' : (2 : ℝ) < ((k + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    have hdiv : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε := (div_lt_iff₀ hk1_pos).mpr (by linarith)
    have hnat : ((k - 1 : ℕ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) := by
      have : (k - 1) + 2 = k + 1 := by omega
      exact_mod_cast this
    have heq : ((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - (2 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      field_simp [hk1_pos.ne']; linarith
    linarith
  let B := sw19PolylogNum k + 1
  obtain ⟨N₀, hN₀2, hN₀⟩ := exists_rpow_ge_mul_log_pow hgap_pos (show (0 : ℝ) < 1 / c_k by positivity) B
  let c : ℝ := min 1 (1 / (2 * (N₀ : ℝ) ^ (1 - ε)))
  have hc0 : 0 < c := by
    have : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
    dsimp only [c]; positivity
  refine ⟨k, E_k, c, hk1, hEk1, hc0, fun n hn => ?_⟩
  obtain ⟨C, L_C, _, hvar, hwf, hnomod, hmon, hdep, hsz, _, hdeg⟩ := hfam n hn
  refine ⟨C, hvar, hwf, hnomod, hmon, hdep, hsz, fun d hd => ?_⟩
  by_cases hn_big : N₀ ≤ n
  · refine hdeg d (hd.trans ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hLn_ge1 : 1 ≤ 1 + Real.log (n : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
    have hLn_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
    have hB_le : (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k) ≤ (1 + Real.log (n : ℝ)) ^ B := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hLn_ge1 ?_
      dsimp only [sw19PolylogExp, B]
      have h1 : (sw19PolylogNum k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (sw19PolylogNum k : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ k + 1))
      push_cast at h1 ⊢; linarith
    have hpow_g := hN₀ (n : ℝ) (by exact_mod_cast hn_big)
    have h1 : (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k) ≤ c_k * (n : ℝ) ^
        (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 - ε)) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_g hck0.le
      have hsimp : c_k * (1 / c_k * (1 + Real.log (n : ℝ)) ^ B) = (1 + Real.log (n : ℝ)) ^ B := by
        field_simp [hck0.ne']
      linarith
    have hc_le1 : c ≤ 1 := min_le_left _ _
    have hsplit : (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
        (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 - ε)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLn_pos _), hsplit]
    calc c * (n : ℝ) ^ (1 - ε) * (1 + Real.log (n : ℝ)) ^ (sw19PolylogExp k)
        ≤ 1 * (n : ℝ) ^ (1 - ε) * (c_k * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 - ε))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc_le1 (by positivity)) h1 (by positivity) (by positivity)
      _ = c_k * ((n : ℝ) ^ (1 - ε) * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 - ε))) := by ring
  · -- Small `n < N₀`: `c * n^{1 - ε} ≤ 1 / 2 < 1 ≤ d + 1`, contradiction!
    exfalso
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : n ≤ N₀)
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by linarith : 0 ≤ 1 - ε)
    have hN0_pos : (0 : ℝ) < (N₀ : ℝ) ^ (1 - ε) := by
      have : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
      positivity
    have hhalf : c * (n : ℝ) ^ (1 - ε) ≤ 1 / 2 := by
      calc c * (n : ℝ) ^ (1 - ε) ≤ (1 / (2 * (N₀ : ℝ) ^ (1 - ε))) * (N₀ : ℝ) ^ (1 - ε) :=
            mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity)
        _ = 1 / 2 := by field_simp [hN0_pos.ne']
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos d)
    linarith

/-! ## Section 4: Threshold Degree of `MP*_m|_{≤ m² log m}` and Surjectivity (Theorem 4.11 & Corollary 4.12) -/

/-- `TriVal`-encoded Minsky–Papert predicate `MP*_m(v) = decide (∀ j, 1 ≤ v j)` on `Fin m → ℕ`. -/
def mpStarTriVal (m : ℕ) (v : Fin m → ℕ) : TriVal :=
  some (decide (∀ j : Fin m, 1 ≤ v j))

/-- **Theorem 4.11 of Sherstov–Wu (`deg_±(MP*_m|_{≤ m² (1 + log m)}) = Ω(m)`):**
There exists an absolute constant `c > 0` such that for every `m ≥ 1` and every weight cap `θ`
with `m ^ 2 * (1 + Real.log m) ≤ θ`, the threshold degree of `MP*_m` restricted to the discrete
ball `weightBoundedSet m θ = {v ∈ ℕ^m : ∑ v_j ≤ θ}` is at least `⌊c · m⌋`. -/
theorem sw19_theorem_4_11_mpStar_lb :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m θ D : ℕ), 1 ≤ m →
        (m : ℝ) ^ 2 * (1 + Real.log (m : ℝ)) ≤ (θ : ℝ) →
        (D : ℝ) ≤ c * (m : ℝ) →
        HasConvexApproxDegGe (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ
          (weightBoundedSet m θ) (mpStarTriVal m) D := by
  obtain ⟨c, hc0, hc1, hT46⟩ := theorem46_mpStar_composition_real
  refine ⟨c / 8, by positivity, fun m θ D hm hθ hD => ?_⟩
  by_cases hm_small : (c / 8) * (m : ℝ) < 1
  · have hD0 : D = 0 := by
      have : (D : ℝ) < 1 := lt_of_le_of_lt hD hm_small
      have : D < 1 := by exact_mod_cast this
      omega
    subst hD0; intro P _; exact Nat.zero_le _
  · have hcm_ge1 : 1 ≤ (c / 8) * (m : ℝ) := not_lt.mp hm_small
    have hθ_ge1 : 1 ≤ θ := by
      have hLm : 1 ≤ 1 + Real.log (m : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm)]
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (1 + Real.log (m : ℝ)) := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      exact_mod_cast (h1.trans hθ)
    let f : (Fin 1 → Bool) → TriVal := fun z => some (z 0)
    have hf_deg : HasBoolConvexApproxDegGe (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ f 1 :=
      dictator_hasBoolConvexApproxDegGe_one (n := 1) le_rfl
    have hlog_cmp : 1 + Real.log ((1 + m : ℕ) : ℝ) ≤ 2 * (1 + Real.log (m : ℝ)) := by
      have h1m : ((1 + m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 1 + m ≤ 2 * m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hl := Real.log_le_log (by positivity) h1m
      rw [Real.log_mul (by norm_num) hm_pos.ne'] at hl
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
      linarith
    have hD_le_min : (D : ℝ) ≤ min (c * (m : ℝ) * ((1 : ℕ) : ℝ))
        (c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((1 + m : ℕ) : ℝ))) - ((1 : ℕ) : ℝ)) := by
      refine hD.trans (le_min (by push_cast; linarith) ?_)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hLm_pos : 0 < 1 + Real.log (m : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm)]
      have hL1m_pos : 0 < 1 + Real.log ((1 + m : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ 1 + m))]
      have h1 : (c / 2) * (m : ℝ) ≤ c * (θ : ℝ) / ((m : ℝ) * (1 + Real.log ((1 + m : ℕ) : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        calc (c / 2) * (m : ℝ) * ((m : ℝ) * (1 + Real.log ((1 + m : ℕ) : ℝ)))
            ≤ (c / 2) * (m : ℝ) * ((m : ℝ) * (2 * (1 + Real.log (m : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_cmp hm_pos.le) (by positivity)
          _ = c * ((m : ℝ) ^ 2 * (1 + Real.log (m : ℝ))) := by ring
          _ ≤ c * (θ : ℝ) := mul_le_mul_of_nonneg_left hθ hc0.le
      push_cast at h1 ⊢; linarith
    have h46 := (hT46 (n := 1) (m := m) (θ := θ) (D_f := 1)
      le_rfl hm hθ_ge1 (convex_Ioi (0 : ℝ)) (convex_Iio (0 : ℝ)) convex_univ hf_deg).1
    intro P hP
    let Q : MvPolynomial (Fin (1 * m)) ℝ :=
      MvPolynomial.aeval (fun j : Fin m => MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), j))) P
    have hQ_eval : ∀ v : Fin (1 * m) → ℕ,
        MvPolynomial.eval (fun k => (v k : ℝ)) Q =
        MvPolynomial.eval (fun j : Fin m => (v (finProdFinEquiv (0, j)) : ℝ)) P := fun v => by
      dsimp only [Q]; clear hP h46
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p j hp =>
          rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
    have hQ_deg : Q.totalDegree ≤ P.totalDegree :=
      aeval_totalDegree_le_of_deg_le_one _ (fun j => (MvPolynomial.totalDegree_X (R := ℝ) _).le) P
    have hQ_approx : IsPolyApproxOn (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ
        (weightBoundedSet (1 * m) θ) (mpStarCompose f) Q := fun v hv => by
      have hv_wt : vecWeight v ≤ θ := (Finset.mem_filter.mp hv).2
      let v' : Fin m → ℕ := fun j => v (finProdFinEquiv (0, j))
      have hv'_wt : vecWeight v' ≤ θ := by
        dsimp only [vecWeight] at hv_wt ⊢
        calc ∑ j : Fin m, v' j
            = ∑ p : Fin 1 × Fin m, v (finProdFinEquiv p) := by rw [Fintype.sum_prod_type]; simp [v']
          _ = ∑ k : Fin (1 * m), v k := Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
          _ ≤ θ := hv_wt
      have hv'_ball : v' ∈ weightBoundedSet m θ := by
        refine Finset.mem_filter.mpr ⟨(mem_boxSet _ _).mpr fun j => ?_, hv'_wt⟩
        exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hv'_wt
      have hPv := hP v' hv'_ball
      rw [hQ_eval v]
      simpa only [f, mpStarCompose, mpStarFun, mpStarTriVal, v'] using hPv
    have hdeg_R : (D : ℝ) ≤ (Q.totalDegree : ℝ) := hD_le_min.trans (h46 Q hQ_approx)
    exact (by exact_mod_cast hdeg_R : D ≤ Q.totalDegree).trans hQ_deg

/-- Surjectivity Boolean function `SURJ_{n, r} : (Fin n → Fin r) → Bool`, outputting `true` iff
every codomain element `j : Fin r` is hit by some `i : Fin n`. -/
def surjBool {n r : ℕ} (x : Fin n → Fin r) : Bool :=
  decide (∀ j : Fin r, ∃ i : Fin n, x i = j)

/-- One-hot basis encoding of `x : Fin n → Fin r` as an `n × r` real matrix with a single `1`
in each row (`(i, j) ↦ if x i = j then 1 else 0`). -/
def surjBasisVec {n r : ℕ} (x : Fin n → Fin r) (p : Fin n × Fin r) : ℝ :=
  if p.2 = x p.1 then 1 else 0

/-- `HasSurjThresholdDegGe n r D` states that every real polynomial `P : MvPolynomial (Fin n × Fin r) ℝ`
sign-representing `SURJ_{n, r}` on `{e₁, ..., e_r}^n` has total degree at least `D`. -/
def HasSurjThresholdDegGe (n r D : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin n × Fin r) ℝ,
    (∀ x : Fin n → Fin r,
      (surjBool x = false → 0 < MvPolynomial.eval (surjBasisVec x) P) ∧
      (surjBool x = true → MvPolynomial.eval (surjBasisVec x) P < 0)) →
    D ≤ P.totalDegree

/-- **Corollary 4.12 of Sherstov–Wu (Threshold Degree of Surjectivity `SURJ_{n, r}`):**
There exists an absolute constant `c > 0` such that for all integers `1 < r < n`,
`deg_±(SURJ_{n, r}) ≥ c · min(r - 1, ⌊√((n - r) / (1 + log (n - r)))⌋)`. -/
theorem sw19_corollary_4_12_surj_lb :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n r D : ℕ), 1 < r → r < n →
        let r' := min (r - 1) (Nat.floor (Real.sqrt (((n - r : ℕ) : ℝ) /
          (1 + Real.log ((n - r : ℕ) : ℝ)))))
        (D : ℝ) ≤ c * (r' : ℝ) →
        HasSurjThresholdDegGe n r D := by
  obtain ⟨c, hc0, h411⟩ := sw19_theorem_4_11_mpStar_lb
  refine ⟨c, hc0, fun n r D hr1 hrn hD => ?_⟩
  let r' := min (r - 1) (Nat.floor (Real.sqrt (((n - r : ℕ) : ℝ) /
    (1 + Real.log ((n - r : ℕ) : ℝ)))))
  by_cases hr'0 : r' = 0
  · have hD0 : D = 0 := by
      have h1 : (D : ℝ) ≤ 0 := by
        have h2 : (D : ℝ) ≤ c * (r' : ℝ) := hD
        rw [hr'0, Nat.cast_zero, mul_zero] at h2; exact h2
      have h3 : (D : ℝ) = 0 := le_antisymm h1 (Nat.cast_nonneg D)
      exact_mod_cast h3
    subst hD0; intro P _; exact Nat.zero_le _
  · have hr'1 : 1 ≤ r' := by omega
    have hr'_lt_r : r' < r := by
      have : r' ≤ r - 1 := min_le_left _ _
      omega
    -- Step 1: Show `r'^2 * (1 + Real.log r') ≤ n - (r - r')`:
    let θ := n - (r - r')
    have hθ_ge : (r' : ℝ) ^ 2 * (1 + Real.log (r' : ℝ)) ≤ (θ : ℝ) := by
      have hnr1 : 1 ≤ n - r := by omega
      have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r)
      have hLnr_ge1 : 1 ≤ 1 + Real.log ((n - r : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n - r : ℕ) : ℝ) by exact_mod_cast hnr1)]
      have hLnr_pos : 0 < 1 + Real.log ((n - r : ℕ) : ℝ) := by linarith
      have hr'_le_sqrt : (r' : ℝ) ≤ Real.sqrt (((n - r : ℕ) : ℝ) / (1 + Real.log ((n - r : ℕ) : ℝ))) := by
        have h1 : (r' : ℝ) ≤ (Nat.floor (Real.sqrt (((n - r : ℕ) : ℝ) /
            (1 + Real.log ((n - r : ℕ) : ℝ)))) : ℝ) := by exact_mod_cast min_le_right _ _
        exact h1.trans (Nat.floor_le (Real.sqrt_nonneg _))
      have hr'_sq : (r' : ℝ) ^ 2 ≤ ((n - r : ℕ) : ℝ) / (1 + Real.log ((n - r : ℕ) : ℝ)) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg r') hr'_le_sqrt 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hr'_le_nr : (r' : ℝ) ≤ ((n - r : ℕ) : ℝ) := by
        have h1 : (r' : ℝ) ≤ (r' : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
          nlinarith
        exact h1.trans (hr'_sq.trans (div_le_self hnr_pos.le hLnr_ge1))
      have hLr'_le : 1 + Real.log (r' : ℝ) ≤ 1 + Real.log ((n - r : ℕ) : ℝ) := by
        linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < r')) hr'_le_nr]
      have hprod : (r' : ℝ) ^ 2 * (1 + Real.log (r' : ℝ)) ≤ ((n - r : ℕ) : ℝ) := by
        calc (r' : ℝ) ^ 2 * (1 + Real.log (r' : ℝ))
            ≤ (((n - r : ℕ) : ℝ) / (1 + Real.log ((n - r : ℕ) : ℝ))) *
                (1 + Real.log ((n - r : ℕ) : ℝ)) :=
              mul_le_mul hr'_sq hLr'_le (by
                linarith [Real.log_nonneg (show (1 : ℝ) ≤ (r' : ℝ) by exact_mod_cast hr'1)]) (by positivity)
          _ = ((n - r : ℕ) : ℝ) := div_mul_cancel₀ _ hLnr_pos.ne'
      have hnr_le_θ : ((n - r : ℕ) : ℝ) ≤ (θ : ℝ) := by
        exact_mod_cast (show n - r ≤ θ by dsimp only [θ]; omega)
      exact hprod.trans hnr_le_θ
    have h411_deg := h411 r' θ D hr'1 hθ_ge hD
    -- Step 2: Symmetrize `P` via `symmetrize_basis_poly` and apply linear substitution `r → r'`:
    intro P hP
    obtain ⟨R, hR_deg, hR_eval⟩ := symmetrize_basis_poly P
    let subMap : Fin r → MvPolynomial (Fin r') ℝ := fun j =>
      if hj : j.val < r' then MvPolynomial.X ⟨j.val, hj⟩
      else if j.val + 1 < r then 1
      else MvPolynomial.C (((n - (r - r' - 1) : ℕ) : ℝ)) - ∑ i : Fin r', MvPolynomial.X i
    let Q : MvPolynomial (Fin r') ℝ := MvPolynomial.aeval subMap R
    have hQ_deg : Q.totalDegree ≤ R.totalDegree :=
      aeval_totalDegree_le_of_deg_le_one subMap (fun j => by
        dsimp only [subMap]
        split_ifs
        · exact (MvPolynomial.totalDegree_X (R := ℝ) _).le
        · simp
        · refine (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1) ?_)
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
          exact (MvPolynomial.totalDegree_X (R := ℝ) i).le) R
    -- Verify `Q` sign-represents `mpStarTriVal r'` on `weightBoundedSet r' θ`:
    have hQ_approx : IsPolyApproxOn (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) Set.univ
        (weightBoundedSet r' θ) (mpStarTriVal r') Q := fun v hv => by
      have hv_wt : vecWeight v ≤ θ := (Finset.mem_filter.mp hv).2
      let w : Fin r → ℕ := fun j =>
        if hj : j.val < r' then v ⟨j.val, hj⟩
        else if j.val + 1 < r then 1
        else n - (r - r' - 1) - vecWeight v
      have hw_sum : vecWeight w = n := by
        dsimp only [vecWeight]
        have hsplit : (∑ j : Fin r, w j) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r'), w j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin r => r' ≤ j.val ∧ j.val + 1 < r), w j) +
            w ⟨r - 1, by omega⟩ := by
          have hlast : (∑ j : Fin r, w j) =
              (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val + 1 < r), w j) + w ⟨r - 1, by omega⟩ := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => j.val + 1 < r)]
            congr 1
            have hsing : Finset.univ.filter (fun j : Fin r => ¬ j.val + 1 < r) = {⟨r - 1, by omega⟩} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
              omega
            rw [hsing, Finset.sum_singleton]
          rw [hlast]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin r => j.val + 1 < r))
            (fun j : Fin r => j.val < r')]
          congr 1 <;> refine Finset.sum_congr
            (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            fun _ _ => rfl
        rw [hsplit]
        have hs1 : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r'), w j) = vecWeight v := by
          dsimp only [vecWeight]
          symm
          refine Finset.sum_bij (fun i _ => ⟨i.val, lt_trans i.isLt hr'_lt_r⟩)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ => by simp [w, i.isLt])
        have hs2 : (∑ j ∈ Finset.univ.filter (fun j : Fin r => r' ≤ j.val ∧ j.val + 1 < r), w j) =
            r - r' - 1 := by
          have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin r => r' ≤ j.val ∧ j.val + 1 < r), w j = 1 := fun j hj => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            have hnot : ¬ j.val < r' := by omega
            dsimp only [w]; simp only [hnot, ↓reduceDIte, h2, ↓reduceIte]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter (fun j : Fin r => r' ≤ j.val ∧ j.val + 1 < r)).card =
              (Finset.Ico r' (r - 1)).card :=
            Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_Ico.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
              (fun _ _ _ _ h => Fin.ext h)
              (fun k hk => ⟨⟨k, by have := Finset.mem_Ico.mp hk; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hkc := Finset.mem_Ico.mp hk
                  dsimp only; omega⟩, rfl⟩)
          rw [hcard, Nat.card_Ico]; omega
        have hs3 : w ⟨r - 1, by omega⟩ = n - (r - r' - 1) - vecWeight v := by
          have hnot1 : ¬ r - 1 < r' := by omega
          have hnot2 : ¬ (r - 1) + 1 < r := by omega
          dsimp only [w]; simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
        rw [hs1, hs2, hs3]; dsimp only [θ] at hv_wt; omega
      have hQ_eq_R : MvPolynomial.eval (fun i => (v i : ℝ)) Q = MvPolynomial.eval (fun j => (w j : ℝ)) R := by
        dsimp only [Q]; rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
        have heq_fn : (fun j : Fin r => MvPolynomial.eval (fun i => (v i : ℝ)) (subMap j)) =
            (fun j : Fin r => (w j : ℝ)) := funext fun j => by
          dsimp only [subMap, w]
          split_ifs with h1 h2
          · simp
          · simp
          · simp only [map_sub, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
            have hle : vecWeight v ≤ n - (r - r' - 1) := by dsimp only [θ] at hv_wt; omega
            rw [Nat.cast_sub hle]; dsimp only [vecWeight]; rw [Nat.cast_sum]
        have hcomp : (MvPolynomial.eval fun i : Fin r' => (v i : ℝ)).comp
            (algebraMap ℝ (MvPolynomial (Fin r') ℝ)) = RingHom.id ℝ := by
          ext a; simp
        rw [heq_fn, hcomp, MvPolynomial.eval₂_id]
      rw [hQ_eq_R, ← hR_eval w (le_of_eq hw_sum)]
      let Yw : Finset (Fin n → Option (Fin r)) := Finset.univ.filter fun y => sumOptBasis y = w
      -- Show `Yw.Nonempty` (explicit construction via cumulative counts) and every `y ∈ Yw` is total:
      have hYw_tot : ∀ y ∈ Yw, ∀ t : Fin n, (y t).isSome := fun y hy => by
        have hsum_y : sumOptBasis y = w := (Finset.mem_filter.mp hy).2
        have hcard_some : (Finset.univ.filter fun t : Fin n => (y t).isSome).card = n := by
          have hbi : Finset.univ.filter (fun t : Fin n => (y t).isSome) =
              (Finset.univ : Finset (Fin r)).biUnion fun j => Finset.univ.filter fun t : Fin n => y t = some j := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Option.isSome_iff_exists]
          have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r)) : Set (Fin r))
              (fun j => Finset.univ.filter fun t : Fin n => y t = some j) := fun i _ j _ hne =>
            Finset.disjoint_left.mpr fun t h1 h2 =>
              hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          rw [hbi, Finset.card_biUnion hdisj]
          change vecWeight (sumOptBasis y) = n; rw [hsum_y, hw_sum]
        intro t
        have heq_univ : Finset.univ.filter (fun t : Fin n => (y t).isSome) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hcard_some])
        have hmem : t ∈ Finset.univ.filter (fun t : Fin n => (y t).isSome) := by rw [heq_univ]; exact Finset.mem_univ t
        exact (Finset.mem_filter.mp hmem).2
      have hYw_ne : Yw.Nonempty := by
        -- Build `y : Fin n → Option (Fin r)` assigning consecutive blocks of sizes `w j`:
        let pref (k : ℕ) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), w j
        have hpref_r : pref r = n := by
          dsimp only [pref]
          have : Finset.univ.filter (fun j : Fin r => j.val < r) = Finset.univ := by
            ext j; simp
          rw [this]; exact hw_sum
        have hex : ∀ t : Fin n, ∃ j : Fin r, pref j.val ≤ t.val ∧ t.val < pref (j.val + 1) := fun t => by
          have hS_ne : (Finset.univ.filter fun k : Fin (r + 1) => t.val < pref k.val).Nonempty :=
            ⟨⟨r, Nat.lt_succ_self r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpref_r]; exact t.isLt⟩⟩
          let k0 := (Finset.univ.filter fun k : Fin (r + 1) => t.val < pref k.val).min' hS_ne
          have hk0_lt : t.val < pref k0.val := (Finset.mem_filter.mp (Finset.min'_mem _ hS_ne)).2
          have hk0_pos : 0 < k0.val := by
            by_contra h0; have hk00 : k0.val = 0 := by omega
            have hp0 : pref 0 = 0 := by simp [pref]
            rw [hk00, hp0] at hk0_lt; omega
          refine ⟨⟨k0.val - 1, by omega⟩, ?_, by simpa [Nat.sub_add_cancel hk0_pos] using hk0_lt⟩
          by_contra hlt; push Not at hlt
          have hmem : (⟨k0.val - 1, by omega⟩ : Fin (r + 1)) ∈
              Finset.univ.filter fun k : Fin (r + 1) => t.val < pref k.val :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have hle := Finset.min'_le _ _ hmem
          have : k0.val ≤ k0.val - 1 := hle
          omega
        let y : Fin n → Option (Fin r) := fun t => some (Classical.choose (hex t))
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => ?_⟩⟩
        dsimp only [sumOptBasis]
        have hstep : pref (j.val + 1) = pref j.val + w j := by
          dsimp only [pref]
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin r => i.val < j.val) {j} :=
            Finset.disjoint_singleton_right.mpr (by simp)
          have hunion : Finset.univ.filter (fun i : Fin r => i.val < j.val + 1) =
              Finset.univ.filter (fun i : Fin r => i.val < j.val) ∪ {j} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
        have hpref_mono : ∀ a b : ℕ, a ≤ b → pref a ≤ pref b := fun a b hab =>
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩) (fun _ _ _ => Nat.zero_le _)
        have hfilt : (Finset.univ.filter fun t : Fin n => y t = some j) =
            Finset.univ.filter fun t : Fin n => pref j.val ≤ t.val ∧ t.val < pref (j.val + 1) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, Option.some.injEq]
          have hspec := Classical.choose_spec (hex t)
          constructor
          · intro h; rwa [h] at hspec
          · intro ⟨h1, h2⟩
            by_contra hne
            have hlt_or : (Classical.choose (hex t)).val < j.val ∨ j.val < (Classical.choose (hex t)).val :=
              lt_or_gt_of_ne fun hv => hne (Fin.ext hv)
            rcases hlt_or with hlt | hgt
            · have hm := hpref_mono ((Classical.choose (hex t)).val + 1) j.val (by omega); omega
            · have hm := hpref_mono (j.val + 1) (Classical.choose (hex t)).val (by omega); omega
        rw [hfilt]
        have hbij : (Finset.univ.filter fun t : Fin n => pref j.val ≤ t.val ∧ t.val < pref (j.val + 1)).card =
            (Finset.Ico (pref j.val) (pref (j.val + 1))).card :=
          Finset.card_bij (fun t _ => t.val)
            (fun t ht => Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2
              (by rw [← hpref_r]; exact hpref_mono _ _ j.isLt)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
        rw [hbij, Nat.card_Ico, hstep]; omega
      have hcard_pos : (0 : ℝ) < (Yw.card : ℝ) := Nat.cast_pos.mpr hYw_ne.card_pos
      have hmp_iff : (∀ j : Fin r, 1 ≤ w j) ↔ (∀ i : Fin r', 1 ≤ v i) := by
        constructor
        · intro hw i
          have := hw ⟨i.val, lt_trans i.isLt hr'_lt_r⟩
          simpa [w, i.isLt] using this
        · intro hv' j
          dsimp only [w]
          split_ifs with h1 h2
          · exact hv' ⟨j.val, h1⟩
          · exact le_rfl
          · dsimp only [θ] at hv_wt; omega
      have hy_val : ∀ (y : Fin n → Option (Fin r)) (hy : y ∈ Yw),
          let x : Fin n → Fin r := fun t => (y t).get (hYw_tot y hy t)
          MvPolynomial.eval (fun p : Fin n × Fin r => optToBasis (y p.1) p.2) P =
            MvPolynomial.eval (surjBasisVec x) P ∧
          surjBool x = decide (∀ i : Fin r', 1 ≤ v i) := fun y hy => by
        let x : Fin n → Fin r := fun t => (y t).get (hYw_tot y hy t)
        have hy_some : ∀ t : Fin n, y t = some (x t) := fun t => (Option.some_get (hYw_tot y hy t)).symm
        have heq_vec : (fun p : Fin n × Fin r => optToBasis (y p.1) p.2) = surjBasisVec x :=
          funext fun p => by dsimp only [optToBasis, surjBasisVec]; rw [hy_some p.1]
        have hsurj : surjBool x = decide (∀ i : Fin r', 1 ≤ v i) := by
          dsimp only [surjBool]; congr 1; refine propext ?_
          rw [← hmp_iff]
          have hsum_y : sumOptBasis y = w := (Finset.mem_filter.mp hy).2
          constructor
          · intro hall j
            obtain ⟨t, ht⟩ := hall j
            rw [← hsum_y]; dsimp only [sumOptBasis]
            exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy_some t, ht]⟩⟩
          · intro hall j
            have hpos : 0 < (Finset.univ.filter fun t : Fin n => y t = some j).card := by
              have := hall j; rw [← hsum_y] at this; exact this
            obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
            exact ⟨t, Option.some.inj ((hy_some t).symm.trans (Finset.mem_filter.mp ht).2)⟩
        exact ⟨by rw [heq_vec], hsurj⟩
      -- Conclude sign of the average over `Yw`:
      dsimp only [mpStarTriVal]
      by_cases hv_true : ∀ i : Fin r', 1 ≤ v i
      · simp only [decide_eq_true hv_true, Set.mem_Iio]
        refine mul_neg_of_pos_of_neg (inv_pos.mpr hcard_pos) ?_
        refine Finset.sum_neg (fun y hy => ?_) hYw_ne
        have ⟨heq, hs⟩ := hy_val y hy
        rw [heq]; exact (hP _).2 (hs.trans (decide_eq_true hv_true))
      · simp only [decide_eq_false hv_true, Set.mem_Ioi]
        refine mul_pos (inv_pos.mpr hcard_pos) ?_
        refine Finset.sum_pos (fun y hy => ?_) hYw_ne
        have ⟨heq, hs⟩ := hy_val y hy
        rw [heq]; exact (hP _).1 (hs.trans (decide_eq_false hv_true))
    exact (h411_deg Q hQ_approx).trans (hQ_deg.trans hR_deg)

end PNP.SW19AC0ThresholdDegAmplificationTheorem
