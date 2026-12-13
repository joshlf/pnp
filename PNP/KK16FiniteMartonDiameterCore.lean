/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.KK16GapHammingPaleyZygmundCore
import PNP.MNSW98RoundEliminationCore

/-!
# KK16 Finite Coordinate-by-Coordinate Marton Diameter Upper Bound

This module formalizes a clean, completely finite, zero-measure-theory proof of Marton's
transportation-cost inequality and the exponential small-diameter subset bound on `{0, 1}^n`,
replacing Kleitman's `Lemma 12` in Egor Klenin and Alexander Kozachinskiy, *"One-Sided Error
Communication Complexity of Gap Hamming Distance"*, *MFCS 2018* (LIPIcs Vol. 117, Art. 7,
`https://doi.org/10.4230/LIPIcs.MFCS.2018.7`; *ECCC TR16-173*, Rev. 2,
`https://eccc.weizmann.ac.il/report/2016/173/`):

1. **Finite Couplings, Maximal Total Variation Coupling, & Gluing:**
   - Defines `IsCoupling`, explicit `maxTVCoupling` achieving `E[1_{X ≠ Y}] = tvDist p q`, and
     explicit midpoint gluing `glueCouplings` preserving marginals and triangle-inequality costs.
2. **Product Measures, KL Chain Rule, & Inductive Marton Inequality:**
   - Proves `klDiv_cubeProd_chain_rule` over `cubeEquiv n : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool)`.
   - Proves `marton_w1_le_sqrt_kl` by induction on `n` atop `MNSW98RoundEliminationCore.pinsker_ineq`
     and `MNSW98RoundEliminationCore.weighted_sq_le`, with `0` Borel measure theory.
3. **Exponential Diameter Upper Bound & Explicit Parameter Guards:**
   - Pairs uniform distributions on `S` and its antipodal image `S.image flipCube` along the uniform
     cube distribution `unifCube n` to prove `kk16_finite_marton_diameter_card_lt`: for `1 ≤ U ≤ n`,
     any nonempty `S ⊆ {0, 1}^n` of diameter `< U` satisfies `|S| < 2^n * exp(-(n - U)^2 / (2n))`.
   - Explicitly verifies necessity of `1 ≤ U ≤ n` at `U = 0` (`kk16_marton_guard_U_zero`) and
     `U = n + 1` (`kk16_marton_guard_U_gt_n`).
-/

namespace PNP.KK16FiniteMartonDiameterCore

open Finset Real
open PNP.MNSW98RoundEliminationCore
  (IsDist unifDist isDist_unifDist tvDist tvDist_nonneg tvDist_comm tvDist_eq_sum_pos
   klDiv klDiv_nonneg tvDist_le_sqrt_half_klDiv weighted_sq_le)
open PNP.KK16GapHammingPaleyZygmundCore (hammingDist hammingDist_flip_left)

/-! ## Section 1: Finite Couplings, Maximal TV Coupling, & Gluing -/

/-- A joint distribution `coup : α × β → ℝ` is a coupling of `p : α → ℝ` and `q : β → ℝ` if it is a
finite probability distribution whose first marginal is `p` and second marginal is `q`. -/
def IsCoupling {α β : Type} [Fintype α] [Fintype β]
    (coup : α × β → ℝ) (p : α → ℝ) (q : β → ℝ) : Prop :=
  IsDist coup ∧ (∀ a, ∑ b, coup (a, b) = p a) ∧ (∀ b, ∑ a, coup (a, b) = q b)

/-- Explicit maximal total-variation coupling on any finite type `α`. -/
noncomputable def maxTVCoupling {α : Type} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) : α × α → ℝ :=
  let δ := tvDist p q
  fun xy =>
    if δ = 0 then
      if xy.1 = xy.2 then p xy.1 else 0
    else
      (if xy.1 = xy.2 then min (p xy.1) (q xy.1) else 0) +
        max (p xy.1 - q xy.1) 0 * max (q xy.2 - p xy.2) 0 / δ

/-- `maxTVCoupling` is a valid coupling of `p` and `q` with expected indicator of disagreement
exactly equal to `tvDist p q`. -/
theorem maxTVCoupling_spec {α : Type} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsDist p) (hq : IsDist q) :
    IsCoupling (maxTVCoupling p q) p q ∧
      (∑ aa' : α × α, maxTVCoupling p q aa' * (if aa'.1 ≠ aa'.2 then (1 : ℝ) else 0)) =
        tvDist p q := by
  let δ := tvDist p q
  have hpos_sum : ∑ a : α, max (p a - q a) 0 = δ := (tvDist_eq_sum_pos hp hq).symm
  have hneg_sum : ∑ a : α, max (q a - p a) 0 = δ := by
    calc ∑ a : α, max (q a - p a) 0 = tvDist q p := (tvDist_eq_sum_pos hq hp).symm
      _ = δ := tvDist_comm q p
  by_cases hδ0 : δ = 0
  · have hp_le_q : ∀ a : α, p a ≤ q a := by
      intro a
      have hterm_nn : ∀ b ∈ (Finset.univ : Finset α), 0 ≤ max (p b - q b) 0 := fun b _ => le_max_right _ _
      have hsum0 : ∑ b : α, max (p b - q b) 0 = 0 := hpos_sum.trans hδ0
      have hzero : max (p a - q a) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 a (Finset.mem_univ a)
      linarith [le_max_left (p a - q a) 0]
    have hp_eq_q : ∀ a : α, p a = q a := by
      intro a
      by_contra hne
      have hlt : p a < q a := lt_of_le_of_ne (hp_le_q a) hne
      have hsum_lt : ∑ b : α, p b < ∑ b : α, q b :=
        Finset.sum_lt_sum (fun b _ => hp_le_q b) ⟨a, Finset.mem_univ a, hlt⟩
      linarith [hp.sum_eq_one, hq.sum_eq_one]
    have hm1 : ∀ a : α, ∑ a' : α, maxTVCoupling p q (a, a') = p a := by
      intro a
      simp [maxTVCoupling, δ, hδ0]
    have hm2 : ∀ a' : α, ∑ a : α, maxTVCoupling p q (a, a') = q a' := by
      intro a'
      simp [maxTVCoupling, δ, hδ0, eq_comm, hp_eq_q]
    have hnn : ∀ aa' : α × α, 0 ≤ maxTVCoupling p q aa' := by
      intro aa'
      dsimp only [maxTVCoupling]
      simp only [δ, hδ0, ↓reduceIte]
      split_ifs
      · exact hp.nonneg _
      · exact le_rfl
    have htot : ∑ aa' : α × α, maxTVCoupling p q aa' = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [hm1]
      exact hp.sum_eq_one
    have herr : ∑ aa' : α × α,
        maxTVCoupling p q aa' * (if aa'.1 ≠ aa'.2 then (1 : ℝ) else 0) = δ := by
      rw [hδ0, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ => ?_
      dsimp only [maxTVCoupling]
      simp only [δ, hδ0, ↓reduceIte]
      by_cases heq : a = a' <;> simp [heq]
    exact ⟨⟨⟨hnn, htot⟩, hm1, hm2⟩, herr⟩
  · have hδ_pos : 0 < δ := lt_of_le_of_ne (tvDist_nonneg p q) (Ne.symm hδ0)
    have hnn : ∀ aa' : α × α, 0 ≤ maxTVCoupling p q aa' := by
      intro aa'
      dsimp only [maxTVCoupling]
      simp only [show tvDist p q ≠ 0 from hδ0, ↓reduceIte]
      refine add_nonneg ?_ (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hδ_pos.le)
      split_ifs
      · exact le_min (hp.nonneg _) (hq.nonneg _)
      · exact le_rfl
    have hm1 : ∀ a : α, ∑ a' : α, maxTVCoupling p q (a, a') = p a := by
      intro a
      have hsplit : ∀ a' : α, maxTVCoupling p q (a, a') =
          (if a = a' then min (p a) (q a) else 0) +
            (max (p a - q a) 0 / δ) * max (q a' - p a') 0 := by
        intro a'
        dsimp only [maxTVCoupling]
        simp only [show tvDist p q ≠ 0 from hδ0, ↓reduceIte]
        ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum, hneg_sum]
      have hdiv : max (p a - q a) 0 / δ * δ = max (p a - q a) 0 :=
        div_mul_cancel₀ _ hδ0
      rw [hdiv]
      rcases le_total (p a) (q a) with hle | hge
      · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
      · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]
        ring
    have hm2 : ∀ a' : α, ∑ a : α, maxTVCoupling p q (a, a') = q a' := by
      intro a'
      have hsplit : ∀ a : α, maxTVCoupling p q (a, a') =
          (if a = a' then min (p a') (q a') else 0) +
            max (p a - q a) 0 * (max (q a' - p a') 0 / δ) := by
        intro a
        dsimp only [maxTVCoupling]
        simp only [show tvDist p q ≠ 0 from hδ0, ↓reduceIte]
        by_cases h : a = a'
        · subst h; simp; ring
        · simp [h]; ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_mul, hpos_sum]
      have hdiv : δ * (max (q a' - p a') 0 / δ) = max (q a' - p a') 0 :=
        mul_div_cancel₀ _ hδ0
      rw [hdiv]
      rcases le_total (p a') (q a') with hle | hge
      · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
        ring
      · rw [min_eq_right hge, max_eq_right (sub_nonpos.mpr hge), add_zero]
    have htot : ∑ aa' : α × α, maxTVCoupling p q aa' = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [hm1]
      exact hp.sum_eq_one
    have herr : ∑ aa' : α × α,
        maxTVCoupling p q aa' * (if aa'.1 ≠ aa'.2 then (1 : ℝ) else 0) = δ := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ a a' : α,
          maxTVCoupling p q (a, a') * (if a ≠ a' then (1 : ℝ) else 0) =
            (max (p a - q a) 0 * max (q a' - p a') 0) / δ := by
        intro a a'
        dsimp only [maxTVCoupling]
        simp only [show tvDist p q ≠ 0 from hδ0, ↓reduceIte]
        by_cases h : a = a'
        · subst h
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
          rcases le_total (p a) (q a) with hle | hge
          · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul, zero_div]
          · rw [max_eq_right (sub_nonpos.mpr hge), mul_zero, zero_div]
        · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, zero_add, mul_one]; rfl
      have hsum : ∑ a : α, ∑ a' : α,
          (max (p a - q a) 0 * max (q a' - p a') 0) / δ = δ := by
        have hin : ∀ a : α, ∑ a' : α, (max (p a - q a) 0 * max (q a' - p a') 0) / δ =
            max (p a - q a) 0 := by
          intro a
          simp_rw [← Finset.sum_div, ← Finset.mul_sum, hneg_sum]
          exact mul_div_cancel_right₀ _ hδ0
        simp_rw [hin, hpos_sum]
      calc ∑ a : α, ∑ a' : α, maxTVCoupling p q (a, a') * (if a ≠ a' then (1 : ℝ) else 0)
          = ∑ a : α, ∑ a' : α, (max (p a - q a) 0 * max (q a' - p a') 0) / δ :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => hterm a a'
        _ = δ := hsum
    exact ⟨⟨⟨hnn, htot⟩, hm1, hm2⟩, herr⟩

/-- Glue a coupling `coup₁` of `(p, μ)` and a coupling `coup₂` of `(μ, q)` along the strictly
positive intermediate distribution `μ`. -/
noncomputable def glueCouplings {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (coup₁ : α × β → ℝ) (coup₂ : β × γ → ℝ) (μ : β → ℝ) : α × γ → ℝ :=
  fun ac => ∑ b : β, coup₁ (ac.1, b) * coup₂ (b, ac.2) / μ b

/-- `glueCouplings` produces a valid coupling of `(p, q)` satisfying the Markov triangle-cost
inequality whenever `∀ b, 0 < μ b`. -/
theorem glueCouplings_spec {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {coup₁ : α × β → ℝ} {coup₂ : β × γ → ℝ} {p : α → ℝ} {μ : β → ℝ} {q : γ → ℝ}
    (h1 : IsCoupling coup₁ p μ) (h2 : IsCoupling coup₂ μ q) (hμ_pos : ∀ b, 0 < μ b)
    (c : α → γ → ℝ) (a : α → β → ℝ) (b : β → γ → ℝ)
    (htri : ∀ x y z, c x z ≤ a x y + b y z) :
    IsCoupling (glueCouplings coup₁ coup₂ μ) p q ∧
      (∑ ac : α × γ, glueCouplings coup₁ coup₂ μ ac * c ac.1 ac.2) ≤
        (∑ xy : α × β, coup₁ xy * a xy.1 xy.2) + (∑ yz : β × γ, coup₂ yz * b yz.1 yz.2) := by
  have hnn : ∀ ac : α × γ, 0 ≤ glueCouplings coup₁ coup₂ μ ac := fun ac =>
    Finset.sum_nonneg fun y _ =>
      div_nonneg (mul_nonneg (h1.1.nonneg _) (h2.1.nonneg _)) (hμ_pos y).le
  have hm1 : ∀ x : α, ∑ z : γ, glueCouplings coup₁ coup₂ μ (x, z) = p x := by
    intro x
    dsimp only [glueCouplings]
    rw [Finset.sum_comm]
    have hin : ∀ y : β, ∑ z : γ, coup₁ (x, y) * coup₂ (y, z) / μ y = coup₁ (x, y) := by
      intro y
      have hfactor : ∀ z : γ, coup₁ (x, y) * coup₂ (y, z) / μ y =
          (coup₁ (x, y) / μ y) * coup₂ (y, z) := by
        intro z; ring
      simp_rw [hfactor, ← Finset.mul_sum, h2.2.1 y]
      exact div_mul_cancel₀ _ (hμ_pos y).ne'
    simp_rw [hin]
    exact h1.2.1 x
  have hm2 : ∀ z : γ, ∑ x : α, glueCouplings coup₁ coup₂ μ (x, z) = q z := by
    intro z
    dsimp only [glueCouplings]
    rw [Finset.sum_comm]
    have hin : ∀ y : β, ∑ x : α, coup₁ (x, y) * coup₂ (y, z) / μ y = coup₂ (y, z) := by
      intro y
      have hfactor : ∀ x : α, coup₁ (x, y) * coup₂ (y, z) / μ y =
          coup₁ (x, y) * (coup₂ (y, z) / μ y) := by
        intro x; ring
      simp_rw [hfactor, ← Finset.sum_mul, h1.2.2 y]
      exact mul_div_cancel₀ _ (hμ_pos y).ne'
    simp_rw [hin]
    exact h2.2.2 z
  have hp_dist : IsDist p := ⟨fun x => by
    rw [← h1.2.1 x]
    exact Finset.sum_nonneg fun y _ => h1.1.nonneg _, by
    calc ∑ x : α, p x = ∑ x : α, ∑ y : β, coup₁ (x, y) :=
          Finset.sum_congr rfl fun x _ => (h1.2.1 x).symm
      _ = ∑ xy : α × β, coup₁ xy := (Fintype.sum_prod_type _).symm
      _ = 1 := h1.1.sum_eq_one⟩
  have htot : ∑ ac : α × γ, glueCouplings coup₁ coup₂ μ ac = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hm1]
    exact hp_dist.sum_eq_one
  have hcost : (∑ ac : α × γ, glueCouplings coup₁ coup₂ μ ac * c ac.1 ac.2) ≤
      (∑ xy : α × β, coup₁ xy * a xy.1 xy.2) + (∑ yz : β × γ, coup₂ yz * b yz.1 yz.2) := by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ x : α, ∀ z : γ,
        glueCouplings coup₁ coup₂ μ (x, z) * c x z ≤
          ∑ y : β, (coup₁ (x, y) * coup₂ (y, z) / μ y) * (a x y + b y z) := by
      intro x z
      dsimp only [glueCouplings]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      have hw : 0 ≤ coup₁ (x, y) * coup₂ (y, z) / μ y :=
        div_nonneg (mul_nonneg (h1.1.nonneg _) (h2.1.nonneg _)) (hμ_pos y).le
      exact mul_le_mul_of_nonneg_left (htri x y z) hw
    have hsum1 : (∑ x : α, ∑ z : γ, ∑ y : β, (coup₁ (x, y) * coup₂ (y, z) / μ y) * a x y) =
        ∑ xy : α × β, coup₁ xy * a xy.1 xy.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hfactor : ∀ z : γ, (coup₁ (x, y) * coup₂ (y, z) / μ y) * a x y =
          (coup₁ (x, y) * a x y / μ y) * coup₂ (y, z) := by
        intro z; ring
      simp_rw [hfactor, ← Finset.mul_sum, h2.2.1 y]
      exact div_mul_cancel₀ _ (hμ_pos y).ne'
    have hsum2 : (∑ x : α, ∑ z : γ, ∑ y : β, (coup₁ (x, y) * coup₂ (y, z) / μ y) * b y z) =
        ∑ yz : β × γ, coup₂ yz * b yz.1 yz.2 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      calc ∑ z : γ, ∑ x : α, ∑ y : β, (coup₁ (x, y) * coup₂ (y, z) / μ y) * b y z
          = ∑ z : γ, ∑ y : β, ∑ x : α, (coup₁ (x, y) * coup₂ (y, z) / μ y) * b y z :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y : β, ∑ z : γ, ∑ x : α, (coup₁ (x, y) * coup₂ (y, z) / μ y) * b y z :=
            Finset.sum_comm
        _ = ∑ y : β, ∑ z : γ, coup₂ (y, z) * b y z := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
            have hfactor : ∀ x : α, (coup₁ (x, y) * coup₂ (y, z) / μ y) * b y z =
                coup₁ (x, y) * (coup₂ (y, z) * b y z / μ y) := by
              intro x; ring
            simp_rw [hfactor, ← Finset.sum_mul, h1.2.2 y]
            exact mul_div_cancel₀ _ (hμ_pos y).ne'
    calc ∑ x : α, ∑ z : γ, glueCouplings coup₁ coup₂ μ (x, z) * c x z
        ≤ ∑ x : α, ∑ z : γ, ∑ y : β, (coup₁ (x, y) * coup₂ (y, z) / μ y) * (a x y + b y z) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hpt x z
      _ = (∑ x : α, ∑ z : γ, ∑ y : β, (coup₁ (x, y) * coup₂ (y, z) / μ y) * a x y) +
            (∑ x : α, ∑ z : γ, ∑ y : β, (coup₁ (x, y) * coup₂ (y, z) / μ y) * b y z) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = (∑ xy : α × β, coup₁ xy * a xy.1 xy.2) + (∑ yz : β × γ, coup₂ yz * b yz.1 yz.2) := by
          rw [hsum1, hsum2]
  exact ⟨⟨⟨hnn, htot⟩, hm1, hm2⟩, hcost⟩

/-! ## Section 2: Product Distributions, KL Chain Rule, & Inductive Marton Inequality -/

/-- Product distribution on `{0, 1}^n` given coordinate laws `μ : Fin n → Bool → ℝ`. -/
noncomputable def cubeProd {n : Nat} (μ : Fin n → Bool → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => ∏ i : Fin n, μ i (x i)

/-- Every coordinatewise product of distributions on `Bool` is a distribution on `Fin n → Bool`. -/
theorem isDist_cubeProd {n : Nat} {μ : Fin n → Bool → ℝ} (hμ : ∀ i, IsDist (μ i)) :
    IsDist (cubeProd μ) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => (hμ i).nonneg (x i), ?_⟩
  dsimp only [cubeProd]
  rw [← Fintype.prod_sum (fun i b => μ i b)]
  simp_rw [fun i => (hμ i).sum_eq_one]
  simp

/-- Uniform distribution on the `n`-dimensional Boolean cube `{0, 1}^n`. -/
noncomputable def unifCube (n : Nat) : (Fin n → Bool) → ℝ :=
  fun _ => (1 / 2 : ℝ) ^ n

/-- `unifCube n` equals `cubeProd` with fair coin marginals `1 / 2`. -/
theorem unifCube_eq_cubeProd (n : Nat) :
    unifCube n = cubeProd (fun _ _ => (1 / 2 : ℝ)) := by
  funext x
  simp [unifCube, cubeProd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `unifCube n` is a strictly positive probability distribution on `Fin n → Bool`. -/
theorem isDist_unifCube (n : Nat) :
    IsDist (unifCube n) ∧ ∀ x : Fin n → Bool, 0 < unifCube n x := by
  have h1 : IsDist (fun _ : Bool => (1 / 2 : ℝ)) := ⟨fun _ => by norm_num, by
    rw [Fintype.sum_bool]; norm_num⟩
  have h2 := isDist_cubeProd (n := n) (μ := fun _ => fun _ => (1 / 2 : ℝ)) (fun _ => h1)
  rw [← unifCube_eq_cubeProd] at h2
  exact ⟨h2, fun _ => by dsimp only [unifCube]; positivity⟩

/-- Split/cons equivalence `(Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool)`. -/
def cubeEquiv (n : Nat) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p i := Fin.cases p.1 p.2 i
  left_inv x := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := by
    ext <;> rfl

/-- `cubeProd` factors multiplicatively across `cubeEquiv n`. -/
theorem cubeProd_succ {n : Nat} (μ : Fin (n + 1) → Bool → ℝ) (b : Bool) (t : Fin n → Bool) :
    cubeProd μ ((cubeEquiv n).symm (b, t)) = μ 0 b * cubeProd (fun i => μ i.succ) t := by
  dsimp only [cubeProd, cubeEquiv]
  rw [Fin.prod_univ_succ]
  rfl

/-- Hamming distance splits additively across `cubeEquiv n`. -/
theorem hammingDist_succ {n : Nat} (b₁ b₂ : Bool) (t₁ t₂ : Fin n → Bool) :
    hammingDist ((cubeEquiv n).symm (b₁, t₁)) ((cubeEquiv n).symm (b₂, t₂)) =
      (if b₁ ≠ b₂ then 1 else 0) + hammingDist t₁ t₂ := by
  dsimp only [hammingDist, cubeEquiv]
  have hcast : ∀ f : Fin (n + 1) → Bool,
      (Finset.univ.filter fun i : Fin (n + 1) => f i = true).card =
        ∑ i : Fin (n + 1), if f i = true then 1 else 0 := by
    intro f
    rw [Finset.card_filter]
  simp_rw [Finset.card_filter]
  rw [Fin.sum_univ_succ]
  rfl

-- Head-tail KL chain rule on `Fin (n + 1) → Bool`.
private theorem klDiv_cubeProd_chain_rule {n : Nat} {P : (Fin (n + 1) → Bool) → ℝ}
    {μ : Fin (n + 1) → Bool → ℝ} (hP : IsDist P) (hμ : ∀ i, IsDist (μ i))
    (habs : ∀ x, 0 < P x → 0 < cubeProd μ x) :
    let P₀ : Bool → ℝ := fun b => ∑ t : Fin n → Bool, P ((cubeEquiv n).symm (b, t))
    let μ' : Fin n → Bool → ℝ := fun i => μ i.succ
    let Pcond : Bool → (Fin n → Bool) → ℝ := fun b t =>
      if P₀ b = 0 then cubeProd μ' t else P ((cubeEquiv n).symm (b, t)) / P₀ b
    IsDist P₀ ∧ (∀ b, 0 < P₀ b → 0 < μ 0 b) ∧
      (∀ b, IsDist (Pcond b) ∧ ∀ t, 0 < Pcond b t → 0 < cubeProd μ' t) ∧
      klDiv P (cubeProd μ) = klDiv P₀ (μ 0) + ∑ b : Bool, P₀ b * klDiv (Pcond b) (cubeProd μ') := by
  intro P₀ μ' Pcond
  have hP₀_dist : IsDist P₀ := by
    refine ⟨fun b => Finset.sum_nonneg fun _ _ => hP.nonneg _, ?_⟩
    dsimp only [P₀]
    rw [← Fintype.sum_prod_type (fun p : Bool × (Fin n → Bool) => P ((cubeEquiv n).symm p))]
    exact (Equiv.sum_comp (cubeEquiv n).symm P).trans hP.sum_eq_one
  have hP₀_abs : ∀ b, 0 < P₀ b → 0 < μ 0 b := by
    intro b hb
    by_contra hle
    push Not at hle
    have hμ0 : μ 0 b = 0 := le_antisymm hle ((hμ 0).nonneg b)
    have hterm0 : ∀ t : Fin n → Bool, P ((cubeEquiv n).symm (b, t)) = 0 := by
      intro t
      by_contra hne
      have hpos : 0 < P ((cubeEquiv n).symm (b, t)) := lt_of_le_of_ne (hP.nonneg _) (Ne.symm hne)
      have hq := habs _ hpos
      rw [cubeProd_succ, hμ0, zero_mul] at hq
      exact lt_irrefl 0 hq
    have hb0 : P₀ b = 0 := Finset.sum_eq_zero fun t _ => hterm0 t
    linarith
  have hcond_prop : ∀ b, IsDist (Pcond b) ∧ ∀ t, 0 < Pcond b t → 0 < cubeProd μ' t := by
    intro b
    by_cases hb0 : P₀ b = 0
    · refine ⟨?_, fun t ht => ?_⟩
      · have heq : Pcond b = cubeProd μ' := by funext t; simp [Pcond, hb0]
        rw [heq]
        exact isDist_cubeProd fun i => hμ i.succ
      · simpa [Pcond, hb0] using ht
    · have hb_pos : 0 < P₀ b := lt_of_le_of_ne (hP₀_dist.nonneg b) (Ne.symm hb0)
      refine ⟨⟨fun t => by
        dsimp only [Pcond]
        simp only [hb0, ↓reduceIte]
        exact div_nonneg (hP.nonneg _) hb_pos.le, by
        dsimp only [Pcond]
        simp only [hb0, ↓reduceIte, ← Finset.sum_div]
        exact div_self hb0⟩, fun t ht => ?_⟩
      dsimp only [Pcond] at ht
      simp only [hb0, ↓reduceIte] at ht
      have hPx_pos : 0 < P ((cubeEquiv n).symm (b, t)) := by
        rw [lt_div_iff₀ hb_pos, zero_mul] at ht
        exact ht
      have hq := habs _ hPx_pos
      rw [cubeProd_succ] at hq
      by_contra hle
      push Not at hle
      have hq0 : cubeProd μ' t = 0 := le_antisymm hle ((isDist_cubeProd fun i => hμ i.succ).nonneg t)
      rw [hq0, mul_zero] at hq
      exact lt_irrefl 0 hq
  have hkl : klDiv P (cubeProd μ) =
      klDiv P₀ (μ 0) + ∑ b : Bool, P₀ b * klDiv (Pcond b) (cubeProd μ') := by
    dsimp only [klDiv]
    calc ∑ x : Fin (n + 1) → Bool, P x * Real.log (P x / cubeProd μ x)
        = ∑ p : Bool × (Fin n → Bool),
            P ((cubeEquiv n).symm p) *
              Real.log (P ((cubeEquiv n).symm p) / cubeProd μ ((cubeEquiv n).symm p)) :=
          (Equiv.sum_comp (cubeEquiv n).symm _).symm
      _ = ∑ b : Bool, ∑ t : Fin n → Bool,
            P ((cubeEquiv n).symm (b, t)) *
              Real.log (P ((cubeEquiv n).symm (b, t)) / (μ 0 b * cubeProd μ' t)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
          rw [cubeProd_succ]
      _ = ∑ b : Bool, (P₀ b * Real.log (P₀ b / μ 0 b) +
            P₀ b * ∑ t : Fin n → Bool, Pcond b t * Real.log (Pcond b t / cubeProd μ' t)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb0 : P₀ b = 0
          · have hzero : ∀ t : Fin n → Bool, P ((cubeEquiv n).symm (b, t)) = 0 := fun t =>
              (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hP.nonneg _).mp hb0 t (Finset.mem_univ t)
            simp [hb0, hzero]
          · have hb_pos : 0 < P₀ b := lt_of_le_of_ne (hP₀_dist.nonneg b) (Ne.symm hb0)
            have hμ0_pos : 0 < μ 0 b := hP₀_abs b hb_pos
            have hpt : ∀ t : Fin n → Bool,
                P ((cubeEquiv n).symm (b, t)) *
                  Real.log (P ((cubeEquiv n).symm (b, t)) / (μ 0 b * cubeProd μ' t)) =
                  P ((cubeEquiv n).symm (b, t)) * Real.log (P₀ b / μ 0 b) +
                    P₀ b * (Pcond b t * Real.log (Pcond b t / cubeProd μ' t)) := by
              intro t
              rcases (hP.nonneg ((cubeEquiv n).symm (b, t))).eq_or_lt with hpx0 | hpx_pos
              · simp [← hpx0, Pcond, hb0]
              · have hcond_pos : 0 < Pcond b t := by
                  dsimp only [Pcond]
                  simp only [hb0, ↓reduceIte]
                  exact div_pos hpx_pos hb_pos
                have hprod_pos : 0 < μ 0 b * cubeProd μ' t := by
                  rw [← cubeProd_succ]
                  exact habs _ hpx_pos
                have hμ'_pos : 0 < cubeProd μ' t := (hcond_prop b).2 t hcond_pos
                have hratio : P ((cubeEquiv n).symm (b, t)) / (μ 0 b * cubeProd μ' t) =
                    (P₀ b / μ 0 b) * (Pcond b t / cubeProd μ' t) := by
                  dsimp only [Pcond]
                  simp only [hb0, ↓reduceIte]
                  field_simp [hb0, hμ0_pos.ne', hμ'_pos.ne']
                have hr1 : P₀ b / μ 0 b ≠ 0 := (div_pos hb_pos hμ0_pos).ne'
                have hr2 : Pcond b t / cubeProd μ' t ≠ 0 := (div_pos hcond_pos hμ'_pos).ne'
                rw [hratio, Real.log_mul hr1 hr2]
                dsimp only [Pcond]
                simp only [hb0, ↓reduceIte]
                have hmul_cancel : P₀ b * (P ((cubeEquiv n).symm (b, t)) / P₀ b) =
                    P ((cubeEquiv n).symm (b, t)) := mul_div_cancel₀ _ hb0
                calc P ((cubeEquiv n).symm (b, t)) *
                      (Real.log (P₀ b / μ 0 b) +
                        Real.log (P ((cubeEquiv n).symm (b, t)) / P₀ b / cubeProd μ' t))
                    = P ((cubeEquiv n).symm (b, t)) * Real.log (P₀ b / μ 0 b) +
                        (P₀ b * (P ((cubeEquiv n).symm (b, t)) / P₀ b)) *
                          Real.log (P ((cubeEquiv n).symm (b, t)) / P₀ b / cubeProd μ' t) := by
                      rw [hmul_cancel]; ring
                  _ = P ((cubeEquiv n).symm (b, t)) * Real.log (P₀ b / μ 0 b) +
                        P₀ b * ((P ((cubeEquiv n).symm (b, t)) / P₀ b) *
                          Real.log (P ((cubeEquiv n).symm (b, t)) / P₀ b / cubeProd μ' t)) := by ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            rfl
      _ = (∑ b : Bool, P₀ b * Real.log (P₀ b / μ 0 b)) +
            ∑ b : Bool, P₀ b * ∑ t : Fin n → Bool, Pcond b t * Real.log (Pcond b t / cubeProd μ' t) :=
          Finset.sum_add_distrib
  exact ⟨hP₀_dist, hP₀_abs, hcond_prop, hkl⟩

/-- **Finite Coordinate-by-Coordinate Marton Transportation-Cost Inequality (`[KK16-0BB]`):**
For any `n : Nat`, coordinate product distribution `cubeProd μ`, and `P ≪ cubeProd μ`, there
exists a finite coupling `coup` of `(P, cubeProd μ)` with `E_coup[d(X, Y)] ≤ √((n / 2) * KL(P ‖ μ))`.
Uses zero measure theory. -/
theorem marton_w1_le_sqrt_kl : ∀ (n : Nat) (P : (Fin n → Bool) → ℝ) (μ : Fin n → Bool → ℝ),
    IsDist P → (∀ i, IsDist (μ i)) → (∀ x, 0 < P x → 0 < cubeProd μ x) →
      ∃ coup : (Fin n → Bool) × (Fin n → Bool) → ℝ,
        IsCoupling coup P (cubeProd μ) ∧
          (∑ xy : (Fin n → Bool) × (Fin n → Bool), coup xy * (hammingDist xy.1 xy.2 : ℝ)) ≤
            Real.sqrt ((n : ℝ) / 2 * klDiv P (cubeProd μ))
  | 0, P, μ, hP, hμ, _habs => by
      let coup : (Fin 0 → Bool) × (Fin 0 → Bool) → ℝ := fun _ => 1
      have huniq : ∀ x y : Fin 0 → Bool, x = y := fun x y => funext fun i => Fin.elim0 i
      have hP1 : ∀ x : Fin 0 → Bool, P x = 1 := by
        intro x
        calc P x = ∑ _y : Fin 0 → Bool, P x := by simp
          _ = ∑ y : Fin 0 → Bool, P y := Finset.sum_congr rfl fun y _ => by rw [huniq y x]
          _ = 1 := hP.sum_eq_one
      have hμ1 : ∀ x : Fin 0 → Bool, cubeProd μ x = 1 := by
        intro x; simp [cubeProd]
      refine ⟨coup, ⟨⟨fun _ => by norm_num, ?_⟩, ?_, ?_⟩, ?_⟩
      · have hcard : Fintype.card ((Fin 0 → Bool) × (Fin 0 → Bool)) = 1 := by simp
        simp [coup, hcard]
      · intro x; simp [coup, hP1]
      · intro y; simp [coup, hμ1]
      · have hd0 : ∀ xy : (Fin 0 → Bool) × (Fin 0 → Bool), hammingDist xy.1 xy.2 = 0 := by
          intro xy; simp [hammingDist]
        simp_rw [hd0, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
        exact Real.sqrt_nonneg _
  | n + 1, P, μ, hP, hμ, habs => by
      let P₀ : Bool → ℝ := fun b => ∑ t : Fin n → Bool, P ((cubeEquiv n).symm (b, t))
      let μ' : Fin n → Bool → ℝ := fun i => μ i.succ
      let Pcond : Bool → (Fin n → Bool) → ℝ := fun b t =>
        if P₀ b = 0 then cubeProd μ' t else P ((cubeEquiv n).symm (b, t)) / P₀ b
      obtain ⟨hP₀_dist, hP₀_abs, hcond_prop, hkl_chain⟩ :=
        klDiv_cubeProd_chain_rule hP hμ habs
      have h0 := maxTVCoupling_spec hP₀_dist (hμ 0)
      let coup₀ := maxTVCoupling P₀ (μ 0)
      have ihF := marton_w1_le_sqrt_kl n (Pcond false) μ'
        (hcond_prop false).1 (fun i => hμ i.succ) (hcond_prop false).2
      have ihT := marton_w1_le_sqrt_kl n (Pcond true) μ'
        (hcond_prop true).1 (fun i => hμ i.succ) (hcond_prop true).2
      obtain ⟨coupF, hcoupF_coup, hcoupF_w1⟩ := ihF
      obtain ⟨coupT, hcoupT_coup, hcoupT_w1⟩ := ihT
      let coup_tail : Bool → (Fin n → Bool) × (Fin n → Bool) → ℝ := fun b =>
        if b then coupT else coupF
      have hcoup_tail_coup : ∀ b : Bool, IsCoupling (coup_tail b) (Pcond b) (cubeProd μ') := by
        intro b; cases b <;> [exact hcoupF_coup; exact hcoupT_coup]
      have hcoup_tail_w1 : ∀ b : Bool,
          (∑ tt' : (Fin n → Bool) × (Fin n → Bool),
            coup_tail b tt' * (hammingDist tt'.1 tt'.2 : ℝ)) ≤
            Real.sqrt ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ')) := by
        intro b; cases b
        · simpa [coup_tail] using hcoupF_w1
        · simpa [coup_tail] using hcoupT_w1
      let e : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ≃
          (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)) :=
        Equiv.prodCongr (cubeEquiv n) (cubeEquiv n)
      let coup : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) → ℝ := fun xy =>
        let p := cubeEquiv n xy.1
        let q := cubeEquiv n xy.2
        coup₀ (p.1, q.1) * coup_tail p.1 (p.2, q.2)
      have hcoup_eval : ∀ b b' : Bool, ∀ t t' : Fin n → Bool,
          coup ((cubeEquiv n).symm (b, t), (cubeEquiv n).symm (b', t')) =
            coup₀ (b, b') * coup_tail b (t, t') := by
        intro b b' t t'
        simp [coup]
      have hm1 : ∀ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool, coup (x, y) = P x := by
        intro x
        let p := cubeEquiv n x
        have hx : x = (cubeEquiv n).symm p := ((cubeEquiv n).symm_apply_apply x).symm
        calc ∑ y : Fin (n + 1) → Bool, coup (x, y)
            = ∑ q : Bool × (Fin n → Bool), coup ((cubeEquiv n).symm p, (cubeEquiv n).symm q) := by
              rw [hx]
              exact (Equiv.sum_comp (cubeEquiv n).symm _).symm
          _ = ∑ b' : Bool, ∑ t' : Fin n → Bool,
                coup₀ (p.1, b') * coup_tail p.1 (p.2, t') := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun t' _ => ?_
              exact hcoup_eval p.1 b' p.2 t'
          _ = (∑ b' : Bool, coup₀ (p.1, b')) * (∑ t' : Fin n → Bool, coup_tail p.1 (p.2, t')) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = P₀ p.1 * Pcond p.1 p.2 := by
              rw [h0.1.2.1 p.1, (hcoup_tail_coup p.1).2.1 p.2]
          _ = P ((cubeEquiv n).symm (p.1, p.2)) := by
              dsimp only [Pcond]
              by_cases hp0 : P₀ p.1 = 0
              · have hzero : P ((cubeEquiv n).symm (p.1, p.2)) = 0 :=
                  (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hP.nonneg _).mp
                    hp0 p.2 (Finset.mem_univ p.2)
                simp [hp0, hzero]
              · simp [hp0, mul_div_cancel₀ _ hp0]
          _ = P x := by rw [← hx]
      have hm2 : ∀ y : Fin (n + 1) → Bool,
          ∑ x : Fin (n + 1) → Bool, coup (x, y) = cubeProd μ y := by
        intro y
        let q := cubeEquiv n y
        have hy : y = (cubeEquiv n).symm q := ((cubeEquiv n).symm_apply_apply y).symm
        calc ∑ x : Fin (n + 1) → Bool, coup (x, y)
            = ∑ p : Bool × (Fin n → Bool), coup ((cubeEquiv n).symm p, (cubeEquiv n).symm q) := by
              rw [hy]
              exact (Equiv.sum_comp (cubeEquiv n).symm _).symm
          _ = ∑ b : Bool, ∑ t : Fin n → Bool, coup₀ (b, q.1) * coup_tail b (t, q.2) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
              exact hcoup_eval b q.1 t q.2
          _ = ∑ b : Bool, coup₀ (b, q.1) * ∑ t : Fin n → Bool, coup_tail b (t, q.2) := by
              refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ b : Bool, coup₀ (b, q.1)) * cubeProd μ' q.2 := by
              simp_rw [fun b => (hcoup_tail_coup b).2.2 q.2, ← Finset.sum_mul]
          _ = μ 0 q.1 * cubeProd μ' q.2 := by rw [h0.1.2.2 q.1]
          _ = cubeProd μ ((cubeEquiv n).symm (q.1, q.2)) := (cubeProd_succ μ q.1 q.2).symm
          _ = cubeProd μ y := by rw [← hy]
      have hcoup_nn : ∀ xy : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), 0 ≤ coup xy := by
        intro xy
        exact mul_nonneg (h0.1.1.nonneg _) ((hcoup_tail_coup (cubeEquiv n xy.1).1).1.nonneg _)
      have hcoup_sum : ∑ xy : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), coup xy = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [hm1]
        exact hP.sum_eq_one
      have hdist_split : (∑ xy : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          coup xy * (hammingDist xy.1 xy.2 : ℝ)) =
          tvDist P₀ (μ 0) + ∑ b : Bool, P₀ b *
            ∑ tt' : (Fin n → Bool) × (Fin n → Bool),
              coup_tail b tt' * (hammingDist tt'.1 tt'.2 : ℝ) := by
        calc ∑ xy : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
              coup xy * (hammingDist xy.1 xy.2 : ℝ)
            = ∑ pq : (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)),
                coup ((cubeEquiv n).symm pq.1, (cubeEquiv n).symm pq.2) *
                  (hammingDist ((cubeEquiv n).symm pq.1) ((cubeEquiv n).symm pq.2) : ℝ) := by
              exact (Equiv.sum_comp e.symm _).symm
          _ = ∑ b : Bool, ∑ t : Fin n → Bool, ∑ b' : Bool, ∑ t' : Fin n → Bool,
                (coup₀ (b, b') * coup_tail b (t, t')) *
                  ((if b ≠ b' then (1 : ℝ) else 0) + (hammingDist t t' : ℝ)) := by
              rw [Fintype.sum_prod_type]
              rw [Fintype.sum_prod_type (f := fun p : Bool × (Fin n → Bool) =>
                ∑ q : Bool × (Fin n → Bool),
                  coup ((cubeEquiv n).symm p, (cubeEquiv n).symm q) *
                    (hammingDist ((cubeEquiv n).symm p) ((cubeEquiv n).symm q) : ℝ))]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun t' _ => ?_
              rw [hcoup_eval, hammingDist_succ, Nat.cast_add]
              simp only [apply_ite (Nat.cast : Nat → ℝ), Nat.cast_one, Nat.cast_zero]
          _ = (∑ b : Bool, ∑ b' : Bool,
                coup₀ (b, b') * (if b ≠ b' then (1 : ℝ) else 0) *
                  (∑ t : Fin n → Bool, ∑ t' : Fin n → Bool, coup_tail b (t, t'))) +
                (∑ b : Bool, (∑ b' : Bool, coup₀ (b, b')) *
                  ∑ t : Fin n → Bool, ∑ t' : Fin n → Bool,
                    coup_tail b (t, t') * (hammingDist t t' : ℝ)) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b' _ => ?_
                have hrearr : ∀ t t' : Fin n → Bool,
                    coup₀ (b, b') * coup_tail b (t, t') * (if b ≠ b' then (1 : ℝ) else 0) =
                      (coup₀ (b, b') * (if b ≠ b' then (1 : ℝ) else 0)) * coup_tail b (t, t') := by
                  intro t t'; ring
                simp_rw [hrearr, ← Finset.mul_sum]
              · refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]
                have hrearr : ∀ b' : Bool, ∀ t t' : Fin n → Bool,
                    coup₀ (b, b') * coup_tail b (t, t') * (hammingDist t t' : ℝ) =
                      coup₀ (b, b') * (coup_tail b (t, t') * (hammingDist t t' : ℝ)) := by
                  intro b' t t'; ring
                simp_rw [hrearr, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = tvDist P₀ (μ 0) + ∑ b : Bool, P₀ b *
                ∑ tt' : (Fin n → Bool) × (Fin n → Bool),
                  coup_tail b tt' * (hammingDist tt'.1 tt'.2 : ℝ) := by
              congr 1
              · have h1 : ∀ b : Bool,
                    ∑ t : Fin n → Bool, ∑ t' : Fin n → Bool, coup_tail b (t, t') = 1 := by
                  intro b
                  rw [← Fintype.sum_prod_type (coup_tail b)]
                  exact (hcoup_tail_coup b).1.sum_eq_one
                simp_rw [h1, mul_one]
                rw [← Fintype.sum_prod_type (fun p : Bool × Bool =>
                  coup₀ p * (if p.1 ≠ p.2 then (1 : ℝ) else 0))]
                exact h0.2
              · refine Finset.sum_congr rfl fun b _ => ?_
                dsimp only [P₀]
                rw [h0.1.2.1 b, ← Fintype.sum_prod_type
                  (fun tt' : (Fin n → Bool) × (Fin n → Bool) =>
                    coup_tail b tt' * (hammingDist tt'.1 tt'.2 : ℝ))]
      let A := klDiv P₀ (μ 0)
      let B := ∑ b : Bool, P₀ b * klDiv (Pcond b) (cubeProd μ')
      have hA_nn : 0 ≤ A := klDiv_nonneg hP₀_dist (hμ 0) hP₀_abs
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun b _ =>
        mul_nonneg (hP₀_dist.nonneg b)
          (klDiv_nonneg (hcond_prop b).1 (isDist_cubeProd fun i => hμ i.succ) (hcond_prop b).2)
      have hterm_le : tvDist P₀ (μ 0) ≤ Real.sqrt (A / 2) :=
        tvDist_le_sqrt_half_klDiv hP₀_dist (hμ 0) hP₀_abs
      have hjensen : (∑ b : Bool, P₀ b *
          Real.sqrt ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ'))) ≤
          Real.sqrt ((n : ℝ) / 2 * B) := by
        have hj := weighted_sq_le (Finset.univ : Finset Bool) P₀
          (fun b => Real.sqrt ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ')))
          (fun b _ => hP₀_dist.nonneg b) hP₀_dist.sum_eq_one
        have hsq : (∑ b : Bool, P₀ b *
            Real.sqrt ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ'))) ^ 2 ≤ (n : ℝ) / 2 * B := by
          have hpt : ∀ b : Bool,
              P₀ b * (Real.sqrt ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ'))) ^ 2 =
                P₀ b * ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ')) := by
            intro b
            have hnn := mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
              (klDiv_nonneg (hcond_prop b).1 (isDist_cubeProd fun i => hμ i.succ)
                (hcond_prop b).2)
            rw [Real.sq_sqrt hnn]
          rw [Finset.sum_congr rfl fun b _ => hpt b] at hj
          have hB : ∑ b : Bool, P₀ b * ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ')) =
              (n : ℝ) / 2 * B := by
            dsimp only [B]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          linarith
        have hsum_nn : 0 ≤ ∑ b : Bool, P₀ b *
            Real.sqrt ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ')) :=
          Finset.sum_nonneg fun b _ => mul_nonneg (hP₀_dist.nonneg b) (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq hsum_nn]
        exact Real.sqrt_le_sqrt hsq
      have htail_tot : (∑ b : Bool, P₀ b *
          ∑ tt' : (Fin n → Bool) × (Fin n → Bool),
            coup_tail b tt' * (hammingDist tt'.1 tt'.2 : ℝ)) ≤ Real.sqrt ((n : ℝ) / 2 * B) := by
        calc ∑ b : Bool, P₀ b *
              ∑ tt' : (Fin n → Bool) × (Fin n → Bool),
                coup_tail b tt' * (hammingDist tt'.1 tt'.2 : ℝ)
            ≤ ∑ b : Bool, P₀ b * Real.sqrt ((n : ℝ) / 2 * klDiv (Pcond b) (cubeProd μ')) :=
              Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left (hcoup_tail_w1 b) (hP₀_dist.nonneg b)
          _ ≤ Real.sqrt ((n : ℝ) / 2 * B) := hjensen
      have hcs : Real.sqrt (A / 2) + Real.sqrt ((n : ℝ) / 2 * B) ≤
          Real.sqrt (((n + 1 : Nat) : ℝ) / 2 * (A + B)) := by
        have hdiff_sq : 0 ≤ (Real.sqrt ((n : ℝ) * A / 2) - Real.sqrt (B / 2)) ^ 2 := sq_nonneg _
        have hmul_sq : 2 * Real.sqrt (A / 2) * Real.sqrt ((n : ℝ) / 2 * B) =
            2 * Real.sqrt ((n : ℝ) * A / 2) * Real.sqrt (B / 2) := by
          have hL : Real.sqrt (A / 2) * Real.sqrt ((n : ℝ) / 2 * B) =
              Real.sqrt ((A / 2) * ((n : ℝ) / 2 * B)) :=
            (Real.sqrt_mul (by positivity) ((n : ℝ) / 2 * B)).symm
          have hR : Real.sqrt ((n : ℝ) * A / 2) * Real.sqrt (B / 2) =
              Real.sqrt (((n : ℝ) * A / 2) * (B / 2)) :=
            (Real.sqrt_mul (by positivity) (B / 2)).symm
          have heq : (A / 2) * ((n : ℝ) / 2 * B) = ((n : ℝ) * A / 2) * (B / 2) := by ring
          rw [mul_assoc 2, hL, heq, ← hR, ← mul_assoc]
        have hsq_le : (Real.sqrt (A / 2) + Real.sqrt ((n : ℝ) / 2 * B)) ^ 2 ≤
            ((n + 1 : Nat) : ℝ) / 2 * (A + B) := by
          have h1 : (Real.sqrt (A / 2)) ^ 2 = A / 2 := Real.sq_sqrt (by positivity)
          have h2 : (Real.sqrt ((n : ℝ) / 2 * B)) ^ 2 = (n : ℝ) / 2 * B :=
            Real.sq_sqrt (by positivity)
          have h3 : (Real.sqrt ((n : ℝ) * A / 2)) ^ 2 = (n : ℝ) * A / 2 :=
            Real.sq_sqrt (by positivity)
          have h4 : (Real.sqrt (B / 2)) ^ 2 = B / 2 := Real.sq_sqrt (by positivity)
          push_cast
          linarith [hdiff_sq]
        have hsum_nn : 0 ≤ Real.sqrt (A / 2) + Real.sqrt ((n : ℝ) / 2 * B) := by positivity
        rw [← Real.sqrt_sq hsum_nn]
        exact Real.sqrt_le_sqrt hsq_le
      refine ⟨coup, ⟨⟨hcoup_nn, hcoup_sum⟩, hm1, hm2⟩, ?_⟩
      calc ∑ xy : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), coup xy * (hammingDist xy.1 xy.2 : ℝ)
          = tvDist P₀ (μ 0) + ∑ b : Bool, P₀ b *
              ∑ tt' : (Fin n → Bool) × (Fin n → Bool),
                coup_tail b tt' * (hammingDist tt'.1 tt'.2 : ℝ) := hdist_split
        _ ≤ Real.sqrt (A / 2) + Real.sqrt ((n : ℝ) / 2 * B) := add_le_add hterm_le htail_tot
        _ ≤ Real.sqrt (((n + 1 : Nat) : ℝ) / 2 * (A + B)) := hcs
        _ = Real.sqrt (((n + 1 : Nat) : ℝ) / 2 * klDiv P (cubeProd μ)) := by
            rw [← hkl_chain]

/-- Marton transportation-cost inequality specialized to the uniform Boolean cube `unifCube n`. -/
theorem marton_w1_unifCube (n : Nat) {P : (Fin n → Bool) → ℝ} (hP : IsDist P) :
    ∃ coup : (Fin n → Bool) × (Fin n → Bool) → ℝ,
      IsCoupling coup P (unifCube n) ∧
        (∑ xy : (Fin n → Bool) × (Fin n → Bool), coup xy * (hammingDist xy.1 xy.2 : ℝ)) ≤
          Real.sqrt ((n : ℝ) / 2 * klDiv P (unifCube n)) := by
  have hμ1 : IsDist (fun _ : Bool => (1 / 2 : ℝ)) := ⟨fun _ => by norm_num, by
    rw [Fintype.sum_bool]; norm_num⟩
  have hpos := (isDist_unifCube n).2
  have habs : ∀ x, 0 < P x → 0 < cubeProd (fun _ _ => (1 / 2 : ℝ)) x := by
    intro x _; rw [← unifCube_eq_cubeProd]; exact hpos x
  obtain ⟨coup, hc, hw1⟩ := marton_w1_le_sqrt_kl n P (fun _ _ => (1 / 2 : ℝ)) hP (fun _ => hμ1) habs
  rw [← unifCube_eq_cubeProd] at hc hw1
  exact ⟨coup, hc, hw1⟩

/-! ## Section 3: Finite Marton Diameter Upper Bound & Explicit Guard Checks -/

/-- Uniform distribution supported on a nonempty finite subset `S : Finset α`. -/
noncomputable def unifSubsetDist {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) : α → ℝ :=
  fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0

/-- `unifSubsetDist S` is a valid probability distribution whenever `S.Nonempty`. -/
theorem isDist_unifSubsetDist {α : Type} [Fintype α] [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) :
    IsDist (unifSubsetDist S) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  refine ⟨fun x => ?_, ?_⟩
  · dsimp only [unifSubsetDist]; split_ifs <;> [exact inv_nonneg.mpr hcard_pos.le; exact le_rfl]
  · dsimp only [unifSubsetDist]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard_pos.ne']

/-- Exact KL divergence of `unifSubsetDist S` relative to `unifCube n`: `log (2^n / |S|)`. -/
theorem klDiv_unifSubsetDist_unifCube (n : Nat) {S : Finset (Fin n → Bool)} (hS : S.Nonempty) :
    klDiv (unifSubsetDist S) (unifCube n) = Real.log ((2 ^ n : ℝ) / (S.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hratio : ∀ _x : Fin n → Bool,
      (S.card : ℝ)⁻¹ / ((1 / 2 : ℝ) ^ n) = (2 ^ n : ℝ) / (S.card : ℝ) := by
    intro _x
    rw [one_div, inv_pow, div_inv_eq_mul, inv_mul_eq_div]
  dsimp only [klDiv, unifSubsetDist, unifCube]
  have hterm : ∀ x : Fin n → Bool,
      (if x ∈ S then (S.card : ℝ)⁻¹ else 0) *
        Real.log ((if x ∈ S then (S.card : ℝ)⁻¹ else 0) / ((1 / 2 : ℝ) ^ n)) =
        if x ∈ S then (S.card : ℝ)⁻¹ * Real.log ((2 ^ n : ℝ) / (S.card : ℝ)) else 0 := by
    intro x
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, hratio x]
    · simp [hx]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]

/-- Bitwise complement involution on `{0, 1}^n`. -/
def flipCube {n : Nat} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !(x i)

/-- `flipCube` is involutive and injective. -/
theorem flipCube_injective (n : Nat) : Function.Injective (@flipCube n) := by
  intro x y h
  funext i
  have hi := congrFun h i
  dsimp only [flipCube] at hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

/-- Symmetry of Hamming distance on `{0, 1}^n`. -/
theorem hammingDist_symm {n : Nat} (x y : Fin n → Bool) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

/-- Triangle inequality for Hamming distance on `{0, 1}^n`. -/
theorem hammingDist_triangle {n : Nat} (x z y : Fin n → Bool) :
    hammingDist x y ≤ hammingDist x z + hammingDist z y := by
  unfold hammingDist
  have hsub : (Finset.univ.filter fun i : Fin n => x i ≠ y i) ⊆
      (Finset.univ.filter fun i : Fin n => x i ≠ z i) ∪
        (Finset.univ.filter fun i : Fin n => z i ≠ y i) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hnot
    push Not at hnot
    exact hi (hnot.1.trans hnot.2)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- **`[KK16-0BB]` Finite Marton Diameter Upper Bound (Replacing Kleitman `Lemma 12`):**
For ALL `n, U : Nat` with `1 ≤ U ≤ n`, any nonempty subset `S ⊆ {0, 1}^n` of diameter `< U`
satisfies `|S| < 2^n * exp(-(n - U)^2 / (2 n))`. -/
theorem kk16_finite_marton_diameter_card_lt {n U : Nat} (hU1 : 1 ≤ U) (hUn : U ≤ n)
    {S : Finset (Fin n → Bool)} (hS : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y < U) :
    (S.card : ℝ) < (2 ^ n : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) := by
  let Sbar : Finset (Fin n → Bool) := S.image flipCube
  have hSbar_ne : Sbar.Nonempty := hS.image flipCube
  have hSbar_card : Sbar.card = S.card := Finset.card_image_of_injective S (flipCube_injective n)
  let P := unifSubsetDist S
  let Q := unifSubsetDist Sbar
  have hP_dist : IsDist P := isDist_unifSubsetDist hS
  have hQ_dist : IsDist Q := isDist_unifSubsetDist hSbar_ne
  obtain ⟨coup₁, hcoup₁_coup, hcoup₁_w1⟩ := marton_w1_unifCube n hP_dist
  obtain ⟨coup₂rev, hcoup₂_coup_rev, hcoup₂_w1_rev⟩ := marton_w1_unifCube n hQ_dist
  let coup₂ : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun zy => coup₂rev (zy.2, zy.1)
  have hcoup₂_coup : IsCoupling coup₂ (unifCube n) Q := by
    let sw : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
      Equiv.prodComm _ _
    refine ⟨⟨fun zy => hcoup₂_coup_rev.1.nonneg _, ?_⟩, hcoup₂_coup_rev.2.2, hcoup₂_coup_rev.2.1⟩
    calc ∑ zy : (Fin n → Bool) × (Fin n → Bool), coup₂ zy
        = ∑ yz : (Fin n → Bool) × (Fin n → Bool), coup₂rev yz := Equiv.sum_comp sw coup₂rev
      _ = 1 := hcoup₂_coup_rev.1.sum_eq_one
  have hcoup₂_w1 : (∑ zy : (Fin n → Bool) × (Fin n → Bool),
      coup₂ zy * (hammingDist zy.1 zy.2 : ℝ)) ≤
      Real.sqrt ((n : ℝ) / 2 * klDiv Q (unifCube n)) := by
    let sw : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
      Equiv.prodComm _ _
    have heq : (∑ zy : (Fin n → Bool) × (Fin n → Bool),
        coup₂ zy * (hammingDist zy.1 zy.2 : ℝ)) =
        ∑ yz : (Fin n → Bool) × (Fin n → Bool),
          coup₂rev yz * (hammingDist yz.1 yz.2 : ℝ) := by
      have hterm : ∀ zy : (Fin n → Bool) × (Fin n → Bool),
          coup₂ zy * (hammingDist zy.1 zy.2 : ℝ) =
            coup₂rev (sw zy) * (hammingDist (sw zy).1 (sw zy).2 : ℝ) := by
        intro zy
        dsimp only [coup₂, sw, Equiv.prodComm_apply]
        rw [hammingDist_symm]
        rfl
      simp_rw [hterm]
      exact Equiv.sum_comp sw (fun yz => coup₂rev yz * (hammingDist yz.1 yz.2 : ℝ))
    rw [heq]
    exact hcoup₂_w1_rev
  let γ := glueCouplings coup₁ coup₂ (unifCube n)
  obtain ⟨hγ_coup, hγ_tri⟩ := glueCouplings_spec hcoup₁_coup hcoup₂_coup (isDist_unifCube n).2
    (fun x y => (hammingDist x y : ℝ)) (fun x z => (hammingDist x z : ℝ))
    (fun z y => (hammingDist z y : ℝ)) (fun x z y => by exact_mod_cast hammingDist_triangle x z y)
  have hsupp : ∀ xy : (Fin n → Bool) × (Fin n → Bool), 0 < γ xy →
      ((n : ℝ) - (U : ℝ) + 1) ≤ (hammingDist xy.1 xy.2 : ℝ) := by
    intro xy hγ_pos
    have hx_pos : 0 < P xy.1 := by
      rw [← hγ_coup.2.1 xy.1]
      exact Finset.single_le_sum (fun b _ => hγ_coup.1.nonneg (xy.1, b)) (Finset.mem_univ xy.2) |>.trans_lt'
        hγ_pos
    have hy_pos : 0 < Q xy.2 := by
      rw [← hγ_coup.2.2 xy.2]
      exact Finset.single_le_sum (fun a _ => hγ_coup.1.nonneg (a, xy.2)) (Finset.mem_univ xy.1) |>.trans_lt'
        hγ_pos
    have hxS : xy.1 ∈ S := by
      by_contra hnot
      simp [P, unifSubsetDist, hnot] at hx_pos
    have hySbar : xy.2 ∈ Sbar := by
      by_contra hnot
      simp [Q, unifSubsetDist, hnot] at hy_pos
    obtain ⟨z, hzS, hzy⟩ := Finset.mem_image.mp hySbar
    have hxz_lt : hammingDist xy.1 z < U := hdiam xy.1 hxS z hzS
    have hflip : hammingDist xy.2 xy.1 = n - hammingDist z xy.1 := by
      rw [← hzy]
      exact hammingDist_flip_left z xy.1
    have hge : n - U + 1 ≤ hammingDist xy.1 xy.2 := by
      rw [hammingDist_symm xy.1 xy.2, hflip, hammingDist_symm z xy.1]
      omega
    have hcast : ((n - U + 1 : Nat) : ℝ) = (n : ℝ) - (U : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hUn]
    rw [← hcast]
    exact Nat.cast_le.mpr hge
  have hlower : (n : ℝ) - (U : ℝ) + 1 ≤
      ∑ xy : (Fin n → Bool) × (Fin n → Bool), γ xy * (hammingDist xy.1 xy.2 : ℝ) := by
    calc (n : ℝ) - (U : ℝ) + 1
        = ∑ xy : (Fin n → Bool) × (Fin n → Bool), γ xy * ((n : ℝ) - (U : ℝ) + 1) := by
          rw [← Finset.sum_mul, hγ_coup.1.sum_eq_one, one_mul]
      _ ≤ ∑ xy : (Fin n → Bool) × (Fin n → Bool), γ xy * (hammingDist xy.1 xy.2 : ℝ) := by
          refine Finset.sum_le_sum fun xy _ => ?_
          rcases (hγ_coup.1.nonneg xy).eq_or_lt with h0 | hpos
          · dsimp only [γ]; rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hsupp xy hpos) hpos.le
  have hkl_eq : klDiv Q (unifCube n) = klDiv P (unifCube n) := by
    rw [klDiv_unifSubsetDist_unifCube n hSbar_ne, klDiv_unifSubsetDist_unifCube n hS, hSbar_card]
  let L := Real.log ((2 ^ n : ℝ) / (S.card : ℝ))
  have hklP : klDiv P (unifCube n) = L := klDiv_unifSubsetDist_unifCube n hS
  have hL_nn : 0 ≤ L := by
    have hcard_le : (S.card : ℝ) ≤ (2 ^ n : ℝ) := by
      exact_mod_cast (by
        simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
          Finset.card_le_univ S)
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    exact Real.log_nonneg ((one_le_div hcard_pos).mpr hcard_le)
  have hupper : (∑ xy : (Fin n → Bool) × (Fin n → Bool), γ xy * (hammingDist xy.1 xy.2 : ℝ)) ≤
      Real.sqrt (2 * (n : ℝ) * L) := by
    have hsqrt_double : 2 * Real.sqrt ((n : ℝ) / 2 * L) = Real.sqrt (2 * (n : ℝ) * L) := by
      have hnn : 0 ≤ (n : ℝ) / 2 * L := by positivity
      calc 2 * Real.sqrt ((n : ℝ) / 2 * L)
          = Real.sqrt (4 : ℝ) * Real.sqrt ((n : ℝ) / 2 * L) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (4 * ((n : ℝ) / 2 * L)) := (Real.sqrt_mul (by norm_num) ((n : ℝ) / 2 * L)).symm
        _ = Real.sqrt (2 * (n : ℝ) * L) := by congr 1; ring
    calc ∑ xy : (Fin n → Bool) × (Fin n → Bool), γ xy * (hammingDist xy.1 xy.2 : ℝ)
        ≤ (∑ xy, coup₁ xy * (hammingDist xy.1 xy.2 : ℝ)) +
            (∑ zy, coup₂ zy * (hammingDist zy.1 zy.2 : ℝ)) := hγ_tri
      _ ≤ Real.sqrt ((n : ℝ) / 2 * klDiv P (unifCube n)) +
            Real.sqrt ((n : ℝ) / 2 * klDiv Q (unifCube n)) := add_le_add hcoup₁_w1 hcoup₂_w1
      _ = 2 * Real.sqrt ((n : ℝ) / 2 * L) := by rw [hkl_eq, hklP, two_mul]
      _ = Real.sqrt (2 * (n : ℝ) * L) := hsqrt_double
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hU1 hUn)
  have hnU_nn : 0 ≤ (n : ℝ) - (U : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hUn)
  have hstrict : (n : ℝ) - (U : ℝ) < Real.sqrt (2 * (n : ℝ) * L) := by linarith
  have hsq_lt : ((n : ℝ) - (U : ℝ)) ^ 2 < 2 * (n : ℝ) * L := by
    have hmul : ((n : ℝ) - (U : ℝ)) ^ 2 < (Real.sqrt (2 * (n : ℝ) * L)) ^ 2 := by
      nlinarith
    rwa [Real.sq_sqrt (by positivity)] at hmul
  have hdiv_lt : ((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)) < L := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hexp_lt : Real.exp (((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) <
      (2 ^ n : ℝ) / (S.card : ℝ) := by
    have hr := Real.exp_lt_exp.mpr hdiv_lt
    rwa [Real.exp_log (div_pos (by positivity) hcard_pos)] at hr
  have hexp_neg : Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) =
      (Real.exp (((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1; ring
  rw [hexp_neg]
  have h1 := (lt_div_iff₀ hcard_pos).mp hexp_lt
  have hpos_e : 0 < Real.exp (((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) := Real.exp_pos _
  rw [← div_eq_mul_inv, lt_div_iff₀ hpos_e]
  linarith

/-- Nonemptiness-free variant of `kk16_finite_marton_diameter_card_lt` for direct summation over
protocol leaves. -/
theorem kk16_finite_marton_empty_or_card_lt {n U : Nat} (hU1 : 1 ≤ U) (hUn : U ≤ n)
    (S : Finset (Fin n → Bool)) (hdiam : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y < U) :
    (S.card : ℝ) < (2 ^ n : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ))) := by
  by_cases hS : S.Nonempty
  · exact kk16_finite_marton_diameter_card_lt hU1 hUn hS hdiam
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- Explicit `[KK16-E3]` lower guard check at `U = 0`: diameter `< 0` forces `S = ∅`. -/
theorem kk16_marton_guard_U_zero (n : Nat) (S : Finset (Fin n → Bool))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y < 0) :
    S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have := hdiam x hx x hx
  omega

/-- Explicit `[KK16-E3]` upper guard check at `U = n + 1`: for `n ≥ 1`, `S = Finset.univ` has
diameter `< n + 1` yet fails `|S| < 2^n * exp(-(n - U)^2 / (2n))` under both real and
truncated natural subtraction. -/
theorem kk16_marton_guard_U_gt_n {n : Nat} (hn : 1 ≤ n) :
    let U := n + 1
    let S : Finset (Fin n → Bool) := Finset.univ
    (∀ x ∈ S, ∀ y ∈ S, hammingDist x y < U) ∧
      ¬ ((S.card : ℝ) < (2 ^ n : ℝ) * Real.exp (-((n : ℝ) - (U : ℝ)) ^ 2 / (2 * (n : ℝ)))) ∧
      ¬ ((S.card : ℝ) < (2 ^ n : ℝ) * Real.exp (-(((n - U : Nat) : ℝ) ^ 2) / (2 * (n : ℝ)))) := by
  intro U S
  refine ⟨fun x _ y _ => ?_, ?_, ?_⟩
  · have hle : hammingDist x y ≤ n := by
      unfold hammingDist
      simpa [Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i ≠ y i)
    dsimp only [U]
    omega
  · simp only [S, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, U, not_lt]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have harg : -((n : ℝ) - ((n + 1 : Nat) : ℝ)) ^ 2 / (2 * (n : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hexp_le : Real.exp (-((n : ℝ) - ((n + 1 : Nat) : ℝ)) ^ 2 / (2 * (n : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr harg
    calc (2 : ℝ) ^ n * Real.exp (-((n : ℝ) - ((n + 1 : Nat) : ℝ)) ^ 2 / (2 * (n : ℝ)))
        ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (2 : ℝ) ^ n := mul_one _
  · simp only [S, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, U, show n - (n + 1) = 0 by omega, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
      mul_one, lt_self_iff_false]

end PNP.KK16FiniteMartonDiameterCore
