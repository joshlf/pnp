/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import PNP.R21DecisionListUsefulIndicesCore

/-!
# Decision-List Shrinkage Theorem, Orthogonal Variants, and Optimality (Rossman 2021)

This module formalizes Section 1, Section 3.2 (Theorem 3), Section 3.3 (Corollary 14),
and Section 3.4 (read-once distinct-leaf optimality lower bound) of Benjamin Rossman,
*Shrinkage of Decision Lists and DNF Formulas*, ITCS 2021, LIPIcs Vol. 185, pp. 70:1–70:14
(`https://doi.org/10.4230/LIPIcs.ITCS.2021.70`).

## Main Results & Audited Repairs (`[R21-E1]`, `[R21-E3]`, `[R21-E7]`)

1. **Shrinkage Exponent `rossmanGamma` (`[R21-E1]`):**
   - `rossmanGamma p` extends `log_{2/(1-p)}((1+p)/(1-p))` cleanly to `[0, 1]` (`0 ↦ 0`, `1 ↦ 1`),
     satisfies `0 ≤ rossmanGamma p ≤ 1` and `log₂(1 + p) ≤ rossmanGamma p`, and hits the exact
     quadratic-root crossing `rossmanGamma (√5 - 2) = 1 / 2`.
2. **Clause-Hit Distribution `muDist` (`[R21-E1]`, `[R21-E3]`):**
   - `muClass` and `muDist L p` define Rossman's exact probability distribution over `Fin L.size`
     (`∑ ℓ, muDist L p ℓ = 1`), with positive-support vanishing `muDist L p ℓ = 0 → P[ℓ ∈ U] = 0`
     (`p ∈ (0, 1)`) and an explicit shadowed-clause witness (`r21_e1_shadowed_clause_mu_zero`).
   - Eq. `(2)` (`muDist_le_of_not_last`) holds strictly on non-last indices `ℓ.val + 1 < L.size`;
     the `[R21-E3]` last-clause ODL counterexample (`r21_e3_last_clause_counterexample`, `3/4 > 1/4`)
     explains why `ℓ = last` is handled directly via `P[last ∈ U] ≤ muDist L p last`.
3. **Theorem 3 & Corollary 14 (`DL`, `ODL`, `wODL`, DNF/CNF):**
   - `rossman21_theorem3_dl`: `𝔼[DL(f ↾ R_p)] ≤ DL(f)^{γ(p)}` for all `p ∈ [0, 1]`.
   - `rossman21_corollary14_odl` & `rossman21_corollary14_wodl`: identical bounds for `ODL` and `wODL`.
   - `[R21-E7]` DNF/CNF exactness audit: Rossman's Section 2.2 convention `DNF(1) = 1` falsifies
     the unadjusted printed `𝔼[DNF(f ↾ R_p) + 1] ≤ (DNF(f) + 1)^{γ(p)}` on both `f ≡ 1` and
     `f(x₀) = x₀` at `p = 1/2` (`7/4 > √3`), verified by explicit counterexamples. We prove both
     the exact correction `+ P[f ↾ R_p ≡ 1]` (and `𝔼[DNF(f ↾ R_p)] ≤ (DNF(f) + 1)^{γ(p)}`) and
     the unconditional `dnfSizeAC0 + 1` shrinkage bound (`const true` assigned size `0`).
4. **Section 3.4 Read-Once Lower Bound:**
   - On `id : (Fin k → Bool) → (Fin k → Bool)`, `DL = wODL = ODL = 2^k` and `𝔼 = (1 + p)^k`,
     proving any universal shrinkage exponent `c` satisfies `log₂(1 + p) ≤ c`.
-/

set_option autoImplicit false

namespace PNP.R21DecisionListShrinkageTheorem

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore
open PNP.R21DecisionListUsefulIndicesCore

/-! ## Section 1: Rossman's Shrinkage Exponent `γ(p)` (`[R21-E1]`) -/

/-- Rossman's decision-list shrinkage exponent `γ(p) = log_{2/(1-p)}((1+p)/(1-p))`,
cleanly extended to `0` on `p ≤ 0` and `1` on `1 ≤ p` (`[R21-E1]`). -/
noncomputable def rossmanGamma (p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if 1 ≤ p then 1
  else Real.log ((1 + p) / (1 - p)) / Real.log (2 / (1 - p))

/-- Boundary value `γ(0) = 0`. -/
@[simp] theorem rossmanGamma_zero : rossmanGamma 0 = 0 := by
  simp [rossmanGamma]

/-- Boundary value `γ(1) = 1`. -/
@[simp] theorem rossmanGamma_one : rossmanGamma 1 = 1 := by
  simp [rossmanGamma]

/-- Formula for `rossmanGamma p` on the open interval `(0, 1)`. -/
theorem rossmanGamma_eq_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    rossmanGamma p = Real.log ((1 + p) / (1 - p)) / Real.log (2 / (1 - p)) := by
  have hn0 : ¬ p ≤ 0 := not_le.mpr hp0
  have hn1 : ¬ 1 ≤ p := not_le.mpr hp1
  simp [rossmanGamma, hn0, hn1]

/-- For every `p : ℝ`, `0 ≤ rossmanGamma p`. -/
theorem rossmanGamma_nonneg (p : ℝ) : 0 ≤ rossmanGamma p := by
  by_cases hp0 : p ≤ 0
  · simp [rossmanGamma, hp0]
  · by_cases hp1 : 1 ≤ p
    · simp [rossmanGamma, hp0, hp1]
    · have hp0' : 0 < p := lt_of_not_ge hp0
      have hp1' : p < 1 := lt_of_not_ge hp1
      rw [rossmanGamma_eq_of_mem_Ioo hp0' hp1']
      have h1p : 0 < 1 - p := sub_pos.mpr hp1'
      have hnum : 1 ≤ (1 + p) / (1 - p) := (one_le_div h1p).mpr (by linarith)
      have hden : 1 ≤ 2 / (1 - p) := (one_le_div h1p).mpr (by linarith)
      exact div_nonneg (Real.log_nonneg hnum) (Real.log_nonneg hden)

/-- For every `p : ℝ`, `rossmanGamma p ≤ 1`. -/
theorem rossmanGamma_le_one (p : ℝ) : rossmanGamma p ≤ 1 := by
  by_cases hp0 : p ≤ 0
  · simp [rossmanGamma, hp0]
  · by_cases hp1 : 1 ≤ p
    · simp [rossmanGamma, hp0, hp1]
    · have hp0' : 0 < p := lt_of_not_ge hp0
      have hp1' : p < 1 := lt_of_not_ge hp1
      rw [rossmanGamma_eq_of_mem_Ioo hp0' hp1']
      have h1p : 0 < 1 - p := sub_pos.mpr hp1'
      have hratio_pos : 0 < (1 + p) / (1 - p) := div_pos (by linarith) h1p
      have hden_gt1 : 1 < 2 / (1 - p) := (one_lt_div h1p).mpr (by linarith)
      have hden_pos : 0 < Real.log (2 / (1 - p)) := Real.log_pos hden_gt1
      have hle : (1 + p) / (1 - p) ≤ 2 / (1 - p) := div_le_div_of_nonneg_right (by linarith) h1p.le
      exact (div_le_one hden_pos).mpr (Real.log_le_log hratio_pos hle)

/-- Power identity `(2 / (1 - p))^{γ(p)} = (1 + p) / (1 - p)` for `p ∈ (0, 1)`. -/
theorem two_div_one_sub_rpow_rossmanGamma {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 / (1 - p)) ^ rossmanGamma p = (1 + p) / (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hb_pos : 0 < 2 / (1 - p) := div_pos (by norm_num) h1p
  have hb_gt1 : 1 < 2 / (1 - p) := (one_lt_div h1p).mpr (by linarith)
  have hlog_ne : Real.log (2 / (1 - p)) ≠ 0 := (Real.log_pos hb_gt1).ne'
  have hr_pos : 0 < (1 + p) / (1 - p) := div_pos (by linarith) h1p
  rw [rossmanGamma_eq_of_mem_Ioo hp0 hp1, Real.rpow_def_of_pos hb_pos]
  have hmul : Real.log (2 / (1 - p)) *
      (Real.log ((1 + p) / (1 - p)) / Real.log (2 / (1 - p))) =
      Real.log ((1 + p) / (1 - p)) :=
    mul_div_cancel₀ _ hlog_ne
  rw [hmul, Real.exp_log hr_pos]

/-- Exact inequality `log₂(1 + p) ≤ γ(p)` for all `p ∈ [0, 1]`. -/
theorem logb_two_one_add_le_rossmanGamma {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.logb 2 (1 + p) ≤ rossmanGamma p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · norm_num
    · rw [rossmanGamma_eq_of_mem_Ioo hp0' hp1', Real.logb]
      have h1p : 0 < 1 - p := sub_pos.mpr hp1'
      have h1ap : 0 < 1 + p := by linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hden_pos : 0 < Real.log (2 / (1 - p)) :=
        Real.log_pos ((one_lt_div h1p).mpr (by linarith))
      rw [div_le_div_iff₀ hlog2_pos hden_pos]
      rw [Real.log_div (by norm_num) h1p.ne', Real.log_div h1ap.ne' h1p.ne']
      have h1 : Real.log (1 - p) ≤ 0 := Real.log_nonpos h1p.le (by linarith)
      have h2 : Real.log (1 + p) ≤ Real.log 2 := Real.log_le_log h1ap (by linarith)
      nlinarith

/-- Exact quadratic crossing witness: `γ(√5 - 2) = 1 / 2`. -/
theorem rossmanGamma_sqrt_five_sub_two : rossmanGamma (Real.sqrt 5 - 2) = 1 / 2 := by
  set p₀ : ℝ := Real.sqrt 5 - 2
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp0_pos : 0 < p₀ := by
    have h4 : (2 : ℝ) < Real.sqrt 5 := by
      have : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by norm_num [hsq5]
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) this
    dsimp only [p₀]; linarith
  have hp0_lt1 : p₀ < 1 := by
    have h9 : Real.sqrt 5 < 3 := by
      have : (Real.sqrt 5) ^ 2 < (3 : ℝ) ^ 2 := by norm_num [hsq5]
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
    dsimp only [p₀]; linarith
  have hquad : p₀ ^ 2 + 4 * p₀ - 1 = 0 := by
    dsimp only [p₀]; nlinarith [hsq5]
  have h1p : 0 < 1 - p₀ := sub_pos.mpr hp0_lt1
  have hr_pos : 0 < (1 + p₀) / (1 - p₀) := div_pos (by linarith) h1p
  have hsq_eq : ((1 + p₀) / (1 - p₀)) ^ 2 = 2 / (1 - p₀) := by
    field_simp [h1p.ne']
    nlinarith [hquad]
  have hlog_eq : Real.log (2 / (1 - p₀)) = 2 * Real.log ((1 + p₀) / (1 - p₀)) := by
    rw [← hsq_eq, Real.log_pow]; norm_num
  have hden_pos : 0 < Real.log (2 / (1 - p₀)) :=
    Real.log_pos ((one_lt_div h1p).mpr (by linarith))
  rw [rossmanGamma_eq_of_mem_Ioo hp0_pos hp0_lt1, hlog_eq]
  have hlog_r_ne : Real.log ((1 + p₀) / (1 - p₀)) ≠ 0 := by linarith
  field_simp [hlog_r_ne]

/-! ## Section 2: Rossman's `μ` Distribution, Positive Support, & Eq. `(2)` (`[R21-E1]`, `[R21-E3]`) -/

/-- Deterministic classification index assigning each restriction `σ` to `max(U(σ))` when
`C_{max(U(σ))} ↾ σ ≡ 1` and otherwise to the final index `L.size - 1`. -/
noncomputable def muClass {n : Nat} {Out : Type} (L : DecisionList n Out)
    (σ : Restriction n) : Fin L.size :=
  let ℓ := maxUseful L σ
  if (L.entries[ℓ]).clause.fixedTrue σ then ℓ
  else ⟨L.size - 1, Nat.sub_lt L.one_le_size (by decide)⟩

/-- Characterization of `muClass L σ = ℓ` on non-last indices (`ℓ.val + 1 < L.size`):
`max(U(σ)) = ℓ` AND `C_ℓ ↾ σ ≡ 1`. -/
theorem muClass_eq_iff_of_not_last {n : Nat} {Out : Type} (L : DecisionList n Out)
    (σ : Restriction n) {ℓ : Fin L.size} (hℓ : ℓ.val + 1 < L.size) :
    muClass L σ = ℓ ↔ maxUseful L σ = ℓ ∧ (L.entries[ℓ]).clause.fixedTrue σ := by
  dsimp only [muClass]
  split_ifs with hfix
  · constructor
    · intro h; subst h; exact ⟨rfl, hfix⟩
    · rintro ⟨h, _⟩; exact h
  · constructor
    · intro h
      have hv : L.size - 1 = ℓ.val := congrArg Fin.val h
      omega
    · rintro ⟨h, hft⟩
      have hcongr : (L.entries[maxUseful L σ]).clause = (L.entries[ℓ]).clause := by
        congr 1; exact congrArg (L.entries[·]) h
      rw [hcongr] at hfix
      exact absurd hft hfix

/-- If `maxUseful L σ = ⟨L.size - 1, _⟩`, then `muClass L σ = ⟨L.size - 1, _⟩`. -/
theorem muClass_eq_last_of_maxUseful {n : Nat} {Out : Type} (L : DecisionList n Out)
    (σ : Restriction n) (hmax : (maxUseful L σ).val + 1 = L.size) :
    muClass L σ = ⟨L.size - 1, Nat.sub_lt L.one_le_size (by decide)⟩ := by
  dsimp only [muClass]
  split_ifs
  · exact Fin.ext (by have := (maxUseful L σ).isLt; change (maxUseful L σ).val = L.size - 1; omega)
  · rfl

/-- Rossman's clause-hit probability vector `μ_ℓ` (`Fin L.size → ℝ`): probability mass under `R_p`
that `muClass L σ = ℓ`. -/
noncomputable def muDist {n : Nat} {Out : Type} (L : DecisionList n Out) (p : ℝ)
    (ℓ : Fin L.size) : ℝ :=
  restrProb p (fun σ => muClass L σ = ℓ)

/-- `0 ≤ muDist L p ℓ` for all `p ∈ [0, 1]`. -/
theorem muDist_nonneg {n : Nat} {Out : Type} (L : DecisionList n Out) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℓ : Fin L.size) : 0 ≤ muDist L p ℓ := by
  classical
  unfold muDist restrProb
  exact Finset.sum_nonneg fun σ _ => by
    split_ifs
    · exact restrWeight_nonneg hp0 hp1 σ
    · exact le_rfl

/-- `muDist L p` is a probability distribution on `Fin L.size`: `∑ ℓ, muDist L p ℓ = 1`. -/
theorem sum_muDist_eq_one {n : Nat} {Out : Type} (L : DecisionList n Out) (p : ℝ) :
    ∑ ℓ : Fin L.size, muDist L p ℓ = 1 := by
  classical
  unfold muDist restrProb
  rw [Finset.sum_comm]
  calc ∑ σ : Restriction n, ∑ ℓ : Fin L.size, (if muClass L σ = ℓ then restrWeight p σ else 0)
      = ∑ σ : Restriction n, restrWeight p σ := by
          apply Finset.sum_congr rfl; intro σ _
          simp
    _ = 1 := sum_restrWeight p

/-- Every restriction `σ` has `muDist L p ℓ ≤ 1` for `p ∈ [0, 1]`. -/
theorem muDist_le_one {n : Nat} {Out : Type} (L : DecisionList n Out) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ℓ : Fin L.size) : muDist L p ℓ ≤ 1 := by
  calc muDist L p ℓ
      ≤ ∑ k : Fin L.size, muDist L p k :=
          Finset.single_le_sum (fun k _ => muDist_nonneg L hp0 hp1 k) (Finset.mem_univ ℓ)
    _ = 1 := sum_muDist_eq_one L p

/-- On `p ∈ (0, 1)`, every restriction `ρ` has strictly positive weight `0 < restrWeight p ρ`. -/
theorem restrWeight_pos {n : Nat} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : Restriction n) :
    0 < restrWeight p ρ := by
  unfold restrWeight
  apply Finset.prod_pos
  intro i _
  cases ρ i with
  | none => simp [coordWeight, hp0]
  | some b => cases b <;> simp [coordWeight]; all_goals linarith

/-- **`[R21-E1]` Positive-Support Vanishing:** For `p ∈ (0, 1)`, if `muDist L p ℓ = 0`, then
`ℓ` is NEVER useful under any restriction `ρ` (so `P_{ρ ~ R_p}[ℓ ∈ U(ρ)] = 0`). -/
theorem muDist_eq_zero_imp_restrProb_useful_eq_zero {n : Nat} {Out : Type}
    (L : DecisionList n Out) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ℓ : Fin L.size}
    (hμ0 : muDist L p ℓ = 0) :
    restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) = 0 := by
  classical
  have hnone : ∀ ρ : Restriction n, ¬ (ℓ ∈ usefulIndices L ρ) := by
    intro ρ hℓ
    let σ := augmentRestr ρ (L.entries[ℓ]).clause
    have hmax := maxUseful_augmentRestr_eq hℓ
    have hclass : muClass L σ = ℓ := by
      dsimp only [muClass]
      split_ifs with hfix
      · exact hmax.1
      · have hcongr : (L.entries[maxUseful L σ]).clause = (L.entries[ℓ]).clause := by
          congr 1; exact congrArg (L.entries[·]) hmax.1
        rw [hcongr] at hfix
        exact absurd hmax.2 hfix
    have hwt : 0 < restrWeight p σ := restrWeight_pos hp0 hp1 σ
    have hle : restrWeight p σ ≤ muDist L p ℓ := by
      unfold muDist restrProb
      have hsub : (if muClass L σ = ℓ then restrWeight p σ else 0) ≤
          ∑ τ : Restriction n, (if muClass L τ = ℓ then restrWeight p τ else 0) :=
        Finset.single_le_sum
          (f := fun τ : Restriction n => if muClass L τ = ℓ then restrWeight p τ else 0)
          (fun τ _ => by
            split_ifs
            · exact restrWeight_nonneg hp0.le hp1.le τ
            · exact le_rfl)
          (Finset.mem_univ σ)
      simpa [hclass] using hsub
    linarith
  unfold restrProb
  apply Finset.sum_eq_zero; intro ρ _
  simp [hnone ρ]

/-- **Explicit `[R21-E1]` Shadowed-Clause Witness (`μ_1 = 0`):**
On `n = 2` with `C₀ = x₀`, `C₁ = x₀ ∧ x₁`, `C₂ = ⊤`, clause `1` is shadowed by `C₀`,
so `muDist L p ⟨1, _⟩ = 0` for every `p : ℝ`. -/
theorem r21_e1_shadowed_clause_mu_zero (p : ℝ) :
    let C₀ : Clause 2 := fun i => if i = 0 then some true else none
    let C₁ : Clause 2 := fun i => if i = 0 then some true else some true
    let L : DecisionList 2 Nat :=
      { entries := [⟨C₀, 0⟩, ⟨C₁, 1⟩, ⟨Clause.top, 2⟩]
        tautology := fun x => ⟨⟨Clause.top, 2⟩, by simp, Clause.eval_top x⟩ }
    muDist L p ⟨1, by decide⟩ = 0 := by
  classical
  dsimp only
  let C₀ : Clause 2 := fun i => if i = 0 then some true else none
  let C₁ : Clause 2 := fun i => if i = 0 then some true else some true
  let L : DecisionList 2 Nat :=
    { entries := [⟨C₀, 0⟩, ⟨C₁, 1⟩, ⟨Clause.top, 2⟩]
      tautology := fun x => ⟨⟨Clause.top, 2⟩, by simp, Clause.eval_top x⟩ }
  have hnot1 : ∀ ρ : Restriction 2, ¬ ((⟨1, by decide⟩ : Fin L.size) ∈ usefulIndices L ρ) := by
    intro ρ h1
    rw [mem_usefulIndices] at h1
    obtain ⟨y, hy⟩ := h1
    have hspec := L.firstSatIdx_spec (fillRestr ρ y)
    have hs1 : C₁.eval (fillRestr ρ y) = true := by
      have hs := hspec.1
      rw [hy] at hs
      exact hs
    have hs0 : C₀.eval (fillRestr ρ y) = true := by
      rw [Clause.eval_eq_true_iff] at hs1 ⊢
      intro i b hC0
      have hi0 : i = 0 := by
        by_contra hne
        simp [C₀, hne] at hC0
      subst hi0
      simp only [C₀, ↓reduceIte, Option.some.injEq] at hC0
      subst hC0
      exact hs1 0 true rfl
    have hprev := hspec.2.2 ⟨0, by decide⟩ (by rw [hy]; decide)
    have h0' : C₀.eval (fillRestr ρ y) = false := hprev
    rw [hs0] at h0'; cases h0'
  unfold muDist restrProb
  apply Finset.sum_eq_zero; intro σ _
  split_ifs with hc
  · have hmem := (muClass_eq_iff_of_not_last L σ (by decide)).mp hc
    exfalso
    exact hnot1 σ (hmem.1 ▸ (maxUseful_spec L σ).1)
  · rfl

/-- **Repaired Eq. (2) (`[R21-E3]` non-last guard):**
For every `p ∈ [0, 1]` and every non-last index `ℓ.val + 1 < L.size`,
`muDist L p ℓ ≤ ((1 - p) / 2)^{|C_ℓ|}`. -/
theorem muDist_le_of_not_last {n : Nat} {Out : Type} (L : DecisionList n Out) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ℓ : Fin L.size} (hℓ : ℓ.val + 1 < L.size) :
    muDist L p ℓ ≤ ((1 - p) / 2) ^ (L.entries[ℓ]).clause.width := by
  classical
  rw [← restrProb_clause_fixedTrue (L.entries[ℓ]).clause p]
  unfold muDist restrProb
  apply Finset.sum_le_sum
  intro σ _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ((muClass_eq_iff_of_not_last L σ hℓ).mp h1).2 h2
  · exact restrWeight_nonneg hp0 hp1 σ
  · exact le_rfl

/-- **Explicit `[R21-E3]` Last-Clause Counterexample (`ODL`):**
On `n = 1` with orthogonal `L = ((x₀, false), (¬x₀, true))` at `p = 1/2`, the last index `1`
has `|C_1| = 1`, `((1 - 1/2)/2)^1 = 1/4`, yet `muDist L (1/2) 1 = 3/4 > 1/4`. -/
theorem r21_e3_last_clause_counterexample :
    let C₀ : Clause 1 := fun _ => some true
    let C₁ : Clause 1 := fun _ => some false
    let L : DecisionList 1 Bool :=
      { entries := [⟨C₀, false⟩, ⟨C₁, true⟩]
        tautology := fun x => by
          cases hx : x 0
          · refine ⟨⟨C₁, true⟩, by simp, ?_⟩
            rw [Clause.eval_eq_true_iff]; intro i b hb
            simp only [C₁, Option.some.injEq] at hb; rw [← hb, Subsingleton.elim i 0, hx]
          · refine ⟨⟨C₀, false⟩, by simp, ?_⟩
            rw [Clause.eval_eq_true_iff]; intro i b hb
            simp only [C₀, Option.some.injEq] at hb; rw [← hb, Subsingleton.elim i 0, hx] }
    L.IsOrthogonal ∧
      ((1 - (1 / 2 : ℝ)) / 2) ^ (L.entries[(⟨1, by decide⟩ : Fin L.size)]).clause.width = 1 / 4 ∧
      muDist L (1 / 2) ⟨1, by decide⟩ = 3 / 4 := by
  dsimp only
  let C₀ : Clause 1 := fun _ => some true
  let C₁ : Clause 1 := fun _ => some false
  let L : DecisionList 1 Bool :=
    { entries := [⟨C₀, false⟩, ⟨C₁, true⟩]
      tautology := fun x => by
        cases hx : x 0
        · refine ⟨⟨C₁, true⟩, by simp, ?_⟩
          rw [Clause.eval_eq_true_iff]; intro i b hb
          simp only [C₁, Option.some.injEq] at hb; rw [← hb, Subsingleton.elim i 0, hx]
        · refine ⟨⟨C₀, false⟩, by simp, ?_⟩
          rw [Clause.eval_eq_true_iff]; intro i b hb
          simp only [C₀, Option.some.injEq] at hb; rw [← hb, Subsingleton.elim i 0, hx] }
  have hO : L.IsOrthogonal := by
    intro x i j hi hj
    rw [Clause.eval_eq_true_iff] at hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hxt : x 0 = true := hi 0 true rfl
      have hxf : x 0 = false := hj 0 false rfl
      rw [hxt] at hxf; cases hxf
    · exfalso
      have hxf : x 0 = false := hi 0 false rfl
      have hxt : x 0 = true := hj 0 true rfl
      rw [hxf] at hxt; cases hxt
    · rfl
  have hw1 : (L.entries[(⟨1, by decide⟩ : Fin L.size)]).clause.width = 1 := by
    change C₁.width = 1
    unfold Clause.width Clause.vars C₁
    simp
  have hpow : ((1 - (1 / 2 : ℝ)) / 2) ^ (L.entries[(⟨1, by decide⟩ : Fin L.size)]).clause.width =
      1 / 4 := by
    rw [hw1]; norm_num
  have h0_eq : muDist L (1 / 2) ⟨0, by decide⟩ = 1 / 4 := by
    classical
    let ρt : Restriction 1 := fun _ => some true
    have honly : ∀ σ : Restriction 1,
        muClass L σ = ⟨0, by decide⟩ ↔ σ = ρt := by
      intro σ
      rw [muClass_eq_iff_of_not_last L σ (by decide)]
      constructor
      · rintro ⟨_, hfix⟩
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        rw [hi]
        exact hfix 0 true rfl
      · intro hσ
        subst hσ
        refine ⟨?_, fun i b hb => by
          change C₀ i = some b at hb
          simp only [C₀, Option.some.injEq] at hb; rw [← hb]⟩
        apply le_antisymm
        · exact (Fin.mk_le_mk.mpr (by
            by_contra hgt
            have hgt' : 0 < (maxUseful L ρt).val := Nat.lt_of_not_le hgt
            have hsz2 : L.size = 2 := rfl
            have hlt : (maxUseful L ρt).val < 2 := hsz2 ▸ (maxUseful L ρt).isLt
            have hne : maxUseful L ρt = ⟨1, by decide⟩ := Fin.ext (by
              change (maxUseful L ρt).val = 1; omega)
            have hm := (maxUseful_spec L ρt).1
            rw [hne, mem_usefulIndices] at hm
            obtain ⟨y, hy⟩ := hm
            have hp := (L.firstSatIdx_spec (fillRestr ρt y)).2.2 ⟨0, by decide⟩ (by rw [hy]; decide)
            have hc0 : (L.entries[(⟨0, by decide⟩ : Fin L.size)]).clause.eval (fillRestr ρt y) = true := by
              rw [Clause.eval_eq_true_iff]; intro i b hb
              change C₀ i = some b at hb
              simp only [C₀, Option.some.injEq] at hb
              rw [← hb]; simp [fillRestr, ρt]
            rw [hc0] at hp; cases hp))
        · have hm0 : (⟨0, by decide⟩ : Fin L.size) ∈ usefulIndices L ρt := by
            rw [mem_usefulIndices]
            refine ⟨fun _ => true, ?_⟩
            rw [DecisionList.firstSatIdx_eq_iff]
            exact ⟨by
              rw [Clause.eval_eq_true_iff]; intro i b hb
              change C₀ i = some b at hb
              simp only [C₀, Option.some.injEq] at hb
              rw [← hb]; simp [fillRestr, ρt],
              fun j hj => by have : j.val < 0 := hj; omega⟩
          exact (maxUseful_spec L ρt).2 ⟨0, by decide⟩ hm0
    unfold muDist restrProb
    have hsum : ∑ σ : Restriction 1, (if muClass L σ = ⟨0, by decide⟩ then restrWeight (1 / 2) σ else 0) =
        restrWeight (1 / 2) ρt := by
      trans ∑ σ : Restriction 1, (if σ = ρt then restrWeight (1 / 2) σ else 0)
      · apply Finset.sum_congr rfl; intro σ _; simp [honly σ]
      · simp
    rw [hsum]
    unfold restrWeight
    simp [ρt, coordWeight]
    norm_num
  have hsum1 : muDist L (1 / 2) ⟨0, by decide⟩ + muDist L (1 / 2) ⟨1, by decide⟩ = 1 := by
    have hs : ∑ k : Fin L.size, muDist L (1 / 2) k = 1 := sum_muDist_eq_one L (1 / 2)
    have huniv2 : (Finset.univ : Finset (Fin L.size)) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    rw [huniv2, Finset.sum_pair (by decide)] at hs
    exact hs
  have h1_eq : muDist L (1 / 2) ⟨1, by decide⟩ = 3 / 4 := by linarith
  exact ⟨hO, hpow, h1_eq⟩

/-! ## Section 3: Pointwise Shrinkage Bound Eq. `(5)` and Theorem 3 (`DL`, `ODL`, `wODL`, DNF) -/

private theorem sum_powerset_rpow {α : Type*} [DecidableEq α] (A : Finset α) (r : ℝ) :
    ∑ S ∈ A.powerset, r ^ S.card = (1 + r) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.powerset_insert, Finset.sum_union, ih, Finset.card_insert_of_notMem has, pow_succ]
      · have h2 : ∑ S ∈ Finset.image (insert a) s.powerset, r ^ S.card =
            r * (1 + r) ^ s.card := by
          rw [Finset.sum_image]
          · calc ∑ S ∈ s.powerset, r ^ (insert a S).card
                = ∑ S ∈ s.powerset, r * r ^ S.card := by
                    apply Finset.sum_congr rfl; intro S hS
                    have haS : a ∉ S := fun ha => has (Finset.mem_powerset.mp hS ha)
                    rw [Finset.card_insert_of_notMem haS, pow_succ']
              _ = r * ∑ S ∈ s.powerset, r ^ S.card := by rw [← Finset.mul_sum]
              _ = r * (1 + r) ^ s.card := by rw [ih]
          · intro S₁ h₁ S₂ h₂ heq
            have h1' : a ∉ S₁ := fun ha => has (Finset.mem_powerset.mp h₁ ha)
            have h2' : a ∉ S₂ := fun ha => has (Finset.mem_powerset.mp h₂ ha)
            have := congrArg (fun T => Finset.erase T a) heq
            simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
        rw [h2]; ring
      · rw [Finset.disjoint_left]
        intro T hT hTim
        rw [Finset.mem_image] at hTim
        obtain ⟨S, _, rfl⟩ := hTim
        exact has (Finset.mem_powerset.mp hT (Finset.mem_insert_self a S))

/-- **Eq. (5) for Non-Last Clauses (`ℓ.val + 1 < L.size`):**
For `p ∈ (0, 1)` and `ℓ.val + 1 < L.size`,
`P_{ρ ~ R_p}[ℓ ∈ U(ρ)] ≤ μ_ℓ · ((1 + p)/(1 - p))^{|C_ℓ|}`. -/
theorem restrProb_mem_useful_le_of_not_last {n : Nat} {Out : Type} (L : DecisionList n Out)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ℓ : Fin L.size} (hℓ : ℓ.val + 1 < L.size) :
    restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) ≤
      muDist L p ℓ * ((1 + p) / (1 - p)) ^ (L.entries[ℓ]).clause.width := by
  classical
  let C := (L.entries[ℓ]).clause
  let U_ℓ : Finset (Restriction n) := Finset.univ.filter (fun ρ => ℓ ∈ usefulIndices L ρ)
  let M_ℓ : Finset (Restriction n) := Finset.univ.filter (fun σ => muClass L σ = ℓ)
  let Φ : Restriction n → Restriction n × Finset (Fin n) := fun ρ => augTrace L ρ ℓ
  let r : ℝ := 2 * p / (1 - p)
  let g : Restriction n × Finset (Fin n) → ℝ := fun z => restrWeight p z.1 * r ^ z.2.card
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hr_nonneg : 0 ≤ r := div_nonneg (by linarith) h1p.le
  have hg_nonneg : ∀ z : Restriction n × Finset (Fin n), 0 ≤ g z := fun z =>
    mul_nonneg (restrWeight_nonneg hp0.le hp1.le z.1) (pow_nonneg hr_nonneg _)
  have hprob_eq : restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) = ∑ ρ ∈ U_ℓ, g (Φ ρ) := by
    unfold restrProb
    rw [← Finset.sum_filter (p := fun ρ => ℓ ∈ usefulIndices L ρ) (f := fun ρ => restrWeight p ρ)]
    apply Finset.sum_congr rfl; intro ρ hρ
    have hmem : ℓ ∈ usefulIndices L ρ := (Finset.mem_filter.mp hρ).2
    have hcons : C.consistent ρ := consistent_of_mem_usefulIndices hmem
    exact (restrWeight_augmentRestr_div hp1 ρ C hcons).trans (mul_comm _ _)
  have hinj : Set.InjOn Φ (U_ℓ : Set (Restriction n)) := by
    intro ρ₁ h₁ ρ₂ h₂ heq
    have h1' : ℓ ∈ usefulIndices L ρ₁ := (Finset.mem_filter.mp h₁).2
    have h2' : ℓ ∈ usefulIndices L ρ₂ := (Finset.mem_filter.mp h₂).2
    exact augTrace_injective h1' h2' heq
  have hsub : U_ℓ.image Φ ⊆ M_ℓ ×ˢ C.vars.powerset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨ρ, hρ, rfl⟩ := hz
    have hmem : ℓ ∈ usefulIndices L ρ := (Finset.mem_filter.mp hρ).2
    have hmax := maxUseful_augmentRestr_eq hmem
    have hclass : muClass L (augmentRestr ρ C) = ℓ := by
      rw [muClass_eq_iff_of_not_last L _ hℓ]
      exact hmax
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclass⟩, ?_⟩
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  have hsum_prod : ∑ z ∈ M_ℓ ×ˢ C.vars.powerset, g z =
      muDist L p ℓ * ((1 + p) / (1 - p)) ^ C.width := by
    rw [Finset.sum_product]
    have hpow_sum : (∑ S ∈ C.vars.powerset, r ^ S.card) = ((1 + p) / (1 - p)) ^ C.width := by
      rw [sum_powerset_rpow]
      have h1r : 1 + r = (1 + p) / (1 - p) := by
        dsimp only [r]; field_simp [h1p.ne']; ring
      rw [h1r]; rfl
    have hmu : (∑ σ ∈ M_ℓ, restrWeight p σ) = muDist L p ℓ := by
      unfold muDist restrProb
      rw [Finset.sum_filter]
    calc ∑ σ ∈ M_ℓ, ∑ S ∈ C.vars.powerset, restrWeight p σ * r ^ S.card
        = ∑ σ ∈ M_ℓ, restrWeight p σ * (∑ S ∈ C.vars.powerset, r ^ S.card) := by
            apply Finset.sum_congr rfl; intro σ _; rw [← Finset.mul_sum]
      _ = (∑ σ ∈ M_ℓ, restrWeight p σ) * (∑ S ∈ C.vars.powerset, r ^ S.card) := by
            rw [← Finset.sum_mul]
      _ = muDist L p ℓ * ((1 + p) / (1 - p)) ^ C.width := by rw [hmu, hpow_sum]
  calc restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ)
      = ∑ ρ ∈ U_ℓ, g (Φ ρ) := hprob_eq
    _ = ∑ z ∈ U_ℓ.image Φ, g z := (Finset.sum_image hinj).symm
    _ ≤ ∑ z ∈ M_ℓ ×ˢ C.vars.powerset, g z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hg_nonneg z)
    _ = muDist L p ℓ * ((1 + p) / (1 - p)) ^ C.width := hsum_prod

/-- **Repaired Eq. (5) at the Last Clause (`[R21-E3]`):**
For `p ∈ (0, 1)` and `ℓ = last` (`ℓ.val + 1 = L.size`),
`P_{ρ ~ R_p}[ℓ ∈ U(ρ)] ≤ μ_ℓ`. -/
theorem restrProb_mem_useful_le_of_last {n : Nat} {Out : Type} (L : DecisionList n Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ℓ : Fin L.size} (hℓ : ℓ.val + 1 = L.size) :
    restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) ≤ muDist L p ℓ := by
  classical
  unfold muDist restrProb
  apply Finset.sum_le_sum
  intro ρ _
  by_cases hmem : ℓ ∈ usefulIndices L ρ
  · have hmax_le : (maxUseful L ρ).val ≤ ℓ.val := by omega
    have hle_max : ℓ.val ≤ (maxUseful L ρ).val := (maxUseful_spec L ρ).2 ℓ hmem
    have hmax_eq : maxUseful L ρ = ℓ := Fin.ext (le_antisymm hmax_le hle_max)
    have hclass : muClass L ρ = ℓ := by
      have hm := muClass_eq_last_of_maxUseful L ρ (by omega)
      have hlast : (⟨L.size - 1, Nat.sub_lt L.one_le_size (by decide)⟩ : Fin L.size) = ℓ :=
        Fin.ext (by change L.size - 1 = ℓ.val; omega)
      rwa [hlast] at hm
    simp [hmem, hclass]
  · simp [hmem]
    split_ifs
    · exact restrWeight_nonneg hp0 hp1 ρ
    · exact le_rfl

/-- Master Useful-Indices Shrinkage Lemma (`𝔼[|U(R_p)|] ≤ |L|^{γ(p)}` for every decision list
`L` and every `p ∈ [0, 1]`). Handles `p = 0`, `p = 1`, shadowed clauses `μ_ℓ = 0`, and last
clauses `[R21-E3]` uniformly with zero division-by-zero traps. -/
theorem expected_usefulIndices_le {n : Nat} {Out : Type} (L : DecisionList n Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ)) ≤
      (L.size : ℝ) ^ rossmanGamma p := by
  classical
  have h1_le : 1 ≤ (L.size : ℝ) := by exact_mod_cast L.one_le_size
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [rossmanGamma_zero, Real.rpow_zero]
    have h0 : ∀ ρ : Restriction n,
        restrWeight 0 ρ * ((usefulIndices L ρ).card : ℝ) ≤ restrWeight 0 ρ * 1 := by
      intro ρ
      by_cases hwt : restrWeight 0 ρ = 0
      · simp [hwt]
      · have hnone : ∀ i : Fin n, ρ i ≠ none := by
          intro i hi
          apply hwt
          unfold restrWeight
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hi, coordWeight]
        have hconst : ∀ y₁ y₂ : Fin n → Bool, fillRestr ρ y₁ = fillRestr ρ y₂ := by
          intro y₁ y₂; funext i
          cases hρi : ρ i with
          | none => exact absurd hρi (hnone i)
          | some b => simp [fillRestr, hρi]
        have hcard : (usefulIndices L ρ).card = 1 := by
          have heq : usefulIndices L ρ = {L.firstSatIdx (fillRestr ρ (fun _ => false))} := by
            ext ℓ; rw [mem_usefulIndices]
            constructor
            · rintro ⟨y, rfl⟩; simp [hconst y (fun _ => false)]
            · intro h; rw [Finset.mem_singleton] at h; subst h; exact ⟨_, rfl⟩
          rw [heq, Finset.card_singleton]
        rw [hcard]; simp
    calc restrExpect 0 (fun ρ => ((usefulIndices L ρ).card : ℝ))
        ≤ restrExpect 0 (fun _ => 1) := Finset.sum_le_sum fun ρ _ => h0 ρ
      _ = 1 := restrExpect_const 0 1
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [rossmanGamma_one, Real.rpow_one]
      have hle : ∀ ρ : Restriction n, ((usefulIndices L ρ).card : ℝ) ≤ (L.size : ℝ) := by
        intro ρ
        exact_mod_cast (Finset.card_le_univ (usefulIndices L ρ)).trans_eq (Fintype.card_fin L.size)
      exact (restrExpect_mono zero_le_one hp1 hle).trans (by rw [restrExpect_const])
    · set γ := rossmanGamma p
      have hγ0 : 0 ≤ γ := rossmanGamma_nonneg p
      have hγ1 : γ ≤ 1 := rossmanGamma_le_one p
      have hsum_useful :
          restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ)) =
            ∑ ℓ : Fin L.size, restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) := by
        unfold restrExpect restrProb
        have hcard_eq : ∀ ρ : Restriction n,
            ((usefulIndices L ρ).card : ℝ) =
              ∑ ℓ : Fin L.size, (if ℓ ∈ usefulIndices L ρ then (1 : ℝ) else 0) := by
          intro ρ; simp
        simp_rw [hcard_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ℓ _
        apply Finset.sum_congr rfl; intro ρ _
        split_ifs <;> simp
      let S_pos : Finset (Fin L.size) := Finset.univ.filter (fun ℓ => 0 < muDist L p ℓ)
      have hμ_zero_sum : ∀ ℓ ∈ Finset.univ, ℓ ∉ S_pos →
          restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) = 0 := by
        intro ℓ _ hnot
        have hle0 : muDist L p ℓ ≤ 0 := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
        have h0 : muDist L p ℓ = 0 := le_antisymm hle0 (muDist_nonneg L hp0 hp1 ℓ)
        exact muDist_eq_zero_imp_restrProb_useful_eq_zero L hp0' hp1' h0
      have hsum_pos_prob :
          ∑ ℓ : Fin L.size, restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) =
            ∑ ℓ ∈ S_pos, restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) := by
        rw [← Finset.sum_subset (Finset.filter_subset _ _) hμ_zero_sum]
      have hpt : ∀ ℓ ∈ S_pos,
          restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) ≤
            muDist L p ℓ * (1 / muDist L p ℓ) ^ γ := by
        intro ℓ hℓ_mem
        have hμ_pos : 0 < muDist L p ℓ := (Finset.mem_filter.mp hℓ_mem).2
        have hμ_le1 : muDist L p ℓ ≤ 1 := muDist_le_one L hp0 hp1 ℓ
        by_cases hlast : ℓ.val + 1 < L.size
        · have h5 := restrProb_mem_useful_le_of_not_last L hp0' hp1' hlast
          have h2 := muDist_le_of_not_last L hp0 hp1 hlast
          have h1p : 0 < 1 - p := sub_pos.mpr hp1'
          have hbase_pos : 0 < 2 / (1 - p) := div_pos (by norm_num) h1p
          have hpow_le : (2 / (1 - p)) ^ (L.entries[ℓ]).clause.width ≤ 1 / muDist L p ℓ := by
            have hinv_eq : ((1 - p) / 2) ^ (L.entries[ℓ]).clause.width =
                1 / (2 / (1 - p)) ^ (L.entries[ℓ]).clause.width := by
              rw [one_div, ← inv_pow]; congr 1; field_simp [h1p.ne']
            rw [hinv_eq] at h2
            have hpow_pos : 0 < (2 / (1 - p)) ^ (L.entries[ℓ]).clause.width :=
              pow_pos hbase_pos _
            have := one_div_le_one_div_of_le hμ_pos h2
            simpa only [one_div, inv_inv] using this
          have hrpow : ((1 + p) / (1 - p)) ^ (L.entries[ℓ]).clause.width ≤
              (1 / muDist L p ℓ) ^ γ := by
            calc ((1 + p) / (1 - p)) ^ (L.entries[ℓ]).clause.width
                = ((2 / (1 - p)) ^ γ) ^ (L.entries[ℓ]).clause.width := by
                    rw [two_div_one_sub_rpow_rossmanGamma hp0' hp1']
              _ = ((2 / (1 - p)) ^ (L.entries[ℓ]).clause.width) ^ γ := by
                    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
                      ← Real.rpow_mul hbase_pos.le, mul_comm, Real.rpow_mul hbase_pos.le]
              _ ≤ (1 / muDist L p ℓ) ^ γ :=
                    Real.rpow_le_rpow (pow_nonneg hbase_pos.le _) hpow_le hγ0
          exact h5.trans (mul_le_mul_of_nonneg_left hrpow hμ_pos.le)
        · have hlast_eq : ℓ.val + 1 = L.size := by have := ℓ.isLt; omega
          have h5 := restrProb_mem_useful_le_of_last L hp0 hp1 hlast_eq
          have hge1 : 1 ≤ (1 / muDist L p ℓ) ^ γ := by
            have hdiv1 : 1 ≤ 1 / muDist L p ℓ := (one_le_div hμ_pos).mpr hμ_le1
            exact Real.one_le_rpow hdiv1 hγ0
          calc restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ)
              ≤ muDist L p ℓ := h5
            _ = muDist L p ℓ * 1 := (mul_one _).symm
            _ ≤ muDist L p ℓ * (1 / muDist L p ℓ) ^ γ :=
                mul_le_mul_of_nonneg_left hge1 hμ_pos.le
      have hμ_pos_sum : ∑ ℓ ∈ S_pos, muDist L p ℓ = 1 := by
        rw [← sum_muDist_eq_one L p]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro ℓ _ hnot
        have hle0 : muDist L p ℓ ≤ 0 := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
        exact le_antisymm hle0 (muDist_nonneg L hp0 hp1 ℓ)
      have hjensen := weighted_sum_rpow_le S_pos (muDist L p) (fun ℓ => 1 / muDist L p ℓ)
        (fun ℓ h => (Finset.mem_filter.mp h).2.le) hμ_pos_sum
        (fun ℓ h => div_nonneg zero_le_one (Finset.mem_filter.mp h).2.le) hγ0 hγ1
      have hX_sum : ∑ ℓ ∈ S_pos, muDist L p ℓ * (1 / muDist L p ℓ) = (S_pos.card : ℝ) := by
        calc ∑ ℓ ∈ S_pos, muDist L p ℓ * (1 / muDist L p ℓ)
            = ∑ _ℓ ∈ S_pos, (1 : ℝ) := by
                apply Finset.sum_congr rfl; intro ℓ hℓ_mem
                have hpos : muDist L p ℓ ≠ 0 := (Finset.mem_filter.mp hℓ_mem).2.ne'
                field_simp [hpos]
          _ = (S_pos.card : ℝ) := by simp
      have hcard_le : (S_pos.card : ℝ) ≤ (L.size : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S_pos).trans_eq (Fintype.card_fin L.size)
      calc restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ))
          = ∑ ℓ ∈ S_pos, restrProb p (fun ρ => ℓ ∈ usefulIndices L ρ) := by
              rw [hsum_useful, hsum_pos_prob]
        _ ≤ ∑ ℓ ∈ S_pos, muDist L p ℓ * (1 / muDist L p ℓ) ^ γ := Finset.sum_le_sum hpt
        _ ≤ (∑ ℓ ∈ S_pos, muDist L p ℓ * (1 / muDist L p ℓ)) ^ γ := hjensen
        _ = (S_pos.card : ℝ) ^ γ := by rw [hX_sum]
        _ ≤ (L.size : ℝ) ^ γ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le hγ0

/-- **Theorem 3 (Decision-List Shrinkage, Rossman 2021):**
For every `p ∈ [0, 1]`, any dimension `n`, any codomain `Out`, and any `f : (Fin n → Bool) → Out`,
`𝔼_{ρ ~ R_p}[DL(f ↾ ρ)] ≤ DL(f)^{γ(p)}`. -/
theorem rossman21_theorem3_dl {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
      (dlSize f : ℝ) ^ rossmanGamma p := by
  obtain ⟨L, hL, hsz⟩ := exists_minimal_dl f
  have hmono : restrExpect p (fun ρ => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
      restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ)) :=
    restrExpect_mono hp0 hp1 fun ρ => by exact_mod_cast dlSize_restrict_le_usefulIndices hL ρ
  exact hmono.trans ((expected_usefulIndices_le L hp0 hp1).trans (by rw [hsz]))

/-- **Corollary 14 (`ODL`, Rossman 2021):**
For every `p ∈ [0, 1]` and `f : (Fin n → Bool) → Out`, `𝔼[ODL(f ↾ R_p)] ≤ ODL(f)^{γ(p)}`. -/
theorem rossman21_corollary14_odl {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (odlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
      (odlSize f : ℝ) ^ rossmanGamma p := by
  obtain ⟨L, hO, hL, hsz⟩ := exists_minimal_odl f
  have hmono : restrExpect p (fun ρ => (odlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
      restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ)) :=
    restrExpect_mono hp0 hp1 fun ρ => by exact_mod_cast odlSize_restrict_le_usefulIndices hO hL ρ
  exact hmono.trans ((expected_usefulIndices_le L hp0 hp1).trans (by rw [hsz]))

/-- **Corollary 14 (`wODL`, Rossman 2021):**
For every `p ∈ [0, 1]` and `f : (Fin n → Bool) → Out`, `𝔼[wODL(f ↾ R_p)] ≤ wODL(f)^{γ(p)}`. -/
theorem rossman21_corollary14_wodl {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (wodlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
      (wodlSize f : ℝ) ^ rossmanGamma p := by
  obtain ⟨L, hW, hL, hsz⟩ := exists_minimal_wodl f
  have hmono : restrExpect p (fun ρ => (wodlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
      restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ)) :=
    restrExpect_mono hp0 hp1 fun ρ => by exact_mod_cast wodlSize_restrict_le_usefulIndices hW hL ρ
  exact hmono.trans ((expected_usefulIndices_le L hp0 hp1).trans (by rw [hsz]))

private theorem restrictDL_dnf_bound {n : Nat} (F : R21DNF n) (f : (Fin n → Bool) → Bool)
    (hF : ∀ x, F.eval x = f x) (ρ : Restriction n) :
    let L := dnfToDL F true
    (dnfSize (fun y => f (fillRestr ρ y)) ≤ (usefulIndices L ρ).card) ∧
      ((∃ y, f (fillRestr ρ y) = false) →
        dnfSize (fun y => f (fillRestr ρ y)) + 1 ≤ (usefulIndices L ρ).card) := by
  intro L
  let kept := (List.finRange L.size).filter (fun ℓ => decide (ℓ ∈ usefulIndices L ρ))
  have hlen : L.size = F.length + 1 := by simp [DecisionList.size, L, dnfToDL]
  let lastIdx : Fin L.size := ⟨F.length, by rw [hlen]; omega⟩
  have hget_L : ∀ i : Fin L.size, i.val < F.length → (L.entries[i]).out = true := by
    intro i hi
    have hi' : i.val < (F.map (fun C => DLClause.mk C true)).length := by simpa using hi
    have heq : L.entries[i] =
        (F.map (fun C => DLClause.mk C true) ++ [DLClause.mk Clause.top false])[i.val]'(by
          simp; omega) := rfl
    rw [heq, List.getElem_append_left hi', List.getElem_map]
  have hmem_last_or : lastIdx ∈ usefulIndices L ρ →
      dnfSize (fun y => f (fillRestr ρ y)) + 1 ≤ (usefulIndices L ρ).card := by
    intro hlast
    have hkept_last : lastIdx ∈ kept := List.mem_filter.mpr ⟨List.mem_finRange lastIdx, decide_eq_true hlast⟩
    let L' := restrictDL L ρ
    have hszL' : L'.size = (usefulIndices L ρ).card := restrictDL_size L ρ
    have h1_le : 1 ≤ L'.size := L'.one_le_size
    have hlast_out : (L.entries[lastIdx]).out = false := by
      change ((F.map (fun C => DLClause.mk C true) ++ [DLClause.mk Clause.top false])[F.length]'(by
        simp)).out = false
      rw [List.getElem_append_right (by simp)]
      simp
    have hkept_len : kept.length = (usefulIndices L ρ).card := by
      rw [← hszL']
      change kept.length = L'.entries.length
      simp [L', restrictDL, kept]
    have hlast_pos : kept[kept.length - 1]'(by omega) = lastIdx := by
      have hsorted : kept.Pairwise (· < ·) :=
        (List.pairwise_iff_getElem.mpr fun _ _ _ _ hab => by simpa using hab).filter _
      have hge : lastIdx ≤ kept[kept.length - 1]'(by omega) := by
        obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hkept_last
        rw [← hk_eq]
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hk_lt) with heq | hlt
        · have hke : kept[k] = kept[kept.length - 1]'(by omega) := by congr 1
          rw [hke]
        · exact (List.pairwise_iff_getElem.mp hsorted k (kept.length - 1) hk_lt (by omega) hlt).le
      have hle : (kept[kept.length - 1]'(by omega)).val ≤ lastIdx.val := by
        have hlt := (kept[kept.length - 1]'(by omega)).isLt
        have hlt' : (kept[kept.length - 1]'(by omega)).val < F.length + 1 := hlt.trans_eq hlen
        change (kept[kept.length - 1]'(by omega)).val ≤ F.length
        omega
      exact Fin.ext (le_antisymm hle hge)
    let fMap : Fin L.size → DLClause n Bool := fun ℓ =>
      DLClause.mk ((L.entries[ℓ]).clause.restrict ρ) (L.entries[ℓ]).out
    have hL'_eq : L'.entries = kept.map fMap := rfl
    have hL'_sz : L'.entries.length = kept.length := by rw [hL'_eq, List.length_map]
    have hget_L' : ∀ j : Fin L'.size,
        L'.entries[j] = fMap (kept[j.val]'(j.isLt.trans_eq hL'_sz)) := by
      intro j
      have hj' : j.val < kept.length := j.isLt.trans_eq hL'_sz
      change (kept.map fMap)[j.val]'(by rw [List.length_map]; exact hj') = fMap kept[j.val]
      exact List.getElem_map fMap
    let prefixList := kept.dropLast
    let G : R21DNF n := prefixList.map (fun ℓ => (L.entries[ℓ]).clause.restrict ρ)
    have hpre_len : prefixList.length = kept.length - 1 := List.length_dropLast
    have hG_len : G.length = (usefulIndices L ρ).card - 1 := by
      simp [G, prefixList, List.length_dropLast, hkept_len]
    have hG_eval : ∀ y : Fin n → Bool, G.eval y = f (fillRestr ρ y) := by
      intro y
      have hev : L'.eval y = f (fillRestr ρ y) := by
        rw [restrictDL_eval, dnfToDL_eval, hF (fillRestr ρ y)]
        cases f (fillRestr ρ y) <;> rfl
      rw [← hev]
      have hspec := L'.firstSatIdx_spec y
      let idx := L'.firstSatIdx y
      have hidx_lt : idx.val < kept.length := idx.isLt.trans_eq hL'_sz
      have h_all_prefix_true : ∀ k : Fin prefixList.length,
          (L.entries[prefixList[k.val]]).out = true := by
        intro k
        have hk_lt_drop : k.val < kept.length - 1 := hpre_len ▸ k.isLt
        have hk_lt : k.val < kept.length := by omega
        have hsorted : kept.Pairwise (· < ·) :=
          (List.pairwise_iff_getElem.mpr fun _ _ _ _ hab => by simpa using hab).filter _
        have hlt_last := List.pairwise_iff_getElem.mp hsorted k.val (kept.length - 1) hk_lt (by omega) hk_lt_drop
        rw [hlast_pos] at hlt_last
        have hget_pre : prefixList[k.val] = kept[k.val] := List.getElem_dropLast (i := k.val) k.isLt
        rw [hget_pre]
        exact hget_L (kept[k.val]) hlt_last
      have h_eval_eq_out : L'.eval y = (L.entries[kept[idx.val]]).out := by
        have hspec2 := hspec.2.1
        change (L'.entries[idx]).out = L'.eval y at hspec2
        rw [hget_L' idx] at hspec2
        exact hspec2.symm
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hGtrue
        simp only [G, R21DNF.eval, List.any_eq_true, List.mem_map] at hGtrue
        obtain ⟨C', ⟨ℓ, hℓ_pre, rfl⟩, hC'sat⟩ := hGtrue
        obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hℓ_pre
        have hidx_lt_pre : idx.val < prefixList.length := by
          by_contra hge
          have hlt_k : k < idx.val := by
            have hk1 : k < prefixList.length := hk_lt
            have hk2 : prefixList.length ≤ idx.val := Nat.le_of_not_lt hge
            omega
          have hk_lt_kept : k < kept.length := by omega
          have hk_lt_L' : k < L'.size := by rw [DecisionList.size, hL'_sz]; exact hk_lt_kept
          have hprev := hspec.2.2 ⟨k, hk_lt_L'⟩ (Fin.mk_lt_mk.mpr hlt_k)
          have hclause : (fMap (kept[k]'hk_lt_kept)).clause.eval y = false :=
            (congrArg (fun d : DLClause n Bool => d.clause.eval y)
              (hget_L' ⟨k, hk_lt_L'⟩)).symm.trans hprev
          have hget_pre : prefixList[k] = kept[k] := List.getElem_dropLast hk_lt
          change ((L.entries[kept[k]]).clause.restrict ρ).eval y = false at hclause
          rw [← hget_pre, hk_eq, hC'sat] at hclause
          cases hclause
        have hout_true := h_all_prefix_true ⟨idx.val, hidx_lt_pre⟩
        have hget_pre : prefixList[idx.val] = kept[idx.val] := List.getElem_dropLast hidx_lt_pre
        rw [hget_pre] at hout_true
        exact h_eval_eq_out.trans hout_true
      · intro hLtrue
        have hout_eq : (L.entries[kept[idx.val]]).out = true := h_eval_eq_out.symm.trans hLtrue
        have hidx_not_last : idx.val < kept.length - 1 := by
          by_contra hge
          have heq : idx.val = kept.length - 1 := by omega
          have hk_eq : kept[idx.val] = lastIdx := by
            rw [← hlast_pos]
            congr 1
          rw [hk_eq, hlast_out] at hout_eq; cases hout_eq
        have hidx_pre_lt : idx.val < prefixList.length := hpre_len ▸ hidx_not_last
        have hmem_pre : kept[idx.val] ∈ prefixList := by
          have := List.getElem_mem hidx_pre_lt
          rwa [List.getElem_dropLast hidx_pre_lt] at this
        have hsat := hspec.1
        change (L'.entries[idx]).clause.eval y = true at hsat
        rw [hget_L' idx] at hsat
        simp only [G, R21DNF.eval, List.any_eq_true, List.mem_map]
        exact ⟨_, ⟨kept[idx.val], hmem_pre, rfl⟩, hsat⟩
    have hd_le := dnfSize_le hG_eval
    omega
  have hall_true_of_not_last : ¬ (lastIdx ∈ usefulIndices L ρ) →
      ∀ y : Fin n → Bool, f (fillRestr ρ y) = true := by
    intro hnot y
    let ℓ := L.firstSatIdx (fillRestr ρ y)
    have hℓ_mem : ℓ ∈ usefulIndices L ρ := (mem_usefulIndices L ρ ℓ).mpr ⟨y, rfl⟩
    have hℓ_ne : ℓ ≠ lastIdx := fun h => hnot (h ▸ hℓ_mem)
    have hℓ_lt : ℓ.val < F.length := by
      have hthis := ℓ.isLt.trans_eq hlen
      exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hthis) fun h => hℓ_ne (Fin.ext h)
    have hout : L.eval (fillRestr ρ y) = true := by
      rw [← (L.firstSatIdx_spec (fillRestr ρ y)).2.1]
      exact hget_L ℓ hℓ_lt
    rw [← hout, dnfToDL_eval, hF (fillRestr ρ y)]
    cases hfy : f (fillRestr ρ y) <;> simp at hout ⊢
  constructor
  · by_cases hlast : lastIdx ∈ usefulIndices L ρ
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hmem_last_or hlast))
    · have ht := hall_true_of_not_last hlast
      have hd1 : dnfSize (fun y => f (fillRestr ρ y)) ≤ 1 :=
        dnfSize_le (F := [Clause.top]) (fun y => by simp [R21DNF.eval, ht y])
      exact hd1.trans (Finset.card_pos.mpr (usefulIndices_nonempty L ρ))
  · intro ⟨y, hy⟩
    have hlast : lastIdx ∈ usefulIndices L ρ := by
      by_contra hnot
      have := hall_true_of_not_last hnot y
      rw [this] at hy; cases hy
    exact hmem_last_or hlast

/-- `AC⁰`-style DNF size (`dnfSizeAC0 f = 0` when `f ≡ true`, else `dnfSize f`), matching
Definition 15's constant-0 convention (`[R21-E7]`). -/
noncomputable def dnfSizeAC0 {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  letI := Classical.dec (∀ x : Fin n → Bool, f x = true)
  if ∀ x : Fin n → Bool, f x = true then 0 else dnfSize f

/-- `AC⁰`-style CNF size (`cnfSizeAC0 f = 0` when `f ≡ false`, else `cnfSize f`), matching
Definition 15's constant-0 convention (`[R21-E7]`). -/
noncomputable def cnfSizeAC0 {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  dnfSizeAC0 (fun x => !f x)

private theorem expected_usefulIndices_dnf_le {n : Nat} {f : (Fin n → Bool) → Bool}
    {F : R21DNF n} (hlen : F.length = dnfSize f) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => ((usefulIndices (dnfToDL F true) ρ).card : ℝ)) ≤
      (dnfSize f + 1 : ℝ) ^ rossmanGamma p := by
  have h0 := expected_usefulIndices_le (dnfToDL F true) hp0 hp1
  have hLsz : ((dnfToDL F true).size : ℝ) = dnfSize f + 1 := by
    have hs : (dnfToDL F true).size = F.length + 1 := (dnfToDL_size_width F true).1
    rw [hs, hlen]; push_cast; rfl
  rwa [hLsz] at h0

private theorem restrExpect_ite_one_zero {n : Nat} (p : ℝ)
    (E : Restriction n → Prop) [DecidablePred E] :
    restrExpect p (fun ρ => if E ρ then (1 : ℝ) else 0) = restrProb p E := by
  unfold restrExpect restrProb
  apply Finset.sum_congr rfl; intro ρ _
  by_cases h : E ρ <;> simp only [h, ↓reduceIte, mul_one, mul_zero]

/-- **`[R21-E7]` Repaired Theorem 3 (DNF, AC⁰ Constant-0 Convention):**
`𝔼[dnfSizeAC0(f ↾ R_p) + 1] ≤ (dnfSizeAC0 f + 1)^{γ(p)}` for all `f` and `p ∈ [0, 1]`. -/
theorem rossman21_theorem3_dnfAC0 {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (dnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
      (dnfSizeAC0 f + 1 : ℝ) ^ rossmanGamma p := by
  classical
  by_cases hconst : ∀ x : Fin n → Bool, f x = true
  · have hzero : dnfSizeAC0 f = 0 := by simp [dnfSizeAC0, hconst]
    have hsub : ∀ ρ : Restriction n, dnfSizeAC0 (fun y => f (fillRestr ρ y)) = 0 := fun ρ => by
      simp [dnfSizeAC0, hconst]
    simp_rw [hsub, hzero]
    simp [restrExpect_const]
  · have hval : dnfSizeAC0 f = dnfSize f := by simp [dnfSizeAC0, hconst]
    obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf f
    let L := dnfToDL F true
    have hpt : ∀ ρ : Restriction n,
        (dnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ) ≤ ((usefulIndices L ρ).card : ℝ) := by
      intro ρ
      by_cases hct : ∀ y : Fin n → Bool, f (fillRestr ρ y) = true
      · have h0 : dnfSizeAC0 (fun y => f (fillRestr ρ y)) = 0 := by simp [dnfSizeAC0, hct]
        rw [h0]
        have : 1 ≤ (usefulIndices L ρ).card := Finset.card_pos.mpr (usefulIndices_nonempty L ρ)
        exact_mod_cast this
      · have hv : dnfSizeAC0 (fun y => f (fillRestr ρ y)) = dnfSize (fun y => f (fillRestr ρ y)) := by
          simp [dnfSizeAC0, hct]
        push Not at hct
        obtain ⟨y, hy⟩ := hct
        have hbd := (restrictDL_dnf_bound F f hF ρ).2 ⟨y, Bool.eq_false_iff.mpr hy⟩
        rw [hv]; exact_mod_cast hbd
    have hLexp : restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ)) ≤
        (dnfSizeAC0 f + 1 : ℝ) ^ rossmanGamma p := by
      rw [hval]
      exact expected_usefulIndices_dnf_le hlen hp0 hp1
    exact (restrExpect_mono hp0 hp1 hpt).trans hLexp

/-- **`[R21-E7]` Repaired Theorem 3 (CNF, AC⁰ Constant-0 Convention):**
`𝔼[cnfSizeAC0(f ↾ R_p) + 1] ≤ (cnfSizeAC0 f + 1)^{γ(p)}` for all `f` and `p ∈ [0, 1]`. -/
theorem rossman21_theorem3_cnfAC0 {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (cnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
      (cnfSizeAC0 f + 1 : ℝ) ^ rossmanGamma p := by
  have hlhs : (fun ρ : Restriction n => (cnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ)) =
      (fun ρ : Restriction n => (dnfSizeAC0 (fun y => (fun x => !f x) (fillRestr ρ y)) + 1 : ℝ)) := rfl
  have hrhs : cnfSizeAC0 f = dnfSizeAC0 (fun x => !f x) := rfl
  rw [hlhs, hrhs]
  exact rossman21_theorem3_dnfAC0 (fun x => !f x) hp0 hp1

private theorem rossman21_theorem3_dnf_repaired_aux {n : Nat} (f : (Fin n → Bool) → Bool)
    (E : Restriction n → Prop) [DecidablePred E]
    (hE : ∀ ρ, (∀ y : Fin n → Bool, f (fillRestr ρ y) = true) ↔ E ρ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (dnfSize (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
        (dnfSize f + 1 : ℝ) ^ rossmanGamma p + restrProb p E ∧
      restrExpect p (fun ρ => (dnfSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
        (dnfSize f + 1 : ℝ) ^ rossmanGamma p := by
  obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf f
  let L := dnfToDL F true
  have hLexp : restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ)) ≤
      (dnfSize f + 1 : ℝ) ^ rossmanGamma p :=
    expected_usefulIndices_dnf_le hlen hp0 hp1
  have hbound : ∀ ρ : Restriction n,
      (dnfSize (fun y => f (fillRestr ρ y)) + 1 : ℝ) ≤
        ((usefulIndices L ρ).card : ℝ) + (if E ρ then (1 : ℝ) else 0) := by
    intro ρ
    by_cases ht : E ρ
    · have hite : (if E ρ then (1 : ℝ) else 0) = 1 := by simp [ht]
      have ht' : ∀ y : Fin n → Bool, f (fillRestr ρ y) = true := (hE ρ).mpr ht
      have hle_nat : dnfSize (fun y => f (fillRestr ρ y)) + 1 ≤ (usefulIndices L ρ).card + 1 := by
        have hd1 : dnfSize (fun y => f (fillRestr ρ y)) ≤ 1 :=
          dnfSize_le (F := [Clause.top]) (fun y => by simp [R21DNF.eval, ht' y])
        have hcard : 1 ≤ (usefulIndices L ρ).card := Finset.card_pos.mpr (usefulIndices_nonempty L ρ)
        omega
      have hle_r : (dnfSize (fun y => f (fillRestr ρ y)) + 1 : ℝ) ≤
          ((usefulIndices L ρ).card : ℝ) + 1 := by exact_mod_cast hle_nat
      rw [hite]; exact hle_r
    · have hite : (if E ρ then (1 : ℝ) else 0) = 0 := by simp [ht]
      rw [hite, add_zero]
      have ht' : ¬ (∀ y : Fin n → Bool, f (fillRestr ρ y) = true) := fun h => ht ((hE ρ).mp h)
      push Not at ht'
      obtain ⟨y, hy⟩ := ht'
      exact_mod_cast (restrictDL_dnf_bound F f hF ρ).2 ⟨y, Bool.eq_false_iff.mpr hy⟩
  have h1 : restrExpect p (fun ρ => (dnfSize (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
      (dnfSize f + 1 : ℝ) ^ rossmanGamma p + restrProb p E := by
    have hstep := restrExpect_mono hp0 hp1 hbound
    have hrhs_eq :
        restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ) + (if E ρ then (1 : ℝ) else 0)) =
        restrExpect p (fun ρ => ((usefulIndices L ρ).card : ℝ)) + restrProb p E := by
      rw [restrExpect_add, restrExpect_ite_one_zero]
    rw [hrhs_eq] at hstep
    exact hstep.trans (add_le_add hLexp le_rfl)
  have h2 : restrExpect p (fun ρ => (dnfSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
      (dnfSize f + 1 : ℝ) ^ rossmanGamma p := by
    have hpt2 : ∀ ρ : Restriction n,
        (dnfSize (fun y => f (fillRestr ρ y)) : ℝ) ≤ ((usefulIndices L ρ).card : ℝ) :=
      fun ρ => by exact_mod_cast (restrictDL_dnf_bound F f hF ρ).1
    exact (restrExpect_mono hp0 hp1 hpt2).trans hLexp
  exact ⟨h1, h2⟩

/-- **`[R21-E7]` Literal `dnfSize` Shrinkage with Exact Constant-1 Correction:**
`𝔼[DNF(f ↾ R_p) + 1] ≤ (DNF(f) + 1)^{γ(p)} + P_{ρ ~ R_p}[f ↾ ρ ≡ true]`
and in particular `𝔼[DNF(f ↾ R_p)] ≤ (DNF(f) + 1)^{γ(p)}` for all `f` and `p ∈ [0, 1]`. -/
theorem rossman21_theorem3_dnf_repaired {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (dnfSize (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
        (dnfSize f + 1 : ℝ) ^ rossmanGamma p +
          restrProb p (fun ρ => ∀ y : Fin n → Bool, f (fillRestr ρ y) = true) ∧
      restrExpect p (fun ρ => (dnfSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
        (dnfSize f + 1 : ℝ) ^ rossmanGamma p :=
  rossman21_theorem3_dnf_repaired_aux f
    (fun ρ => ∀ y : Fin n → Bool, f (fillRestr ρ y) = true) (fun _ => Iff.rfl) hp0 hp1

/-- **`[R21-E7]` Explicit Counterexamples Disproving Literal `𝔼[DNF(f ↾ R_p) + 1] ≤ (DNF(f) + 1)^{γ(p)}`:**
(a) On `f ≡ true` (`n = 1`), `DNF(f) = 1`, `𝔼_{R_{1/2}}[DNF(f ↾ ρ) + 1] = 2 > √3 = (DNF(f) + 1)^{γ(1/2)}`;
(b) Even on the non-constant function `f(x₀) = x₀` (`n = 1`), `DNF(f) = 1`,
`𝔼_{R_{1/2}}[DNF(f ↾ ρ) + 1] = 7/4 > √3 = (DNF(f) + 1)^{γ(1/2)}`. -/
theorem r21_e7_literal_dnf_plus_one_counterexamples :
    let f_const : (Fin 1 → Bool) → Bool := fun _ => true
    let f_id : (Fin 1 → Bool) → Bool := fun x => x 0
    (dnfSize f_const + 1 : ℝ) ^ rossmanGamma (1 / 2) <
        restrExpect (1 / 2) (fun ρ => (dnfSize (fun y => f_const (fillRestr ρ y)) + 1 : ℝ)) ∧
      (dnfSize f_id + 1 : ℝ) ^ rossmanGamma (1 / 2) <
        restrExpect (1 / 2) (fun ρ => (dnfSize (fun y => f_id (fillRestr ρ y)) + 1 : ℝ)) := by
  dsimp only
  have hdnf_true : dnfSize (fun _ : Fin 1 → Bool => true) = 1 := by
    apply Nat.le_antisymm
    · exact dnfSize_le (F := [Clause.top]) (fun _ => rfl)
    · obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf (fun _ : Fin 1 → Bool => true)
      rw [← hlen]
      cases F with
      | nil => have h := hF (fun _ => false); simp [R21DNF.eval] at h
      | cons _ _ => simp
  have hdnf_false : dnfSize (fun _ : Fin 1 → Bool => false) = 0 := by
    exact Nat.eq_zero_of_le_zero (dnfSize_le (F := []) (fun _ => rfl))
  have hdnf_id : dnfSize (fun x : Fin 1 → Bool => x 0) = 1 := by
    apply Nat.le_antisymm
    · exact dnfSize_le (F := [fun _ => some true]) (fun x => by
        cases hx : x 0 <;> simp [R21DNF.eval, Clause.eval, hx])
    · obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf (fun x : Fin 1 → Bool => x 0)
      rw [← hlen]
      cases F with
      | nil => have h := hF (fun _ => true); simp [R21DNF.eval] at h
      | cons _ _ => simp
  have hgamma : (2 : ℝ) ^ rossmanGamma (1 / 2) = Real.sqrt 3 := by
    have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
    have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
    rw [rossmanGamma_eq_of_mem_Ioo hp0 hp1]
    have h1 : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
    have h2 : (2 : ℝ) / (1 - 1 / 2) = 4 := by norm_num
    rw [h1, h2]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [hlog4, Real.rpow_def_of_pos (by norm_num)]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hmul : Real.log 2 * (Real.log 3 / (2 * Real.log 2)) = Real.log 3 * (1 / 2) := by
      field_simp [hlog2_ne]
    rw [hmul, ← Real.rpow_def_of_pos (by norm_num), Real.sqrt_eq_rpow]
  have hsqrt3_lt : Real.sqrt 3 < 7 / 4 := by
    have hsq : (Real.sqrt 3) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have ha : (dnfSize (fun _ : Fin 1 → Bool => true) + 1 : ℝ) ^ rossmanGamma (1 / 2) <
      restrExpect (1 / 2) (fun _ : Restriction 1 => (dnfSize (fun _ : Fin 1 → Bool => true) + 1 : ℝ)) := by
    rw [hdnf_true, Nat.cast_one]
    have hlhs : ((1 : ℝ) + 1) ^ rossmanGamma (1 / 2) = Real.sqrt 3 := by
      norm_num; exact hgamma
    have hrhs : restrExpect (1 / 2) (fun _ : Restriction 1 => ((1 : ℝ) + 1)) = 2 := by
      rw [restrExpect_const]; norm_num
    rw [hlhs, hrhs]; linarith
  have hb : (dnfSize (fun x : Fin 1 → Bool => x 0) + 1 : ℝ) ^ rossmanGamma (1 / 2) <
      restrExpect (1 / 2)
        (fun ρ : Restriction 1 => (dnfSize (fun y : Fin 1 → Bool => fillRestr ρ y 0) + 1 : ℝ)) := by
    rw [hdnf_id, Nat.cast_one]
    have hlhs : ((1 : ℝ) + 1) ^ rossmanGamma (1 / 2) = Real.sqrt 3 := by
      norm_num; exact hgamma
    have huniv : (Finset.univ : Finset (Restriction 1)) =
        {fun _ => none, fun _ => some false, fun _ => some true} := by
      ext ρ; simp
      have h0 : ρ = (fun _ => ρ 0) := funext fun i => by rw [Subsingleton.elim i 0]
      cases h : ρ 0 with
      | none => left; funext i; rw [Subsingleton.elim i 0, h]
      | some b =>
          cases b with
          | false => right; left; funext i; rw [Subsingleton.elim i 0, h]
          | true => right; right; funext i; rw [Subsingleton.elim i 0, h]
    have hrhs :
        restrExpect (1 / 2)
          (fun ρ : Restriction 1 => (dnfSize (fun y : Fin 1 → Bool => fillRestr ρ y 0) + 1 : ℝ)) =
          7 / 4 := by
      unfold restrExpect
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only
      have hnone : dnfSize (fun y : Fin 1 → Bool => fillRestr (fun _ => none) y 0) = 1 := by
        simpa [fillRestr] using hdnf_id
      have hfalse : dnfSize (fun y : Fin 1 → Bool => fillRestr (fun _ => some false) y 0) = 0 := by
        simpa [fillRestr] using hdnf_false
      have htrue : dnfSize (fun y : Fin 1 → Bool => fillRestr (fun _ => some true) y 0) = 1 := by
        simpa [fillRestr] using hdnf_true
      rw [hnone, hfalse, htrue]
      unfold restrWeight
      simp [coordWeight]
      norm_num
    rw [hlhs, hrhs]; exact hsqrt3_lt
  exact ⟨ha, hb⟩

/-! ## Section 4: Section 3.4 Read-Once Distinct-Leaf Lower Bound (`γ_DL(p) ≥ log₂(1 + p)`) -/

private noncomputable def liftFinDT {m k : Nat} {Out : Type} (g : Fin m → Fin k) :
    SigmaDT m Out → SigmaDT k Out
  | .leaf b => .leaf b
  | .branch j lo hi => .branch (g j) (liftFinDT g lo) (liftFinDT g hi)

private theorem liftFinDT_eval {m k : Nat} {Out : Type} (g : Fin m → Fin k) :
    ∀ (T : SigmaDT m Out) (x : Fin k → Bool),
      (liftFinDT g T).eval x = T.eval (fun j => x (g j))
  | .leaf _, _ => rfl
  | .branch j lo hi, x => by
      simp only [liftFinDT, SigmaDT.eval]
      by_cases hx : x (g j) = true <;> simp [hx, liftFinDT_eval g lo x, liftFinDT_eval g hi x]

private theorem liftFinDT_size {m k : Nat} {Out : Type} (g : Fin m → Fin k) :
    ∀ T : SigmaDT m Out, (liftFinDT g T).size = T.size
  | .leaf _ => rfl
  | .branch _ lo hi => by simp [liftFinDT, SigmaDT.size, liftFinDT_size g lo, liftFinDT_size g hi]

/-- Lower bound `|image f| ≤ dlSize f`: every output value attained by `f` must appear on
some entry of any decision list computing `f`. -/
theorem image_card_le_dlSize {n : Nat} {Out : Type} [DecidableEq Out]
    (f : (Fin n → Bool) → Out) :
    (Finset.univ.image f).card ≤ dlSize f := by
  obtain ⟨L, hL, hsz⟩ := exists_minimal_dl f
  rw [← hsz]
  have hsub : Finset.univ.image f ⊆ (L.entries.map (·.out)).toFinset := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨x, _, rfl⟩ := hv
    rw [← hL x, List.mem_toFinset, List.mem_map]
    let ℓ := L.firstSatIdx x
    exact ⟨L.entries[ℓ], List.getElem_mem ℓ.isLt, (L.firstSatIdx_spec x).2.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (L.entries.map (·.out)).toFinset.card ≤ (L.entries.map (·.out)).length :=
    List.toFinset_card_le _
  exact h1.trans (h2.trans_eq (List.length_map _))

/-- On the read-once distinct-leaf function `id : (Fin k → Bool) → (Fin k → Bool)` under any
restriction `ρ`, `DL(id ↾ ρ) = wODL(id ↾ ρ) = ODL(id ↾ ρ) = DT(id ↾ ρ) = 2^{|Stars(ρ)|}`. -/
theorem readOnceDistinctLeaves_restrict_size {k : Nat} (ρ : Restriction k) :
    dlSize (fun y => fillRestr ρ y) = 2 ^ aliveCount ρ ∧
      wodlSize (fun y => fillRestr ρ y) = 2 ^ aliveCount ρ ∧
      odlSize (fun y => fillRestr ρ y) = 2 ^ aliveCount ρ ∧
      dtSize (fun y => fillRestr ρ y) = 2 ^ aliveCount ρ := by
  let S := aliveSet ρ
  let e : { i : Fin k // i ∈ S } ≃ Fin (aliveCount ρ) := S.equivFin
  let extract : (Fin k → Bool) → (Fin (aliveCount ρ) → Bool) := fun x j => x (e.symm j).1
  let embed : (Fin (aliveCount ρ) → Bool) → (Fin k → Bool) := fun y i =>
    if hi : i ∈ S then y (e ⟨i, hi⟩) else false
  have hfill : ∀ x : Fin k → Bool, fillRestr ρ (embed (extract x)) = fillRestr ρ x := by
    intro x; funext i
    cases hρ : ρ i with
    | none =>
        have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩
        simp [fillRestr, hρ, embed, extract, hi]
    | some b => simp [fillRestr, hρ]
  have hinj_emb : Function.Injective (fun y : Fin (aliveCount ρ) → Bool => fillRestr ρ (embed y)) := by
    intro y₁ y₂ heq
    funext j
    have hi₀ : (e.symm j).1 ∈ S := (e.symm j).2
    have hρ₀ : ρ (e.symm j).1 = none := (Finset.mem_filter.mp hi₀).2
    have := congrFun heq (e.symm j).1
    simpa [fillRestr, hρ₀, embed, hi₀] using this
  have hsub_im : Finset.univ.image (fun y => fillRestr ρ (embed y)) ⊆
      Finset.univ.image (fun x => fillRestr ρ x) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨y, _, rfl⟩ := hv
    exact Finset.mem_image.mpr ⟨embed y, Finset.mem_univ _, rfl⟩
  have hlb : 2 ^ aliveCount ρ ≤ dlSize (fun y => fillRestr ρ y) := by
    have hc1 : 2 ^ aliveCount ρ = (Finset.univ.image (fun y => fillRestr ρ (embed y))).card := by
      rw [Finset.card_image_of_injective _ hinj_emb, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    exact hc1 ▸ ((Finset.card_le_card hsub_im).trans (image_card_le_dlSize _))
  have hub : dtSize (fun y => fillRestr ρ y) ≤ 2 ^ aliveCount ρ := by
    let g : (Fin (aliveCount ρ) → Bool) → (Fin k → Bool) := fun y => fillRestr ρ (embed y)
    obtain ⟨T, hT, _, hsz⟩ := SigmaDT.exists_of_fn g
    refine (dtSize_le (T := liftFinDT (fun j => (e.symm j).1) T) (fun x => ?_)).trans
      (by rw [liftFinDT_size]; exact hsz)
    rw [liftFinDT_eval, hT (extract x)]
    exact hfill x
  have hhier := rossman21_prop12_size_hierarchy_gen (fun y : Fin k → Bool => fillRestr ρ y)
  have hdl : dlSize (fun y => fillRestr ρ y) = 2 ^ aliveCount ρ := by omega
  have hwodl : wodlSize (fun y => fillRestr ρ y) = 2 ^ aliveCount ρ := by omega
  have hodl : odlSize (fun y => fillRestr ρ y) = 2 ^ aliveCount ρ := by omega
  have hdt : dtSize (fun y => fillRestr ρ y) = 2 ^ aliveCount ρ := by omega
  exact ⟨hdl, hwodl, hodl, hdt⟩

/-- **Section 3.4 Optimality Lower Bound (`γ_DL(p) ≥ log₂(1 + p)`):**
On the read-once distinct-leaf function `id : (Fin k → Bool) → (Fin k → Bool)`,
`DL = wODL = ODL = 2^k` and `𝔼[DL(id ↾ R_p)] = (1 + p)^k = DL(id)^{log₂(1 + p)}`,
so any universal shrinkage exponent `c` valid across all decision lists satisfies `log₂(1 + p) ≤ c`. -/
theorem rossman21_section34_distinct_leaf_lower_bound (k : Nat) {p : ℝ} (hp0 : 0 ≤ p) :
    dlSize (id : (Fin k → Bool) → (Fin k → Bool)) = 2 ^ k ∧
      restrExpect p (fun ρ : Restriction k => (dlSize (fun y => id (fillRestr ρ y)) : ℝ)) =
        (1 + p) ^ k ∧
      (1 + p) ^ k = (dlSize (id : (Fin k → Bool) → (Fin k → Bool)) : ℝ) ^ Real.logb 2 (1 + p) ∧
      (∀ c : ℝ,
        (∀ (m : Nat) (Out : Type) (f : (Fin m → Bool) → Out),
          restrExpect p (fun ρ : Restriction m => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
            (dlSize f : ℝ) ^ c) →
        Real.logb 2 (1 + p) ≤ c) := by
  have hempty_alive : aliveCount (emptyRestr (n := k)) = k := by
    unfold aliveCount aliveSet emptyRestr
    simp
  have hfill_id : ∀ y : Fin k → Bool, fillRestr (emptyRestr (n := k)) y = id y := by
    intro y; funext i; rfl
  have hid_eq : dlSize (id : (Fin k → Bool) → (Fin k → Bool)) = 2 ^ k := by
    have h0 := (readOnceDistinctLeaves_restrict_size (emptyRestr (n := k))).1
    have hfun : (fun y => fillRestr (emptyRestr (n := k)) y) =
        (id : (Fin k → Bool) → (Fin k → Bool)) :=
      funext hfill_id
    rwa [hfun, hempty_alive] at h0
  have hexp :
      restrExpect p (fun ρ : Restriction k => (dlSize (fun y => id (fillRestr ρ y)) : ℝ)) =
        (1 + p) ^ k := by
    have hcongr : (fun ρ : Restriction k => (dlSize (fun y => id (fillRestr ρ y)) : ℝ)) =
        fun ρ => (2 : ℝ) ^ aliveCount ρ := by
      funext ρ
      have h0 := (readOnceDistinctLeaves_restrict_size ρ).1
      have h1 := congrArg (Nat.cast (R := ℝ)) h0
      push_cast at h1
      simpa only [id] using h1
    rw [hcongr, restrExpect_pow_aliveCount]
    ring_nf
  have hpow2 : (2 : ℝ) ^ Real.logb 2 (1 + p) = 1 + p :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hlog : (1 + p) ^ k =
      (dlSize (id : (Fin k → Bool) → (Fin k → Bool)) : ℝ) ^ Real.logb 2 (1 + p) := by
    rw [hid_eq]; push_cast
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (1 + p) k,
      ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num), hpow2]
  have hopt : ∀ c : ℝ,
      (∀ (m : Nat) (Out : Type) (f : (Fin m → Bool) → Out),
        restrExpect p (fun ρ : Restriction m => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
          (dlSize f : ℝ) ^ c) →
      Real.logb 2 (1 + p) ≤ c := by
    intro c hc
    have h1 := hc 1 (Fin 1 → Bool) id
    have hdl1 : dlSize (id : (Fin 1 → Bool) → (Fin 1 → Bool)) = 2 := by
      have hid1 : (id : (Fin 1 → Bool) → (Fin 1 → Bool)) =
          fun y => fillRestr (emptyRestr (n := 1)) y := funext fun y => funext fun _ => rfl
      rw [hid1, (readOnceDistinctLeaves_restrict_size (emptyRestr (n := 1))).1]
      have : aliveCount (emptyRestr (n := 1)) = 1 := by
        unfold aliveCount aliveSet emptyRestr; simp
      rw [this]; norm_num
    have hexp1 :
        restrExpect p (fun ρ : Restriction 1 => (dlSize (fun y => id (fillRestr ρ y)) : ℝ)) =
          1 + p := by
      have hcongr : (fun ρ : Restriction 1 => (dlSize (fun y => id (fillRestr ρ y)) : ℝ)) =
          fun ρ => (2 : ℝ) ^ aliveCount ρ := by
        funext ρ
        have h0 := (readOnceDistinctLeaves_restrict_size ρ).1
        have h1 := congrArg (Nat.cast (R := ℝ)) h0
        push_cast at h1
        simpa only [id] using h1
      rw [hcongr, restrExpect_pow_aliveCount]; simp; ring
    rw [hdl1, hexp1] at h1
    push_cast at h1
    have h2 : (2 : ℝ) ^ Real.logb 2 (1 + p) ≤ (2 : ℝ) ^ c := hpow2.symm ▸ h1
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2
  exact ⟨hid_eq, hexp, hlog, hopt⟩

end PNP.R21DecisionListShrinkageTheorem
