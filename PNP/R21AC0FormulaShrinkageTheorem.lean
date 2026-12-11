/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Hastad98RestrictionShrink2Core
import PNP.Rossman19CriticalityCore
import PNP.R21DecisionListShrinkageTheorem
import PNP.R21AC0Depth2FormulaShrinkageCore

/-!
# `AC⁰` Formula Shrinkage via Composition (`Corollary 18` and `Corollary 19`, Rossman 2021)

This module formalizes Section 4.1 (`Corollary 18`, `[R21-E4]`) and Section 4.2 (`Corollary 19`,
`[R21-E6]`) of Benjamin Rossman, *Shrinkage of Decision Lists and DNF Formulas*, ITCS 2021,
LIPIcs Vol. 185, pp. 70:1–70:14 (`https://doi.org/10.4230/LIPIcs.ITCS.2021.70`), building on the
`Lemma 17` gate-to-leaf bridge (`PNP.R21AC0Depth2FormulaShrinkageCore`).

## Main Results & Audited Repairs (`[R21-E4]`, `[R21-E6]`)

1. **Restriction Composition (`Section 1`):**
   - `restrExpect_refineRestr` and `restrictEval_refineRestr`: exact identification of
     `R_{p q}` with two-stage restrictions `R_p ∘ R_q` via
     `Rossman19CriticalityCore.restrictExpect_refineRestr`.
2. **Repaired Depth-2 `AC⁰` Leaf-Size Shrinkage (`Section 2`, Corollary 18, `[R21-E4]`):**
   - `rossman21_corollary18_repaired`: `𝔼[L_2(f ↾ R_p) + 1] ≤ (L_2(f) + 1)^{γ(min (2p) 1)}` for
     every Boolean function `f` and every `p ∈ [0, 1]`.
   - `r21_e4_corollary18_counterexamples`: explicit refutations of Rossman's printed `2p > 1`
     exponent (`p = 3/4` produces negative fixed-bit mass `-1/4 < 0`) and printed `F_2` equality
     at `p = 1/4` (`f = x₀ ∧ x₁` gives `3/2 < √3`).
3. **Unbounded-Depth `AC⁰` Shrinkage (`Section 3`, Corollary 19, `[R21-E6]`):**
   - `rossman21_corollary19_parametric` and `rossman21_corollary19_unconditional`: both the
     parametric `(c₀, Γ, β)` De Morgan reduction and the unconditional `0`-black-box instantiation
     `𝔼[F(f ↾ R_p)] ≤ 4 · 10⁹ p² (log(1/(2p)) + 2)² F(f) + 2` for `p ∈ (0, 1/2]` via
     `Hastad98RestrictionShrink2Core.hastad98_quadratic_shrinkage_minLeafSize`.
   - `ac0Gate1SizeGeneral_restrict_le` and `rossman21_lemma17_and_cor19_general`: unconditional
     general (`F_gen`) `Lemma 17` and all-`p ∈ (0, 1]` `Corollary 19` bounds.
-/

set_option autoImplicit false

namespace PNP.R21AC0FormulaShrinkageTheorem

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core (hastad98_quadratic_shrinkage_minLeafSize)
open PNP.Rossman19CriticalityCore (refineRestr restrictBool_refineRestr restrictExpect_refineRestr)
open PNP.R21DecisionListUsefulIndicesCore
open PNP.R21DecisionListShrinkageTheorem
open PNP.R21AC0Depth2FormulaShrinkageCore

/-! ## Section 1: Restriction Composition (`R_{p q} = R_p ∘ R_q`) -/

/-- Exact identification of `Hastad98FormulaShrinkCore.restrExpect` with
`Rossman19CriticalityCore.restrictExpect`, lifting `restrictExpect_refineRestr`. -/
theorem restrExpect_refineRestr {n : Nat} (p q : ℝ) (g : Restriction n → ℝ) :
    restrExpect (p * q) g =
      restrExpect p (fun ρ => restrExpect q (fun δ => g (refineRestr ρ δ))) := by
  have hcoord : ∀ r o, coordWeight r o = PNP.Boppana97AverageSensitivityCore.coordPMF r o :=
    fun r o => by cases o <;> rfl
  have hweight : ∀ (r : ℝ) (ρ : Restriction n),
      restrWeight r ρ = PNP.Boppana97AverageSensitivityCore.restrictPMF r ρ :=
    fun r ρ => Finset.prod_congr rfl fun i _ => hcoord r (ρ i)
  have hexp : ∀ r h, restrExpect r h = PNP.Rossman19CriticalityCore.restrictExpect r h :=
    fun r h => Finset.sum_congr rfl fun ρ _ => by rw [hweight r ρ]
  rw [hexp (p * q) g]
  rw [← restrictExpect_refineRestr p q g]
  rw [restrExpect]
  apply Finset.sum_congr rfl; intro ρ _
  rw [hweight p ρ, hexp q _]
  rfl

/-- Evaluating `restrictEval` on `refineRestr ρ δ` agrees with sequential restriction. -/
theorem restrictEval_refineRestr {n : Nat} (f : (Fin n → Bool) → Bool) (ρ δ : Restriction n) :
    restrictEval (restrictEval f ρ) δ = restrictEval f (refineRestr ρ δ) := by
  funext x
  have hc := restrictBool_refineRestr f ρ δ
  have h1 : restrictEval (restrictEval f ρ) δ x =
      PNP.Boppana97AverageSensitivityCore.restrictBool
        (PNP.Boppana97AverageSensitivityCore.restrictBool f ρ) δ x := rfl
  have h2 : restrictEval f (refineRestr ρ δ) x =
      PNP.Boppana97AverageSensitivityCore.restrictBool f (refineRestr ρ δ) x := rfl
  rw [h1, hc, ← h2]

/-! ## Section 2: Repaired `Corollary 18` `[R21-E4]` (`L_2` Shrinkage) -/

/-- **`[R21-E4]` Repaired Corollary 18 (Depth-2 `AC⁰` Leaf-Size Shrinkage, Rossman 2021):**
For every Boolean function `f : (Fin n → Bool) → Bool` and every `p ∈ [0, 1]`,
`𝔼[L_2(f ↾ R_p) + 1] ≤ (L_2(f) + 1)^{γ(min (2 p) 1)}`. -/
theorem rossman21_corollary18_repaired {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (ac0LeafSizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
      (ac0LeafSizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (min (2 * p) 1) := by
  by_cases hp_half : p ≤ 1 / 2
  · have hmin : min (2 * p) 1 = 2 * p := min_eq_left (by linarith)
    rw [hmin]
    have hp_eq : p = (2 * p) * (1 / 2) := by ring
    have hcomp : restrExpect p (fun τ => (ac0LeafSizeDepth 2 (restrictEval f τ) + 1 : ℝ)) =
        restrExpect (2 * p) (fun ρ =>
          restrExpect (1 / 2) (fun δ =>
            (ac0LeafSizeDepth 2 (restrictEval (restrictEval f ρ) δ) + 1 : ℝ))) := by
      conv_lhs => rw [hp_eq, restrExpect_refineRestr]
      apply Finset.sum_congr rfl; intro ρ _
      congr 1; apply Finset.sum_congr rfl; intro δ _
      dsimp only; rw [restrictEval_refineRestr]
    rw [hcomp]
    have hstep1 : restrExpect (2 * p) (fun ρ =>
        restrExpect (1 / 2) (fun δ =>
          (ac0LeafSizeDepth 2 (restrictEval (restrictEval f ρ) δ) + 1 : ℝ))) ≤
        restrExpect (2 * p) (fun ρ => (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) := by
      apply restrExpect_mono (by linarith) (by linarith)
      intro ρ
      rw [restrExpect_add, restrExpect_const]
      linarith [(rossman21_lemma17 (d := 2) le_rfl (restrictEval f ρ)).1]
    have hstep2 := rossman21_corollary16_f2 f (p := 2 * p) (by linarith) (by linarith)
    have hF2_le : (ac0Gate1SizeDepth 2 f + 1 : ℝ) ≤ (ac0LeafSizeDepth 2 f + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (ac0_size_hierarchies (d := 2) le_rfl f).1
    have hstep3 : (ac0Gate1SizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (2 * p) ≤
        (ac0LeafSizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (2 * p) :=
      Real.rpow_le_rpow (by positivity) hF2_le (rossmanGamma_nonneg _)
    exact hstep1.trans (hstep2.trans hstep3)
  · have hmin : min (2 * p) 1 = 1 := min_eq_right (by linarith)
    rw [hmin, rossmanGamma_one, Real.rpow_one]
    have hmono : ∀ ρ : Restriction n,
        (ac0LeafSizeDepth 2 (restrictEval f ρ) + 1 : ℝ) ≤ (ac0LeafSizeDepth 2 f + 1 : ℝ) := by
      intro ρ
      obtain ⟨φ, ha, hd, he, hsz⟩ := exists_minimal_ac0LeafSizeDepth (d := 2) le_rfl f
      have hex : ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧ ψ.depth ≤ 2 ∧
          (∀ x, ψ.eval x = restrictEval f ρ x) ∧ ψ.leafSize ≤ φ.leafSize := by
        have hres : ∀ (g : R21AC0Formula n), g.isAlternating = true →
            ∃ g' : R21AC0Formula n, g'.isAlternating = true ∧ g'.depth ≤ g.depth ∧
              (∀ x, g'.eval x = restrictEval g.eval ρ x) ∧ g'.leafSize ≤ g.leafSize := by
          refine R21AC0Formula.recOnList (fun i pos _ => ?_) (fun isOr cs ihg hgalt => ?_)
          · cases hρi : ρ i with
            | none =>
                exact ⟨.lit i pos, by simp, le_rfl,
                  fun x => by simp [restrictEval, fillRestr, hρi], le_rfl⟩
            | some b =>
                refine ⟨if (if pos then b else !b) then .gate false [] else .gate true [],
                  ?_, ?_, fun x => ?_, ?_⟩
                · by_cases h : (if pos then b else !b) = true <;> simp [h]
                · by_cases h : (if pos then b else !b) = true <;> simp [h]
                · by_cases h : (if pos then b else !b) = true <;>
                    simp [h, restrictEval, fillRestr, hρi]
                · by_cases h : (if pos then b else !b) = true <;> simp [h]
          · cases cs with
            | nil =>
                exact ⟨.gate isOr [], by simp, le_rfl,
                  fun x => by cases isOr <;> simp [restrictEval], le_rfl⟩
            | cons c t =>
                have hdep1 : 1 ≤ (R21AC0Formula.gate isOr (c :: t)).depth := by simp
                have hch : ∀ a ∈ (c :: t), ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧
                    ψ.depth ≤ (R21AC0Formula.gate isOr (c :: t)).depth - 1 ∧
                    (∀ x, ψ.eval x = restrictEval a.eval ρ x) ∧ ψ.leafSize ≤ a.leafSize := by
                  intro a ha'
                  obtain ⟨ψ', h1, h2, h3, h4⟩ :=
                    ihg a ha' (R21AC0Formula.isAlternating_mem hgalt ha').1
                  have hadep : a.depth ≤ (R21AC0Formula.gate isOr (c :: t)).depth - 1 := by
                    have hdl := R21AC0Formula.depth_le_depthList ha'
                    have hda := R21AC0Formula.depthList_add_one_le isOr (cs := c :: t) (by simp)
                    omega
                  exact ⟨ψ', h1, h2.trans hadep, h3, h4⟩
                have hlist : ∀ l : List (R21AC0Formula n),
                    (∀ a ∈ l, ∃ ψ : R21AC0Formula n, ψ.isAlternating = true ∧
                      ψ.depth ≤ (R21AC0Formula.gate isOr (c :: t)).depth - 1 ∧
                      (∀ x, ψ.eval x = restrictEval a.eval ρ x) ∧ ψ.leafSize ≤ a.leafSize) →
                    ∃ ψs : List (R21AC0Formula n),
                      (∀ ψ ∈ ψs, ψ.isAlternating = true) ∧
                      (∀ ψ ∈ ψs, ψ.depth ≤ (R21AC0Formula.gate isOr (c :: t)).depth - 1) ∧
                      (∀ x, (R21AC0Formula.gate isOr ψs).eval x =
                        restrictEval (R21AC0Formula.gate isOr l).eval ρ x) ∧
                      R21AC0Formula.leafSizeList ψs ≤ R21AC0Formula.leafSizeList l := by
                  intro l hl
                  induction l with
                  | nil =>
                      exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h),
                        (fun x => by cases isOr <;> simp [restrictEval]), le_rfl⟩
                  | cons a as ih' =>
                      obtain ⟨ψa, ha1, ha2, ha3, ha4⟩ := hl a List.mem_cons_self
                      obtain ⟨ψs, hs1, hs2, hs3, hs4⟩ :=
                        ih' fun b hb => hl b (List.mem_cons_of_mem _ hb)
                      refine ⟨ψa :: ψs, ?_, ?_, fun x => ?_, ?_⟩
                      · intro z hz; rcases List.mem_cons.mp hz with rfl | hm <;>
                          [exact ha1; exact hs1 z hm]
                      · intro z hz; rcases List.mem_cons.mp hz with rfl | hm <;>
                          [exact ha2; exact hs2 z hm]
                      · have ht := hs3 x
                        cases isOr <;> simp only [R21AC0Formula.eval_gate_true,
                          R21AC0Formula.eval_gate_false, R21AC0Formula.evalAny_cons,
                          R21AC0Formula.evalAll_cons, restrictEval] at ht ⊢ <;>
                          rw [ha3 x, show restrictEval a.eval ρ x = a.eval (fillRestr ρ x) from rfl,
                            ht]
                      · simp only [R21AC0Formula.leafSizeList_cons]
                        exact Nat.add_le_add ha4 hs4
                obtain ⟨ψs, hψsa, hψsd, hψse, hψsl⟩ := hlist (c :: t) hch
                have hmk := R21AC0Formula.mkAltGate_spec isOr hψsa
                exact ⟨R21AC0Formula.mkAltGate isOr ψs, hmk.2.2.1, hmk.2.2.2 hdep1 hψsd,
                  fun x => (hmk.1 x).trans (hψse x), hmk.2.1.trans hψsl⟩
        obtain ⟨ψ₀, h1, h2, h3, h4⟩ := hres φ ha
        exact ⟨ψ₀, h1, h2.trans hd, fun x => (h3 x).trans (by simp [restrictEval, he]), h4⟩
      obtain ⟨ψ, hψa, hψd, hψe, hψl⟩ := hex
      exact_mod_cast Nat.succ_le_succ ((ac0LeafSizeDepth_le hψa hψd hψe).trans (hψl.trans hsz.le))
    exact (restrExpect_mono hp0 hp1 hmono).trans (by rw [restrExpect_const])

/-- **`[R21-E4]` Explicit Counterexamples to the Printed `Corollary 18` Statement & Proof:**
1. At `p = 3/4`, `2p = 3/2 > 1` yields negative fixed-bit mass `(1 - 2p) / 2 = -1/4 < 0` and
   negative log ratio `(1 + 2p) / (1 - 2p) = -5 < 0`;
2. At `p = 1/4` (`2p = 1/2`) on `f(x₀, x₁) = x₀ ∧ x₁`, `F_2(f) = 1`, so Rossman's printed equality
   `𝔼_{R_{1/2}}[F_2(f ↾ ρ) + 1] = (F_2(f) + 1)^{γ(1/2)}` fails strictly: `3/2 < √3`. -/
theorem r21_e4_corollary18_counterexamples :
    ((1 - 2 * (3 / 4 : ℝ)) / 2 < 0 ∧ (1 + 2 * (3 / 4 : ℝ)) / (1 - 2 * (3 / 4 : ℝ)) < 0) ∧
    (let f : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
     ac0Gate1SizeDepth 2 f = 1 ∧
     restrExpect (2 * (1 / 4 : ℝ)) (fun ρ => (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) =
       3 / 2 ∧
     (ac0Gate1SizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (2 * (1 / 4 : ℝ)) = Real.sqrt 3 ∧
     restrExpect (2 * (1 / 4 : ℝ)) (fun ρ => (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) <
       (ac0Gate1SizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (2 * (1 / 4 : ℝ))) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  let f : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
  have hdnf1 : dnfSize f = 1 := by
    apply Nat.le_antisymm
    · exact dnfSize_le (F := [fun _ => some true]) fun x => by
        simp [R21DNF.eval, Clause.eval, f]
    · obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf f
      rw [← hlen]
      cases F with
      | nil => have h := hF (fun _ => true); simp [R21DNF.eval, f] at h
      | cons _ _ => simp
  have hdnfAC0_not : ∀ g : (Fin 2 → Bool) → Bool,
      ¬ (∀ x, g x = true) → dnfSizeAC0 g = dnfSize g := fun g hg => by
    unfold dnfSizeAC0; split_ifs; rfl
  have hne : ¬ (∀ x, f x = true) := fun h => by
    have := h (fun _ => false); simp [f] at this
  have hdna : dnfSizeAC0 f = 1 := by
    rw [hdnfAC0_not f hne, hdnf1]
  have hcnf_ge : 1 ≤ cnfSizeAC0 f := by
    have hnf : ¬ (∀ x, (!f x) = true) := fun h => by
      have := h (fun _ => true); simp [f] at this
    unfold cnfSizeAC0
    rw [hdnfAC0_not _ hnf]
    obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf (fun x => !f x)
    rw [← hlen]
    cases F with
    | nil => have h := hF (fun _ => false); simp [R21DNF.eval, f] at h
    | cons _ _ => simp
  have hF2 : ac0Gate1SizeDepth 2 f = 1 := by
    rw [(ac0Gate1SizeDepth_two_eq_min f).1, hdna]; omega
  have hsqrt : (ac0Gate1SizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (2 * (1 / 4 : ℝ)) = Real.sqrt 3 := by
    rw [hF2, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Nat.cast_one]
    have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
    have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
    rw [rossmanGamma_eq_of_mem_Ioo hp0 hp1]
    have h1 : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
    have h2 : (2 : ℝ) / (1 - 1 / 2) = 4 := by norm_num
    rw [h1, h2]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [hlog4, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_def_of_pos (by norm_num)]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hmul : Real.log 2 * (Real.log 3 / (2 * Real.log 2)) = Real.log 3 * (1 / 2) := by
      field_simp [hlog2_ne]
    rw [hmul, ← Real.rpow_def_of_pos (by norm_num), Real.sqrt_eq_rpow]
  have hexp : restrExpect (2 * (1 / 4 : ℝ))
      (fun ρ => (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) = 3 / 2 := by
    rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num]
    let e : Restriction 2 ≃ Option Bool × Option Bool :=
      { toFun := fun ρ => (ρ 0, ρ 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun ρ => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hF2_val : ∀ o0 o1 : Option Bool,
        ac0Gate1SizeDepth 2 (restrictEval f fun i : Fin 2 => if i = 0 then o0 else o1) =
          if (o0 = none ∧ o1 = none) ∨ (o0 = none ∧ o1 = some true) ∨
              (o0 = some true ∧ o1 = none) then 1 else 0 := by
      intro o0 o1
      let g := restrictEval f fun i : Fin 2 => if i = 0 then o0 else o1
      have hF0 : ac0Gate1SizeDepth 2 (fun _ : Fin 2 → Bool => false) = 0 := by
        have h := ac0Gate1SizeDepth_le (n := 2) (d := 2) (f := fun _ : Fin 2 → Bool => false)
          (φ := .gate true []) (by simp) (by simp) fun _ => rfl
        simp only [R21AC0Formula.gate1Count_gate_nil] at h
        exact Nat.eq_zero_of_le_zero h
      have hF1 : ac0Gate1SizeDepth 2 (fun _ : Fin 2 → Bool => true) = 0 := by
        have h := ac0Gate1SizeDepth_le (n := 2) (d := 2) (f := fun _ : Fin 2 → Bool => true)
          (φ := .gate false []) (by simp) (by simp) fun _ => rfl
        simp only [R21AC0Formula.gate1Count_gate_nil] at h
        exact Nat.eq_zero_of_le_zero h
      have hFx : ∀ idx : Fin 2, ac0Gate1SizeDepth 2 (fun x : Fin 2 → Bool => x idx) = 1 := by
        intro idx
        have hle1 : ac0Gate1SizeDepth 2 (fun x : Fin 2 → Bool => x idx) ≤ 1 := by
          have h := ac0Gate1SizeDepth_le (n := 2) (d := 2) (f := fun x : Fin 2 → Bool => x idx)
            (φ := .lit idx true) (by simp) (by simp) fun x => by simp
          simpa only [R21AC0Formula.gate1Count_lit] using h
        have hne0 : ac0Gate1SizeDepth 2 (fun x : Fin 2 → Bool => x idx) ≠ 0 := by
          intro h0
          obtain ⟨φ, _, _, he, hsz⟩ := exists_minimal_ac0Gate1SizeDepth (n := 2) (d := 2) le_rfl
            (fun x => x idx)
          rw [h0] at hsz
          obtain ⟨b, hb⟩ := R21AC0Formula.eval_const_of_gate1Count_zero φ hsz
          have h1 := hb (fun _ => false); have h2 := hb (fun _ => true)
          rw [he] at h1 h2; simp at h1 h2; rw [h1] at h2; cases h2
        omega
      rcases o0 with _ | ⟨_ | _⟩ <;> rcases o1 with _ | ⟨_ | _⟩
      · change ac0Gate1SizeDepth 2 g = 1
        have hgc : g = f := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [hgc, hF2]
      · change ac0Gate1SizeDepth 2 g = 0
        have h0 : g = fun _ => false := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [h0, hF0]
      · change ac0Gate1SizeDepth 2 g = 1
        have h1 : g = fun x => x 0 := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [h1, hFx 0]
      · change ac0Gate1SizeDepth 2 g = 0
        have h0 : g = fun _ => false := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [h0, hF0]
      · change ac0Gate1SizeDepth 2 g = 0
        have h0 : g = fun _ => false := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [h0, hF0]
      · change ac0Gate1SizeDepth 2 g = 0
        have h0 : g = fun _ => false := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [h0, hF0]
      · change ac0Gate1SizeDepth 2 g = 1
        have h1 : g = fun x => x 1 := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [h1, hFx 1]
      · change ac0Gate1SizeDepth 2 g = 0
        have h0 : g = fun _ => false := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [h0, hF0]
      · change ac0Gate1SizeDepth 2 g = 0
        have h1 : g = fun _ => true := by funext x; simp [g, restrictEval, fillRestr, f]
        rw [h1, hF1]
    have hsum_e :
        (∑ ρ : Restriction 2,
          restrWeight (1 / 2) ρ * ((ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ))) =
        ∑ p : Option Bool × Option Bool,
          coordWeight (1 / 2) p.1 * coordWeight (1 / 2) p.2 *
            ((ac0Gate1SizeDepth 2 (restrictEval f fun i => if i = 0 then p.1 else p.2) + 1 : ℝ)) := by
      refine Fintype.sum_equiv e _ _ fun ρ => ?_
      have hρ : (fun i : Fin 2 => if i = 0 then ρ 0 else ρ 1) = ρ := by
        funext i; fin_cases i <;> rfl
      have he0 : (e ρ).1 = ρ 0 := rfl
      have he1 : (e ρ).2 = ρ 1 := rfl
      unfold restrWeight
      rw [Fin.prod_univ_two, he0, he1, hρ]
    unfold restrExpect
    rw [hsum_e, Fintype.sum_prod_type]
    have ho : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
    simp_rw [hF2_val, ho]
    simp [coordWeight]
    norm_num
  have hlt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    have hsq : (3 / 2 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
  exact ⟨hF2, hexp, hsqrt, by rw [hexp, hsqrt]; exact hlt⟩

/-! ## Section 3: Parametric & Unconditional `Corollary 19` `[R21-E6]` (`F` & `F_gen`) -/

/-- **`[R21-E6]` Parametric Corollary 19 (Shrinkage of Unbounded `AC⁰` Formulas via Any De Morgan
Shrinkage Hypothesis):** for any `(c₀, Γ, β)` (`0 ≤ c₀`, `0 < Γ`, `0 ≤ β ≤ Γ`) such that
every `g` and `q ∈ (0, 1]` satisfies
`𝔼_{R_q}[L*(g ↾ δ)] ≤ c₀ q^Γ L*(g) + c₀ q^β L*(g)^{β / Γ}`,
every `f` and `p ∈ (0, 1/2]` satisfies
`𝔼_{R_p}[F(f ↾ ρ)] ≤ c₀ (2p)^Γ F(f) + c₀ (2p)^β F(f)^{β / Γ}`. -/
theorem rossman21_corollary19_parametric {c₀ Γ β : ℝ} (hc0 : 0 ≤ c₀) (hΓ : 0 < Γ)
    (hβ0 : 0 ≤ β) (hβΓ : β ≤ Γ)
    (hDM : ∀ {n : Nat} (g : (Fin n → Bool) → Bool) {q : ℝ}, 0 < q → q ≤ 1 →
      restrExpect q (fun δ => (minLeafSize (restrictEval g δ) : ℝ)) ≤
        c₀ * q ^ Γ * (minLeafSize g : ℝ) + c₀ * q ^ β * (minLeafSize g : ℝ) ^ (β / Γ))
    {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    restrExpect p (fun ρ => (ac0Gate1Size (restrictEval f ρ) : ℝ)) ≤
      c₀ * (2 * p) ^ Γ * (ac0Gate1Size f : ℝ) +
        c₀ * (2 * p) ^ β * (ac0Gate1Size f : ℝ) ^ (β / Γ) := by
  have hp_eq : p = (1 / 2) * (2 * p) := by ring
  have hcomp : restrExpect p (fun τ => (ac0Gate1Size (restrictEval f τ) : ℝ)) =
      restrExpect (1 / 2) (fun σ =>
        restrExpect (2 * p) (fun δ => (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ))) := by
    conv_lhs => rw [hp_eq, restrExpect_refineRestr]
    apply Finset.sum_congr rfl; intro σ _
    congr 1; apply Finset.sum_congr rfl; intro δ _
    dsimp only; rw [restrictEval_refineRestr]
  rw [hcomp]
  have hle_min : ∀ σ : Restriction n,
      restrExpect (2 * p) (fun δ => (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ)) ≤
        c₀ * (2 * p) ^ Γ * (ac0LeafSize (restrictEval f σ) : ℝ) +
          c₀ * (2 * p) ^ β * (ac0LeafSize (restrictEval f σ) : ℝ) ^ (β / Γ) := by
    intro σ
    have hm : restrExpect (2 * p) (fun δ =>
        (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ)) ≤
        restrExpect (2 * p) (fun δ =>
          (minLeafSize (restrictEval (restrictEval f σ) δ) : ℝ)) := by
      apply restrExpect_mono (by linarith) (by linarith)
      intro δ
      have h1 := (ac0_size_hierarchies (n := n) (d := 2) le_rfl
        (restrictEval (restrictEval f σ) δ)).2.1
      rw [ac0LeafSize_eq_minLeafSize] at h1
      exact_mod_cast h1
    have hdm := hDM (restrictEval f σ) (q := 2 * p) (by linarith) (by linarith)
    rw [← ac0LeafSize_eq_minLeafSize] at hdm
    exact hm.trans hdm
  have h1 : restrExpect (1 / 2) (fun σ =>
      restrExpect (2 * p) (fun δ => (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ))) ≤
      c₀ * (2 * p) ^ Γ * restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ)) +
        c₀ * (2 * p) ^ β *
          restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ) ^ (β / Γ)) := by
    calc restrExpect (1 / 2) (fun σ =>
          restrExpect (2 * p) (fun δ => (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ)))
        ≤ restrExpect (1 / 2) (fun σ =>
            c₀ * (2 * p) ^ Γ * (ac0LeafSize (restrictEval f σ) : ℝ) +
              c₀ * (2 * p) ^ β * (ac0LeafSize (restrictEval f σ) : ℝ) ^ (β / Γ)) :=
          restrExpect_mono (by norm_num) (by norm_num) hle_min
      _ = c₀ * (2 * p) ^ Γ * restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ)) +
            c₀ * (2 * p) ^ β *
              restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ) ^ (β / Γ)) := by
          rw [restrExpect_add, restrExpect_const_mul, restrExpect_const_mul]
  have hjensen : restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ) ^ (β / Γ)) ≤
      (restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ))) ^ (β / Γ) := by
    unfold restrExpect
    exact weighted_sum_rpow_le Finset.univ (fun σ => restrWeight (1 / 2) σ)
      (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ))
      (fun σ _ => restrWeight_nonneg (by norm_num) (by norm_num) σ)
      (sum_restrWeight _) (fun σ _ => Nat.cast_nonneg _)
      (div_nonneg hβ0 hΓ.le) ((div_le_one hΓ).mpr hβΓ)
  have hlem17 := (rossman21_lemma17 (d := 2) le_rfl f).2
  have hL_nn : 0 ≤ restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ)) :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (restrWeight_nonneg (by norm_num) (by norm_num) σ)
      (Nat.cast_nonneg _)
  have hpow17 : (restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ))) ^ (β / Γ) ≤
      (ac0Gate1Size f : ℝ) ^ (β / Γ) :=
    Real.rpow_le_rpow hL_nn hlem17 (div_nonneg hβ0 hΓ.le)
  have ha_nn : 0 ≤ c₀ * (2 * p) ^ Γ := by positivity
  have hb_nn : 0 ≤ c₀ * (2 * p) ^ β := by positivity
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hlem17 ha_nn)
    (mul_le_mul_of_nonneg_left (hjensen.trans hpow17) hb_nn))

/-- **`[R21-E6]` Unconditional `0`-Black-Box `Corollary 19` via Håstad (1998):**
For every Boolean function `f : (Fin n → Bool) → Bool` and every `p ∈ (0, 1 / 2]`,
`𝔼[F(f ↾ R_p)] ≤ 4 · 10⁹ p² (log(1 / (2 p)) + 2)² F(f) + 2`.
Uses `Hastad98RestrictionShrink2Core.hastad98_quadratic_shrinkage_minLeafSize` (`0` axioms /
`0` black boxes) combined with `rossman21_lemma17` and `ac0LeafSize_eq_minLeafSize`. -/
theorem rossman21_corollary19_unconditional {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    restrExpect p (fun ρ => (ac0Gate1Size (restrictEval f ρ) : ℝ)) ≤
      4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 * (ac0Gate1Size f : ℝ) + 2 := by
  have hp_eq : p = (1 / 2) * (2 * p) := by ring
  have hcomp : restrExpect p (fun τ => (ac0Gate1Size (restrictEval f τ) : ℝ)) =
      restrExpect (1 / 2) (fun σ =>
        restrExpect (2 * p) (fun δ => (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ))) := by
    conv_lhs => rw [hp_eq, restrExpect_refineRestr]
    apply Finset.sum_congr rfl; intro σ _
    congr 1; apply Finset.sum_congr rfl; intro δ _
    dsimp only; rw [restrictEval_refineRestr]
  rw [hcomp]
  let C : ℝ := 4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2
  have hC_eq : (10 ^ 9 : ℝ) * (2 * p) ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 = C := by
    dsimp only [C]; ring
  have hσ : ∀ σ : Restriction n,
      restrExpect (2 * p) (fun δ => (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ)) ≤
        C * (ac0LeafSize (restrictEval f σ) : ℝ) + 2 := by
    intro σ
    have hm : restrExpect (2 * p) (fun δ =>
        (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ)) ≤
        restrExpect (2 * p) (fun δ =>
          (minLeafSize (restrictEval (restrictEval f σ) δ) : ℝ)) := by
      apply restrExpect_mono (by linarith) (by linarith)
      intro δ
      have h1 := (ac0_size_hierarchies (n := n) (d := 2) le_rfl
        (restrictEval (restrictEval f σ) δ)).2.1
      rw [ac0LeafSize_eq_minLeafSize] at h1
      exact_mod_cast h1
    have hhas := hastad98_quadratic_shrinkage_minLeafSize (restrictEval f σ) (p := 2 * p)
      (by linarith) (by linarith)
    rw [hC_eq, ← ac0LeafSize_eq_minLeafSize] at hhas
    exact hm.trans hhas
  have h1 : restrExpect (1 / 2) (fun σ =>
      restrExpect (2 * p) (fun δ => (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ))) ≤
      C * restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ)) + 2 := by
    calc restrExpect (1 / 2) (fun σ =>
          restrExpect (2 * p) (fun δ => (ac0Gate1Size (restrictEval (restrictEval f σ) δ) : ℝ)))
        ≤ restrExpect (1 / 2) (fun σ => C * (ac0LeafSize (restrictEval f σ) : ℝ) + 2) :=
          restrExpect_mono (by norm_num) (by norm_num) hσ
      _ = C * restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ)) + 2 := by
          rw [restrExpect_add, restrExpect_const_mul, restrExpect_const]
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hlem17 := (rossman21_lemma17 (d := 2) le_rfl f).2
  exact h1.trans (by linarith [mul_le_mul_of_nonneg_left hlem17 hC_nn])

/-- Restriction never increases `ac0Gate1SizeGeneral`: `F_gen(f ↾ ρ) ≤ F_gen(f)`. -/
theorem ac0Gate1SizeGeneral_restrict_le {n : Nat} (f : (Fin n → Bool) → Bool)
    (ρ : Restriction n) : ac0Gate1SizeGeneral (restrictEval f ρ) ≤ ac0Gate1SizeGeneral f := by
  obtain ⟨φ, he, hsz⟩ := exists_minimal_ac0Gate1SizeGeneral f
  have hres : ∀ g : R21AC0Formula n,
      ∃ g' : R21AC0Formula n, (∀ x, g'.eval x = restrictEval g.eval ρ x) ∧
        g'.gate1Count ≤ g.gate1Count := by
    refine R21AC0Formula.recOnList (fun i pos => ?_) (fun isOr cs ihg => ?_)
    · cases hρi : ρ i with
      | none =>
          exact ⟨.lit i pos, fun x => by simp [restrictEval, fillRestr, hρi], le_rfl⟩
      | some b =>
          refine ⟨if (if pos then b else !b) then .gate false [] else .gate true [],
            fun x => ?_, ?_⟩
          · by_cases h : (if pos then b else !b) = true <;>
              simp [h, restrictEval, fillRestr, hρi]
          · by_cases h : (if pos then b else !b) = true <;> simp [h]
    · cases cs with
      | nil => exact ⟨.gate isOr [], fun x => by cases isOr <;> simp [restrictEval], le_rfl⟩
      | cons c t =>
          by_cases hall : R21AC0Formula.allLits (c :: t) = true
          · have hc1 : (R21AC0Formula.gate isOr (c :: t)).gate1Count = 1 := by simp [hall]
            have hc_and : ∀ l : List (R21AC0Formula n), R21AC0Formula.allLits l = true →
                ∃ ψ : R21AC0Formula n,
                  (∀ x, ψ.eval x = restrictEval (R21AC0Formula.evalAll l) ρ x) ∧
                  ψ.gate1Count ≤ 1 := by
              intro l hl
              cases hcl : litsToClause (ac0LitsToPairs l) with
              | none =>
                  exact ⟨.gate true [], fun x => by
                    simp only [R21AC0Formula.eval_gate_true, R21AC0Formula.evalAny_nil,
                      restrictEval]
                    symm; rw [evalAll_ac0LitsToPairs l hl _, (litsToClause_spec _).1 hcl _], by simp⟩
              | some C =>
                  have hev := (litsToClause_spec _).2 C hcl
                  by_cases hkill : ∃ i b, C i = some b ∧ ρ i = some (!b)
                  · refine ⟨.gate true [], fun x => ?_, by simp⟩
                    simp only [R21AC0Formula.eval_gate_true, R21AC0Formula.evalAny_nil,
                      restrictEval]
                    symm
                    rw [evalAll_ac0LitsToPairs l hl _, ← hev _]
                    obtain ⟨i, b, hCi, hρi⟩ := hkill
                    exact Clause.eval_fillRestr_false_of_not_consistent
                      (fun hc => by have heq := hc i (!b) b hρi hCi; cases b <;> cases heq) _
                  · let C' := C.restrict ρ
                    let g' := R21AC0Formula.gate false (clauseToAC0Lits C')
                    have hcons : C.consistent ρ := fun i a b hρi hCi => by
                      by_contra hab
                      exact hkill ⟨i, b, hCi, by cases a <;> cases b <;> simp_all⟩
                    refine ⟨g', fun x => ?_, ?_⟩
                    · simp only [g', R21AC0Formula.eval_gate_false, restrictEval]
                      rw [eval_clauseToAC0Lits C' x, Clause.eval_restrict_of_consistent hcons x,
                        evalAll_ac0LitsToPairs l hl _, ← hev _]
                    · cases hcl' : clauseToAC0Lits C' with
                      | nil => simp [g', hcl']
                      | cons a as =>
                          have ha' := allLits_clauseToAC0Lits C'
                          rw [hcl'] at ha'
                          simp [g', hcl', ha']
            cases isOr
            · obtain ⟨ψ', h1, h2⟩ := hc_and (c :: t) hall
              exact ⟨ψ', h1, h2.trans (by rw [hc1])⟩
            · have hall_neg : R21AC0Formula.allLits
                  (R21AC0Formula.negFormList (c :: t)) = true := by
                rw [R21AC0Formula.allLits, List.all_eq_true]
                intro a ha
                rw [R21AC0Formula.negFormList_eq_map, List.mem_map] at ha
                obtain ⟨b, hb, rfl⟩ := ha
                obtain ⟨i, pos, rfl⟩ := R21AC0Formula.eq_lit_of_mem_allLits hall hb
                simp [R21AC0Formula.isLit]
              obtain ⟨ψ', h1, h2⟩ := hc_and _ hall_neg
              refine ⟨ψ'.negForm, fun x => ?_,
                by rw [R21AC0Formula.gate1Count_negForm]; exact h2.trans (by rw [hc1])⟩
              rw [R21AC0Formula.eval_negForm, h1 x]
              simp only [restrictEval]
              have hev := R21AC0Formula.eval_negForm (.gate true (c :: t)) (fillRestr ρ x)
              simp only [R21AC0Formula.negForm_gate, Bool.not_true,
                R21AC0Formula.eval_gate_false] at hev
              rw [hev, Bool.not_not, R21AC0Formula.eval_gate_true]
          · have hlist : ∀ l : List (R21AC0Formula n),
                (∀ a ∈ l, ∃ g' : R21AC0Formula n,
                  (∀ x, g'.eval x = restrictEval a.eval ρ x) ∧ g'.gate1Count ≤ a.gate1Count) →
                ∃ ψs : List (R21AC0Formula n),
                  (∀ x, (R21AC0Formula.gate isOr ψs).eval x =
                    restrictEval (R21AC0Formula.gate isOr l).eval ρ x) ∧
                  R21AC0Formula.gate1CountList ψs ≤ R21AC0Formula.gate1CountList l ∧
                  (ψs.length = l.length) ∧
                  (R21AC0Formula.allLits ψs = true → l ≠ [] →
                    1 ≤ R21AC0Formula.gate1CountList l) := by
              intro l hl
              induction l with
              | nil =>
                  exact ⟨[], (fun x => by cases isOr <;> simp [restrictEval]),
                    le_rfl, rfl, (fun _ h => absurd rfl h)⟩
              | cons a as ih' =>
                  obtain ⟨g', hg'e, hg'c⟩ := hl a List.mem_cons_self
                  obtain ⟨ψs, hs1, hs2, hlen, hs3⟩ := ih' fun b hb => hl b (List.mem_cons_of_mem _ hb)
                  refine ⟨g' :: ψs, fun x => ?_, ?_, by simp [hlen], fun hall' _ => ?_⟩
                  · have ht := hs1 x
                    cases isOr <;> simp only [R21AC0Formula.eval_gate_true,
                      R21AC0Formula.eval_gate_false, R21AC0Formula.evalAny_cons,
                      R21AC0Formula.evalAll_cons, restrictEval] at ht ⊢ <;>
                      rw [hg'e x, show restrictEval a.eval ρ x = a.eval (fillRestr ρ x) from rfl, ht]
                  · simp only [R21AC0Formula.gate1CountList_cons]
                    exact Nat.add_le_add hg'c hs2
                  · have hlit_g' : g'.isLit = true :=
                      List.all_eq_true.mp hall' g' List.mem_cons_self
                    have hg1 : g'.gate1Count = 1 := by
                      cases g' with
                      | lit _ _ => simp
                      | gate _ _ => simp [R21AC0Formula.isLit] at hlit_g'
                    simp only [R21AC0Formula.gate1CountList_cons]
                    omega
            obtain ⟨ψs, hψse, hψsc, hlen, hψs1⟩ := hlist (c :: t) ihg
            refine ⟨.gate isOr ψs, hψse, ?_⟩
            cases ψs with
            | nil => simp at hlen
            | cons p ps =>
                simp only [R21AC0Formula.gate1Count_gate_cons]
                split_ifs with hpall
                · rw [← R21AC0Formula.gate1CountList_cons]; exact hψs1 hpall (by simp)
                · simp_rw [← R21AC0Formula.gate1CountList_cons]; exact hψsc
  obtain ⟨φ', hφ'e, hφ'c⟩ := hres φ
  have hev : ∀ x, φ'.eval x = restrictEval f ρ x := fun x =>
    (hφ'e x).trans (by simp [restrictEval, he])
  exact (ac0Gate1SizeGeneral_le hev).trans (hφ'c.trans hsz.le)

/-- **General `Lemma 17` and Unconditional All-`p ∈ (0, 1]` `Corollary 19` (`F_gen`):**
1. `𝔼[L(f ↾ R_{1/2})] ≤ F_gen(f)`;
2. `𝔼[F_gen(f ↾ R_p)] ≤ 4 · 10⁹ p² (log(1 / (2 p)) + 2)² F_gen(f) + 2` for ALL `p ∈ (0, 1]`. -/
theorem rossman21_lemma17_and_cor19_general {n : Nat} (f : (Fin n → Bool) → Bool) :
    restrExpect (1 / 2) (fun ρ => (ac0LeafSize (restrictEval f ρ) : ℝ)) ≤
        (ac0Gate1SizeGeneral f : ℝ) ∧
      ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        restrExpect p (fun ρ => (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ)) ≤
          4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
            (ac0Gate1SizeGeneral f : ℝ) + 2 := by
  have hlem17 := rossman21_lemma17_general f
  refine ⟨hlem17, fun {p} hp0 hp1 => ?_⟩
  by_cases hp_half : p ≤ 1 / 2
  · have hp_eq : p = (1 / 2) * (2 * p) := by ring
    have hcomp : restrExpect p (fun τ => (ac0Gate1SizeGeneral (restrictEval f τ) : ℝ)) =
        restrExpect (1 / 2) (fun σ =>
          restrExpect (2 * p) (fun δ =>
            (ac0Gate1SizeGeneral (restrictEval (restrictEval f σ) δ) : ℝ))) := by
      conv_lhs => rw [hp_eq, restrExpect_refineRestr]
      apply Finset.sum_congr rfl; intro σ _
      congr 1; apply Finset.sum_congr rfl; intro δ _
      dsimp only; rw [restrictEval_refineRestr]
    rw [hcomp]
    let C : ℝ := 4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2
    have hC_eq : (10 ^ 9 : ℝ) * (2 * p) ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 = C := by
      dsimp only [C]; ring
    have hσ : ∀ σ : Restriction n,
        restrExpect (2 * p) (fun δ =>
          (ac0Gate1SizeGeneral (restrictEval (restrictEval f σ) δ) : ℝ)) ≤
          C * (ac0LeafSize (restrictEval f σ) : ℝ) + 2 := by
      intro σ
      have hm : restrExpect (2 * p) (fun δ =>
          (ac0Gate1SizeGeneral (restrictEval (restrictEval f σ) δ) : ℝ)) ≤
          restrExpect (2 * p) (fun δ =>
            (minLeafSize (restrictEval (restrictEval f σ) δ) : ℝ)) := by
        apply restrExpect_mono (by linarith) (by linarith)
        intro δ
        exact_mod_cast (ac0Gate1SizeGeneral_hierarchies
          (restrictEval (restrictEval f σ) δ)).2
      have hhas := hastad98_quadratic_shrinkage_minLeafSize (restrictEval f σ) (p := 2 * p)
        (by linarith) (by linarith)
      rw [hC_eq, ← ac0LeafSize_eq_minLeafSize] at hhas
      exact hm.trans hhas
    have h1 : restrExpect (1 / 2) (fun σ =>
        restrExpect (2 * p) (fun δ =>
          (ac0Gate1SizeGeneral (restrictEval (restrictEval f σ) δ) : ℝ))) ≤
        C * restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ)) + 2 := by
      calc restrExpect (1 / 2) (fun σ =>
            restrExpect (2 * p) (fun δ =>
              (ac0Gate1SizeGeneral (restrictEval (restrictEval f σ) δ) : ℝ)))
          ≤ restrExpect (1 / 2) (fun σ => C * (ac0LeafSize (restrictEval f σ) : ℝ) + 2) :=
            restrExpect_mono (by norm_num) (by norm_num) hσ
        _ = C * restrExpect (1 / 2) (fun σ => (ac0LeafSize (restrictEval f σ) : ℝ)) + 2 := by
            rw [restrExpect_add, restrExpect_const_mul, restrExpect_const]
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    exact h1.trans (by linarith [mul_le_mul_of_nonneg_left hlem17 hC_nn])
  · have hp_gt : 1 / 2 < p := lt_of_not_ge hp_half
    have hexp_lt : Real.exp (-1) < 1 / 2 := by
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr he2
    have hdiv_ge : Real.exp (-1) < 1 / (2 * p) := by
      have hge12 : 1 / 2 ≤ 1 / (2 * p) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      exact hexp_lt.trans_le hge12
    have hlog_ge : -1 < Real.log (1 / (2 * p)) := by
      rw [← Real.log_exp (-1)]
      exact Real.log_lt_log (Real.exp_pos _) hdiv_ge
    have hlog_sq : 1 ≤ (Real.log (1 / (2 * p)) + 2) ^ 2 := by nlinarith
    have hp2 : 1 ≤ 4 * p ^ 2 := by nlinarith
    have hcoef : (1 : ℝ) ≤ 4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 := by
      have : (1 : ℝ) ≤ 4 * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 := by nlinarith
      nlinarith
    have hpt : ∀ ρ : Restriction n,
        (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ) ≤ (ac0Gate1SizeGeneral f : ℝ) :=
      fun ρ => by exact_mod_cast ac0Gate1SizeGeneral_restrict_le f ρ
    have hmono := (restrExpect_mono hp0.le hp1 hpt).trans (by rw [restrExpect_const])
    have hF_nn : (0 : ℝ) ≤ (ac0Gate1SizeGeneral f : ℝ) := Nat.cast_nonneg _
    have hmul : (ac0Gate1SizeGeneral f : ℝ) ≤
        4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
          (ac0Gate1SizeGeneral f : ℝ) + 2 := by
      nlinarith
    exact hmono.trans hmul

end PNP.R21AC0FormulaShrinkageTheorem
