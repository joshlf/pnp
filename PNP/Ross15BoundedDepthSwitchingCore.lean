/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PNP.Ross15PartitionRestrictionCore

/-!
# Bounded-Depth Formula Conditional Switching & Inductive Tail Bound (Rossman, Sections 3–4)

This module formalizes the core bounded-depth switching argument of Benjamin Rossman, *The Average
Sensitivity of Bounded-Depth Formulas*, ECCC TR15-143 (2015), *FOCS* 2015
(`doi:10.1109/focs.2015.33`), *Computational Complexity* 27(2):209–223 (2018)
(`doi:10.1007/s00037-017-0156-0`), covering Lemma 9, the infinite-series constant `C < 7.85`,
and Theorem 10.

## Main Results

1. **Conditional Switching Lemma (`Section 1`, Lemma 9):**
   - `dtDepth_restrictBool_le_of_restrExtends`: refining a restriction never increases `dtDepth`.
   - `lemma9_cond_switching`: conditioned on `stopTime G ω Φ ∈ S` (`1 ≤ Φ.depth`), for any grid
     threshold `q'` with `q' ≤ α * q` on `S` (`α ∈ [0, 1]`),
     `Pr[q(Φ) ∈ S ∧ t ≤ DTdepth(Φ|_{R_{q'}})] ≤ ((16 / 45) * α)^t * Pr[q(Φ) ∈ S]`,
     and `lemma9_cond_switching_exp` with base `α / exp 1`.
   - `lemma9_self_switching_le` and `lemma9_switching_fixed_ge` covering both `R_{q(Φ)}` and
     `R_{max(p, q(Φ))}` without uniform-grid artifacts.
2. **Exact Infinite-Series Constant `C < 7.85` (`Section 2`):**
   - `bExpTerm`, `cExpTerm`, `bExpArg_pos`, `cExpArg_pos`, `summable_ross15Series`, and
     `C_ross15 := 1 + ∑' i, (bExpTerm i + ∑' j, cExpTerm i j)`.
   - Formally proved rational enclosure `(782 / 100 : ℝ) < C_ross15` and `C_ross15 < 785 / 100`
     via exact finite Taylor lower/upper envelopes, together with `Real.exp (Real.exp (-1)) < C_ross15`.
3. **Inductive Tail Bound on `q(Φ)` (`Section 3`, Theorem 10):**
   - `ross15_theorem10_tail_bound`: for every `d ≥ 1`, every formula `Φ` with `1 ≤ Φ.depth ≤ d + 1`
     (without requiring layered children), every `PartitionGrid G` covering `Q_{Φ.depth}`, and
     every `ℓ > 0`,
     `Pr[q(Φ) ≤ 1 / (45^{d+1} * ℓ)] ≤ Φ.size * C_ross15^d / exp(exp(-2) * d * ℓ^{1/d})`.
   - Refinement invariance (`gridProb_proj`, `stopTime_proj`) allows arbitrary irrational `α_m`
     thresholds to be adjoined transiently inside each inductive step via `PartitionGrid.refine`.
-/

set_option autoImplicit false

namespace PNP.Ross15BoundedDepthSwitchingCore

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Rossman19CriticalityCore
open PNP.Ross15PartitionRestrictionCore

/-! ## Section 1: Conditional Switching Lemma (Rossman Lemma 9) -/

/-- Refining a restriction (`restrExtends ρ₁ ρ₂`) cannot increase decision-tree depth `dtDepth`. -/
theorem dtDepth_restrictBool_le_of_restrExtends {n : ℕ} (f : (Fin n → Bool) → Bool)
    {ρ₁ ρ₂ : Restriction n} (hext : restrExtends ρ₁ ρ₂) :
    dtDepth (restrictBool f ρ₂) ≤ dtDepth (restrictBool f ρ₁) := by
  obtain ⟨t, _, ht_eval, ht_dep⟩ := exists_dtree_of_dtDepth (restrictBool f ρ₁)
  have hcomp : ∀ y : Fin n → Bool, completeAssign ρ₁ (completeAssign ρ₂ y) = completeAssign ρ₂ y := by
    intro y
    funext i
    cases h1 : ρ₁ i with
    | none => simp [completeAssign, h1]
    | some b => simp [completeAssign, h1, hext i b h1]
  have hev : (t.restrict ρ₂).eval = restrictBool f ρ₂ := by
    funext y
    rw [DTree.eval_restrict, ht_eval, restrictBool, restrictBool, hcomp y]
  exact (dtDepth_le_of_eval hev).trans ((DTree.depth_restrict_le ρ₂ t).trans ht_dep)

/-- A `Lit n` restricted by `ρ` has `dtDepth ≤ 1`. -/
theorem dtDepth_restrictBool_lit_le_one {n : ℕ} (l : Lit n) (ρ : Restriction n) :
    dtDepth (restrictBool (fun x => l.eval x) ρ) ≤ 1 := by
  let t : DTree n := .branch l.var (.leaf (!l.pos)) (.leaf l.pos)
  let t' : DTree n := t.restrict ρ
  have hev : t'.eval = restrictBool (fun x => l.eval x) ρ := by
    funext y
    rw [DTree.eval_restrict]
    dsimp only [t, DTree.eval, restrictBool, Lit.eval]
    cases l.pos <;> cases completeAssign ρ y l.var <;> rfl
  have hdep : t'.depth ≤ 1 := (DTree.depth_restrict_le ρ t).trans (by simp [t, DTree.depth])
  exact (dtDepth_le_of_eval hev).trans hdep

/-- Any depth-0 `UBFormula n` has restricted decision-tree depth at most `1`. -/
theorem dtDepth_restrictBool_le_one_of_depth_zero {n : ℕ} {Φ : UBFormula n} (h0 : Φ.depth = 0)
    (ρ : Restriction n) : dtDepth (restrictBool Φ.eval ρ) ≤ 1 := by
  cases Φ with
  | const b =>
      have h0' : dtDepth (restrictBool (UBFormula.const b : UBFormula n).eval ρ) = 0 :=
        (dtDepth_eq_zero_iff _).mpr ⟨b, fun _ => rfl⟩
      omega
  | lit l =>
      simpa [UBFormula.eval] using dtDepth_restrictBool_lit_le_one l ρ
  | andList _ => simp [UBFormula.depth] at h0
  | orList _ => simp [UBFormula.depth] at h0

/-- Flatten a list of DNFs into a single DNF computing the list disjunction (`List.any`). -/
private theorem eval_flatten_dnf {n : ℕ} (Fs : List (DNF n)) (x : Fin n → Bool) :
    DNF.eval Fs.flatten x = Fs.any (fun F => F.eval x) := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
      simp only [List.flatten_cons, DNF.eval, List.any_append, List.any_cons] at ih ⊢
      rw [ih]

/-- Flatten a list of CNFs into a single CNF computing the list conjunction (`List.all`). -/
private theorem eval_flatten_cnf {n : ℕ} (Fs : List (CNF n)) (x : Fin n → Bool) :
    CNF.eval Fs.flatten x = Fs.all (fun F => F.eval x) := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
      simp only [List.flatten_cons, CNF.eval, List.all_append, List.all_cons] at ih ⊢
      rw [ih]

/-- Construct a `WidthBase n` of width `≤ k` matching `Φ.eval (completeAssign ρ ·)` whenever
every child `ψ` of gate `Φ` satisfies `dtDepth (restrictBool ψ.eval ρ) ≤ k`. -/
private theorem exists_widthBase_of_children_dtDepth {n k : ℕ} (Φ : UBFormula n)
    (hdep : 1 ≤ Φ.depth) (ρ : Restriction n)
    (hch : ∀ ψ, (∃ cs, (Φ = .andList cs ∨ Φ = .orList cs) ∧ ψ ∈ cs) →
      dtDepth (restrictBool ψ.eval ρ) ≤ k) :
    ∃ b : WidthBase n, b.hasWidth k ∧
      ∀ y : Fin n → Bool, b.eval y = restrictBool Φ.eval ρ y := by
  classical
  cases Φ with
  | const _ | lit _ => simp [UBFormula.depth] at hdep
  | orList cs =>
      let treeOf : UBFormula n → DTree n := fun ψ =>
        Classical.choose (exists_dtree_of_dtDepth (restrictBool ψ.eval ρ))
      have htree_spec : ∀ ψ ∈ cs,
          (treeOf ψ).eval = restrictBool ψ.eval ρ ∧ (treeOf ψ).depth ≤ k := by
        intro ψ hψ
        have hsp := Classical.choose_spec (exists_dtree_of_dtDepth (restrictBool ψ.eval ρ))
        exact ⟨hsp.2.1, hsp.2.2.trans (hch ψ ⟨cs, Or.inr rfl, hψ⟩)⟩
      let F : DNF n := (cs.map (fun ψ => dtreeToDNF (treeOf ψ))).flatten
      refine ⟨WidthBase.dnf F, ?_, ?_⟩
      · intro T hT
        obtain ⟨D, hD, hTD⟩ := List.mem_flatten.mp hT
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hD
        exact (dtreeToDNF_hasWidth (treeOf ψ) T hTD).trans (htree_spec ψ hψ).2
      · intro y
        dsimp only [WidthBase.eval, F]
        rw [eval_flatten_dnf, List.any_map]
        simp only [restrictBool, UBFormula.eval, UBFormula.evalAny_eq_any]
        have hcong : ∀ ψ ∈ cs, (dtreeToDNF (treeOf ψ)).eval y = ψ.eval (completeAssign ρ y) := by
          intro ψ hψ
          rw [eval_dtreeToDNF, (htree_spec ψ hψ).1]
          rfl
        have hcongr_any : ∀ l : List (UBFormula n),
            (∀ ψ ∈ l, (dtreeToDNF (treeOf ψ)).eval y = ψ.eval (completeAssign ρ y)) →
            l.any (fun ψ => (dtreeToDNF (treeOf ψ)).eval y) =
              l.any (fun ψ => ψ.eval (completeAssign ρ y)) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons ψ₀ ψs ih =>
              simp only [List.any_cons]
              rw [hl ψ₀ List.mem_cons_self,
                ih (fun ψ hψ => hl ψ (List.mem_cons_of_mem ψ₀ hψ))]
        exact hcongr_any cs hcong
  | andList cs =>
      let treeOf : UBFormula n → DTree n := fun ψ =>
        Classical.choose (exists_dtree_of_dtDepth (restrictBool ψ.eval ρ))
      have htree_spec : ∀ ψ ∈ cs,
          (treeOf ψ).eval = restrictBool ψ.eval ρ ∧ (treeOf ψ).depth ≤ k := by
        intro ψ hψ
        have hsp := Classical.choose_spec (exists_dtree_of_dtDepth (restrictBool ψ.eval ρ))
        exact ⟨hsp.2.1, hsp.2.2.trans (hch ψ ⟨cs, Or.inl rfl, hψ⟩)⟩
      let C : CNF n := (cs.map (fun ψ => dtreeToCNF (treeOf ψ))).flatten
      refine ⟨WidthBase.cnf C, ?_, ?_⟩
      · intro cl hcl
        obtain ⟨C₀, hC₀, hclC⟩ := List.mem_flatten.mp hcl
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hC₀
        exact (dtreeToCNF_hasWidth (treeOf ψ) cl hclC).trans (htree_spec ψ hψ).2
      · intro y
        dsimp only [WidthBase.eval, C]
        rw [eval_flatten_cnf, List.all_map]
        simp only [restrictBool, UBFormula.eval, UBFormula.evalAll_eq_all]
        have hcong : ∀ ψ ∈ cs, (dtreeToCNF (treeOf ψ)).eval y = ψ.eval (completeAssign ρ y) := by
          intro ψ hψ
          rw [eval_dtreeToCNF, (htree_spec ψ hψ).1]
          rfl
        have hcongr_all : ∀ l : List (UBFormula n),
            (∀ ψ ∈ l, (dtreeToCNF (treeOf ψ)).eval y = ψ.eval (completeAssign ρ y)) →
            l.all (fun ψ => (dtreeToCNF (treeOf ψ)).eval y) =
              l.all (fun ψ => ψ.eval (completeAssign ρ y)) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons ψ₀ ψs ih =>
              simp only [List.all_cons]
              rw [hl ψ₀ List.mem_cons_self,
                ih (fun ψ hψ => hl ψ (List.mem_cons_of_mem ψ₀ hψ))]
        exact hcongr_all cs hcong

/-- **Lemma 9 (Rossman Conditional Switching Lemma on Exact Non-Uniform Partition Grids):**
For any gate formula `Φ` (`1 ≤ Φ.depth`), grid `G` covering `Q_{Φ.depth}`, subset `S ⊆ Q_{Φ.depth}`,
grid point `q'` with `0 ≤ q' ≤ α * q` for every `q ∈ S` (`α ∈ [0, 1]`), and depth threshold `t : ℕ`,
`Pr[stopTime G ω Φ ∈ S ∧ t ≤ dtDepth(Φ|_{R_{q'}})] ≤ ((16 / 45) * α)^t * Pr[stopTime G ω Φ ∈ S]`. -/
theorem lemma9_cond_switching (G : PartitionGrid) {n : ℕ} (Φ : UBFormula n)
    (hdep : 1 ≤ Φ.depth)
    (hQ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts)
    {q' α : ℝ} (hq0 : 0 ≤ q') (hq' : q' ∈ Set.range G.pts)
    (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S : Finset ℚ) (hS_sub : S ⊆ rationalThresholds n Φ.depth)
    (hS_le : ∀ q ∈ S, q' ≤ α * (q : ℝ)) (t : ℕ) :
    gridProb G (fun ω => stopTime G ω Φ ∈ S ∧
        t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) ≤
      ((16 / 45 : ℝ) * α) ^ t * gridProb G (fun ω => stopTime G ω Φ ∈ S) := by
  classical
  -- Partition `stopTime ∈ S` by `(p, k) ∈ PK`, then partition each `(p, k)` fiber by `ρ`.
  let PK : Finset (ℚ × ℕ) :=
    (rationalThresholds n (Φ.depth - 1) ×ˢ Finset.Icc 1 (max 1 n)).filter
      (fun pk => pk.1 / ((cSw * pk.2 : ℕ) : ℚ) ∈ S)
  have hmem_PK : ∀ ω : GridSample G n, stopTime G ω Φ ∈ S →
      (stopMinP G ω Φ, stopMaxK G ω Φ) ∈ PK := by
    intro ω hS
    have hp_mem : stopMinP G ω Φ ∈ rationalThresholds n (Φ.depth - 1) := by
      cases Φ with
      | const _ | lit _ => simp [UBFormula.depth] at hdep
      | andList cs =>
          simp only [UBFormula.depth, Nat.add_sub_cancel_left]
          by_cases hcs : cs = []
          · subst hcs; simp [stopMinP, ratListMin, one_mem_rationalThresholds]
          · have hne : (cs.map (stopTime G ω)) ≠ [] := by simp [hcs]
            obtain ⟨c', hc', heq⟩ := List.mem_map.mp (ratListMin_mem hne)
            have hq := stopTime_mem_rationalThresholds G ω c'
            dsimp only [stopMinP]; rw [← heq]
            exact rationalThresholds_mono n (UBFormula.depth_le_depthMax hc') hq
      | orList cs =>
          simp only [UBFormula.depth, Nat.add_sub_cancel_left]
          by_cases hcs : cs = []
          · subst hcs; simp [stopMinP, ratListMin, one_mem_rationalThresholds]
          · have hne : (cs.map (stopTime G ω)) ≠ [] := by simp [hcs]
            obtain ⟨c', hc', heq⟩ := List.mem_map.mp (ratListMin_mem hne)
            have hq := stopTime_mem_rationalThresholds G ω c'
            dsimp only [stopMinP]; rw [← heq]
            exact rationalThresholds_mono n (UBFormula.depth_le_depthMax hc') hq
    have hk_mem : stopMaxK G ω Φ ∈ Finset.Icc 1 (max 1 n) :=
      Finset.mem_Icc.mpr (stopMaxK_bounds G ω Φ)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp_mem, hk_mem⟩, ?_⟩
    rwa [← stopTime_eq_div G ω Φ hdep]
  have hLHS_fib :
      gridProb G (fun ω => stopTime G ω Φ ∈ S ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) =
        ∑ pk ∈ PK, gridProb G (fun ω =>
          (stopMinP G ω Φ, stopMaxK G ω Φ) = pk ∧
          stopTime G ω Φ ∈ S ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) :=
    gridProb_fiberwise PK (fun ω => (stopMinP G ω Φ, stopMaxK G ω Φ)) _ (fun ω h => hmem_PK ω h.1)
  have hRHS_fib :
      gridProb G (fun ω => stopTime G ω Φ ∈ S) =
        ∑ pk ∈ PK, gridProb G (fun ω =>
          (stopMinP G ω Φ, stopMaxK G ω Φ) = pk ∧ stopTime G ω Φ ∈ S) :=
    gridProb_fiberwise PK (fun ω => (stopMinP G ω Φ, stopMaxK G ω Φ)) _ (fun ω h => hmem_PK ω h)
  rw [hLHS_fib, hRHS_fib, Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨p, k⟩ hpk
  obtain ⟨hpk_prod, hq_S⟩ := Finset.mem_filter.mp hpk
  obtain ⟨hp_sub, hk_icc⟩ := Finset.mem_product.mp hpk_prod
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk_icc
  have hp_mem : p ∈ rationalThresholds n Φ.depth :=
    rationalThresholds_mono n (Nat.sub_le Φ.depth 1) hp_sub
  have hp_pos_q : 0 < p := (rationalThresholds_pos_le_one n Φ.depth hp_mem).1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_q
  have hp_range : (p : ℝ) ∈ Set.range G.pts := hQ p hp_mem
  let q : ℚ := p / ((cSw * k : ℕ) : ℚ)
  have hqp_real : q' ≤ (p : ℝ) := by
    have hq_le : q' ≤ α * (q : ℝ) := hS_le q hq_S
    have hden : (1 : ℝ) ≤ (cSw : ℝ) * (k : ℝ) := by
      exact_mod_cast (show 1 ≤ cSw * k by simp [cSw]; omega)
    have hq_pos : 0 ≤ (q : ℝ) := by
      dsimp only [q]; push_cast; positivity
    have hqp_sub : (q : ℝ) ≤ (p : ℝ) := by
      dsimp only [q]; push_cast
      exact div_le_self hp_pos.le hden
    calc
      q' ≤ α * (q : ℝ) := hq_le
      _ ≤ 1 * (q : ℝ) := mul_le_mul_of_nonneg_right hα1 hq_pos
      _ = (q : ℝ) := one_mul _
      _ ≤ (p : ℝ) := hqp_sub
  -- Partition `(p, k)` fiber over `ρ : Restriction n`.
  let E_cond : GridSample G n → Prop := fun ω =>
    (stopMinP G ω Φ, stopMaxK G ω Φ) = (p, k) ∧ stopTime G ω Φ ∈ S ∧
      t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))
  let E_base : GridSample G n → Prop := fun ω =>
    (stopMinP G ω Φ, stopMaxK G ω Φ) = (p, k) ∧ stopTime G ω Φ ∈ S
  rw [gridProb_fiberwise (Finset.univ : Finset (Restriction n))
      (fun ω => gridRestrict G ω (p : ℝ)) E_cond (fun _ _ => Finset.mem_univ _),
    gridProb_fiberwise (Finset.univ : Finset (Restriction n))
      (fun ω => gridRestrict G ω (p : ℝ)) E_base (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ _
  -- Check whether `{R_p = ρ ∧ stopMinP = p ∧ stopMaxK = k}` is nonempty.
  let P_out : GridSample G n → Prop := fun ω => stopMinP G ω Φ = p ∧ stopMaxK G ω Φ = k
  have hP_inv : ∀ ω ω' : GridSample G n,
      (∀ i, ρ i ≠ none → ω'.1 i = ω.1 i ∧ ω'.2 i = ω.2 i) →
      (∀ i, ρ i = none → G.upper (ω'.2 i) ≤ (p : ℝ)) →
      gridRestrict G ω (p : ℝ) = ρ → (P_out ω ↔ P_out ω') :=
    fun ω ω' ha hf hr => stopTriple_invariant_under_free_resample G Φ hdep p ρ k ω ω' ha hf hr
  have hrew1 :
      gridProb G (fun ω => gridRestrict G ω (p : ℝ) = ρ ∧ E_cond ω) =
        gridProb G (fun ω => gridRestrict G ω (p : ℝ) = ρ ∧ P_out ω ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) := by
    congr 1; funext ω
    apply propext
    constructor
    · rintro ⟨hR, hpk_eq, _, ht⟩
      have h1 := congrArg Prod.fst hpk_eq
      have h2 := congrArg Prod.snd hpk_eq
      exact ⟨hR, ⟨h1, h2⟩, ht⟩
    · rintro ⟨hR, ⟨h1, h2⟩, ht⟩
      have hpk_eq : (stopMinP G ω Φ, stopMaxK G ω Φ) = (p, k) := Prod.ext h1 h2
      have hst : stopTime G ω Φ ∈ S := by
        rw [stopTime_eq_div G ω Φ hdep, h1, h2]
        exact hq_S
      exact ⟨hR, hpk_eq, hst, ht⟩
  have hrew2 :
      gridProb G (fun ω => gridRestrict G ω (p : ℝ) = ρ ∧ E_base ω) =
        gridProb G (fun ω => gridRestrict G ω (p : ℝ) = ρ ∧ P_out ω) := by
    congr 1; funext ω
    apply propext
    constructor
    · rintro ⟨hR, hpk_eq, _⟩
      exact ⟨hR, congrArg Prod.fst hpk_eq, congrArg Prod.snd hpk_eq⟩
    · rintro ⟨hR, h1, h2⟩
      have hst : stopTime G ω Φ ∈ S := by
        rw [stopTime_eq_div G ω Φ hdep, h1, h2]
        exact hq_S
      exact ⟨hR, Prod.ext h1 h2, hst⟩
  rw [hrew1, hrew2, gridProb_cond_refine G hp_pos hp_range hq0 hqp_real hq' ρ P_out hP_inv
    (fun ρ' => t ≤ dtDepth (restrictBool Φ.eval ρ'))]
  rw [mul_comm (gridProb G _)]
  by_cases hex : ∃ ω : GridSample G n, gridRestrict G ω (p : ℝ) = ρ ∧ P_out ω
  · obtain ⟨ω₀, hR₀, ⟨hp₀, hk₀⟩⟩ := hex
    have hch : ∀ ψ, (∃ cs, (Φ = .andList cs ∨ Φ = .orList cs) ∧ ψ ∈ cs) →
        dtDepth (restrictBool ψ.eval ρ) ≤ k := by
      rintro ψ ⟨cs, hcs, hψ⟩
      cases hcs with
      | inl heq =>
          subst heq
          have hp_eq : ratListMin (cs.map (stopTime G ω₀)) = p := hp₀
          have hk_eq : max 1 (natListMax (cs.map (fun ψ' =>
              dtDepth (restrictBool ψ'.eval ρ)))) = k := by
            simpa [stopMaxK, hp_eq, hR₀] using hk₀
          have hle_max : dtDepth (restrictBool ψ.eval ρ) ≤
              natListMax (cs.map (fun ψ' => dtDepth (restrictBool ψ'.eval ρ))) :=
            le_natListMax_of_mem (List.mem_map_of_mem hψ)
          exact hle_max.trans ((le_max_right 1 _).trans hk_eq.le)
      | inr heq =>
          subst heq
          have hp_eq : ratListMin (cs.map (stopTime G ω₀)) = p := hp₀
          have hk_eq : max 1 (natListMax (cs.map (fun ψ' =>
              dtDepth (restrictBool ψ'.eval ρ)))) = k := by
            simpa [stopMaxK, hp_eq, hR₀] using hk₀
          have hle_max : dtDepth (restrictBool ψ.eval ρ) ≤
              natListMax (cs.map (fun ψ' => dtDepth (restrictBool ψ'.eval ρ))) :=
            le_natListMax_of_mem (List.mem_map_of_mem hψ)
          exact hle_max.trans ((le_max_right 1 _).trans hk_eq.le)
    obtain ⟨b, hbw, hbev⟩ := exists_widthBase_of_children_dtDepth Φ hdep ρ hch
    have hcdt_ge : ∀ θ : Restriction n,
        dtDepth (restrictBool Φ.eval (refineRestr ρ θ)) ≤ (b.cdt θ).depth := by
      intro θ
      have heval : (b.cdt θ).eval = restrictBool Φ.eval (refineRestr ρ θ) := by
        funext y
        rw [WidthBase.eval_cdt, hbev (completeAssign θ y), restrictBool, restrictBool,
          completeAssign_refineRestr]
      exact dtDepth_le_of_eval heval
    have hr0 : 0 ≤ q' / (p : ℝ) := div_nonneg hq0 hp_pos.le
    have hr_bound : q' / (p : ℝ) ≤ α / ((cSw : ℝ) * (k : ℝ)) := by
      have hq_real : (q : ℝ) = (p : ℝ) / ((cSw : ℝ) * (k : ℝ)) := by
        dsimp only [q]; push_cast; rfl
      have hq_le : q' ≤ α * ((p : ℝ) / ((cSw : ℝ) * (k : ℝ))) := by
        simpa [hq_real] using hS_le q hq_S
      rw [div_le_iff₀ hp_pos]
      linarith [show α * ((p : ℝ) / ((cSw : ℝ) * (k : ℝ))) =
          (α / ((cSw : ℝ) * (k : ℝ))) * (p : ℝ) by ring]
    have hr1 : q' / (p : ℝ) ≤ 1 / 2 := by
      have hck : (45 : ℝ) ≤ (cSw : ℝ) * (k : ℝ) := by
        have : 45 ≤ cSw * k := by simp [cSw]; omega
        exact_mod_cast this
      have h1 : α / ((cSw : ℝ) * (k : ℝ)) ≤ 1 / 45 :=
        div_le_div₀ zero_le_one hα1 (by norm_num) hck
      linarith
    have hmono :
        restrictProb (q' / (p : ℝ)) (fun θ => t ≤ dtDepth (restrictBool Φ.eval (refineRestr ρ θ))) ≤
          restrictProb (q' / (p : ℝ)) (fun θ => t ≤ (b.cdt θ).depth) :=
      restrictProb_mono hr0 (by linarith : q' / (p : ℝ) ≤ 1) (fun θ hθ => hθ.trans (hcdt_ge θ))
    have hsw :
        restrictProb (q' / (p : ℝ)) (fun θ => t ≤ (b.cdt θ).depth) ≤
          (16 * (k : ℝ) * (q' / (p : ℝ))) ^ t := by
      classical
      unfold restrictProb
      refine le_trans (le_of_eq ?_) (widthBase_switching_rp b hbw hr0 hr1)
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro θ _
      dsimp only
      by_cases hθ : t ≤ (b.cdt θ).depth <;> simp [hθ]
    have hbase : 16 * (k : ℝ) * (q' / (p : ℝ)) ≤ (16 / 45 : ℝ) * α := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hck_pos : (0 : ℝ) < (cSw : ℝ) * (k : ℝ) := by simp [cSw]; positivity
      calc
        16 * (k : ℝ) * (q' / (p : ℝ))
            ≤ 16 * (k : ℝ) * (α / ((cSw : ℝ) * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hr_bound (by positivity)
        _ = (16 / (cSw : ℝ)) * α := by field_simp [ne_of_gt hk_pos]
        _ = (16 / 45 : ℝ) * α := by simp [cSw]
    have hpow_le : (16 * (k : ℝ) * (q' / (p : ℝ))) ^ t ≤ ((16 / 45 : ℝ) * α) ^ t :=
      pow_le_pow_left₀ (by positivity) hbase t
    have hprob_nn : 0 ≤ gridProb G (fun ω => gridRestrict G ω (p : ℝ) = ρ ∧ P_out ω) :=
      gridProb_nonneg G _
    exact mul_le_mul_of_nonneg_right ((hmono.trans hsw).trans hpow_le) hprob_nn
  · have hzero : gridProb G (fun ω => gridRestrict G ω (p : ℝ) = ρ ∧ P_out ω) = 0 := by
      classical
      unfold gridProb
      apply Finset.sum_eq_zero; intro ω _
      have hnot : ¬ (gridRestrict G ω (p : ℝ) = ρ ∧ P_out ω) := fun h => hex ⟨ω, h⟩
      simp [hnot]
    rw [hzero, mul_zero, mul_zero]

/-- **Lemma 9 (Exponential-Base Form):** Replaces `16 / 45` by `1 / exp 1` using
`sixteen_div_45_le_inv_exp`. -/
theorem lemma9_cond_switching_exp (G : PartitionGrid) {n : ℕ} (Φ : UBFormula n)
    (hdep : 1 ≤ Φ.depth)
    (hQ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts)
    {q' α : ℝ} (hq0 : 0 ≤ q') (hq' : q' ∈ Set.range G.pts)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S : Finset ℚ) (hS_sub : S ⊆ rationalThresholds n Φ.depth)
    (hS_le : ∀ q ∈ S, q' ≤ α * (q : ℝ)) (t : ℕ) :
    gridProb G (fun ω => stopTime G ω Φ ∈ S ∧
        t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) ≤
      (α / Real.exp 1) ^ t * gridProb G (fun ω => stopTime G ω Φ ∈ S) := by
  have h := lemma9_cond_switching G Φ hdep hQ hq0 hq' hα0 hα1 S hS_sub hS_le t
  have hbase : (16 / 45 : ℝ) * α ≤ α / Real.exp 1 := by
    calc
      (16 / 45 : ℝ) * α ≤ (Real.exp 1)⁻¹ * α :=
        mul_le_mul_of_nonneg_right sixteen_div_45_le_inv_exp hα0
      _ = α / Real.exp 1 := by ring
  have hpow : ((16 / 45 : ℝ) * α) ^ t ≤ (α / Real.exp 1) ^ t :=
    pow_le_pow_left₀ (by positivity) hbase t
  exact h.trans (mul_le_mul_of_nonneg_right hpow (gridProb_nonneg G _))

/-- **Self-Stopping Switching Corollary (for `B_i`):**
For any `S ⊆ Q_{Φ.depth}`, evaluating at each sample's own `R_{q(Φ)}` gives
`Pr[q(Φ) ∈ S ∧ t ≤ DTdepth(Φ|_{R_{q(Φ)}})] ≤ (16 / 45)^t * Pr[q(Φ) ∈ S]`. -/
theorem lemma9_self_switching_le (G : PartitionGrid) {n : ℕ} (Φ : UBFormula n)
    (hdep : 1 ≤ Φ.depth)
    (hQ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts)
    (S : Finset ℚ) (hS_sub : S ⊆ rationalThresholds n Φ.depth) (t : ℕ) :
    gridProb G (fun ω => stopTime G ω Φ ∈ S ∧
        t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (stopTime G ω Φ : ℝ)))) ≤
      ((16 / 45 : ℝ)) ^ t * gridProb G (fun ω => stopTime G ω Φ ∈ S) := by
  classical
  have hLHS :
      gridProb G (fun ω => stopTime G ω Φ ∈ S ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (stopTime G ω Φ : ℝ)))) =
        ∑ q₀ ∈ S, gridProb G (fun ω => stopTime G ω Φ = q₀ ∧
          stopTime G ω Φ ∈ S ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (stopTime G ω Φ : ℝ)))) :=
    gridProb_fiberwise S (fun ω => stopTime G ω Φ) _ (fun _ h => h.1)
  have hRHS :
      gridProb G (fun ω => stopTime G ω Φ ∈ S) =
        ∑ q₀ ∈ S, gridProb G (fun ω => stopTime G ω Φ = q₀ ∧ stopTime G ω Φ ∈ S) :=
    gridProb_fiberwise S (fun ω => stopTime G ω Φ) _ (fun _ h => h)
  rw [hLHS, hRHS, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q₀ hq₀
  have hq_mem : q₀ ∈ rationalThresholds n Φ.depth := hS_sub hq₀
  have hq_pos : (0 : ℝ) ≤ (q₀ : ℝ) := by
    exact_mod_cast (rationalThresholds_pos_le_one n Φ.depth hq_mem).1.le
  have hrew1 :
      gridProb G (fun ω => stopTime G ω Φ = q₀ ∧ stopTime G ω Φ ∈ S ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (stopTime G ω Φ : ℝ)))) =
        gridProb G (fun ω => stopTime G ω Φ ∈ ({q₀} : Finset ℚ) ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (q₀ : ℝ)))) := by
    congr 1; funext ω; apply propext
    constructor
    · rintro ⟨rfl, _, ht⟩; exact ⟨Finset.mem_singleton_self _, ht⟩
    · rintro ⟨hm, ht⟩
      obtain rfl := Finset.mem_singleton.mp hm
      exact ⟨rfl, hq₀, ht⟩
  have hrew2 :
      gridProb G (fun ω => stopTime G ω Φ = q₀ ∧ stopTime G ω Φ ∈ S) =
        gridProb G (fun ω => stopTime G ω Φ ∈ ({q₀} : Finset ℚ)) := by
    congr 1; funext ω; apply propext
    constructor
    · rintro ⟨rfl, _⟩; exact Finset.mem_singleton_self _
    · intro hm
      obtain rfl := Finset.mem_singleton.mp hm
      exact ⟨rfl, hq₀⟩
  rw [hrew1, hrew2]
  have hc := lemma9_cond_switching G Φ hdep hQ hq_pos (hQ q₀ hq_mem) zero_le_one le_rfl
    {q₀} (Finset.singleton_subset_iff.mpr hq_mem) (fun q hq => by
      obtain rfl := Finset.mem_singleton.mp hq; linarith) t
  simpa using hc

/-- Exponential-base form of `lemma9_self_switching_le`. -/
theorem lemma9_self_switching_le_exp (G : PartitionGrid) {n : ℕ} (Φ : UBFormula n)
    (hdep : 1 ≤ Φ.depth)
    (hQ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts)
    (S : Finset ℚ) (hS_sub : S ⊆ rationalThresholds n Φ.depth) (t : ℕ) :
    gridProb G (fun ω => stopTime G ω Φ ∈ S ∧
        t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω (stopTime G ω Φ : ℝ)))) ≤
      (1 / Real.exp 1) ^ t * gridProb G (fun ω => stopTime G ω Φ ∈ S) := by
  have h := lemma9_self_switching_le G Φ hdep hQ S hS_sub t
  have hpow : ((16 / 45 : ℝ)) ^ t ≤ (1 / Real.exp 1) ^ t := by
    apply pow_le_pow_left₀ (by norm_num)
    simpa [one_div] using sixteen_div_45_le_inv_exp
  exact h.trans (mul_le_mul_of_nonneg_right hpow (gridProb_nonneg G _))

/-- **Fixed-Threshold Above-`q'` Switching Corollary (for Theorems 3, 4 & Parity Correlation):**
Whenever `q' ∈ Set.range G.pts`, `0 ≤ q'`, and `1 ≤ Φ.depth`,
`Pr[q' ≤ stopTime G ω Φ ∧ t ≤ dtDepth(Φ|_{R_{q'}})] ≤ (16 / 45)^t ≤ (1 / exp 1)^t`. -/
theorem lemma9_switching_fixed_ge (G : PartitionGrid) {n : ℕ} (Φ : UBFormula n)
    (hdep : 1 ≤ Φ.depth)
    (hQ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts)
    {q' : ℝ} (hq0 : 0 ≤ q') (hq' : q' ∈ Set.range G.pts) (t : ℕ) :
    gridProb G (fun ω => q' ≤ (stopTime G ω Φ : ℝ) ∧
        t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) ≤
      ((16 / 45 : ℝ)) ^ t ∧
    gridProb G (fun ω => q' ≤ (stopTime G ω Φ : ℝ) ∧
        t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) ≤
      (1 / Real.exp 1) ^ t := by
  let S : Finset ℚ := (rationalThresholds n Φ.depth).filter (fun q : ℚ => q' ≤ (q : ℝ))
  have hsub : S ⊆ rationalThresholds n Φ.depth := Finset.filter_subset _ _
  have hrew :
      gridProb G (fun ω => q' ≤ (stopTime G ω Φ : ℝ) ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) =
        gridProb G (fun ω => stopTime G ω Φ ∈ S ∧
          t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) := by
    congr 1; funext ω; apply propext
    constructor
    · rintro ⟨hqle, ht⟩
      exact ⟨Finset.mem_filter.mpr ⟨stopTime_mem_rationalThresholds G ω Φ, hqle⟩, ht⟩
    · rintro ⟨hm, ht⟩
      exact ⟨(Finset.mem_filter.mp hm).2, ht⟩
  have h1 := lemma9_cond_switching G Φ hdep hQ hq0 hq' zero_le_one le_rfl S hsub
    (fun q hq => by linarith [(Finset.mem_filter.mp hq).2]) t
  simp only [mul_one] at h1
  have hle1 : gridProb G (fun ω => stopTime G ω Φ ∈ S) ≤ 1 := gridProb_le_one G _
  have h2 : gridProb G (fun ω => stopTime G ω Φ ∈ S ∧
      t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) ≤ (16 / 45 : ℝ) ^ t :=
    h1.trans (mul_le_of_le_one_right (by positivity) hle1)
  rw [← hrew] at h2
  have h3 : gridProb G (fun ω => q' ≤ (stopTime G ω Φ : ℝ) ∧
      t ≤ dtDepth (restrictBool Φ.eval (gridRestrict G ω q'))) ≤ (1 / Real.exp 1) ^ t := by
    refine h2.trans (pow_le_pow_left₀ (by norm_num) ?_ t)
    simpa [one_div] using sixteen_div_45_le_inv_exp
  exact ⟨h2, h3⟩

/-! ## Section 2: Infinite-Series Constant `C_ross15 < 7.85` -/

/-- Positive exponent argument `(e^{i - 1} - (i + 1) e^{-2})` for Rossman's `B_i` series. -/
noncomputable def bExpArg (i : ℕ) : ℝ :=
  Real.exp ((i : ℝ) - 1) - ((i : ℝ) + 1) * Real.exp (-2)

/-- Positive exponent argument `((j + 1) e^{i - 1} - (i + j + 2) e^{-2})` for `C_{i,j}`. -/
noncomputable def cExpArg (i j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * Real.exp ((i : ℝ) - 1) - ((i : ℝ) + (j : ℝ) + 2) * Real.exp (-2)

/-- Positivity `e^{-2} ≤ bExpArg i` (hence `0 < bExpArg i`) for all `i : ℕ`. -/
theorem bExpArg_ge_exp_neg_two (i : ℕ) : Real.exp (-2) ≤ bExpArg i := by
  have h1 : ((i : ℝ) + 1) + 1 ≤ Real.exp ((i : ℝ) + 1) := by
    linarith [Real.add_one_le_exp ((i : ℝ) + 1)]
  have hexp_eq : Real.exp ((i : ℝ) - 1) = Real.exp ((i : ℝ) + 1) * Real.exp (-2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos2 : 0 ≤ Real.exp (-2) := (Real.exp_pos _).le
  unfold bExpArg
  rw [hexp_eq]
  nlinarith

/-- Strict positivity `0 < bExpArg i` for all `i : ℕ`. -/
theorem bExpArg_pos (i : ℕ) : 0 < bExpArg i :=
  lt_of_lt_of_le (Real.exp_pos _) (bExpArg_ge_exp_neg_two i)

/-- Strict positivity `0 < cExpArg i j` for all `i j : ℕ`. -/
theorem cExpArg_pos (i j : ℕ) : 0 < cExpArg i j := by
  have h1 : ((i : ℝ) + 2) < Real.exp ((i : ℝ) + 1) := by
    have hne : (i : ℝ) + 1 ≠ 0 := by positivity
    linarith [Real.add_one_lt_exp hne]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hmul : ((j : ℝ) + 1) * ((i : ℝ) + 2) < ((j : ℝ) + 1) * Real.exp ((i : ℝ) + 1) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  have hij : 0 ≤ (i : ℝ) * (j : ℝ) := mul_nonneg hi0 hj0
  have hge : (i : ℝ) + (j : ℝ) + 2 ≤ ((j : ℝ) + 1) * ((i : ℝ) + 2) := by nlinarith
  have hmain : (i : ℝ) + (j : ℝ) + 2 < ((j : ℝ) + 1) * Real.exp ((i : ℝ) + 1) :=
    lt_of_le_of_lt hge hmul
  have hexp_eq : Real.exp ((i : ℝ) - 1) = Real.exp ((i : ℝ) + 1) * Real.exp (-2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos2 : 0 < Real.exp (-2) := Real.exp_pos _
  unfold cExpArg
  rw [hexp_eq]
  nlinarith

/-- Rossman's `i`-th `B_i` series summand `exp(-(e^{i-1} - (i+1)e^{-2}))`. -/
noncomputable def bExpTerm (i : ℕ) : ℝ :=
  Real.exp (-(bExpArg i))

/-- Rossman's `(i, j)`-th `C_{i,j}` series summand `exp(-((j+1)e^{i-1} - (i+j+2)e^{-2}))`. -/
noncomputable def cExpTerm (i j : ℕ) : ℝ :=
  Real.exp (-(cExpArg i j))

/-- Geometric ratio `r_i = exp(-(e^{i-1} - e^{-2}))` governing `j ↦ cExpTerm i j`. -/
noncomputable def cRatio (i : ℕ) : ℝ :=
  Real.exp (-(Real.exp ((i : ℝ) - 1) - Real.exp (-2)))

/-- `0 ≤ cRatio i` and `cRatio i < 1` for all `i : ℕ`. -/
theorem cRatio_bounds (i : ℕ) : 0 < cRatio i ∧ cRatio i < 1 := by
  have h0 : 0 < cRatio i := Real.exp_pos _
  have harg : 0 < Real.exp ((i : ℝ) - 1) - Real.exp (-2) := by
    have hge : (-1 : ℝ) ≤ (i : ℝ) - 1 := by
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hmon : Real.exp (-1) ≤ Real.exp ((i : ℝ) - 1) := Real.exp_le_exp.mpr hge
    have he12 : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hlt : cRatio i < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact ⟨h0, hlt⟩

/-- Factorization `cExpTerm i j = cExpTerm i 0 * (cRatio i) ^ j`. -/
theorem cExpTerm_eq_mul_pow (i j : ℕ) :
    cExpTerm i j = cExpTerm i 0 * (cRatio i) ^ j := by
  unfold cExpTerm cExpArg cRatio
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [Nat.cast_zero, zero_add, one_mul]
  ring

/-- `cExpTerm i` is summable in `j` with exact closed-form `∑' j, cExpTerm i j`. -/
theorem summable_cExpTerm (i : ℕ) : Summable (cExpTerm i) := by
  have h : cExpTerm i = fun j : ℕ => cExpTerm i 0 * (cRatio i) ^ j :=
    funext (cExpTerm_eq_mul_pow i)
  rw [h]
  exact (hasSum_geometric_of_lt_one (cRatio_bounds i).1.le (cRatio_bounds i).2).summable.mul_left
    (cExpTerm i 0)

/-- Closed form of the inner `j`-sum `∑' j, cExpTerm i j = cExpTerm i 0 / (1 - cRatio i)`. -/
theorem tsum_cExpTerm (i : ℕ) :
    ∑' j : ℕ, cExpTerm i j = cExpTerm i 0 / (1 - cRatio i) := by
  have h : (fun j : ℕ => cExpTerm i j) = fun j : ℕ => cExpTerm i 0 * (cRatio i) ^ j :=
    funext (cExpTerm_eq_mul_pow i)
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (cRatio_bounds i).1.le (cRatio_bounds i).2,
    div_eq_mul_inv]

/-- Row sum `rowTerm i = bExpTerm i + ∑' j, cExpTerm i j`. -/
noncomputable def rowTerm (i : ℕ) : ℝ :=
  bExpTerm i + ∑' j : ℕ, cExpTerm i j

/-- Lower bound `exp(-1) ∈ (0.3678, 0.3679)`, `exp(-2) ∈ (0.1353, 0.1354)`,
`exp 1 ∈ (2.71828, 2.71829)`, `exp 2 ∈ (7.389, 7.390)`, `exp 3 ∈ (20.08, 20.10)`. -/
private theorem exp_values_enclosure :
    (3678 / 10000 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 3679 / 10000 ∧
    (1353 / 10000 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 1354 / 10000 ∧
    (271828 / 100000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 271829 / 100000 ∧
    (7389 / 1000 : ℝ) < Real.exp 2 ∧ Real.exp 2 < 7390 / 1000 := by
  have he1_lo : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < 271829 / 100000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hne1_lo : (3678 / 10000 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  have hne1_hi : Real.exp (-1) < 3679 / 10000 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have hexpn2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
    rw [show (-2 : ℝ) = (2 : ℕ) * (-1) by norm_num, Real.exp_nat_mul]
  have he2_lo : (7389 / 1000 : ℝ) < Real.exp 2 := by
    rw [hexp2]
    have hsq : ((271828 / 100000 : ℝ)) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num)
    linarith [show (7389 / 1000 : ℝ) < ((271828 / 100000 : ℝ)) ^ 2 by norm_num]
  have he2_hi : Real.exp 2 < 7390 / 1000 := by
    rw [hexp2]
    have hsq : (Real.exp 1) ^ 2 < ((271829 / 100000 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ he1_hi (Real.exp_pos _).le (by norm_num)
    linarith [show ((271829 / 100000 : ℝ)) ^ 2 < 7390 / 1000 by norm_num]
  have hn2_lo : (1353 / 10000 : ℝ) < Real.exp (-2) := by
    have hne1_tight : (367879 / 1000000 : ℝ) < Real.exp (-1) :=
      lt_trans (by norm_num) Real.exp_neg_one_gt_d9
    rw [hexpn2]
    have hsq : ((367879 / 1000000 : ℝ)) ^ 2 < (Real.exp (-1)) ^ 2 :=
      pow_lt_pow_left₀ hne1_tight (by norm_num) (by norm_num)
    linarith [show (1353 / 10000 : ℝ) < ((367879 / 1000000 : ℝ)) ^ 2 by norm_num]
  have hn2_hi : Real.exp (-2) < 1354 / 10000 := by
    rw [hexpn2]
    have hsq : (Real.exp (-1)) ^ 2 < ((3679 / 10000 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hne1_hi (Real.exp_pos _).le (by norm_num)
    linarith [show ((3679 / 10000 : ℝ)) ^ 2 < 1354 / 10000 by norm_num]
  exact ⟨hne1_lo, hne1_hi, hn2_lo, hn2_hi, he1_lo, he1_hi, he2_lo, he2_hi⟩

/-- Degree-`(k-1)` Taylor polynomial lower bound for `exp a` (`a ≥ 0`):
`∑ m ∈ Finset.range k, a^m / m! ≤ exp a`, giving `exp(-x) ≤ (∑ m < k, a^m / m!)⁻¹`
whenever `0 ≤ a ≤ x`. -/
private theorem exp_neg_le_inv_sum_range {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (k : ℕ)
    (hpos : 0 < ∑ m ∈ Finset.range k, a ^ m / (Nat.factorial m : ℝ)) :
    Real.exp (-x) ≤ (∑ m ∈ Finset.range k, a ^ m / (Nat.factorial m : ℝ))⁻¹ := by
  have hexp : ∑ m ∈ Finset.range k, a ^ m / (Nat.factorial m : ℝ) ≤ Real.exp a :=
    Real.sum_le_exp_of_nonneg ha k
  have hexp2 : Real.exp a ≤ Real.exp x := Real.exp_le_exp.mpr hax
  rw [Real.exp_neg]
  exact (inv_anti₀ hpos (hexp.trans hexp2))

/-- For `0 ≤ x ≤ a ≤ 1`, `(∑ m ∈ Finset.range 6, a^m / m! + a^6 * (7 / 4320))⁻¹ ≤ exp (-x)`. -/
private theorem inv_taylor6_le_exp_neg {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (ha1 : a ≤ 1) :
    (∑ m ∈ Finset.range 6, a ^ m / (Nat.factorial m : ℝ) + a ^ 6 * (7 / 4320))⁻¹ ≤
      Real.exp (-x) := by
  have ha0 : 0 ≤ a := hx.trans hxa
  have hnorm : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha1
  have hb := Real.exp_bound hnorm (by norm_num : 0 < 6)
  have hup : Real.exp a ≤
      ∑ m ∈ Finset.range 6, a ^ m / (Nat.factorial m : ℝ) + a ^ 6 * (7 / 4320) := by
    have h1 := (abs_sub_le_iff.mp hb).1
    have hnorm_eq : |a| = a := abs_of_nonneg ha0
    rw [hnorm_eq] at h1
    have hcoef : ((Nat.succ 6 : ℕ) : ℝ) / ((Nat.factorial 6 : ℝ) * ((6 : ℕ) : ℝ)) = 7 / 4320 := by
      norm_num [Nat.factorial]
    rw [hcoef] at h1
    linarith
  have hup_x : Real.exp x ≤
      ∑ m ∈ Finset.range 6, a ^ m / (Nat.factorial m : ℝ) + a ^ 6 * (7 / 4320) :=
    (Real.exp_le_exp.mpr hxa).trans hup
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos x) hup_x

/-- Tail bound for `i ≥ 4`: `rowTerm (m + 4) ≤ (exp(-18) + 2 * exp(-17)) * (exp(-1))^m`. -/
private theorem rowTerm_tail_le (m : ℕ) :
    rowTerm (m + 4) ≤ (Real.exp (-18) + 2 * Real.exp (-17)) * (Real.exp (-1)) ^ m := by
  have hev := exp_values_enclosure
  have hn2_hi : Real.exp (-2) < 1 / 7 := by linarith [hev.2.2.2.1]
  have he1_lo : 5 / 2 < Real.exp 1 := by linarith [hev.2.2.2.2.1]
  have hexp3_gt : 20 < Real.exp 3 := by
    have h3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h3]
    nlinarith [hev.2.2.2.2.2.2.1, hev.2.2.2.2.1]
  have hexp_ge_m : (19 : ℝ) * ((m : ℝ) + 1) ≤ Real.exp (((m + 4 : ℕ) : ℝ) - 1) := by
    have hsplit : (((m + 4 : ℕ) : ℝ) - 1) = 3 + (m : ℝ) := by push_cast; ring
    rw [hsplit, Real.exp_add]
    have hm1 : 1 + (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    have hprod : 20 * (1 + (m : ℝ)) ≤ Real.exp 3 * Real.exp (m : ℝ) :=
      mul_le_mul hexp3_gt.le hm1 (by positivity) (by positivity)
    linarith [show (19 : ℝ) * ((m : ℝ) + 1) ≤ 20 * (1 + (m : ℝ)) by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hb_arg : 18 + (m : ℝ) ≤ bExpArg (m + 4) := by
    unfold bExpArg
    have hcast : ((m + 4 : ℕ) : ℝ) + 1 = (m : ℝ) + 5 := by push_cast; ring
    rw [hcast]
    have hneg2 : (((m : ℝ) + 5) * Real.exp (-2)) ≤ ((m : ℝ) + 5) * (1 / 7) :=
      mul_le_mul_of_nonneg_left hn2_hi.le (by linarith)
    linarith
  have hc0_arg : 17 + (m : ℝ) ≤ cExpArg (m + 4) 0 := by
    unfold cExpArg
    simp only [Nat.cast_zero, add_zero, zero_add, one_mul]
    have hcast : ((m + 4 : ℕ) : ℝ) + 2 = (m : ℝ) + 6 := by push_cast; ring
    rw [hcast]
    have hneg2 : (((m : ℝ) + 6) * Real.exp (-2)) ≤ ((m : ℝ) + 6) * (1 / 7) :=
      mul_le_mul_of_nonneg_left hn2_hi.le (by linarith)
    linarith
  have hr_arg : 18 ≤ Real.exp (((m + 4 : ℕ) : ℝ) - 1) - Real.exp (-2) := by
    linarith [show (19 : ℝ) ≤ 19 * ((m : ℝ) + 1) by linarith]
  have hb_le : bExpTerm (m + 4) ≤ Real.exp (-18) * (Real.exp (-1)) ^ m := by
    unfold bExpTerm
    have h1 := Real.exp_le_exp.mpr (neg_le_neg hb_arg)
    have h2 : Real.exp (-(18 + (m : ℝ))) = Real.exp (-18) * (Real.exp (-1)) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    exact h1.trans_eq h2
  have hc0_le : cExpTerm (m + 4) 0 ≤ Real.exp (-17) * (Real.exp (-1)) ^ m := by
    unfold cExpTerm
    have h1 := Real.exp_le_exp.mpr (neg_le_neg hc0_arg)
    have h2 : Real.exp (-(17 + (m : ℝ))) = Real.exp (-17) * (Real.exp (-1)) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    exact h1.trans_eq h2
  have hr_le : cRatio (m + 4) ≤ 1 / 2 := by
    unfold cRatio
    have h1 := Real.exp_le_exp.mpr (neg_le_neg hr_arg)
    have h2 : Real.exp (-18) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos 18)]
      have : 19 ≤ Real.exp 18 := by linarith [Real.add_one_le_exp (18 : ℝ)]
      linarith
    exact h1.trans h2
  have hc_sum_le : ∑' j : ℕ, cExpTerm (m + 4) j ≤ 2 * Real.exp (-17) * (Real.exp (-1)) ^ m := by
    rw [tsum_cExpTerm]
    have hden : (1 / 2 : ℝ) ≤ 1 - cRatio (m + 4) := by linarith
    have hinv : (1 - cRatio (m + 4))⁻¹ ≤ 2 := by
      rw [← one_div]; exact div_le_of_le_mul₀ (by linarith) (by positivity) (by linarith)
    calc
      cExpTerm (m + 4) 0 / (1 - cRatio (m + 4))
          = cExpTerm (m + 4) 0 * (1 - cRatio (m + 4))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Real.exp (-17) * (Real.exp (-1)) ^ m) * 2 :=
            mul_le_mul hc0_le hinv (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = 2 * Real.exp (-17) * (Real.exp (-1)) ^ m := by ring
  unfold rowTerm
  linarith

/-- Concrete numeric upper bound on the finite sum `1 + ∑_{i < N} rowTerm i < 785 / 100`. -/
private theorem partial_rowTerm_lt (N : ℕ) :
    1 + ∑ i ∈ Finset.range N, rowTerm i ≤ 784 / 100 := by
  have hev := exp_values_enclosure
  have hn1_lo := hev.1
  have hn1_hi := hev.2.1
  have hn2_lo := hev.2.2.1
  have hn2_hi := hev.2.2.2.1
  have he1_lo := hev.2.2.2.2.1
  have he1_hi := hev.2.2.2.2.2.1
  have he2_lo := hev.2.2.2.2.2.2.1
  -- Auxiliary degree-7 bound helper: `a ≤ x → exp (-x) ≤ q`.
  have hdeg7 : ∀ {a x q : ℝ}, 0 ≤ a → a ≤ x →
      (∑ m ∈ Finset.range 7, a ^ m / (Nat.factorial m : ℝ))⁻¹ ≤ q → Real.exp (-x) ≤ q := by
    intro a x q ha hax hq
    have hsum_pos : 0 < ∑ m ∈ Finset.range 7, a ^ m / (Nat.factorial m : ℝ) := by
      rw [Finset.sum_range_succ']
      have : 0 ≤ ∑ m ∈ Finset.range 6, a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) :=
        Finset.sum_nonneg (fun m _ => by positivity)
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      linarith
    exact (exp_neg_le_inv_sum_range ha hax 7 hsum_pos).trans hq
  -- Upper bounds on `rowTerm 0, 1, 2, 3`:
  have hrow0 : rowTerm 0 ≤ 5171 / 1000 := by
    have hb0_arg : (3678 / 10000 - 1354 / 10000 : ℝ) ≤ bExpArg 0 := by
      unfold bExpArg; simp only [Nat.cast_zero, zero_sub, zero_add, one_mul]; linarith
    have hc0_arg : (3678 / 10000 - 2 * (1354 / 10000) : ℝ) ≤ cExpArg 0 0 := by
      unfold cExpArg; simp only [Nat.cast_zero, zero_sub, zero_add, one_mul]; linarith
    have hr0_arg : (3678 / 10000 - 1354 / 10000 : ℝ) ≤ Real.exp ((0 : ℕ) - 1 : ℝ) - Real.exp (-2) := by
      simp only [Nat.cast_zero, zero_sub]; linarith
    have hb0 : bExpTerm 0 ≤ 7927 / 10000 := hdeg7 (by norm_num) hb0_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hc00 : cExpTerm 0 0 ≤ 9076 / 10000 := hdeg7 (by norm_num) hc0_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hr0 : cRatio 0 ≤ 7927 / 10000 := hdeg7 (by norm_num) hr0_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hcsum0 : ∑' j : ℕ, cExpTerm 0 j ≤ (9076 / 10000) / (1 - 7927 / 10000) := by
      rw [tsum_cExpTerm]
      have hd1 : 0 < 1 - (7927 / 10000 : ℝ) := by norm_num
      have hd2 : 1 - (7927 / 10000 : ℝ) ≤ 1 - cRatio 0 := by linarith
      exact div_le_div₀ (by norm_num) hc00 hd1 hd2
    unfold rowTerm
    linarith [show (7927 / 10000 : ℝ) + (9076 / 10000) / (1 - 7927 / 10000) ≤ 5171 / 1000 by
      norm_num]
  have hrow1 : rowTerm 1 ≤ 1437 / 1000 := by
    have hb1_arg : (1 - 2 * (1354 / 10000) : ℝ) ≤ bExpArg 1 := by
      unfold bExpArg; simp only [Nat.cast_one, sub_self, Real.exp_zero]; linarith
    have hc1_arg : (1 - 3 * (1354 / 10000) : ℝ) ≤ cExpArg 1 0 := by
      unfold cExpArg; simp only [Nat.cast_one, Nat.cast_zero, zero_add, sub_self, Real.exp_zero,
        one_mul]; linarith
    have hr1_arg : (1 - 1354 / 10000 : ℝ) ≤ Real.exp ((1 : ℕ) - 1 : ℝ) - Real.exp (-2) := by
      simp only [Nat.cast_one, sub_self, Real.exp_zero]; linarith
    have hb1 : bExpTerm 1 ≤ 4824 / 10000 := hdeg7 (by norm_num) hb1_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hc10 : cExpTerm 1 0 ≤ 5523 / 10000 := hdeg7 (by norm_num) hc1_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hr1 : cRatio 1 ≤ 4213 / 10000 := hdeg7 (by norm_num) hr1_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hcsum1 : ∑' j : ℕ, cExpTerm 1 j ≤ (5523 / 10000) / (1 - 4213 / 10000) := by
      rw [tsum_cExpTerm]
      exact div_le_div₀ (by norm_num) hc10 (by norm_num) (by linarith)
    unfold rowTerm
    linarith [show (4824 / 10000 : ℝ) + (5523 / 10000) / (1 - 4213 / 10000) ≤ 1437 / 1000 by
      norm_num]
  have hrow2 : rowTerm 2 ≤ 224 / 1000 := by
    have hb2_arg : (271828 / 100000 - 3 * (1354 / 10000) : ℝ) ≤ bExpArg 2 := by
      unfold bExpArg; simp only [Nat.cast_ofNat]; norm_num; linarith
    have hc2_arg : (271828 / 100000 - 4 * (1354 / 10000) : ℝ) ≤ cExpArg 2 0 := by
      unfold cExpArg; simp only [Nat.cast_ofNat, Nat.cast_zero, zero_add, one_mul]; norm_num; linarith
    have hr2_arg : (271828 / 100000 - 1354 / 10000 : ℝ) ≤
        Real.exp ((2 : ℕ) - 1 : ℝ) - Real.exp (-2) := by
      simp only [Nat.cast_ofNat]; norm_num; linarith
    have hb2 : bExpTerm 2 ≤ 1001 / 10000 := hdeg7 (by norm_num) hb2_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hc20 : cExpTerm 2 0 ≤ 1143 / 10000 := hdeg7 (by norm_num) hc2_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hr2 : cRatio 2 ≤ 769 / 10000 := hdeg7 (by norm_num) hr2_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hcsum2 : ∑' j : ℕ, cExpTerm 2 j ≤ (1143 / 10000) / (1 - 769 / 10000) := by
      rw [tsum_cExpTerm]
      exact div_le_div₀ (by norm_num) hc20 (by norm_num) (by linarith)
    unfold rowTerm
    linarith [show (1001 / 10000 : ℝ) + (1143 / 10000) / (1 - 769 / 10000) ≤ 224 / 1000 by
      norm_num]
  have hrow3 : rowTerm 3 ≤ 5 / 1000 := by
    have hb3_arg : (7389 / 1000 - 4 * (1354 / 10000) : ℝ) ≤ bExpArg 3 := by
      unfold bExpArg; simp only [Nat.cast_ofNat]; norm_num; linarith
    have hc3_arg : (7389 / 1000 - 5 * (1354 / 10000) : ℝ) ≤ cExpArg 3 0 := by
      unfold cExpArg; simp only [Nat.cast_ofNat, Nat.cast_zero, zero_add, one_mul]; norm_num; linarith
    have hr3_arg : (7389 / 1000 - 1354 / 10000 : ℝ) ≤
        Real.exp ((3 : ℕ) - 1 : ℝ) - Real.exp (-2) := by
      simp only [Nat.cast_ofNat]; norm_num; linarith
    have hb3 : bExpTerm 3 ≤ 23 / 10000 := hdeg7 (by norm_num) hb3_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hc30 : cExpTerm 3 0 ≤ 25 / 10000 := hdeg7 (by norm_num) hc3_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hr3 : cRatio 3 ≤ 18 / 10000 := hdeg7 (by norm_num) hr3_arg (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    have hcsum3 : ∑' j : ℕ, cExpTerm 3 j ≤ (25 / 10000) / (1 - 18 / 10000) := by
      rw [tsum_cExpTerm]
      exact div_le_div₀ (by norm_num) hc30 (by norm_num) (by linarith)
    unfold rowTerm
    linarith [show (23 / 10000 : ℝ) + (25 / 10000) / (1 - 18 / 10000) ≤ 5 / 1000 by
      norm_num]
  have hrow_nn : ∀ i, 0 ≤ rowTerm i := fun i =>
    add_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _ => (Real.exp_pos _).le))
  -- Any partial sum `N ≤ 4` or `N ≥ 4` is bounded by `rowTerm 0 + 1 + 2 + 3 + tail`.
  have htail_coef : Real.exp (-18) + 2 * Real.exp (-17) ≤ 1 / 10000 := by
    have h2e : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have h18_pow : (100000 : ℝ) ≤ Real.exp 18 := by
      have h18_eq : Real.exp 18 = (Real.exp 1) ^ 18 := by
        rw [show (18 : ℝ) = (18 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h2_18 : (2 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 18 := pow_le_pow_left₀ (by norm_num) h2e.le 18
      linarith [show (100000 : ℝ) ≤ (2 : ℝ) ^ 18 by norm_num]
    have h17_pow : (50000 : ℝ) ≤ Real.exp 17 := by
      have h17_eq : Real.exp 17 = (Real.exp 1) ^ 17 := by
        rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h2_17 : (2 : ℝ) ^ 17 ≤ (Real.exp 1) ^ 17 := pow_le_pow_left₀ (by norm_num) h2e.le 17
      linarith [show (50000 : ℝ) ≤ (2 : ℝ) ^ 17 by norm_num]
    have h18 : Real.exp (-18) ≤ 1 / 100000 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h18_pow
    have h17 : Real.exp (-17) ≤ 1 / 50000 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h17_pow
    linarith
  have htail_sum : ∀ M : ℕ, ∑ m ∈ Finset.range M, rowTerm (m + 4) ≤ 1 / 1000 := by
    intro M
    have hgeom_sum : ∑ m ∈ Finset.range M, (Real.exp (-1)) ^ m ≤ 1 / (1 - Real.exp (-1)) := by
      have hs : HasSum (fun m : ℕ => (Real.exp (-1)) ^ m) (1 - Real.exp (-1))⁻¹ :=
        hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
      simpa [one_div] using sum_le_hasSum (Finset.range M) (fun m _ => by positivity) hs
    have hden : 1 / (1 - Real.exp (-1)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc
      ∑ m ∈ Finset.range M, rowTerm (m + 4)
          ≤ ∑ m ∈ Finset.range M, (Real.exp (-18) + 2 * Real.exp (-17)) * (Real.exp (-1)) ^ m :=
            Finset.sum_le_sum (fun m _ => rowTerm_tail_le m)
      _ = (Real.exp (-18) + 2 * Real.exp (-17)) * ∑ m ∈ Finset.range M, (Real.exp (-1)) ^ m := by
            rw [← Finset.mul_sum]
      _ ≤ (1 / 10000) * 2 :=
            mul_le_mul htail_coef (hgeom_sum.trans hden)
              (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  have hhead : ∑ i ∈ Finset.range (min N 4), rowTerm i ≤
      5171 / 1000 + 1437 / 1000 + 224 / 1000 + 5 / 1000 := by
    have h4 : ∑ i ∈ Finset.range 4, rowTerm i ≤
        5171 / 1000 + 1437 / 1000 + 224 / 1000 + 5 / 1000 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.min_le_right N 4)) (fun i _ _ => hrow_nn i)).trans h4
  by_cases hN4 : N ≤ 4
  · have hmin : min N 4 = N := Nat.min_eq_left hN4
    rw [← hmin]
    linarith
  · have hN4' : 4 ≤ N := by omega
    have hsplit : ∑ i ∈ Finset.range N, rowTerm i =
        ∑ i ∈ Finset.range 4, rowTerm i + ∑ m ∈ Finset.range (N - 4), rowTerm (m + 4) := by
      have hN_eq : 4 + (N - 4) = N := Nat.add_sub_cancel' hN4'
      conv_lhs => rw [← hN_eq]
      rw [Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl; intro m _; rw [add_comm 4 m]
    have hmin : min N 4 = 4 := Nat.min_eq_right hN4'
    rw [hsplit]
    rw [hmin] at hhead
    linarith [htail_sum (N - 4)]

/-- `rowTerm` is summable over `ℕ`. -/
theorem summable_rowTerm : Summable rowTerm :=
  summable_of_sum_range_le
    (fun _ => add_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _ => (Real.exp_pos _).le)))
    (fun N => (le_add_of_nonneg_left (zero_le_one' ℝ)).trans (partial_rowTerm_lt N))

/-- Exact Rossman Theorem 10 constant `C_ross15 ≈ 7.8258 < 7.85`. -/
noncomputable def C_ross15 : ℝ :=
  1 + ∑' i : ℕ, (bExpTerm i + ∑' j : ℕ, cExpTerm i j)

/-- Unfolding `C_ross15 = 1 + ∑' i, rowTerm i`. -/
theorem C_ross15_eq : C_ross15 = 1 + ∑' i : ℕ, rowTerm i := rfl

/-- Exact rational bounds `(782 / 100 : ℝ) < C_ross15` and `C_ross15 < 785 / 100`. -/
theorem C_ross15_bounds :
    (782 / 100 : ℝ) < C_ross15 ∧ C_ross15 < (785 / 100 : ℝ) := by
  have hev := exp_values_enclosure
  have hn1_lo := hev.1
  have hn1_hi := hev.2.1
  have hn2_lo := hev.2.2.1
  have hn2_hi := hev.2.2.2.1
  have he1_lo := hev.2.2.2.2.1
  have he1_hi := hev.2.2.2.2.2.1
  have he2_lo := hev.2.2.2.2.2.2.1
  have he2_hi := hev.2.2.2.2.2.2.2
  have hup_tsum : ∑' i : ℕ, rowTerm i ≤ 684 / 100 :=
    Real.tsum_le_of_sum_range_le
      (fun i => add_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _ => (Real.exp_pos _).le)))
      (fun N => by linarith [partial_rowTerm_lt N])
  have hup : C_ross15 < 785 / 100 := by
    rw [C_ross15_eq]; linarith
  -- Auxiliary degree-6 lower bound helper: `0 ≤ x ≤ a ≤ 1 → q ≤ exp (-x)`.
  have hdeg6_lo : ∀ {x a q : ℝ}, 0 ≤ x → x ≤ a → a ≤ 1 →
      q ≤ (∑ m ∈ Finset.range 6, a ^ m / (Nat.factorial m : ℝ) + a ^ 6 * (7 / 4320))⁻¹ →
      q ≤ Real.exp (-x) :=
    fun hx hxa ha1 hq => hq.trans (inv_taylor6_le_exp_neg hx hxa ha1)
  have hb0_lo : 79247 / 100000 ≤ bExpTerm 0 := by
    have hx : bExpArg 0 ≤ 3679 / 10000 - 1353 / 10000 := by
      unfold bExpArg; simp only [Nat.cast_zero, zero_sub, zero_add, one_mul]; linarith
    exact hdeg6_lo (bExpArg_pos 0).le hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hc00_lo : 90728 / 100000 ≤ cExpTerm 0 0 := by
    have hx : cExpArg 0 0 ≤ 3679 / 10000 - 2 * (1353 / 10000) := by
      unfold cExpArg; simp only [Nat.cast_zero, zero_sub, zero_add, one_mul]; linarith
    exact hdeg6_lo (cExpArg_pos 0 0).le hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr0_lo : 79247 / 100000 ≤ cRatio 0 := by
    have hx : Real.exp ((0 : ℕ) - 1 : ℝ) - Real.exp (-2) ≤ 3679 / 10000 - 1353 / 10000 := by
      simp only [Nat.cast_zero, zero_sub]; linarith
    have hx0 : 0 ≤ Real.exp ((0 : ℕ) - 1 : ℝ) - Real.exp (-2) := by
      simp only [Nat.cast_zero, zero_sub]
      linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)]
    exact hdeg6_lo hx0 hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hrow0_lo : 5164 / 1000 ≤ rowTerm 0 := by
    have hcsum : (90728 / 100000 : ℝ) / (1 - 79247 / 100000) ≤ ∑' j : ℕ, cExpTerm 0 j := by
      rw [tsum_cExpTerm]
      exact div_le_div₀ (Real.exp_pos _).le hc00_lo (by linarith [(cRatio_bounds 0).2]) (by linarith)
    unfold rowTerm
    linarith [show (5164 / 1000 : ℝ) ≤ 79247 / 100000 + (90728 / 100000) / (1 - 79247 / 100000) by
      norm_num]
  have hb1_lo : 48219 / 100000 ≤ bExpTerm 1 := by
    have hx : bExpArg 1 ≤ 1 - 2 * (1353 / 10000) := by
      unfold bExpArg; simp only [Nat.cast_one, sub_self, Real.exp_zero]; linarith
    exact hdeg6_lo (bExpArg_pos 1).le hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hc10_lo : 55205 / 100000 ≤ cExpTerm 1 0 := by
    have hx : cExpArg 1 0 ≤ 1 - 3 * (1353 / 10000) := by
      unfold cExpArg; simp only [Nat.cast_one, Nat.cast_zero, zero_add, sub_self, Real.exp_zero,
        one_mul]; linarith
    exact hdeg6_lo (cExpArg_pos 1 0).le hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr1_lo : 42117 / 100000 ≤ cRatio 1 := by
    have hx : Real.exp ((1 : ℕ) - 1 : ℝ) - Real.exp (-2) ≤ 1 - 1353 / 10000 := by
      simp only [Nat.cast_one, sub_self, Real.exp_zero]; linarith
    have hx0 : 0 ≤ Real.exp ((1 : ℕ) - 1 : ℝ) - Real.exp (-2) := by
      simp only [Nat.cast_one, sub_self, Real.exp_zero]
      linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0)]
    exact hdeg6_lo hx0 hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hrow1_lo : 14358 / 10000 ≤ rowTerm 1 := by
    have hcsum : (55205 / 100000 : ℝ) / (1 - 42117 / 100000) ≤ ∑' j : ℕ, cExpTerm 1 j := by
      rw [tsum_cExpTerm]
      exact div_le_div₀ (Real.exp_pos _).le hc10_lo (by linarith [(cRatio_bounds 1).2]) (by linarith)
    unfold rowTerm
    linarith [show (14358 / 10000 : ℝ) ≤
        48219 / 100000 + (55205 / 100000) / (1 - 42117 / 100000) by norm_num]
  -- Cube trick for `i = 2`: `exp(-x) = (exp(-(x/3)))^3`.
  have hcube_lo : ∀ {x b q : ℝ}, 0 ≤ x → x ≤ 3 * b → b ≤ 1 →
      q ≤ ((∑ m ∈ Finset.range 6, b ^ m / (Nat.factorial m : ℝ) + b ^ 6 * (7 / 4320))⁻¹) ^ 3 →
      q ≤ Real.exp (-x) := by
    intro x b q hx hxb hb1 hq
    have hx3 : 0 ≤ x / 3 := by linarith
    have hle : x / 3 ≤ b := by linarith
    have hstep := inv_taylor6_le_exp_neg hx3 hle hb1
    have hpos_b : 0 ≤ (∑ m ∈ Finset.range 6, b ^ m / (Nat.factorial m : ℝ) + b ^ 6 * (7 / 4320))⁻¹ :=
      inv_nonneg.mpr (lt_of_lt_of_le (Real.exp_pos (x / 3))
        (by
          have hb0 : 0 ≤ b := hx3.trans hle
          have hbnorm : |b| ≤ 1 := by rw [abs_of_nonneg hb0]; exact hb1
          have := (abs_sub_le_iff.mp (Real.exp_bound hbnorm (by norm_num : 0 < 6))).1
          rw [abs_of_nonneg hb0,
            show ((Nat.succ 6 : ℕ) : ℝ) / ((Nat.factorial 6 : ℝ) * ((6 : ℕ) : ℝ)) = 7 / 4320 by
              norm_num [Nat.factorial]] at this
          linarith [Real.exp_le_exp.mpr hle])).le
    have hpow := pow_le_pow_left₀ hpos_b hstep 3
    have hcube : (Real.exp (-(x / 3))) ^ 3 = Real.exp (-x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hcube] at hpow
    exact hq.trans hpow
  have hb2_lo : 9899 / 100000 ≤ bExpTerm 2 := by
    have hx : bExpArg 2 ≤ 3 * (7708 / 10000) := by
      unfold bExpArg; simp only [Nat.cast_ofNat]; norm_num; linarith
    exact hcube_lo (bExpArg_pos 2).le hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hc20_lo : 11333 / 100000 ≤ cExpTerm 2 0 := by
    have hx : cExpArg 2 0 ≤ 3 * (7257 / 10000) := by
      unfold cExpArg; simp only [Nat.cast_ofNat, Nat.cast_zero, zero_add, one_mul]; norm_num; linarith
    exact hcube_lo (cExpArg_pos 2 0).le hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr2_lo : 7554 / 100000 ≤ cRatio 2 := by
    have hx : Real.exp ((2 : ℕ) - 1 : ℝ) - Real.exp (-2) ≤ 3 * (8610 / 10000) := by
      simp only [Nat.cast_ofNat]; norm_num; linarith
    have hx0 : 0 ≤ Real.exp ((2 : ℕ) - 1 : ℝ) - Real.exp (-2) := by
      simp only [Nat.cast_ofNat]
      linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < (2 : ℝ) - 1)]
    exact hcube_lo hx0 hx (by norm_num) (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hrow2_lo : 2214 / 10000 ≤ rowTerm 2 := by
    have hcsum : (11333 / 100000 : ℝ) / (1 - 7554 / 100000) ≤ ∑' j : ℕ, cExpTerm 2 j := by
      rw [tsum_cExpTerm]
      exact div_le_div₀ (Real.exp_pos _).le hc20_lo (by linarith [(cRatio_bounds 2).2]) (by linarith)
    unfold rowTerm
    linarith [show (2214 / 10000 : ℝ) ≤
        9899 / 100000 + (11333 / 100000) / (1 - 7554 / 100000) by norm_num]
  have hsum_3 : ∑ i ∈ Finset.range 3, rowTerm i ≤ ∑' i : ℕ, rowTerm i :=
    summable_rowTerm.sum_le_tsum (Finset.range 3)
      (fun i _ => add_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _ => (Real.exp_pos _).le)))
  have hlo3 : (5164 / 1000 : ℝ) + 14358 / 10000 + 2214 / 10000 ≤ ∑ i ∈ Finset.range 3, rowTerm i := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    linarith
  have hlo : 782 / 100 < C_ross15 := by
    rw [C_ross15_eq]
    linarith [show (782 / 100 : ℝ) < 1 + (5164 / 1000 + 14358 / 10000 + 2214 / 10000) by norm_num]
  exact ⟨hlo, hup⟩

/-- `Real.exp (Real.exp (-1)) < C_ross15` (used for the trivial `ℓ < exp d` regime of Thm. 10). -/
theorem exp_exp_neg_one_lt_C_ross15 : Real.exp (Real.exp (-1)) < C_ross15 := by
  have h1 : Real.exp (-1) < 1 / 2 := Real.exp_neg_one_lt_half
  have h2 : Real.exp (Real.exp (-1)) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr h1
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by
    by_contra hge
    push Not at hge
    have : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by nlinarith
    rw [hsq] at this
    linarith [Real.exp_one_lt_three]
  linarith [C_ross15_bounds.1]

/-- For every `i : ℕ`, the `B_i` row contribution is `Real.exp (-bExpArg i) = bExpTerm i`. -/
private theorem bExp_combine {d : ℕ} (hd : 1 ≤ d) {ℓ : ℝ} (hℓ : Real.exp ((d + 1 : ℕ) : ℝ) ≤ ℓ)
    (i : ℕ) :
    (1 / Real.exp 1) ^ (Nat.ceil (Real.exp ((i : ℝ) - 1) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) /
        Real.exp (Real.exp (-2) * (d : ℝ) *
          (Real.exp (-(i : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^
            ((1 : ℝ) / (d : ℝ))) ≤
      bExpTerm i /
        Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hℓ_ge1 : (1 : ℝ) ≤ ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
    have hexp_ge : 1 ≤ Real.exp ((d + 1 : ℕ) : ℝ) := Real.one_le_exp (by positivity)
    exact Real.one_le_rpow (hexp_ge.trans hℓ) (by positivity)
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (Real.exp_pos _) hℓ
  let k_i : ℝ := Real.exp ((i : ℝ) - 1) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
  have hk_ceil : k_i ≤ (Nat.ceil k_i : ℝ) := Nat.le_ceil k_i
  have hterm1 : (1 / Real.exp 1) ^ (Nat.ceil k_i) ≤ Real.exp (-k_i) := by
    have h1 : (1 / Real.exp 1) ^ (Nat.ceil k_i) = Real.exp (-((Nat.ceil k_i : ℝ))) := by
      rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]; simp
    rw [h1]
    exact Real.exp_le_exp.mpr (neg_le_neg hk_ceil)
  have hrpow_child :
      (Real.exp (-(i : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) =
        Real.exp (-((i : ℝ) / (d : ℝ))) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, ← Real.rpow_mul hℓ_pos.le]
    have hmul_exp : -(i : ℝ) * ((1 : ℝ) / (d : ℝ)) = -((i : ℝ) / (d : ℝ)) := by ring
    have hmul_pow : ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (d : ℝ)) =
        (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hd_pos]
    rw [hmul_exp, hmul_pow]
  have hexp_d : 1 - (i : ℝ) / (d : ℝ) ≤ Real.exp (-((i : ℝ) / (d : ℝ))) := by
    linarith [Real.add_one_le_exp (-((i : ℝ) / (d : ℝ)))]
  have hd_mul : ((d : ℝ) - (i : ℝ)) ≤ (d : ℝ) * Real.exp (-((i : ℝ) / (d : ℝ))) := by
    calc
      (d : ℝ) - (i : ℝ) = (d : ℝ) * (1 - (i : ℝ) / (d : ℝ)) := by field_simp [ne_of_gt hd_pos]
      _ ≤ (d : ℝ) * Real.exp (-((i : ℝ) / (d : ℝ))) := mul_le_mul_of_nonneg_left hexp_d hd_pos.le
  have hden_ge :
      Real.exp (-2) * ((d : ℝ) - (i : ℝ)) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
        Real.exp (-2) * (d : ℝ) *
          (Real.exp (-(i : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [hrpow_child]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_mul (Real.exp_pos (-2)).le)
      (by positivity : 0 ≤ ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
    simpa [mul_assoc] using h1
  have harg_tot :
      bExpArg i + Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
        k_i + Real.exp (-2) * ((d : ℝ) - (i : ℝ)) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
    have hbpos : 0 ≤ bExpArg i := (bExpArg_pos i).le
    have hsplit : k_i + Real.exp (-2) * ((d : ℝ) - (i : ℝ)) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) =
        bExpArg i * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) +
          Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
      dsimp only [k_i, bExpArg]; push_cast; ring
    rw [hsplit]
    linarith [le_mul_of_one_le_right hbpos hℓ_ge1]
  have hfin := harg_tot.trans (add_le_add_right hden_ge k_i)
  have hexp_lhs :
      (1 / Real.exp 1) ^ (Nat.ceil k_i) / Real.exp (Real.exp (-2) * (d : ℝ) *
          (Real.exp (-(i : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / (d : ℝ))) ≤
        Real.exp (-(k_i + Real.exp (-2) * (d : ℝ) *
          (Real.exp (-(i : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / (d : ℝ)))) := by
    conv_lhs => rw [div_eq_mul_inv, ← Real.exp_neg]
    conv_rhs => rw [neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hterm1 (Real.exp_pos _).le
  have hexp_rhs :
      Real.exp (-(bExpArg i + Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
          ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) =
        bExpTerm i / Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
          ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
    conv_lhs => rw [neg_add, Real.exp_add]
    conv_rhs => rw [div_eq_mul_inv, ← Real.exp_neg]
    rfl
  exact hexp_lhs.trans ((Real.exp_le_exp.mpr (neg_le_neg hfin)).trans_eq hexp_rhs)

/-- Symmetric `C_{i,j}` exponent combination inequality. -/
private theorem cExp_combine {d : ℕ} (hd : 1 ≤ d) {ℓ : ℝ} (hℓ : Real.exp ((d + 1 : ℕ) : ℝ) ≤ ℓ)
    (i j : ℕ) :
    (Real.exp (-((j : ℝ) + 1))) ^
        (Nat.ceil (Real.exp ((i : ℝ) - 1) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) /
        Real.exp (Real.exp (-2) * (d : ℝ) *
          (Real.exp (-((i + j + 1 : ℕ) : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^
            ((1 : ℝ) / (d : ℝ))) ≤
      cExpTerm i j /
        Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hℓ_ge1 : (1 : ℝ) ≤ ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
    Real.one_le_rpow ((Real.one_le_exp (by positivity)).trans hℓ) (by positivity)
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (Real.exp_pos _) hℓ
  let k_i : ℝ := Real.exp ((i : ℝ) - 1) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
  have hk_ceil : k_i ≤ (Nat.ceil k_i : ℝ) := Nat.le_ceil k_i
  have hterm1 :
      (Real.exp (-((j : ℝ) + 1))) ^ (Nat.ceil k_i) ≤ Real.exp (-(((j : ℝ) + 1) * k_i)) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hrpow_child :
      (Real.exp (-((i + j + 1 : ℕ) : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^
          ((1 : ℝ) / (d : ℝ)) =
        Real.exp (-(((i + j + 1 : ℕ) : ℝ) / (d : ℝ))) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, ← Real.rpow_mul hℓ_pos.le]
    have hmul_exp : -((i + j + 1 : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) =
        -(((i + j + 1 : ℕ) : ℝ) / (d : ℝ)) := by ring
    have hmul_pow : ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (d : ℝ)) =
        (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hd_pos]
    rw [hmul_exp, hmul_pow]
  have hexp_d : 1 - ((i + j + 1 : ℕ) : ℝ) / (d : ℝ) ≤
      Real.exp (-(((i + j + 1 : ℕ) : ℝ) / (d : ℝ))) := by
    linarith [Real.add_one_le_exp (-(((i + j + 1 : ℕ) : ℝ) / (d : ℝ)))]
  have hd_mul : ((d : ℝ) - ((i + j + 1 : ℕ) : ℝ)) ≤
      (d : ℝ) * Real.exp (-(((i + j + 1 : ℕ) : ℝ) / (d : ℝ))) := by
    calc
      (d : ℝ) - ((i + j + 1 : ℕ) : ℝ) = (d : ℝ) * (1 - ((i + j + 1 : ℕ) : ℝ) / (d : ℝ)) := by
          field_simp [ne_of_gt hd_pos]
      _ ≤ (d : ℝ) * Real.exp (-(((i + j + 1 : ℕ) : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_d hd_pos.le
  have hden_ge :
      Real.exp (-2) * ((d : ℝ) - ((i + j + 1 : ℕ) : ℝ)) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
        Real.exp (-2) * (d : ℝ) *
          (Real.exp (-((i + j + 1 : ℕ) : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^
            ((1 : ℝ) / (d : ℝ)) := by
    rw [hrpow_child]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_mul (Real.exp_pos (-2)).le)
      (by positivity : 0 ≤ ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
    simpa [mul_assoc] using h1
  have harg_tot :
      cExpArg i j + Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
        ((j : ℝ) + 1) * k_i +
          Real.exp (-2) * ((d : ℝ) - ((i + j + 1 : ℕ) : ℝ)) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
    have hcpos : 0 ≤ cExpArg i j := (cExpArg_pos i j).le
    have hsplit :
        ((j : ℝ) + 1) * k_i +
          Real.exp (-2) * ((d : ℝ) - ((i + j + 1 : ℕ) : ℝ)) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) =
        cExpArg i j * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) +
          Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
      dsimp only [k_i, cExpArg]; push_cast; ring
    rw [hsplit]
    linarith [le_mul_of_one_le_right hcpos hℓ_ge1]
  have hfin := harg_tot.trans (add_le_add_right hden_ge (((j : ℝ) + 1) * k_i))
  have hexp_lhs :
      (Real.exp (-((j : ℝ) + 1))) ^ (Nat.ceil k_i) /
          Real.exp (Real.exp (-2) * (d : ℝ) *
            (Real.exp (-((i + j + 1 : ℕ) : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^
              ((1 : ℝ) / (d : ℝ))) ≤
        Real.exp (-(((j : ℝ) + 1) * k_i + Real.exp (-2) * (d : ℝ) *
          (Real.exp (-((i + j + 1 : ℕ) : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^
            ((1 : ℝ) / (d : ℝ)))) := by
    conv_lhs => rw [div_eq_mul_inv, ← Real.exp_neg]
    conv_rhs => rw [neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hterm1 (Real.exp_pos _).le
  have hexp_rhs :
      Real.exp (-(cExpArg i j + Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
          ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) =
        cExpTerm i j / Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
          ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
    conv_lhs => rw [neg_add, Real.exp_add]
    conv_rhs => rw [div_eq_mul_inv, ← Real.exp_neg]
    rfl
  exact hexp_lhs.trans ((Real.exp_le_exp.mpr (neg_le_neg hfin)).trans_eq hexp_rhs)

/-! ## Section 3: Inductive Tail Bound on `q(Φ)` (Rossman Theorem 10) -/

/-- Children of a gate formula `Φ` (`andList`/`orList`) with `1 ≤ c.depth` have total size
strictly less than `Φ.size` (hence `≤ Φ.size`, handling non-layered mixed-depth formulas). -/
private theorem sum_posDepth_children_size_le {n : ℕ} [DecidableEq (UBFormula n)]
    (cs : List (UBFormula n)) :
    ∑ c ∈ cs.toFinset.filter (fun c => 1 ≤ c.depth), (c.size : ℝ) ≤
      (1 + UBFormula.sizeSum cs : ℕ) := by
  have h2 : ∑ c ∈ cs.toFinset, c.size ≤ (cs.map UBFormula.size).sum := by
    induction cs with
    | nil => simp
    | cons a as ih =>
        by_cases ha : a ∈ as
        · rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
          simp only [List.map_cons, List.sum_cons]
          exact ih.trans (Nat.le_add_left _ _)
        · rw [List.toFinset_cons, Finset.sum_insert (fun hm => ha (List.mem_toFinset.mp hm))]
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add_left ih _
  have h1 :
      ∑ c ∈ cs.toFinset.filter (fun c => 1 ≤ c.depth), c.size ≤
        ∑ c ∈ cs.toFinset, c.size :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [← UBFormula.sizeSum_eq] at h2
  exact_mod_cast (h1.trans h2).trans (Nat.le_add_left _ 1)

/-- For a depth-1 formula (`Φ.depth = 1`), `stopTime G ω Φ = 1 / 45` identically. -/
private theorem stopTime_of_depth_eq_one (G : PartitionGrid) {n : ℕ} (ω : GridSample G n)
    {Φ : UBFormula n} (h1 : Φ.depth = 1) : stopTime G ω Φ = 1 / (cSw : ℚ) := by
  have haux : ∀ cs : List (UBFormula n), UBFormula.depthMax cs = 0 →
      stopTime G ω (.andList cs) = 1 / (cSw : ℚ) ∧
      stopTime G ω (.orList cs) = 1 / (cSw : ℚ) := by
    intro cs hmax
    have hc0 : ∀ c ∈ cs, c.depth = 0 := fun c hc =>
      Nat.eq_zero_of_le_zero (hmax ▸ UBFormula.depth_le_depthMax hc)
    have hmap1 : cs.map (stopTime G ω) = List.replicate cs.length 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi_cs : i < cs.length := by simpa using hi1
        have hci : cs[i].depth = 0 := hc0 cs[i] (List.getElem_mem hi_cs)
        simp only [List.getElem_map, List.getElem_replicate]
        cases hce : cs[i] with
        | const _ | lit _ => simp [stopTime]
        | andList _ | orList _ => simp [hce, UBFormula.depth] at hci
    have hp1 : ratListMin (cs.map (stopTime G ω)) = 1 := by
      rw [hmap1]
      cases hlen : cs.length with
      | zero => simp [ratListMin]
      | succ m =>
          have hmem := ratListMin_mem (qs := List.replicate (m + 1) (1 : ℚ)) (by simp)
          exact List.eq_of_mem_replicate hmem
    have hk_le : ∀ ψ ∈ cs,
        dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 : ℚ) : ℝ))) ≤ 1 :=
      fun ψ hψ => dtDepth_restrictBool_le_one_of_depth_zero (hc0 ψ hψ) _
    have hk1 : max 1 (natListMax (cs.map (fun ψ =>
        dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 : ℚ) : ℝ)))))) = 1 := by
      have hm : natListMax (cs.map (fun ψ =>
          dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 : ℚ) : ℝ))))) ≤ 1 := by
        by_cases h0 : natListMax (cs.map (fun ψ =>
            dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 : ℚ) : ℝ))))) = 0
        · omega
        · obtain ⟨ψ, hψ, heq⟩ := List.mem_map.mp (natListMax_mem_of_pos (Nat.pos_of_ne_zero h0))
          rw [← heq]
          exact hk_le ψ hψ
      omega
    simp only [Rat.cast_one] at hk1
    simp [stopTime, hp1, hk1]
  cases Φ with
  | const _ | lit _ => simp [UBFormula.depth] at h1
  | andList cs =>
      have hmax : UBFormula.depthMax cs = 0 := by simp [UBFormula.depth] at h1; exact h1
      exact (haux cs hmax).1
  | orList cs =>
      have hmax : UBFormula.depthMax cs = 0 := by simp [UBFormula.depth] at h1; exact h1
      exact (haux cs hmax).2

/-- For a depth-2 formula (`Φ.depth = 2`), `stopMinP G ω Φ = 1 / 45` identically. -/
private theorem stopMinP_of_depth_eq_two (G : PartitionGrid) {n : ℕ} (ω : GridSample G n)
    {Φ : UBFormula n} (h2 : Φ.depth = 2) : stopMinP G ω Φ = 1 / (cSw : ℚ) := by
  have haux : ∀ cs : List (UBFormula n), UBFormula.depthMax cs = 1 →
      ratListMin (cs.map (stopTime G ω)) = 1 / (cSw : ℚ) := by
    intro cs hmax
    have hex1 : ∃ c ∈ cs, c.depth = 1 := by
      clear h2
      induction cs with
      | nil => simp [UBFormula.depthMax] at hmax
      | cons a as ih =>
          simp only [UBFormula.depthMax] at hmax
          by_cases ha : a.depth = 1
          · exact ⟨a, List.mem_cons_self, ha⟩
          · have hmax_as : UBFormula.depthMax as = 1 := by omega
            obtain ⟨c, hc, hcd⟩ := ih hmax_as
            exact ⟨c, List.mem_cons_of_mem a hc, hcd⟩
    obtain ⟨c₁, hc₁, hc₁d⟩ := hex1
    have hc₁_q : stopTime G ω c₁ = 1 / (cSw : ℚ) := stopTime_of_depth_eq_one G ω hc₁d
    have hle : ratListMin (cs.map (stopTime G ω)) ≤ 1 / (cSw : ℚ) :=
      hc₁_q ▸ ratListMin_le_of_mem (List.mem_map_of_mem hc₁)
    have hne : cs.map (stopTime G ω) ≠ [] := by
      intro hnil; rw [List.map_eq_nil_iff.mp hnil] at hc₁; cases hc₁
    obtain ⟨c', hc', heq⟩ := List.mem_map.mp (ratListMin_mem hne)
    have hc'd : c'.depth ≤ 1 := hmax ▸ UBFormula.depth_le_depthMax hc'
    have hge : 1 / (cSw : ℚ) ≤ stopTime G ω c' := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc'd with h0 | h1
      · cases c' with
        | const _ | lit _ => simp [stopTime, cSw]; norm_num
        | andList _ | orList _ => simp [UBFormula.depth] at h0
      · rw [stopTime_of_depth_eq_one G ω h1]
    rw [← heq] at hle ⊢
    exact le_antisymm hle hge
  cases Φ with
  | const _ | lit _ => simp [UBFormula.depth] at h2
  | andList cs =>
      have hmax : UBFormula.depthMax cs = 1 := by simp [UBFormula.depth] at h2; omega
      exact haux cs hmax
  | orList cs =>
      have hmax : UBFormula.depthMax cs = 1 := by simp [UBFormula.depth] at h2; omega
      exact haux cs hmax

/-- Base case `d = 1` of Theorem 10 (`1 ≤ Φ.depth ≤ 2`). -/
private theorem ross15_theorem10_base :
    ∀ {n : ℕ} (Φ : UBFormula n), 1 ≤ Φ.depth → Φ.depth ≤ 1 + 1 →
    ∀ (G : PartitionGrid), (∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts) →
    ∀ {ℓ : ℝ}, 0 < ℓ →
    gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (1 + 1)) * ℓ)) ≤
      (Φ.size : ℝ) * C_ross15 ^ 1 /
        Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) := by
  classical
  intro n Φ hdep1 hdep2 G hQ ℓ hℓ
  have hcSw_pos : (0 : ℝ) < (cSw : ℝ) := by norm_num [cSw]
  have hC_pos : 0 < C_ross15 := lt_trans (by norm_num) C_ross15_bounds.1
  by_cases htriv : ℓ < Real.exp ((1 : ℕ) : ℝ)
  · -- Trivial regime `ℓ < e`: RHS ≥ C_ross15 / exp(exp(-1)) > 1.
    have hℓ_lt : ℓ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) < Real.exp 1 := by simpa using htriv
    have hden : Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) ≤
        Real.exp (Real.exp (-1)) := by
      apply Real.exp_le_exp.mpr
      have heq : Real.exp (-2) * Real.exp 1 = Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      have h1 : Real.exp (-2) * ℓ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) ≤ Real.exp (-2) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hℓ_lt.le (Real.exp_pos _).le
      simpa [heq] using h1
    have hsz : (1 : ℝ) ≤ (Φ.size : ℝ) := by
      exact_mod_cast (Φ.one_le_depth_iff_one_le_size.mp hdep1)
    have hratio : 1 ≤ C_ross15 / Real.exp (Real.exp (-1)) :=
      (one_le_div (Real.exp_pos _)).mpr exp_exp_neg_one_lt_C_ross15.le
    have hrhs : 1 ≤ (Φ.size : ℝ) * C_ross15 ^ 1 /
        Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) := by
      calc
        (1 : ℝ) ≤ C_ross15 / Real.exp (Real.exp (-1)) := hratio
        _ ≤ (Φ.size : ℝ) * C_ross15 / Real.exp (Real.exp (-1)) := by
              apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
              exact le_mul_of_one_le_left hC_pos.le hsz
        _ ≤ (Φ.size : ℝ) * C_ross15 ^ 1 /
              Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) := by
              simpa using div_le_div_of_nonneg_left (mul_nonneg (by positivity) hC_pos.le)
                (Real.exp_pos _) hden
    exact (gridProb_le_one G _).trans hrhs
  · -- Main base case `ℓ ≥ e`: handle `Φ.depth = 1` vs `Φ.depth = 2`.
    push Not at htriv
    have hℓ_e : Real.exp 1 ≤ ℓ := by simpa using htriv
    have hℓ_gt2 : (2 : ℝ) < ℓ := lt_of_lt_of_le Real.exp_one_gt_two hℓ_e
    by_cases hd1 : Φ.depth = 1
    · have hprob_zero :
          gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (1 + 1)) * ℓ)) = 0 := by
        unfold gridProb
        apply Finset.sum_eq_zero; intro ω _
        have hst : (stopTime G ω Φ : ℝ) = 1 / (cSw : ℝ) := by
          rw [stopTime_of_depth_eq_one G ω hd1]; push_cast; rfl
        have hnot : ¬ (1 / (cSw : ℝ) ≤ 1 / (((cSw : ℝ) ^ (1 + 1)) * ℓ)) := by
          rw [not_le, div_lt_div_iff₀ (by positivity) hcSw_pos]
          simp only [cSw]; norm_num; nlinarith
        rw [ite_eq_right_iff]
        intro hc
        rw [hst] at hc
        exact absurd hc hnot
      rw [hprob_zero]; positivity
    · have hd2 : Φ.depth = 2 := by omega
      let kceil : ℕ := Nat.ceil ℓ
      have hk_ge2 : 2 ≤ kceil := by
        have h1 : (1 : ℝ) < (kceil : ℝ) := by linarith [Nat.le_ceil ℓ]
        have h1' : 1 < kceil := by exact_mod_cast h1
        omega
      have hk_cast : ℓ ≤ (kceil : ℝ) := Nat.le_ceil ℓ
      have hbound_child : ∀ ψ : UBFormula n, ψ.depth = 1 →
          rationalThresholds n 1 ⊆ rationalThresholds n Φ.depth →
          gridProb G (fun ω =>
              kceil ≤ dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ)))) ≤
            (Φ.size : ℝ) * 0 + (1 / Real.exp 1) ^ kceil := by
        intro ψ hψ1 hsub1
        have h145_mem : (1 / (cSw : ℚ)) ∈ rationalThresholds n 1 := by
          have hq := one_mem_rationalThresholds n 0
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨1, hq,
            Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 n⟩, by norm_num⟩⟩)
        have h145_range : ((1 / (cSw : ℚ) : ℚ) : ℝ) ∈ Set.range G.pts :=
          hQ (1 / (cSw : ℚ)) (hsub1 h145_mem)
        have hsw := (lemma9_switching_fixed_ge G ψ (by omega)
          (fun q hq => hQ q (hsub1 (by simpa [hψ1] using hq)))
          (by norm_num [cSw]) h145_range kceil).2
        have hle :
            gridProb G (fun ω =>
                kceil ≤ dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ)))) ≤
              gridProb G (fun ω =>
                ((1 / (cSw : ℚ) : ℚ) : ℝ) ≤ (stopTime G ω ψ : ℝ) ∧
                kceil ≤ dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ)))) := by
          apply gridProb_mono G; intro ω hω
          have hst : stopTime G ω ψ = 1 / (cSw : ℚ) := stopTime_of_depth_eq_one G ω hψ1
          rw [hst]
          exact ⟨le_rfl, hω⟩
        linarith [hle.trans hsw]
      have hcover : ∀ (cs : List (UBFormula n)), Φ = .andList cs ∨ Φ = .orList cs →
          gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (1 + 1)) * ℓ)) ≤
            ∑ ψ ∈ cs.toFinset.filter (fun c => 1 ≤ c.depth),
              gridProb G (fun ω =>
                kceil ≤ dtDepth (restrictBool ψ.eval
                  (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ)))) := by
        intro cs hcs
        have hsub_ev :
            gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (1 + 1)) * ℓ)) ≤
              gridProb G (fun ω => ∃ ψ ∈ cs.toFinset.filter (fun c => 1 ≤ c.depth),
                kceil ≤ dtDepth (restrictBool ψ.eval
                  (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ)))) := by
          apply gridProb_mono G
          intro ω hω
          have hp_eq : stopMinP G ω Φ = 1 / (cSw : ℚ) := stopMinP_of_depth_eq_two G ω hd2
          have hst_eq : (stopTime G ω Φ : ℝ) =
              (1 / (cSw : ℝ)) / ((cSw : ℝ) * (stopMaxK G ω Φ : ℝ)) := by
            rw [stopTime_eq_div G ω Φ hdep1, hp_eq]; push_cast; rfl
          have hk_ge_real : ℓ ≤ (stopMaxK G ω Φ : ℝ) := by
            have hnum : 1 / ((cSw : ℝ) ^ 2 * (stopMaxK G ω Φ : ℝ)) ≤
                1 / ((cSw : ℝ) ^ 2 * ℓ) := by
              calc
                1 / ((cSw : ℝ) ^ 2 * (stopMaxK G ω Φ : ℝ))
                    = (1 / (cSw : ℝ)) / ((cSw : ℝ) * (stopMaxK G ω Φ : ℝ)) := by ring
                _ = (stopTime G ω Φ : ℝ) := hst_eq.symm
                _ ≤ 1 / (((cSw : ℝ) ^ (1 + 1)) * ℓ) := hω
                _ = 1 / ((cSw : ℝ) ^ 2 * ℓ) := by norm_num
            have hk_pos : 0 < (stopMaxK G ω Φ : ℝ) := by
              exact_mod_cast (stopMaxK_bounds G ω Φ).1
            have hlhs_pos : 0 < (cSw : ℝ) ^ 2 * (stopMaxK G ω Φ : ℝ) := by positivity
            have hrhs_pos : 0 < (cSw : ℝ) ^ 2 * ℓ := by positivity
            rw [div_le_div_iff₀ hlhs_pos hrhs_pos] at hnum
            have hc2_pos : (0 : ℝ) < (cSw : ℝ) ^ 2 := by positivity
            nlinarith
          have hk_le_nat : kceil ≤ stopMaxK G ω Φ := Nat.ceil_le.mpr hk_ge_real
          have hk' : stopMaxK G ω Φ = max 1 (natListMax (cs.map (fun ψ =>
              dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ)))))) := by
            rcases hcs with rfl | rfl <;>
            · simp [stopMaxK, show ratListMin (cs.map (stopTime G ω)) = 1 / (cSw : ℚ) from hp_eq]
          have hmax_pos : 0 < natListMax (cs.map (fun ψ =>
              dtDepth (restrictBool ψ.eval (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ))))) := by
            rw [hk'] at hk_le_nat
            omega
          have hmem_max := natListMax_mem_of_pos hmax_pos
          obtain ⟨ψ, hψ_cs, hψ_eq⟩ := List.mem_map.mp hmem_max
          have hψ_ge : kceil ≤ dtDepth (restrictBool ψ.eval
              (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ))) := by
            rw [hk', ← hψ_eq] at hk_le_nat
            omega
          have hψ_dep : 1 ≤ ψ.depth := by
            by_contra h0
            have hψ0 : ψ.depth = 0 := by omega
            have h1 := dtDepth_restrictBool_le_one_of_depth_zero hψ0
              (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ))
            omega
          exact ⟨ψ, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hψ_cs, hψ_dep⟩, hψ_ge⟩
        exact hsub_ev.trans (gridProb_exists_le_sum G _ _)
      have hfin : ∀ (cs : List (UBFormula n)), (Φ = .andList cs ∨ Φ = .orList cs) →
          gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (1 + 1)) * ℓ)) ≤
            (Φ.size : ℝ) * C_ross15 ^ 1 /
              Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / (1 : ℕ))) := by
        intro cs hcs
        have hc := hcover cs hcs
        have hterm_le : ∀ ψ ∈ cs.toFinset.filter (fun c => 1 ≤ c.depth),
            gridProb G (fun ω =>
                kceil ≤ dtDepth (restrictBool ψ.eval
                  (gridRestrict G ω ((1 / (cSw : ℚ) : ℚ) : ℝ)))) ≤
              (ψ.size : ℝ) * (1 / Real.exp 1) ^ kceil := by
          intro ψ hψ
          obtain ⟨hψ_cs, hψ_dep⟩ := Finset.mem_filter.mp hψ
          have hψ_le2 : ψ.depth ≤ 1 := by
            rcases hcs with rfl | rfl <;>
            · have hmax : UBFormula.depthMax cs = 1 := by
                simp [UBFormula.depth] at hd2; omega
              exact hmax ▸ UBFormula.depth_le_depthMax (List.mem_toFinset.mp hψ_cs)
          have hψ_eq1 : ψ.depth = 1 := by omega
          have hsz1 : (1 : ℝ) ≤ (ψ.size : ℝ) := by
            exact_mod_cast (ψ.one_le_depth_iff_one_le_size.mp hψ_dep)
          have hsub1 : rationalThresholds n 1 ⊆ rationalThresholds n Φ.depth := by
            rw [hd2]; exact rationalThresholds_mono n (by norm_num)
          have hb := hbound_child ψ hψ_eq1 hsub1
          have hle : (1 / Real.exp 1) ^ kceil ≤ (ψ.size : ℝ) * (1 / Real.exp 1) ^ kceil :=
            le_mul_of_one_le_left (by positivity) hsz1
          linarith
        have hsum1 := hc.trans (Finset.sum_le_sum hterm_le)
        rw [← Finset.sum_mul] at hsum1
        have hsz_sum : ∑ ψ ∈ cs.toFinset.filter (fun c => 1 ≤ c.depth), (ψ.size : ℝ) ≤
            (Φ.size : ℝ) := by
          rcases hcs with rfl | rfl <;> exact sum_posDepth_children_size_le cs
        have hpow_exp : (1 / Real.exp 1) ^ kceil ≤
            C_ross15 ^ 1 / Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / (1 : ℕ))) := by
          have h1 : (1 / Real.exp 1) ^ kceil ≤ Real.exp (-ℓ) := by
            rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (by simp; linarith)
          have h2 : Real.exp (-ℓ) ≤
              1 / Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / (1 : ℕ))) := by
            rw [Real.exp_neg, ← one_div]
            apply div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _)
            apply Real.exp_le_exp.mpr
            have he21 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            simpa using mul_le_mul_of_nonneg_right he21 hℓ.le
          have hC1 : (1 : ℝ) ≤ C_ross15 := by linarith [C_ross15_bounds.1]
          have h3 : 1 / Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / (1 : ℕ))) ≤
              C_ross15 ^ 1 / Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / (1 : ℕ))) := by
            apply div_le_div_of_nonneg_right (by simpa using hC1) (Real.exp_pos _).le
          exact (h1.trans h2).trans h3
        calc
          gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (1 + 1)) * ℓ))
              ≤ (∑ ψ ∈ cs.toFinset.filter (fun c => 1 ≤ c.depth), (ψ.size : ℝ)) *
                  (1 / Real.exp 1) ^ kceil := hsum1
          _ ≤ (Φ.size : ℝ) *
                (C_ross15 ^ 1 / Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / (1 : ℕ)))) :=
                mul_le_mul hsz_sum hpow_exp (by positivity) (by positivity)
          _ = (Φ.size : ℝ) * C_ross15 ^ 1 /
                Real.exp (Real.exp (-2) * ((1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / (1 : ℕ))) := by ring
      cases Φ with
      | const _ | lit _ => simp [UBFormula.depth] at hd2
      | andList cs => exact hfin cs (Or.inl rfl)
      | orList cs => exact hfin cs (Or.inr rfl)

/-- Inductive step `d → d + 1` of Theorem 10. -/
private theorem ross15_theorem10_step (d : ℕ) (hd : 1 ≤ d)
    (ih : ∀ {n : ℕ} (Φ : UBFormula n), 1 ≤ Φ.depth → Φ.depth ≤ d + 1 →
      ∀ (G : PartitionGrid), (∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts) →
      ∀ {ℓ : ℝ}, 0 < ℓ →
      gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1)) * ℓ)) ≤
        (Φ.size : ℝ) * C_ross15 ^ d / Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / d))) :
    ∀ {n : ℕ} (Φ : UBFormula n), 1 ≤ Φ.depth → Φ.depth ≤ d + 1 + 1 →
    ∀ (G : PartitionGrid), (∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts) →
    ∀ {ℓ : ℝ}, 0 < ℓ →
    gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ)) ≤
      (Φ.size : ℝ) * C_ross15 ^ (d + 1) /
        Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
      classical
      intro n Φ hdep1 hdep_le G hQ ℓ hℓ
      have hcSw_pos : (0 : ℝ) < (cSw : ℝ) := by norm_num [cSw]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hC_pos : 0 < C_ross15 := lt_trans (by norm_num) C_ross15_bounds.1
      by_cases htriv : ℓ < Real.exp ((d + 1 : ℕ) : ℝ)
      · -- Trivial regime `ℓ < exp (d + 1)`: RHS ≥ (C_ross15 / exp(exp(-1)))^{d+1} ≥ 1.
        have hℓ_lt : ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) < Real.exp 1 := by
          have hexp_eq : (Real.exp ((d + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) = Real.exp 1 := by
            rw [← Real.exp_mul]; congr 1; field_simp
          rw [← hexp_eq]
          exact Real.rpow_lt_rpow hℓ.le htriv (by positivity)
        have hden :
            Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) ≤
              (Real.exp (Real.exp (-1))) ^ (d + 1) := by
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have heq : Real.exp (-2) * Real.exp 1 = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
          calc
            Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
                ≤ Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * Real.exp 1 :=
                  mul_le_mul_of_nonneg_left hℓ_lt.le (by positivity)
            _ = ((d + 1 : ℕ) : ℝ) * (Real.exp (-2) * Real.exp 1) := by ring
            _ = ((d + 1 : ℕ) : ℝ) * Real.exp (-1) := by rw [heq]
        have hsz : (1 : ℝ) ≤ (Φ.size : ℝ) := by
          exact_mod_cast (Φ.one_le_depth_iff_one_le_size.mp hdep1)
        have hpow_ge : (Real.exp (Real.exp (-1))) ^ (d + 1) ≤ C_ross15 ^ (d + 1) :=
          pow_le_pow_left₀ (Real.exp_pos _).le exp_exp_neg_one_lt_C_ross15.le (d + 1)
        have hrhs : 1 ≤ (Φ.size : ℝ) * C_ross15 ^ (d + 1) /
            Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
          rw [le_div_iff₀ (Real.exp_pos _), one_mul]
          calc
            Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
                ≤ (Real.exp (Real.exp (-1))) ^ (d + 1) := hden
            _ ≤ C_ross15 ^ (d + 1) := hpow_ge
            _ ≤ (Φ.size : ℝ) * C_ross15 ^ (d + 1) :=
                  le_mul_of_one_le_left (by positivity) hsz
        exact (gridProb_le_one G _).trans hrhs
      · -- Main inductive step: `exp (d + 1) ≤ ℓ`.
        push Not at htriv
        have hℓ_ge : Real.exp ((d + 1 : ℕ) : ℝ) ≤ ℓ := htriv
        have hℓ_pow_e : Real.exp 1 ≤ ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
          have hexp_eq : (Real.exp ((d + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) = Real.exp 1 := by
            rw [← Real.exp_mul]; congr 1; field_simp
          rw [← hexp_eq]
          exact Real.rpow_le_rpow (Real.exp_pos _).le hℓ_ge (by positivity)
        have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (Real.exp_pos _) hℓ_ge
        -- Define sequences `k_i` and `α_i`, and finite cutoff `M` where `1 < α M`.
        let kseq : ℕ → ℝ := fun i =>
          Real.exp ((i : ℝ) - 1) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
        let αseq : ℕ → ℝ := fun i =>
          kseq i / (((cSw : ℝ) ^ (d + 1)) * ℓ)
        have hk0_ge1 : 1 ≤ kseq 0 := by
          dsimp only [kseq]
          simp only [Nat.cast_zero, zero_sub]
          have hmul := mul_le_mul_of_nonneg_left hℓ_pow_e (Real.exp_pos (-1)).le
          have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
          linarith
        have hk_ge1 : ∀ i, 1 ≤ kseq i := fun i => by
          have hk0 : kseq 0 ≤ kseq i := by
            dsimp only [kseq]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
            simp only [Nat.cast_zero, zero_sub]
            linarith [Nat.cast_nonneg (α := ℝ) i]
          exact hk0_ge1.trans hk0
        have hα_pos : ∀ i, 0 < αseq i := fun i => by dsimp only [αseq, kseq]; positivity
        have hα_mono : ∀ {i j}, i ≤ j → αseq i ≤ αseq j := fun {i j} hij => by
          dsimp only [αseq, kseq]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by gcongr)) (by positivity)) (by positivity)
        have hα0_lt1 : αseq 0 < 1 := by
          dsimp only [αseq, kseq]
          simp only [Nat.cast_zero, zero_sub]
          have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          have hℓ_d : 1 ≤ ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
            Real.one_le_rpow ((Real.one_le_exp (by positivity)).trans hℓ_ge) (by positivity)
          have hℓ_1 : ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ ℓ := by
            conv_rhs => rw [← Real.rpow_one ℓ]
            have hge1 : 1 ≤ ℓ := (Real.one_le_exp (by positivity)).trans hℓ_ge
            refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
            rw [div_le_one (by positivity)]
            exact_mod_cast (by omega : 1 ≤ d + 1)
          have hden_ge : 1 < (cSw : ℝ) ^ (d + 1) := by
            have : 1 < cSw ^ (d + 1) := Nat.one_lt_pow (by omega) (by simp [cSw])
            exact_mod_cast this
          rw [div_lt_one (by positivity)]
          calc
            Real.exp (-1) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
                < 1 * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
                  mul_lt_mul_of_pos_right he1 (by positivity)
            _ ≤ 1 * ℓ := mul_le_mul_of_nonneg_left hℓ_1 zero_le_one
            _ = ℓ := one_mul _
            _ < (cSw : ℝ) ^ (d + 1) * ℓ := lt_mul_of_one_lt_left hℓ_pos hden_ge
        let M : ℕ := Nat.ceil ((((cSw : ℝ) ^ (d + 1)) * ℓ) / ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) + 2
        have hαM_gt1 : 1 < αseq M := by
          have hge_exp : (M : ℝ) ≤ Real.exp ((M : ℝ) - 1) := by
            linarith [Real.add_one_le_exp ((M : ℝ) - 1)]
          have hM_gt : (((cSw : ℝ) ^ (d + 1)) * ℓ) / ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) < (M : ℝ) := by
            have hc := Nat.le_ceil
              ((((cSw : ℝ) ^ (d + 1)) * ℓ) / ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
            dsimp only [M]; push_cast at hc ⊢; linarith
          dsimp only [αseq, kseq]
          rw [one_lt_div (by positivity)]
          have hlhs : ((cSw : ℝ) ^ (d + 1)) * ℓ <
              (M : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
            rwa [← div_lt_iff₀ (by positivity)]
          exact hlhs.trans_le (mul_le_mul_of_nonneg_right hge_exp (by positivity))
        -- Refine `G` by adjoining all `αseq m ≤ 1` for `m ≤ M`.
        let ptsα : Finset ℝ :=
          ((Finset.range (M + 1)).image αseq).filter (fun r => 0 ≤ r ∧ r ≤ 1)
        let G₁ : PartitionGrid := G.refine ptsα (fun _ hr => (Finset.mem_filter.mp hr).2)
        have hsubG : Set.range G.pts ⊆ Set.range G₁.pts := G.subset_refine ptsα _
        have hQ₁ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G₁.pts :=
          fun q hq => hsubG (hQ q hq)
        have hα_in_G₁ : ∀ m : ℕ, m ≤ M → αseq m ≤ 1 → αseq m ∈ Set.range G₁.pts := by
          intro m hm hm1
          exact G.mem_refine ptsα _
            (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩,
              (hα_pos m).le, hm1⟩)
        have hprob_proj :
            gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ)) =
              gridProb G₁ (fun ω => (stopTime G₁ ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ)) := by
          symm
          exact gridProb_proj hsubG _ _ (fun ω => by rw [stopTime_proj hsubG Φ ω hQ])
        rw [hprob_proj]
        -- Extract `cs` from `Φ`.
        have hmain_cs : ∀ (cs : List (UBFormula n)), (Φ = .andList cs ∨ Φ = .orList cs) →
            gridProb G₁ (fun ω => (stopTime G₁ ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ)) ≤
              (Φ.size : ℝ) * C_ross15 ^ (d + 1) /
                Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
          intro cs hcs
          let csPos : Finset (UBFormula n) := cs.toFinset.filter (fun c => 1 ≤ c.depth)
          let evA : GridSample G₁ n → Prop := fun ω => (stopMinP G₁ ω Φ : ℝ) ≤ αseq 0
          let evB : ℕ → GridSample G₁ n → Prop := fun i ω =>
            ∃ ψ ∈ csPos, (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1) ∧
              Nat.ceil (kseq i) ≤
                dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopTime G₁ ω ψ : ℝ)))
          let evC : ℕ → ℕ → GridSample G₁ n → Prop := fun i j ω =>
            ∃ ψ ∈ csPos, αseq (i + j + 1) < (stopTime G₁ ω ψ : ℝ) ∧
              (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + j + 2) ∧
              Nat.ceil (kseq i) ≤
                dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (αseq (i + 1))))
          -- Cover `{q(Φ) ≤ 1/(cSw^{d+2} ℓ)}` by `evA ∨ (∃ i < M, evB i) ∨ (∃ i < M, ∃ j < M, evC i j)`.
          have hcover : ∀ ω : GridSample G₁ n,
              (stopTime G₁ ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ) →
              evA ω ∨ (∃ i ∈ Finset.range M, evB i ω) ∨
                (∃ i ∈ Finset.range M, ∃ j ∈ Finset.range M, evC i j ω) := by
            intro ω hω
            by_cases hA : (stopMinP G₁ ω Φ : ℝ) ≤ αseq 0
            · exact Or.inl hA
            · right
              have hA' : αseq 0 < (stopMinP G₁ ω Φ : ℝ) := lt_of_not_ge hA
              have hp_le1 : (stopMinP G₁ ω Φ : ℝ) ≤ 1 := by
                exact_mod_cast (stopMinP_mem_and_bounds G₁ ω Φ).2.2
              have hp_ltM : (stopMinP G₁ ω Φ : ℝ) < αseq M := hp_le1.trans_lt hαM_gt1
              have hex_i : ∃ i < M, αseq i < (stopMinP G₁ ω Φ : ℝ) ∧
                  (stopMinP G₁ ω Φ : ℝ) ≤ αseq (i + 1) := by
                have hfind : ∀ m : ℕ, (stopMinP G₁ ω Φ : ℝ) ≤ αseq m →
                    ∃ i < m, αseq i < (stopMinP G₁ ω Φ : ℝ) ∧
                    (stopMinP G₁ ω Φ : ℝ) ≤ αseq (i + 1) := by
                  intro m
                  induction m with
                  | zero => intro hm; exfalso; linarith
                  | succ m ihm =>
                      intro hsm
                      by_cases hm : (stopMinP G₁ ω Φ : ℝ) ≤ αseq m
                      · obtain ⟨i, hi, hlt, hle⟩ := ihm hm
                        exact ⟨i, by omega, hlt, hle⟩
                      · exact ⟨m, Nat.lt_succ_self m, lt_of_not_ge hm, hsm⟩
                exact hfind M hp_ltM.le
              obtain ⟨i, hiM, hi_lt, hi_le⟩ := hex_i
              have hst_eq : (stopTime G₁ ω Φ : ℝ) =
                  (stopMinP G₁ ω Φ : ℝ) / ((cSw : ℝ) * (stopMaxK G₁ ω Φ : ℝ)) := by
                rw [stopTime_eq_div G₁ ω Φ hdep1]; push_cast; rfl
              have hk_lt : kseq i < (stopMaxK G₁ ω Φ : ℝ) := by
                have hdiv_le : (stopMinP G₁ ω Φ : ℝ) / ((cSw : ℝ) * (stopMaxK G₁ ω Φ : ℝ)) ≤
                    1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ) := hst_eq ▸ hω
                have hk_pos : 0 < (stopMaxK G₁ ω Φ : ℝ) := by
                  exact_mod_cast (stopMaxK_bounds G₁ ω Φ).1
                have hden1 : 0 < (cSw : ℝ) * (stopMaxK G₁ ω Φ : ℝ) := by positivity
                have hden2 : 0 < (cSw : ℝ) ^ (d + 1 + 1) * ℓ := by positivity
                rw [div_le_div_iff₀ hden1 hden2, one_mul] at hdiv_le
                have hmul_lt : kseq i / (((cSw : ℝ) ^ (d + 1)) * ℓ) *
                    (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ) <
                    (stopMinP G₁ ω Φ : ℝ) * (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ) :=
                  mul_lt_mul_of_pos_right hi_lt hden2
                have hlhs_eq : kseq i / (((cSw : ℝ) ^ (d + 1)) * ℓ) *
                    (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ) = (cSw : ℝ) * kseq i := by
                  have hsub_pos : (0 : ℝ) < ((cSw : ℝ) ^ (d + 1)) * ℓ := by positivity
                  rw [show (cSw : ℝ) ^ (d + 1 + 1) * ℓ =
                      (cSw : ℝ) * (((cSw : ℝ) ^ (d + 1)) * ℓ) by rw [pow_succ']; ring]
                  field_simp [hsub_pos.ne']
                rw [hlhs_eq] at hmul_lt
                exact lt_of_mul_lt_mul_left (hmul_lt.trans_le hdiv_le) hcSw_pos.le
              have hki_ge1 : 1 ≤ kseq i := hk_ge1 i
              have hkmax_ge2 : 2 ≤ stopMaxK G₁ ω Φ := by
                have h2 : (1 : ℝ) < (stopMaxK G₁ ω Φ : ℝ) := hki_ge1.trans_lt hk_lt
                have h2nat : 1 < stopMaxK G₁ ω Φ := by exact_mod_cast h2
                omega
              have hk_eq : stopMaxK G₁ ω Φ = max 1 (natListMax (cs.map (fun ψ =>
                  dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopMinP G₁ ω Φ : ℝ)))))) := by
                rcases hcs with rfl | rfl <;> simp [stopMaxK, stopMinP]
              have hmax_pos : 0 < natListMax (cs.map (fun ψ =>
                  dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopMinP G₁ ω Φ : ℝ))))) := by
                rw [hk_eq] at hkmax_ge2
                omega
              obtain ⟨ψ, hψ_cs, hψ_eq⟩ := List.mem_map.mp (natListMax_mem_of_pos hmax_pos)
              have hψ_dt_eq : stopMaxK G₁ ω Φ =
                  dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopMinP G₁ ω Φ : ℝ))) := by
                rw [hk_eq, ← hψ_eq]
                omega
              have hψ_dt_gt : kseq i <
                  (dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopMinP G₁ ω Φ : ℝ))) : ℝ) := by
                rwa [← hψ_dt_eq]
              have hψ_dt_ceil : Nat.ceil (kseq i) ≤
                  dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopMinP G₁ ω Φ : ℝ))) :=
                Nat.ceil_le.mpr hψ_dt_gt.le
              have hψ_dep : 1 ≤ ψ.depth := by
                by_contra h0
                have hψ0 : ψ.depth = 0 := by omega
                have hle1 := dtDepth_restrictBool_le_one_of_depth_zero hψ0
                  (gridRestrict G₁ ω (stopMinP G₁ ω Φ : ℝ))
                omega
              have hψ_pos : ψ ∈ csPos :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hψ_cs, hψ_dep⟩
              by_cases hψ_le : (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1)
              · refine Or.inl ⟨i, Finset.mem_range.mpr hiM, ψ, hψ_pos, hψ_le, ?_⟩
                have hpm_le : (stopMinP G₁ ω Φ : ℝ) ≤ (stopTime G₁ ω ψ : ℝ) := by
                  rcases hcs with rfl | rfl <;>
                  · exact_mod_cast ratListMin_le_of_mem (List.mem_map_of_mem hψ_cs)
                have hext := gridRestrict_extends G₁ ω hpm_le
                exact hψ_dt_ceil.trans (dtDepth_restrictBool_le_of_restrExtends ψ.eval hext)
              · push Not at hψ_le
                have hψ_le1 : (stopTime G₁ ω ψ : ℝ) ≤ 1 := by
                  exact_mod_cast (stopTime_pos_le_one G₁ ω ψ).2
                have hψ_ltM : (stopTime G₁ ω ψ : ℝ) < αseq M := hψ_le1.trans_lt hαM_gt1
                have hi1_ltM : i + 1 < M := by
                  by_contra hge
                  have hmle : M ≤ i + 1 := by omega
                  linarith [hα_mono hmle]
                have hex_j : ∃ j < M - (i + 1),
                    αseq (i + j + 1) < (stopTime G₁ ω ψ : ℝ) ∧
                    (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + j + 2) := by
                  clear hω
                  have hrec : ∀ m : ℕ, i + 1 + m ≤ M →
                      αseq (i + 1) < (stopTime G₁ ω ψ : ℝ) →
                      (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1 + m) →
                      ∃ j < m, αseq (i + j + 1) < (stopTime G₁ ω ψ : ℝ) ∧
                        (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + j + 2) := by
                    intro m
                    induction m with
                    | zero => intro _ h1 h2; exfalso; linarith
                    | succ m ihm =>
                        intro _ h1 h2
                        by_cases hm : (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1 + m)
                        · obtain ⟨j, hj, hlt, hle⟩ := ihm (by omega) h1 hm
                          exact ⟨j, by omega, hlt, hle⟩
                        · refine ⟨m, Nat.lt_succ_self m, ?_, ?_⟩
                          · simpa only [show i + 1 + m = i + m + 1 by omega] using lt_of_not_ge hm
                          · simpa only [show i + 1 + (m + 1) = i + m + 2 by omega] using h2
                  have hmle : i + 1 + (M - (i + 1)) = M := by omega
                  exact hrec (M - (i + 1)) hmle.le hψ_le (by rw [hmle]; exact hψ_ltM.le)
                obtain ⟨j, hj_lt, hj_gt, hj_le⟩ := hex_j
                have hjM : j < M := by omega
                refine Or.inr ⟨i, Finset.mem_range.mpr hiM, j,
                  Finset.mem_range.mpr hjM, ψ, hψ_pos, hj_gt, hj_le, ?_⟩
                have hext := gridRestrict_extends G₁ ω hi_le
                exact hψ_dt_ceil.trans (dtDepth_restrictBool_le_of_restrExtends ψ.eval hext)
          -- Bound `gridProb G₁ evA`.
          have hprobA : gridProb G₁ evA ≤
              (∑ ψ ∈ csPos, (ψ.size : ℝ)) * (C_ross15 ^ d /
                Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
            have hA_sub : gridProb G₁ evA ≤
                ∑ ψ ∈ csPos, gridProb G₁ (fun ω => (stopTime G₁ ω ψ : ℝ) ≤ αseq 0) := by
              have h1 : gridProb G₁ evA ≤
                  gridProb G₁ (fun ω => ∃ ψ ∈ csPos, (stopTime G₁ ω ψ : ℝ) ≤ αseq 0) := by
                apply gridProb_mono G₁; intro ω hω
                have hne : cs.map (stopTime G₁ ω) ≠ [] := by
                  intro hnil
                  have hp1 : stopMinP G₁ ω Φ = 1 := by
                    rcases hcs with rfl | rfl <;>
                    · simp [stopMinP, List.map_eq_nil_iff.mp hnil, ratListMin]
                  have : (stopMinP G₁ ω Φ : ℝ) = 1 := by rw [hp1]; push_cast; rfl
                  linarith [hα0_lt1]
                obtain ⟨ψ, hψ_cs, heq⟩ := List.mem_map.mp (ratListMin_mem hne)
                have hψ_st : (stopTime G₁ ω ψ : ℝ) = (stopMinP G₁ ω Φ : ℝ) := by
                  rcases hcs with rfl | rfl <;> simp [stopMinP, heq]
                have hψ_lt1 : (stopTime G₁ ω ψ : ℝ) < 1 := hψ_st ▸ hω.trans_lt hα0_lt1
                have hψ_dep : 1 ≤ ψ.depth := by
                  by_contra h0
                  have hψ0 : ψ.depth = 0 := by omega
                  have hst1 : stopTime G₁ ω ψ = 1 := by
                    cases ψ with
                    | const _ | lit _ => simp [stopTime]
                    | andList _ | orList _ => simp [UBFormula.depth] at hψ0
                  rw [hst1] at hψ_lt1; norm_num at hψ_lt1
                exact ⟨ψ, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hψ_cs, hψ_dep⟩,
                  hψ_st ▸ hω⟩
              exact h1.trans (gridProb_exists_le_sum G₁ _ _)
            let ℓ_A : ℝ := Real.exp 1 * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))
            have hℓ_A_pos : 0 < ℓ_A := by positivity
            have hα0_eq : αseq 0 = 1 / (((cSw : ℝ) ^ (d + 1)) * ℓ_A) := by
              dsimp only [αseq, kseq, ℓ_A]
              simp only [Nat.cast_zero, zero_sub]
              have hpow_eq : ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * ℓ⁻¹ =
                  (ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))⁻¹ := by
                rw [← Real.rpow_neg hℓ_pos.le, ← Real.rpow_neg_one ℓ, ← Real.rpow_add hℓ_pos]
                congr 1; field_simp; push_cast; ring
              rw [show Real.exp (-1) = (Real.exp 1)⁻¹ from Real.exp_neg 1]
              calc
                (Real.exp 1)⁻¹ * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) / ((cSw : ℝ) ^ (d + 1) * ℓ)
                    = (Real.exp 1)⁻¹ * ((cSw : ℝ) ^ (d + 1))⁻¹ *
                        (ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * ℓ⁻¹) := by
                      rw [div_eq_mul_inv, mul_inv]; ring
                _ = (Real.exp 1)⁻¹ * ((cSw : ℝ) ^ (d + 1))⁻¹ *
                      (ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))⁻¹ := by rw [hpow_eq]
                _ = 1 / ((cSw : ℝ) ^ (d + 1) * (Real.exp 1 * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
                      rw [one_div, mul_inv, mul_inv]; ring
            have htermA : ∀ ψ ∈ csPos,
                gridProb G₁ (fun ω => (stopTime G₁ ω ψ : ℝ) ≤ αseq 0) ≤
                  (ψ.size : ℝ) * (C_ross15 ^ d /
                    Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
              intro ψ hψ
              obtain ⟨hψ_cs, hψ_dep⟩ := Finset.mem_filter.mp hψ
              have hψ_d : ψ.depth ≤ d + 1 := by
                rcases hcs with rfl | rfl <;>
                · have hmax : UBFormula.depthMax cs ≤ d + 1 := by
                    simp [UBFormula.depth] at hdep_le; omega
                  exact (UBFormula.depth_le_depthMax (List.mem_toFinset.mp hψ_cs)).trans hmax
              have hQ_ψ : ∀ q ∈ rationalThresholds n ψ.depth, (q : ℝ) ∈ Set.range G₁.pts :=
                fun q hq => hQ₁ q (rationalThresholds_mono n (by
                  rcases hcs with rfl | rfl <;>
                  · exact (UBFormula.depth_le_depthMax (List.mem_toFinset.mp hψ_cs)).trans
                      (by simp [UBFormula.depth])) hq)
              have hih := ih ψ hψ_dep hψ_d G₁ hQ_ψ hℓ_A_pos
              rw [← hα0_eq] at hih
              have hexp_le :
                  Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
                    Real.exp (-2) * (d : ℝ) * ℓ_A ^ ((1 : ℝ) / (d : ℝ)) := by
                dsimp only [ℓ_A]
                rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
                  ← Real.rpow_mul hℓ_pos.le]
                have hexp_pow : ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (d : ℝ)) =
                    (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hd_pos]
                rw [hexp_pow, one_mul]
                have hexp1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
                  linarith [Real.add_one_le_exp (1 / (d : ℝ))]
                have hdm : ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) * Real.exp (1 / (d : ℝ)) := by
                  calc
                    ((d + 1 : ℕ) : ℝ) = (d : ℝ) * (1 + 1 / (d : ℝ)) := by
                        push_cast; field_simp [ne_of_gt hd_pos]
                    _ ≤ (d : ℝ) * Real.exp (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hexp1 hd_pos.le
                have h1 := mul_le_mul_of_nonneg_left hdm (Real.exp_pos (-2)).le
                have h2 := mul_le_mul_of_nonneg_right h1
                  (Real.rpow_nonneg hℓ_pos.le ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
                linarith [show Real.exp (-2) * ((d : ℝ) * Real.exp (1 / (d : ℝ))) *
                    ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) =
                    Real.exp (-2) * (d : ℝ) * (Real.exp ((1 : ℝ) / (d : ℝ)) *
                    ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) by ring]
              have hdiv_le := div_le_div_of_nonneg_left
                (mul_nonneg (Nat.cast_nonneg ψ.size) (pow_nonneg hC_pos.le d))
                (Real.exp_pos _) (Real.exp_le_exp.mpr hexp_le)
              calc
                gridProb G₁ (fun ω => (stopTime G₁ ω ψ : ℝ) ≤ αseq 0)
                    ≤ (ψ.size : ℝ) * C_ross15 ^ d /
                        Real.exp (Real.exp (-2) * (d : ℝ) * ℓ_A ^ ((1 : ℝ) / (d : ℝ))) := hih
                _ ≤ (ψ.size : ℝ) * C_ross15 ^ d /
                        Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
                          ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := hdiv_le
                _ = (ψ.size : ℝ) * (C_ross15 ^ d /
                        Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
                          ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by ring
            exact (hA_sub.trans (Finset.sum_le_sum htermA)).trans (by rw [← Finset.sum_mul])
          -- Bound `gridProb G₁ (evB i)` and `gridProb G₁ (evC i j)` and combine via union bound.
          have hprobB : ∀ i ∈ Finset.range M, gridProb G₁ (evB i) ≤
              (∑ ψ ∈ csPos, (ψ.size : ℝ)) * C_ross15 ^ d * (bExpTerm i /
                Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
            intro i _
            have hB_sub : gridProb G₁ (evB i) ≤ ∑ ψ ∈ csPos, gridProb G₁ (fun ω =>
                (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1) ∧
                  Nat.ceil (kseq i) ≤
                    dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopTime G₁ ω ψ : ℝ)))) :=
              gridProb_exists_le_sum G₁ csPos _
            have htermB : ∀ ψ ∈ csPos, gridProb G₁ (fun ω =>
                  (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1) ∧
                    Nat.ceil (kseq i) ≤
                      dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopTime G₁ ω ψ : ℝ)))) ≤
                (ψ.size : ℝ) * C_ross15 ^ d * (bExpTerm i /
                  Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
              intro ψ hψ
              obtain ⟨hψ_cs, hψ_dep⟩ := Finset.mem_filter.mp hψ
              have hψ_d : ψ.depth ≤ d + 1 := by
                rcases hcs with rfl | rfl <;>
                · have hmax : UBFormula.depthMax cs ≤ d + 1 := by
                    simp [UBFormula.depth] at hdep_le; omega
                  exact (UBFormula.depth_le_depthMax (List.mem_toFinset.mp hψ_cs)).trans hmax
              have hQ_ψ : ∀ q ∈ rationalThresholds n ψ.depth, (q : ℝ) ∈ Set.range G₁.pts :=
                fun q hq => hQ₁ q (rationalThresholds_mono n (by
                  rcases hcs with rfl | rfl <;>
                  · exact (UBFormula.depth_le_depthMax (List.mem_toFinset.mp hψ_cs)).trans
                      (by simp [UBFormula.depth])) hq)
              let S_B : Finset ℚ := (rationalThresholds n ψ.depth).filter (fun q => (q : ℝ) ≤ αseq (i + 1))
              have hrewB : gridProb G₁ (fun ω => (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1) ∧
                    Nat.ceil (kseq i) ≤
                      dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopTime G₁ ω ψ : ℝ)))) =
                  gridProb G₁ (fun ω => stopTime G₁ ω ψ ∈ S_B ∧
                    Nat.ceil (kseq i) ≤
                      dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (stopTime G₁ ω ψ : ℝ)))) := by
                congr 1; funext ω; apply propext
                constructor
                · rintro ⟨hq, ht⟩
                  exact ⟨Finset.mem_filter.mpr ⟨stopTime_mem_rationalThresholds G₁ ω ψ, hq⟩, ht⟩
                · rintro ⟨hm, ht⟩; exact ⟨(Finset.mem_filter.mp hm).2, ht⟩
              have hswB := lemma9_self_switching_le_exp G₁ ψ hψ_dep hQ_ψ S_B (Finset.filter_subset _ _)
                (Nat.ceil (kseq i))
              have hprob_S : gridProb G₁ (fun ω => stopTime G₁ ω ψ ∈ S_B) ≤
                  gridProb G₁ (fun ω => (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1)) :=
                gridProb_mono G₁ (fun _ hm => (Finset.mem_filter.mp hm).2)
              let ℓ_B : ℝ := Real.exp (-(i : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))
              have hℓ_B_pos : 0 < ℓ_B := by positivity
              have hα_B : αseq (i + 1) = 1 / (((cSw : ℝ) ^ (d + 1)) * ℓ_B) := by
                dsimp only [αseq, kseq, ℓ_B]
                have hexp_eq : Real.exp (((i + 1 : ℕ) : ℝ) - 1) = (Real.exp (-(i : ℝ)))⁻¹ := by
                  rw [← Real.exp_neg]; congr 1; push_cast; ring
                have hpow_eq : ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * ℓ⁻¹ =
                    (ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))⁻¹ := by
                  rw [← Real.rpow_neg hℓ_pos.le, ← Real.rpow_neg_one ℓ, ← Real.rpow_add hℓ_pos]
                  congr 1; field_simp; push_cast; ring
                rw [hexp_eq]
                calc
                  (Real.exp (-(i : ℝ)))⁻¹ * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) /
                        ((cSw : ℝ) ^ (d + 1) * ℓ)
                      = (Real.exp (-(i : ℝ)))⁻¹ * ((cSw : ℝ) ^ (d + 1))⁻¹ *
                          (ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * ℓ⁻¹) := by
                        rw [div_eq_mul_inv, mul_inv]; ring
                  _ = (Real.exp (-(i : ℝ)))⁻¹ * ((cSw : ℝ) ^ (d + 1))⁻¹ *
                        (ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))⁻¹ := by rw [hpow_eq]
                  _ = 1 / ((cSw : ℝ) ^ (d + 1) *
                        (Real.exp (-(i : ℝ)) * ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
                        rw [one_div, mul_inv, mul_inv]; ring
              have hih := ih ψ hψ_dep hψ_d G₁ hQ_ψ hℓ_B_pos
              rw [← hα_B] at hih
              have hcomb := bExp_combine hd hℓ_ge i
              have hstep := (hrewB.trans_le hswB).trans
                (mul_le_mul_of_nonneg_left (hprob_S.trans hih) (by positivity))
              calc
                gridProb G₁ (fun ω => (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + 1) ∧ _)
                    ≤ (1 / Real.exp 1) ^ Nat.ceil (kseq i) *
                        ((ψ.size : ℝ) * C_ross15 ^ d /
                          Real.exp (Real.exp (-2) * (d : ℝ) * ℓ_B ^ ((1 : ℝ) / (d : ℝ)))) := hstep
                _ = (ψ.size : ℝ) * C_ross15 ^ d *
                      ((1 / Real.exp 1) ^ Nat.ceil (kseq i) /
                        Real.exp (Real.exp (-2) * (d : ℝ) * ℓ_B ^ ((1 : ℝ) / (d : ℝ)))) := by ring
                _ ≤ (ψ.size : ℝ) * C_ross15 ^ d * (bExpTerm i /
                      Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
                        ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) :=
                      mul_le_mul_of_nonneg_left hcomb (by positivity)
            exact (hB_sub.trans (Finset.sum_le_sum htermB)).trans (by rw [← Finset.sum_mul, ← Finset.sum_mul])
          have hprobC : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, gridProb G₁ (evC i j) ≤
              (∑ ψ ∈ csPos, (ψ.size : ℝ)) * C_ross15 ^ d * (cExpTerm i j /
                Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
            intro i hi j hj
            by_cases h1 : 1 ≤ αseq (i + j + 1)
            · have hzero : gridProb G₁ (evC i j) = 0 := by
                unfold gridProb
                apply Finset.sum_eq_zero; intro ω _
                have hnot : ¬ evC i j ω := by
                  rintro ⟨ψ, _, hgt, _, _⟩
                  have hle1 : (stopTime G₁ ω ψ : ℝ) ≤ 1 := by
                    exact_mod_cast (stopTime_pos_le_one G₁ ω ψ).2
                  linarith
                simp [hnot]
              rw [hzero]
              exact mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
                (pow_nonneg hC_pos.le d)) (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            · push Not at h1
              have hα1_le : αseq (i + 1) ≤ 1 := (hα_mono (by omega : i + 1 ≤ i + j + 1)).trans h1.le
              have hi1_leM : i + 1 ≤ M := by
                by_contra hlt
                have hm : M ≤ i + 1 := by omega
                linarith [hαM_gt1, hα_mono hm]
              have hα1_G₁ : αseq (i + 1) ∈ Set.range G₁.pts := hα_in_G₁ (i + 1) hi1_leM hα1_le
              have hC_sub : gridProb G₁ (evC i j) ≤ ∑ ψ ∈ csPos, gridProb G₁ (fun ω =>
                  αseq (i + j + 1) < (stopTime G₁ ω ψ : ℝ) ∧
                    (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + j + 2) ∧
                    Nat.ceil (kseq i) ≤
                      dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (αseq (i + 1))))) :=
                gridProb_exists_le_sum G₁ csPos _
              have htermC : ∀ ψ ∈ csPos, gridProb G₁ (fun ω =>
                    αseq (i + j + 1) < (stopTime G₁ ω ψ : ℝ) ∧
                      (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + j + 2) ∧
                      Nat.ceil (kseq i) ≤
                        dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (αseq (i + 1))))) ≤
                  (ψ.size : ℝ) * C_ross15 ^ d * (cExpTerm i j /
                    Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
                      ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
                intro ψ hψ
                obtain ⟨hψ_cs, hψ_dep⟩ := Finset.mem_filter.mp hψ
                have hψ_d : ψ.depth ≤ d + 1 := by
                  rcases hcs with rfl | rfl <;>
                  · have hmax : UBFormula.depthMax cs ≤ d + 1 := by
                      simp [UBFormula.depth] at hdep_le; omega
                    exact (UBFormula.depth_le_depthMax (List.mem_toFinset.mp hψ_cs)).trans hmax
                have hQ_ψ : ∀ q ∈ rationalThresholds n ψ.depth, (q : ℝ) ∈ Set.range G₁.pts :=
                  fun q hq => hQ₁ q (rationalThresholds_mono n (by
                    rcases hcs with rfl | rfl <;>
                    · exact (UBFormula.depth_le_depthMax (List.mem_toFinset.mp hψ_cs)).trans
                        (by simp [UBFormula.depth])) hq)
                let S_C : Finset ℚ := (rationalThresholds n ψ.depth).filter
                  (fun q => αseq (i + j + 1) < (q : ℝ) ∧ (q : ℝ) ≤ αseq (i + j + 2))
                have hrewC : gridProb G₁ (fun ω =>
                      αseq (i + j + 1) < (stopTime G₁ ω ψ : ℝ) ∧
                        (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + j + 2) ∧
                        Nat.ceil (kseq i) ≤
                          dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (αseq (i + 1))))) =
                    gridProb G₁ (fun ω => stopTime G₁ ω ψ ∈ S_C ∧
                      Nat.ceil (kseq i) ≤
                        dtDepth (restrictBool ψ.eval (gridRestrict G₁ ω (αseq (i + 1))))) := by
                  congr 1; funext ω; apply propext
                  constructor
                  · rintro ⟨hgt, hle, ht⟩
                    exact ⟨Finset.mem_filter.mpr ⟨stopTime_mem_rationalThresholds G₁ ω ψ, hgt, hle⟩, ht⟩
                  · rintro ⟨hm, ht⟩
                    have hf := (Finset.mem_filter.mp hm).2
                    exact ⟨hf.1, hf.2, ht⟩
                let α_r : ℝ := αseq (i + 1) / αseq (i + j + 1)
                have hα_r_eq : α_r = Real.exp (-(j : ℝ)) := by
                  dsimp only [α_r, αseq, kseq]
                  have hdiv_pos : 0 < ((cSw : ℝ) ^ (d + 1)) * ℓ := by positivity
                  have hr_pos : 0 < ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by positivity
                  rw [div_div_div_cancel_right₀ hdiv_pos.ne', mul_div_mul_right _ _ hr_pos.ne',
                    ← Real.exp_sub]
                  congr 1; push_cast; ring
                have hα_r0 : 0 ≤ α_r := by positivity
                have hα_r1 : α_r ≤ 1 := by
                  rw [hα_r_eq, Real.exp_le_one_iff]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
                have hS_C_le : ∀ q ∈ S_C, αseq (i + 1) ≤ α_r * (q : ℝ) := by
                  intro q hq
                  have hq_gt : αseq (i + j + 1) < (q : ℝ) := (Finset.mem_filter.mp hq).2.1
                  have h1 : αseq (i + 1) = α_r * αseq (i + j + 1) := by
                    dsimp only [α_r]; field_simp [(hα_pos _).ne']
                  rw [h1]
                  exact mul_le_mul_of_nonneg_left hq_gt.le hα_r0
                have hswC := lemma9_cond_switching_exp G₁ ψ hψ_dep hQ_ψ (hα_pos _).le hα1_G₁
                  hα_r0 hα_r1 S_C (Finset.filter_subset _ _) hS_C_le (Nat.ceil (kseq i))
                have hbase_eq : α_r / Real.exp 1 = Real.exp (-((j : ℝ) + 1)) := by
                  rw [hα_r_eq, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
                have hprob_S : gridProb G₁ (fun ω => stopTime G₁ ω ψ ∈ S_C) ≤
                    gridProb G₁ (fun ω => (stopTime G₁ ω ψ : ℝ) ≤ αseq (i + j + 2)) :=
                  gridProb_mono G₁ (fun _ hm => (Finset.mem_filter.mp hm).2.2)
                let ℓ_C : ℝ := Real.exp (-((i + j + 1 : ℕ) : ℝ)) *
                  ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))
                have hℓ_C_pos : 0 < ℓ_C := by positivity
                have hα_C : αseq (i + j + 2) = 1 / (((cSw : ℝ) ^ (d + 1)) * ℓ_C) := by
                  dsimp only [αseq, kseq, ℓ_C]
                  have hexp_eq : Real.exp (((i + j + 2 : ℕ) : ℝ) - 1) =
                      (Real.exp (-((i + j + 1 : ℕ) : ℝ)))⁻¹ := by
                    rw [← Real.exp_neg]; congr 1; push_cast; ring
                  have hpow_eq : ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * ℓ⁻¹ =
                      (ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))⁻¹ := by
                    rw [← Real.rpow_neg hℓ_pos.le, ← Real.rpow_neg_one ℓ, ← Real.rpow_add hℓ_pos]
                    congr 1; field_simp; push_cast; ring
                  rw [hexp_eq]
                  calc
                    (Real.exp (-((i + j + 1 : ℕ) : ℝ)))⁻¹ * ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) /
                          ((cSw : ℝ) ^ (d + 1) * ℓ)
                        = (Real.exp (-((i + j + 1 : ℕ) : ℝ)))⁻¹ * ((cSw : ℝ) ^ (d + 1))⁻¹ *
                            (ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * ℓ⁻¹) := by
                          rw [div_eq_mul_inv, mul_inv]; ring
                    _ = (Real.exp (-((i + j + 1 : ℕ) : ℝ)))⁻¹ * ((cSw : ℝ) ^ (d + 1))⁻¹ *
                          (ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))⁻¹ := by rw [hpow_eq]
                    _ = 1 / ((cSw : ℝ) ^ (d + 1) *
                          (Real.exp (-((i + j + 1 : ℕ) : ℝ)) *
                            ℓ ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
                          rw [one_div, mul_inv, mul_inv]; ring
                have hih := ih ψ hψ_dep hψ_d G₁ hQ_ψ hℓ_C_pos
                rw [← hα_C] at hih
                have hcomb := cExp_combine hd hℓ_ge i j
                rw [hbase_eq] at hswC
                have hstep := (hrewC.trans_le hswC).trans
                  (mul_le_mul_of_nonneg_left (hprob_S.trans hih) (by positivity))
                calc
                  gridProb G₁ (fun ω => αseq (i + j + 1) < (stopTime G₁ ω ψ : ℝ) ∧ _)
                      ≤ (Real.exp (-((j : ℝ) + 1))) ^ Nat.ceil (kseq i) *
                          ((ψ.size : ℝ) * C_ross15 ^ d /
                            Real.exp (Real.exp (-2) * (d : ℝ) * ℓ_C ^ ((1 : ℝ) / (d : ℝ)))) := hstep
                  _ = (ψ.size : ℝ) * C_ross15 ^ d *
                        ((Real.exp (-((j : ℝ) + 1))) ^ Nat.ceil (kseq i) /
                          Real.exp (Real.exp (-2) * (d : ℝ) * ℓ_C ^ ((1 : ℝ) / (d : ℝ)))) := by ring
                  _ ≤ (ψ.size : ℝ) * C_ross15 ^ d * (cExpTerm i j /
                        Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
                          ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) :=
                        mul_le_mul_of_nonneg_left hcomb (by positivity)
              exact (hC_sub.trans (Finset.sum_le_sum htermC)).trans (by rw [← Finset.sum_mul, ← Finset.sum_mul])
          -- Combine `hprobA`, `hprobB`, and `hprobC` via union bounds and `C_ross15`.
          have hu1 := (gridProb_mono G₁ hcover).trans (gridProb_or_le G₁ _ _)
          have hu2 := gridProb_or_le G₁ (fun ω => ∃ i ∈ Finset.range M, evB i ω)
            (fun ω => ∃ i ∈ Finset.range M, ∃ j ∈ Finset.range M, evC i j ω)
          have huB := gridProb_exists_le_sum G₁ (Finset.range M) evB
          have huC1 := gridProb_exists_le_sum G₁ (Finset.range M)
            (fun i ω => ∃ j ∈ Finset.range M, evC i j ω)
          have huC2 : ∑ i ∈ Finset.range M,
              gridProb G₁ (fun ω => ∃ j ∈ Finset.range M, evC i j ω) ≤
              ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, gridProb G₁ (evC i j) :=
            Finset.sum_le_sum (fun i _ => gridProb_exists_le_sum G₁ (Finset.range M) (evC i))
          let denom : ℝ := Real.exp (Real.exp (-2) * ((d + 1 : ℕ) : ℝ) *
            ℓ ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
          let szSum : ℝ := ∑ ψ ∈ csPos, (ψ.size : ℝ)
          have htot_prob :
              gridProb G₁ (fun ω => (stopTime G₁ ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ)) ≤
                szSum * C_ross15 ^ d *
                  ((1 + ∑ i ∈ Finset.range M, (bExpTerm i + ∑ j ∈ Finset.range M, cExpTerm i j)) /
                    denom) := by
            have hB_sum : ∑ i ∈ Finset.range M, gridProb G₁ (evB i) ≤
                szSum * C_ross15 ^ d * ((∑ i ∈ Finset.range M, bExpTerm i) / denom) := by
              have := Finset.sum_le_sum hprobB
              rw [← Finset.mul_sum, ← Finset.sum_div] at this
              exact this
            have hC_sum : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, gridProb G₁ (evC i j) ≤
                szSum * C_ross15 ^ d *
                  ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, cExpTerm i j) / denom) := by
              have := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hprobC i hi))
              have hthis : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, gridProb G₁ (evC i j) ≤
                  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
                    szSum * C_ross15 ^ d * (cExpTerm i j / denom) := this
              have hsum_inner : ∀ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
                  szSum * C_ross15 ^ d * (cExpTerm i j / denom) =
                  szSum * C_ross15 ^ d * ((∑ j ∈ Finset.range M, cExpTerm i j) / denom) := by
                intro i _; rw [← Finset.mul_sum, ← Finset.sum_div]
              have hrhs_eq : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
                    szSum * C_ross15 ^ d * (cExpTerm i j / denom) =
                  szSum * C_ross15 ^ d *
                    ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, cExpTerm i j) / denom) := by
                rw [Finset.sum_congr rfl hsum_inner, ← Finset.mul_sum, ← Finset.sum_div]
              exact hthis.trans_eq hrhs_eq
            have hsum_add :
                (1 / denom + (∑ i ∈ Finset.range M, bExpTerm i) / denom +
                  (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, cExpTerm i j) / denom) =
                  (1 + ∑ i ∈ Finset.range M, (bExpTerm i + ∑ j ∈ Finset.range M, cExpTerm i j)) /
                    denom := by
              rw [← add_div, ← add_div, Finset.sum_add_distrib]
              ring
            calc
              gridProb G₁ (fun ω => (stopTime G₁ ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ))
                  ≤ gridProb G₁ evA + ∑ i ∈ Finset.range M, gridProb G₁ (evB i) +
                      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, gridProb G₁ (evC i j) := by
                    linarith
              _ ≤ szSum * C_ross15 ^ d * (1 / denom) +
                    szSum * C_ross15 ^ d * ((∑ i ∈ Finset.range M, bExpTerm i) / denom) +
                    szSum * C_ross15 ^ d *
                      ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, cExpTerm i j) / denom) := by
                    have hA' : gridProb G₁ evA ≤ szSum * C_ross15 ^ d * (1 / denom) :=
                      hprobA.trans_eq (by ring)
                    linarith
              _ = szSum * C_ross15 ^ d *
                    (1 / denom + (∑ i ∈ Finset.range M, bExpTerm i) / denom +
                      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, cExpTerm i j) / denom) := by
                    ring
              _ = szSum * C_ross15 ^ d *
                    ((1 + ∑ i ∈ Finset.range M, (bExpTerm i + ∑ j ∈ Finset.range M, cExpTerm i j)) /
                      denom) := by rw [hsum_add]
          have hseries_le :
              1 + ∑ i ∈ Finset.range M, (bExpTerm i + ∑ j ∈ Finset.range M, cExpTerm i j) ≤ C_ross15 := by
            have hinner : ∀ i ∈ Finset.range M,
                bExpTerm i + ∑ j ∈ Finset.range M, cExpTerm i j ≤ rowTerm i := by
              intro i _
              unfold rowTerm
              linarith [((summable_cExpTerm i).sum_le_tsum (Finset.range M)
                (fun j _ => show 0 ≤ cExpTerm i j from (Real.exp_pos _).le))]
            have houter : ∑ i ∈ Finset.range M, rowTerm i ≤ ∑' i : ℕ, rowTerm i :=
              summable_rowTerm.sum_le_tsum (Finset.range M) (fun i _ =>
                add_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _ => (Real.exp_pos _).le)))
            rw [C_ross15_eq]
            linarith [Finset.sum_le_sum hinner]
          have hsz_le : szSum ≤ (Φ.size : ℝ) := by
            rcases hcs with rfl | rfl <;> exact sum_posDepth_children_size_le cs
          calc
            gridProb G₁ (fun ω => (stopTime G₁ ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1 + 1)) * ℓ))
                ≤ szSum * C_ross15 ^ d * (C_ross15 / denom) := by
                    refine htot_prob.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                    exact div_le_div_of_nonneg_right hseries_le (by positivity)
            _ ≤ (Φ.size : ℝ) * C_ross15 ^ d * (C_ross15 / denom) := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsz_le (by positivity)) (by positivity)
            _ = (Φ.size : ℝ) * C_ross15 ^ (d + 1) / denom := by
                  rw [pow_succ]; ring
        cases Φ with
        | const _ | lit _ => simp [UBFormula.depth] at hdep1
        | andList cs => exact hmain_cs cs (Or.inl rfl)
        | orList cs => exact hmain_cs cs (Or.inr rfl)

/-- **Theorem 10 (Rossman Bounded-Depth Formula Tail Bound, Explicit Constant `C_ross15 < 7.85`):**
For every `d ≥ 1`, every unbounded fan-in formula `Φ : UBFormula n` with `1 ≤ Φ.depth ≤ d + 1`
(without any layeredness restriction), every `PartitionGrid G` covering `rationalThresholds n Φ.depth`,
and every `ℓ > 0`,
`Pr[stopTime G ω Φ ≤ 1 / (45^{d + 1} * ℓ)] ≤ Φ.size * C_ross15^d / exp(exp(-2) * d * ℓ^{1 / d})`. -/
theorem ross15_theorem10_tail_bound :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ {n : ℕ} (Φ : UBFormula n), 1 ≤ Φ.depth → Φ.depth ≤ d + 1 →
    ∀ (G : PartitionGrid), (∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts) →
    ∀ {ℓ : ℝ}, 0 < ℓ →
    gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1)) * ℓ)) ≤
      (Φ.size : ℝ) * C_ross15 ^ d / Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / d)) := by
  intro d hd
  exact @Nat.le_induction 1
    (fun d _ => ∀ {n : ℕ} (Φ : UBFormula n), 1 ≤ Φ.depth → Φ.depth ≤ d + 1 →
      ∀ (G : PartitionGrid), (∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G.pts) →
      ∀ {ℓ : ℝ}, 0 < ℓ →
      gridProb G (fun ω => (stopTime G ω Φ : ℝ) ≤ 1 / (((cSw : ℝ) ^ (d + 1)) * ℓ)) ≤
        (Φ.size : ℝ) * C_ross15 ^ d / Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / d)))
    (@ross15_theorem10_base) (fun d hd ih => @ross15_theorem10_step d hd ih) d hd

/-- Convenience wrapper for Theorem 10 specialized to `rationalPartitionGrid n Φ.depth`. -/
theorem ross15_theorem10_tail_bound_rational {d n : ℕ} (hd : 1 ≤ d) (Φ : UBFormula n)
    (hdep1 : 1 ≤ Φ.depth) (hdep2 : Φ.depth ≤ d + 1) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    gridProb (rationalPartitionGrid n Φ.depth)
        (fun ω => (stopTime (rationalPartitionGrid n Φ.depth) ω Φ : ℝ) ≤
          1 / (((cSw : ℝ) ^ (d + 1)) * ℓ)) ≤
      (Φ.size : ℝ) * C_ross15 ^ d / Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / d)) :=
  ross15_theorem10_tail_bound d hd Φ hdep1 hdep2 (rationalPartitionGrid n Φ.depth)
    (fun _ hq => mem_range_rationalPartitionGrid n Φ.depth hq) hℓ

/-! ## Section 4: Sensitivity Algebra, Stars Chernoff Tail, & Parity Cancellation -/

/-- Exact arithmetic envelope `8 * s^2 * (3 * Nat.log 2 s + 8) ≤ 2 ^ (3 * Nat.log 2 s + 8)`. -/
theorem theorem4_eight_mul_sq_mul_log_le_pow (s : ℕ) :
    8 * s ^ 2 * (3 * Nat.log 2 s + 8) ≤ 2 ^ (3 * Nat.log 2 s + 8) := by
  have hlin : ∀ k : ℕ, 3 * k + 8 ≤ 2 ^ (k + 3) := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
        have h8 : 8 ≤ 2 ^ (k + 3) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k + 3)
        rw [pow_succ']; omega
  have hs_le : s ≤ 2 ^ (Nat.log 2 s + 1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two s).le
  have hsq : s ^ 2 ≤ (2 ^ (Nat.log 2 s + 1)) ^ 2 := Nat.pow_le_pow_left hs_le 2
  calc
    8 * s ^ 2 * (3 * Nat.log 2 s + 8)
        ≤ 8 * (2 ^ (Nat.log 2 s + 1)) ^ 2 * 2 ^ (Nat.log 2 s + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 hsq) (hlin (Nat.log 2 s))
    _ = 2 ^ 3 * 2 ^ (2 * (Nat.log 2 s + 1)) * 2 ^ (Nat.log 2 s + 3) := by
          rw [← pow_mul, show (Nat.log 2 s + 1) * 2 = 2 * (Nat.log 2 s + 1) by ring]; norm_num
    _ = 2 ^ (3 * Nat.log 2 s + 8) := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- Truncation perturbation error is at most `1 / 2` at width `w = 3 * Nat.log 2 s + 8`. -/
theorem theorem4_trunc_err_le_half (s : ℕ) :
    let w := 3 * Nat.log 2 s + 8
    4 * (s : ℝ) ^ 2 * w * (2 : ℝ)⁻¹ ^ w ≤ (1 / 2 : ℝ) := by
  intro w
  have hnat : (8 * (s : ℝ) ^ 2 * w) ≤ (2 : ℝ) ^ w := by
    exact_mod_cast theorem4_eight_mul_sq_mul_log_le_pow s
  have hmul := mul_le_mul_of_nonneg_right hnat (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (w + 1) by positivity)
  have hlhs : 8 * (s : ℝ) ^ 2 * w * (2 : ℝ)⁻¹ ^ (w + 1) =
      4 * (s : ℝ) ^ 2 * w * (2 : ℝ)⁻¹ ^ w := by rw [pow_succ]; ring
  have hrhs : (2 : ℝ) ^ w * (2 : ℝ)⁻¹ ^ (w + 1) = (1 / 2 : ℝ) := by
    calc (2 : ℝ) ^ w * (2 : ℝ)⁻¹ ^ (w + 1)
        = (2 : ℝ) ^ w * ((2 : ℝ)⁻¹ ^ w * (2 : ℝ)⁻¹) := by
            rw [pow_succ (2 : ℝ)⁻¹ w]
    _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ w * (2 : ℝ)⁻¹ := by rw [← mul_assoc, ← mul_pow]
    _ = (1 / 2 : ℝ) := by norm_num
  linarith

/-- Indicator telescoping bound `min m N ≤ ∑ t ∈ Icc 1 N, 1_{t ≤ m}`. -/
theorem theorem4_nat_min_le_sum_Icc (m N : ℕ) :
    ((min m N : ℕ) : ℝ) ≤ ∑ t ∈ Finset.Icc 1 N, if t ≤ m then (1 : ℝ) else 0 := by
  have hflt : (Finset.Icc 1 N).filter (fun t => t ≤ m) = Finset.Icc 1 (min m N) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  have heq : min m N + 1 - 1 = min m N := by omega
  rw [heq]

/-- Exact finite geometric sum `∑_{t=1}^N (16 / 45)^t = 16 / 29 - (16 / 29) * (16 / 45)^N`. -/
theorem theorem4_geom_sum_Icc_sixteen_div_45 (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, (16 / 45 : ℝ) ^ t = (16 / 29 : ℝ) - (16 / 29 : ℝ) * (16 / 45 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih, pow_succ]; ring

/-- Elementary bound `Real.log 18 < 3`. -/
theorem theorem4_real_log_18_lt_three : Real.log 18 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : (2718 / 1000 : ℝ) ^ 3 < Real.exp 3 := by
    calc (2718 / 1000 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 3).symm
    _ = Real.exp 3 := by norm_num
  linarith [show (18 : ℝ) < (2718 / 1000 : ℝ) ^ 3 by norm_num]

/-- Elementary bound `Real.log 8 < 22 / 10`. -/
theorem theorem4_real_log_8_lt_2_2 : Real.log 8 < (22 / 10 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (2718 / 1000 : ℝ) ^ 2 < Real.exp 2 := by
    calc (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2).symm
    _ = Real.exp 2 := by norm_num
  have h02 : (12 / 10 : ℝ) ≤ Real.exp (2 / 10) := by linarith [Real.add_one_le_exp (2 / 10 : ℝ)]
  have hexp : Real.exp 2 * Real.exp (2 / 10) = Real.exp (22 / 10) := by
    rw [← Real.exp_add]; norm_num
  have hprod : (2718 / 1000 : ℝ) ^ 2 * (12 / 10 : ℝ) < Real.exp (22 / 10) := by
    rw [← hexp]; nlinarith
  linarith [show (8 : ℝ) < (2718 / 1000 : ℝ) ^ 2 * (12 / 10 : ℝ) by norm_num]

/-- Elementary bound `Real.exp 2 < 74 / 10`. -/
theorem theorem4_real_exp_two_lt_7_4 : Real.exp 2 < (74 / 10 : ℝ) := by
  have h1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
    calc Real.exp 2 = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
    _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
    _ < (272 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
  linarith [show (272 / 100 : ℝ) ^ 2 < (74 / 10 : ℝ) by norm_num]

/-- Binary-to-natural logarithm bound `Nat.log 2 s ≤ 2 * Real.log s` for `1 ≤ s`. -/
theorem theorem4_nat_log_two_le_two_mul_log {s : ℕ} (hs : 1 ≤ s) :
    (Nat.log 2 s : ℝ) ≤ 2 * Real.log (s : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 s ≤ (s : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : s ≠ 0)
  have hlog : (Nat.log 2 s : ℝ) * Real.log 2 ≤ Real.log (s : ℝ) := by
    calc
      (Nat.log 2 s : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 s) := by rw [Real.log_pow]
      _ ≤ Real.log (s : ℝ) := Real.log_le_log (by positivity) hpow
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h4 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hk0 : (0 : ℝ) ≤ (Nat.log 2 s : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Self-contained algebraic inversion extracting Theorem 4's `(210000 * (log s / d + 1))^d`
bound from the Theorem 10 tail lower bound. -/
theorem theorem4_final_algebra {d s N M : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (_hM2 : 2 ≤ M)
    (hN1 : 1 ≤ N) (hN_le : (N : ℝ) ≤ 8 * (s : ℝ) ^ 2) {sz : ℝ} (hsz0 : 0 ≤ sz)
    (hsz_le : sz ≤ (s : ℝ))
    (hprob : (13 / 29 : ℝ) ≤ (N : ℝ) * (sz * C_ross15 ^ d /
      Real.exp (Real.exp (-2) * (d : ℝ) * ((M : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / d)))) :
    2 * (M : ℝ) ≤ (210000 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d := by
  let ℓ : ℝ := (M : ℝ) / ((cSw : ℝ) ^ (d + 1))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hℓ_pos : 0 < ℓ := by simp [ℓ, cSw]; positivity
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_real : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs)
  have hbase_ge1 : (1 : ℝ) ≤ Real.log (s : ℝ) / (d : ℝ) + 1 := by
    have : 0 ≤ Real.log (s : ℝ) / (d : ℝ) := div_nonneg hlog_nn hd_real.le
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hC8 : C_ross15 < 8 := lt_trans C_ross15_bounds.2 (by norm_num)
  have hC0 : 0 ≤ C_ross15 := by linarith [C_ross15_bounds.1]
  have hexp_pos : 0 < Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ))) :=
    Real.exp_pos _
  have hcomb : (13 / 29 : ℝ) * Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ))) ≤
      (N : ℝ) * (sz * C_ross15 ^ d) := by
    have h2 := mul_le_mul_of_nonneg_right hprob hexp_pos.le
    calc
      (13 / 29 : ℝ) * Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ)))
          ≤ (N : ℝ) * (sz * C_ross15 ^ d /
              Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ)))) *
            Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ))) := h2
      _ = (N : ℝ) * (sz * C_ross15 ^ d) := by rw [mul_assoc, div_mul_cancel₀ _ hexp_pos.ne']
  have hNC : (N : ℝ) * (sz * C_ross15 ^ d) ≤ 8 * (s : ℝ) ^ 3 * (8 : ℝ) ^ d := by
    have h1 : sz * C_ross15 ^ d ≤ (s : ℝ) * (8 : ℝ) ^ d :=
      mul_le_mul hsz_le (pow_le_pow_left₀ hC0 hC8.le d) (by positivity) (by positivity)
    calc
      (N : ℝ) * (sz * C_ross15 ^ d) ≤ (8 * (s : ℝ) ^ 2) * ((s : ℝ) * (8 : ℝ) ^ d) :=
          mul_le_mul hN_le h1 (by positivity) (by positivity)
      _ = 8 * (s : ℝ) ^ 3 * (8 : ℝ) ^ d := by ring
  have hexp_le : Real.exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ))) ≤
      18 * (s : ℝ) ^ 3 * (8 : ℝ) ^ d := by
    have hs3_pos : 0 ≤ (s : ℝ) ^ 3 * (8 : ℝ) ^ d := by positivity
    linarith
  have hlog_le : Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ)) ≤
      3 * Real.log (s : ℝ) + (52 / 10 : ℝ) * (d : ℝ) := by
    have h1 : Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ)) ≤
        Real.log (18 * (s : ℝ) ^ 3 * (8 : ℝ) ^ d) := by
      rw [← Real.log_exp (Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ)))]
      exact Real.log_le_log hexp_pos hexp_le
    have hlog_exp : Real.log (18 * (s : ℝ) ^ 3 * (8 : ℝ) ^ d) =
        Real.log 18 + 3 * Real.log (s : ℝ) + (d : ℝ) * Real.log 8 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have h18 : Real.log 18 < 3 * (d : ℝ) := by linarith [theorem4_real_log_18_lt_three]
    have h8 : (d : ℝ) * Real.log 8 ≤ (22 / 10 : ℝ) * (d : ℝ) := by
      calc (d : ℝ) * Real.log 8 ≤ (d : ℝ) * (22 / 10) :=
            mul_le_mul_of_nonneg_left theorem4_real_log_8_lt_2_2.le hd_real.le
      _ = (22 / 10 : ℝ) * (d : ℝ) := mul_comm _ _
    linarith
  have hdiv_d : Real.exp (-2) * ℓ ^ ((1 : ℝ) / (d : ℝ)) ≤
      3 * (Real.log (s : ℝ) / (d : ℝ)) + 52 / 10 := by
    refine le_of_mul_le_mul_left ?_ hd_real
    have hrew : (d : ℝ) * (3 * (Real.log (s : ℝ) / (d : ℝ)) + 52 / 10) =
        3 * Real.log (s : ℝ) + (52 / 10 : ℝ) * (d : ℝ) := by field_simp [hd_real.ne']
    calc (d : ℝ) * (Real.exp (-2) * ℓ ^ ((1 : ℝ) / (d : ℝ)))
        = Real.exp (-2) * (d : ℝ) * ℓ ^ ((1 : ℝ) / (d : ℝ)) := by ring
    _ ≤ (d : ℝ) * (3 * (Real.log (s : ℝ) / (d : ℝ)) + 52 / 10) := by linarith
  have hℓ_root : ℓ ^ ((1 : ℝ) / (d : ℝ)) ≤ 39 * (Real.log (s : ℝ) / (d : ℝ) + 1) := by
    have hpos_r : 0 ≤ 3 * (Real.log (s : ℝ) / (d : ℝ)) + 52 / 10 := by positivity
    have h1 : ℓ ^ ((1 : ℝ) / (d : ℝ)) ≤
        Real.exp 2 * (3 * (Real.log (s : ℝ) / (d : ℝ)) + 52 / 10) := by
      calc ℓ ^ ((1 : ℝ) / (d : ℝ)) = Real.exp 2 * (Real.exp (-2) * ℓ ^ ((1 : ℝ) / (d : ℝ))) := by
            rw [← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ Real.exp 2 * (3 * (Real.log (s : ℝ) / (d : ℝ)) + 52 / 10) :=
            mul_le_mul_of_nonneg_left hdiv_d (Real.exp_pos 2).le
    have h2 := h1.trans (mul_le_mul_of_nonneg_right theorem4_real_exp_two_lt_7_4.le hpos_r)
    have : 0 ≤ Real.log (s : ℝ) / (d : ℝ) := div_nonneg hlog_nn hd_real.le
    linarith
  have hℓ_pow : ℓ ≤ (39 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d := by
    have hpow_d := pow_le_pow_left₀ (by positivity) hℓ_root d
    have hid : (ℓ ^ ((1 : ℝ) / (d : ℝ))) ^ d = ℓ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ_pos.le, one_div_mul_cancel hd_real.ne', Real.rpow_one]
    rwa [hid] at hpow_d
  have hM_bound : (M : ℝ) ≤ (cSw : ℝ) ^ (d + 1) * (39 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d := by
    have hcpos : (0 : ℝ) < (cSw : ℝ) ^ (d + 1) := by simp [cSw]
    have hmul := mul_le_mul_of_nonneg_left hℓ_pow hcpos.le
    have hℓ_eq : (cSw : ℝ) ^ (d + 1) * ℓ = (M : ℝ) := by simp [ℓ]; field_simp [hcpos.ne']
    rwa [hℓ_eq] at hmul
  have h90_le : (90 : ℝ) ≤ (90 : ℝ) ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 90) hd
  calc
    2 * (M : ℝ) ≤ 2 * ((cSw : ℝ) ^ (d + 1) * (39 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d) :=
          mul_le_mul_of_nonneg_left hM_bound (by norm_num)
    _ = 90 * ((45 : ℝ) ^ d * (39 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d) := by
          simp only [cSw, Nat.cast_ofNat, pow_succ']; ring
    _ ≤ (90 : ℝ) ^ d * ((45 : ℝ) ^ d * (39 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d) :=
          mul_le_mul_of_nonneg_right h90_le (by positivity)
    _ = (90 * (45 * (39 * (Real.log (s : ℝ) / (d : ℝ) + 1)))) ^ d := by rw [← mul_pow, ← mul_pow]
    _ = (157950 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d := by congr 1; ring
    _ ≤ (210000 * (Real.log (s : ℝ) / (d : ℝ) + 1)) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          nlinarith [hbase_ge1]

/-- Multiplicative Chernoff lower tail for star count under `R_p`:
`Pr_{ρ ~ R_p}[|(stars ρ)| ≤ k] ≤ 2^k * exp(-p * n / 2)`. -/
theorem stars_lower_tail_chernoff {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrictProb p (fun ρ : Restriction n => (stars ρ).card ≤ k) ≤
      (2 : ℝ) ^ k * Real.exp (-p * (n : ℝ) / 2) := by
  have hexp : ∑ ρ : Restriction n, restrictPMF p ρ * (2 : ℝ)⁻¹ ^ (stars ρ).card =
      (1 - p / 2) ^ n := by
    have hterm : ∀ ρ : Restriction n,
        restrictPMF p ρ * (2 : ℝ)⁻¹ ^ (stars ρ).card =
          ∏ i : Fin n, (coordPMF p (ρ i) * if ρ i = none then (2 : ℝ)⁻¹ else 1) := by
      intro ρ
      have hs : (2 : ℝ)⁻¹ ^ (stars ρ).card =
          ∏ i : Fin n, (if ρ i = none then (2 : ℝ)⁻¹ else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rfl
      rw [hs, restrictPMF, Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_i : Fin n) (o : Option Bool) =>
      coordPMF p o * if o = none then (2 : ℝ)⁻¹ else 1)]
    have hfac : (∑ o : Option Bool, coordPMF p o * if o = none then (2 : ℝ)⁻¹ else 1) =
        1 - p / 2 := by
      rw [Fintype.sum_option, Fintype.sum_bool]; simp [coordPMF]; ring
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1p : (1 - p / 2) ^ n ≤ Real.exp (-p * (n : ℝ) / 2) := by
    have hle : 1 - p / 2 ≤ Real.exp (-p / 2) := by linarith [Real.add_one_le_exp (-p / 2)]
    have h0 : 0 ≤ 1 - p / 2 := by linarith
    calc (1 - p / 2) ^ n ≤ (Real.exp (-p / 2)) ^ n := pow_le_pow_left₀ h0 hle n
    _ = Real.exp ((n : ℝ) * (-p / 2)) := (Real.exp_nat_mul (-p / 2) n).symm
    _ = Real.exp (-p * (n : ℝ) / 2) := by congr 1; ring
  have hmk : (2 : ℝ)⁻¹ ^ k * restrictProb p (fun ρ : Restriction n => (stars ρ).card ≤ k) ≤
      (1 - p / 2) ^ n := by
    rw [← hexp, restrictProb, Finset.mul_sum]
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    have hr0 : 0 ≤ restrictPMF p ρ := restrictPMF_nonneg hp0 hp1 ρ
    by_cases hle : (stars ρ).card ≤ k
    · rw [ite_eq_left hle]
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (stars ρ).card :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hle
      nlinarith
    · rw [ite_eq_right hle, mul_zero]
      exact mul_nonneg hr0 (by positivity)
  have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hmk.trans h1p) h2k
  have hid : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, hid, one_mul] at hmul
  exact hmul

private theorem dtree_eval_flipBit_of_notMem_vars {n : ℕ} :
    ∀ (t : DTree n) {v : Fin n}, v ∉ dtreeVars t → ∀ (y : Fin n → Bool),
      t.eval (flipBit y v) = t.eval y
  | .leaf _, _, _, _ => rfl
  | .branch w lo hi, v, hv, y => by
      simp only [dtreeVars, Finset.mem_insert, Finset.mem_union, not_or] at hv
      have hne : v ≠ w := hv.1
      simp only [DTree.eval, flipBit_ne y hne.symm]
      rw [dtree_eval_flipBit_of_notMem_vars lo hv.2.1 y,
        dtree_eval_flipBit_of_notMem_vars hi hv.2.2 y]

/-- Exact ±1 parity bias vanishes whenever a decision tree's depth is strictly below `|(stars ρ)|`. -/
theorem parity_bias_eq_zero_of_dtDepth_lt_stars {n : ℕ} (t : DTree n) (hnd : dtreeNoDupPath t)
    {f : (Fin n → Bool) → Bool} (hflip : ∀ x i, f (flipBit x i) = !f x) :
    ∀ (ρ : Restriction n), t.depth < (stars ρ).card →
      ∑ y : Fin n → Bool,
        (if t.eval y = f (completeAssign ρ y) then (1 : ℝ) else (-1 : ℝ)) = 0 := by
  induction t with
  | leaf b =>
      intro ρ hlt
      simp only [DTree.depth] at hlt
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hlt
      have hi_none : ρ i₀ = none := (Finset.mem_filter.mp hi₀).2
      have hinv :
          ∑ y : Fin n → Bool,
              (if (DTree.leaf b : DTree n).eval y = f (completeAssign ρ y) then (1 : ℝ) else -1) =
            -(∑ y : Fin n → Bool,
              (if (DTree.leaf b : DTree n).eval y = f (completeAssign ρ y) then (1 : ℝ) else -1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun y _ => flipBit y i₀)
          (fun _ _ => Finset.mem_univ _)
          (fun y₁ _ y₂ _ heq => by simpa [flipBit_invol] using congrArg (flipBit · i₀) heq)
          (fun y _ => ⟨flipBit y i₀, Finset.mem_univ _, flipBit_invol y i₀⟩)
          (fun y _ => ?_)
        have hca : completeAssign ρ (flipBit y i₀) = flipBit (completeAssign ρ y) i₀ := by
          funext j; by_cases hj : j = i₀
          · subst hj; simp [completeAssign, hi_none, flipBit]
          · simp [completeAssign, flipBit_ne _ hj]
        simp only [DTree.eval, hca, hflip]
        cases b <;> cases f (completeAssign ρ y) <;> norm_num
      linarith
  | branch v lo hi ih_lo ih_hi =>
      intro ρ hlt
      obtain ⟨hvlo, hvhi, hndlo, hndhi⟩ := hnd
      simp only [DTree.depth] at hlt
      let ρ_eff : Bool → Restriction n := fun b =>
        match ρ v with
        | none => Function.update ρ v (some b)
        | some _ => ρ
      have hstars_ge : ∀ b : Bool, (stars ρ).card - 1 ≤ (stars (ρ_eff b)).card := by
        intro b
        dsimp only [ρ_eff]
        cases hρv : ρ v with
        | some _ => dsimp only; exact Nat.sub_le _ _
        | none =>
            dsimp only
            have hsub : (stars ρ).erase v ⊆ stars (Function.update ρ v (some b)) := by
              intro i hi
              obtain ⟨hi_ne, hi_star⟩ := Finset.mem_erase.mp hi
              have hi_none : ρ i = none := (Finset.mem_filter.mp hi_star).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Function.update_of_ne hi_ne, hi_none]⟩
            have h1 := Finset.card_le_card hsub
            have hmem : v ∈ stars ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρv⟩
            have h2 := Finset.card_erase_add_one hmem
            omega
      have hbias_lo := ih_lo hndlo (ρ_eff false) (by have := hstars_ge false; omega)
      have hbias_hi := ih_hi hndhi (ρ_eff true) (by have := hstars_ge true; omega)
      have hhalf_side : ∀ (u : DTree n), v ∉ dtreeVars u → ∀ (b : Bool),
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y v = b),
              (if u.eval y = f (completeAssign ρ y) then (1 : ℝ) else (-1 : ℝ)) =
            ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y v = !b),
              (if u.eval y = f (completeAssign (ρ_eff b) y) then (1 : ℝ) else (-1 : ℝ)) := by
        intro u hvu b
        refine Finset.sum_bij (fun y _ => flipBit y v) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [flipBit_self, hy]
        · intro y₁ _ y₂ _ heq; simpa [flipBit_invol] using congrArg (flipBit · v) heq
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨flipBit y v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, flipBit_invol y v⟩
          rw [flipBit_self, hy, Bool.not_not]
        · intro y hy
          have hyv : y v = b := (Finset.mem_filter.mp hy).2
          have hue : u.eval (flipBit y v) = u.eval y := dtree_eval_flipBit_of_notMem_vars u hvu y
          have hca : completeAssign (ρ_eff b) (flipBit y v) = completeAssign ρ y := by
            funext j; dsimp only [ρ_eff]
            by_cases hj : j = v
            · subst hj
              cases hρv : ρ j with
              | none => simp [completeAssign, hyv, hρv]
              | some c => simp [completeAssign, hρv]
            · cases hρv : ρ v <;> simp [completeAssign, Function.update_of_ne hj, flipBit_ne _ hj]
          rw [hue, hca]
      have hsplit_main :
          ∑ y : Fin n → Bool,
              (if (DTree.branch v lo hi).eval y = f (completeAssign ρ y) then (1 : ℝ) else -1) =
            (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y v = false),
              (if lo.eval y = f (completeAssign ρ y) then (1 : ℝ) else -1)) +
            (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y v = true),
              (if hi.eval y = f (completeAssign ρ y) then (1 : ℝ) else -1)) := by
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y : Fin n → Bool => y v = false)
          (fun y => if (DTree.branch v lo hi).eval y = f (completeAssign ρ y) then (1 : ℝ) else -1)).symm
        rw [hpart]
        congr 1
        · apply Finset.sum_congr rfl; intro y hy
          have hyv : y v = false := (Finset.mem_filter.mp hy).2
          simp [DTree.eval, hyv]
        · have hf : Finset.univ.filter (fun y : Fin n → Bool => ¬y v = false) =
              Finset.univ.filter (fun y : Fin n → Bool => y v = true) := by ext y; simp
          rw [hf]
          apply Finset.sum_congr rfl; intro y hy
          have hyv : y v = true := (Finset.mem_filter.mp hy).2
          simp [DTree.eval, hyv]
      have hsame_side : ∀ (u : DTree n) (b : Bool),
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y v = b),
              (if u.eval y = f (completeAssign ρ y) then (1 : ℝ) else -1) =
            ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y v = b),
              (if u.eval y = f (completeAssign (ρ_eff b) y) then (1 : ℝ) else -1) := by
        intro u b; apply Finset.sum_congr rfl; intro y hy
        have hyv : y v = b := (Finset.mem_filter.mp hy).2
        have hca : completeAssign ρ y = completeAssign (ρ_eff b) y := by
          funext j; dsimp only [ρ_eff]
          by_cases hj : j = v
          · subst hj; cases hρv : ρ j <;> simp [completeAssign, hρv, hyv]
          · cases hρv : ρ v <;> simp [completeAssign, Function.update_of_ne hj]
        rw [hca]
      have hsum_part : ∀ (u : DTree n) (b : Bool),
          (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y v = b),
              (if u.eval y = f (completeAssign (ρ_eff b) y) then (1 : ℝ) else -1)) +
            (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y v = !b),
              (if u.eval y = f (completeAssign (ρ_eff b) y) then (1 : ℝ) else -1)) =
            ∑ y : Fin n → Bool,
              (if u.eval y = f (completeAssign (ρ_eff b) y) then (1 : ℝ) else -1) := by
        intro u b
        have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y : Fin n → Bool => y v = b)
          (fun y => if u.eval y = f (completeAssign (ρ_eff b) y) then (1 : ℝ) else -1)
        have hcomp : Finset.univ.filter (fun y : Fin n → Bool => ¬y v = b) =
            Finset.univ.filter (fun y : Fin n → Bool => y v = !b) := by
          ext y; cases b <;> cases y v <;> simp
        rw [← hcomp]; exact hpart
      have h2lo := hhalf_side lo hvlo false
      have h2hi := hhalf_side hi hvhi true
      have hs0 := hsame_side lo false
      have hs1 := hsame_side hi true
      have hp0 := hsum_part lo false
      have hp1 := hsum_part hi true
      linarith

/-- Whenever `dtDepth (restrictBool g ρ) < |(stars ρ)|` and `f` flips under single-bit updates,
`restrictBool g ρ` agrees with `restrictBool f ρ` on exactly half of `{0,1}^n`. -/
theorem agreeCount_eq_of_dtDepth_lt_stars {n : ℕ} {g f : (Fin n → Bool) → Bool}
    (hflip : ∀ x i, f (flipBit x i) = !f x) (ρ : Restriction n)
    (hlt : dtDepth (restrictBool g ρ) < (stars ρ).card) :
    2 * (Finset.univ.filter (fun y : Fin n → Bool =>
      restrictBool g ρ y = restrictBool f ρ y)).card = 2 ^ n := by
  obtain ⟨t, hnd, hev, hdep⟩ := exists_dtree_of_dtDepth (restrictBool g ρ)
  have hbias := parity_bias_eq_zero_of_dtDepth_lt_stars t hnd hflip ρ (lt_of_le_of_lt hdep hlt)
  have heq : ∀ y : Fin n → Bool, t.eval y = restrictBool g ρ y := congrFun hev
  simp_rw [heq] at hbias
  let A := Finset.univ.filter (fun y : Fin n → Bool =>
    restrictBool g ρ y = restrictBool f ρ y)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool)))
    (fun y => restrictBool g ρ y = restrictBool f ρ y)
  have htot : A.card + (Finset.univ.filter (fun y : Fin n → Bool =>
      ¬(restrictBool g ρ y = restrictBool f ρ y))).card = 2 ^ n := by
    rw [hsplit, Finset.card_univ, card_boolFun]
  have hsum :
      ∑ y : Fin n → Bool,
          (if restrictBool g ρ y = restrictBool f ρ y then (1 : ℝ) else (-1 : ℝ)) =
        (A.card : ℝ) - ((Finset.univ.filter (fun y : Fin n → Bool =>
          ¬(restrictBool g ρ y = restrictBool f ρ y))).card : ℝ) := by
    have hp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin n → Bool => restrictBool g ρ y = restrictBool f ρ y)
      (fun y => if restrictBool g ρ y = restrictBool f ρ y then (1 : ℝ) else -1)).symm
    rw [hp]
    have h1 : ∑ y ∈ A,
        (if restrictBool g ρ y = restrictBool f ρ y then (1 : ℝ) else -1) = (A.card : ℝ) := by
      have hcon : ∀ y ∈ A, (if restrictBool g ρ y = restrictBool f ρ y then (1 : ℝ) else -1) = 1 :=
        fun y hy => ite_eq_left (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
          ¬(restrictBool g ρ y = restrictBool f ρ y)),
          (if restrictBool g ρ y = restrictBool f ρ y then (1 : ℝ) else -1) =
        -((Finset.univ.filter (fun y : Fin n → Bool =>
          ¬(restrictBool g ρ y = restrictBool f ρ y))).card : ℝ) := by
      have hcon : ∀ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
            ¬(restrictBool g ρ y = restrictBool f ρ y)),
          (if restrictBool g ρ y = restrictBool f ρ y then (1 : ℝ) else -1) = -1 :=
        fun y hy => ite_eq_right (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [h1, h2, sub_eq_add_neg]
  have hdiff : (A.card : ℝ) = ((Finset.univ.filter (fun y : Fin n → Bool =>
      ¬(restrictBool g ρ y = restrictBool f ρ y))).card : ℝ) := by
    have : (A.card : ℝ) - ((Finset.univ.filter (fun y : Fin n → Bool =>
        ¬(restrictBool g ρ y = restrictBool f ρ y))).card : ℝ) = 0 := by
      rw [← hsum]; exact hbias
    linarith
  have hdiff_nat : A.card = (Finset.univ.filter (fun y : Fin n → Bool =>
      ¬(restrictBool g ρ y = restrictBool f ρ y))).card := by exact_mod_cast hdiff
  change 2 * A.card = 2 ^ n
  omega

/-- Exact zero-star probability under `R_p`: `Pr[(stars ρ).card = 0] ≤ exp(-p * n)`. -/
theorem restrictProb_stars_eq_zero_le {n : ℕ} {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrictProb p (fun ρ : Restriction n => (stars ρ).card = 0) ≤ Real.exp (-p * (n : ℝ)) := by
  have hexp : restrictProb p (fun ρ : Restriction n => (stars ρ).card = 0) = (1 - p) ^ n := by
    have hterm : ∀ ρ : Restriction n,
        (if (stars ρ).card = 0 then restrictPMF p ρ else 0) =
          ∏ i : Fin n, (if ρ i ≠ none then coordPMF p (ρ i) else 0) := by
      intro ρ
      have hiff : (stars ρ).card = 0 ↔ ∀ i : Fin n, ρ i ≠ none := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; simp [stars]
      by_cases hc : (stars ρ).card = 0
      · rw [ite_eq_left hc, restrictPMF]
        exact Finset.prod_congr rfl (fun i _ => (ite_eq_left (hiff.mp hc i)).symm)
      · rw [ite_eq_right hc]
        have hnot : ¬∀ i : Fin n, ρ i ≠ none := fun ha => hc (hiff.mpr ha)
        push Not at hnot; obtain ⟨i, hi⟩ := hnot
        symm; apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [ite_eq_right (fun h => h hi)]
    have hsum_eq : restrictProb p (fun ρ : Restriction n => (stars ρ).card = 0) =
        ∑ ρ : Restriction n, ∏ i : Fin n, (if ρ i ≠ none then coordPMF p (ρ i) else 0) := by
      unfold restrictProb
      exact Finset.sum_congr rfl (fun ρ _ => by simpa using hterm ρ)
    rw [hsum_eq]
    rw [← Fintype.prod_sum (fun (_i : Fin n) (o : Option Bool) =>
      if o ≠ none then coordPMF p o else 0)]
    have hfac : (∑ o : Option Bool, if o ≠ none then coordPMF p o else 0) = 1 - p := by
      rw [Fintype.sum_option, Fintype.sum_bool]; simp [coordPMF]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hexp]
  have hle : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h0 : 0 ≤ 1 - p := by linarith
  calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n := pow_le_pow_left₀ h0 hle n
  _ = Real.exp ((n : ℝ) * (-p)) := (Real.exp_nat_mul (-p) n).symm
  _ = Real.exp (-p * (n : ℝ)) := by congr 1; ring

/-- Strict quarter margin `1 / 4 < 1 - 2 * exp(-1)`. -/
theorem one_sub_two_inv_exp_gt_quarter : (1 / 4 : ℝ) < 1 - 2 * (Real.exp 1)⁻¹ := by
  have h1 : (8 / 3 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hinv : (Real.exp 1)⁻¹ < (3 / 8 : ℝ) := by
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  linarith

/-- Theorem 3 Regime-1 (`d ≤ (1/12) * log n`) algebraic extraction from Theorem 10. -/
theorem ross15_theorem3_regime1_alg {n d : ℕ} (hd : 1 ≤ d)
    (hd_log : (d : ℝ) ≤ (1 / 12 : ℝ) * Real.log (n : ℝ)) {sz : ℝ} (_hsz0 : 0 ≤ sz)
    (hprob : (1 / 4 : ℝ) ≤ sz * C_ross15 ^ d /
      Real.exp (Real.exp (-2) * (d : ℝ) * ((n : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / d))) :
    Real.exp ((1 / 200000 : ℝ) * (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / d) - 1)) ≤ sz := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog12 : (12 : ℝ) ≤ Real.log (n : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 (Nat.cast_pos.mpr hp))
    subst hn0; simp at hlog12; linarith [show (0 : ℝ) ≤ 0 by rfl]
  let X : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hX_eq : X = Real.exp (Real.log (n : ℝ) / (d : ℝ)) := by
    dsimp only [X]; rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hX_ge : (160000 : ℝ) ≤ X := by
    rw [hX_eq]
    have h12 : Real.exp 12 ≤ Real.exp (Real.log (n : ℝ) / (d : ℝ)) := Real.exp_le_exp.mpr hlog12
    have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he12 : (160000 : ℝ) ≤ Real.exp 12 := by
      have hpow : (2718 / 1000 : ℝ) ^ 12 < Real.exp 12 := by
        calc (2718 / 1000 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
        _ = Real.exp ((12 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 12).symm
        _ = Real.exp 12 := by norm_num
      linarith [show (160000 : ℝ) < (2718 / 1000 : ℝ) ^ 12 by norm_num]
    exact he12.trans h12
  have h45_le : ((cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2025 := by
    have hc45 : (cSw : ℝ) = 45 := by simp [cSw]
    rw [hc45]
    have hrew : ((45 : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ)) =
        45 * (45 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_add, Nat.cast_one]
      have hadd : ((d : ℝ) + 1) * ((1 : ℝ) / (d : ℝ)) = 1 + (1 : ℝ) / (d : ℝ) := by
        field_simp [hd_pos.ne']
      rw [hadd, Real.rpow_add (by norm_num), Real.rpow_one]
    have hd1 : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le
    have h45_1 : (45 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (45 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
    rw [Real.rpow_one] at h45_1
    linarith [hrew]
  have hcSw_pos : (0 : ℝ) < (cSw : ℝ) ^ (d + 1) := by
    simp only [cSw]; positivity
  have hrpow_pos : (0 : ℝ) < ((cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_pos_of_pos hcSw_pos _
  have hX_nonneg : 0 ≤ X := Real.rpow_nonneg hn_pos.le _
  have hℓ_rpow : X / 2025 ≤ ((n : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [Real.div_rpow hn_pos.le hcSw_pos.le]
    exact div_le_div_of_nonneg_left hX_nonneg hrpow_pos h45_le
  have hexp2_lt : Real.exp 2 < (74 / 10 : ℝ) := theorem4_real_exp_two_lt_7_4
  have hexp_inv : (1 / 15000 : ℝ) ≤ Real.exp (-2) / 2025 := by
    rw [Real.exp_neg]
    have h1 : (15000 : ℝ)⁻¹ ≤ (Real.exp 2 * 2025)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    simpa [div_eq_mul_inv, mul_comm] using h1
  have harg_lb : (1 / 15000 : ℝ) * (d : ℝ) * X ≤
      Real.exp (-2) * (d : ℝ) * ((n : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ)) := by
    calc (1 / 15000 : ℝ) * (d : ℝ) * X = (1 / 15000 : ℝ) * ((d : ℝ) * X) := by ring
    _ ≤ (Real.exp (-2) / 2025) * ((d : ℝ) * X) := mul_le_mul_of_nonneg_right hexp_inv (by positivity)
    _ = Real.exp (-2) * (d : ℝ) * (X / 2025) := by ring
    _ ≤ Real.exp (-2) * (d : ℝ) * ((n : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hℓ_rpow (by positivity)
  have hC32 : 4 * C_ross15 ^ d ≤ Real.exp (4 * (d : ℝ)) := by
    have hC8 : C_ross15 < 8 := lt_trans C_ross15_bounds.2 (by norm_num)
    have hC0 : 0 ≤ C_ross15 := by linarith [C_ross15_bounds.1]
    have h4d : (4 : ℝ) ≤ (4 : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hd
    have h32 : (32 : ℝ) ≤ Real.exp 4 := by
      have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2718 / 1000 : ℝ) ^ 4 < Real.exp 4 := by
        calc (2718 / 1000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
        _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
        _ = Real.exp 4 := by norm_num
      linarith [show (32 : ℝ) < (2718 / 1000 : ℝ) ^ 4 by norm_num]
    calc 4 * C_ross15 ^ d ≤ (4 : ℝ) ^ d * (8 : ℝ) ^ d :=
          mul_le_mul h4d (pow_le_pow_left₀ hC0 hC8.le d) (by positivity) (by positivity)
    _ = (32 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    _ ≤ (Real.exp 4) ^ d := pow_le_pow_left₀ (by positivity) h32 d
    _ = Real.exp (4 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmain_exp : 4 * (d : ℝ) + (1 / 200000 : ℝ) * (d : ℝ) * (X - 1) ≤
      (1 / 15000 : ℝ) * (d : ℝ) * X := by
    have hX4 : 4 + (1 / 200000 : ℝ) * (X - 1) ≤ (1 / 15000 : ℝ) * X := by linarith
    calc 4 * (d : ℝ) + (1 / 200000 : ℝ) * (d : ℝ) * (X - 1)
        = (d : ℝ) * (4 + (1 / 200000 : ℝ) * (X - 1)) := by ring
    _ ≤ (d : ℝ) * ((1 / 15000 : ℝ) * X) := mul_le_mul_of_nonneg_left hX4 hd_pos.le
    _ = (1 / 15000 : ℝ) * (d : ℝ) * X := by ring
  have hexp_pos : 0 < Real.exp (Real.exp (-2) * (d : ℝ) *
      ((n : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ))) := Real.exp_pos _
  have hsz_lb : Real.exp (Real.exp (-2) * (d : ℝ) *
      ((n : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ))) ≤ 4 * C_ross15 ^ d * sz := by
    have hmul := mul_le_mul_of_nonneg_right hprob hexp_pos.le
    rw [div_mul_cancel₀ _ hexp_pos.ne'] at hmul; linarith
  have hsz_pos : 0 < 4 * C_ross15 ^ d := by
    have hC_pos : 0 < C_ross15 := by linarith [C_ross15_bounds.1]
    positivity
  calc Real.exp ((1 / 200000 : ℝ) * (d : ℝ) * (X - 1))
      = (4 * C_ross15 ^ d)⁻¹ * ((4 * C_ross15 ^ d) *
          Real.exp ((1 / 200000 : ℝ) * (d : ℝ) * (X - 1))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsz_pos.ne', one_mul]
    _ ≤ (4 * C_ross15 ^ d)⁻¹ * (Real.exp (4 * (d : ℝ)) *
          Real.exp ((1 / 200000 : ℝ) * (d : ℝ) * (X - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hC32 (Real.exp_pos _).le
    _ = (4 * C_ross15 ^ d)⁻¹ *
          Real.exp (4 * (d : ℝ) + (1 / 200000 : ℝ) * (d : ℝ) * (X - 1)) := by
        rw [← Real.exp_add]
    _ ≤ (4 * C_ross15 ^ d)⁻¹ * Real.exp (Real.exp (-2) * (d : ℝ) *
          ((n : ℝ) / (cSw : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hmain_exp.trans harg_lb)) (by positivity)
    _ ≤ (4 * C_ross15 ^ d)⁻¹ * (4 * C_ross15 ^ d * sz) :=
        mul_le_mul_of_nonneg_left hsz_lb (by positivity)
    _ = sz := by rw [← mul_assoc, inv_mul_cancel₀ hsz_pos.ne', one_mul]

/-- Normalized agreement probability `Pr_x[f x = g x]` over uniform `x ∈ {0,1}^n`. -/
noncomputable def agreeProb {n : ℕ} (f g : (Fin n → Bool) → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x : Fin n → Bool => f x = g x)).card : ℝ)

/-- `0 ≤ agreeProb f g` and `agreeProb f g ≤ 1`. -/
theorem agreeProb_bounds {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    0 ≤ agreeProb f g ∧ agreeProb f g ≤ 1 := by
  unfold agreeProb
  refine ⟨by positivity, ?_⟩
  have hc : ((Finset.univ.filter (fun x : Fin n → Bool => f x = g x)).card : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans
      (by rw [Finset.card_univ, card_boolFun])
  calc (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter _).card : ℝ)
      ≤ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

private theorem single_coord_marginal_agree (p : ℝ) (c : Bool) :
    ∑ ob : Option Bool × Bool,
        (if ob.1.getD ob.2 = c then coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0) = (2 : ℝ)⁻¹ := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  cases c <;> simp [coordPMF] <;> ring

/-- Exact random-restriction expectation identity:
`𝔼_{ρ ~ R_p}[agreeProb (f|_ρ) (g|_ρ)] = agreeProb f g`. -/
theorem agreeProb_random_restriction {n : ℕ} (p : ℝ) (f g : (Fin n → Bool) → Bool) :
    ∑ ρ : Restriction n, restrictPMF p ρ * agreeProb (restrictBool f ρ) (restrictBool g ρ) =
      agreeProb f g := by
  have hterm : ∀ ρ : Restriction n,
      restrictPMF p ρ * agreeProb (restrictBool f ρ) (restrictBool g ρ) =
        ∑ y : Fin n → Bool,
          if f (completeAssign ρ y) = g (completeAssign ρ y) then
            restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n
          else 0 := by
    intro ρ; unfold agreeProb restrictBool
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp [mul_comm]
  simp_rw [hterm]
  have hrew : ∀ (ρ : Restriction n) (y : Fin n → Bool),
      (if f (completeAssign ρ y) = g (completeAssign ρ y) then
        restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0) =
      ∑ x : Fin n → Bool,
        if f x = g x ∧ completeAssign ρ y = x then restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0 := by
    intro ρ y
    rw [← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun x : Fin n → Bool =>
        f x = g x ∧ completeAssign ρ y = x) =
        if f (completeAssign ρ y) = g (completeAssign ρ y) then {completeAssign ρ y} else ∅ := by
      ext x; split_ifs with hc <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.notMem_empty]
      · constructor <;> rintro h
        · exact h.2.symm
        · subst h; exact ⟨hc, rfl⟩
      · rw [iff_false]; rintro ⟨hfg, rfl⟩; exact hc hfg
    rw [hflt]; split_ifs <;> simp
  have hgroup :
      ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
          (if f (completeAssign ρ y) = g (completeAssign ρ y) then
            restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0) =
        ∑ x : Fin n → Bool,
          (if f x = g x then
            ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
              (if completeAssign ρ y = x then restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0)
          else 0) := by
    simp_rw [hrew]
    conv_lhs => arg 2; ext ρ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : f x = g x
    · rw [ite_eq_left hx]
      refine Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun y _ => ?_))
      simp [hx]
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero (fun ρ _ => Finset.sum_eq_zero (fun y _ => by simp [hx]))
  rw [hgroup]
  let e : Restriction n × (Fin n → Bool) ≃ (Fin n → Option Bool × Bool) :=
    { toFun := fun ⟨ρ, y⟩ j => (ρ j, y j)
      invFun := fun z => (fun j => (z j).1, fun j => (z j).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hfiber : ∀ x : Fin n → Bool,
      ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
        (if completeAssign ρ y = x then restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0) =
      (2 : ℝ)⁻¹ ^ n := by
    intro x
    have hsum1 :
        ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
            (if completeAssign ρ y = x then restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n else 0) =
          ∑ z : Fin n → Option Bool × Bool,
            ∏ j : Fin n, if (z j).1.getD (z j).2 = x j then coordPMF p (z j).1 * (2 : ℝ)⁻¹ else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun ⟨ρ, y⟩ => ?_)
      have hcond : completeAssign ρ y = x ↔ ∀ j : Fin n, (ρ j).getD (y j) = x j :=
        ⟨fun h j => congrFun h j, fun h => funext h⟩
      by_cases hc : completeAssign ρ y = x
      · rw [ite_eq_left hc]
        have hall := hcond.mp hc
        have hprod : ∏ j : Fin n,
            (if (e (ρ, y) j).1.getD (e (ρ, y) j).2 = x j then coordPMF p (e (ρ, y) j).1 * (2 : ℝ)⁻¹
              else 0) = ∏ j : Fin n, (coordPMF p (ρ j) * (2 : ℝ)⁻¹) := by
          refine Finset.prod_congr rfl (fun j _ => ?_); simp [e, hall j]
        rw [hprod, Finset.prod_mul_distrib]; simp [restrictPMF]
      · rw [ite_eq_right hc]
        have hnot : ¬∀ j : Fin n, (ρ j).getD (y j) = x j := fun ha => hc (hcond.mpr ha)
        push Not at hnot; obtain ⟨j, hj⟩ := hnot
        symm; apply Finset.prod_eq_zero (Finset.mem_univ j); simp [e, hj]
    rw [hsum1, ← Fintype.prod_sum (fun (j : Fin n) (ob : Option Bool × Bool) =>
      if ob.1.getD ob.2 = x j then coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0)]
    have hfac : ∀ j : Fin n,
        ∑ ob : Option Bool × Bool,
          (if ob.1.getD ob.2 = x j then coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0) = (2 : ℝ)⁻¹ :=
      fun j => single_coord_marginal_agree p (x j)
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hfiber]; unfold agreeProb; rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring

end PNP.Ross15BoundedDepthSwitchingCore
