/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import PNP.Hastad98FormulaShrinkCore

/-!
# Decision-Tree Shrinkage, Decision Lists, Useful Indices, and Clause Augmentation (Rossman 2021)

This module formalizes Section 2, Section 3.1 (Theorem 2), and the structural/combinatorial
foundations of Section 3.2 (useful indices `U(ρ)`, restriction `L ↾ ρ`, augmentation `ρ^{(ℓ)}`,
injectivity, and restriction probability ratio Eq. `(3)`) of Benjamin Rossman,
*Shrinkage of Decision Lists and DNF Formulas*, ITCS 2021, LIPIcs Vol. 185, pp. 70:1–70:14
(`doi:10.4230/LIPIcs.ITCS.2021.70`).

## Main Results

1. **General-Codomain Decision Trees (`SigmaDT`) & Theorem 2 (`Section 1`):**
   - `SigmaDT n Out`, `SigmaDT.eval`, `SigmaDT.size` (leaf count), `SigmaDT.depth`,
     `SigmaDT.restrict`, `SigmaDT.prune`, `dtSize`, and `dtDepth`.
   - `rossman21_theorem2_dt_shrinkage`: for every `p ∈ [0, 1]` and `f : (Fin n → Bool) → Out`,
     `𝔼_{ρ ~ R_p}[DT(f ↾ ρ)] ≤ DT(f)^{log₂(1 + p)}`.
   - `rossman21_theorem2_parity_tight`: exact tightness witness on `k`-bit parity
     (`DT(⊕_k) = 2^k` and `𝔼_{ρ ~ R_p}[DT(⊕_k ↾ ρ)] = (1 + p)^k`).
2. **Clauses, DNFs, CNFs, Decision Lists, `ODL`, `wODL`, & Proposition 12 (`Section 2`):**
   - `Clause n := Fin n → Option Bool`, `R21DNF n`, `R21CNF n`, `dnfSize`, `cnfSize`,
     `DecisionList n Out`, `dlSize`, `odlSize`, `wodlSize`, and width/depth measures.
   - `rossman21_prop12_size_hierarchy`: `1 ≤ DL(f) ≤ min(DNF(f) + 1, CNF(f) + 1) ≤ DNF(f) + CNF(f) ≤ DT(f)`
     and `DL(f) ≤ wODL(f) ≤ ODL(f) ≤ DT(f)`.
   - `rossman21_prop12_width_depth_hierarchy`: `DLwidth ≤ min(DNFwidth, CNFwidth) ≤ DTdepth ≤ DNFwidth · CNFwidth`
     and `⌈log₂(DT)⌉ ≤ DTdepth`.
3. **Useful Indices `U(ρ)`, Restriction `L ↾ ρ`, Augmentation `ρ^{(ℓ)}`, & Eq. `(3)` (`Section 3`):**
   - `usefulIndices L ρ`, `restrictDL L ρ`, and Eq. `(1)` (`DL(f ↾ ρ) ≤ |U(ρ)|`, plus `ODL`/`wODL` variants).
   - `augmentRestr ρ C`, the repaired `[R21-E2]` inclusion `ℓ ∈ U(ρ^{(ℓ)}) ∧ U(ρ^{(ℓ)}) ⊆ U(ρ) ∩ [ℓ]`
     (`usefulIndices_augmentRestr_mem` and `usefulIndices_augmentRestr_subset`), strict injectivity
     `ρ ↦ (ρ^{(ℓ)}, Stars(ρ) ∩ Vars(C_ℓ))` without external lemmas (`augTrace_injective`),
     an explicit finite counterexample disproving the printed equality `U(ρ^{(ℓ)}) = U(ρ) ∩ [ℓ]`
     (`r21_e2_equality_counterexample`), and exact Eq. `(3)` weight identity (`restrWeight_augmentRestr`).
-/

set_option autoImplicit false

namespace PNP.R21DecisionListUsefulIndicesCore

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore

/-! ## Section 1: Elementary Inequalities and General-Codomain Decision Trees (`Theorem 2`) -/

/-- The all-star empty restriction leaving every coordinate unrestricted. -/
def emptyRestr {n : Nat} : Restriction n :=
  fun _ => none

/-- A single-variable restriction fixing coordinate `v` to `b`. -/
def singleRestr {n : Nat} (v : Fin n) (b : Bool) : Restriction n :=
  fun i => if i = v then some b else none

/-- Binary-power upper bound on `[0, ∞)` for exponent `c ∈ [0, 1]`: `x^c ≤ c * x + (1 - c)`. -/
theorem rpow_le_linear_of_unit {x c : ℝ} (hx : 0 ≤ x) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    x ^ c ≤ c * x + (1 - c) := by
  by_cases hc_eq0 : c = 0
  · subst hc_eq0; simp
  by_cases hc_eq1 : c = 1
  · subst hc_eq1; simp
  have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq0)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr (lt_of_le_of_ne hc1 hc_eq1)
  by_cases hx0 : x = 0
  · subst hx0
    rw [Real.zero_rpow hc_eq0]
    linarith
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx_pos c
  have hlog1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hxc_pos)
  have hlog2 := Real.log_le_sub_one_of_pos (div_pos one_pos hxc_pos)
  have hlhs : c * Real.log (x / x ^ c) + (1 - c) * Real.log (1 / x ^ c) = 0 := by
    rw [Real.log_div hx_pos.ne' hxc_pos.ne', Real.log_div one_ne_zero hxc_pos.ne', Real.log_one,
      Real.log_rpow hx_pos c]
    ring
  have hrhs : c * (x / x ^ c - 1) + (1 - c) * (1 / x ^ c - 1) =
      (c * x + (1 - c)) / x ^ c - 1 := by
    field_simp [hxc_pos.ne']
    ring
  have hsum : 0 ≤ (c * x + (1 - c)) / x ^ c - 1 := by
    calc (0 : ℝ) = c * Real.log (x / x ^ c) + (1 - c) * Real.log (1 / x ^ c) := hlhs.symm
      _ ≤ c * (x / x ^ c - 1) + (1 - c) * (1 / x ^ c - 1) := by gcongr
      _ = (c * x + (1 - c)) / x ^ c - 1 := hrhs
  have hdiv : 1 ≤ (c * x + (1 - c)) / x ^ c := by linarith
  exact (one_le_div hxc_pos).mp hdiv

/-- Concave two-point Jensen inequality for `t ↦ t^c` with `c ∈ [0, 1]`. -/
theorem rpow_two_mean_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (a ^ c + b ^ c) / 2 ≤ ((a + b) / 2) ^ c := by
  by_cases hsum0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    by_cases hc : c = 0
    · subst hc; norm_num
    · simp [Real.zero_rpow hc]
  have hm_pos : 0 < (a + b) / 2 := by
    have : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum0)
    linarith
  set m := (a + b) / 2
  have ha_lin := rpow_le_linear_of_unit (div_nonneg ha hm_pos.le) hc0 hc1
  have hb_lin := rpow_le_linear_of_unit (div_nonneg hb hm_pos.le) hc0 hc1
  have havg : ((a / m) ^ c + (b / m) ^ c) / 2 ≤ 1 := by
    have hsum_ab : a / m + b / m = 2 := by
      dsimp only [m]
      field_simp [hm_pos.ne']
    have hc_mul : c * (a / m) + c * (b / m) = 2 * c := by
      calc c * (a / m) + c * (b / m) = c * (a / m + b / m) := by ring
        _ = c * 2 := by rw [hsum_ab]
        _ = 2 * c := by ring
    linarith [ha_lin, hb_lin, hc_mul]
  have hm_c_pos : 0 < m ^ c := Real.rpow_pos_of_pos hm_pos c
  rw [Real.div_rpow ha hm_pos.le, Real.div_rpow hb hm_pos.le] at havg
  have hmul := mul_le_mul_of_nonneg_right havg hm_c_pos.le
  calc (a ^ c + b ^ c) / 2 = (a ^ c / m ^ c + b ^ c / m ^ c) / 2 * m ^ c := by
        field_simp [hm_c_pos.ne']
    _ ≤ 1 * m ^ c := hmul
    _ = m ^ c := one_mul _

/-- Weighted finite-support Jensen inequality for `t ↦ t^c` (`c ∈ [0, 1]`). -/
theorem weighted_sum_rpow_le {ι : Type*} (S : Finset ι) (μ X : ι → ℝ) {c : ℝ}
    (hμ0 : ∀ i ∈ S, 0 ≤ μ i) (hμsum : ∑ i ∈ S, μ i = 1) (hX0 : ∀ i ∈ S, 0 ≤ X i)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∑ i ∈ S, μ i * (X i) ^ c ≤ (∑ i ∈ S, μ i * X i) ^ c := by
  set E := ∑ i ∈ S, μ i * X i
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun i hi => mul_nonneg (hμ0 i hi) (hX0 i hi))
  by_cases hE_eq0 : E = 0
  · rw [hE_eq0]
    by_cases hc : c = 0
    · subst hc
      simp only [Real.rpow_zero, mul_one]
      linarith [hμsum]
    · have hzero : ∀ i ∈ S, μ i * (X i) ^ c = 0 := by
        intro i hi
        have hi0 : μ i * X i = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg (hμ0 j hj) (hX0 j hj))
            |>.mp hE_eq0 i hi
        rcases mul_eq_zero.mp hi0 with hμi | hXi
        · simp [hμi]
        · simp [hXi, Real.zero_rpow hc]
      rw [Finset.sum_eq_zero hzero, Real.zero_rpow hc]
  have hE_pos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE_eq0)
  have hEc_pos : 0 < E ^ c := Real.rpow_pos_of_pos hE_pos c
  have hpoint : ∀ i ∈ S, μ i * (X i) ^ c ≤ E ^ c * (c * (μ i * X i / E) + (1 - c) * μ i) := by
    intro i hi
    have hlin := rpow_le_linear_of_unit (div_nonneg (hX0 i hi) hE_pos.le) hc0 hc1
    rw [Real.div_rpow (hX0 i hi) hE_pos.le] at hlin
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin hEc_pos.le) (hμ0 i hi)
    have hlhs : μ i * (E ^ c * ((X i) ^ c / E ^ c)) = μ i * (X i) ^ c := by
      field_simp [hEc_pos.ne']
    have hrhs : μ i * (E ^ c * (c * (X i / E) + (1 - c))) =
        E ^ c * (c * (μ i * X i / E) + (1 - c) * μ i) := by
      ring
    linarith
  calc ∑ i ∈ S, μ i * (X i) ^ c
      ≤ ∑ i ∈ S, E ^ c * (c * (μ i * X i / E) + (1 - c) * μ i) := Finset.sum_le_sum hpoint
    _ = E ^ c * (c * (E / E) + (1 - c) * ∑ i ∈ S, μ i) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        have h1 : ∑ i ∈ S, c * (μ i * X i / E) = c * (E / E) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
        have h2 : ∑ i ∈ S, (1 - c) * μ i = (1 - c) * ∑ i ∈ S, μ i := by
          rw [← Finset.mul_sum]
        rw [h1, h2]
    _ = E ^ c := by
        rw [div_self hE_pos.ne', hμsum]
        ring

/-- Product weight factoring at coordinate `v`: splitting `restrWeight p ρ` into coordinate `v`
and all other coordinates. -/
theorem restrWeight_split {n : Nat} (p : ℝ) (ρ : Restriction n) (v : Fin n) :
    restrWeight p ρ = coordWeight p (ρ v) * ∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j) := by
  unfold restrWeight
  exact (Finset.mul_prod_erase Finset.univ (fun j => coordWeight p (ρ j)) (Finset.mem_univ v)).symm

/-- Splitting `restrExpect p g` on coordinate `v` via free (`none`) restrictions. -/
theorem restrExpect_split_coord {n : Nat} (v : Fin n) (p : ℝ) (g : Restriction n → ℝ) :
    restrExpect p g =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ρ v = none),
        (∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j)) *
          (p * g ρ + ((1 - p) / 2) * g (Function.update ρ v (some false)) +
            ((1 - p) / 2) * g (Function.update ρ v (some true))) := by
  let R0 := Finset.univ.filter (fun ρ : Restriction n => ρ v = none)
  let Rfalse := Finset.univ.filter (fun ρ : Restriction n => ρ v = some false)
  let Rtrue := Finset.univ.filter (fun ρ : Restriction n => ρ v = some true)
  have hpart : ∀ h : Restriction n → ℝ,
      ∑ ρ : Restriction n, h ρ =
        (∑ ρ ∈ R0, h ρ) + (∑ ρ ∈ Rfalse, h ρ) + (∑ ρ ∈ Rtrue, h ρ) := by
    intro h
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ρ : Restriction n => ρ v = none) h).symm
    have hnot : Finset.univ.filter (fun ρ : Restriction n => ¬ρ v = none) = Rfalse ∪ Rtrue := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Rfalse, Rtrue]
      cases hρ : ρ v with
      | none => simp
      | some b => cases b <;> simp
    have hdisj : Disjoint Rfalse Rtrue := by
      rw [Finset.disjoint_filter]
      intro ρ _ h1 h2
      rw [h1] at h2
      cases h2
    rw [hnot, Finset.sum_union hdisj] at hsplit1
    linarith
  have hbij_false : ∑ ρ ∈ Rfalse, restrWeight p ρ * g ρ =
      ∑ ρ ∈ R0, (∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j)) *
        (((1 - p) / 2) * g (Function.update ρ v (some false))) := by
    refine Finset.sum_bij (fun ρ _ => Function.update ρ v none) ?_ ?_ ?_ ?_
    · intro ρ _; simp [R0]
    · intro ρ₁ h1 ρ₂ h2 heq
      funext j
      by_cases hj : j = v
      · subst hj
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1', h2']
      · have := congrFun heq j
        simpa [Function.update_of_ne hj] using this
    · intro σ hσ
      refine ⟨Function.update σ v (some false), ?_, ?_⟩
      · simp [Rfalse]
      · funext j
        by_cases hj : j = v
        · subst hj; simp [(Finset.mem_filter.mp hσ).2]
        · simp [Function.update_of_ne hj]
    · intro ρ hρ
      have hρv : ρ v = some false := (Finset.mem_filter.mp hρ).2
      have hupd : Function.update (Function.update ρ v none) v (some false) = ρ := by
        funext j
        by_cases hj : j = v
        · subst hj; simp [hρv]
        · simp [Function.update_of_ne hj]
      have hprod : ∏ j ∈ Finset.univ.erase v, coordWeight p (Function.update ρ v none j) =
          ∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j) := by
        apply Finset.prod_congr rfl; intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hupd, hprod, restrWeight_split p ρ v, hρv]
      simp only [coordWeight]; ring
  have hbij_true : ∑ ρ ∈ Rtrue, restrWeight p ρ * g ρ =
      ∑ ρ ∈ R0, (∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j)) *
        (((1 - p) / 2) * g (Function.update ρ v (some true))) := by
    refine Finset.sum_bij (fun ρ _ => Function.update ρ v none) ?_ ?_ ?_ ?_
    · intro ρ _; simp [R0]
    · intro ρ₁ h1 ρ₂ h2 heq
      funext j
      by_cases hj : j = v
      · subst hj
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1', h2']
      · have := congrFun heq j
        simpa [Function.update_of_ne hj] using this
    · intro σ hσ
      refine ⟨Function.update σ v (some true), ?_, ?_⟩
      · simp [Rtrue]
      · funext j
        by_cases hj : j = v
        · subst hj; simp [(Finset.mem_filter.mp hσ).2]
        · simp [Function.update_of_ne hj]
    · intro ρ hρ
      have hρv : ρ v = some true := (Finset.mem_filter.mp hρ).2
      have hupd : Function.update (Function.update ρ v none) v (some true) = ρ := by
        funext j
        by_cases hj : j = v
        · subst hj; simp [hρv]
        · simp [Function.update_of_ne hj]
      have hprod : ∏ j ∈ Finset.univ.erase v, coordWeight p (Function.update ρ v none j) =
          ∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j) := by
        apply Finset.prod_congr rfl; intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hupd, hprod, restrWeight_split p ρ v, hρv]
      simp only [coordWeight]; ring
  have h0 : ∑ ρ ∈ R0, restrWeight p ρ * g ρ =
      ∑ ρ ∈ R0, (∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j)) * (p * g ρ) := by
    apply Finset.sum_congr rfl; intro ρ hρ
    have hρv : ρ v = none := (Finset.mem_filter.mp hρ).2
    rw [restrWeight_split p ρ v, hρv]
    simp only [coordWeight]; ring
  unfold restrExpect
  rw [hpart (fun ρ => restrWeight p ρ * g ρ), h0, hbij_false, hbij_true,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ρ _; ring

/-- A general-codomain binary decision tree over `n` Boolean inputs with leaf values in `Out : Type`. -/
inductive SigmaDT (n : Nat) (Out : Type) : Type where
  | leaf (val : Out) : SigmaDT n Out
  | branch (var : Fin n) (lo hi : SigmaDT n Out) : SigmaDT n Out
  deriving DecidableEq, Repr

/-- Evaluate a `SigmaDT` on Boolean input `x : Fin n → Bool`. -/
def SigmaDT.eval {n : Nat} {Out : Type} : SigmaDT n Out → (Fin n → Bool) → Out
  | .leaf val, _ => val
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Leaf count (`size`) of a `SigmaDT` (Definition 10 of Rossman 2021). -/
def SigmaDT.size {n : Nat} {Out : Type} : SigmaDT n Out → Nat
  | .leaf _ => 1
  | .branch _ lo hi => lo.size + hi.size

/-- Internal node + leaf count used as fuel for path pruning. -/
def SigmaDT.nodeCount {n : Nat} {Out : Type} : SigmaDT n Out → Nat
  | .leaf _ => 1
  | .branch _ lo hi => 1 + lo.nodeCount + hi.nodeCount

/-- Depth of a `SigmaDT` (maximum number of variable queries on any root-to-leaf path). -/
def SigmaDT.depth {n : Nat} {Out : Type} : SigmaDT n Out → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Every decision tree has leaf size at least `1`. -/
theorem SigmaDT.one_le_size {n : Nat} {Out : Type} : ∀ T : SigmaDT n Out, 1 ≤ T.size
  | .leaf _ => Nat.le_refl 1
  | .branch _ lo _ => Nat.le_trans (one_le_size lo) (Nat.le_add_right _ _)

/-- A decision tree of depth `d` has at most `2^d` leaves. -/
theorem SigmaDT.size_le_two_pow_depth {n : Nat} {Out : Type} :
    ∀ T : SigmaDT n Out, T.size ≤ 2 ^ T.depth
  | .leaf _ => by simp [SigmaDT.size, SigmaDT.depth]
  | .branch _ lo hi => by
      simp only [SigmaDT.size, SigmaDT.depth]
      have h1 : lo.size ≤ 2 ^ max lo.depth hi.depth :=
        (size_le_two_pow_depth lo).trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
      have h2 : hi.size ≤ 2 ^ max lo.depth hi.depth :=
        (size_le_two_pow_depth hi).trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
      rw [Nat.add_comm 1, pow_succ]
      omega

/-- Variables queried anywhere inside a `SigmaDT`. -/
def SigmaDT.vars {n : Nat} {Out : Type} : SigmaDT n Out → Finset (Fin n)
  | .leaf _ => ∅
  | .branch v lo hi => insert v (lo.vars ∪ hi.vars)

/-- No variable is queried more than once on any root-to-leaf path of `T`. -/
def SigmaDT.NoDup {n : Nat} {Out : Type} : SigmaDT n Out → Prop
  | .leaf _ => True
  | .branch v lo hi => v ∉ lo.vars ∧ v ∉ hi.vars ∧ lo.NoDup ∧ hi.NoDup

/-- Restrict a `SigmaDT` by a partial restriction `ρ`, collapsing fixed variable queries. -/
def SigmaDT.restrict {n : Nat} {Out : Type} (ρ : Restriction n) : SigmaDT n Out → SigmaDT n Out
  | .leaf val => .leaf val
  | .branch v lo hi =>
      match ρ v with
      | none => .branch v (lo.restrict ρ) (hi.restrict ρ)
      | some false => lo.restrict ρ
      | some true => hi.restrict ρ

/-- Restriction preserves evaluation against `fillRestr ρ x`. -/
theorem SigmaDT.eval_restrict {n : Nat} {Out : Type} (ρ : Restriction n) :
    ∀ (T : SigmaDT n Out) (x : Fin n → Bool), (T.restrict ρ).eval x = T.eval (fillRestr ρ x)
  | .leaf _, _ => rfl
  | .branch v lo hi, x => by
      cases hρ : ρ v with
      | none =>
          simp only [SigmaDT.restrict, hρ, SigmaDT.eval, fillRestr, Option.getD_none]
          cases hx : x v <;> simp [eval_restrict ρ _ x]
      | some b =>
          cases b
          · simp only [SigmaDT.restrict, hρ, SigmaDT.eval, fillRestr, Option.getD_some,
              Bool.false_eq_true, ↓reduceIte]
            exact eval_restrict ρ lo x
          · simp only [SigmaDT.restrict, hρ, SigmaDT.eval, fillRestr, Option.getD_some, ↓reduceIte]
            exact eval_restrict ρ hi x

/-- Restriction never increases leaf size. -/
theorem SigmaDT.size_restrict_le {n : Nat} {Out : Type} (ρ : Restriction n) :
    ∀ T : SigmaDT n Out, (T.restrict ρ).size ≤ T.size
  | .leaf _ => Nat.le_refl 1
  | .branch v lo hi => by
      simp only [SigmaDT.restrict, SigmaDT.size]
      cases ρ v with
      | none => exact Nat.add_le_add (size_restrict_le ρ lo) (size_restrict_le ρ hi)
      | some b =>
          cases b
          · exact (size_restrict_le ρ lo).trans (Nat.le_add_right _ _)
          · exact (size_restrict_le ρ hi).trans (Nat.le_add_left _ _)

/-- Restriction never increases `nodeCount`. -/
theorem SigmaDT.nodeCount_restrict_le {n : Nat} {Out : Type} (ρ : Restriction n) :
    ∀ T : SigmaDT n Out, (T.restrict ρ).nodeCount ≤ T.nodeCount
  | .leaf _ => Nat.le_refl 1
  | .branch v lo hi => by
      simp only [SigmaDT.restrict, SigmaDT.nodeCount]
      cases ρ v with
      | none =>
          have h1 := nodeCount_restrict_le ρ lo
          have h2 := nodeCount_restrict_le ρ hi
          simp only [SigmaDT.nodeCount]; omega
      | some b =>
          cases b
          · exact (nodeCount_restrict_le ρ lo).trans (by omega)
          · exact (nodeCount_restrict_le ρ hi).trans (by omega)

/-- Restriction never increases depth. -/
theorem SigmaDT.depth_restrict_le {n : Nat} {Out : Type} (ρ : Restriction n) :
    ∀ T : SigmaDT n Out, (T.restrict ρ).depth ≤ T.depth
  | .leaf _ => Nat.le_refl 0
  | .branch v lo hi => by
      simp only [SigmaDT.restrict, SigmaDT.depth]
      cases ρ v with
      | none =>
          have h1 := depth_restrict_le ρ lo
          have h2 := depth_restrict_le ρ hi
          simp only [SigmaDT.depth]; omega
      | some b =>
          cases b
          · exact (depth_restrict_le ρ lo).trans (by omega)
          · exact (depth_restrict_le ρ hi).trans (by omega)

/-- Every variable remaining in `T.restrict ρ` was in `T.vars` and free under `ρ`. -/
theorem SigmaDT.vars_restrict_subset {n : Nat} {Out : Type} (ρ : Restriction n) :
    ∀ (T : SigmaDT n Out) (w : Fin n), w ∈ (T.restrict ρ).vars → w ∈ T.vars ∧ ρ w = none
  | .leaf _, _, hw => by simp [SigmaDT.restrict, SigmaDT.vars] at hw
  | .branch v lo hi, w, hw => by
      simp only [SigmaDT.restrict] at hw
      cases hρ : ρ v with
      | none =>
          rw [hρ] at hw
          simp only [SigmaDT.vars, Finset.mem_insert, Finset.mem_union] at hw ⊢
          rcases hw with rfl | hlo | hhi
          · exact ⟨Or.inl rfl, hρ⟩
          · obtain ⟨hm, hnone⟩ := vars_restrict_subset ρ lo w hlo
            exact ⟨Or.inr (Or.inl hm), hnone⟩
          · obtain ⟨hm, hnone⟩ := vars_restrict_subset ρ hi w hhi
            exact ⟨Or.inr (Or.inr hm), hnone⟩
      | some b =>
          rw [hρ] at hw
          cases b
          · obtain ⟨hm, hnone⟩ := vars_restrict_subset ρ lo w hw
            exact ⟨by simp [SigmaDT.vars, hm], hnone⟩
          · obtain ⟨hm, hnone⟩ := vars_restrict_subset ρ hi w hw
            exact ⟨by simp [SigmaDT.vars, hm], hnone⟩

/-- Updating `ρ` at a coordinate `v ∉ T.vars` leaves `T.restrict ρ` unchanged. -/
theorem SigmaDT.restrict_update_of_notMem {n : Nat} {Out : Type} (ρ : Restriction n) {v : Fin n}
    (o : Option Bool) : ∀ (T : SigmaDT n Out), v ∉ T.vars →
      T.restrict (Function.update ρ v o) = T.restrict ρ
  | .leaf _, _ => rfl
  | .branch w lo hi, hnot => by
      simp only [SigmaDT.vars, Finset.mem_insert, Finset.mem_union, not_or] at hnot
      obtain ⟨hvw, hlo, hhi⟩ := hnot
      have hwne : w ≠ v := Ne.symm hvw
      simp only [SigmaDT.restrict, Function.update_of_ne hwne]
      cases ρ w with
      | none =>
          rw [restrict_update_of_notMem ρ o lo hlo, restrict_update_of_notMem ρ o hi hhi]
      | some b =>
          cases b
          · exact restrict_update_of_notMem ρ o lo hlo
          · exact restrict_update_of_notMem ρ o hi hhi

/-- Fuel-bounded pruning eliminating duplicate variable queries along root-to-leaf paths. -/
def SigmaDT.pruneAux {n : Nat} {Out : Type} : Nat → SigmaDT n Out → SigmaDT n Out
  | 0, T => T
  | _ + 1, .leaf val => .leaf val
  | s + 1, .branch v lo hi =>
      .branch v (pruneAux s (lo.restrict (singleRestr v false)))
        (pruneAux s (hi.restrict (singleRestr v true)))

/-- Prune duplicate variable queries from a `SigmaDT`. -/
def SigmaDT.prune {n : Nat} {Out : Type} (T : SigmaDT n Out) : SigmaDT n Out :=
  T.pruneAux T.nodeCount

private theorem SigmaDT.vars_pruneAux_subset {n : Nat} {Out : Type} :
    ∀ (s : Nat) (T : SigmaDT n Out) (w : Fin n), w ∈ (T.pruneAux s).vars → w ∈ T.vars
  | 0, _, _, hw => hw
  | _ + 1, .leaf _, _, hw => hw
  | s + 1, .branch v lo hi, w, hw => by
      simp only [SigmaDT.pruneAux, SigmaDT.vars, Finset.mem_insert, Finset.mem_union] at hw ⊢
      rcases hw with rfl | hlo | hhi
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (vars_restrict_subset _ lo w (vars_pruneAux_subset s _ w hlo)).1)
      · exact Or.inr (Or.inr (vars_restrict_subset _ hi w (vars_pruneAux_subset s _ w hhi)).1)

private theorem SigmaDT.noDup_pruneAux {n : Nat} {Out : Type} :
    ∀ (s : Nat) (T : SigmaDT n Out), T.nodeCount ≤ s → (T.pruneAux s).NoDup
  | 0, .leaf _, hs => by simp [SigmaDT.nodeCount] at hs
  | 0, .branch _ _ _, hs => by simp [SigmaDT.nodeCount] at hs
  | _ + 1, .leaf _, _ => trivial
  | s + 1, .branch v lo hi, hs => by
      simp only [SigmaDT.nodeCount] at hs
      have hs0 : (lo.restrict (singleRestr v false)).nodeCount ≤ s :=
        (nodeCount_restrict_le _ lo).trans (by omega)
      have hs1 : (hi.restrict (singleRestr v true)).nodeCount ≤ s :=
        (nodeCount_restrict_le _ hi).trans (by omega)
      refine ⟨?_, ?_, noDup_pruneAux s _ hs0, noDup_pruneAux s _ hs1⟩
      · intro hv
        have h := (vars_restrict_subset (singleRestr v false) lo v (vars_pruneAux_subset s _ v hv)).2
        simp [singleRestr] at h
      · intro hv
        have h := (vars_restrict_subset (singleRestr v true) hi v (vars_pruneAux_subset s _ v hv)).2
        simp [singleRestr] at h

private theorem SigmaDT.eval_pruneAux {n : Nat} {Out : Type} :
    ∀ (s : Nat) (T : SigmaDT n Out) (x : Fin n → Bool), (T.pruneAux s).eval x = T.eval x
  | 0, _, _ => rfl
  | _ + 1, .leaf _, _ => rfl
  | s + 1, .branch v lo hi, x => by
      simp only [SigmaDT.pruneAux, SigmaDT.eval]
      cases hxv : x v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eval_pruneAux s, eval_restrict]
          congr 1; funext i; by_cases hi' : i = v
          · subst hi'; simp [fillRestr, singleRestr, hxv]
          · simp [fillRestr, singleRestr, hi']
      | true =>
          simp only [↓reduceIte]
          rw [eval_pruneAux s, eval_restrict]
          congr 1; funext i; by_cases hi' : i = v
          · subst hi'; simp [fillRestr, singleRestr, hxv]
          · simp [fillRestr, singleRestr, hi']

private theorem SigmaDT.size_pruneAux_le {n : Nat} {Out : Type} :
    ∀ (s : Nat) (T : SigmaDT n Out), (T.pruneAux s).size ≤ T.size
  | 0, _ => Nat.le_refl _
  | _ + 1, .leaf _ => Nat.le_refl 1
  | s + 1, .branch v lo hi => by
      simp only [SigmaDT.pruneAux, SigmaDT.size]
      exact Nat.add_le_add ((size_pruneAux_le s _).trans (size_restrict_le _ lo))
        ((size_pruneAux_le s _).trans (size_restrict_le _ hi))

private theorem SigmaDT.depth_pruneAux_le {n : Nat} {Out : Type} :
    ∀ (s : Nat) (T : SigmaDT n Out), (T.pruneAux s).depth ≤ T.depth
  | 0, _ => Nat.le_refl _
  | _ + 1, .leaf _ => Nat.le_refl 0
  | s + 1, .branch v lo hi => by
      simp only [SigmaDT.pruneAux, SigmaDT.depth]
      have h0 := (depth_pruneAux_le s (lo.restrict (singleRestr v false))).trans
        (depth_restrict_le _ lo)
      have h1 := (depth_pruneAux_le s (hi.restrict (singleRestr v true))).trans
        (depth_restrict_le _ hi)
      omega

/-- Pruning preserves evaluation, eliminates duplicate queries (`NoDup`), and does not increase
leaf size or depth. -/
theorem SigmaDT.prune_spec {n : Nat} {Out : Type} (T : SigmaDT n Out) :
    (∀ x, T.prune.eval x = T.eval x) ∧ T.prune.NoDup ∧
      T.prune.size ≤ T.size ∧ T.prune.depth ≤ T.depth :=
  ⟨eval_pruneAux T.nodeCount T, noDup_pruneAux T.nodeCount T (Nat.le_refl _),
    size_pruneAux_le T.nodeCount T, depth_pruneAux_le T.nodeCount T⟩

private def liftSigmaDT {m : Nat} {Out : Type} : SigmaDT m Out → SigmaDT (m + 1) Out
  | .leaf v => .leaf v
  | .branch i lo hi => .branch i.succ (liftSigmaDT lo) (liftSigmaDT hi)

private theorem liftSigmaDT_eval {m : Nat} {Out : Type} :
    ∀ (T : SigmaDT m Out) (x : Fin (m + 1) → Bool),
      (liftSigmaDT T).eval x = T.eval (fun i => x i.succ)
  | .leaf _, _ => rfl
  | .branch i lo hi, x => by
      simp only [liftSigmaDT, SigmaDT.eval]
      by_cases hx : x i.succ = true <;> simp [hx, liftSigmaDT_eval _ x]

private theorem liftSigmaDT_depth {m : Nat} {Out : Type} :
    ∀ T : SigmaDT m Out, (liftSigmaDT T).depth = T.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by simp [liftSigmaDT, SigmaDT.depth, liftSigmaDT_depth lo, liftSigmaDT_depth hi]

private theorem liftSigmaDT_size {m : Nat} {Out : Type} :
    ∀ T : SigmaDT m Out, (liftSigmaDT T).size = T.size
  | .leaf _ => rfl
  | .branch _ lo hi => by simp [liftSigmaDT, SigmaDT.size, liftSigmaDT_size lo, liftSigmaDT_size hi]

/-- Every function `f : (Fin n → Bool) → Out` is computed by a `SigmaDT n Out` of depth `≤ n` and
size `≤ 2^n`. -/
theorem SigmaDT.exists_of_fn {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) :
    ∃ T : SigmaDT n Out, (∀ x, T.eval x = f x) ∧ T.depth ≤ n ∧ T.size ≤ 2 ^ n := by
  induction n with
  | zero =>
      refine ⟨.leaf (f Fin.elim0), fun x => ?_, Nat.le_refl 0, Nat.le_refl 1⟩
      have hx : x = Fin.elim0 := funext (fun i => i.elim0)
      subst hx; rfl
  | succ m ih =>
      obtain ⟨T0, h0, hd0, hs0⟩ := ih (fun y => f (Fin.cons false y))
      obtain ⟨T1, h1, hd1, hs1⟩ := ih (fun y => f (Fin.cons true y))
      refine ⟨.branch 0 (liftSigmaDT T0) (liftSigmaDT T1), fun x => ?_, ?_, ?_⟩
      · simp only [SigmaDT.eval, liftSigmaDT_eval, h0, h1]
        have hcons : ∀ b : Bool, x 0 = b → Fin.cons b (fun i => x i.succ) = x := by
          intro b hb; funext j; refine Fin.cases ?_ ?_ j
          · simpa using hb.symm
          · intro k; rfl
        cases hx0 : x 0
        · simp [hcons false hx0]
        · simp [hcons true hx0]
      · simp only [SigmaDT.depth, liftSigmaDT_depth]; omega
      · simp only [SigmaDT.size, liftSigmaDT_size, pow_succ]; omega

/-- Minimum leaf count `DT(f)` of a decision tree computing `f : (Fin n → Bool) → Out`. -/
noncomputable def dtSize {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) : Nat :=
  @Nat.find (fun s => ∃ T : SigmaDT n Out, (∀ x, T.eval x = f x) ∧ T.size ≤ s)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f; ⟨T.size, T, hT, Nat.le_refl _⟩)

/-- Minimum depth `DT_depth(f)` of a decision tree computing `f : (Fin n → Bool) → Out`. -/
noncomputable def dtDepth {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) : Nat :=
  @Nat.find (fun d => ∃ T : SigmaDT n Out, (∀ x, T.eval x = f x) ∧ T.depth ≤ d)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f; ⟨T.depth, T, hT, Nat.le_refl _⟩)

/-- Every `T` computing `f` has `dtSize f ≤ T.size`. -/
theorem dtSize_le {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out} {T : SigmaDT n Out}
    (h : ∀ x, T.eval x = f x) : dtSize f ≤ T.size :=
  @Nat.find_min' (fun s => ∃ U : SigmaDT n Out, (∀ x, U.eval x = f x) ∧ U.size ≤ s)
    (Classical.decPred _) _ _ ⟨T, h, Nat.le_refl _⟩

/-- Every `T` computing `f` has `dtDepth f ≤ T.depth`. -/
theorem dtDepth_le {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out} {T : SigmaDT n Out}
    (h : ∀ x, T.eval x = f x) : dtDepth f ≤ T.depth :=
  @Nat.find_min' (fun d => ∃ U : SigmaDT n Out, (∀ x, U.eval x = f x) ∧ U.depth ≤ d)
    (Classical.decPred _) _ _ ⟨T, h, Nat.le_refl _⟩

/-- Existence of a `NoDup` minimal-size decision tree for `f`. -/
theorem exists_minimal_dt {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) :
    ∃ T : SigmaDT n Out, (∀ x, T.eval x = f x) ∧ T.size = dtSize f ∧ T.NoDup := by
  obtain ⟨T₀, hT₀, hs⟩ := @Nat.find_spec
    (fun s => ∃ T : SigmaDT n Out, (∀ x, T.eval x = f x) ∧ T.size ≤ s)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f; ⟨T.size, T, hT, Nat.le_refl _⟩)
  obtain ⟨heval, hnd, hsz, _⟩ := T₀.prune_spec
  refine ⟨T₀.prune, fun x => by rw [heval, hT₀], ?_, hnd⟩
  exact Nat.le_antisymm (hsz.trans hs) (dtSize_le (fun x => by rw [heval, hT₀]))

/-- Existence of a `NoDup` minimal-depth decision tree for `f`. -/
theorem exists_minimal_depth_dt {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) :
    ∃ T : SigmaDT n Out, (∀ x, T.eval x = f x) ∧ T.depth = dtDepth f ∧ T.NoDup := by
  obtain ⟨T₀, hT₀, hd⟩ := @Nat.find_spec
    (fun d => ∃ T : SigmaDT n Out, (∀ x, T.eval x = f x) ∧ T.depth ≤ d)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f; ⟨T.depth, T, hT, Nat.le_refl _⟩)
  obtain ⟨heval, hnd, _, hdep⟩ := T₀.prune_spec
  refine ⟨T₀.prune, fun x => by rw [heval, hT₀], ?_, hnd⟩
  exact Nat.le_antisymm (hdep.trans hd) (dtDepth_le (fun x => by rw [heval, hT₀]))

/-- `1 ≤ dtSize f` for every function on the hypercube. -/
theorem one_le_dtSize {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) : 1 ≤ dtSize f := by
  obtain ⟨T, _, hsz, _⟩ := exists_minimal_dt f
  rw [← hsz]
  exact T.one_le_size

/-- Extensionality of `dtSize`. -/
theorem dtSize_congr {n : Nat} {Out : Type} {f g : (Fin n → Bool) → Out} (h : ∀ x, f x = g x) :
    dtSize f = dtSize g := by
  have hfg : f = g := funext h
  subst hfg; rfl

/-- Exact expectation recurrence for a `NoDup` decision tree under `R_p`. -/
theorem restrExpect_dt_noDup_branch {n : Nat} {Out : Type} (p : ℝ) (v : Fin n)
    (lo hi : SigmaDT n Out) (hlo : v ∉ lo.vars) (hhi : v ∉ hi.vars) :
    restrExpect p (fun ρ => (((SigmaDT.branch v lo hi).restrict ρ).size : ℝ)) =
      ((1 + p) / 2) *
        (restrExpect p (fun ρ => ((lo.restrict ρ).size : ℝ)) +
          restrExpect p (fun ρ => ((hi.restrict ρ).size : ℝ))) := by
  rw [restrExpect_split_coord v p (fun ρ => (((SigmaDT.branch v lo hi).restrict ρ).size : ℝ))]
  have hL : restrExpect p (fun ρ => ((lo.restrict ρ).size : ℝ)) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ρ v = none),
        (∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j)) * ((lo.restrict ρ).size : ℝ) := by
    rw [restrExpect_split_coord v p (fun ρ => ((lo.restrict ρ).size : ℝ))]
    apply Finset.sum_congr rfl; intro ρ _
    rw [SigmaDT.restrict_update_of_notMem ρ (some false) lo hlo,
      SigmaDT.restrict_update_of_notMem ρ (some true) lo hlo]
    ring
  have hH : restrExpect p (fun ρ => ((hi.restrict ρ).size : ℝ)) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ρ v = none),
        (∏ j ∈ Finset.univ.erase v, coordWeight p (ρ j)) * ((hi.restrict ρ).size : ℝ) := by
    rw [restrExpect_split_coord v p (fun ρ => ((hi.restrict ρ).size : ℝ))]
    apply Finset.sum_congr rfl; intro ρ _
    rw [SigmaDT.restrict_update_of_notMem ρ (some false) hi hhi,
      SigmaDT.restrict_update_of_notMem ρ (some true) hi hhi]
    ring
  rw [hL, hH, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hρv : ρ v = none := (Finset.mem_filter.mp hρ).2
  have h0 : ((SigmaDT.branch v lo hi).restrict ρ).size =
      (lo.restrict ρ).size + (hi.restrict ρ).size := by
    simp [SigmaDT.restrict, hρv, SigmaDT.size]
  have hf : ((SigmaDT.branch v lo hi).restrict (Function.update ρ v (some false))).size =
      (lo.restrict ρ).size := by
    simp [SigmaDT.restrict, SigmaDT.restrict_update_of_notMem ρ (some false) lo hlo]
  have ht : ((SigmaDT.branch v lo hi).restrict (Function.update ρ v (some true))).size =
      (hi.restrict ρ).size := by
    simp [SigmaDT.restrict, SigmaDT.restrict_update_of_notMem ρ (some true) hi hhi]
  rw [h0, hf, ht]
  push_cast
  ring

/-- Tree-level Theorem 2: for every `NoDup` decision tree `T` and `p ∈ [0, 1]`,
`𝔼_{ρ ~ R_p}[size(T ↾ ρ)] ≤ size(T)^{log₂(1 + p)}`. -/
theorem dt_tree_shrinkage {n : Nat} {Out : Type} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ T : SigmaDT n Out, T.NoDup →
      restrExpect p (fun ρ => ((T.restrict ρ).size : ℝ)) ≤
        (T.size : ℝ) ^ Real.logb 2 (1 + p)
  | .leaf val, _ => by
      simp only [SigmaDT.restrict, SigmaDT.size, Nat.cast_one, restrExpect_const, Real.one_rpow,
        le_refl]
  | .branch v lo hi, ⟨hlo, hhi, hnd_lo, hnd_hi⟩ => by
      set c : ℝ := Real.logb 2 (1 + p)
      have hc0 : 0 ≤ c := by
        dsimp only [c]
        exact Real.logb_nonneg (by norm_num) (by linarith)
      have hc1 : c ≤ 1 := by
        dsimp only [c, Real.logb]
        rw [div_le_one (Real.log_pos (by norm_num))]
        exact Real.log_le_log (by linarith) (by linarith)
      have ih_lo := dt_tree_shrinkage hp0 hp1 lo hnd_lo
      have ih_hi := dt_tree_shrinkage hp0 hp1 hi hnd_hi
      rw [restrExpect_dt_noDup_branch p v lo hi hlo hhi]
      have h1p_pos : 0 < 1 + p := by linarith
      have hjens : (((lo.size : ℝ) ^ c + (hi.size : ℝ) ^ c) / 2) ≤
          (((lo.size : ℝ) + (hi.size : ℝ)) / 2) ^ c :=
        rpow_two_mean_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc0 hc1
      have hpow2 : (2 : ℝ) ^ c = 1 + p := by
        dsimp only [c]
        exact Real.rpow_logb (by norm_num) (by norm_num) h1p_pos
      have hm_nn : 0 ≤ (lo.size : ℝ) + (hi.size : ℝ) := by positivity
      have hdiv_eq : (((lo.size : ℝ) + (hi.size : ℝ)) / 2) ^ c =
          ((lo.size : ℝ) + (hi.size : ℝ)) ^ c / (1 + p) := by
        rw [Real.div_rpow hm_nn (by norm_num), hpow2]
      have hmid : (((lo.size : ℝ) ^ c + (hi.size : ℝ) ^ c) / 2) ≤
          ((lo.size : ℝ) + (hi.size : ℝ)) ^ c / (1 + p) :=
        hjens.trans_eq hdiv_eq
      calc ((1 + p) / 2) *
              (restrExpect p (fun ρ => ((lo.restrict ρ).size : ℝ)) +
                restrExpect p (fun ρ => ((hi.restrict ρ).size : ℝ)))
          ≤ ((1 + p) / 2) * ((lo.size : ℝ) ^ c + (hi.size : ℝ) ^ c) := by gcongr
        _ = (1 + p) * (((lo.size : ℝ) ^ c + (hi.size : ℝ) ^ c) / 2) := by ring
        _ ≤ (1 + p) * (((lo.size : ℝ) + (hi.size : ℝ)) ^ c / (1 + p)) :=
              mul_le_mul_of_nonneg_left hmid h1p_pos.le
        _ = ((SigmaDT.branch v lo hi).size : ℝ) ^ c := by
              simp only [SigmaDT.size, Nat.cast_add]
              field_simp [h1p_pos.ne']

/-- **Theorem 2 (Rossman 2021, Shrinkage of Decision Trees):**
For every `p ∈ [0, 1]` and every function `f : (Fin n → Bool) → Out` with arbitrary codomain `Out`,
`𝔼_{ρ ~ R_p}[DT(f ↾ ρ)] ≤ DT(f)^{log₂(1 + p)}`. -/
theorem rossman21_theorem2_dt_shrinkage {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (dtSize (fun x => f (fillRestr ρ x)) : ℝ)) ≤
      (dtSize f : ℝ) ^ Real.logb 2 (1 + p) := by
  obtain ⟨T, hT, hsz, hnd⟩ := exists_minimal_dt f
  have hpoint : ∀ ρ : Restriction n,
      (dtSize (fun x => f (fillRestr ρ x)) : ℝ) ≤ ((T.restrict ρ).size : ℝ) := by
    intro ρ
    exact_mod_cast dtSize_le (fun x => by rw [T.eval_restrict, hT])
  calc restrExpect p (fun ρ => (dtSize (fun x => f (fillRestr ρ x)) : ℝ))
      ≤ restrExpect p (fun ρ => ((T.restrict ρ).size : ℝ)) :=
        restrExpect_mono hp0 hp1 hpoint
    _ ≤ (T.size : ℝ) ^ Real.logb 2 (1 + p) := dt_tree_shrinkage hp0 hp1 T hnd
    _ = (dtSize f : ℝ) ^ Real.logb 2 (1 + p) := by rw [hsz]

private def insertBit {n : Nat} (v : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Fin (n + 1) → Bool :=
  v.insertNth b y

private theorem insertBit_flipBit {n : Nat} (v : Fin (n + 1)) (b : Bool) (y : Fin n → Bool)
    (j : Fin n) :
    insertBit v b (fun k => if k = j then !y k else y k) =
      fun i => if i = v.succAbove j then !(insertBit v b y i) else insertBit v b y i := by
  funext i
  by_cases hiv : i = v
  · rw [hiv]
    simp [insertBit, (Fin.succAbove_ne v j).symm]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hiv
    simp only [insertBit, Fin.insertNth_apply_succAbove]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, (Fin.succAbove_right_injective (p := v)).ne hkj]

private noncomputable def projDT {n : Nat} {Out : Type} (v : Fin (n + 1)) (b : Bool) :
    SigmaDT (n + 1) Out → SigmaDT n Out
  | .leaf val => .leaf val
  | .branch w U0 U1 =>
      if h : w = v then (if b then projDT v b U1 else projDT v b U0)
      else
        let j : Fin n := Classical.choose (Fin.exists_succAbove_eq h)
        .branch j (projDT v b U0) (projDT v b U1)

private theorem projDT_size_le {n : Nat} {Out : Type} (v : Fin (n + 1)) (b : Bool) :
    ∀ U : SigmaDT (n + 1) Out, (projDT v b U).size ≤ U.size
  | .leaf _ => Nat.le_refl 1
  | .branch w U0 U1 => by
      dsimp only [projDT]
      split_ifs
      · exact (projDT_size_le v b U1).trans (Nat.le_add_left _ _)
      · exact (projDT_size_le v b U0).trans (Nat.le_add_right _ _)
      · exact Nat.add_le_add (projDT_size_le v b U0) (projDT_size_le v b U1)

private theorem projDT_eval {n : Nat} {Out : Type} (v : Fin (n + 1)) (b : Bool) :
    ∀ (U : SigmaDT (n + 1) Out) (y : Fin n → Bool),
      (projDT v b U).eval y = U.eval (insertBit v b y)
  | .leaf _, _ => rfl
  | .branch w U0 U1, y => by
      dsimp only [projDT]
      split_ifs with hwv hb
      · have hbt : b = true := hb
        rw [hwv, hbt]
        simp [SigmaDT.eval, insertBit, projDT_eval v true U1 y]
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        rw [hwv, hbf]
        simp [SigmaDT.eval, insertBit, projDT_eval v false U0 y]
      · have hj : v.succAbove (Classical.choose (Fin.exists_succAbove_eq hwv)) = w :=
          Classical.choose_spec (Fin.exists_succAbove_eq hwv)
        simp only [SigmaDT.eval]
        have hxy : insertBit v b y w =
            y (Classical.choose (Fin.exists_succAbove_eq hwv)) := by
          conv_lhs => rw [← hj, insertBit, Fin.insertNth_apply_succAbove]
        rw [hxy]
        cases y (Classical.choose (Fin.exists_succAbove_eq hwv)) <;>
          simp [projDT_eval v b U0 y, projDT_eval v b U1 y]

/-- Any decision tree computing an everywhere-sensitive function on `n` bits has at least `2^n`
leaves. -/
theorem two_pow_le_size_of_everywhere_sensitive :
    ∀ {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out),
      (∀ (x : Fin n → Bool) (i : Fin n),
        f (fun j => if j = i then !x j else x j) ≠ f x) →
      ∀ (T : SigmaDT n Out), (∀ x, T.eval x = f x) → 2 ^ n ≤ T.size
  | 0, _, _, _, T, _ => by simpa using T.one_le_size
  | n + 1, Out, f, hsens, .leaf val, hT => by
      have h0 := hT (fun _ => false)
      have h1 := hT (fun j => if j = (0 : Fin (n + 1)) then true else false)
      simp only [SigmaDT.eval] at h0 h1
      have hne := hsens (fun _ => false) 0
      simp only [Bool.not_false] at hne
      exact absurd (h1.symm.trans h0) hne
  | n + 1, Out, f, hsens, .branch v lo hi, hT => by
      have hsens_b : ∀ (b : Bool) (y : Fin n → Bool) (j : Fin n),
          f (insertBit v b (fun k => if k = j then !y k else y k)) ≠ f (insertBit v b y) := by
        intro b y j
        rw [insertBit_flipBit]
        exact hsens (insertBit v b y) (v.succAbove j)
      have hlo_sz : 2 ^ n ≤ lo.size := by
        have h2 := two_pow_le_size_of_everywhere_sensitive
          (fun y => f (insertBit v false y)) (hsens_b false)
          (projDT v false lo) (fun y => by
            rw [projDT_eval]
            have hT' := hT (insertBit v false y)
            simpa [SigmaDT.eval, insertBit] using hT')
        exact h2.trans (projDT_size_le v false lo)
      have hhi_sz : 2 ^ n ≤ hi.size := by
        have h2 := two_pow_le_size_of_everywhere_sensitive
          (fun y => f (insertBit v true y)) (hsens_b true)
          (projDT v true hi) (fun y => by
            rw [projDT_eval]
            have hT' := hT (insertBit v true y)
            simpa [SigmaDT.eval, insertBit] using hT')
        exact h2.trans (projDT_size_le v true hi)
      simp only [SigmaDT.size, pow_succ]
      omega

/-- Exact parity function on `k` bits: `x₀ ⊕ x₁ ⊕ ... ⊕ x_{k-1}`. -/
def parityBool (k : Nat) (x : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (x i)) false

private theorem foldl_xor_init (init : Bool) (l : List Bool) :
    l.foldl xor init = xor init (l.foldl xor false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init a), ih a, Bool.xor_assoc]

private theorem foldl_congr_mem {α β : Type} {f g : β → α → β} :
    ∀ (l : List α) (b : β), (∀ a ∈ l, ∀ acc, f acc a = g acc a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: t, b, h => by
      simp only [List.foldl_cons]
      rw [h a List.mem_cons_self b]
      exact foldl_congr_mem t (g b a) (fun x hx acc => h x (List.mem_cons_of_mem a hx) acc)

private theorem parityBool_flipBit {k : Nat} (x : Fin k → Bool) (i : Fin k) :
    parityBool k (fun j => if j = i then !x j else x j) = !parityBool k x := by
  have hflip : ∀ (l : List (Fin k)) (hnd : l.Nodup) (init : Bool),
      i ∈ l →
      l.foldl (fun acc j => xor acc (if j = i then !x j else x j)) init =
        !(l.foldl (fun acc j => xor acc (x j)) init) := by
    intro l hnd init hi
    induction l generalizing init with
    | nil => cases hi
    | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hi with rfl | hit
        · simp only [↓reduceIte]
          have hrest : t.foldl (fun acc j => xor acc (if j = i then !x j else x j))
              (xor init (!x i)) =
              t.foldl (fun acc j => xor acc (x j)) (xor init (!x i)) := by
            apply foldl_congr_mem
            intro j hj acc
            have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
            simp [hne]
          rw [hrest]
          have h1 : ∀ c : Bool, t.foldl (fun acc j => xor acc (x j)) c =
              xor c (t.foldl (fun acc j => xor acc (x j)) false) := by
            intro c
            have := foldl_xor_init c (t.map x)
            simpa [List.foldl_map] using this
          rw [h1 (xor init (!x i)), h1 (xor init (x i))]
          cases init <;> cases x i <;> cases (t.foldl (fun acc j => xor acc (x j)) false) <;> rfl
        · have hne : a ≠ i := fun h => hnd.1 (h ▸ hit)
          simp only [hne, ↓reduceIte]
          exact ih hnd.2 _ hit
  exact hflip (List.finRange k) (List.nodup_finRange k) false (List.mem_finRange i)

/-- Every parity function on `k` bits has decision tree size exactly `2^k`. -/
theorem dtSize_parityBool (k : Nat) : dtSize (parityBool k) = 2 ^ k := by
  apply Nat.le_antisymm
  · obtain ⟨T, hT, _, hsz⟩ := SigmaDT.exists_of_fn (parityBool k)
    exact (dtSize_le hT).trans hsz
  · obtain ⟨T, hT, hsz, _⟩ := exists_minimal_dt (parityBool k)
    rw [← hsz]
    exact two_pow_le_size_of_everywhere_sensitive (parityBool k) (fun x i => by
      rw [parityBool_flipBit]; cases parityBool k x <;> decide) T hT

private def liftSubsetDT {m k : Nat} {Out : Type} (g : Fin m → Fin k) :
    SigmaDT m Out → SigmaDT k Out
  | .leaf b => .leaf b
  | .branch j lo hi => .branch (g j) (liftSubsetDT g lo) (liftSubsetDT g hi)

private theorem liftSubsetDT_eval {m k : Nat} {Out : Type} (g : Fin m → Fin k) :
    ∀ (T : SigmaDT m Out) (x : Fin k → Bool),
      (liftSubsetDT g T).eval x = T.eval (fun j => x (g j))
  | .leaf _, _ => rfl
  | .branch j lo hi, x => by
      simp only [liftSubsetDT, SigmaDT.eval]
      by_cases hx : x (g j) = true <;> simp [hx, liftSubsetDT_eval g lo x, liftSubsetDT_eval g hi x]

private theorem liftSubsetDT_size {m k : Nat} {Out : Type} (g : Fin m → Fin k) :
    ∀ T : SigmaDT m Out, (liftSubsetDT g T).size = T.size
  | .leaf _ => rfl
  | .branch _ lo hi => by
      simp [liftSubsetDT, SigmaDT.size, liftSubsetDT_size g lo, liftSubsetDT_size g hi]

private noncomputable def projSubsetDT {m k : Nat} {Out : Type} (S : Finset (Fin k))
    (e : { i : Fin k // i ∈ S } ≃ Fin m) : SigmaDT k Out → SigmaDT m Out
  | .leaf b => .leaf b
  | .branch i lo hi =>
      if hiS : i ∈ S then .branch (e ⟨i, hiS⟩) (projSubsetDT S e lo) (projSubsetDT S e hi)
      else projSubsetDT S e lo

private theorem projSubsetDT_eval {m k : Nat} {Out : Type} (S : Finset (Fin k))
    (e : { i : Fin k // i ∈ S } ≃ Fin m) (y : Fin m → Bool) :
    ∀ T : SigmaDT k Out,
      (projSubsetDT S e T).eval y =
        T.eval (fun i => if hi : i ∈ S then y (e ⟨i, hi⟩) else false)
  | .leaf _ => rfl
  | .branch i lo hi => by
      dsimp only [projSubsetDT]
      split_ifs with hiS
      · simp only [SigmaDT.eval, hiS, ↓reduceDIte]
        cases y (e ⟨i, hiS⟩) <;> simp [projSubsetDT_eval S e y lo, projSubsetDT_eval S e y hi]
      · simp only [SigmaDT.eval, hiS, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        exact projSubsetDT_eval S e y lo

private theorem projSubsetDT_size_le {m k : Nat} {Out : Type} (S : Finset (Fin k))
    (e : { i : Fin k // i ∈ S } ≃ Fin m) :
    ∀ T : SigmaDT k Out, (projSubsetDT S e T).size ≤ T.size
  | .leaf _ => Nat.le_refl 1
  | .branch _ lo hi => by
      dsimp only [projSubsetDT]
      split_ifs
      · exact Nat.add_le_add (projSubsetDT_size_le S e lo) (projSubsetDT_size_le S e hi)
      · exact (projSubsetDT_size_le S e lo).trans (Nat.le_add_right _ _)

/-- Under any restriction `ρ` on `k` bits, `parityBool k ↾ ρ` is `DT`-equivalent to an
everywhere-sensitive function on `aliveCount ρ` bits, so `DT(parityBool k ↾ ρ) = 2^{|Stars(ρ)|}`. -/
theorem dtSize_restrict_parityBool {k : Nat} (ρ : Restriction k) :
    dtSize (fun x => parityBool k (fillRestr ρ x)) = 2 ^ aliveCount ρ := by
  let S := aliveSet ρ
  let e : { i : Fin k // i ∈ S } ≃ Fin (aliveCount ρ) := S.equivFin
  let extract : (Fin k → Bool) → (Fin (aliveCount ρ) → Bool) := fun x j => x (e.symm j).1
  let embed : (Fin (aliveCount ρ) → Bool) → (Fin k → Bool) := fun y i =>
    if hi : i ∈ S then y (e ⟨i, hi⟩) else false
  have hfill : ∀ x : Fin k → Bool,
      fillRestr ρ (embed (extract x)) = fillRestr ρ x := by
    intro x; funext i
    cases hρ : ρ i with
    | none =>
        have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩
        simp [fillRestr, hρ, embed, extract, hi]
    | some b =>
        simp [fillRestr, hρ]
  let g : (Fin (aliveCount ρ) → Bool) → Bool := fun y => parityBool k (fillRestr ρ (embed y))
  have hg_sens : ∀ (y : Fin (aliveCount ρ) → Bool) (j : Fin (aliveCount ρ)),
      g (fun t => if t = j then !y t else y t) ≠ g y := by
    intro y j
    dsimp only [g]
    let i₀ : Fin k := (e.symm j).1
    have hi₀ : i₀ ∈ S := (e.symm j).2
    have hρ₀ : ρ i₀ = none := (Finset.mem_filter.mp hi₀).2
    have harg : fillRestr ρ (embed (fun t => if t = j then !y t else y t)) =
        fun i => if i = i₀ then !(fillRestr ρ (embed y) i) else fillRestr ρ (embed y) i := by
      funext i
      by_cases hii : i = i₀
      · subst hii
        simp [fillRestr, hρ₀, embed, hi₀, i₀]
      · simp only [hii, ↓reduceIte]
        cases hρi : ρ i with
        | none =>
            have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρi⟩
            have hne : e ⟨i, hi⟩ ≠ j := by
              intro heq
              have := congrArg (fun z => (e.symm z).1) heq
              simp only [Equiv.symm_apply_apply] at this
              exact hii this
            simp [fillRestr, hρi, embed, hi, hne]
        | some b => simp [fillRestr, hρi]
    rw [harg, parityBool_flipBit]
    cases parityBool k (fillRestr ρ (embed y)) <;> decide
  have hle : dtSize (fun x => parityBool k (fillRestr ρ x)) ≤ 2 ^ aliveCount ρ := by
    obtain ⟨T, hT, _, hsz⟩ := SigmaDT.exists_of_fn g
    refine (dtSize_le (T := liftSubsetDT (fun j => (e.symm j).1) T) (fun x => ?_)).trans
      (by rw [liftSubsetDT_size]; exact hsz)
    rw [liftSubsetDT_eval, hT (fun j => x (e.symm j).1)]
    dsimp only [g]
    rw [hfill x]
  have hge : 2 ^ aliveCount ρ ≤ dtSize (fun x => parityBool k (fillRestr ρ x)) := by
    obtain ⟨T, hT, hsz, _⟩ := exists_minimal_dt (fun x => parityBool k (fillRestr ρ x))
    have h2 := two_pow_le_size_of_everywhere_sensitive g hg_sens (projSubsetDT S e T) (fun y => by
      rw [projSubsetDT_eval, hT (embed y)])
    exact h2.trans ((projSubsetDT_size_le S e T).trans hsz.le)
  exact Nat.le_antisymm hle hge

/-- Exact product formula `𝔼_{ρ ~ R_p}[c^{aliveCount ρ}] = (c * p + (1 - p))^k`. -/
theorem restrExpect_pow_aliveCount (k : Nat) (p c : ℝ) :
    restrExpect p (fun ρ : Restriction k => c ^ aliveCount ρ) = (c * p + (1 - p)) ^ k := by
  have hfactor : ∀ ρ : Restriction k,
      restrWeight p ρ * c ^ aliveCount ρ =
        ∏ i : Fin k, coordWeight p (ρ i) * (if ρ i = none then c else 1) := by
    intro ρ
    unfold restrWeight aliveCount aliveSet
    have hpow : c ^ (Finset.univ.filter (fun i : Fin k => ρ i = none)).card =
        ∏ i : Fin k, (if ρ i = none then c else 1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => ρ i = none)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => ρ i = none),
          (if ρ i = none then c else 1) =
          c ^ (Finset.univ.filter (fun i : Fin k => ρ i = none)).card := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl; intro i hi
        simp [(Finset.mem_filter.mp hi).2]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ρ i = none),
          (if ρ i = none then c else 1) = 1 := by
        apply Finset.prod_eq_one; intro i hi
        simp [(Finset.mem_filter.mp hi).2]
      rw [h1, h2, mul_one]
    rw [hpow, ← Finset.prod_mul_distrib]
  unfold restrExpect
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (o : Option Bool) =>
    coordWeight p o * (if o = none then c else 1))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
  rw [huniv]
  simp [coordWeight]
  ring

/-- **Exact Parity Tightness Witness for Theorem 2:**
`DT(⊕_k) = 2^k` and `𝔼_{ρ ~ R_p}[DT(⊕_k ↾ ρ)] = (1 + p)^k = DT(⊕_k)^{log₂(1 + p)}`. -/
theorem rossman21_theorem2_parity_tight (k : Nat) {p : ℝ} (hp0 : 0 ≤ p) :
    dtSize (parityBool k) = 2 ^ k ∧
      restrExpect p (fun ρ => (dtSize (fun x => parityBool k (fillRestr ρ x)) : ℝ)) =
        (1 + p) ^ k ∧
      (1 + p) ^ k = (dtSize (parityBool k) : ℝ) ^ Real.logb 2 (1 + p) := by
  have h1 := dtSize_parityBool k
  have h2 : restrExpect p (fun ρ => (dtSize (fun x => parityBool k (fillRestr ρ x)) : ℝ)) =
      (1 + p) ^ k := by
    have hcongr : (fun ρ : Restriction k => (dtSize (fun x => parityBool k (fillRestr ρ x)) : ℝ)) =
        fun ρ => (2 : ℝ) ^ aliveCount ρ := by
      funext ρ
      rw [dtSize_restrict_parityBool ρ]
      push_cast; rfl
    rw [hcongr, restrExpect_pow_aliveCount]
    ring_nf
  have hpow2 : (2 : ℝ) ^ Real.logb 2 (1 + p) = 1 + p :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have h3 : (1 + p) ^ k = (dtSize (parityBool k) : ℝ) ^ Real.logb 2 (1 + p) := by
    rw [h1]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (1 + p) k,
      ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num), hpow2]
  exact ⟨h1, h2, h3⟩

/-! ## Section 2: Clauses, DNFs, CNFs, Decision Lists, `ODL`/`wODL`, and Proposition 12 -/

/-- A conjunctive clause over `n` variables on disjoint variables: `C i = some b` requires `x i = b`,
and `C i = none` leaves `x i` unconstrained. -/
abbrev Clause (n : Nat) := Fin n → Option Bool

/-- Evaluate a conjunctive clause `C` on assignment `x`. -/
def Clause.eval {n : Nat} (C : Clause n) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, ∀ b : Bool, C i = some b → x i = b)

/-- Characterization of `Clause.eval C x = true`. -/
@[simp] theorem Clause.eval_eq_true_iff {n : Nat} (C : Clause n) (x : Fin n → Bool) :
    C.eval x = true ↔ ∀ i : Fin n, ∀ b : Bool, C i = some b → x i = b := by
  unfold Clause.eval
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Characterization of `Clause.eval C x = false`. -/
@[simp] theorem Clause.eval_eq_false_iff {n : Nat} (C : Clause n) (x : Fin n → Bool) :
    C.eval x = false ↔ ¬ (∀ i : Fin n, ∀ b : Bool, C i = some b → x i = b) := by
  unfold Clause.eval
  exact decide_eq_false_iff_not

/-- Variables appearing in a conjunctive clause `C`. -/
def Clause.vars {n : Nat} (C : Clause n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (C i).isSome)

/-- Width `|C|` of a conjunctive clause (number of literals). -/
def Clause.width {n : Nat} (C : Clause n) : Nat :=
  C.vars.card

/-- Empty conjunctive clause `⊤` of width `0`. -/
def Clause.top {n : Nat} : Clause n :=
  fun _ => none

/-- `Clause.top` evaluates to `true` on every input. -/
@[simp] theorem Clause.eval_top {n : Nat} (x : Fin n → Bool) :
    (Clause.top : Clause n).eval x = true := by
  simp [Clause.eval, Clause.top]

/-- `Clause.top` has width `0`. -/
@[simp] theorem Clause.width_top {n : Nat} : (Clause.top : Clause n).width = 0 := by
  simp [Clause.width, Clause.vars, Clause.top]

/-- Whether clause `C` is consistent with restriction `ρ` (never asserts `x_i = b` when `ρ i = !b`). -/
def Clause.consistent {n : Nat} (C : Clause n) (ρ : Restriction n) : Prop :=
  ∀ i : Fin n, ∀ a b : Bool, ρ i = some a → C i = some b → a = b

instance {n : Nat} (C : Clause n) (ρ : Restriction n) : Decidable (C.consistent ρ) := by
  unfold Clause.consistent
  infer_instance

/-- Restriction of a consistent clause `C` to the free coordinates `Stars(ρ)`. -/
def Clause.restrict {n : Nat} (C : Clause n) (ρ : Restriction n) : Clause n :=
  fun i => match ρ i with | some _ => none | none => C i

/-- Restriction never increases clause width. -/
theorem Clause.width_restrict_le {n : Nat} (C : Clause n) (ρ : Restriction n) :
    (C.restrict ρ).width ≤ C.width := by
  apply Finset.card_le_card
  intro i hi
  rw [Clause.vars, Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  cases hρ : ρ i with
  | some _ => simp [Clause.restrict, hρ] at hi
  | none => simpa [Clause.restrict, hρ] using hi.2

/-- For any consistent clause `C`, `(C.restrict ρ).eval y = C.eval (fillRestr ρ y)`. -/
theorem Clause.eval_restrict_of_consistent {n : Nat} {C : Clause n} {ρ : Restriction n}
    (hcons : C.consistent ρ) (y : Fin n → Bool) :
    (C.restrict ρ).eval y = C.eval (fillRestr ρ y) := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · intro h i b hCi
    cases hρ : ρ i with
    | none =>
        have h' : C.restrict ρ i = some b := by simp [Clause.restrict, hρ, hCi]
        simpa [fillRestr, hρ] using h i b h'
    | some a =>
        simp [fillRestr, hρ, hcons i a b hρ hCi]
  · intro h i b hCi
    cases hρ : ρ i with
    | none =>
        have hCi' : C i = some b := by simpa [Clause.restrict, hρ] using hCi
        simpa [fillRestr, hρ] using h i b hCi'
    | some a =>
        simp [Clause.restrict, hρ] at hCi

/-- If `C` is not consistent with `ρ`, then `C.eval (fillRestr ρ y) = false` everywhere. -/
theorem Clause.eval_fillRestr_false_of_not_consistent {n : Nat} {C : Clause n} {ρ : Restriction n}
    (hnc : ¬ C.consistent ρ) (y : Fin n → Bool) :
    C.eval (fillRestr ρ y) = false := by
  unfold Clause.consistent at hnc
  push Not at hnc
  obtain ⟨i, a, b, hρ, hC, hab⟩ := hnc
  rw [Clause.eval_eq_false_iff]
  intro h
  have := h i b hC
  simp [fillRestr, hρ] at this
  exact hab this

/-- A clause `C` is fixed identically to `1` by restriction `ρ` iff `ρ` satisfies every literal of `C`. -/
def Clause.fixedTrue {n : Nat} (C : Clause n) (ρ : Restriction n) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, C i = some b → ρ i = some b

instance {n : Nat} (C : Clause n) (ρ : Restriction n) : Decidable (C.fixedTrue ρ) := by
  unfold Clause.fixedTrue
  infer_instance

/-- If `C.fixedTrue ρ`, then `C.eval (fillRestr ρ y) = true` for all `y`. -/
theorem Clause.eval_fillRestr_of_fixedTrue {n : Nat} {C : Clause n} {ρ : Restriction n}
    (hfix : C.fixedTrue ρ) (y : Fin n → Bool) : C.eval (fillRestr ρ y) = true := by
  rw [Clause.eval_eq_true_iff]
  intro i b hCi
  simp [fillRestr, hfix i b hCi]

/-- If `C.eval (fillRestr ρ y) = true` for ALL `y`, then `C.fixedTrue ρ`. -/
theorem Clause.fixedTrue_of_forall_eval {n : Nat} {C : Clause n} {ρ : Restriction n}
    (hall : ∀ y : Fin n → Bool, C.eval (fillRestr ρ y) = true) : C.fixedTrue ρ := by
  intro i b hCi
  have h1 := (Clause.eval_eq_true_iff _ _).mp (hall (fun j => if j = i then !b else false))
  have h1i := h1 i b hCi
  cases hρ : ρ i with
  | none =>
      simp [fillRestr, hρ] at h1i
  | some a =>
      simp [fillRestr, hρ] at h1i
      simp [h1i]

/-- Probability under `R_p` that clause `C` becomes identically `1`: `((1 - p) / 2)^{|C|}`. -/
theorem restrProb_clause_fixedTrue {n : Nat} (C : Clause n) (p : ℝ) :
    restrProb p (fun ρ => C.fixedTrue ρ) = ((1 - p) / 2) ^ C.width := by
  classical
  have hterm : ∀ ρ : Restriction n,
      (if C.fixedTrue ρ then restrWeight p ρ else 0) =
        ∏ i : Fin n,
          (if ∀ b, C i = some b → ρ i = some b then coordWeight p (ρ i) else 0) := by
    intro ρ
    by_cases hf : C.fixedTrue ρ
    · have hite : (if C.fixedTrue ρ then restrWeight p ρ else 0) = restrWeight p ρ := by
        split_ifs
        rfl
      rw [hite]
      unfold restrWeight
      apply Finset.prod_congr rfl; intro i _
      split_ifs with hci
      · rfl
      · exact absurd (hf i) hci
    · have hite : (if C.fixedTrue ρ then restrWeight p ρ else 0) = 0 := by
        split_ifs
        rfl
      rw [hite]
      unfold Clause.fixedTrue at hf
      push Not at hf
      obtain ⟨i, b, hC, hρ⟩ := hf
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      split_ifs with hci
      · exact absurd (hci b hC) hρ
      · rfl
  unfold restrProb
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) =>
    if ∀ b, C i = some b → o = some b then coordWeight p o else 0)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => (C i).isSome)]
  have h1 : ∏ i ∈ C.vars, ∑ o : Option Bool,
      (if ∀ b, C i = some b → o = some b then coordWeight p o else 0) =
      ((1 - p) / 2) ^ C.width := by
    rw [Clause.width, ← Finset.prod_const]
    apply Finset.prod_congr rfl; intro i hi
    have hsome : (C i).isSome = true := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
    rw [huniv]
    cases b <;> simp [hb, coordWeight]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬(C i).isSome),
      ∑ o : Option Bool,
        (if ∀ b, C i = some b → o = some b then coordWeight p o else 0) = 1 := by
    apply Finset.prod_eq_one; intro i hi
    have hnone : C i = none := by
      have := (Finset.mem_filter.mp hi).2
      cases hC : C i <;> simp [hC] at this ⊢
    have hsum : ∀ o : Option Bool, (∀ b, C i = some b → o = some b) := by
      intro o b hb; rw [hnone] at hb; cases hb
    have hif : (∑ o : Option Bool,
        if ∀ b, C i = some b → o = some b then coordWeight p o else 0) =
        ∑ o : Option Bool, coordWeight p o :=
      Finset.sum_congr rfl fun o _ => by
        split_ifs with hcond
        · rfl
        · exact absurd (hsum o) hcond
    rw [hif, sum_coordWeight p]
  change (∏ i ∈ C.vars, _) * (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬(C i).isSome), _) = _
  rw [h1, h2, mul_one]

/-- DNF formula over `n` variables as a list of conjunctive clauses. -/
abbrev R21DNF (n : Nat) := List (Clause n)

/-- Evaluate an `R21DNF` on `x`. -/
def R21DNF.eval {n : Nat} (F : R21DNF n) (x : Fin n → Bool) : Bool :=
  F.any (fun C => C.eval x)

/-- Width of an `R21DNF` (maximum width of its clauses, `0` if empty). -/
def R21DNF.width {n : Nat} (F : R21DNF n) : Nat :=
  F.foldr (fun C m => max C.width m) 0

/-- Every clause of `F` has width `≤ F.width`. -/
theorem R21DNF.clause_width_le {n : Nat} {F : R21DNF n} {C : Clause n} (hC : C ∈ F) :
    C.width ≤ F.width := by
  induction F with
  | nil => cases hC
  | cons C₀ Fs ih =>
      simp only [R21DNF.width, List.foldr_cons]
      rcases List.mem_cons.mp hC with rfl | hm
      · exact le_max_left _ _
      · exact (ih hm).trans (le_max_right _ _)

/-- If every clause in `F` has width `≤ w`, then `F.width ≤ w`. -/
theorem R21DNF.width_le_of_forall {n w : Nat} {F : R21DNF n}
    (h : ∀ C ∈ F, C.width ≤ w) : F.width ≤ w := by
  induction F with
  | nil => simp [R21DNF.width]
  | cons C Cs ih =>
      simp only [R21DNF.width, List.foldr_cons]
      exact max_le (h C List.mem_cons_self) (ih fun C' h' => h C' (List.mem_cons_of_mem _ h'))

/-- Restrict an `R21DNF` by dropping inconsistent clauses and restricting consistent ones. -/
def R21DNF.restrict {n : Nat} (F : R21DNF n) (ρ : Restriction n) : R21DNF n :=
  (F.filter (fun C => decide (C.consistent ρ))).map (fun C => C.restrict ρ)

/-- `R21DNF.restrict` evaluates identically to `F` on `fillRestr ρ y`. -/
theorem R21DNF.eval_restrict {n : Nat} (F : R21DNF n) (ρ : Restriction n) (y : Fin n → Bool) :
    (F.restrict ρ).eval y = F.eval (fillRestr ρ y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [R21DNF.eval, R21DNF.restrict, List.any_eq_true, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨C, ⟨hC, hcons⟩, rfl⟩, hsat⟩
    rw [C.eval_restrict_of_consistent hcons] at hsat
    exact ⟨C, hC, hsat⟩
  · rintro ⟨C, hC, hsat⟩
    have hcons : C.consistent ρ := by
      by_contra hnc
      have hf := C.eval_fillRestr_false_of_not_consistent hnc y
      rw [hsat] at hf; cases hf
    exact ⟨C.restrict ρ, ⟨C, ⟨hC, hcons⟩, rfl⟩,
      by rw [C.eval_restrict_of_consistent hcons]; exact hsat⟩

/-- Restricting an `R21DNF` does not increase its width. -/
theorem R21DNF.width_restrict_le {n : Nat} (F : R21DNF n) (ρ : Restriction n) :
    (F.restrict ρ).width ≤ F.width := by
  apply R21DNF.width_le_of_forall
  intro C' hC'
  simp only [R21DNF.restrict, List.mem_map, List.mem_filter, decide_eq_true_eq] at hC'
  obtain ⟨C, ⟨hC, _⟩, rfl⟩ := hC'
  exact (C.width_restrict_le ρ).trans (F.clause_width_le hC)

/-- Disjunctive clause for CNF formulas (`D i = some b` gives literal `x_i = b`). -/
abbrev DisjClause (n : Nat) := Fin n → Option Bool

/-- Evaluate a disjunctive clause `D` on `x`: `true` iff `∃ i b, D i = some b ∧ x i = b`. -/
def DisjClause.eval {n : Nat} (D : DisjClause n) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, ∃ b : Bool, D i = some b ∧ x i = b)

/-- Characterization of `DisjClause.eval D x = true`. -/
@[simp] theorem DisjClause.eval_eq_true_iff {n : Nat} (D : DisjClause n) (x : Fin n → Bool) :
    D.eval x = true ↔ ∃ i : Fin n, ∃ b : Bool, D i = some b ∧ x i = b := by
  unfold DisjClause.eval
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Negating polarity of every literal in a clause gives the De Morgan dual. -/
def Clause.flipPol {n : Nat} (C : Clause n) : Clause n :=
  fun i => (C i).map (!·)

/-- `DisjClause.eval` is the exact negation of `Clause.eval` on `D.flipPol`. -/
theorem DisjClause.eval_eq_not_flipPol {n : Nat} (D : DisjClause n) (x : Fin n → Bool) :
    D.eval x = !(Clause.eval (Clause.flipPol D) x) := by
  rw [Bool.eq_iff_iff, DisjClause.eval_eq_true_iff, Bool.not_eq_true', Clause.eval_eq_false_iff]
  constructor
  · rintro ⟨i, b, hD, hxb⟩ hall
    have := hall i (!b) (by simp [Clause.flipPol, hD])
    simp [hxb] at this
  · intro hnot
    push Not at hnot
    obtain ⟨i, b, hD, hne⟩ := hnot
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hD
    exact ⟨i, a, ha, by cases a <;> cases hx : x i <;> simp_all⟩

/-- Variables appearing in a disjunctive clause `D`. -/
def DisjClause.vars {n : Nat} (D : DisjClause n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (D i).isSome)

/-- Width of a disjunctive clause. -/
def DisjClause.width {n : Nat} (D : DisjClause n) : Nat :=
  D.vars.card

/-- CNF formula over `n` variables as a list of disjunctive clauses. -/
abbrev R21CNF (n : Nat) := List (DisjClause n)

/-- Evaluate an `R21CNF` on `x`. -/
def R21CNF.eval {n : Nat} (G : R21CNF n) (x : Fin n → Bool) : Bool :=
  G.all (fun D => D.eval x)

/-- Width of an `R21CNF`. -/
def R21CNF.width {n : Nat} (G : R21CNF n) : Nat :=
  G.foldr (fun D m => max D.width m) 0

/-- Every clause of `G` has width `≤ G.width`. -/
theorem R21CNF.clause_width_le {n : Nat} {G : R21CNF n} {D : DisjClause n} (hD : D ∈ G) :
    D.width ≤ G.width := by
  induction G with
  | nil => cases hD
  | cons D₀ Ds ih =>
      simp only [R21CNF.width, List.foldr_cons]
      rcases List.mem_cons.mp hD with rfl | hm
      · exact le_max_left _ _
      · exact (ih hm).trans (le_max_right _ _)

/-- If every disjunctive clause in `G` has width `≤ w`, then `G.width ≤ w`. -/
theorem R21CNF.width_le_of_forall {n w : Nat} {G : R21CNF n}
    (h : ∀ D ∈ G, D.width ≤ w) : G.width ≤ w := by
  induction G with
  | nil => simp [R21CNF.width]
  | cons D Ds ih =>
      simp only [R21CNF.width, List.foldr_cons]
      exact max_le (h D List.mem_cons_self) (ih fun D' h' => h D' (List.mem_cons_of_mem _ h'))

private theorem map_flipPol_flipPol {n : Nat} (F : List (Clause n)) :
    (F.map Clause.flipPol).map Clause.flipPol = F := by
  induction F with
  | nil => rfl
  | cons C Cs ih =>
      simp only [List.map_cons, ih]
      congr 1; funext i; cases hCi : C i <;> simp [Clause.flipPol, hCi]

/-- De Morgan duality between `R21CNF` and `R21DNF`. -/
theorem R21CNF.eval_eq_not_dnf {n : Nat} (G : R21CNF n) (x : Fin n → Bool) :
    G.eval x = !(R21DNF.eval (G.map Clause.flipPol) x) := by
  induction G with
  | nil => rfl
  | cons D Ds ih =>
      dsimp only [R21CNF.eval, R21DNF.eval] at ih ⊢
      rw [List.all_cons, DisjClause.eval_eq_not_flipPol, ih, List.map_cons, List.any_cons]
      cases (Clause.flipPol D).eval x <;>
        cases (List.map Clause.flipPol Ds).any (fun C => C.eval x) <;> rfl

/-- Whether a disjunctive clause `D` is forced identically `true` by restriction `ρ`. -/
def DisjClause.satBy {n : Nat} (D : DisjClause n) (ρ : Restriction n) : Prop :=
  ∃ i : Fin n, ∃ b : Bool, D i = some b ∧ ρ i = some b

instance {n : Nat} (D : DisjClause n) (ρ : Restriction n) : Decidable (D.satBy ρ) := by
  unfold DisjClause.satBy
  infer_instance

/-- Restrict a disjunctive clause by removing coordinates fixed by `ρ`. -/
def DisjClause.restrict {n : Nat} (D : DisjClause n) (ρ : Restriction n) : DisjClause n :=
  fun i => match ρ i with | some _ => none | none => D i

/-- Restrict an `R21CNF` by dropping already-satisfied clauses and restricting the remaining ones. -/
def R21CNF.restrict {n : Nat} (G : R21CNF n) (ρ : Restriction n) : R21CNF n :=
  (G.filter (fun D => !decide (D.satBy ρ))).map (fun D => D.restrict ρ)

/-- `R21CNF.restrict` evaluates identically to `G` on `fillRestr ρ y`. -/
theorem R21CNF.eval_restrict {n : Nat} (G : R21CNF n) (ρ : Restriction n) (y : Fin n → Bool) :
    (G.restrict ρ).eval y = G.eval (fillRestr ρ y) := by
  rw [Bool.eq_iff_iff]
  simp only [R21CNF.eval, R21CNF.restrict, List.all_eq_true, List.mem_map, List.mem_filter,
    Bool.not_eq_true', decide_eq_false_iff_not, DisjClause.eval_eq_true_iff]
  constructor
  · intro h D hD
    by_cases hsat : D.satBy ρ
    · obtain ⟨i, b, hDi, hρi⟩ := hsat
      exact ⟨i, b, hDi, by simp [fillRestr, hρi]⟩
    · obtain ⟨i, b, hDi, hyi⟩ := h (D.restrict ρ) ⟨D, ⟨hD, hsat⟩, rfl⟩
      cases hρ : ρ i with
      | none =>
          have hDi' : D i = some b := by simpa [DisjClause.restrict, hρ] using hDi
          exact ⟨i, b, hDi', by simp [fillRestr, hρ, hyi]⟩
      | some _ => simp [DisjClause.restrict, hρ] at hDi
  · intro h D' hD'
    obtain ⟨D, ⟨hD, hnsat⟩, rfl⟩ := hD'
    obtain ⟨i, b, hDi, hxi⟩ := h D hD
    cases hρ : ρ i with
    | none =>
        exact ⟨i, b, by simp [DisjClause.restrict, hρ, hDi], by simpa [fillRestr, hρ] using hxi⟩
    | some a =>
        have ha : a = b := by simpa [fillRestr, hρ] using hxi
        subst ha
        exact absurd ⟨i, a, hDi, hρ⟩ hnsat

/-- Every Boolean function has a DNF representation (using Shannon minterms). -/
theorem exists_r21dnf_eval {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ F : R21DNF n, (∀ x, F.eval x = f x) ∧ F.width ≤ n := by
  let minterm (x : Fin n → Bool) : Clause n := fun i => some (x i)
  let F : R21DNF n := (Finset.univ.filter (fun x : Fin n → Bool => f x = true)).toList.map minterm
  refine ⟨F, fun x => ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [R21DNF.eval, F, List.any_eq_true, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hsat⟩
      have heq : x = y := funext fun i => by
        simp only [Clause.eval, decide_eq_true_eq] at hsat
        exact hsat i (y i) rfl
      subst heq; exact hy
    · intro hx
      refine ⟨minterm x, ⟨x, hx, rfl⟩, ?_⟩
      simp [Clause.eval, minterm]
  · exact R21DNF.width_le_of_forall fun C _ => (Finset.card_filter_le _ _).trans (by simp)

/-- Minimum DNF size `DNF(f)` (`0` for constant `false`, `1` for constant `true`). -/
noncomputable def dnfSize {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  @Nat.find (fun s => ∃ F : R21DNF n, (∀ x, F.eval x = f x) ∧ F.length ≤ s)
    (Classical.decPred _)
    (let ⟨F, hF, _⟩ := exists_r21dnf_eval f; ⟨F.length, F, hF, Nat.le_refl _⟩)

/-- Minimum DNF width `DNF_width(f)`. -/
noncomputable def dnfWidth {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  @Nat.find (fun w => ∃ F : R21DNF n, (∀ x, F.eval x = f x) ∧ F.width ≤ w)
    (Classical.decPred _)
    (let ⟨F, hF, hw⟩ := exists_r21dnf_eval f; ⟨n, F, hF, hw⟩)

/-- Minimum CNF size `CNF(f)` (`= DNF(¬f)`). -/
noncomputable def cnfSize {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  @Nat.find (fun s => ∃ G : R21CNF n, (∀ x, G.eval x = f x) ∧ G.length ≤ s)
    (Classical.decPred _)
    (let ⟨F, hF, _⟩ := exists_r21dnf_eval (fun x => !f x)
     ⟨F.length, F.map Clause.flipPol, fun x => by
       rw [R21CNF.eval_eq_not_dnf, map_flipPol_flipPol, hF x, Bool.not_not], by simp⟩)

/-- Minimum CNF width `CNF_width(f)`. -/
noncomputable def cnfWidth {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  @Nat.find (fun w => ∃ G : R21CNF n, (∀ x, G.eval x = f x) ∧ G.width ≤ w)
    (Classical.decPred _)
    (let ⟨F, hF, hw⟩ := exists_r21dnf_eval (fun x => !f x)
     ⟨n, F.map Clause.flipPol, fun x => by
       rw [R21CNF.eval_eq_not_dnf, map_flipPol_flipPol, hF x, Bool.not_not],
       R21CNF.width_le_of_forall fun _ _ => (Finset.card_filter_le _ _).trans (by simp)⟩)

/-- `dnfSize f ≤ F.length` for every `F` computing `f`. -/
theorem dnfSize_le {n : Nat} {f : (Fin n → Bool) → Bool} {F : R21DNF n}
    (h : ∀ x, F.eval x = f x) : dnfSize f ≤ F.length :=
  @Nat.find_min' (fun s => ∃ F' : R21DNF n, (∀ x, F'.eval x = f x) ∧ F'.length ≤ s)
    (Classical.decPred _) _ _ ⟨F, h, Nat.le_refl _⟩

/-- `dnfWidth f ≤ F.width` for every `F` computing `f`. -/
theorem dnfWidth_le {n : Nat} {f : (Fin n → Bool) → Bool} {F : R21DNF n}
    (h : ∀ x, F.eval x = f x) : dnfWidth f ≤ F.width :=
  @Nat.find_min' (fun w => ∃ F' : R21DNF n, (∀ x, F'.eval x = f x) ∧ F'.width ≤ w)
    (Classical.decPred _) _ _ ⟨F, h, Nat.le_refl _⟩

/-- `cnfSize f ≤ G.length` for every `G` computing `f`. -/
theorem cnfSize_le {n : Nat} {f : (Fin n → Bool) → Bool} {G : R21CNF n}
    (h : ∀ x, G.eval x = f x) : cnfSize f ≤ G.length :=
  @Nat.find_min' (fun s => ∃ G' : R21CNF n, (∀ x, G'.eval x = f x) ∧ G'.length ≤ s)
    (Classical.decPred _) _ G.length ⟨G, h, Nat.le_refl _⟩

/-- `cnfWidth f ≤ G.width` for every `G` computing `f`. -/
theorem cnfWidth_le {n : Nat} {f : (Fin n → Bool) → Bool} {G : R21CNF n}
    (h : ∀ x, G.eval x = f x) : cnfWidth f ≤ G.width :=
  @Nat.find_min' (fun w => ∃ G' : R21CNF n, (∀ x, G'.eval x = f x) ∧ G'.width ≤ w)
    (Classical.decPred _) _ G.width ⟨G, h, Nat.le_refl _⟩

/-- Existence of a minimal-size `R21DNF` computing `f`. -/
theorem exists_minimal_dnf {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ F : R21DNF n, (∀ x, F.eval x = f x) ∧ F.length = dnfSize f := by
  obtain ⟨F, hF, hlen⟩ := @Nat.find_spec
    (fun s => ∃ F' : R21DNF n, (∀ x, F'.eval x = f x) ∧ F'.length ≤ s)
    (Classical.decPred _)
    (let ⟨F, hF, _⟩ := exists_r21dnf_eval f; ⟨F.length, F, hF, Nat.le_refl _⟩)
  exact ⟨F, hF, Nat.le_antisymm hlen (dnfSize_le hF)⟩

/-- Existence of a minimal-width `R21DNF` computing `f`. -/
theorem exists_minimal_width_dnf {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ F : R21DNF n, (∀ x, F.eval x = f x) ∧ F.width = dnfWidth f := by
  obtain ⟨F, hF, hw⟩ := @Nat.find_spec
    (fun w => ∃ F' : R21DNF n, (∀ x, F'.eval x = f x) ∧ F'.width ≤ w)
    (Classical.decPred _)
    (let ⟨F, hF, hw⟩ := exists_r21dnf_eval f; ⟨n, F, hF, hw⟩)
  exact ⟨F, hF, Nat.le_antisymm hw (dnfWidth_le hF)⟩

/-- Exact equality `cnfSize f = dnfSize (fun x => !f x)`. -/
theorem cnfSize_eq_dnfSize_not {n : Nat} (f : (Fin n → Bool) → Bool) :
    cnfSize f = dnfSize (fun x => !f x) := by
  apply Nat.le_antisymm
  · obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf (fun x => !f x)
    refine (cnfSize_le (G := F.map Clause.flipPol) fun x => ?_).trans (by simp [hlen])
    rw [R21CNF.eval_eq_not_dnf, map_flipPol_flipPol, hF x, Bool.not_not]
  · obtain ⟨G, hG, hlen⟩ := @Nat.find_spec
      (fun s => ∃ G' : R21CNF n, (∀ x, G'.eval x = f x) ∧ G'.length ≤ s)
      (Classical.decPred _)
      (let ⟨F, hF, _⟩ := exists_r21dnf_eval (fun x => !f x)
       ⟨F.length, F.map Clause.flipPol, fun x => by
         rw [R21CNF.eval_eq_not_dnf, map_flipPol_flipPol, hF x, Bool.not_not], by simp⟩)
    exact (dnfSize_le (F := G.map Clause.flipPol) (fun x => by
      have h := R21CNF.eval_eq_not_dnf G x
      rw [hG x] at h
      have := congrArg Bool.not h
      simpa using this.symm)).trans ((List.length_map Clause.flipPol).trans_le hlen)

private theorem map_flipPol_width {n : Nat} (L : List (Clause n)) :
    R21CNF.width (L.map Clause.flipPol) = R21DNF.width L := by
  have hflip_w : ∀ C : Clause n, DisjClause.width (Clause.flipPol C) = Clause.width C := by
    intro C; unfold DisjClause.width DisjClause.vars Clause.width Clause.vars Clause.flipPol
    congr 1; ext i; cases C i <;> simp
  induction L with
  | nil => rfl
  | cons C Cs ih =>
      simp only [R21CNF.width, R21DNF.width, List.map_cons, List.foldr_cons]
      change max (DisjClause.width (Clause.flipPol C)) (R21CNF.width (Cs.map Clause.flipPol)) =
        max (Clause.width C) (R21DNF.width Cs)
      rw [hflip_w C, ih]

private theorem map_flipPol_cnf_to_dnf_width {n : Nat} (G : List (DisjClause n)) :
    R21DNF.width (G.map Clause.flipPol) = R21CNF.width G := by
  have hflip_w : ∀ D : DisjClause n, Clause.width (Clause.flipPol D) = DisjClause.width D := by
    intro D; unfold DisjClause.width DisjClause.vars Clause.width Clause.vars Clause.flipPol
    congr 1; ext i; cases D i <;> simp
  induction G with
  | nil => rfl
  | cons D Ds ih =>
      simp only [R21DNF.width, R21CNF.width, List.map_cons, List.foldr_cons]
      change max (Clause.width (Clause.flipPol D)) (R21DNF.width (Ds.map Clause.flipPol)) =
        max (DisjClause.width D) (R21CNF.width Ds)
      rw [hflip_w D, ih]

/-- Exact equality `cnfWidth f = dnfWidth (fun x => !f x)`. -/
theorem cnfWidth_eq_dnfWidth_not {n : Nat} (f : (Fin n → Bool) → Bool) :
    cnfWidth f = dnfWidth (fun x => !f x) := by
  apply Nat.le_antisymm
  · obtain ⟨F, hF, hw⟩ := exists_minimal_width_dnf (fun x => !f x)
    refine (cnfWidth_le (G := F.map Clause.flipPol) fun x => ?_).trans (by rw [map_flipPol_width, hw])
    rw [R21CNF.eval_eq_not_dnf, map_flipPol_flipPol, hF x, Bool.not_not]
  · obtain ⟨G, hG, hw⟩ := @Nat.find_spec
      (fun w => ∃ G' : R21CNF n, (∀ x, G'.eval x = f x) ∧ G'.width ≤ w)
      (Classical.decPred _)
      (let ⟨F, hF, hw⟩ := exists_r21dnf_eval (fun x => !f x)
       ⟨n, F.map Clause.flipPol, fun x => by
         rw [R21CNF.eval_eq_not_dnf, map_flipPol_flipPol, hF x, Bool.not_not],
         by rw [map_flipPol_width]; exact hw⟩)
    refine (dnfWidth_le (F := G.map Clause.flipPol) (fun x => ?_)).trans ?_
    · have h := R21CNF.eval_eq_not_dnf G x
      rw [hG x] at h
      have := congrArg Bool.not h
      simpa using this.symm
    · rw [map_flipPol_cnf_to_dnf_width G]
      exact hw

/-- Existence of a minimal-width `R21CNF` computing `f`. -/
theorem exists_minimal_width_cnf {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ G : R21CNF n, (∀ x, G.eval x = f x) ∧ G.width = cnfWidth f := by
  obtain ⟨F, hF, hw⟩ := exists_minimal_width_dnf (fun x => !f x)
  refine ⟨F.map Clause.flipPol, fun x => ?_, ?_⟩
  · rw [R21CNF.eval_eq_not_dnf, map_flipPol_flipPol, hF x, Bool.not_not]
  · rw [map_flipPol_width, hw, cnfWidth_eq_dnfWidth_not]

/-- A single decision-list entry `(clause, out)` (`(C_ℓ, b_ℓ)`). -/
structure DLClause (n : Nat) (Out : Type) where
  -- Conjunctive clause guarding this rule.
  clause : Clause n
  -- Output value returned when this is the first satisfied clause.
  out : Out
  deriving DecidableEq, Repr

/-- A decision list over `n` Boolean inputs with outputs in `Out` whose `entries` satisfy the
`tautology` invariant (every input satisfies at least one clause, Definition 9 of Rossman 2021). -/
structure DecisionList (n : Nat) (Out : Type) where
  -- Ordered list of `(clause, output)` rules.
  entries : List (DLClause n Out)
  -- Tautology invariant: every input satisfies at least one clause.
  tautology : ∀ x : Fin n → Bool, ∃ e ∈ entries, e.clause.eval x = true

/-- Number of clauses (size) of a decision list. -/
def DecisionList.size {n : Nat} {Out : Type} (L : DecisionList n Out) : Nat :=
  L.entries.length

/-- Every decision list has size at least `1`. -/
theorem DecisionList.one_le_size {n : Nat} {Out : Type} (L : DecisionList n Out) : 1 ≤ L.size := by
  obtain ⟨e, he, _⟩ := L.tautology (fun _ => false)
  cases h : L.entries with
  | nil => rw [h] at he; cases he
  | cons _ _ => simp [DecisionList.size, h]

/-- Width of a decision list (maximum clause width). -/
def DecisionList.width {n : Nat} {Out : Type} (L : DecisionList n Out) : Nat :=
  L.entries.foldr (fun e m => max e.clause.width m) 0

/-- Every entry's clause has width `≤ L.width`. -/
theorem DecisionList.clause_width_le {n : Nat} {Out : Type} (L : DecisionList n Out)
    {e : DLClause n Out} (he : e ∈ L.entries) : e.clause.width ≤ L.width := by
  have hall : ∀ es : List (DLClause n Out), e ∈ es →
      e.clause.width ≤ es.foldr (fun r m => max r.clause.width m) 0 := by
    intro es hes
    induction es with
    | nil => cases hes
    | cons r rs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hes with rfl | hm
        · exact le_max_left _ _
        · exact (ih hm).trans (le_max_right _ _)
  exact hall L.entries he

private def evalEntriesAux {n : Nat} {Out : Type} (x : Fin n → Bool) :
    (es : List (DLClause n Out)) → (∃ e ∈ es, e.clause.eval x = true) → Out
  | [], h => False.elim (by rcases h with ⟨_, ⟨⟩, _⟩)
  | e :: es, h =>
      if he : e.clause.eval x = true then e.out
      else evalEntriesAux x es (by
        rcases h with ⟨e', he', hsat⟩
        rcases List.mem_cons.mp he' with rfl | hmem
        · exact absurd hsat he
        · exact ⟨e', hmem, hsat⟩)

/-- Evaluate a decision list on input `x` by returning the output of the first satisfied clause. -/
def DecisionList.eval {n : Nat} {Out : Type} (L : DecisionList n Out) (x : Fin n → Bool) : Out :=
  evalEntriesAux x L.entries (L.tautology x)

private def firstSatIdxAux {n : Nat} {Out : Type} (x : Fin n → Bool) :
    (es : List (DLClause n Out)) → (∃ e ∈ es, e.clause.eval x = true) → Nat
  | [], h => False.elim (by rcases h with ⟨_, ⟨⟩, _⟩)
  | e :: es, h =>
      if he : e.clause.eval x = true then 0
      else firstSatIdxAux x es (by
        rcases h with ⟨e', he', hsat⟩
        rcases List.mem_cons.mp he' with rfl | hmem
        · exact absurd hsat he
        · exact ⟨e', hmem, hsat⟩) + 1

private theorem firstSatIdxAux_spec {n : Nat} {Out : Type} (x : Fin n → Bool) :
    ∀ (es : List (DLClause n Out)) (h : ∃ e ∈ es, e.clause.eval x = true),
      ∃ hlt : firstSatIdxAux x es h < es.length,
        (es[firstSatIdxAux x es h]'hlt).clause.eval x = true ∧
        (es[firstSatIdxAux x es h]'hlt).out = evalEntriesAux x es h ∧
        ∀ j : Nat, ∀ hj : j < firstSatIdxAux x es h,
          (es[j]'(Nat.lt_trans hj hlt)).clause.eval x = false
  | [], h => False.elim (by rcases h with ⟨_, ⟨⟩, _⟩)
  | e :: es, h => by
      dsimp only [firstSatIdxAux, evalEntriesAux]
      split_ifs with he
      · refine ⟨Nat.zero_lt_succ _, he, rfl, fun j hj => by omega⟩
      · obtain ⟨hlt, hsat, hout, hprev⟩ := firstSatIdxAux_spec x es _
        refine ⟨Nat.succ_lt_succ hlt, hsat, hout, fun j hj => ?_⟩
        cases j with
        | zero => exact Bool.eq_false_iff.mpr he
        | succ j' => exact hprev j' (Nat.lt_of_succ_lt_succ hj)

/-- The unique first clause index `ℓ : Fin L.size` satisfied by `x`. -/
def DecisionList.firstSatIdx {n : Nat} {Out : Type} (L : DecisionList n Out)
    (x : Fin n → Bool) : Fin L.size :=
  ⟨firstSatIdxAux x L.entries (L.tautology x),
    (firstSatIdxAux_spec x L.entries (L.tautology x)).1⟩

/-- Specification of `firstSatIdx`: clause `ℓ` is true, earlier clauses are false, and `L.eval x`
equals `L.entries[ℓ].out`. -/
theorem DecisionList.firstSatIdx_spec {n : Nat} {Out : Type} (L : DecisionList n Out)
    (x : Fin n → Bool) :
    let ℓ := L.firstSatIdx x
    (L.entries[ℓ]).clause.eval x = true ∧
      (L.entries[ℓ]).out = L.eval x ∧
      ∀ j : Fin L.size, j < ℓ → (L.entries[j]).clause.eval x = false := by
  have h := firstSatIdxAux_spec x L.entries (L.tautology x)
  exact ⟨h.2.1, h.2.2.1, fun j hj => h.2.2.2 j.val hj⟩

/-- Uniqueness characterization of `firstSatIdx`. -/
theorem DecisionList.firstSatIdx_eq_iff {n : Nat} {Out : Type} (L : DecisionList n Out)
    (x : Fin n → Bool) (ℓ : Fin L.size) :
    L.firstSatIdx x = ℓ ↔
      (L.entries[ℓ]).clause.eval x = true ∧
        ∀ j : Fin L.size, j < ℓ → (L.entries[j]).clause.eval x = false := by
  constructor
  · intro h
    subst h
    exact ⟨(L.firstSatIdx_spec x).1, (L.firstSatIdx_spec x).2.2⟩
  · rintro ⟨hsat, hprev⟩
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfalse := hprev (L.firstSatIdx x) hlt
      have htrue := (L.firstSatIdx_spec x).1
      rw [hfalse] at htrue; cases htrue
    · have hfalse := (L.firstSatIdx_spec x).2.2 ℓ hgt
      rw [hfalse] at hsat; cases hsat

/-- Orthogonal decision list (Definition 13): every input satisfies a unique clause. -/
def DecisionList.IsOrthogonal {n : Nat} {Out : Type} (L : DecisionList n Out) : Prop :=
  ∀ x : Fin n → Bool, ∀ i j : Fin L.size,
    (L.entries[i]).clause.eval x = true → (L.entries[j]).clause.eval x = true → i = j

/-- Weakly orthogonal decision list (Definition 13): every input satisfies at most one clause
among `0, ..., m - 2`. -/
def DecisionList.IsWeaklyOrthogonal {n : Nat} {Out : Type} (L : DecisionList n Out) : Prop :=
  ∀ x : Fin n → Bool, ∀ i j : Fin L.size,
    i.val + 1 < L.size → j.val + 1 < L.size →
    (L.entries[i]).clause.eval x = true → (L.entries[j]).clause.eval x = true → i = j

/-- Every orthogonal decision list is weakly orthogonal. -/
theorem DecisionList.IsOrthogonal.weakly {n : Nat} {Out : Type} {L : DecisionList n Out}
    (h : L.IsOrthogonal) : L.IsWeaklyOrthogonal :=
  fun x i j _ _ hi hj => h x i j hi hj

private def dtToEntries {n : Nat} {Out : Type} : SigmaDT n Out → Clause n → List (DLClause n Out)
  | .leaf val, path => [⟨path, val⟩]
  | .branch v lo hi, path =>
      dtToEntries lo (fun i => if i = v then some false else path i) ++
        dtToEntries hi (fun i => if i = v then some true else path i)

private theorem dtToEntries_spec {n : Nat} {Out : Type} :
    ∀ (T : SigmaDT n Out) (path : Clause n), T.NoDup → (∀ w ∈ T.vars, path w = none) →
      (dtToEntries T path).length = T.size ∧
      (∀ e ∈ dtToEntries T path, e.clause.width ≤ path.width + T.depth) ∧
      (∀ x : Fin n → Bool, path.eval x = true →
        ∃ i : Fin (dtToEntries T path).length,
          ((dtToEntries T path)[i]).clause.eval x = true ∧
          ((dtToEntries T path)[i]).out = T.eval x) ∧
      (∀ (x : Fin n → Bool) (i j : Fin (dtToEntries T path).length),
        ((dtToEntries T path)[i]).clause.eval x = true →
        ((dtToEntries T path)[j]).clause.eval x = true → i = j) ∧
      (∀ (x : Fin n → Bool), path.eval x = false →
        ∀ e ∈ dtToEntries T path, e.clause.eval x = false)
  | .leaf val, path, _, _ => by
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro e he; simp only [dtToEntries, List.mem_singleton] at he; subst he; simp [SigmaDT.depth]
      · intro x hx; exact ⟨⟨0, by simp [dtToEntries]⟩, hx, rfl⟩
      · intro x i j _ _
        have hi := i.isLt; have hj := j.isLt
        simp only [dtToEntries, List.length_singleton] at hi hj
        exact Fin.ext (by omega)
      · intro x hx e he; simp only [dtToEntries, List.mem_singleton] at he; subst he; exact hx
  | .branch v lo hi, path, hnd, hfresh => by
      obtain ⟨hlo_v, hhi_v, hnd_lo, hnd_hi⟩ := hnd
      let path0 : Clause n := fun i => if i = v then some false else path i
      let path1 : Clause n := fun i => if i = v then some true else path i
      have hv_path : path v = none := hfresh v (by simp [SigmaDT.vars])
      have hfresh0 : ∀ w ∈ lo.vars, path0 w = none := fun w hw => by
        have hne : w ≠ v := fun h => hlo_v (h ▸ hw)
        simp [path0, hne, hfresh w (by simp [SigmaDT.vars, hw])]
      have hfresh1 : ∀ w ∈ hi.vars, path1 w = none := fun w hw => by
        have hne : w ≠ v := fun h => hhi_v (h ▸ hw)
        simp [path1, hne, hfresh w (by simp [SigmaDT.vars, hw])]
      obtain ⟨hlen0, hw0, hsat0, huniq0, hfalse0⟩ := dtToEntries_spec lo path0 hnd_lo hfresh0
      obtain ⟨hlen1, hw1, hsat1, huniq1, hfalse1⟩ := dtToEntries_spec hi path1 hnd_hi hfresh1
      have hw_le : ∀ b : Bool,
          Clause.width (fun i => if i = v then some b else path i) ≤ path.width + 1 := by
        intro b
        unfold Clause.width Clause.vars
        have hsub : Finset.univ.filter (fun i : Fin n =>
            ((if i = v then some b else path i : Option Bool)).isSome) ⊆
            insert v (Finset.univ.filter (fun i : Fin n => (path i).isSome)) := by
          intro i hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi' ⊢
          by_cases hiv : i = v
          · exact Or.inl hiv
          · simp only [hiv, ↓reduceIte] at hi'; exact Or.inr hi'
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hp01 : ∀ x : Fin n → Bool,
          (path.eval x = true ∧ x v = false → path0.eval x = true ∧ path1.eval x = false) ∧
          (path.eval x = true ∧ x v = true → path0.eval x = false ∧ path1.eval x = true) ∧
          (path.eval x = false → path0.eval x = false ∧ path1.eval x = false) := by
        intro x
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨hp, hxv⟩
          simp only [Clause.eval_eq_true_iff, Clause.eval_eq_false_iff, path0, path1] at hp ⊢
          refine ⟨fun i b h => ?_, fun h => ?_⟩
          · by_cases hiv : i = v
            · simp only [hiv, ↓reduceIte, Option.some.injEq] at h; rw [← h, hiv, hxv]
            · simp only [hiv, ↓reduceIte] at h; exact hp i b h
          · have := h v true (by simp); rw [hxv] at this; cases this
        · rintro ⟨hp, hxv⟩
          simp only [Clause.eval_eq_true_iff, Clause.eval_eq_false_iff, path0, path1] at hp ⊢
          refine ⟨fun h => ?_, fun i b h => ?_⟩
          · have := h v false (by simp); rw [hxv] at this; cases this
          · by_cases hiv : i = v
            · simp only [hiv, ↓reduceIte, Option.some.injEq] at h; rw [← h, hiv, hxv]
            · simp only [hiv, ↓reduceIte] at h; exact hp i b h
        · intro hp
          simp only [Clause.eval_eq_false_iff, path0, path1] at hp ⊢
          constructor
          · intro h; apply hp; intro i b hCi
            have hiv : i ≠ v := by rintro rfl; rw [hv_path] at hCi; cases hCi
            exact h i b (by simp [hiv, hCi])
          · intro h; apply hp; intro i b hCi
            have hiv : i ≠ v := by rintro rfl; rw [hv_path] at hCi; cases hCi
            exact h i b (by simp [hiv, hCi])
      let es0 := dtToEntries lo path0
      let es1 := dtToEntries hi path1
      have happ : dtToEntries (.branch v lo hi) path = es0 ++ es1 := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [happ, List.length_append, hlen0, hlen1]; rfl
      · intro e he
        rw [happ, List.mem_append] at he
        rcases he with h | h
        · have := (hw0 e h).trans (Nat.add_le_add_right (hw_le false) lo.depth)
          have hdep : path.width + 1 + lo.depth ≤ path.width + (SigmaDT.branch v lo hi).depth := by
            simp [SigmaDT.depth]; omega
          exact this.trans hdep
        · have := (hw1 e h).trans (Nat.add_le_add_right (hw_le true) hi.depth)
          have hdep : path.width + 1 + hi.depth ≤ path.width + (SigmaDT.branch v lo hi).depth := by
            simp [SigmaDT.depth]; omega
          exact this.trans hdep
      · intro x hx
        cases hxv : x v
        · have ⟨hp0, _⟩ := (hp01 x).1 ⟨hx, hxv⟩
          obtain ⟨i, hi_sat, hi_out⟩ := hsat0 x hp0
          have hi_lt : i.val < es0.length := i.isLt
          have hlt_app : i.val < (es0 ++ es1).length := by rw [List.length_append]; omega
          refine ⟨⟨i.val, by rw [happ]; exact hlt_app⟩, ?_, ?_⟩
          · change ((es0 ++ es1)[i.val]'hlt_app).clause.eval x = true
            rw [List.getElem_append_left hi_lt]; exact hi_sat
          · change ((es0 ++ es1)[i.val]'hlt_app).out = (SigmaDT.branch v lo hi).eval x
            rw [List.getElem_append_left hi_lt]
            change es0[i].out = _
            rw [hi_out]; simp [SigmaDT.eval, hxv]
        · have ⟨_, hp1⟩ := (hp01 x).2.1 ⟨hx, hxv⟩
          obtain ⟨i, hi_sat, hi_out⟩ := hsat1 x hp1
          have hi_lt : i.val < es1.length := i.isLt
          have hlt_app : es0.length + i.val < (es0 ++ es1).length := by rw [List.length_append]; omega
          refine ⟨⟨es0.length + i.val, by rw [happ]; exact hlt_app⟩, ?_, ?_⟩
          · change ((es0 ++ es1)[es0.length + i.val]'hlt_app).clause.eval x = true
            rw [List.getElem_append_right (by omega)]
            simpa [Nat.add_sub_cancel_left] using hi_sat
          · change ((es0 ++ es1)[es0.length + i.val]'hlt_app).out = (SigmaDT.branch v lo hi).eval x
            rw [List.getElem_append_right (by omega)]
            have hidx : es0.length + i.val - es0.length = i.val := Nat.add_sub_cancel_left _ _
            simp only [hidx]
            change es1[i].out = _
            rw [hi_out]; simp [SigmaDT.eval, hxv]
      · intro x i j hi hj
        have hi_app : i.val < (es0 ++ es1).length := i.isLt
        have hj_app : j.val < (es0 ++ es1).length := j.isLt
        change ((es0 ++ es1)[i.val]'hi_app).clause.eval x = true at hi
        change ((es0 ++ es1)[j.val]'hj_app).clause.eval x = true at hj
        by_cases hp : path.eval x = true
        · cases hxv : x v
          · have ⟨_, hp1⟩ := (hp01 x).1 ⟨hp, hxv⟩
            have hi_lt : i.val < es0.length := by
              by_contra hge
              have hge' : es0.length ≤ i.val := Nat.le_of_not_lt hge
              rw [List.getElem_append_right hge'] at hi
              have h1 : i.val - es0.length < es1.length := by
                rw [List.length_append] at hi_app; omega
              have hf := hfalse1 x hp1 _ (List.getElem_mem h1)
              rw [hf] at hi; cases hi
            have hj_lt : j.val < es0.length := by
              by_contra hge
              have hge' : es0.length ≤ j.val := Nat.le_of_not_lt hge
              rw [List.getElem_append_right hge'] at hj
              have h1 : j.val - es0.length < es1.length := by
                rw [List.length_append] at hj_app; omega
              have hf := hfalse1 x hp1 _ (List.getElem_mem h1)
              rw [hf] at hj; cases hj
            rw [List.getElem_append_left hi_lt] at hi
            rw [List.getElem_append_left hj_lt] at hj
            have hij := huniq0 x ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hi hj
            exact Fin.ext (by simpa using congrArg Fin.val hij)
          · have ⟨hp0, _⟩ := (hp01 x).2.1 ⟨hp, hxv⟩
            have hi_ge : es0.length ≤ i.val := by
              by_contra hlt
              have hlt' : i.val < es0.length := Nat.lt_of_not_le hlt
              rw [List.getElem_append_left hlt'] at hi
              have hf := hfalse0 x hp0 _ (List.getElem_mem hlt')
              rw [hf] at hi; cases hi
            have hj_ge : es0.length ≤ j.val := by
              by_contra hlt
              have hlt' : j.val < es0.length := Nat.lt_of_not_le hlt
              rw [List.getElem_append_left hlt'] at hj
              have hf := hfalse0 x hp0 _ (List.getElem_mem hlt')
              rw [hf] at hj; cases hj
            rw [List.getElem_append_right hi_ge] at hi
            rw [List.getElem_append_right hj_ge] at hj
            have hi1 : i.val - es0.length < es1.length := by
              rw [List.length_append] at hi_app; omega
            have hj1 : j.val - es0.length < es1.length := by
              rw [List.length_append] at hj_app; omega
            have hij := huniq1 x ⟨i.val - es0.length, hi1⟩ ⟨j.val - es0.length, hj1⟩ hi hj
            have hval := congrArg Fin.val hij
            dsimp only at hval
            exact Fin.ext (by omega)
        · have hp_f : path.eval x = false := Bool.eq_false_iff.mpr hp
          have ⟨hp0, hp1⟩ := (hp01 x).2.2 hp_f
          exfalso
          by_cases hilt : i.val < es0.length
          · rw [List.getElem_append_left hilt] at hi
            have hf := hfalse0 x hp0 _ (List.getElem_mem hilt)
            rw [hf] at hi; cases hi
          · have hige : es0.length ≤ i.val := Nat.le_of_not_lt hilt
            rw [List.getElem_append_right hige] at hi
            have h1 : i.val - es0.length < es1.length := by
              rw [List.length_append] at hi_app; omega
            have hf := hfalse1 x hp1 _ (List.getElem_mem h1)
            rw [hf] at hi; cases hi
      · intro x hp e he
        have ⟨hp0, hp1⟩ := (hp01 x).2.2 hp
        rw [happ, List.mem_append] at he
        rcases he with h | h
        · exact hfalse0 x hp0 e h
        · exact hfalse1 x hp1 e h

/-- Convert any `NoDup` `SigmaDT` to an orthogonal `DecisionList` of the exact same size and
width `≤ T.depth`. -/
def SigmaDT.toODL {n : Nat} {Out : Type} (T : SigmaDT n Out) (hnd : T.NoDup) :
    { L : DecisionList n Out // L.size = T.size ∧ L.IsOrthogonal ∧ L.width ≤ T.depth ∧
      ∀ x, L.eval x = T.eval x } := by
  have hspec := dtToEntries_spec T Clause.top hnd (fun w _ => rfl)
  let L : DecisionList n Out :=
    ⟨dtToEntries T Clause.top, fun x => by
      obtain ⟨i, hi_sat, _⟩ := hspec.2.2.1 x (Clause.eval_top x)
      exact ⟨(dtToEntries T Clause.top)[i], List.getElem_mem i.isLt, hi_sat⟩⟩
  refine ⟨L, hspec.1, hspec.2.2.2.1, ?_, fun x => ?_⟩
  · have hall : ∀ e ∈ L.entries, e.clause.width ≤ T.depth := fun e he => by
      have := hspec.2.1 e he
      simpa using this
    have hall' : ∀ es : List (DLClause n Out), (∀ e ∈ es, e.clause.width ≤ T.depth) →
        es.foldr (fun r m => max r.clause.width m) 0 ≤ T.depth := by
      intro es hes
      induction es with
      | nil => simp
      | cons r rs ih =>
          simp only [List.foldr_cons]
          exact max_le (hes r List.mem_cons_self) (ih fun r' hr' => hes r' (List.mem_cons_of_mem _ hr'))
    exact hall' L.entries hall
  · obtain ⟨i, hi_sat, hi_out⟩ := hspec.2.2.1 x (Clause.eval_top x)
    have hfirst := L.firstSatIdx_spec x
    have hi_eq : L.firstSatIdx x = i :=
      hspec.2.2.2.1 x (L.firstSatIdx x) i hfirst.1 hi_sat
    rw [← hfirst.2.1, hi_eq]
    exact hi_out

/-- Minimum size `DL(f)` of a decision list computing `f`. -/
noncomputable def dlSize {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) : Nat :=
  @Nat.find (fun s => ∃ L : DecisionList n Out, (∀ x, L.eval x = f x) ∧ L.size ≤ s)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f
     let ⟨_, hnd, _, _⟩ := T.prune_spec
     let ⟨L, _, _, _, hLe⟩ := T.prune.toODL hnd
     ⟨L.size, L, fun x => by rw [hLe, T.prune_spec.1, hT], Nat.le_refl _⟩)

/-- Minimum size `ODL(f)` of an orthogonal decision list computing `f`. -/
noncomputable def odlSize {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) : Nat :=
  @Nat.find (fun s => ∃ L : DecisionList n Out, L.IsOrthogonal ∧
      (∀ x, L.eval x = f x) ∧ L.size ≤ s)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f
     let ⟨_, hnd, _, _⟩ := T.prune_spec
     let ⟨L, _, hO, _, hLe⟩ := T.prune.toODL hnd
     ⟨L.size, L, hO, fun x => by rw [hLe, T.prune_spec.1, hT], Nat.le_refl _⟩)

/-- Minimum size `wODL(f)` of a weakly orthogonal decision list computing `f`. -/
noncomputable def wodlSize {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) : Nat :=
  @Nat.find (fun s => ∃ L : DecisionList n Out, L.IsWeaklyOrthogonal ∧
      (∀ x, L.eval x = f x) ∧ L.size ≤ s)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f
     let ⟨_, hnd, _, _⟩ := T.prune_spec
     let ⟨L, _, hO, _, hLe⟩ := T.prune.toODL hnd
     ⟨L.size, L, hO.weakly, fun x => by rw [hLe, T.prune_spec.1, hT], Nat.le_refl _⟩)

/-- Minimum width `DL_width(f)` of a decision list computing `f`. -/
noncomputable def dlWidth {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) : Nat :=
  @Nat.find (fun w => ∃ L : DecisionList n Out, (∀ x, L.eval x = f x) ∧ L.width ≤ w)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f
     let ⟨_, hnd, _, _⟩ := T.prune_spec
     let ⟨L, _, _, hw, hLe⟩ := T.prune.toODL hnd
     ⟨L.width, L, fun x => by rw [hLe, T.prune_spec.1, hT], Nat.le_refl _⟩)

/-- `dlSize f ≤ L.size` for any `L` computing `f`. -/
theorem dlSize_le {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out} {L : DecisionList n Out}
    (h : ∀ x, L.eval x = f x) : dlSize f ≤ L.size :=
  @Nat.find_min' (fun s => ∃ L' : DecisionList n Out, (∀ x, L'.eval x = f x) ∧ L'.size ≤ s)
    (Classical.decPred _) _ _ ⟨L, h, Nat.le_refl _⟩

/-- `odlSize f ≤ L.size` for any orthogonal `L` computing `f`. -/
theorem odlSize_le {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out} {L : DecisionList n Out}
    (ho : L.IsOrthogonal) (h : ∀ x, L.eval x = f x) : odlSize f ≤ L.size :=
  @Nat.find_min' (fun s => ∃ L' : DecisionList n Out, L'.IsOrthogonal ∧
      (∀ x, L'.eval x = f x) ∧ L'.size ≤ s)
    (Classical.decPred _) _ _ ⟨L, ho, h, Nat.le_refl _⟩

/-- `wodlSize f ≤ L.size` for any weakly orthogonal `L` computing `f`. -/
theorem wodlSize_le {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out} {L : DecisionList n Out}
    (hw : L.IsWeaklyOrthogonal) (h : ∀ x, L.eval x = f x) : wodlSize f ≤ L.size :=
  @Nat.find_min' (fun s => ∃ L' : DecisionList n Out, L'.IsWeaklyOrthogonal ∧
      (∀ x, L'.eval x = f x) ∧ L'.size ≤ s)
    (Classical.decPred _) _ _ ⟨L, hw, h, Nat.le_refl _⟩

/-- `dlWidth f ≤ L.width` for any `L` computing `f`. -/
theorem dlWidth_le {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out} {L : DecisionList n Out}
    (h : ∀ x, L.eval x = f x) : dlWidth f ≤ L.width :=
  @Nat.find_min' (fun w => ∃ L' : DecisionList n Out, (∀ x, L'.eval x = f x) ∧ L'.width ≤ w)
    (Classical.decPred _) _ _ ⟨L, h, Nat.le_refl _⟩

/-- Existence of a minimal-size decision list computing `f`. -/
theorem exists_minimal_dl {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) :
    ∃ L : DecisionList n Out, (∀ x, L.eval x = f x) ∧ L.size = dlSize f := by
  obtain ⟨L, hL, hs⟩ := @Nat.find_spec
    (fun s => ∃ L' : DecisionList n Out, (∀ x, L'.eval x = f x) ∧ L'.size ≤ s)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f
     let ⟨_, hnd, _, _⟩ := T.prune_spec
     let ⟨L, _, _, _, hLe⟩ := T.prune.toODL hnd
     ⟨L.size, L, fun x => by rw [hLe, T.prune_spec.1, hT], Nat.le_refl _⟩)
  exact ⟨L, hL, Nat.le_antisymm hs (dlSize_le hL)⟩

/-- Existence of a minimal-size orthogonal decision list computing `f`. -/
theorem exists_minimal_odl {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) :
    ∃ L : DecisionList n Out, L.IsOrthogonal ∧ (∀ x, L.eval x = f x) ∧ L.size = odlSize f := by
  obtain ⟨L, hO, hL, hs⟩ := @Nat.find_spec
    (fun s => ∃ L' : DecisionList n Out, L'.IsOrthogonal ∧
      (∀ x, L'.eval x = f x) ∧ L'.size ≤ s)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f
     let ⟨_, hnd, _, _⟩ := T.prune_spec
     let ⟨L, _, hO, _, hLe⟩ := T.prune.toODL hnd
     ⟨L.size, L, hO, fun x => by rw [hLe, T.prune_spec.1, hT], Nat.le_refl _⟩)
  exact ⟨L, hO, hL, Nat.le_antisymm hs (odlSize_le hO hL)⟩

/-- Existence of a minimal-size weakly orthogonal decision list computing `f`. -/
theorem exists_minimal_wodl {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) :
    ∃ L : DecisionList n Out, L.IsWeaklyOrthogonal ∧ (∀ x, L.eval x = f x) ∧
      L.size = wodlSize f := by
  obtain ⟨L, hW, hL, hs⟩ := @Nat.find_spec
    (fun s => ∃ L' : DecisionList n Out, L'.IsWeaklyOrthogonal ∧
      (∀ x, L'.eval x = f x) ∧ L'.size ≤ s)
    (Classical.decPred _)
    (let ⟨T, hT, _, _⟩ := SigmaDT.exists_of_fn f
     let ⟨_, hnd, _, _⟩ := T.prune_spec
     let ⟨L, _, hO, _, hLe⟩ := T.prune.toODL hnd
     ⟨L.size, L, hO.weakly, fun x => by rw [hLe, T.prune_spec.1, hT], Nat.le_refl _⟩)
  exact ⟨L, hW, hL, Nat.le_antisymm hs (wodlSize_le hW hL)⟩

/-- Convert a DNF `F` into a decision list with output `val` on clauses of `F` and `!val` default. -/
def dnfToDL {n : Nat} (F : R21DNF n) (val : Bool) : DecisionList n Bool where
  entries := F.map (fun C => ⟨C, val⟩) ++ [⟨Clause.top, !val⟩]
  tautology := fun x => ⟨⟨Clause.top, !val⟩, by simp, Clause.eval_top x⟩

/-- Evaluation of `dnfToDL F val` equals `if F.eval x then val else !val`. -/
theorem dnfToDL_eval {n : Nat} (F : R21DNF n) (val : Bool) (x : Fin n → Bool) :
    (dnfToDL F val).eval x = if F.eval x then val else !val := by
  let L := dnfToDL F val
  have hspec := L.firstSatIdx_spec x
  let ℓ := L.firstSatIdx x
  have hlen : L.size = F.length + 1 := by simp [DecisionList.size, L, dnfToDL]
  by_cases hF : F.eval x = true
  · have hmem : ∃ C ∈ F, C.eval x = true := by simpa [R21DNF.eval] using hF
    obtain ⟨j, hj_lt, hj_sat⟩ := List.mem_iff_getElem.mp hmem.choose_spec.1
    have hsat_j : (L.entries[j]'(by change j < L.size; rw [hlen]; omega)).clause.eval x = true := by
      change ((F.map (fun C => DLClause.mk C val) ++ [⟨Clause.top, !val⟩])[j]'(by simp; omega)).clause.eval x = true
      rw [List.getElem_append_left (by simp; exact hj_lt), List.getElem_map]
      dsimp only
      rw [hj_sat]
      exact hmem.choose_spec.2
    have hℓ_lt : ℓ.val < F.length := by
      by_contra hge
      have hge' : F.length ≤ ℓ.val := Nat.le_of_not_lt hge
      have hprev := hspec.2.2 ⟨j, by rw [hlen]; omega⟩ (Nat.lt_of_lt_of_le hj_lt hge')
      rw [Fin.getElem_fin] at hprev
      rw [hsat_j] at hprev; cases hprev
    have hout : (L.entries[ℓ]).out = val := by
      change ((F.map (fun C => DLClause.mk C val) ++ [⟨Clause.top, !val⟩])[ℓ.val]'(by
        have := ℓ.isLt; simp only [DecisionList.size, L, dnfToDL] at this; exact this)).out = val
      rw [List.getElem_append_left (by simp; exact hℓ_lt), List.getElem_map]
    rw [← hspec.2.1, hout, hF]; simp
  · have hF_false : F.eval x = false := Bool.eq_false_iff.mpr hF
    have hall_f : ∀ C ∈ F, C.eval x = false := by simpa [R21DNF.eval] using hF_false
    have hℓ_eq : ℓ.val = F.length := by
      by_contra hne
      have hlt : ℓ.val < F.length := by have := ℓ.isLt.trans_eq hlen; omega
      have hsat := hspec.1
      change ((F.map (fun C => DLClause.mk C val) ++ [⟨Clause.top, !val⟩])[ℓ.val]'(by
        have := ℓ.isLt; simp only [DecisionList.size, L, dnfToDL] at this; exact this)).clause.eval x = true at hsat
      rw [List.getElem_append_left (by simp; exact hlt), List.getElem_map] at hsat
      have hf := hall_f F[ℓ.val] (List.getElem_mem hlt)
      dsimp only at hsat
      rw [hf] at hsat; cases hsat
    have hout : (L.entries[ℓ]).out = !val := by
      change ((F.map (fun C => DLClause.mk C val) ++ [⟨Clause.top, !val⟩])[ℓ.val]'(by
        have := ℓ.isLt; simp only [DecisionList.size, L, dnfToDL] at this; exact this)).out = !val
      rw [List.getElem_append_right (by simp; omega)]
      simp
    rw [← hspec.2.1, hout, hF_false]; simp

/-- `dnfToDL` has size `F.length + 1` and width `F.width`. -/
theorem dnfToDL_size_width {n : Nat} (F : R21DNF n) (val : Bool) :
    (dnfToDL F val).size = F.length + 1 ∧ (dnfToDL F val).width = F.width := by
  refine ⟨by simp [DecisionList.size, dnfToDL], ?_⟩
  have hfold : ∀ (es : List (Clause n)),
      (es.map (fun C => DLClause.mk C val) ++ [DLClause.mk Clause.top (!val)]).foldr
        (fun (e : DLClause n Bool) (m : Nat) => max e.clause.width m) 0 =
        es.foldr (fun C m => max C.width m) 0 := by
    intro es; induction es with
    | nil => simp
    | cons C Cs ih =>
        simp only [List.map_cons, List.cons_append, List.foldr_cons]
        rw [ih]
  exact hfold F

private def dtBoolToDNF {n : Nat} (target : Bool) :
    SigmaDT n Bool → Clause n → R21DNF n
  | .leaf val, path => if val = target then [path] else []
  | .branch v lo hi, path =>
      dtBoolToDNF target lo (fun i => if i = v then some false else path i) ++
        dtBoolToDNF target hi (fun i => if i = v then some true else path i)

private theorem dtBoolToDNF_spec {n : Nat} (target : Bool) :
    ∀ (T : SigmaDT n Bool) (path : Clause n), T.NoDup → (∀ w ∈ T.vars, path w = none) →
      (dtBoolToDNF true T path).length + (dtBoolToDNF false T path).length = T.size ∧
      (∀ C ∈ dtBoolToDNF target T path, C.width ≤ path.width + T.depth) ∧
      (∀ x : Fin n → Bool, path.eval x = true →
        ((dtBoolToDNF target T path).eval x = true ↔ T.eval x = target)) ∧
      (∀ x : Fin n → Bool, path.eval x = false →
        (dtBoolToDNF target T path).eval x = false)
  | .leaf val, path, _, _ => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases val <;> simp [dtBoolToDNF, SigmaDT.size]
      · intro C hC
        simp only [dtBoolToDNF] at hC
        split_ifs at hC
        · simp only [List.mem_singleton] at hC; subst hC; simp [SigmaDT.depth]
        · cases hC
      · intro x hx
        simp only [dtBoolToDNF, SigmaDT.eval]
        cases hvt : decide (val = target) <;> simp_all [R21DNF.eval]
      · intro x hx
        simp only [dtBoolToDNF]
        split_ifs
        · simp [R21DNF.eval, hx]
        · rfl
  | .branch v lo hi, path, hnd, hfresh => by
      obtain ⟨hlo_v, hhi_v, hnd_lo, hnd_hi⟩ := hnd
      let path0 : Clause n := fun i => if i = v then some false else path i
      let path1 : Clause n := fun i => if i = v then some true else path i
      have hv_path : path v = none := hfresh v (by simp [SigmaDT.vars])
      have hfresh0 : ∀ w ∈ lo.vars, path0 w = none := fun w hw => by
        have hne : w ≠ v := fun h => hlo_v (h ▸ hw)
        simp [path0, hne, hfresh w (by simp [SigmaDT.vars, hw])]
      have hfresh1 : ∀ w ∈ hi.vars, path1 w = none := fun w hw => by
        have hne : w ≠ v := fun h => hhi_v (h ▸ hw)
        simp [path1, hne, hfresh w (by simp [SigmaDT.vars, hw])]
      obtain ⟨hlen0, hw0, hsat0, hfalse0⟩ := dtBoolToDNF_spec target lo path0 hnd_lo hfresh0
      obtain ⟨hlen1, hw1, hsat1, hfalse1⟩ := dtBoolToDNF_spec target hi path1 hnd_hi hfresh1
      have hw_le : ∀ b : Bool,
          Clause.width (fun i => if i = v then some b else path i) ≤ path.width + 1 := by
        intro b
        unfold Clause.width Clause.vars
        have hsub : Finset.univ.filter (fun i : Fin n =>
            ((if i = v then some b else path i : Option Bool)).isSome) ⊆
            insert v (Finset.univ.filter (fun i : Fin n => (path i).isSome)) := by
          intro i hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi' ⊢
          by_cases hiv : i = v
          · exact Or.inl hiv
          · simp only [hiv, ↓reduceIte] at hi'; exact Or.inr hi'
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hp01 : ∀ x : Fin n → Bool,
          (path.eval x = true ∧ x v = false → path0.eval x = true ∧ path1.eval x = false) ∧
          (path.eval x = true ∧ x v = true → path0.eval x = false ∧ path1.eval x = true) ∧
          (path.eval x = false → path0.eval x = false ∧ path1.eval x = false) := by
        intro x
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨hp, hxv⟩
          simp only [Clause.eval_eq_true_iff, Clause.eval_eq_false_iff, path0, path1] at hp ⊢
          refine ⟨fun i b h => ?_, fun h => ?_⟩
          · by_cases hiv : i = v
            · simp only [hiv, ↓reduceIte, Option.some.injEq] at h; rw [← h, hiv, hxv]
            · simp only [hiv, ↓reduceIte] at h; exact hp i b h
          · have := h v true (by simp); rw [hxv] at this; cases this
        · rintro ⟨hp, hxv⟩
          simp only [Clause.eval_eq_true_iff, Clause.eval_eq_false_iff, path0, path1] at hp ⊢
          refine ⟨fun h => ?_, fun i b h => ?_⟩
          · have := h v false (by simp); rw [hxv] at this; cases this
          · by_cases hiv : i = v
            · simp only [hiv, ↓reduceIte, Option.some.injEq] at h; rw [← h, hiv, hxv]
            · simp only [hiv, ↓reduceIte] at h; exact hp i b h
        · intro hp
          simp only [Clause.eval_eq_false_iff, path0, path1] at hp ⊢
          constructor
          · intro h; apply hp; intro i b hCi
            have hiv : i ≠ v := by rintro rfl; rw [hv_path] at hCi; cases hCi
            exact h i b (by simp [hiv, hCi])
          · intro h; apply hp; intro i b hCi
            have hiv : i ≠ v := by rintro rfl; rw [hv_path] at hCi; cases hCi
            exact h i b (by simp [hiv, hCi])
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [dtBoolToDNF, List.length_append, SigmaDT.size]
        dsimp only [path0, path1] at hlen0 hlen1
        omega
      · intro C hC
        simp only [dtBoolToDNF, List.mem_append] at hC
        rcases hC with h | h
        · have := (hw0 C h).trans (Nat.add_le_add_right (hw_le false) lo.depth)
          have hdep : path.width + 1 + lo.depth ≤ path.width + (SigmaDT.branch v lo hi).depth := by
            simp [SigmaDT.depth]; omega
          exact this.trans hdep
        · have := (hw1 C h).trans (Nat.add_le_add_right (hw_le true) hi.depth)
          have hdep : path.width + 1 + hi.depth ≤ path.width + (SigmaDT.branch v lo hi).depth := by
            simp [SigmaDT.depth]; omega
          exact this.trans hdep
      · intro x hx
        have hsplit : (dtBoolToDNF target (.branch v lo hi) path).eval x =
            ((dtBoolToDNF target lo path0).eval x || (dtBoolToDNF target hi path1).eval x) := by
          simp only [dtBoolToDNF, R21DNF.eval, List.any_append, path0, path1]
        rw [hsplit, Bool.or_eq_true, SigmaDT.eval]
        cases hxv : x v
        · have ⟨hp0, hp1⟩ := (hp01 x).1 ⟨hx, hxv⟩
          have hf1 := hfalse1 x hp1
          simp only [hf1, Bool.false_eq_true, or_false, ↓reduceIte]
          exact hsat0 x hp0
        · have ⟨hp0, hp1⟩ := (hp01 x).2.1 ⟨hx, hxv⟩
          have hf0 := hfalse0 x hp0
          simp only [hf0, Bool.false_eq_true, false_or, ↓reduceIte]
          exact hsat1 x hp1
      · intro x hp
        have ⟨hp0, hp1⟩ := (hp01 x).2.2 hp
        simp only [dtBoolToDNF, R21DNF.eval, List.any_append]
        have hf0 := hfalse0 x hp0
        have hf1 := hfalse1 x hp1
        simp only [R21DNF.eval] at hf0 hf1
        rw [hf0, hf1]; rfl

/-- **Proposition 12 (Size Hierarchy, Rossman 2021):**
For every function `f : (Fin n → Bool) → Out`, `1 ≤ DL(f) ≤ wODL(f) ≤ ODL(f) ≤ DT(f)`. -/
theorem rossman21_prop12_size_hierarchy_gen {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) :
    1 ≤ dlSize f ∧ dlSize f ≤ wodlSize f ∧ wodlSize f ≤ odlSize f ∧ odlSize f ≤ dtSize f := by
  have h1 : 1 ≤ dlSize f := by
    obtain ⟨L, _, hsz⟩ := exists_minimal_dl f
    rw [← hsz]; exact L.one_le_size
  have h2 : dlSize f ≤ wodlSize f := by
    obtain ⟨L, _, hL, hsz⟩ := exists_minimal_wodl f
    exact (dlSize_le hL).trans hsz.le
  have h3 : wodlSize f ≤ odlSize f := by
    obtain ⟨L, hO, hL, hsz⟩ := exists_minimal_odl f
    exact (wodlSize_le hO.weakly hL).trans hsz.le
  have h4 : odlSize f ≤ dtSize f := by
    obtain ⟨T, hT, hsz, hnd⟩ := exists_minimal_dt f
    obtain ⟨L, hLsz, hO, _, hLe⟩ := T.toODL hnd
    exact (odlSize_le hO (fun x => by rw [hLe, hT])).trans (by rw [hLsz, hsz])
  exact ⟨h1, h2, h3, h4⟩

/-- **Proposition 12 (Boolean Size Hierarchy, Rossman 2021):**
For every Boolean function `f : (Fin n → Bool) → Bool`,
`1 ≤ DL(f) ≤ min (DNF(f) + 1) (CNF(f) + 1) ≤ DNF(f) + CNF(f) ≤ DT(f)`. -/
theorem rossman21_prop12_size_hierarchy {n : Nat} (f : (Fin n → Bool) → Bool) :
    1 ≤ dlSize f ∧
      dlSize f ≤ min (dnfSize f + 1) (cnfSize f + 1) ∧
      min (dnfSize f + 1) (cnfSize f + 1) ≤ dnfSize f + cnfSize f ∧
      dnfSize f + cnfSize f ≤ dtSize f := by
  have h1 := (rossman21_prop12_size_hierarchy_gen f).1
  have h_dnf : dlSize f ≤ dnfSize f + 1 := by
    obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf f
    refine (dlSize_le (L := dnfToDL F true) fun x => ?_).trans ?_
    · rw [dnfToDL_eval, hF x]; cases f x <;> rfl
    · rw [(dnfToDL_size_width F true).1, hlen]
  have h_cnf : dlSize f ≤ cnfSize f + 1 := by
    obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf (fun x => !f x)
    refine (dlSize_le (L := dnfToDL F false) fun x => ?_).trans ?_
    · rw [dnfToDL_eval, hF x]; cases f x <;> rfl
    · rw [(dnfToDL_size_width F false).1, hlen, cnfSize_eq_dnfSize_not]
  have h2 : dlSize f ≤ min (dnfSize f + 1) (cnfSize f + 1) := le_min h_dnf h_cnf
  have h3 : min (dnfSize f + 1) (cnfSize f + 1) ≤ dnfSize f + cnfSize f := by
    by_cases hd0 : dnfSize f = 0
    · have hc1 : 1 ≤ cnfSize f := by
        obtain ⟨F, hF, hlen⟩ := exists_minimal_dnf f
        rw [hd0] at hlen
        have hnil : F = [] := List.length_eq_zero_iff.mp hlen
        have hfalse : ∀ x, f x = false := fun x => by rw [← hF x, hnil]; rfl
        obtain ⟨G, hG, hlenG⟩ := exists_minimal_dnf (fun x => !f x)
        rw [cnfSize_eq_dnfSize_not, ← hlenG]
        cases G with
        | nil =>
            have ht := hG (fun _ => false)
            rw [hfalse] at ht; simp [R21DNF.eval] at ht
        | cons _ _ => simp
      omega
    · by_cases hc0 : cnfSize f = 0
      · have hd1 : 1 ≤ dnfSize f := by omega
        omega
      · omega
  have h4 : dnfSize f + cnfSize f ≤ dtSize f := by
    obtain ⟨T, hT, hsz, hnd⟩ := exists_minimal_dt f
    have ht := dtBoolToDNF_spec true T Clause.top hnd (fun _ _ => rfl)
    have hf := dtBoolToDNF_spec false T Clause.top hnd (fun _ _ => rfl)
    have hd_le : dnfSize f ≤ (dtBoolToDNF true T Clause.top).length :=
      dnfSize_le fun x => by
        apply Bool.eq_iff_iff.mpr
        have := ht.2.2.1 x (Clause.eval_top x)
        rw [hT x] at this
        simpa using this
    have hc_le : cnfSize f ≤ (dtBoolToDNF false T Clause.top).length := by
      rw [cnfSize_eq_dnfSize_not]
      exact dnfSize_le fun x => by
        apply Bool.eq_iff_iff.mpr
        have := hf.2.2.1 x (Clause.eval_top x)
        rw [hT x] at this
        simpa [Bool.not_eq_true'] using this
    omega
  exact ⟨h1, h2, h3, h4⟩

private def queryVarsTree {n : Nat} :
    List (Fin n) → Restriction n → (Restriction n → SigmaDT n Bool) → SigmaDT n Bool
  | [], ρ, cont => cont ρ
  | v :: vs, ρ, cont =>
      .branch v (queryVarsTree vs (Function.update ρ v (some false)) cont)
        (queryVarsTree vs (Function.update ρ v (some true)) cont)

private theorem queryVarsTree_depth_le {n : Nat} (D : Nat) :
    ∀ (vs : List (Fin n)) (ρ : Restriction n) (cont : Restriction n → SigmaDT n Bool),
      (∀ σ : Restriction n, (∀ u : Fin n, (u ∈ vs ∨ (ρ u).isSome = true) → (σ u).isSome = true) →
        (cont σ).depth ≤ D) →
      (queryVarsTree vs ρ cont).depth ≤ vs.length + D
  | [], ρ, cont, hD => by
      simpa [queryVarsTree] using hD ρ (fun u hu => hu.elim (fun h => by cases h) id)
  | v :: vs, ρ, cont, hD => by
      simp only [queryVarsTree, SigmaDT.depth, List.length_cons]
      have hsub : ∀ (b : Bool) (σ : Restriction n),
          (∀ u, (u ∈ vs ∨ (Function.update ρ v (some b) u).isSome = true) → (σ u).isSome = true) →
          ∀ u, (u ∈ v :: vs ∨ (ρ u).isSome = true) → (σ u).isSome = true := by
        intro b σ hσ u hu
        apply hσ u
        rcases hu with hu' | hu'
        · rcases List.mem_cons.mp hu' with rfl | hu''
          · exact Or.inr (by simp)
          · exact Or.inl hu''
        · by_cases huv : u = v
          · subst huv; exact Or.inr (by simp)
          · exact Or.inr (by simpa [Function.update_of_ne huv] using hu')
      have h0 := queryVarsTree_depth_le D vs (Function.update ρ v (some false)) cont
        (fun σ hσ => hD σ (hsub false σ hσ))
      have h1 := queryVarsTree_depth_le D vs (Function.update ρ v (some true)) cont
        (fun σ hσ => hD σ (hsub true σ hσ))
      omega

private theorem queryVarsTree_eval {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∀ (vs : List (Fin n)) (ρ : Restriction n) (cont : Restriction n → SigmaDT n Bool)
      (x : Fin n → Bool),
      (∀ i b, ρ i = some b → x i = b) →
      (∀ σ : Restriction n, (∀ u, (u ∈ vs ∨ (ρ u).isSome = true) → (σ u).isSome = true) →
        (∀ i b, σ i = some b → x i = b) → (cont σ).eval x = f x) →
      (queryVarsTree vs ρ cont).eval x = f x
  | [], ρ, cont, x, hagree, hcont =>
      hcont ρ (fun _ hu => hu.elim (fun h => by cases h) id) hagree
  | v :: vs, ρ, cont, x, hagree, hcont => by
      have hagree' : ∀ i b, Function.update ρ v (some (x v)) i = some b → x i = b := by
        intro i b hib
        by_cases hiv : i = v
        · subst hiv; simp only [Function.update_self, Option.some.injEq] at hib; exact hib
        · rw [Function.update_of_ne hiv] at hib; exact hagree i b hib
      have hsub : ∀ σ : Restriction n,
          (∀ u, (u ∈ vs ∨ (Function.update ρ v (some (x v)) u).isSome = true) →
            (σ u).isSome = true) →
          ∀ u, (u ∈ v :: vs ∨ (ρ u).isSome = true) → (σ u).isSome = true := by
        intro σ hσ u hu
        apply hσ u
        rcases hu with hu' | hu'
        · rcases List.mem_cons.mp hu' with rfl | hu''
          · exact Or.inr (by simp)
          · exact Or.inl hu''
        · by_cases huv : u = v
          · subst huv; exact Or.inr (by simp)
          · exact Or.inr (by simpa [Function.update_of_ne huv] using hu')
      simp only [queryVarsTree, SigmaDT.eval]
      cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact queryVarsTree_eval f vs (Function.update ρ v (some false)) cont x
          (by simpa [hxv] using hagree')
          (fun σ hσ hag => hcont σ (hsub σ (by simpa [hxv] using hσ)) hag)
      · simp only [↓reduceIte]
        exact queryVarsTree_eval f vs (Function.update ρ v (some true)) cont x
          (by simpa [hxv] using hagree')
          (fun σ hσ hag => hcont σ (hsub σ (by simpa [hxv] using hσ)) hag)

/-- `DT_depth(f) ≤ DNF_width(f) * CNF_width(f)` (Proposition 12 width/depth bound). -/
theorem dtDepth_le_dnfWidth_mul_cnfWidth :
    ∀ (w₂ : Nat) {n : Nat} (w₁ : Nat) (f : (Fin n → Bool) → Bool)
      (F : R21DNF n) (G : R21CNF n),
      (∀ x, F.eval x = f x) → (∀ x, G.eval x = f x) → F.width ≤ w₁ → G.width ≤ w₂ →
      dtDepth f ≤ w₁ * w₂
  | 0, n, w₁, f, F, G, _, hG, _, hw2 => by
      cases G with
      | nil =>
          exact (dtDepth_le (T := .leaf true) (fun x => by rw [← hG x]; rfl)).trans (Nat.zero_le _)
      | cons D Ds =>
          have hDw : D.width = 0 := by
            have := (R21CNF.clause_width_le (G := D :: Ds) List.mem_cons_self).trans hw2
            omega
          have hD0 : ∀ x, D.eval x = false := fun x => by
            simp only [DisjClause.eval, decide_eq_false_iff_not, not_exists]
            intro i b hDi
            have him : i ∈ D.vars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hDi]⟩
            have hc : 0 < D.width := Finset.card_pos.mpr ⟨i, him⟩
            omega
          exact (dtDepth_le (T := .leaf false) fun x => by
            rw [← hG x]; simp [SigmaDT.eval, R21CNF.eval, hD0 x]).trans (Nat.zero_le _)
  | w₂ + 1, n, w₁, f, F, G, hF, hG, hw1, hw2 => by
      cases F with
      | nil =>
          exact (dtDepth_le (T := .leaf false) fun x => by rw [← hF x]; rfl).trans (Nat.zero_le _)
      | cons C Cs =>
          let vs := C.vars.toList
          have hvs_len : vs.length ≤ w₁ := by
            dsimp only [vs]
            rw [Finset.length_toList]
            exact (R21DNF.clause_width_le (F := C :: Cs) List.mem_cons_self).trans hw1
          let f_sub (σ : Restriction n) : (Fin n → Bool) → Bool := fun y => f (fillRestr σ y)
          have hsub : ∀ σ : Restriction n, (∀ v ∈ C.vars, (σ v).isSome = true) →
              ∃ T : SigmaDT n Bool, (∀ y, T.eval y = f_sub σ y) ∧ T.depth ≤ w₁ * w₂ := by
            intro σ hσ_cov
            by_cases hfix : C.fixedTrue σ
            · refine ⟨.leaf true, fun y => ?_, Nat.zero_le _⟩
              dsimp only [f_sub]
              rw [← hF (fillRestr σ y)]
              simp [SigmaDT.eval, R21DNF.eval, C.eval_fillRestr_of_fixedTrue hfix y]
            · have hG_w : (G.restrict σ).width ≤ w₂ := by
                apply R21CNF.width_le_of_forall
                intro D' hD'
                simp only [R21CNF.restrict, List.mem_map, List.mem_filter, Bool.not_eq_true',
                  decide_eq_false_iff_not] at hD'
                obtain ⟨D, ⟨hDG, _⟩, rfl⟩ := hD'
                have hinter : (D.vars ∩ C.vars).Nonempty := by
                  by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty] at hempty
                  let x : Fin n → Bool := fun i =>
                    match C i with
                    | some b => b
                    | none => match D i with | some b => !b | none => false
                  have hCx : C.eval x = true := by
                    rw [Clause.eval_eq_true_iff]
                    intro i b hCi; simp [x, hCi]
                  have hFx : f x = true := by
                    rw [← hF x]; simp [R21DNF.eval, hCx]
                  have hDx : D.eval x = false := by
                    simp only [DisjClause.eval, decide_eq_false_iff_not, not_exists]
                    intro i b ⟨hDi, hxi⟩
                    have hCnone : C i = none := by
                      by_contra hc
                      have hiC : i ∈ C.vars := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        Option.ne_none_iff_isSome.mp hc⟩
                      have hiD : i ∈ D.vars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hDi]⟩
                      have := Finset.mem_inter.mpr ⟨hiD, hiC⟩
                      rw [hempty] at this; exact Finset.notMem_empty _ this
                    simp only [x, hCnone, hDi] at hxi
                    cases b <;> cases hxi
                  have hGx : f x = false := by
                    rw [← hG x]
                    exact Bool.eq_false_iff.mpr fun h => by
                      have h1 := List.all_eq_true.mp h D hDG
                      rw [hDx] at h1; cases h1
                  rw [hFx] at hGx; cases hGx
                obtain ⟨v, hv⟩ := hinter
                obtain ⟨hvD, hvC⟩ := Finset.mem_inter.mp hv
                have hv_some : (σ v).isSome = true := hσ_cov v hvC
                have hsub_vars : (D.restrict σ).vars ⊆ D.vars.erase v := by
                  intro i hi
                  rw [DisjClause.vars, Finset.mem_filter] at hi
                  have hi2 := hi.2
                  dsimp only [DisjClause.restrict] at hi2
                  have hne : i ≠ v := by
                    rintro rfl
                    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv_some
                    rw [hb] at hi2; simp at hi2
                  refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                  cases hσi : σ i with
                  | some _ => rw [hσi] at hi2; simp at hi2
                  | none => rw [hσi] at hi2; exact hi2
                have hD_w := (G.clause_width_le hDG).trans hw2
                have hcard_er : (D.vars.erase v).card = D.width - 1 := by
                  rw [Finset.card_erase_of_mem hvD]; rfl
                have h1 := (Finset.card_le_card hsub_vars).trans_eq hcard_er
                exact h1.trans (by omega)
              have hd_sub := dtDepth_le_dnfWidth_mul_cnfWidth w₂ w₁ (f_sub σ)
                (R21DNF.restrict (C :: Cs) σ) (G.restrict σ)
                (fun y => by rw [R21DNF.eval_restrict, hF])
                (fun y => by rw [R21CNF.eval_restrict, hG])
                ((R21DNF.width_restrict_le (C :: Cs) σ).trans hw1)
                hG_w
              obtain ⟨T, hT, hTd, _⟩ := exists_minimal_depth_dt (f_sub σ)
              exact ⟨T, hT, hTd.le.trans hd_sub⟩
          let cont : Restriction n → SigmaDT n Bool := fun σ =>
            if h : ∀ v ∈ C.vars, (σ v).isSome = true then Classical.choose (hsub σ h)
            else .leaf false
          let T_full := queryVarsTree vs emptyRestr cont
          have hdep_full : T_full.depth ≤ w₁ * (w₂ + 1) := by
            have hd := queryVarsTree_depth_le (w₁ * w₂) vs emptyRestr cont fun σ hσ => by
              have hcov : ∀ v ∈ C.vars, (σ v).isSome = true := fun v hv =>
                hσ v (Or.inl (Finset.mem_toList.mpr hv))
              dsimp only [cont]
              split_ifs
              exact (Classical.choose_spec (hsub σ hcov)).2
            have hmul : w₁ + w₁ * w₂ = w₁ * (w₂ + 1) := by ring
            dsimp only [T_full]
            omega
          refine (dtDepth_le (T := T_full) fun x => ?_).trans hdep_full
          dsimp only [T_full]
          refine queryVarsTree_eval f vs emptyRestr cont x (fun _ _ h => by cases h)
            fun σ hσ hagree => ?_
          have hcov : ∀ v ∈ C.vars, (σ v).isSome = true := fun v hv =>
            hσ v (Or.inl (Finset.mem_toList.mpr hv))
          dsimp only [cont]
          split_ifs
          rw [(Classical.choose_spec (hsub σ hcov)).1 x]
          dsimp only [f_sub]
          have hfill : fillRestr σ x = x := by
            funext i
            cases hσi : σ i with
            | none => simp [fillRestr, hσi]
            | some b => simp [fillRestr, hσi, hagree i b hσi]
          rw [hfill]

/-- **Proposition 12 (Width/Depth Hierarchy, Rossman 2021):**
For every Boolean function `f : (Fin n → Bool) → Bool`:
- `0 ≤ DL_width(f) ≤ min(DNF_width(f), CNF_width(f)) ≤ DT_depth(f) ≤ DNF_width(f) · CNF_width(f)`;
- `⌈log₂(DT(f))⌉ ≤ DT_depth(f)`. -/
theorem rossman21_prop12_width_depth_hierarchy {n : Nat} (f : (Fin n → Bool) → Bool) :
    dlWidth f ≤ min (dnfWidth f) (cnfWidth f) ∧
      min (dnfWidth f) (cnfWidth f) ≤ dtDepth f ∧
      dtDepth f ≤ dnfWidth f * cnfWidth f ∧
      Nat.clog 2 (dtSize f) ≤ dtDepth f := by
  have hdl_dnf : dlWidth f ≤ dnfWidth f := by
    obtain ⟨F, hF, hw⟩ := exists_minimal_width_dnf f
    refine (dlWidth_le (L := dnfToDL F true) fun x => ?_).trans ?_
    · rw [dnfToDL_eval, hF x]; cases f x <;> rfl
    · rw [(dnfToDL_size_width F true).2, hw]
  have hdl_cnf : dlWidth f ≤ cnfWidth f := by
    obtain ⟨F, hF, hw⟩ := exists_minimal_width_dnf (fun x => !f x)
    refine (dlWidth_le (L := dnfToDL F false) fun x => ?_).trans ?_
    · rw [dnfToDL_eval, hF x]; cases f x <;> rfl
    · rw [(dnfToDL_size_width F false).2, hw, cnfWidth_eq_dnfWidth_not]
  have h1 : dlWidth f ≤ min (dnfWidth f) (cnfWidth f) := le_min hdl_dnf hdl_cnf
  have h2 : min (dnfWidth f) (cnfWidth f) ≤ dtDepth f := by
    obtain ⟨T, hT, hdep, hnd⟩ := exists_minimal_depth_dt f
    have ht := dtBoolToDNF_spec true T Clause.top hnd (fun _ _ => rfl)
    have hdw : dnfWidth f ≤ T.depth := by
      refine (dnfWidth_le (F := dtBoolToDNF true T Clause.top) fun x => ?_).trans ?_
      · apply Bool.eq_iff_iff.mpr
        have := ht.2.2.1 x (Clause.eval_top x)
        rw [hT x] at this
        simpa using this
      · apply R21DNF.width_le_of_forall
        intro C hC
        simpa using ht.2.1 C hC
    exact (min_le_left _ _).trans (hdw.trans hdep.le)
  have h3 : dtDepth f ≤ dnfWidth f * cnfWidth f := by
    obtain ⟨F, hF, hw1⟩ := exists_minimal_width_dnf f
    obtain ⟨G, hG, hw2⟩ := exists_minimal_width_cnf f
    exact dtDepth_le_dnfWidth_mul_cnfWidth (cnfWidth f) (dnfWidth f) f F G hF hG hw1.le hw2.le
  have h4 : Nat.clog 2 (dtSize f) ≤ dtDepth f := by
    obtain ⟨T, hT, hdep, _⟩ := exists_minimal_depth_dt f
    have hsz : dtSize f ≤ 2 ^ dtDepth f := (dtSize_le hT).trans (by rw [← hdep]; exact T.size_le_two_pow_depth)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hsz
  exact ⟨h1, h2, h3, h4⟩

/-! ## Section 3: Useful Indices `U(ρ)`, Restriction `L ↾ ρ`, Augmentation `ρ^{(ℓ)}`, and Eq. `(3)` -/

/-- The set `U(ρ) ⊆ Fin L.size` of useful indices of decision list `L` under restriction `ρ`:
indices `ℓ` that are the first satisfied clause for some total input `x` consistent with `ρ`. -/
noncomputable def usefulIndices {n : Nat} {Out : Type} (L : DecisionList n Out)
    (ρ : Restriction n) : Finset (Fin L.size) :=
  letI := Classical.decPred (fun ℓ : Fin L.size => ∃ y : Fin n → Bool, L.firstSatIdx (fillRestr ρ y) = ℓ)
  Finset.univ.filter (fun ℓ : Fin L.size => ∃ y : Fin n → Bool, L.firstSatIdx (fillRestr ρ y) = ℓ)

/-- Membership characterization for `usefulIndices L ρ`. -/
theorem mem_usefulIndices {n : Nat} {Out : Type} (L : DecisionList n Out) (ρ : Restriction n)
    (ℓ : Fin L.size) :
    ℓ ∈ usefulIndices L ρ ↔ ∃ y : Fin n → Bool, L.firstSatIdx (fillRestr ρ y) = ℓ := by
  simp [usefulIndices]

/-- `usefulIndices L ρ` is always nonempty (`1 ≤ |U(ρ)|`). -/
theorem usefulIndices_nonempty {n : Nat} {Out : Type} (L : DecisionList n Out)
    (ρ : Restriction n) : (usefulIndices L ρ).Nonempty :=
  ⟨L.firstSatIdx (fillRestr ρ (fun _ => false)), (mem_usefulIndices L ρ _).mpr ⟨_, rfl⟩⟩

/-- Largest useful index `max(U(ρ))`. -/
noncomputable def maxUseful {n : Nat} {Out : Type} (L : DecisionList n Out)
    (ρ : Restriction n) : Fin L.size :=
  (usefulIndices L ρ).max' (usefulIndices_nonempty L ρ)

/-- `maxUseful L ρ ∈ usefulIndices L ρ`, and every `ℓ ∈ U(ρ)` satisfies `ℓ ≤ maxUseful L ρ`. -/
theorem maxUseful_spec {n : Nat} {Out : Type} (L : DecisionList n Out) (ρ : Restriction n) :
    maxUseful L ρ ∈ usefulIndices L ρ ∧
      ∀ ℓ ∈ usefulIndices L ρ, ℓ ≤ maxUseful L ρ :=
  ⟨Finset.max'_mem _ _, fun _ h => Finset.le_max' _ _ h⟩

/-- Any clause with index in `usefulIndices L ρ` is consistent with `ρ`. -/
theorem consistent_of_mem_usefulIndices {n : Nat} {Out : Type} {L : DecisionList n Out}
    {ρ : Restriction n} {ℓ : Fin L.size} (hℓ : ℓ ∈ usefulIndices L ρ) :
    (L.entries[ℓ]).clause.consistent ρ := by
  obtain ⟨y, hy⟩ := (mem_usefulIndices L ρ ℓ).mp hℓ
  by_contra hnc
  have hf := (L.entries[ℓ]).clause.eval_fillRestr_false_of_not_consistent hnc y
  have hs := (L.firstSatIdx_spec (fillRestr ρ y)).1
  rw [hy] at hs
  rw [hf] at hs; cases hs

/-- Restricted decision list `L ↾ ρ` retaining only useful indices `ℓ ∈ U(ρ)` with
clauses `(C_ℓ ↾ ρ)`. -/
noncomputable def restrictDL {n : Nat} {Out : Type} (L : DecisionList n Out)
    (ρ : Restriction n) : DecisionList n Out :=
  let kept := (List.finRange L.size).filter (fun ℓ => decide (ℓ ∈ usefulIndices L ρ))
  let fMap : Fin L.size → DLClause n Out := fun ℓ' =>
    DLClause.mk ((L.entries[ℓ']).clause.restrict ρ) (L.entries[ℓ']).out
  let es := kept.map fMap
  ⟨es, fun y => by
    let ℓ := L.firstSatIdx (fillRestr ρ y)
    have hℓ : ℓ ∈ usefulIndices L ρ := (mem_usefulIndices L ρ ℓ).mpr ⟨y, rfl⟩
    have hkept : ℓ ∈ kept := List.mem_filter.mpr ⟨List.mem_finRange ℓ, decide_eq_true hℓ⟩
    refine ⟨fMap ℓ, List.mem_map_of_mem hkept, ?_⟩
    dsimp only [fMap]
    rw [Clause.eval_restrict_of_consistent (consistent_of_mem_usefulIndices hℓ)]
    exact (L.firstSatIdx_spec (fillRestr ρ y)).1⟩

/-- Exact size `(L ↾ ρ).size = |U(ρ)|`. -/
theorem restrictDL_size {n : Nat} {Out : Type} (L : DecisionList n Out) (ρ : Restriction n) :
    (restrictDL L ρ).size = (usefulIndices L ρ).card := by
  change (restrictDL L ρ).entries.length = (usefulIndices L ρ).card
  dsimp only [restrictDL]
  rw [List.length_map]
  let p : Fin L.size → Bool := fun ℓ => decide (ℓ ∈ usefulIndices L ρ)
  have hnodup : ((List.finRange L.size).filter p).Nodup :=
    (List.nodup_finRange L.size).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext ℓ
  simp [p]

private theorem restrictDL_getElem {n : Nat} {Out : Type} (L : DecisionList n Out)
    (ρ : Restriction n) (i : Fin (restrictDL L ρ).size) :
    let kept := (List.finRange L.size).filter (fun ℓ => decide (ℓ ∈ usefulIndices L ρ))
    ∃ hi : i.val < kept.length,
      (restrictDL L ρ).entries[i] =
        DLClause.mk ((L.entries[kept[i.val]]).clause.restrict ρ) (L.entries[kept[i.val]]).out := by
  intro kept
  have hlen : (restrictDL L ρ).entries.length = kept.length := by simp [restrictDL, kept]
  have hilt : i.val < kept.length := i.isLt.trans_eq hlen
  refine ⟨hilt, ?_⟩
  change ((kept.map (fun ℓ => DLClause.mk ((L.entries[ℓ]).clause.restrict ρ) (L.entries[ℓ]).out))[i.val]'(by
    rw [List.length_map]; exact hilt)) = _
  rw [List.getElem_map]

/-- `(L ↾ ρ).eval y = L.eval (fillRestr ρ y)` for every input `y`. -/
theorem restrictDL_eval {n : Nat} {Out : Type} (L : DecisionList n Out) (ρ : Restriction n)
    (y : Fin n → Bool) : (restrictDL L ρ).eval y = L.eval (fillRestr ρ y) := by
  let L' := restrictDL L ρ
  have hspec := L'.firstSatIdx_spec y
  let i := L'.firstSatIdx y
  let kept := (List.finRange L.size).filter (fun ℓ => decide (ℓ ∈ usefulIndices L ρ))
  have hlen : L'.entries.length = kept.length := by simp [L', restrictDL, kept]
  let ℓ := kept[i.val]'(by rw [← hlen]; exact i.isLt)
  have hℓ_mem : ℓ ∈ usefulIndices L ρ := by
    have := List.getElem_mem (i.isLt.trans_eq hlen)
    simpa [kept] using (List.mem_filter.mp this).2
  have hsat_ℓ : (L.entries[ℓ]).clause.eval (fillRestr ρ y) = true := by
    obtain ⟨_, hget⟩ := restrictDL_getElem L ρ i
    have hs : (restrictDL L ρ).entries[i].clause.eval y = true := hspec.1
    rw [hget] at hs
    rwa [Clause.eval_restrict_of_consistent (consistent_of_mem_usefulIndices hℓ_mem)] at hs
  have hprev_ℓ : ∀ j : Fin L.size, j < ℓ →
      (L.entries[j]).clause.eval (fillRestr ρ y) = false := by
    intro j hj
    by_cases hj_mem : j ∈ usefulIndices L ρ
    · have hj_kept : j ∈ kept := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj_mem⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hj_kept
      have hidx_lt_i : idx < i.val := by
        by_contra hge
        have hge' : i.val ≤ idx := Nat.le_of_not_lt hge
        have hsorted : (List.finRange L.size).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro _ _ _ _ hab; simpa using hab
        have hkept_sorted : kept.Pairwise (· < ·) := hsorted.filter _
        rcases eq_or_lt_of_le hge' with heq | hlt
        · subst heq
          have hj' : j < kept[i.val] := hj
          rw [hidx_eq] at hj'; exact lt_irrefl _ hj'
        · have := List.pairwise_iff_getElem.mp hkept_sorted i.val idx (by rw [← hlen]; exact i.isLt) hidx_lt hlt
          rw [hidx_eq] at this; exact absurd (lt_trans this hj) (lt_irrefl _)
      let jIdx : Fin (restrictDL L ρ).size := ⟨idx, hidx_lt.trans_eq hlen.symm⟩
      obtain ⟨_, hgetj⟩ := restrictDL_getElem L ρ jIdx
      have hprev : (restrictDL L ρ).entries[jIdx].clause.eval y = false := hspec.2.2 jIdx hidx_lt_i
      rw [hgetj] at hprev
      have hjIdx_eq : kept[jIdx.val] = j := hidx_eq
      rw [hjIdx_eq] at hprev
      rwa [Clause.eval_restrict_of_consistent (consistent_of_mem_usefulIndices hj_mem)] at hprev
    · by_contra hne
      have hj_sat : (L.entries[j]).clause.eval (fillRestr ρ y) = true :=
        Bool.eq_true_of_not_eq_false hne
      let j₀ := L.firstSatIdx (fillRestr ρ y)
      have hj₀_le : j₀ ≤ j := by
        by_contra hgt
        have hlt : j < j₀ := Nat.lt_of_not_le hgt
        have hf := (L.firstSatIdx_spec (fillRestr ρ y)).2.2 j hlt
        rw [hj_sat] at hf; cases hf
      have hj₀_mem : j₀ ∈ usefulIndices L ρ := (mem_usefulIndices L ρ j₀).mpr ⟨y, rfl⟩
      rcases eq_or_lt_of_le hj₀_le with rfl | hj₀_lt
      · exact hj_mem hj₀_mem
      · exact absurd (L.firstSatIdx_spec (fillRestr ρ y)).1 (by
          have hj₀_kept : j₀ ∈ kept := List.mem_filter.mpr ⟨List.mem_finRange j₀, decide_eq_true hj₀_mem⟩
          obtain ⟨idx0, hidx0_lt, hidx0_eq⟩ := List.mem_iff_getElem.mp hj₀_kept
          have hsorted : (List.finRange L.size).Pairwise (· < ·) := by
            rw [List.pairwise_iff_getElem]
            intro _ _ _ _ hab; simpa using hab
          have hkept_sorted : kept.Pairwise (· < ·) := hsorted.filter _
          have hidx0_lt_i : idx0 < i.val := by
            by_contra hge
            have hge' : i.val ≤ idx0 := Nat.le_of_not_lt hge
            rcases eq_or_lt_of_le hge' with heq | hlt
            · subst heq
              have heq2 : j₀ = ℓ := hidx0_eq.symm
              omega
            · have := List.pairwise_iff_getElem.mp hkept_sorted i.val idx0
                (by rw [← hlen]; exact i.isLt) hidx0_lt hlt
              rw [hidx0_eq] at this; omega
          let j0Idx : Fin (restrictDL L ρ).size := ⟨idx0, hidx0_lt.trans_eq hlen.symm⟩
          obtain ⟨_, hget0⟩ := restrictDL_getElem L ρ j0Idx
          have hprev0 : (restrictDL L ρ).entries[j0Idx].clause.eval y = false := hspec.2.2 j0Idx hidx0_lt_i
          rw [hget0] at hprev0
          have hj0_eq : kept[j0Idx.val] = j₀ := hidx0_eq
          rw [hj0_eq] at hprev0
          rw [Clause.eval_restrict_of_consistent (consistent_of_mem_usefulIndices hj₀_mem)] at hprev0
          rw [hprev0]; decide)
  have hfirst_eq : L.firstSatIdx (fillRestr ρ y) = ℓ :=
    (L.firstSatIdx_eq_iff (fillRestr ρ y) ℓ).mpr ⟨hsat_ℓ, hprev_ℓ⟩
  have hout : L'.eval y = (L.entries[ℓ]).out := by
    obtain ⟨_, hget⟩ := restrictDL_getElem L ρ i
    have hs := hspec.2.1
    change (restrictDL L ρ).entries[i].out = L'.eval y at hs
    rw [hget] at hs
    exact hs.symm
  rw [hout, ← hfirst_eq, (L.firstSatIdx_spec (fillRestr ρ y)).2.1]

/-- **Eq. (1) (Rossman 2021):** `DL(f ↾ ρ) ≤ |U(ρ)|` for any decision list `L` computing `f`. -/
theorem dlSize_restrict_le_usefulIndices {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out}
    {L : DecisionList n Out} (hL : ∀ x, L.eval x = f x) (ρ : Restriction n) :
    dlSize (fun y => f (fillRestr ρ y)) ≤ (usefulIndices L ρ).card :=
  (dlSize_le fun y => by rw [restrictDL_eval, hL]).trans_eq (restrictDL_size L ρ)

/-- Restricting an orthogonal decision list preserves orthogonality (`ODL`). -/
theorem restrictDL_isOrthogonal {n : Nat} {Out : Type} {L : DecisionList n Out}
    (hO : L.IsOrthogonal) (ρ : Restriction n) : (restrictDL L ρ).IsOrthogonal := by
  intro y i j hi hj
  let kept := (List.finRange L.size).filter (fun ℓ => decide (ℓ ∈ usefulIndices L ρ))
  have hlen : (restrictDL L ρ).entries.length = kept.length := by simp [restrictDL, kept]
  have hilt : i.val < kept.length := i.isLt.trans_eq hlen
  have hjlt : j.val < kept.length := j.isLt.trans_eq hlen
  have hi_mem : kept[i.val] ∈ usefulIndices L ρ := by
    simpa [kept] using (List.mem_filter.mp (List.getElem_mem hilt)).2
  have hj_mem : kept[j.val] ∈ usefulIndices L ρ := by
    simpa [kept] using (List.mem_filter.mp (List.getElem_mem hjlt)).2
  obtain ⟨_, hgeti⟩ := restrictDL_getElem L ρ i
  obtain ⟨_, hgetj⟩ := restrictDL_getElem L ρ j
  rw [hgeti] at hi
  rw [hgetj] at hj
  rw [Clause.eval_restrict_of_consistent (consistent_of_mem_usefulIndices hi_mem)] at hi
  rw [Clause.eval_restrict_of_consistent (consistent_of_mem_usefulIndices hj_mem)] at hj
  have heq := hO (fillRestr ρ y) (kept[i.val]) (kept[j.val]) hi hj
  have hsorted : kept.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ hab => by simpa using hab).filter _
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji
  · have hlt := List.pairwise_iff_getElem.mp hsorted i.val j.val hilt hjlt hij
    rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
  · exact Fin.ext hij
  · have hlt := List.pairwise_iff_getElem.mp hsorted j.val i.val hjlt hilt hji
    rw [heq] at hlt; exact absurd hlt (lt_irrefl _)

/-- Restricting a weakly orthogonal decision list preserves weak orthogonality (`wODL`). -/
theorem restrictDL_isWeaklyOrthogonal {n : Nat} {Out : Type} {L : DecisionList n Out}
    (hW : L.IsWeaklyOrthogonal) (ρ : Restriction n) :
    (restrictDL L ρ).IsWeaklyOrthogonal := by
  intro y i j hi_last hj_last hi hj
  let kept := (List.finRange L.size).filter (fun ℓ => decide (ℓ ∈ usefulIndices L ρ))
  have hlen : (restrictDL L ρ).entries.length = kept.length := by simp [restrictDL, kept]
  have hilt : i.val < kept.length := i.isLt.trans_eq hlen
  have hjlt : j.val < kept.length := j.isLt.trans_eq hlen
  have hi_lt_sz : i.val + 1 < kept.length := by simpa [DecisionList.size, hlen] using hi_last
  have hj_lt_sz : j.val + 1 < kept.length := by simpa [DecisionList.size, hlen] using hj_last
  have hsorted : kept.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ hab => by simpa using hab).filter _
  have hlast_idx : (kept[kept.length - 1]'(by omega)).val < L.size := Fin.isLt _
  have hi_not_last : (kept[i.val]).val + 1 < L.size := by
    have hlt : (kept[i.val]).val < (kept[kept.length - 1]'(by omega)).val :=
      List.pairwise_iff_getElem.mp hsorted i.val (kept.length - 1) hilt (by omega) (by omega)
    omega
  have hj_not_last : (kept[j.val]).val + 1 < L.size := by
    have hlt : (kept[j.val]).val < (kept[kept.length - 1]'(by omega)).val :=
      List.pairwise_iff_getElem.mp hsorted j.val (kept.length - 1) hjlt (by omega) (by omega)
    omega
  have hi_mem : kept[i.val] ∈ usefulIndices L ρ := by
    simpa [kept] using (List.mem_filter.mp (List.getElem_mem hilt)).2
  have hj_mem : kept[j.val] ∈ usefulIndices L ρ := by
    simpa [kept] using (List.mem_filter.mp (List.getElem_mem hjlt)).2
  obtain ⟨_, hgeti⟩ := restrictDL_getElem L ρ i
  obtain ⟨_, hgetj⟩ := restrictDL_getElem L ρ j
  rw [hgeti] at hi
  rw [hgetj] at hj
  rw [Clause.eval_restrict_of_consistent (consistent_of_mem_usefulIndices hi_mem)] at hi
  rw [Clause.eval_restrict_of_consistent (consistent_of_mem_usefulIndices hj_mem)] at hj
  have heq := hW (fillRestr ρ y) (kept[i.val]) (kept[j.val]) hi_not_last hj_not_last hi hj
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji
  · have hlt := List.pairwise_iff_getElem.mp hsorted i.val j.val hilt hjlt hij
    rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
  · exact Fin.ext hij
  · have hlt := List.pairwise_iff_getElem.mp hsorted j.val i.val hjlt hilt hji
    rw [heq] at hlt; exact absurd hlt (lt_irrefl _)

/-- `ODL(f ↾ ρ) ≤ |U(ρ)|` for any orthogonal decision list `L` computing `f`. -/
theorem odlSize_restrict_le_usefulIndices {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out}
    {L : DecisionList n Out} (hO : L.IsOrthogonal) (hL : ∀ x, L.eval x = f x) (ρ : Restriction n) :
    odlSize (fun y => f (fillRestr ρ y)) ≤ (usefulIndices L ρ).card :=
  (odlSize_le (restrictDL_isOrthogonal hO ρ) fun y => by rw [restrictDL_eval, hL]).trans_eq
    (restrictDL_size L ρ)

/-- `wODL(f ↾ ρ) ≤ |U(ρ)|` for any weakly orthogonal decision list `L` computing `f`. -/
theorem wodlSize_restrict_le_usefulIndices {n : Nat} {Out : Type} {f : (Fin n → Bool) → Out}
    {L : DecisionList n Out} (hW : L.IsWeaklyOrthogonal) (hL : ∀ x, L.eval x = f x)
    (ρ : Restriction n) :
    wodlSize (fun y => f (fillRestr ρ y)) ≤ (usefulIndices L ρ).card :=
  (wodlSize_le (restrictDL_isWeaklyOrthogonal hW ρ) fun y => by rw [restrictDL_eval, hL]).trans_eq
    (restrictDL_size L ρ)

/-- Clause augmentation `ρ^{(ℓ)}` (Section 3.2): fixes every variable in `C_ℓ` to its
satisfying bit while keeping all bits already fixed by `ρ`. -/
def augmentRestr {n : Nat} (ρ : Restriction n) (C : Clause n) : Restriction n :=
  fun i => (ρ i).or (C i)

/-- If `C` is consistent with `ρ`, then `C` is fixed identically `true` under `augmentRestr ρ C`. -/
theorem clause_fixedTrue_augmentRestr {n : Nat} {ρ : Restriction n} {C : Clause n}
    (hcons : C.consistent ρ) : C.fixedTrue (augmentRestr ρ C) := by
  intro i b hCi
  cases hρ : ρ i with
  | none => simp [augmentRestr, hρ, hCi]
  | some a =>
      have hab : a = b := hcons i a b hρ hCi
      subst hab; simp [augmentRestr, hρ]

/-- **Repaired `[R21-E2]` Membership:** If `ℓ ∈ U(ρ)`, then `ℓ ∈ U(ρ^{(ℓ)})`. -/
theorem usefulIndices_augmentRestr_mem {n : Nat} {Out : Type} {L : DecisionList n Out}
    {ρ : Restriction n} {ℓ : Fin L.size} (hℓ : ℓ ∈ usefulIndices L ρ) :
    ℓ ∈ usefulIndices L (augmentRestr ρ (L.entries[ℓ]).clause) := by
  obtain ⟨y, hy⟩ := (mem_usefulIndices L ρ ℓ).mp hℓ
  let C := (L.entries[ℓ]).clause
  let x := fillRestr ρ y
  have hCx : C.eval x = true := by
    have hs := (L.firstSatIdx_spec x).1
    rwa [hy] at hs
  have hfill : fillRestr (augmentRestr ρ C) x = x := by
    funext i
    cases hρ : ρ i with
    | none =>
        cases hC : C i with
        | none => simp [fillRestr, augmentRestr, hρ, hC]
        | some b =>
            have hxb : x i = b := (decide_eq_true_eq.mp hCx) i b hC
            simp [fillRestr, augmentRestr, hρ, hC, hxb]
    | some a => simp [fillRestr, augmentRestr, hρ, x]
  exact (mem_usefulIndices L (augmentRestr ρ C) ℓ).mpr ⟨x, by simpa [hfill] using hy⟩

/-- **Repaired `[R21-E2]` Inclusion:** If `ℓ ∈ U(ρ)`, then `U(ρ^{(ℓ)}) ⊆ U(ρ) ∩ [ℓ]`. -/
theorem usefulIndices_augmentRestr_subset {n : Nat} {Out : Type} {L : DecisionList n Out}
    {ρ : Restriction n} {ℓ : Fin L.size} (hℓ : ℓ ∈ usefulIndices L ρ)
    {j : Fin L.size} (hj : j ∈ usefulIndices L (augmentRestr ρ (L.entries[ℓ]).clause)) :
    j ∈ usefulIndices L ρ ∧ j ≤ ℓ := by
  let C := (L.entries[ℓ]).clause
  obtain ⟨y, hy⟩ := (mem_usefulIndices L (augmentRestr ρ C) j).mp hj
  let x := fillRestr (augmentRestr ρ C) y
  have hfill_ρ : fillRestr ρ x = x := by
    funext i
    cases hρ : ρ i with
    | none => simp [fillRestr, hρ]
    | some a => simp [fillRestr, augmentRestr, hρ, x]
  have hj_ρ : j ∈ usefulIndices L ρ :=
    (mem_usefulIndices L ρ j).mpr ⟨x, by simpa [hfill_ρ] using hy⟩
  have hfix : C.fixedTrue (augmentRestr ρ C) :=
    clause_fixedTrue_augmentRestr (consistent_of_mem_usefulIndices hℓ)
  have hCx : C.eval x = true := C.eval_fillRestr_of_fixedTrue hfix y
  have hj_le : j ≤ ℓ := by
    by_contra hgt
    have hlt : ℓ < j := Nat.lt_of_not_le hgt
    have hprev := (L.firstSatIdx_spec x).2.2 ℓ (hy ▸ hlt)
    rw [hCx] at hprev; cases hprev
  exact ⟨hj_ρ, hj_le⟩

/-- Repaired Eq. `(4)` (Rossman 2021) with zero external citations:
for `ℓ ∈ U(ρ)`, `max(U(ρ^{(ℓ)})) = ℓ` and `C_ℓ ↾ ρ^{(ℓ)} ≡ 1`. -/
theorem maxUseful_augmentRestr_eq {n : Nat} {Out : Type} {L : DecisionList n Out}
    {ρ : Restriction n} {ℓ : Fin L.size} (hℓ : ℓ ∈ usefulIndices L ρ) :
    maxUseful L (augmentRestr ρ (L.entries[ℓ]).clause) = ℓ ∧
      (L.entries[ℓ]).clause.fixedTrue (augmentRestr ρ (L.entries[ℓ]).clause) := by
  let σ := augmentRestr ρ (L.entries[ℓ]).clause
  have hmem := usefulIndices_augmentRestr_mem hℓ
  have hspec := maxUseful_spec L σ
  have h1 : ℓ ≤ maxUseful L σ := hspec.2 ℓ hmem
  have h2 : maxUseful L σ ≤ ℓ := (usefulIndices_augmentRestr_subset hℓ hspec.1).2
  exact ⟨le_antisymm h2 h1, clause_fixedTrue_augmentRestr (consistent_of_mem_usefulIndices hℓ)⟩

/-- Trace pair `(ρ^{(ℓ)}, Stars(ρ) ∩ Vars(C_ℓ))` recovering `ρ` injectively. -/
def augTrace {n : Nat} {Out : Type} (L : DecisionList n Out) (ρ : Restriction n)
    (ℓ : Fin L.size) : Restriction n × Finset (Fin n) :=
  (augmentRestr ρ (L.entries[ℓ]).clause, aliveSet ρ ∩ (L.entries[ℓ]).clause.vars)

/-- **Strict Injectivity (`0` LWZ '20):** If `ℓ ∈ U(ρ₁)` and `ℓ ∈ U(ρ₂)` and
`augTrace L ρ₁ ℓ = augTrace L ρ₂ ℓ`, then `ρ₁ = ρ₂`. -/
theorem augTrace_injective {n : Nat} {Out : Type} {L : DecisionList n Out}
    {ρ₁ ρ₂ : Restriction n} {ℓ : Fin L.size}
    (h1 : ℓ ∈ usefulIndices L ρ₁) (h2 : ℓ ∈ usefulIndices L ρ₂)
    (heq : augTrace L ρ₁ ℓ = augTrace L ρ₂ ℓ) : ρ₁ = ρ₂ := by
  let C := (L.entries[ℓ]).clause
  have hσ : augmentRestr ρ₁ C = augmentRestr ρ₂ C := congrArg Prod.fst heq
  have hS : aliveSet ρ₁ ∩ C.vars = aliveSet ρ₂ ∩ C.vars := congrArg Prod.snd heq
  have hfix1 : C.fixedTrue (augmentRestr ρ₁ C) :=
    clause_fixedTrue_augmentRestr (consistent_of_mem_usefulIndices h1)
  have hfix2 : C.fixedTrue (augmentRestr ρ₂ C) :=
    clause_fixedTrue_augmentRestr (consistent_of_mem_usefulIndices h2)
  funext i
  by_cases hiC : i ∈ C.vars
  · by_cases hiS : i ∈ aliveSet ρ₁ ∩ C.vars
    · have hi1 : ρ₁ i = none := (Finset.mem_filter.mp (Finset.mem_inter.mp hiS).1).2
      have hi2 : ρ₂ i = none := by
        rw [hS] at hiS
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hiS).1).2
      rw [hi1, hi2]
    · have hi1_some : ρ₁ i ≠ none := fun hnone =>
        hiS (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩, hiC⟩)
      have hi2_some : ρ₂ i ≠ none := fun hnone => by
        have hmem : i ∈ aliveSet ρ₂ ∩ C.vars :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩, hiC⟩
        rw [← hS] at hmem
        exact hiS hmem
      cases hρ1 : ρ₁ i with
      | none => exact absurd hρ1 hi1_some
      | some a₁ =>
          cases hρ2 : ρ₂ i with
          | none => exact absurd hρ2 hi2_some
          | some a₂ =>
              have hi_aug := congrFun hσ i
              simp only [augmentRestr, hρ1, hρ2, Option.some_or] at hi_aug
              exact hi_aug
  · have hCnone : C i = none := by
      cases hC : C i with
      | none => rfl
      | some b =>
          exfalso; apply hiC
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hC]⟩
    have hi_aug := congrFun hσ i
    simpa [augmentRestr, hCnone] using hi_aug

/-- **Eq. (3) (Rossman 2021, Exact Weight Identity):**
For any clause `C` consistent with `ρ`, letting `s = |Stars(ρ) ∩ Vars(C)|`,
`P[R_p = ρ] · ((1 - p)/2)^s = P[R_p = augmentRestr ρ C] · p^s`,
and for `p < 1`, `P[R_p = ρ] = (2p / (1 - p))^s · P[R_p = augmentRestr ρ C]`. -/
theorem restrWeight_augmentRestr {n : Nat} (p : ℝ) (ρ : Restriction n) (C : Clause n)
    (_hcons : C.consistent ρ) :
    let s := (aliveSet ρ ∩ C.vars).card
    restrWeight p ρ * ((1 - p) / 2) ^ s = restrWeight p (augmentRestr ρ C) * p ^ s := by
  intro s
  let S := aliveSet ρ ∩ C.vars
  have hcoord : ∀ i : Fin n,
      (coordWeight p (ρ i) * (if i ∈ S then (1 - p) / 2 else 1)) =
        coordWeight p (augmentRestr ρ C i) * (if i ∈ S then p else 1) := by
    intro i
    by_cases hiS : i ∈ S
    · obtain ⟨hi_alive, hi_vars⟩ := Finset.mem_inter.mp hiS
      have hρi : ρ i = none := (Finset.mem_filter.mp hi_alive).2
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi_vars).2
      simp [hiS, augmentRestr, hρi, hb, coordWeight]; ring
    · have heq : augmentRestr ρ C i = ρ i := by
        cases hρi : ρ i with
        | some a => simp [augmentRestr, hρi]
        | none =>
            have hCnone : C i = none := by
              cases hCi : C i with
              | none => rfl
              | some b =>
                  exfalso; apply hiS
                  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρi⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hCi]⟩⟩
            simp [augmentRestr, hρi, hCnone]
      simp [hiS, heq]
  have hpow1 : ((1 - p) / 2) ^ s = ∏ i : Fin n, (if i ∈ S then (1 - p) / 2 else 1) := by
    dsimp only [s]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    have ha : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ S),
        (if i ∈ S then (1 - p) / 2 else 1) = ((1 - p) / 2) ^ S.card := by
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [hfilt, ← Finset.prod_const]
      apply Finset.prod_congr rfl; intro i hi; simp [hi]
    have hb : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬i ∈ S),
        (if i ∈ S then (1 - p) / 2 else 1) = 1 := by
      apply Finset.prod_eq_one; intro i hi; simp [(Finset.mem_filter.mp hi).2]
    rw [ha, hb, mul_one]
  have hpow2 : p ^ s = ∏ i : Fin n, (if i ∈ S then p else 1) := by
    dsimp only [s]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    have ha : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ S),
        (if i ∈ S then p else 1) = p ^ S.card := by
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [hfilt, ← Finset.prod_const]
      apply Finset.prod_congr rfl; intro i hi; simp [hi]
    have hb : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬i ∈ S),
        (if i ∈ S then p else 1) = 1 := by
      apply Finset.prod_eq_one; intro i hi; simp [(Finset.mem_filter.mp hi).2]
    rw [ha, hb, mul_one]
  unfold restrWeight
  rw [hpow1, hpow2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => hcoord i)

/-- **Eq. (3) Division Form (`p < 1`):**
`P[R_p = ρ] = (2p / (1 - p))^{|Stars(ρ) ∩ Vars(C)|} · P[R_p = augmentRestr ρ C]`. -/
theorem restrWeight_augmentRestr_div {n : Nat} {p : ℝ} (hp1 : p < 1) (ρ : Restriction n)
    (C : Clause n) (hcons : C.consistent ρ) :
    let s := (aliveSet ρ ∩ C.vars).card
    restrWeight p ρ = (2 * p / (1 - p)) ^ s * restrWeight p (augmentRestr ρ C) := by
  intro s
  have h := restrWeight_augmentRestr p ρ C hcons
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpow_ne : ((1 - p) / 2) ^ s ≠ 0 := pow_ne_zero s (by linarith)
  have hdiv : (2 * p / (1 - p)) ^ s = p ^ s / ((1 - p) / 2) ^ s := by
    rw [← div_pow]
    congr 1
    field_simp [h1p.ne']
  rw [hdiv]
  calc restrWeight p ρ
      = (restrWeight p ρ * ((1 - p) / 2) ^ s) / ((1 - p) / 2) ^ s := by field_simp [hpow_ne]
    _ = (restrWeight p (augmentRestr ρ C) * p ^ s) / ((1 - p) / 2) ^ s := by rw [h]
    _ = (p ^ s / ((1 - p) / 2) ^ s) * restrWeight p (augmentRestr ρ C) := by ring

/-- **Explicit `[R21-E2]` Counterexample Disproving Printed Equality `U(ρ^{(ℓ)}) = U(ρ) ∩ [ℓ]`:**
On `n = 2`, take `C₀ = x₀ ∧ x₁`, `C₁ = ¬x₀`, `C₂ = ⊤`, `ρ = (*, *)`, and `ℓ = 1` (0-indexed).
Then `0, 1, 2 ∈ U(ρ)` and `1 ∈ U(ρ^{(1)})`, yet `0 ∉ U(ρ^{(1)})` since `ρ^{(1)} = (0, *)`
falsifies `C₀`, refuting `U(ρ^{(ℓ)}) = U(ρ) ∩ [ℓ]`. -/
theorem r21_e2_equality_counterexample :
    let C₀ : Clause 2 := fun i => if i = 0 then some true else some true
    let C₁ : Clause 2 := fun i => if i = 0 then some false else none
    let L : DecisionList 2 Nat :=
      { entries := [⟨C₀, 0⟩, ⟨C₁, 1⟩, ⟨Clause.top, 2⟩]
        tautology := fun x => ⟨⟨Clause.top, 2⟩, by simp, Clause.eval_top x⟩ }
    let ρ : Restriction 2 := emptyRestr
    let ℓ : Fin L.size := ⟨1, by decide⟩
    let σ := augmentRestr ρ (L.entries[ℓ]).clause
    (⟨0, by decide⟩ : Fin L.size) ∈ usefulIndices L ρ ∧
      ℓ ∈ usefulIndices L ρ ∧
      (⟨2, by decide⟩ : Fin L.size) ∈ usefulIndices L ρ ∧
      usefulIndices L σ ≠ usefulIndices L ρ ∩ Finset.univ.filter (fun j => j ≤ ℓ) ∧
      ¬ ((⟨0, by decide⟩ : Fin L.size) ∈ usefulIndices L σ) := by
  dsimp only
  let C₀ : Clause 2 := fun i => if i = 0 then some true else some true
  let C₁ : Clause 2 := fun i => if i = 0 then some false else none
  let L : DecisionList 2 Nat :=
    { entries := [⟨C₀, 0⟩, ⟨C₁, 1⟩, ⟨Clause.top, 2⟩]
      tautology := fun x => ⟨⟨Clause.top, 2⟩, by simp, Clause.eval_top x⟩ }
  let ρ : Restriction 2 := emptyRestr
  let ℓ : Fin L.size := ⟨1, by decide⟩
  let σ := augmentRestr ρ (L.entries[ℓ]).clause
  have h0 : (⟨0, by decide⟩ : Fin L.size) ∈ usefulIndices L ρ := by
    rw [mem_usefulIndices]
    refine ⟨fun _ => true, ?_⟩
    rw [DecisionList.firstSatIdx_eq_iff]
    exact ⟨by decide, fun j hj => by have hlt : j.val < 0 := hj; omega⟩
  have h1 : ℓ ∈ usefulIndices L ρ := by
    rw [mem_usefulIndices]
    refine ⟨fun _ => false, ?_⟩
    rw [DecisionList.firstSatIdx_eq_iff]
    refine ⟨by decide, fun j hj => ?_⟩
    have hlt : j.val < 1 := hj
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hlt)
    subst hj0; decide
  have h2 : (⟨2, by decide⟩ : Fin L.size) ∈ usefulIndices L ρ := by
    rw [mem_usefulIndices]
    refine ⟨fun i => if i = 0 then true else false, ?_⟩
    rw [DecisionList.firstSatIdx_eq_iff]
    refine ⟨by decide, fun j hj => ?_⟩
    have hlt : j.val < 2 := hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt1 | h1
    · have : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hlt1); subst this; decide
    · have : j = ⟨1, by decide⟩ := Fin.ext h1; subst this; decide
  have hnot0 : ¬ ((⟨0, by decide⟩ : Fin L.size) ∈ usefulIndices L σ) := by
    rw [mem_usefulIndices]
    rintro ⟨y, hy⟩
    have hsat := (L.firstSatIdx_spec (fillRestr σ y)).1
    rw [hy] at hsat
    have hσ0 : σ 0 = some false := rfl
    have hx0 : fillRestr σ y 0 = false := by simp [fillRestr, hσ0]
    have hC0 : (L.entries[(⟨0, by decide⟩ : Fin L.size)]).clause.eval (fillRestr σ y) = false := by
      rw [Clause.eval, decide_eq_false_iff_not]
      intro h
      have := h 0 true rfl
      simp [hx0] at this
    rw [hC0] at hsat; cases hsat
  have hne : usefulIndices L σ ≠ usefulIndices L ρ ∩ Finset.univ.filter (fun j => j ≤ ℓ) := by
    intro heq
    apply hnot0
    rw [heq]
    exact Finset.mem_inter.mpr ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  exact ⟨h0, h1, h2, hne, hnot0⟩

end PNP.R21DecisionListUsefulIndicesCore
