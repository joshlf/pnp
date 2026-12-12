/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.MNSW98RoundEliminationCore

/-!
# Discrete Grid Isoperimetry for `EE^t_n` (`ST13`, Lemmas 3–5 & Theorem 3)

This module formalizes Section 3 (Discrete Grid Isoperimetric Inequality) of Mert Sağlam and
Gábor Tardos, *"On the communication complexity of sparse set disjointness and exists-equal
problems"*, *FOCS 2013* (`doi:10.1109/focs.2013.78`, `https://arxiv.org/abs/1304.1217`):

1. **Grid Ideals and Coordinate Down-Shifting (`Lemma 3`, `st13_lemma3_down`):**
   - Defines `GridVec t n := Fin n → Fin t`, normalized measure `muGrid`, `boxOfVec`, `gridProd`,
     one-step down-shift `shiftDownStepSet`, coordinate down-shift `shiftDownCoord`, and cascade
     down-shift `shiftDown`.
   - Proves reachability of `shiftDown K` via finitely many single-step `shiftDownStepSet` moves,
     cardinality preservation, ideal closure (`IsIdeal (shiftDown K)`), and preimage box extraction
     `∃ T ⊆ K, shiftDown T = boxOfVec x`.
2. **Concatenated Hamming-Ball Shifting Inequality (`Lemma 4`, `st13_lemma4_list`):**
   - For any coordinate subset `I`, overlap threshold `M`, discrete concave function `IsConcaveNat f`,
     and set `K ⊆ GridVec t n`, proves `E[f(|B_{I,M}(x) ∩ shiftDown K|)] ≤ E[f(|B_{I,M}(x) ∩ K|)]`
     via an explicit involution pairing on `{a, a - 1}` lines.
3. **Dense-Coordinate Product Extraction & Exact KL-Chernoff Isoperimetry (`Lemma 5` & `Theorem 3`):**
   - Proves `nat_choose_five_mul_lt` (`C(5m, m) < 2^{4m}` via `5^5 < 2^{12}`) and `Lemma 5`
     (`st13_lemma5_find_prod`) with the repaired `t / 2` and `5 ∣ n` threshold.
   - Proves `Theorem 3` (`st13_theorem3_isoperimetry`) with exact `5^{-M}` lower-tail decay via
     `IK10MomentMethodChernoffCore.ik10_chernoff_kl_lower` (`klDiv γ (4γ) ≥ γ ln 5`) and the
     strict subset witness `x'_e ∈ S \ T`.
4. **Finite-Alphabet Shearer Inequality & KL / Entropy Tools (`Lemma 1` & `Lemma 7`):**
   - Proves `st13_lemma1_shearer` over `Fin N → Fin t`, conditional entropy chain rules,
     deterministic-map contraction (`entropy_map_le`), `st13_lemma7_kl_err`, and `entropy_geom_cap`.
-/

set_option autoImplicit false

namespace PNP.ST13DiscreteGridIsoperimetricCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist probEvent expect boolInd
  hitCount subsetProd HasAllSubsetProdBound ik10_chernoff_kl_lower klDiv
  probEvent_mono probEvent_nonneg expect_sum)

/-! ## Section 1: Discrete Grid, Normalized Measure, Ideals, and Down-Shifting -/

section GridShift

/-- A grid vector in `[t]^n` (`Fin n → Fin t`), 0-indexed. -/
abbrev GridVec (t n : Nat) : Type :=
  Fin n → Fin t

/-- Normalized uniform measure `μ(K) = |K| / t^n` of a subset `K ⊆ [t]^n`. -/
noncomputable def muGrid {t n : Nat} (K : Finset (GridVec t n)) : ℝ :=
  (K.card : ℝ) / ((t : ℝ) ^ n)

/-- Coordinate equivalence relation `x ~_i y`: `x` and `y` agree on all coordinates `j ≠ i`. -/
def coordEquiv {t n : Nat} (i : Fin n) (x y : GridVec t n) : Prop :=
  ∀ j : Fin n, j ≠ i → x j = y j

/-- Decidability of coordinate equivalence `coordEquiv`. -/
instance instDecidableCoordEquiv {t n : Nat} (i : Fin n) (x y : GridVec t n) :
    Decidable (coordEquiv i x y) :=
  inferInstanceAs (Decidable (∀ j : Fin n, j ≠ i → x j = y j))

/-- A subset `K ⊆ [t]^n` is an `i`-ideal if it is downward-closed along coordinate `i`. -/
def IsCoordIdeal {t n : Nat} (i : Fin n) (K : Finset (GridVec t n)) : Prop :=
  ∀ x y : GridVec t n, coordEquiv i x y → x i < y i → y ∈ K → x ∈ K

/-- A subset `K ⊆ [t]^n` is an ideal if it is an `i`-ideal for every coordinate `i : Fin n`. -/
def IsIdeal {t n : Nat} (K : Finset (GridVec t n)) : Prop :=
  ∀ i : Fin n, IsCoordIdeal i K

/-- Downward-closed coordinate box `{ y | ∀ i, y i ≤ x i }` below `x : GridVec t n`. -/
def boxOfVec {t n : Nat} (x : GridVec t n) : Finset (GridVec t n) :=
  Finset.univ.filter fun y => ∀ i : Fin n, y i ≤ x i

/-- Generalized Cartesian product box `{ y | ∀ i, y i ∈ sets i }` in `GridVec t n`. -/
def gridProd {t n : Nat} (sets : Fin n → Finset (Fin t)) : Finset (GridVec t n) :=
  Finset.univ.filter fun y => ∀ i : Fin n, y i ∈ sets i

/-- Exact cardinality of a Cartesian product `gridProd sets`. -/
theorem gridProd_card {t n : Nat} (sets : Fin n → Finset (Fin t)) :
    (gridProd sets).card = ∏ i : Fin n, (sets i).card := by
  have heq : gridProd sets = Fintype.piFinset sets := by
    ext y; simp [gridProd, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]

/-- Exact cardinality of `boxOfVec x`: `∏ i, ((x i).val + 1)`. -/
theorem boxOfVec_card {t n : Nat} (x : GridVec t n) :
    (boxOfVec x).card = ∏ i : Fin n, ((x i).val + 1) := by
  let sets : Fin n → Finset (Fin t) := fun i => Finset.univ.filter fun v : Fin t => v ≤ x i
  have heq : boxOfVec x = gridProd sets := by
    ext y; simp [boxOfVec, gridProd, sets]
  rw [heq, gridProd_card]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.card_eq_of_bijective
    (fun a ha => ⟨a, Nat.lt_of_le_of_lt (by omega) (x i).isLt⟩) ?_ ?_ ?_
  · intro v hv
    simp only [sets, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨v.val, Nat.lt_succ_of_le hv, Fin.ext rfl⟩
  · intro a ha
    simp only [sets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_of_lt_succ ha
  · intro a _ b _ h; exact congrArg Fin.val h

/-- Decrement coordinate `i` of `x` by `1` (saturating at `0`). -/
def shiftDownVec {t n : Nat} (i : Fin n) (x : GridVec t n) : GridVec t n :=
  Function.update x i ⟨(x i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩

/-- Set coordinate `i` of `x` to `a` (`a < t`). -/
def setCoordVec {t n : Nat} (i : Fin n) (a : Nat) (ha : a < t) (x : GridVec t n) : GridVec t n :=
  Function.update x i ⟨a, ha⟩

/-- Single-level shift operation `down_{i, a}(x, K)` for `1 ≤ a < t`. -/
def shiftDownStep {t n : Nat} (i : Fin n) (a : Nat) (K : Finset (GridVec t n))
    (x : GridVec t n) : GridVec t n :=
  if (x i).val = a ∧ shiftDownVec i x ∉ K then shiftDownVec i x else x

/-- Image of `K` under `shiftDownStep i a K`. -/
def shiftDownStepSet {t n : Nat} (i : Fin n) (a : Nat) (K : Finset (GridVec t n)) :
    Finset (GridVec t n) :=
  K.image (shiftDownStep i a K)

/-- Full coordinate compression `down_i(K) = { y | (y i).val < #{z ∈ K | y ~_i z} }`. -/
def shiftDownCoord {t n : Nat} (i : Fin n) (K : Finset (GridVec t n)) : Finset (GridVec t n) :=
  Finset.univ.filter fun y => (y i).val < (K.filter fun z => coordEquiv i y z).card

/-- Coordinate down-shift along a list of coordinates (applied right-to-left). -/
def shiftDownList {t n : Nat} : List (Fin n) → Finset (GridVec t n) → Finset (GridVec t n)
  | [], K => K
  | i :: rest, K => shiftDownCoord i (shiftDownList rest K)

/-- Full cascade down-shift `down(K) = down_0(down_1(...down_{n-1}(K)...))`. -/
def shiftDown {t n : Nat} (K : Finset (GridVec t n)) : Finset (GridVec t n) :=
  shiftDownList (List.finRange n) K

/-- Reflexive-transitive closure of single-level `shiftDownStepSet` moves (`1 ≤ a < t`). -/
inductive ReachShiftSteps {t n : Nat} :
    Finset (GridVec t n) → Finset (GridVec t n) → Prop
  | refl (K : Finset (GridVec t n)) : ReachShiftSteps K K
  | step {K K' : Finset (GridVec t n)} (i : Fin n) (a : Nat) (ha1 : 1 ≤ a) (hat : a < t)
      (h : ReachShiftSteps (shiftDownStepSet i a K) K') : ReachShiftSteps K K'

/-- Transitivity of `ReachShiftSteps`. -/
theorem ReachShiftSteps.trans {t n : Nat} {A B C : Finset (GridVec t n)}
    (h1 : ReachShiftSteps A B) (h2 : ReachShiftSteps B C) : ReachShiftSteps A C := by
  induction h1 with
  | refl _ => exact h2
  | step i a ha1 hat _ ih => exact .step i a ha1 hat (ih h2)

/-- `shiftDownVec i` preserves coordinates `j ≠ i`. -/
theorem coordEquiv_shiftDownVec {t n : Nat} (i : Fin n) (x : GridVec t n) :
    coordEquiv i x (shiftDownVec i x) := fun j hji => by
  simp [shiftDownVec, Function.update, hji]

/-- `setCoordVec i` preserves coordinates `j ≠ i`. -/
theorem coordEquiv_setCoordVec {t n : Nat} (i : Fin n) (a : Nat) (ha : a < t) (x : GridVec t n) :
    coordEquiv i x (setCoordVec i a ha x) := fun j hji => by
  simp [setCoordVec, Function.update, hji]

/-- `shiftDownStep i a K` preserves coordinates `j ≠ i`. -/
theorem coordEquiv_shiftDownStep {t n : Nat} (i : Fin n) (a : Nat) (K : Finset (GridVec t n))
    (x : GridVec t n) : coordEquiv i x (shiftDownStep i a K x) := fun j hji => by
  unfold shiftDownStep; split_ifs
  · exact coordEquiv_shiftDownVec i x j hji
  · rfl

/-- Symmetry of `coordEquiv`. -/
theorem coordEquiv_symm {t n : Nat} {i : Fin n} {x y : GridVec t n}
    (h : coordEquiv i x y) : coordEquiv i y x :=
  fun j hji => (h j hji).symm

/-- Transitivity of `coordEquiv`. -/
theorem coordEquiv_trans {t n : Nat} {i : Fin n} {x y z : GridVec t n}
    (h1 : coordEquiv i x y) (h2 : coordEquiv i y z) : coordEquiv i x z :=
  fun j hji => (h1 j hji).trans (h2 j hji)

/-- `shiftDownStep i a K` is injective on `K` whenever `1 ≤ a`. -/
theorem shiftDownStep_injOn {t n : Nat} (i : Fin n) {a : Nat} (_ha1 : 1 ≤ a)
    (K : Finset (GridVec t n)) :
    Set.InjOn (shiftDownStep i a K) K := by
  intro x hx y hy hxy
  by_cases hx_mv : (x i).val = a ∧ shiftDownVec i x ∉ K <;>
    by_cases hy_mv : (y i).val = a ∧ shiftDownVec i y ∉ K
  · have hstep : shiftDownVec i x = shiftDownVec i y := by
      simpa [shiftDownStep, hx_mv, hy_mv] using hxy
    have heq_other : ∀ j ≠ i, x j = y j := fun j hji => by
      have := congrFun hstep j
      simpa [shiftDownVec, Function.update, hji] using this
    funext j
    by_cases hji : j = i
    · subst hji; apply Fin.ext; omega
    · exact heq_other j hji
  · have hstep : shiftDownVec i x = y := by
      simpa [shiftDownStep, hx_mv, hy_mv] using hxy
    exact False.elim (hx_mv.2 (hstep ▸ hy))
  · have hstep : x = shiftDownVec i y := by
      simpa [shiftDownStep, hx_mv, hy_mv] using hxy
    exact False.elim (hy_mv.2 (hstep ▸ hx))
  · simpa [shiftDownStep, hx_mv, hy_mv] using hxy

/-- Single-step shifting preserves set cardinality: `|down_{i, a}(K)| = |K|`. -/
theorem shiftDownStepSet_card {t n : Nat} (i : Fin n) {a : Nat} (ha1 : 1 ≤ a)
    (K : Finset (GridVec t n)) : (shiftDownStepSet i a K).card = K.card := by
  unfold shiftDownStepSet
  exact Finset.card_image_of_injOn (shiftDownStep_injOn i ha1 K)

/-- Single-step shifting preserves every `coordEquiv i` fiber cardinality. -/
theorem shiftDownStepSet_fiber_card {t n : Nat} (i : Fin n) {a : Nat} (_ha1 : 1 ≤ a)
    (K : Finset (GridVec t n)) (y : GridVec t n) :
    ((shiftDownStepSet i a K).filter fun z => coordEquiv i y z).card =
      (K.filter fun z => coordEquiv i y z).card := by
  unfold shiftDownStepSet
  refine (Finset.card_bij (fun z _ => shiftDownStep i a K z) ?_ ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_image_of_mem _ hz.1, coordEquiv_trans hz.2 (coordEquiv_shiftDownStep i a K z)⟩
  · intro z₁ hz₁ z₂ hz₂ h
    exact shiftDownStep_injOn i _ha1 K (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1 h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_image] at hw
    obtain ⟨⟨z, hzK, rfl⟩, hco⟩ := hw
    refine ⟨z, Finset.mem_filter.mpr
      ⟨hzK, coordEquiv_trans hco (coordEquiv_symm (coordEquiv_shiftDownStep i a K z))⟩, rfl⟩

/-- `shiftDownCoord i K` has the exact same `coordEquiv i` fiber cardinality as `K`. -/
theorem shiftDownCoord_fiber_card {t n : Nat} (i : Fin n) (K : Finset (GridVec t n))
    (y : GridVec t n) :
    ((shiftDownCoord i K).filter fun z => coordEquiv i y z).card =
      (K.filter fun z => coordEquiv i y z).card := by
  let F := K.filter fun z => coordEquiv i y z
  have hle_t : F.card ≤ t := by
    have hinj : Function.Injective fun z : F => (z.val i).val := by
      rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      have hc₁ := (Finset.mem_filter.mp hz₁).2
      have hc₂ := (Finset.mem_filter.mp hz₂).2
      ext j
      · by_cases hji : j = i
        · subst hji; exact heq
        · exact congrArg Fin.val ((hc₁ j hji).symm.trans (hc₂ j hji))
    have hcard := Fintype.card_le_of_injective
      (fun z : F => (⟨(z.val i).val, (z.val i).isLt⟩ : Fin t))
      fun z₁ z₂ h => hinj (congrArg Fin.val h)
    simpa [Fintype.card_coe] using hcard
  refine Finset.card_eq_of_bijective
    (fun k hk => Function.update y i ⟨k, Nat.lt_of_lt_of_le hk hle_t⟩) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, shiftDownCoord] at hz
    have hfib : (K.filter fun w => coordEquiv i z w) = F := by
      ext w; simp only [F, Finset.mem_filter]
      exact ⟨fun ⟨hw, hzw⟩ => ⟨hw, coordEquiv_trans hz.2 hzw⟩,
        fun ⟨hw, hyw⟩ => ⟨hw, coordEquiv_trans (coordEquiv_symm hz.2) hyw⟩⟩
    have hlt_fib : (z i).val < F.card := hfib ▸ hz.1.2
    refine ⟨(z i).val, hlt_fib, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji; simp [Function.update]
    · simp [Function.update, hji, hz.2 j hji]
  · intro k hk
    have hco : coordEquiv i y (Function.update y i ⟨k, Nat.lt_of_lt_of_le hk hle_t⟩) := by
      intro j hji; simp [Function.update, hji]
    have hfib :
        (K.filter fun w => coordEquiv i (Function.update y i ⟨k, Nat.lt_of_lt_of_le hk hle_t⟩) w) = F := by
      ext w; simp only [F, Finset.mem_filter]
      exact ⟨fun ⟨hw, hzw⟩ => ⟨hw, coordEquiv_trans hco hzw⟩,
        fun ⟨hw, hyw⟩ => ⟨hw, coordEquiv_trans (coordEquiv_symm hco) hyw⟩⟩
    simp only [Finset.mem_filter, shiftDownCoord, Finset.mem_univ, true_and, hfib, hco, and_true]
    simpa [Function.update] using hk
  · intro k₁ _ k₂ _ heq
    have := congrArg Fin.val (congrFun heq i)
    simpa [Function.update] using this

private theorem coordPot_step_lt {t n : Nat} {i : Fin n} {a : Nat} (ha1 : 1 ≤ a)
    {K : Finset (GridVec t n)} {z : GridVec t n} (hzK : z ∈ K) (hza : (z i).val = a)
    (hmiss : shiftDownVec i z ∉ K) :
    (∑ x ∈ shiftDownStepSet i a K, (x i).val) < ∑ x ∈ K, (x i).val := by
  unfold shiftDownStepSet
  rw [Finset.sum_image (fun x hx y hy hxy => shiftDownStep_injOn i ha1 K hx hy hxy)]
  refine Finset.sum_lt_sum ?_ ⟨z, hzK, ?_⟩
  · intro x _
    unfold shiftDownStep shiftDownVec
    split_ifs
    · rw [Function.update_self]; exact Nat.sub_le _ _
    · exact le_rfl
  · unfold shiftDownStep shiftDownVec
    split_ifs with h
    · rw [Function.update_self]
      change (z i).val - 1 < (z i).val
      have : 1 ≤ (z i).val := hza ▸ ha1
      omega
    · exact False.elim (h ⟨hza, hmiss⟩)

private theorem shiftDownCoord_reach_aux {t n : Nat} (i : Fin n) :
    ∀ (P : Nat) (K : Finset (GridVec t n)),
      (∑ x ∈ K, (x i).val) = P →
      ∃ K', ReachShiftSteps K K' ∧ IsCoordIdeal i K' ∧
        ∀ y, (K'.filter fun z => coordEquiv i y z).card = (K.filter fun z => coordEquiv i y z).card := by
  intro P
  induction P using Nat.strong_induction_on with
  | h P ih =>
      intro K hP
      by_cases hideal : IsCoordIdeal i K
      · exact ⟨K, .refl K, hideal, fun _ => rfl⟩
      · simp only [IsCoordIdeal, not_forall] at hideal
        obtain ⟨x, y, hco, hlt, hyK, hxK⟩ := hideal
        have hlt_val : (x i).val < (y i).val := hlt
        let C : Finset Nat := (Finset.Ioc (x i).val (y i).val).filter fun b =>
          ∃ hb : b < t, Function.update y i ⟨b, hb⟩ ∈ K
        have hyC : (y i).val ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_Ioc]
          refine ⟨⟨hlt_val, le_rfl⟩, (y i).isLt, ?_⟩
          convert hyK; funext j; by_cases hji : j = i <;> simp [Function.update, hji]
        let a := C.min' ⟨(y i).val, hyC⟩
        have ha_mem : a ∈ C := Finset.min'_mem C ⟨(y i).val, hyC⟩
        simp only [C, Finset.mem_filter, Finset.mem_Ioc] at ha_mem
        obtain ⟨⟨hxa, hay⟩, hat, hzK⟩ := ha_mem
        let z := Function.update y i ⟨a, hat⟩
        have hzi : (z i).val = a := by simp [z]
        have ha1 : 1 ≤ a := by omega
        have hmiss : shiftDownVec i z ∉ K := by
          intro hmem
          by_cases hax : a - 1 = (x i).val
          · have heqx : shiftDownVec i z = x := by
              funext j; by_cases hji : j = i
              · subst hji; apply Fin.ext; simp [shiftDownVec, z, Function.update, hax]
              · simp [shiftDownVec, z, Function.update, hji, hco j hji]
            exact hxK (heqx ▸ hmem)
          · have ham_lt : (x i).val < a - 1 := by omega
            have ham_C : a - 1 ∈ C := by
              simp only [C, Finset.mem_filter, Finset.mem_Ioc]
              refine ⟨⟨ham_lt, by omega⟩, by omega, ?_⟩
              convert hmem; funext j; by_cases hji : j = i
              · subst hji; simp [shiftDownVec, z, Function.update]
              · simp [shiftDownVec, z, Function.update, hji]
            have := Finset.min'_le C (a - 1) ham_C
            omega
        have hpot_lt := coordPot_step_lt ha1 hzK hzi hmiss
        have hstep_ih := ih (∑ w ∈ shiftDownStepSet i a K, (w i).val) (hP ▸ hpot_lt)
          (shiftDownStepSet i a K) rfl
        obtain ⟨K', hreach', hideal', hfib'⟩ := hstep_ih
        refine ⟨K', .step i a ha1 hat hreach', hideal', fun u => ?_⟩
        rw [hfib' u, shiftDownStepSet_fiber_card i ha1 K u]

private theorem isCoordIdeal_eq_shiftDownCoord {t n : Nat} (i : Fin n)
    {K K' : Finset (GridVec t n)} (hideal : IsCoordIdeal i K')
    (hfib : ∀ y, (K'.filter fun z => coordEquiv i y z).card = (K.filter fun z => coordEquiv i y z).card) :
    K' = shiftDownCoord i K := by
  have hsub : K' ⊆ shiftDownCoord i K := by
    intro y hyK'
    simp only [shiftDownCoord, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hfib y]
    let f : Nat → GridVec t n := fun b =>
      Function.update y i ⟨min b (y i).val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (y i).isLt⟩
    have hcard_range : (Finset.range ((y i).val + 1)).card ≤ (K'.filter fun z => coordEquiv i y z).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_range] at hb
        have hmin : min b (y i).val = b := Nat.min_eq_left (by omega)
        have hco : coordEquiv i y (f b) := fun j hji => by simp [f, hji]
        have hmemK' : f b ∈ K' := by
          by_cases hby : b = (y i).val
          · have heqy : f b = y := by
              funext j; by_cases hji : j = i
              · subst hji; apply Fin.ext; dsimp [f]; simp [hby]
              · simp [f, hji]
            exact heqy ▸ hyK'
          · refine hideal (f b) y (coordEquiv_symm hco) ?_ hyK'
            change (f b i).val < (y i).val
            simp only [f, Function.update, ↓reduceDIte, hmin]; omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmemK', hco⟩)
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
        have h := congrArg Fin.val (congrFun heq i)
        simp only [f, Function.update, ↓reduceDIte] at h
        omega
    simpa [Finset.card_range] using hcard_range
  ext y
  constructor
  · exact fun hy => hsub hy
  · intro hy
    have hfilt_eq : (K'.filter fun z => coordEquiv i y z) = (shiftDownCoord i K).filter fun z => coordEquiv i y z := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hsub hz.1, hz.2⟩
      · rw [shiftDownCoord_fiber_card, hfib]
    have hy_in : y ∈ (shiftDownCoord i K).filter fun z => coordEquiv i y z :=
      Finset.mem_filter.mpr ⟨hy, fun _ _ => rfl⟩
    rw [← hfilt_eq] at hy_in
    exact (Finset.mem_filter.mp hy_in).1

/-- Reachability of `shiftDownCoord i K` via single-step `shiftDownStepSet` moves. -/
theorem shiftDownCoord_reach {t n : Nat} (i : Fin n) (K : Finset (GridVec t n)) :
    ReachShiftSteps K (shiftDownCoord i K) := by
  obtain ⟨K', hreach, hideal, hfib⟩ := shiftDownCoord_reach_aux i (∑ x ∈ K, (x i).val) K rfl
  rwa [isCoordIdeal_eq_shiftDownCoord i hideal hfib] at hreach

/-- Any sequence of `shiftDownStepSet` moves preserves cardinality. -/
theorem ReachShiftSteps.card_eq {t n : Nat} {K K' : Finset (GridVec t n)}
    (h : ReachShiftSteps K K') : K'.card = K.card := by
  induction h with
  | refl _ => rfl
  | step i _ ha1 _ _ ih => rw [ih, shiftDownStepSet_card i ha1]

/-- `shiftDownCoord i K` is always an `i`-ideal. -/
theorem shiftDownCoord_isCoordIdeal_self {t n : Nat} (i : Fin n) (K : Finset (GridVec t n)) :
    IsCoordIdeal i (shiftDownCoord i K) := by
  intro x y hco hlt hy
  simp only [shiftDownCoord, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  have hfib : (K.filter fun z => coordEquiv i x z) = K.filter fun z => coordEquiv i y z := by
    ext z; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, coordEquiv_trans (coordEquiv_symm hco) hxz⟩,
      fun ⟨hz, hyz⟩ => ⟨hz, coordEquiv_trans hco hyz⟩⟩
  rw [hfib]
  exact lt_trans hlt hy

/-- `shiftDownCoord i` preserves `j`-ideal structure for every `j`. -/
theorem shiftDownCoord_isCoordIdeal_preserve {t n : Nat} (i j : Fin n) (K : Finset (GridVec t n))
    (hj : IsCoordIdeal j K) : IsCoordIdeal j (shiftDownCoord i K) := by
  by_cases hji : j = i
  · subst hji; exact shiftDownCoord_isCoordIdeal_self j K
  · intro x y hco hlt hy
    simp only [shiftDownCoord, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hxi : x i = y i := hco i (Ne.symm hji)
    have hcard_le : (K.filter fun z => coordEquiv i y z).card ≤ (K.filter fun z => coordEquiv i x z).card := by
      refine Finset.card_le_card_of_injOn (fun z => Function.update z j (x j)) ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_filter] at hz ⊢
        have hco_zj : coordEquiv j (Function.update z j (x j)) z := fun k hkj => by simp [Function.update, hkj]
        have hzj_y : z j = y j := (hz.2 j hji).symm
        have hz'_in : Function.update z j (x j) ∈ K :=
          hj (Function.update z j (x j)) z hco_zj (by simp [Function.update, hzj_y, hlt]) hz.1
        refine ⟨hz'_in, fun k hki => ?_⟩
        by_cases hkj : k = j
        · subst hkj; simp [Function.update]
        · simp [Function.update, hkj, hz.2 k hki, hco k hkj]
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
        funext k
        by_cases hkj : k = j
        · subst hkj; exact (hz₁.2 k hji).symm.trans (hz₂.2 k hji)
        · have := congrFun heq k; simpa [Function.update, hkj] using this
    rw [hxi]; exact lt_of_lt_of_le hy hcard_le

/-- `shiftDownList L K` is reachable from `K` via `ReachShiftSteps`. -/
theorem shiftDownList_reach {t n : Nat} :
    ∀ (L : List (Fin n)) (K : Finset (GridVec t n)), ReachShiftSteps K (shiftDownList L K)
  | [], K => .refl K
  | i :: rest, K => (shiftDownList_reach rest K).trans (shiftDownCoord_reach i _)

/-- `shiftDownList L K` preserves `IsCoordIdeal` on all `j ∈ L` and preserves prior ideals. -/
theorem shiftDownList_isCoordIdeal {t n : Nat} :
    ∀ (L : List (Fin n)) (K : Finset (GridVec t n)) (j : Fin n),
      (j ∈ L ∨ IsCoordIdeal j K) → IsCoordIdeal j (shiftDownList L K)
  | [], K, _, Or.inl hj => by simp at hj
  | [], K, _, Or.inr hK => hK
  | i :: rest, K, j, hj => by
      dsimp only [shiftDownList]
      rcases hj with hmem | hK
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact shiftDownCoord_isCoordIdeal_self j _
        · exact shiftDownCoord_isCoordIdeal_preserve i j _ (shiftDownList_isCoordIdeal rest K j (Or.inl hrest))
      · exact shiftDownCoord_isCoordIdeal_preserve i j _ (shiftDownList_isCoordIdeal rest K j (Or.inr hK))

private theorem shiftDownCoord_filter_invariant {t n : Nat} (i : Fin n) (A : Finset (GridVec t n))
    (Q : GridVec t n → Prop) [DecidablePred Q]
    (hQ : ∀ x y : GridVec t n, coordEquiv i x y → (Q x ↔ Q y)) :
    (shiftDownCoord i A).filter Q = shiftDownCoord i (A.filter Q) := by
  ext y
  simp only [Finset.mem_filter, shiftDownCoord, Finset.mem_univ, true_and]
  by_cases hQy : Q y
  · have hfib : ((A.filter Q).filter fun z => coordEquiv i y z) = A.filter fun z => coordEquiv i y z := by
      ext z; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hzA, _⟩, hco⟩ => ⟨hzA, hco⟩, fun ⟨hzA, hco⟩ => ⟨⟨hzA, (hQ y z hco).mp hQy⟩, hco⟩⟩
    simp [hQy, hfib]
  · have hfib : ((A.filter Q).filter fun z => coordEquiv i y z) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [Finset.mem_filter] at hz
      exact hQy ((hQ y z hz.2).mpr hz.1.2)
    simp [hQy, hfib]

private theorem shiftDownList_filter_outside {t n : Nat} :
    ∀ (L : List (Fin n)) (A : Finset (GridVec t n)) (Q : GridVec t n → Prop) [DecidablePred Q],
      (∀ x y : GridVec t n, (∀ j : Fin n, j ∉ L → x j = y j) → (Q x ↔ Q y)) →
      (shiftDownList L A).filter Q = shiftDownList L (A.filter Q)
  | [], _, _, _, _ => rfl
  | i :: rest, A, Q, _, hQ => by
      dsimp only [shiftDownList]
      have hQi : ∀ x y : GridVec t n, coordEquiv i x y → (Q x ↔ Q y) := by
        intro x y hco
        refine hQ x y fun j hj => ?_
        have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
        exact hco j hji
      have hQrest : ∀ x y : GridVec t n, (∀ j : Fin n, j ∉ rest → x j = y j) → (Q x ↔ Q y) := by
        intro x y hrest
        refine hQ x y fun j hj => hrest j fun hr => hj (List.mem_cons_of_mem i hr)
      rw [shiftDownCoord_filter_invariant i _ Q hQi, shiftDownList_filter_outside rest A Q hQrest]

private theorem shiftDownList_empty {t n : Nat} :
    ∀ (L : List (Fin n)), shiftDownList L (∅ : Finset (GridVec t n)) = ∅
  | [] => rfl
  | i :: rest => by
      dsimp only [shiftDownList]
      rw [shiftDownList_empty rest]
      ext y; simp [shiftDownCoord]

private theorem gridVec_splice_mem_of_ideal {t n : Nat} (rest : List (Fin n))
    (K' : Finset (GridVec t n)) (hid : ∀ j ∈ rest, IsCoordIdeal j K')
    {z w : GridVec t n} (hz : z ∈ K')
    (houtside : ∀ j : Fin n, j ∉ rest → w j = z j)
    (hin : ∀ j : Fin n, j ∈ rest → w j ≤ z j) : w ∈ K' := by
  let splice : Nat → GridVec t n := fun k j => if j.val < k then w j else z j
  have hs : ∀ k ≤ n, splice k ∈ K' := by
    intro k
    induction k with
    | zero => intro _; simpa [splice] using hz
    | succ k ih =>
        intro hk
        let idx : Fin n := ⟨k, hk⟩
        have hprev : splice k ∈ K' := ih (by omega)
        have hcur : splice (k + 1) = Function.update (splice k) idx (w idx) := by
          funext j
          by_cases hjk : j.val = k
          · have hj : j = idx := Fin.ext hjk
            subst hj; simp [splice, Function.update, idx]
          · simp only [splice, Function.update, show j ≠ idx from fun h => hjk (congrArg Fin.val h), ↓reduceDIte]
            split_ifs with h1 h2 h2 <;> first | rfl | omega
        rw [hcur]
        by_cases heq : w idx = (splice k) idx
        · have heq' : Function.update (splice k) idx (w idx) = splice k := by
            funext j; by_cases hji : j = idx <;> simp [Function.update, hji, heq]
          rw [heq']; exact hprev
        · by_cases hidx_rest : idx ∈ rest
          · have hlt : w idx < (splice k) idx := by
              have hle : w idx ≤ z idx := hin idx hidx_rest
              have hsk : (splice k) idx = z idx := by simp [splice, idx]
              rw [hsk]; exact lt_of_le_of_ne hle (hsk ▸ heq)
            exact hid idx hidx_rest (Function.update (splice k) idx (w idx)) (splice k)
              (fun j hji => by simp [Function.update, hji]) (by simp [Function.update, hlt]) hprev
          · have heq_out : w idx = (splice k) idx := by
              have hsk : (splice k) idx = z idx := by simp [splice, idx]
              rw [hsk]; exact houtside idx hidx_rest
            exact absurd heq_out heq
  have hsn : splice n = w := by funext j; simp [splice, j.isLt]
  exact hsn ▸ hs n le_rfl

private theorem shiftDownList_box_preimage_aux {t n : Nat} :
    ∀ (L : List (Fin n)) (_hnodup : L.Nodup) (A : Finset (GridVec t n))
      (sets : Fin n → Finset (Fin t)),
      (∀ j : Fin n, j ∉ L → (sets j).card = 1) →
      (∀ j : Fin n, j ∈ L → ∃ hi : Fin t, sets j = Finset.univ.filter fun v : Fin t => v ≤ hi) →
      gridProd sets ⊆ shiftDownList L A →
      ∃ T ⊆ A, shiftDownList L T = gridProd sets
  | [], _, A, sets, _, _, hsub => ⟨gridProd sets, hsub, rfl⟩
  | i :: rest, hnodup, A, sets, hout, hin, hsub => by
      have hi_notin : i ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      obtain ⟨hi_bound, hsets_i⟩ := hin i List.mem_cons_self
      have hnon_sets : ∀ j : Fin n, (sets j).Nonempty := fun j => by
        by_cases hjL : j ∈ i :: rest
        · obtain ⟨hj, hsj⟩ := hin j hjL
          refine ⟨⟨0, hj.pos⟩, ?_⟩
          rw [hsj]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.zero_le _
        · exact Finset.card_pos.mp (by rw [hout j hjL]; decide)
      let base : GridVec t n := fun j =>
        if hj : j ∈ i :: rest then (hin j hj).choose else (hnon_sets j).choose
      have hbase_mem : base ∈ gridProd sets := by
        simp only [gridProd, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        by_cases hj : j ∈ i :: rest
        · simp only [base, hj, ↓reduceDIte]
          have hmem : (hin j hj).choose ∈ Finset.univ.filter fun v : Fin t => v ≤ (hin j hj).choose :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          exact Eq.mpr (congrArg (fun S => (hin j hj).choose ∈ S) (hin j hj).choose_spec) hmem
        · simp only [base, hj, ↓reduceDIte]; exact (hnon_sets j).choose_spec
      have hbase_i : base i = hi_bound := by
        have hmem_base : base i ∈ sets i := (Finset.mem_filter.mp hbase_mem).2 i
        rw [hsets_i, Finset.mem_filter] at hmem_base
        have hle1 : base i ≤ hi_bound := hmem_base.2
        have hmem_hi : hi_bound ∈ sets i := by rw [hsets_i]; simp
        have hbase_def : sets i = Finset.univ.filter fun v : Fin t => v ≤ base i := by
          simp only [base, List.mem_cons_self, ↓reduceDIte]
          exact (hin i List.mem_cons_self).choose_spec
        rw [hbase_def] at hmem_hi
        exact le_antisymm hle1 (Finset.mem_filter.mp hmem_hi).2
      have hbase_in_sc : base ∈ shiftDownCoord i (shiftDownList rest A) := hsub hbase_mem
      let K' := shiftDownList rest A
      let F := K'.filter fun z => coordEquiv i base z
      have hF_ge : (hi_bound : Nat) + 1 ≤ F.card := by
        simp only [shiftDownCoord, Finset.mem_filter, Finset.mem_univ, true_and] at hbase_in_sc
        rw [hbase_i] at hbase_in_sc; exact hbase_in_sc
      let m := (hi_bound : Nat) + 1
      let eqvF := F.equivFin
      let zr : Fin m → GridVec t n := fun r => (eqvF.symm ⟨r.val, lt_of_lt_of_le r.isLt hF_ge⟩).val
      let cr : Fin m → Fin t := fun r => (zr r) i
      have hzr_mem : ∀ r : Fin m, zr r ∈ K' := fun r => (Finset.mem_filter.mp (eqvF.symm _).property).1
      have hzr_co : ∀ r : Fin m, coordEquiv i base (zr r) := fun r =>
        (Finset.mem_filter.mp (eqvF.symm _).property).2
      have hcr_inj : Function.Injective cr := by
        intro r₁ r₂ heq
        have hz_eq : zr r₁ = zr r₂ := by
          funext j
          by_cases hji : j = i
          · subst hji; exact heq
          · exact (hzr_co r₁ j hji).symm.trans (hzr_co r₂ j hji)
        have hinj_fin := eqvF.symm.injective (Subtype.ext hz_eq)
        exact Fin.ext (by simpa using congrArg Fin.val hinj_fin)
      have hstep : ∀ r : Fin m, ∃ Tr ⊆ A.filter (fun w => w i = cr r),
          shiftDownList rest Tr = gridProd (Function.update sets i {cr r}) := by
        intro r
        let setsr := Function.update sets i {cr r}
        have hout_r : ∀ j : Fin n, j ∉ rest → (setsr j).card = 1 := by
          intro j hj
          by_cases hji : j = i
          · subst hji; simp [setsr]
          · simp only [setsr, Function.update, hji, ↓reduceDIte]
            exact hout j fun hm =>
              (List.mem_cons.mp hm).elim (fun h => hji h) (fun h' => hj h')
        have hin_r : ∀ j : Fin n, j ∈ rest → ∃ hi : Fin t, setsr j = Finset.univ.filter fun v : Fin t => v ≤ hi := by
          intro j hj
          have hji : j ≠ i := fun h => hi_notin (h ▸ hj)
          simp only [setsr, Function.update, hji, ↓reduceDIte]
          exact hin j (List.mem_cons_of_mem i hj)
        have hsub_r : gridProd setsr ⊆ shiftDownList rest (A.filter fun w => w i = cr r) := by
          rw [← shiftDownList_filter_outside rest A (fun w => w i = cr r)
            (fun x y hxy => by rw [hxy i hi_notin])]
          intro w hw
          simp only [gridProd, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hwi : w i = cr r := by simpa [setsr, Function.update] using hw i
          have hmem_K' : w ∈ K' := by
            refine gridVec_splice_mem_of_ideal rest K'
              (fun j hj => shiftDownList_isCoordIdeal rest A j (Or.inl hj)) (hzr_mem r) ?_ ?_
            · intro j hj
              by_cases hji : j = i
              · subst hji; exact hwi
              · have hjout : j ∉ i :: rest := fun hm => by
                  rcases List.mem_cons.mp hm with rfl | h'; exact hji rfl; exact hj h'
                have hwj : w j ∈ sets j := by simpa [setsr, Function.update, hji] using hw j
                have hbasej : base j ∈ sets j := by
                  simp only [gridProd, Finset.mem_filter, Finset.mem_univ, true_and] at hbase_mem
                  exact hbase_mem j
                obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (hout j hjout)
                rw [hv₀, Finset.mem_singleton] at hwj hbasej
                rw [hwj, ← hbasej]; exact hzr_co r j hji
            · intro j hj
              have hji : j ≠ i := fun h => hi_notin (h ▸ hj)
              have hwj : w j ∈ sets j := by simpa [setsr, Function.update, hji] using hw j
              have hbase_j : base j ∈ sets j := (Finset.mem_filter.mp hbase_mem).2 j
              obtain ⟨hi_j, hsets_j⟩ := hin j (List.mem_cons_of_mem i hj)
              have hbase_eq : base j = hi_j := by
                have hb1 : base j ≤ hi_j := by
                  rw [hsets_j, Finset.mem_filter] at hbase_j; exact hbase_j.2
                have hi_mem : hi_j ∈ sets j := by rw [hsets_j]; simp
                have hdj : j ∈ i :: rest := List.mem_cons_of_mem i hj
                have hb_def : sets j = Finset.univ.filter fun v : Fin t => v ≤ base j := by
                  simp only [base, hdj, ↓reduceDIte]
                  exact (hin j hdj).choose_spec
                rw [hb_def, Finset.mem_filter] at hi_mem
                exact le_antisymm hb1 hi_mem.2
              rw [hsets_j, Finset.mem_filter] at hwj
              exact (hzr_co r j hji).symm ▸ (hbase_eq ▸ hwj.2)
          exact ⟨hmem_K', hwi⟩
        exact shiftDownList_box_preimage_aux rest hrest_nodup (A.filter fun w => w i = cr r)
          setsr hout_r hin_r hsub_r
      choose Tr hTr_sub hTr_eq using hstep
      let T := Finset.univ.biUnion Tr
      have hT_sub : T ⊆ A := by
        intro w hw
        simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and] at hw
        obtain ⟨r, hwr⟩ := hw
        exact (Finset.mem_filter.mp (hTr_sub r hwr)).1
      refine ⟨T, hT_sub, ?_⟩
      let C_vals : Finset (Fin t) := Finset.univ.image cr
      have hC_card : C_vals.card = m := by
        rw [Finset.card_image_of_injective _ hcr_inj, Finset.card_fin]
      have hT_rest_eq : shiftDownList rest T = gridProd (Function.update sets i C_vals) := by
        ext y
        have hslice := shiftDownList_filter_outside rest T (fun w => w i = y i)
          (fun x₁ x₂ hxy => by rw [hxy i hi_notin])
        have hy_mem : y ∈ shiftDownList rest T ↔ y ∈ shiftDownList rest (T.filter fun w => w i = y i) := by
          rw [← hslice]; simp [Finset.mem_filter]
        rw [hy_mem]
        by_cases hyC : y i ∈ C_vals
        · simp only [C_vals, Finset.mem_image, Finset.mem_univ, true_and] at hyC
          obtain ⟨r, hry⟩ := hyC
          have hfilt_r : (T.filter fun w => w i = y i) = Tr r := by
            ext w; simp only [Finset.mem_filter, T, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨r', hwr'⟩, hwi⟩
              have hw' : w i = cr r' := (Finset.mem_filter.mp (hTr_sub r' hwr')).2
              have hc : cr r' = cr r := hw'.symm.trans (hwi.trans hry.symm)
              rw [hcr_inj hc] at hwr'; exact hwr'
            · intro hwr
              exact ⟨⟨r, hwr⟩, (Finset.mem_filter.mp (hTr_sub r hwr)).2.trans hry⟩
          rw [hfilt_r, hTr_eq r]
          simp only [gridProd, Finset.mem_filter, Finset.mem_univ, true_and, C_vals]
          constructor
          · intro hy_s j
            by_cases hji : j = i
            · subst hji; simp only [Function.update, ↓reduceDIte]
              rw [← hry]; exact Finset.mem_image_of_mem cr (Finset.mem_univ r)
            · simpa [Function.update, hji] using hy_s j
          · intro hy_s j
            by_cases hji : j = i
            · subst hji; simp [Function.update, hry]
            · simpa [Function.update, hji] using hy_s j
        · have hfilt_empty : (T.filter fun w => w i = y i) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            simp only [Finset.mem_filter, T, Finset.mem_biUnion, Finset.mem_univ, true_and] at hw
            obtain ⟨⟨r, hwr⟩, hwy⟩ := hw
            have hwcr := (Finset.mem_filter.mp (hTr_sub r hwr)).2
            exact hyC (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hwcr.symm.trans hwy⟩)
          rw [hfilt_empty, shiftDownList_empty rest]
          simp only [Finset.notMem_empty, gridProd, Finset.mem_filter, Finset.mem_univ, true_and, false_iff, not_forall]
          exact ⟨i, by simp [Function.update, hyC]⟩
      dsimp only [shiftDownList]
      rw [hT_rest_eq]
      ext y
      simp only [shiftDownCoord, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy_rest : ∀ j : Fin n, j ≠ i → y j ∈ sets j
      · have hfib_card : ((gridProd (Function.update sets i C_vals)).filter fun z => coordEquiv i y z).card = m := by
          refine Finset.card_eq_of_bijective
            (fun k hk => Function.update y i (cr ⟨k, by dsimp only [m] at hk; exact hk⟩)) ?_ ?_ ?_
          · intro z hz
            simp only [Finset.mem_filter, gridProd, Finset.mem_univ, true_and] at hz
            have hzi : z i ∈ C_vals := by simpa [Function.update] using hz.1 i
            simp only [C_vals, Finset.mem_image, Finset.mem_univ, true_and] at hzi
            obtain ⟨r, hr⟩ := hzi
            refine ⟨r.val, r.isLt, ?_⟩
            funext j; by_cases hji : j = i
            · subst hji; simp [Function.update]; exact hr
            · simp only [Function.update, hji, ↓reduceDIte]; exact hz.2 j hji
          · intro k hk
            let z : GridVec t n := Function.update y i (cr ⟨k, hk⟩)
            simp only [Finset.mem_filter, gridProd, Finset.mem_univ, true_and]
            refine ⟨fun j => ?_, fun j hji => by simp [hji]⟩
            by_cases hji : j = i
            · subst hji; simp only [Function.update, ↓reduceDIte]
              exact Finset.mem_image_of_mem cr (Finset.mem_univ _)
            · simp only [Function.update, hji, ↓reduceDIte]; exact hy_rest j hji
          · intro k₁ k₂ hk₁ hk₂ heq
            have h12 : cr ⟨k₁, hk₁⟩ = cr ⟨k₂, hk₂⟩ := by simpa [Function.update] using congrFun heq i
            exact congrArg Fin.val (hcr_inj h12)
        rw [hfib_card]
        simp only [gridProd, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt j
          by_cases hji : j = i
          · subst hji; rw [hsets_i]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change (y j).val ≤ (hi_bound : Nat); dsimp only [m] at hlt; omega
          · exact hy_rest j hji
        · intro hall
          have hyi : y i ∈ sets i := hall i
          rw [hsets_i, Finset.mem_filter] at hyi
          dsimp only [m]; exact Nat.lt_succ_of_le hyi.2
      · have hfib_empty :
            ((gridProd (Function.update sets i C_vals)).filter fun z => coordEquiv i y z) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          simp only [Finset.mem_filter, gridProd, Finset.mem_univ, true_and] at hz
          push Not at hy_rest
          obtain ⟨j, hji, hnot⟩ := hy_rest
          have hzj := hz.1 j
          simp only [Function.update, hji, ↓reduceDIte] at hzj
          exact hnot ((hz.2 j hji).symm ▸ hzj)
        rw [hfib_empty, Finset.card_empty]
        simp only [gridProd, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.not_lt_zero, false_iff, not_forall]
        push Not at hy_rest; obtain ⟨j, _, hnot⟩ := hy_rest; exact ⟨j, hnot⟩

private theorem shiftDownList_box_preimage_clean {t n : Nat} (L : List (Fin n)) (hnodup : L.Nodup) :
    ∀ (A : Finset (GridVec t n)) (sets : Fin n → Finset (Fin t)),
      (∀ j : Fin n, j ∉ L → (sets j).card = 1) →
      (∀ j : Fin n, j ∈ L → ∃ hi : Fin t, sets j = Finset.univ.filter fun v : Fin t => v ≤ hi) →
      gridProd sets ⊆ shiftDownList L A →
      ∃ T ⊆ A, shiftDownList L T = gridProd sets :=
  shiftDownList_box_preimage_aux L hnodup

/-- **ST13 Lemma 3 (`lem:down`, Discrete Grid Down-Shifting Properties):**
For any `K ⊆ [t]^n`:
(i) `shiftDown K` is reachable from `K` via `shiftDownStepSet` moves;
(ii) `(shiftDown K).card = K.card` (and `muGrid (shiftDown K) = muGrid K`);
(iii) `IsIdeal (shiftDown K)`;
(iv) for every `x ∈ shiftDown K`, `boxOfVec x ⊆ shiftDown K` and `∃ T ⊆ K, shiftDown T = boxOfVec x`. -/
theorem st13_lemma3_down {t n : Nat} (K : Finset (GridVec t n)) :
    ReachShiftSteps K (shiftDown K) ∧
    (shiftDown K).card = K.card ∧
    IsIdeal (shiftDown K) ∧
    (∀ x ∈ shiftDown K, boxOfVec x ⊆ shiftDown K ∧ ∃ T ⊆ K, shiftDown T = boxOfVec x) := by
  have hreach : ReachShiftSteps K (shiftDown K) := shiftDownList_reach (List.finRange n) K
  have hcard : (shiftDown K).card = K.card := hreach.card_eq
  have hideal : IsIdeal (shiftDown K) := fun j =>
    shiftDownList_isCoordIdeal (List.finRange n) K j (Or.inl (List.mem_finRange j))
  refine ⟨hreach, hcard, hideal, fun x hx => ?_⟩
  have hbox_sub : boxOfVec x ⊆ shiftDown K := by
    intro y hy
    simp only [boxOfVec, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine gridVec_splice_mem_of_ideal (List.finRange n) (shiftDown K)
      (fun j _ => hideal j) hx (fun j hj => False.elim (hj (List.mem_finRange j)))
      (fun j _ => hy j)
  let sets : Fin n → Finset (Fin t) := fun j => Finset.univ.filter fun v : Fin t => v ≤ x j
  have hbox_eq : gridProd sets = boxOfVec x := by
    ext y; simp [gridProd, boxOfVec, sets]
  obtain ⟨T, hT_sub, hT_eq⟩ := shiftDownList_box_preimage_aux (List.finRange n)
    (List.nodup_finRange n) K sets
    (fun j hj => False.elim (hj (List.mem_finRange j)))
    (fun j _ => ⟨x j, rfl⟩) (hbox_eq.symm ▸ hbox_sub)
  exact ⟨hbox_sub, T, hT_sub, hT_eq.trans hbox_eq⟩

end GridShift

/-! ## Section 2: Concave Expectations and Hamming-Ball Shifting (`ST13`, Lemma 4) -/

section LemmaFour

/-- Number of matching coordinates between `x` and `y` inside `I ⊆ Fin n`. -/
def matchCountOn {t n : Nat} (I : Finset (Fin n)) (x y : GridVec t n) : Nat :=
  (I.filter fun j => x j = y j).card

/-- Generalized `I`-restricted Hamming ball `{ y | M ≤ matchCountOn I x y }`. -/
def ballI {t n : Nat} (I : Finset (Fin n)) (M : Nat) (x : GridVec t n) :
    Finset (GridVec t n) :=
  Finset.univ.filter fun y => M ≤ matchCountOn I x y

/-- Discrete concavity on `Nat`: decreasing first differences `f (k + 2) + f k ≤ 2 * f (k + 1)`. -/
def IsConcaveNat (f : Nat → ℝ) : Prop :=
  ∀ k : Nat, f (k + 2) + f k ≤ 2 * f (k + 1)

/-- Four-point concavity inequality: if `a ≤ b`, `a ≤ d`, `a + c = b + d`, then `f a + f c ≤ f b + f d`. -/
theorem IsConcaveNat.four_point {f : Nat → ℝ} (hf : IsConcaveNat f) {a b d c : Nat}
    (hab : a ≤ b) (had : a ≤ d) (hsum : a + c = b + d) :
    f a + f c ≤ f b + f d := by
  have hdiff_mono : ∀ u v : Nat, u ≤ v → f (v + 1) - f v ≤ f (u + 1) - f u := by
    intro u v huv
    induction v, huv using Nat.le_induction with
    | base => exact le_rfl
    | succ v _ ih =>
        have hstep := hf v
        linarith
  let δ := d - a
  have hc_eq : b + δ = c := by omega
  have hd_eq : a + δ = d := by omega
  have htelescope : ∀ s : Nat, f (s + δ) - f s = ∑ j ∈ Finset.range δ, (f (s + j + 1) - f (s + j)) := by
    intro s
    induction δ with
    | zero => simp
    | succ δ' ih =>
        rw [← Nat.add_assoc, Finset.sum_range_succ, ← ih]
        ring
  have hsum_le :
      (∑ j ∈ Finset.range δ, (f (b + j + 1) - f (b + j))) ≤
        ∑ j ∈ Finset.range δ, (f (a + j + 1) - f (a + j)) :=
    Finset.sum_le_sum fun j _ => hdiff_mono (a + j) (b + j) (by omega)
  have hsub := htelescope b
  have hsua := htelescope a
  rw [hc_eq] at hsub; rw [hd_eq] at hsua
  linarith

private theorem matchCountOn_update_diff {t n : Nat} (I : Finset (Fin n)) (i : Fin n)
    (hiI : i ∈ I) (x z : GridVec t n) (v : Fin t) :
    matchCountOn I x (Function.update z i v) + (if x i = z i then 1 else 0) =
      matchCountOn I x z + (if x i = v then 1 else 0) := by
  unfold matchCountOn
  have hother : ((I.erase i).filter fun j => x j = Function.update z i v j) =
      (I.erase i).filter fun j => x j = z j := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hji, hjI⟩, heq⟩ => ⟨⟨hji, hjI⟩, by simpa [Function.update, hji] using heq⟩,
      fun ⟨⟨hji, hjI⟩, heq⟩ => ⟨⟨hji, hjI⟩, by simpa [Function.update, hji] using heq⟩⟩
  have hsplit : ∀ g : GridVec t n,
      (I.filter fun j => x j = g j).card =
        ((I.erase i).filter fun j => x j = g j).card + (if x i = g i then 1 else 0) := by
    intro g
    have hI : I = insert i (I.erase i) := (Finset.insert_erase hiI).symm
    by_cases hxi : x i = g i
    · have hf : I.filter (fun j => x j = g j) =
          insert i ((I.erase i).filter fun j => x j = g j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hjI, heq⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨⟨hji, hjI⟩, heq⟩
        · rintro (rfl | ⟨⟨_, hjI⟩, heq⟩)
          · exact ⟨hiI, hxi⟩
          · exact ⟨hjI, heq⟩
      have hif1 : (if x i = g i then 1 else 0) = 1 := by simp only [hxi, ↓reduceIte]
      rw [hf, Finset.card_insert_of_notMem (by simp), hif1]
    · have hf : I.filter (fun j => x j = g j) = (I.erase i).filter fun j => x j = g j := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hjI, heq⟩ => ⟨⟨fun h => hxi (h ▸ heq), hjI⟩, heq⟩, fun ⟨⟨_, hjI⟩, heq⟩ => ⟨hjI, heq⟩⟩
      have hif0 : (if x i = g i then 1 else 0) = 0 := by simp only [hxi, ↓reduceIte]
      rw [hf, hif0, add_zero]
  rw [hsplit (Function.update z i v), hsplit z, hother, Function.update_self]
  omega

private theorem matchCountOn_update_outside {t n : Nat} {I : Finset (Fin n)} {i : Fin n}
    (hiI : i ∉ I) (x z : GridVec t n) (v : Fin t) :
    matchCountOn I x (Function.update z i v) = matchCountOn I x z := by
  unfold matchCountOn
  congr 1; ext j; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hjI, heq⟩ => ⟨hjI, by simpa [Function.update, show j ≠ i from fun h => hiI (h ▸ hjI)] using heq⟩,
    fun ⟨hjI, heq⟩ => ⟨hjI, by simpa [Function.update, show j ≠ i from fun h => hiI (h ▸ hjI)] using heq⟩⟩

/-- One single-step `shiftDownStepSet i a K` does not increase `∑ x, f (|B_{I,M}(x) ∩ K|)`. -/
theorem shiftDownStepSet_concave_sum {t n : Nat} (I : Finset (Fin n)) (M : Nat)
    {f : Nat → ℝ} (hf : IsConcaveNat f) (i : Fin n) {a : Nat} (ha1 : 1 ≤ a) (hat : a < t)
    (K : Finset (GridVec t n)) :
    ∑ x : GridVec t n, f ((ballI I M x ∩ shiftDownStepSet i a K).card) ≤
      ∑ x : GridVec t n, f ((ballI I M x ∩ K).card) := by
  have hcard_image : ∀ w : GridVec t n,
      (ballI I M w ∩ shiftDownStepSet i a K).card =
        (K.filter fun z => M ≤ matchCountOn I w (shiftDownStep i a K z)).card := by
    intro w
    unfold shiftDownStepSet
    refine Finset.card_bij (fun y _ => (Finset.mem_image.mp (Finset.mem_inter.mp ‹_›).2).choose) ?_ ?_ ?_
    · intro y hy
      have hmem := Finset.mem_inter.mp hy
      have hball := Finset.mem_filter.mp hmem.1
      have himg := Finset.mem_image.mp hmem.2
      refine Finset.mem_filter.mpr ⟨himg.choose_spec.1, ?_⟩
      rw [himg.choose_spec.2]; exact hball.2
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_image.mp (Finset.mem_inter.mp hy₁).2).choose_spec.2
      have h2 := (Finset.mem_image.mp (Finset.mem_inter.mp hy₂).2).choose_spec.2
      rw [← h1, ← h2, heq]
    · intro z hz
      simp only [Finset.mem_filter] at hz
      have hy_mem : shiftDownStep i a K z ∈ ballI I M w ∩ (K.image (shiftDownStep i a K)) :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩,
          Finset.mem_image_of_mem _ hz.1⟩
      refine ⟨shiftDownStep i a K z, hy_mem, ?_⟩
      have hspec := (Finset.mem_image.mp (Finset.mem_inter.mp hy_mem).2).choose_spec
      exact shiftDownStep_injOn i ha1 K hspec.1 hz.1 hspec.2
  by_cases hiI : i ∈ I
  · let swapXY : GridVec t n → GridVec t n := fun x =>
      if (x i).val = a then shiftDownVec i x else if (x i).val = a - 1 then setCoordVec i a hat x else x
    have hswap_inv : Function.Involutive swapXY := by
      intro x
      by_cases hxa : (x i).val = a
      · have hy : (shiftDownVec i x i).val = a - 1 := by simp [shiftDownVec, hxa]
        have hne_am : a - 1 ≠ a := by omega
        have hsw : swapXY x = shiftDownVec i x := by simp [swapXY, hxa]
        rw [hsw]
        simp only [swapXY, hy, hne_am, ↓reduceIte]
        funext j; by_cases hji : j = i
        · subst hji; apply Fin.ext; simp [setCoordVec, hxa]
        · simp [setCoordVec, shiftDownVec, hji]
      · have hxm_fn : (x i).val = a - 1 → swapXY x = setCoordVec i a hat x := fun hm => by
          have hne_am : a - 1 ≠ a := by omega
          unfold swapXY; simp only [hm, hne_am, ↓reduceIte]
        by_cases hxm : (x i).val = a - 1
        · have hsw : swapXY x = setCoordVec i a hat x := hxm_fn hxm
          have hy : (setCoordVec i a hat x i).val = a := by simp [setCoordVec]
          rw [hsw]; simp only [swapXY, hy, ↓reduceIte]
          funext j; by_cases hji : j = i
          · subst hji; apply Fin.ext; simp [shiftDownVec, setCoordVec, hxm]
          · simp [shiftDownVec, setCoordVec, hji]
        · simp [swapXY, hxa, hxm]
    have hpair_le : ∀ x : GridVec t n,
        f ((ballI I M x ∩ shiftDownStepSet i a K).card) +
          f ((ballI I M (swapXY x) ∩ shiftDownStepSet i a K).card) ≤
          f ((ballI I M x ∩ K).card) + f ((ballI I M (swapXY x) ∩ K).card) := by
      intro x
      have hcore : ∀ x0 : GridVec t n, (x0 i).val = a →
          f ((ballI I M x0 ∩ shiftDownStepSet i a K).card) +
            f ((ballI I M (shiftDownVec i x0) ∩ shiftDownStepSet i a K).card) ≤
            f ((ballI I M x0 ∩ K).card) + f ((ballI I M (shiftDownVec i x0) ∩ K).card) := by
        intro x0 hx0
        let y0 := shiftDownVec i x0
        have hy0 : (y0 i).val = a - 1 := by simp [y0, shiftDownVec, hx0]
        rw [hcard_image x0, hcard_image y0]
        have hball_eq : ∀ w : GridVec t n,
            (ballI I M w ∩ K).card = (K.filter fun z => M ≤ matchCountOn I w z).card := by
          intro w; congr 1; ext z; simp [ballI, and_comm]
        rw [hball_eq x0, hball_eq y0]
        let C := K.filter fun z => ((z i).val = a ∧ shiftDownVec i z ∉ K) ∧ matchCountOn I x0 z = M
        have hmatch_mv : ∀ z : GridVec t n, ((z i).val = a ∧ shiftDownVec i z ∉ K) →
            matchCountOn I x0 (shiftDownVec i z) + 1 = matchCountOn I x0 z ∧
            matchCountOn I y0 z + 1 = matchCountOn I y0 (shiftDownVec i z) ∧
            matchCountOn I x0 (shiftDownVec i z) = matchCountOn I y0 z := by
          intro z hm
          have hx_z : x0 i = z i := Fin.ext (hx0.trans hm.1.symm)
          have hxm_dz : x0 i ≠ shiftDownVec i z i := fun h => by
            have := congrArg Fin.val h; simp [shiftDownVec, hx0, hm.1] at this; omega
          have hy_dz : y0 i = shiftDownVec i z i := Fin.ext (by
            simp [y0, shiftDownVec, hx0, hm.1])
          have hym_z : y0 i ≠ z i := fun h => by
            have := congrArg Fin.val h; simp [y0, shiftDownVec, hx0, hm.1] at this; omega
          have hd1 := matchCountOn_update_diff I i hiI x0 z
            ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩
          have hd2 := matchCountOn_update_diff I i hiI y0 z
            ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩
          have hco_xy : matchCountOn I x0 z + (if y0 i = z i then 1 else 0) =
              matchCountOn I y0 z + (if x0 i = z i then 1 else 0) := by
            have hdxy : matchCountOn I z (Function.update x0 i (y0 i)) + (if z i = x0 i then 1 else 0) =
                matchCountOn I z x0 + (if z i = y0 i then 1 else 0) :=
              matchCountOn_update_diff I i hiI z x0 (y0 i)
            have hupd : Function.update x0 i (y0 i) = y0 := by
              funext j; by_cases hji : j = i <;> simp [Function.update, hji, y0, shiftDownVec]
            have hsym : ∀ u v : GridVec t n, matchCountOn I u v = matchCountOn I v u := by
              intro u v; unfold matchCountOn; congr 1; ext j; simp [eq_comm]
            rw [hupd, hsym z y0, hsym z x0] at hdxy
            have hc1 : (if z i = x0 i then 1 else 0) = 1 := by simp only [hx_z.symm, ↓reduceIte]
            have hc2 : (if z i = y0 i then 1 else 0) = 0 := by simp only [hym_z.symm, ↓reduceIte]
            have hc3 : (if y0 i = z i then 1 else 0) = 0 := by simp only [hym_z, ↓reduceIte]
            have hc4 : (if x0 i = z i then 1 else 0) = 1 := by simp only [hx_z, ↓reduceIte]
            rw [hc1, hc2] at hdxy
            rw [hc3, hc4]
            exact hdxy.symm
          have hdx1 : matchCountOn I x0 (shiftDownVec i z) + 1 = matchCountOn I x0 z := by
            have hc1 : (if x0 i = z i then 1 else 0) = 1 := by simp only [hx_z, ↓reduceIte]
            have hne_dz : x0 i ≠ ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩ := by
              intro h; apply hxm_dz; simp only [shiftDownVec, Function.update_self]; exact h
            have hc2 : (if x0 i = ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩
                then 1 else 0) = 0 := by simp only [hne_dz, ↓reduceIte]
            rw [hc1, hc2, add_zero] at hd1
            exact hd1
          have hdy1 : matchCountOn I y0 z + 1 = matchCountOn I y0 (shiftDownVec i z) := by
            have hc1 : (if y0 i = z i then 1 else 0) = 0 := by simp only [hym_z, ↓reduceIte]
            have heq_dz : y0 i = ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩ := by
              simp only [shiftDownVec, Function.update_self] at hy_dz; exact hy_dz
            have hc2 : (if y0 i = ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩
                then 1 else 0) = 1 := by simp only [heq_dz, ↓reduceIte]
            rw [hc1, hc2, add_zero] at hd2
            exact hd2.symm
          have hco_eq : matchCountOn I x0 z = matchCountOn I y0 z + 1 := by
            have hc3 : (if y0 i = z i then 1 else 0) = 0 := by simp only [hym_z, ↓reduceIte]
            have hc4 : (if x0 i = z i then 1 else 0) = 1 := by simp only [hx_z, ↓reduceIte]
            rw [hc3, hc4, add_zero] at hco_xy
            exact hco_xy
          exact ⟨hdx1, hdy1, by omega⟩
        have hNx : (K.filter fun z => M ≤ matchCountOn I x0 (shiftDownStep i a K z)).card + C.card =
            (K.filter fun z => M ≤ matchCountOn I x0 z).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, C]
            by_cases hm : (z i).val = a ∧ shiftDownVec i z ∉ K
            · obtain ⟨hdx1, _, _⟩ := hmatch_mv z hm
              have hstep_mv : shiftDownStep i a K z = shiftDownVec i z := by
                unfold shiftDownStep; split_ifs; rfl
              rw [hstep_mv]
              constructor
              · rintro (⟨hzK, hle⟩ | ⟨hzK, _, heq⟩)
                · exact ⟨hzK, by omega⟩
                · exact ⟨hzK, by omega⟩
              · rintro ⟨hzK, hle⟩
                by_cases heq : matchCountOn I x0 z = M
                · exact Or.inr ⟨hzK, hm, heq⟩
                · exact Or.inl ⟨hzK, by omega⟩
            · have hstep_nmv : shiftDownStep i a K z = z := by
                unfold shiftDownStep; split_ifs; rfl
              rw [hstep_nmv]
              exact ⟨fun h => h.elim id fun h => ⟨h.1, h.2.2 ▸ le_rfl⟩, Or.inl⟩
          · rw [Finset.disjoint_left]; intro z hz₁ hz₂
            simp only [Finset.mem_filter, C] at hz₁ hz₂
            have hmv := hz₂.2.1
            have hstep_mv : shiftDownStep i a K z = shiftDownVec i z := by
              unfold shiftDownStep; split_ifs; rfl
            rw [hstep_mv] at hz₁
            obtain ⟨hdx1, _, _⟩ := hmatch_mv z hmv
            omega
        have hNy : (K.filter fun z => M ≤ matchCountOn I y0 (shiftDownStep i a K z)).card =
            (K.filter fun z => M ≤ matchCountOn I y0 z).card + C.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, C]
            by_cases hm : (z i).val = a ∧ shiftDownVec i z ∉ K
            · obtain ⟨hdx1, hdy1, heq_xy⟩ := hmatch_mv z hm
              have hstep_mv : shiftDownStep i a K z = shiftDownVec i z := by
                unfold shiftDownStep; split_ifs; rfl
              rw [hstep_mv]
              constructor
              · rintro ⟨hzK, hle⟩
                by_cases heq : matchCountOn I x0 z = M
                · exact Or.inr ⟨hzK, hm, heq⟩
                · exact Or.inl ⟨hzK, by omega⟩
              · rintro (⟨hzK, hle⟩ | ⟨hzK, _, heq⟩)
                · exact ⟨hzK, by omega⟩
                · exact ⟨hzK, by omega⟩
            · have hstep_nmv : shiftDownStep i a K z = z := by
                unfold shiftDownStep; split_ifs; rfl
              rw [hstep_nmv]
              exact ⟨Or.inl, fun h => h.elim id fun h => False.elim (hm h.2.1)⟩
          · rw [Finset.disjoint_left]; intro z hz₁ hz₂
            simp only [Finset.mem_filter, C] at hz₁ hz₂
            obtain ⟨hdx1, _, heq_xy⟩ := hmatch_mv z hz₂.2.1
            omega
        let τ : GridVec t n → GridVec t n := fun z =>
          if (z i).val = a ∧ shiftDownVec i z ∈ K then shiftDownVec i z
          else if (z i).val = a - 1 ∧ setCoordVec i a hat z ∈ K then setCoordVec i a hat z
          else z
        have hτ_on : ∀ z ∈ K, τ z ∈ K ∧ τ (τ z) = z := by
          intro z hzK
          by_cases h1 : (z i).val = a ∧ shiftDownVec i z ∈ K
          · have hd_val : (shiftDownVec i z i).val = a - 1 := by simp [shiftDownVec, h1.1]
            have hd_ne : ¬ (shiftDownVec i z i).val = a := by omega
            have hup_eq : setCoordVec i a hat (shiftDownVec i z) = z := by
              funext j; by_cases hji : j = i
              · subst hji; apply Fin.ext; simp [setCoordVec, shiftDownVec, h1.1]
              · simp [setCoordVec, shiftDownVec, hji]
            have hτz : τ z = shiftDownVec i z := by
              unfold τ; split_ifs; rfl
            have hττ : τ (shiftDownVec i z) = setCoordVec i a hat (shiftDownVec i z) := by
              have hA : ¬ ((shiftDownVec i z i).val = a ∧ shiftDownVec i (shiftDownVec i z) ∈ K) :=
                fun h => hd_ne h.1
              have hB : (shiftDownVec i z i).val = a - 1 ∧ setCoordVec i a hat (shiftDownVec i z) ∈ K :=
                ⟨hd_val, hup_eq.symm ▸ hzK⟩
              unfold τ; split_ifs; rfl
            rw [hτz, hττ, hup_eq]
            exact ⟨h1.2, rfl⟩
          · by_cases h2 : (z i).val = a - 1 ∧ setCoordVec i a hat z ∈ K
            · have hu_val : (setCoordVec i a hat z i).val = a := by simp [setCoordVec]
              have hd_eq : shiftDownVec i (setCoordVec i a hat z) = z := by
                funext j; by_cases hji : j = i
                · subst hji; apply Fin.ext; simp [shiftDownVec, setCoordVec, h2.1]
                · simp [shiftDownVec, setCoordVec, hji]
              have hτz : τ z = setCoordVec i a hat z := by
                unfold τ; split_ifs; rfl
              have hττ : τ (setCoordVec i a hat z) = shiftDownVec i (setCoordVec i a hat z) := by
                have hA : (setCoordVec i a hat z i).val = a ∧ shiftDownVec i (setCoordVec i a hat z) ∈ K :=
                  ⟨hu_val, hd_eq.symm ▸ hzK⟩
                unfold τ; split_ifs; rfl
              rw [hτz, hττ, hd_eq]
              exact ⟨h2.2, rfl⟩
            · have hτz : τ z = z := by
                unfold τ; split_ifs; rfl
              rw [hτz, hτz]
              exact ⟨hzK, rfl⟩
        have hNx_le_Ny : (K.filter fun z => M ≤ matchCountOn I x0 (shiftDownStep i a K z)).card ≤
            (K.filter fun z => M ≤ matchCountOn I y0 z).card := by
          refine Finset.card_le_card_of_injOn τ ?_ ?_
          · intro z hz
            simp only [Finset.mem_coe, Finset.mem_filter] at hz ⊢
            refine ⟨(hτ_on z hz.1).1, le_trans hz.2 ?_⟩
            have hco_u : coordEquiv i x0 y0 := coordEquiv_shiftDownVec i x0
            have hco_v : coordEquiv i (shiftDownStep i a K z) (τ z) := by
              refine coordEquiv_trans (coordEquiv_symm (coordEquiv_shiftDownStep i a K z)) ?_
              unfold τ; split_ifs
              · exact coordEquiv_shiftDownVec i z
              · exact coordEquiv_setCoordVec i a hat z
              · exact fun _ _ => rfl
            have hdiff : ∀ (u₁ u₂ v₁ v₂ : GridVec t n), coordEquiv i u₁ u₂ → coordEquiv i v₁ v₂ →
                matchCountOn I u₁ v₁ + (if u₂ i = v₂ i then 1 else 0) =
                  matchCountOn I u₂ v₂ + (if u₁ i = v₁ i then 1 else 0) := by
              intro u₁ u₂ v₁ v₂ hcu hcv
              have hcon : matchCountOn I u₂ v₂ = matchCountOn I u₂ (Function.update v₂ i (v₂ i)) := by
                congr 1; funext j; by_cases hji : j = i <;> simp [Function.update, hji]
              have hbase : ((I.erase i).filter fun j => u₁ j = v₁ j) =
                  (I.erase i).filter fun j => u₂ j = v₂ j := by
                ext j; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨⟨hji, hjI⟩, heq⟩ => ⟨⟨hji, hjI⟩, by rw [← hcu j hji, ← hcv j hji, heq]⟩,
                  fun ⟨⟨hji, hjI⟩, heq⟩ => ⟨⟨hji, hjI⟩, by rw [hcu j hji, hcv j hji, heq]⟩⟩
              have hsplit : ∀ u v : GridVec t n, matchCountOn I u v =
                  ((I.erase i).filter fun j => u j = v j).card + (if u i = v i then 1 else 0) := by
                intro u v; unfold matchCountOn
                by_cases huv : u i = v i
                · have hf : I.filter (fun j => u j = v j) =
                      insert i ((I.erase i).filter fun j => u j = v j) := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                    exact ⟨fun ⟨hjI, he⟩ => by
                        by_cases hji : j = i
                        · exact Or.inl hji
                        · exact Or.inr ⟨⟨hji, hjI⟩, he⟩,
                      fun h => by
                        rcases h with rfl | ⟨⟨_, hjI⟩, he⟩
                        · exact ⟨hiI, huv⟩
                        · exact ⟨hjI, he⟩⟩
                  have hif1 : (if u i = v i then 1 else 0) = 1 := by simp only [huv, ↓reduceIte]
                  rw [hf, Finset.card_insert_of_notMem (by simp), hif1]
                · have hf : I.filter (fun j => u j = v j) = (I.erase i).filter fun j => u j = v j := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_erase]
                    exact ⟨fun ⟨hjI, he⟩ => ⟨⟨fun h => huv (h ▸ he), hjI⟩, he⟩, fun ⟨⟨_, hjI⟩, he⟩ => ⟨hjI, he⟩⟩
                  have hif0 : (if u i = v i then 1 else 0) = 0 := by simp only [huv, ↓reduceIte]
                  rw [hf, hif0, add_zero]
              rw [hsplit u₁ v₁, hsplit u₂ v₂, hbase]
              omega
            have hrel := hdiff x0 y0 (shiftDownStep i a K z) (τ z) hco_u hco_v
            have hind : (if x0 i = shiftDownStep i a K z i then 1 else 0) ≤ if y0 i = τ z i then 1 else 0 := by
              by_cases hxi : x0 i = shiftDownStep i a K z i
              · have hm : (z i).val = a ∧ shiftDownVec i z ∈ K := by
                  by_cases hza : (z i).val = a
                  · by_cases hdz : shiftDownVec i z ∈ K
                    · exact ⟨hza, hdz⟩
                    · exfalso
                      have hs : shiftDownStep i a K z = shiftDownVec i z := by simp [shiftDownStep, hza, hdz]
                      have hv := congrArg Fin.val hxi
                      simp [hs, hx0, shiftDownVec, hza] at hv; omega
                  · exfalso
                    have hs : shiftDownStep i a K z = z := by simp [shiftDownStep, hza]
                    have hv := congrArg Fin.val hxi; simp [hs, hx0] at hv; exact hza hv.symm
                have hτ_dz : τ z = shiftDownVec i z := by
                  unfold τ; simp only [hm, and_self, ↓reduceIte]
                have hy_eq : y0 i = τ z i := Fin.ext (by
                  simp [hτ_dz, y0, shiftDownVec, hx0, hm.1])
                simp [hxi, hy_eq]
              · simp [hxi]
            omega
          · intro z₁ hz₁ z₂ hz₂ heq
            have h1 := (hτ_on z₁ (Finset.mem_coe.mp (Finset.mem_filter.mp hz₁).1)).2
            have h2 := (hτ_on z₂ (Finset.mem_coe.mp (Finset.mem_filter.mp hz₂).1)).2
            rw [← h1, ← h2, heq]
        exact hf.four_point (by omega : _ ≤ (K.filter fun z => M ≤ matchCountOn I x0 z).card)
          hNx_le_Ny (by omega)
      by_cases hxa : (x i).val = a
      · have hsw : swapXY x = shiftDownVec i x := by simp [swapXY, hxa]
        rw [hsw]; exact hcore x hxa
      · have hxm_fn : (x i).val = a - 1 → swapXY x = setCoordVec i a hat x := fun hm => by
          have hne_am : a - 1 ≠ a := by omega
          unfold swapXY; simp only [hm, hne_am, ↓reduceIte]
        by_cases hxm : (x i).val = a - 1
        · have hsw : swapXY x = setCoordVec i a hat x := hxm_fn hxm
          have hd_sw : shiftDownVec i (setCoordVec i a hat x) = x := by
            funext j; by_cases hji : j = i
            · subst hji; apply Fin.ext; simp [shiftDownVec, setCoordVec, hxm]
            · simp [shiftDownVec, setCoordVec, hji]
          have hcore_sw := hcore (setCoordVec i a hat x) (by simp [setCoordVec])
          rw [hd_sw] at hcore_sw
          rw [hsw]; linarith
        · have hsw : swapXY x = x := by simp [swapXY, hxa, hxm]
          have hpt : (ballI I M x ∩ shiftDownStepSet i a K).card = (ballI I M x ∩ K).card := by
            have hball_eq : ballI I M x ∩ K = K.filter fun z => M ≤ matchCountOn I x z := by
              ext z; simp [ballI, and_comm]
            rw [hcard_image x, hball_eq]
            congr 1; ext z; simp only [Finset.mem_filter]
            have heq_m : matchCountOn I x (shiftDownStep i a K z) = matchCountOn I x z := by
              by_cases hm : (z i).val = a ∧ shiftDownVec i z ∉ K
              · have hstep : shiftDownStep i a K z = shiftDownVec i z := by
                  unfold shiftDownStep; split_ifs; rfl
                rw [hstep]
                have hd := matchCountOn_update_diff I i hiI x z
                  ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩
                have hne1 : x i ≠ z i := fun h => hxa (by rw [congrArg Fin.val h, hm.1])
                have hne2 : x i ≠ ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩ := fun h =>
                  hxm (by have := congrArg Fin.val h; simp at this; omega)
                have hc1 : (if x i = z i then 1 else 0) = 0 := by simp only [hne1, ↓reduceIte]
                have hc2 : (if x i = ⟨(z i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩
                    then 1 else 0) = 0 := by simp only [hne2, ↓reduceIte]
                rw [hc1, hc2, add_zero, add_zero] at hd
                exact hd
              · have hstep : shiftDownStep i a K z = z := by
                  unfold shiftDownStep; split_ifs; rfl
                rw [hstep]
            exact ⟨fun ⟨hzK, hle⟩ => ⟨hzK, heq_m ▸ hle⟩, fun ⟨hzK, hle⟩ => ⟨hzK, heq_m.symm ▸ hle⟩⟩
          rw [hsw, hpt]
    have hsum_eq : ∑ x : GridVec t n, f ((ballI I M (swapXY x) ∩ shiftDownStepSet i a K).card) =
        ∑ x : GridVec t n, f ((ballI I M x ∩ shiftDownStepSet i a K).card) :=
      Fintype.sum_equiv (Equiv.ofBijective swapXY hswap_inv.bijective) _ _ fun _ => rfl
    have hsum_eq' : ∑ x : GridVec t n, f ((ballI I M (swapXY x) ∩ K).card) =
        ∑ x : GridVec t n, f ((ballI I M x ∩ K).card) :=
      Fintype.sum_equiv (Equiv.ofBijective swapXY hswap_inv.bijective) _ _ fun _ => rfl
    have htot := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpair_le x)
    simp only [Finset.sum_add_distrib, hsum_eq, hsum_eq'] at htot
    linarith
  · refine Finset.sum_le_sum fun x _ => le_of_eq (congrArg f ?_)
    have hball_eq : ballI I M x ∩ K = K.filter fun z => M ≤ matchCountOn I x z := by
      ext z; simp [ballI, and_comm]
    rw [hcard_image x, hball_eq]
    congr 1; ext z; simp only [Finset.mem_filter]
    have heq_m : matchCountOn I x (shiftDownStep i a K z) = matchCountOn I x z := by
      unfold shiftDownStep; split_ifs
      · exact matchCountOn_update_outside hiI x z _
      · rfl
    exact ⟨fun ⟨hzK, hle⟩ => ⟨hzK, heq_m ▸ hle⟩, fun ⟨hzK, hle⟩ => ⟨hzK, heq_m.symm ▸ hle⟩⟩

/-- Finite sequence of `shiftDownStepSet` moves preserves discrete-concave sums over `GridVec t n`. -/
theorem ReachShiftSteps.concave_sum {t n : Nat} (I : Finset (Fin n)) (M : Nat)
    {f : Nat → ℝ} (hf : IsConcaveNat f) {K K' : Finset (GridVec t n)}
    (h : ReachShiftSteps K K') :
    ∑ x : GridVec t n, f ((ballI I M x ∩ K').card) ≤
      ∑ x : GridVec t n, f ((ballI I M x ∩ K).card) := by
  induction h with
  | refl _ => exact le_rfl
  | step i _ ha1 hat _ ih =>
      exact le_trans ih (shiftDownStepSet_concave_sum I M hf i ha1 hat _)

/-- **ST13 Lemma 4 (`lem:list`, Sum Form):** `shiftDown K` minimizes `∑_x f(|B_{I,M}(x) ∩ K|)`
among all sets reachable by down-shifting for any discrete-concave `f`. -/
theorem st13_lemma4_sum {t n : Nat} (I : Finset (Fin n)) (M : Nat)
    {f : Nat → ℝ} (hf : IsConcaveNat f) (K : Finset (GridVec t n)) :
    ∑ x : GridVec t n, f ((ballI I M x ∩ shiftDown K).card) ≤
      ∑ x : GridVec t n, f ((ballI I M x ∩ K).card) :=
  (st13_lemma3_down K).1.concave_sum I M hf

/-- **ST13 Lemma 4 (`lem:list`, Uniform-Expectation Form):**
For `0 < t`, `E_{x ~ unif}[f(|B_{I,M}(x) ∩ down(K)|)] ≤ E_{x ~ unif}[f(|B_{I,M}(x) ∩ K|)]`. -/
theorem st13_lemma4_list {t n : Nat} [NeZero t] (I : Finset (Fin n)) (M : Nat)
    {f : Nat → ℝ} (hf : IsConcaveNat f) (K : Finset (GridVec t n)) :
    expect (unifProbDist (GridVec t n)) (fun x => f ((ballI I M x ∩ shiftDown K).card)) ≤
      expect (unifProbDist (GridVec t n)) (fun x => f ((ballI I M x ∩ K).card)) := by
  unfold expect unifProbDist
  simp_rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (st13_lemma4_sum I M hf K) (by positivity)

end LemmaFour

/-! ## Section 3: Dense-Coordinate Product Extraction & Exact KL Isoperimetry (`ST13`, Lemma 5 & Theorem 3) -/

section LemmaFiveAndTheoremThree

/-- Exact binomial step inequality: `C(5m, m) < 2 ^ (4 * m)` for every `m ≥ 1` (via `5^5 < 2^{12}`). -/
theorem nat_choose_five_mul_lt (m : Nat) (hm : 1 ≤ m) :
    Nat.choose (5 * m) m < 2 ^ (4 * m) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm' ih =>
      have hratio : 256 * Nat.choose (5 * m + 5) (m + 1) ≤ 3125 * Nat.choose (5 * m) m := by
        have hfac1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 5 * m + 5)
        have hfac0 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 5 * m)
        have hf5 : Nat.factorial (5 * m + 5) =
            (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) * Nat.factorial (5 * m) := by
          simp only [Nat.factorial_succ]; ring
        have hf4 : Nat.factorial (4 * m + 4) =
            (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * Nat.factorial (4 * m) := by
          simp only [Nat.factorial_succ]; ring
        have hsub : 5 * m + 5 - (m + 1) = 4 * m + 4 := by omega
        have hsub0 : 5 * m - m = 4 * m := by omega
        rw [hsub] at hfac1; rw [hsub0] at hfac0
        have hprod_eq : Nat.choose (5 * m + 5) (m + 1) *
            ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) =
            Nat.choose (5 * m) m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
          have hc1 : Nat.choose (5 * m + 5) (m + 1) * (m + 1).factorial * (4 * m + 4).factorial =
              (5 * m + 5).factorial := hfac1
          rw [Nat.factorial_succ m, hf4, hf5, ← hfac0] at hc1
          have hpos_m : 0 < m.factorial * (4 * m).factorial :=
            Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (4 * m))
          have hmul_eq : Nat.choose (5 * m + 5) (m + 1) *
              ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) * (m.factorial * (4 * m).factorial) =
              Nat.choose (5 * m) m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) *
                (m.factorial * (4 * m).factorial) := by
            calc _ = Nat.choose (5 * m + 5) (m + 1) * ((m + 1) * m.factorial) *
                  ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).factorial) := by ring
              _ = _ := by rw [hc1]; ring
          exact Nat.eq_of_mul_eq_mul_right hpos_m hmul_eq
        have hbound_rhs :
            256 * (Nat.choose (5 * m) m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1))) ≤
            3125 * Nat.choose (5 * m) m * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) := by
          have h1 : 4 * (5 * m + 4) ≤ 5 * (4 * m + 4) := by omega
          have h2 : 4 * (5 * m + 3) ≤ 5 * (4 * m + 3) := by omega
          have h3 : 4 * (5 * m + 2) ≤ 5 * (4 * m + 2) := by omega
          have h4 : 4 * (5 * m + 1) ≤ 5 * (4 * m + 1) := by omega
          have h5 : 5 * m + 5 = 5 * (m + 1) := by omega
          calc 256 * (Nat.choose (5 * m) m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)))
              = Nat.choose (5 * m) m * (5 * (m + 1)) *
                  ((4 * (5 * m + 4)) * (4 * (5 * m + 3)) * (4 * (5 * m + 2)) * (4 * (5 * m + 1))) := by
                  rw [h5]; ring
            _ ≤ Nat.choose (5 * m) m * (5 * (m + 1)) *
                  ((5 * (4 * m + 4)) * (5 * (4 * m + 3)) * (5 * (4 * m + 2)) * (5 * (4 * m + 1))) := by gcongr
            _ = _ := by ring
        have hden_pos : 0 < (m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) := by positivity
        have hfin : 256 * Nat.choose (5 * m + 5) (m + 1) *
              ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) ≤
            3125 * Nat.choose (5 * m) m * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) := by
          calc 256 * Nat.choose (5 * m + 5) (m + 1) *
                ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))
              = 256 * (Nat.choose (5 * m + 5) (m + 1) *
                  ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))) := by ring
            _ = _ := by rw [hprod_eq]
            _ ≤ _ := hbound_rhs
        exact Nat.le_of_mul_le_mul_right hfin hden_pos
      have hcho_pos : 0 < Nat.choose (5 * m) m := Nat.choose_pos (by omega)
      have h16 : Nat.choose (5 * m + 5) (m + 1) < 16 * Nat.choose (5 * m) m := by omega
      calc Nat.choose (5 * (m + 1)) (m + 1)
          = Nat.choose (5 * m + 5) (m + 1) := by ring_nf
        _ < 16 * Nat.choose (5 * m) m := h16
        _ < 16 * 2 ^ (4 * m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (4 * (m + 1)) := by rw [show 4 * (m + 1) = 4 + 4 * m by ring, pow_add]; norm_num

/-- **ST13 Lemma 5 (`lem:find-prod`, Repaired `t / 2` and `5 ∣ n`):**
For any nonempty `K ⊆ [t]^{5m}` (`t > 0`, `m ≥ 1`), with `k := ⌊(t / 2) * μ(K)^{5/(4(5m))}⌋₊`,
there exists a vector `x ∈ K` having at least `m = n / 5` coordinates `(x i).val ≥ k`. -/
theorem st13_lemma5_find_prod {t m : Nat} (ht : 0 < t) (hm : 1 ≤ m)
    (K : Finset (GridVec t (5 * m))) (hK : K.Nonempty) :
    let k := Nat.floor ((t / 2 : ℝ) * (muGrid K) ^ (5 / (4 * ((5 * m : Nat) : ℝ))))
    ∃ x ∈ K, m ≤ (Finset.univ.filter fun i : Fin (5 * m) => k ≤ (x i).val).card := by
  intro k
  by_contra hnone
  push Not at hnone
  have hk_le_t : k ≤ t := by
    have hmu_le1 : muGrid K ≤ 1 := by
      unfold muGrid
      have hc : (K.card : ℝ) ≤ ((t : ℝ) ^ (5 * m)) := by
        exact_mod_cast le_trans (Finset.card_le_univ K) (by simp)
      exact (div_le_one (by positivity : (0 : ℝ) < (t : ℝ) ^ (5 * m))).mpr hc
    have hpow_le1 : (muGrid K) ^ (5 / (4 * ((5 * m : Nat) : ℝ))) ≤ 1 :=
      Real.rpow_le_one (by unfold muGrid; positivity) hmu_le1 (by positivity)
    have hle_half : (t / 2 : ℝ) * (muGrid K) ^ (5 / (4 * ((5 * m : Nat) : ℝ))) ≤ (t : ℝ) / 2 :=
      mul_le_of_le_one_right (by positivity) hpow_le1
    have hfloor_le : (k : ℝ) ≤ (t : ℝ) / 2 :=
      le_trans (Nat.floor_le (by unfold muGrid; positivity)) hle_half
    have ht2 : (k : ℝ) ≤ (t : ℝ) := le_trans hfloor_le (by linarith [show (0 : ℝ) ≤ t by positivity])
    exact_mod_cast ht2
  let setsI : Finset (Fin (5 * m)) → Fin (5 * m) → Finset (Fin t) := fun J j =>
    if j ∈ J then Finset.univ.filter fun v : Fin t => v.val < k else Finset.univ
  let covers := (Finset.powersetCard (4 * m) (Finset.univ : Finset (Fin (5 * m)))).biUnion
    fun J => gridProd (setsI J)
  have hK_sub : K ⊆ covers := by
    intro x hx
    have hlt_m : (Finset.univ.filter fun i : Fin (5 * m) => k ≤ (x i).val).card < m := hnone x hx
    let good := Finset.univ.filter fun i : Fin (5 * m) => (x i).val < k
    have hgood_ge : 4 * m ≤ good.card := by
      have hsum : good.card + (Finset.univ.filter fun i : Fin (5 * m) => k ≤ (x i).val).card = 5 * m := by
        have hdisj : Disjoint good (Finset.univ.filter fun i : Fin (5 * m) => k ≤ (x i).val) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [good, Finset.mem_filter] at h1 h2; omega
        rw [← Finset.card_union_of_disjoint hdisj]
        have hu : good ∪ (Finset.univ.filter fun i : Fin (5 * m) => k ≤ (x i).val) = Finset.univ := by
          ext i; simp only [good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (Nat.lt_or_ge _ _)
        rw [hu, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hgood_ge
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩, ?_⟩
    simp only [gridProd, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    by_cases hj : j ∈ J
    · simp only [setsI, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp (hJsub hj)).2
    · simp [setsI, hj]
  have hcov_card : (covers.card : ℝ) ≤ (Nat.choose (5 * m) m : ℝ) * (t : ℝ) ^ m * (k : ℝ) ^ (4 * m) := by
    have h1 : covers.card ≤ ∑ J ∈ Finset.powersetCard (4 * m) Finset.univ, (gridProd (setsI J)).card :=
      Finset.card_biUnion_le
    have hterm : ∀ J ∈ Finset.powersetCard (4 * m) (Finset.univ : Finset (Fin (5 * m))),
        (gridProd (setsI J)).card = t ^ m * k ^ (4 * m) := by
      intro J hJ
      rw [gridProd_card]
      have hJcard : J.card = 4 * m := (Finset.mem_powersetCard.mp hJ).2
      have hsplit : (∏ j : Fin (5 * m), (setsI J j).card) =
          (∏ j ∈ (Finset.univ \ J), (setsI J j).card) * (∏ j ∈ J, (setsI J j).card) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ J)]
      rw [hsplit]
      have hA : (∏ j ∈ Finset.univ \ J, (setsI J j).card) = t ^ m := by
        have hc : (Finset.univ \ J).card = m := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJcard]; omega
        calc ∏ j ∈ Finset.univ \ J, (setsI J j).card
            = ∏ _j ∈ Finset.univ \ J, t := Finset.prod_congr rfl fun j hj => by
                have hnj : j ∉ J := (Finset.mem_sdiff.mp hj).2
                simp [setsI, hnj]
          _ = t ^ m := by rw [Finset.prod_const, hc]
      have hB : (∏ j ∈ J, (setsI J j).card) = k ^ (4 * m) := by
        have hc_k : (Finset.univ.filter fun v : Fin t => v.val < k).card = k := by
          refine Finset.card_eq_of_bijective (fun a ha => ⟨a, Nat.lt_of_lt_of_le ha hk_le_t⟩) ?_ ?_ ?_
          · intro v hv; simp only [Finset.mem_filter] at hv; exact ⟨v.val, hv.2, Fin.ext rfl⟩
          · intro a ha; simp [ha]
          · intro a₁ _ a₂ _ heq; exact congrArg Fin.val heq
        calc ∏ j ∈ J, (setsI J j).card
            = ∏ _j ∈ J, k := Finset.prod_congr rfl fun j hj => by simp [setsI, hj, hc_k]
          _ = k ^ (4 * m) := by rw [Finset.prod_const, hJcard]
      rw [hA, hB]
    have h2 : (∑ J ∈ Finset.powersetCard (4 * m) (Finset.univ : Finset (Fin (5 * m))), (gridProd (setsI J)).card) =
        Nat.choose (5 * m) m * (t ^ m * k ^ (4 * m)) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, show Nat.choose (5 * m) (4 * m) = Nat.choose (5 * m) m from by
          rw [← Nat.choose_symm (by omega : 4 * m ≤ 5 * m), show 5 * m - 4 * m = m by omega], smul_eq_mul]
    have hle_nat := le_trans h1 (le_of_eq h2)
    have hle_r : (covers.card : ℝ) ≤ ((Nat.choose (5 * m) m * (t ^ m * k ^ (4 * m)) : Nat) : ℝ) := by
      exact_mod_cast hle_nat
    push_cast at hle_r; linarith
  have hK_le_cov : (K.card : ℝ) ≤ (covers.card : ℝ) := by exact_mod_cast Finset.card_le_card hK_sub
  have hlt_K : (Nat.choose (5 * m) m : ℝ) * (t : ℝ) ^ m * (k : ℝ) ^ (4 * m) < (K.card : ℝ) := by
    have hk_bound : (k : ℝ) ≤ (t / 2 : ℝ) * (muGrid K) ^ (5 / (4 * ((5 * m : Nat) : ℝ))) :=
      Nat.floor_le (by unfold muGrid; positivity)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hmu_pos : 0 < muGrid K := by
      unfold muGrid; exact div_pos (by exact_mod_cast hK.card_pos) (by positivity)
    have hk_pow : (k : ℝ) ^ (4 * m) ≤ ((t / 2 : ℝ) ^ (4 * m)) * muGrid K := by
      have h1 : (k : ℝ) ^ (4 * m) ≤ ((t / 2 : ℝ) * (muGrid K) ^ (5 / (4 * ((5 * m : Nat) : ℝ)))) ^ (4 * m) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk_bound (4 * m)
      rw [mul_pow, ← Real.rpow_natCast ((muGrid K) ^ _), ← Real.rpow_mul hmu_pos.le] at h1
      have hexp : (5 / (4 * ((5 * m : Nat) : ℝ))) * ((4 * m : Nat) : ℝ) = 1 := by
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        push_cast; field_simp [hm0]
      rw [hexp, Real.rpow_one] at h1
      exact h1
    have hcho_lt : (Nat.choose (5 * m) m : ℝ) < (2 : ℝ) ^ (4 * m) := by
      exact_mod_cast nat_choose_five_mul_lt m hm
    have hterm_eq : (2 : ℝ) ^ (4 * m) * (t : ℝ) ^ m * (((t / 2 : ℝ) ^ (4 * m)) * muGrid K) = (K.card : ℝ) := by
      unfold muGrid
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      rw [div_pow, show (t : ℝ) ^ (5 * m) = (t : ℝ) ^ m * (t : ℝ) ^ (4 * m) by rw [← pow_add]; congr 1; omega]
      field_simp [ht_ne]
    have hpos_tk : 0 ≤ (t : ℝ) ^ m * (k : ℝ) ^ (4 * m) := by positivity
    by_cases hkz : k = 0
    · simp only [hkz, Nat.cast_zero, ne_eq, show 4 * m ≠ 0 by omega, not_false_eq_true, zero_pow, mul_zero]
      exact_mod_cast hK.card_pos
    · have hk_pos : 0 < (t : ℝ) ^ m * (k : ℝ) ^ (4 * m) := by
        have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hkz
        positivity
      calc (Nat.choose (5 * m) m : ℝ) * (t : ℝ) ^ m * (k : ℝ) ^ (4 * m)
          = (Nat.choose (5 * m) m : ℝ) * ((t : ℝ) ^ m * (k : ℝ) ^ (4 * m)) := by ring
        _ < (2 : ℝ) ^ (4 * m) * ((t : ℝ) ^ m * (k : ℝ) ^ (4 * m)) := mul_lt_mul_of_pos_right hcho_lt hk_pos
        _ ≤ (2 : ℝ) ^ (4 * m) * ((t : ℝ) ^ m * (((t / 2 : ℝ) ^ (4 * m)) * muGrid K)) := by gcongr
        _ = (K.card : ℝ) := by rw [← mul_assoc, hterm_eq]
  linarith

/-- Unusual logarithm `log₀(c) := if c = 0 then -1 else log₂(c)` from ST13 Theorem 3(ii). -/
noncomputable def logZero (c : Nat) : ℝ :=
  if c = 0 then -1 else Real.logb 2 (c : ℝ)

/-- Empty-vs-nonempty concave test function `f(0) = -1, f(l > 0) = 0` from ST13 Theorem 3(i). -/
noncomputable def nonemptyConcave (c : Nat) : ℝ :=
  if c = 0 then -1 else 0

/-- `nonemptyConcave` is discretely concave on `Nat`. -/
theorem isConcaveNat_nonemptyConcave : IsConcaveNat nonemptyConcave := fun k => by
  cases k with
  | zero => simp [nonemptyConcave]
  | succ k => simp [nonemptyConcave]

/-- `logZero` is discretely concave on `Nat`. -/
theorem isConcaveNat_logZero : IsConcaveNat logZero := fun k => by
  cases k with
  | zero =>
      simp only [logZero, Nat.zero_add, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat,
        one_ne_zero, Nat.cast_one, Real.logb_one, mul_zero]
      rw [Real.logb_self_eq_one (by norm_num)]; linarith
  | succ k =>
      have hk1 : (0 : ℝ) < (k + 1 : Nat) := by positivity
      have hk3 : (0 : ℝ) < (k + 3 : Nat) := by positivity
      simp only [logZero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ↓reduceIte]
      have hlog_add : Real.logb 2 ((k + 1 + 2 : Nat) : ℝ) + Real.logb 2 ((k + 1 : Nat) : ℝ) =
          Real.logb 2 (((k + 1 + 2 : Nat) : ℝ) * ((k + 1 : Nat) : ℝ)) :=
        (Real.logb_mul (by positivity) hk1.ne').symm
      have hlog_sq : 2 * Real.logb 2 ((k + 1 + 1 : Nat) : ℝ) =
          Real.logb 2 (((k + 1 + 1 : Nat) : ℝ) * ((k + 1 + 1 : Nat) : ℝ)) := by
        rw [two_mul, Real.logb_mul (by positivity) (by positivity)]
      rw [hlog_add, hlog_sq]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      push_cast; nlinarith

/-- Exact KL-Chernoff constant for ST13 Theorem 3: if `0 < γ`, `4 * γ ≤ δ`, and `δ < 1`,
then `γ * ln 5 ≤ klDiv γ δ`. -/
theorem klDiv_four_mul_ge_log_five {γ δ : ℝ} (hγ : 0 < γ) (h4 : 4 * γ ≤ δ) (hδ1 : δ < 1) :
    γ * Real.log 5 ≤ klDiv γ δ := by
  let g : ℝ → ℝ := fun d => γ * Real.log (γ / d) + (1 - γ) * Real.log ((1 - γ) / (1 - d))
  have hg_mono : MonotoneOn g (Set.Icc (4 * γ) δ) := by
    have hderiv : ∀ d ∈ Set.Ioo (3 * γ) 1,
        HasDerivAt g ((d - γ) / (d * (1 - d))) d := by
      intro d hd
      have hd0 : 0 < d := by linarith [hd.1]
      have hd1 : 0 < 1 - d := by linarith [hd.2]
      have hγ1 : 0 < 1 - γ := by linarith [hd.1, hd.2]
      have h1 : HasDerivAt (fun x : ℝ => γ * Real.log (γ / x)) (γ * (-1 / d)) d := by
        have hinv : HasDerivAt (fun x : ℝ => γ / x) (-γ / d ^ 2) d := by
          convert (hasDerivAt_const d γ).div (hasDerivAt_id' d) hd0.ne' using 1
          ring
        have hlog := hinv.log (div_pos hγ hd0).ne'
        convert hlog.const_mul γ using 1
        field_simp [hγ.ne', hd0.ne']
      have h2 : HasDerivAt (fun x : ℝ => (1 - γ) * Real.log ((1 - γ) / (1 - x)))
          ((1 - γ) / (1 - d)) d := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) d := by
          simpa using (hasDerivAt_id d).const_sub 1
        have hdiv : HasDerivAt (fun x : ℝ => (1 - γ) / (1 - x)) ((1 - γ) / (1 - d) ^ 2) d := by
          have := (hasDerivAt_const d (1 - γ)).div hsub hd1.ne'
          convert this using 1; ring
        have hlog := hdiv.log (div_pos hγ1 hd1).ne'
        convert hlog.const_mul (1 - γ) using 1
        field_simp [hγ1.ne', hd1.ne']
      convert h1.add h2 using 1
      field_simp [hd0.ne', hd1.ne']; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc (4 * γ) δ) ?_ ?_ ?_
    · intro d hd
      exact (hderiv d ⟨by linarith [hd.1], by linarith [hd.2]⟩).continuousAt.continuousWithinAt
    · intro d hd
      have h' : d ∈ Set.Icc (4 * γ) δ := interior_subset hd
      exact (hderiv d ⟨by linarith [h'.1], by linarith [h'.2]⟩).differentiableAt.differentiableWithinAt
    · intro d hd
      have h' : d ∈ Set.Icc (4 * γ) δ := interior_subset hd
      rw [(hderiv d ⟨by linarith [h'.1], by linarith [h'.2]⟩).deriv]
      exact div_nonneg (by linarith [h'.1]) (mul_nonneg (by linarith [h'.1]) (by linarith [h'.2]))
  have hge4 : g (4 * γ) ≤ g δ := hg_mono ⟨le_rfl, h4⟩ ⟨h4, le_rfl⟩ h4
  have hlog_inv : γ * Real.log (γ / (4 * γ)) = - (γ * Real.log 4) := by
    rw [show γ / (4 * γ) = (4 : ℝ)⁻¹ by field_simp [hγ.ne'], Real.log_inv]; ring
  have h1mγ : 0 < 1 - γ := by linarith
  have h1m4γ : 0 < 1 - 4 * γ := by linarith
  have hlog_sub : 3 * γ ≤ (1 - γ) * Real.log ((1 - γ) / (1 - 4 * γ)) := by
    have hinv := Real.log_le_sub_one_of_pos (div_pos h1m4γ h1mγ)
    rw [show (1 - 4 * γ) / (1 - γ) = ((1 - γ) / (1 - 4 * γ))⁻¹ by field_simp [h1mγ.ne', h1m4γ.ne'],
      Real.log_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hinv) h1mγ.le
    rw [neg_neg, show ((1 - γ) / (1 - 4 * γ))⁻¹ = (1 - 4 * γ) / (1 - γ) by field_simp] at hmul
    have heq : (1 - γ) * -((1 - 4 * γ) / (1 - γ) - 1) = 3 * γ := by field_simp [h1mγ.ne']; ring
    linarith
  have hlog20 : Real.log 5 + Real.log 4 ≤ 3 := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he3 : (20 : ℝ) ≤ Real.exp 3 := by
      have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h27 : (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
      exact h27.trans (pow_le_pow_left₀ (by norm_num) he1.le 3 |> fun h => h.trans_eq hpow.symm)
    have hlog20_le : Real.log 20 ≤ 3 := by
      rw [← Real.log_exp 3]; exact Real.log_le_log (by norm_num) he3
    rw [show (20 : ℝ) = 5 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at hlog20_le
    exact hlog20_le
  have hkl_eq : g δ = klDiv γ δ := rfl
  nlinarith [show g (4 * γ) = γ * Real.log (γ / (4 * γ)) + (1 - γ) * Real.log ((1 - γ) / (1 - 4 * γ)) from rfl]

private theorem hasAllSubsetProdBound_grid_ge {t n k : Nat} [NeZero t] (hkt : k ≤ t)
    (I : Finset (Fin n)) :
    HasAllSubsetProdBound (unifProbDist (GridVec t n))
      (fun j (x : GridVec t n) => decide (j ∈ I ∧ k ≤ (x j).val)) (1 - (k : ℝ) / (t : ℝ)) := by
  classical
  have ht : 0 < t := NeZero.pos t
  intro J
  let X : Fin n → GridVec t n → Bool := fun j x => decide (j ∈ I ∧ k ≤ (x j).val)
  by_cases hJI : J ⊆ I
  · let sets : Fin n → Finset (Fin t) := fun j =>
      if j ∈ J then Finset.univ.filter fun v : Fin t => k ≤ v.val else Finset.univ
    have hind : ∀ x : GridVec t n, subsetProd X J x = if x ∈ gridProd sets then 1 else 0 := by
      intro x
      unfold subsetProd boolInd gridProd
      by_cases hx : ∀ j ∈ J, k ≤ (x j).val
      · have hxm : x ∈ Finset.univ.filter fun y => ∀ j : Fin n, y j ∈ sets j := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro j; by_cases hj : j ∈ J
          · simp [sets, hj, hx j hj]
          · simp [sets, hj]
        simp only [hxm, ↓reduceIte]
        exact Finset.prod_eq_one fun j hj => by simp [X, hJI hj, hx j hj]
      · have hnxm : x ∉ Finset.univ.filter fun y => ∀ j : Fin n, y j ∈ sets j := by
          intro hmem; apply hx; intro j hj
          have hmem_j := (Finset.mem_filter.mp hmem).2 j
          simp only [sets, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_j
          exact hmem_j
        simp only [hnxm, ↓reduceIte]
        push Not at hx; obtain ⟨j, hjJ, hlt⟩ := hx
        exact Finset.prod_eq_zero hjJ (by simp [X, hlt])
    have hexp_eq : expect (unifProbDist (GridVec t n)) (subsetProd X J) =
        ((gridProd sets).card : ℝ) / ((t : ℝ) ^ n) := by
      have hcard_univ : Fintype.card (GridVec t n) = t ^ n := by
        dsimp only [GridVec]; simp
      unfold expect unifProbDist
      simp_rw [hind, ← Finset.mul_sum]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hf_eq : (Finset.univ.filter fun x : GridVec t n => x ∈ gridProd sets) = gridProd sets := by
        ext x; simp
      rw [hf_eq, hcard_univ, Nat.cast_pow, inv_mul_eq_div]
    rw [hexp_eq, gridProd_card]
    have hsplit : (∏ j : Fin n, (sets j).card) = (t - k) ^ J.card * t ^ (n - J.card) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ J)]
      have hc_diff : (Finset.univ \ J).card = n - J.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
      have hA : (∏ j ∈ Finset.univ \ J, (sets j).card) = t ^ (n - J.card) := by
        calc ∏ j ∈ Finset.univ \ J, (sets j).card
            = ∏ _j ∈ Finset.univ \ J, t := Finset.prod_congr rfl fun j hj => by
                simp [sets, (Finset.mem_sdiff.mp hj).2]
          _ = t ^ (n - J.card) := by rw [Finset.prod_const, hc_diff]
      have hB : (∏ j ∈ J, (sets j).card) = (t - k) ^ J.card := by
        have hc_ge : (Finset.univ.filter fun v : Fin t => k ≤ v.val).card = t - k := by
          refine Finset.card_eq_of_bijective (fun a ha => ⟨k + a, by omega⟩) ?_ ?_ ?_
          · intro v hv; simp only [Finset.mem_filter] at hv
            exact ⟨v.val - k, by omega, Fin.ext (by simp; omega)⟩
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro a₁ _ a₂ _ heq; have := congrArg Fin.val heq; simp at this; omega
        calc ∏ j ∈ J, (sets j).card
            = ∏ _j ∈ J, (t - k) := Finset.prod_congr rfl fun j hj => by simp [sets, hj, hc_ge]
          _ = (t - k) ^ J.card := by rw [Finset.prod_const]
      rw [hA, hB, mul_comm]
    rw [hsplit]
    have htk : (((t - k : Nat) : ℝ) / (t : ℝ)) = 1 - (k : ℝ) / (t : ℝ) := by
      have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [Nat.cast_sub hkt]; field_simp [ht_ne]
    push_cast
    have ht_pow : (t : ℝ) ^ n = (t : ℝ) ^ J.card * (t : ℝ) ^ (n - J.card) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_trans (Finset.card_le_univ J) (by simp))]
    have ht_ne2 : (t : ℝ) ^ (n - J.card) ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht.ne')
    rw [ht_pow, mul_div_mul_right _ _ ht_ne2, ← div_pow, htk]
  · obtain ⟨j₀, hj₀J, hj₀I⟩ := Finset.not_subset.mp hJI
    have hz : expect (unifProbDist (GridVec t n)) (subsetProd X J) = 0 := by
      unfold expect; refine Finset.sum_eq_zero fun x _ => ?_
      have hprod0 : subsetProd X J x = 0 :=
        Finset.prod_eq_zero hj₀J (by simp [X, hj₀I, boolInd])
      rw [hprod0, mul_zero]
    rw [hz]
    exact pow_nonneg (by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      rw [sub_nonneg, div_le_one ht_pos]; exact_mod_cast hkt) _

/-- **ST13 Theorem 3 (`thm:isoperimetry`, Repaired `5 ∣ n`, `t / 2`, Exact `5^{-M}` KL Tail):**
For `t > 0`, `m ≥ 1`, `n = 5 * m`, and nonempty `S ⊆ [t]^n`, setting
`k := ⌊(t / 2) * μ(S)^{5/(4n)}⌋₊` (assuming `1 ≤ k`) and `M := (n * k) / (20 * t)`:
there exist `T ⊆ S` (`|T| = k^m`), `x'_e ∈ S \ T`, and `I ⊆ Fin n` (`|I| = m`) such that:
(i) `Pr_{x ~ unif}[B_{I,M}(x) ∩ T = ∅] ≤ 5^{-M}`;
(ii) if `2 ≤ k`, then `E_{x ~ unif}[logZero(|B_{I,M}(x) ∩ T|)] ≥ (m - M) log₂ k - n log₂ k / 5^M`. -/
theorem st13_theorem3_isoperimetry {t m : Nat} [NeZero t] (hm : 1 ≤ m)
    (S : Finset (GridVec t (5 * m))) (hS : S.Nonempty)
    (hk1 : 1 ≤ Nat.floor ((t / 2 : ℝ) * (muGrid S) ^ (5 / (4 * ((5 * m : Nat) : ℝ))))) :
    let k := Nat.floor ((t / 2 : ℝ) * (muGrid S) ^ (5 / (4 * ((5 * m : Nat) : ℝ))))
    let M := (5 * m * k) / (20 * t)
    ∃ (T : Finset (GridVec t (5 * m))) (x_e : GridVec t (5 * m)) (I : Finset (Fin (5 * m))),
      T ⊆ S ∧ T.card = k ^ m ∧ x_e ∈ S ∧ x_e ∉ T ∧ I.card = m ∧
      probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (ballI I M x ∩ T).card = 0) ≤
        (5 : ℝ) ^ (-(M : ℝ)) ∧
      (2 ≤ k →
        ((m : ℝ) - (M : ℝ)) * Real.logb 2 (k : ℝ) -
          ((5 * m : Nat) : ℝ) * Real.logb 2 (k : ℝ) / (5 : ℝ) ^ (M : ℝ) ≤
          expect (unifProbDist (GridVec t (5 * m))) fun x => logZero (ballI I M x ∩ T).card) := by
  have ht : 0 < t := NeZero.pos t
  intro k M
  have hk_le_half : (k : ℝ) ≤ (t : ℝ) / 2 := by
    have hmu_le1 : muGrid S ≤ 1 := by
      unfold muGrid
      have hc : (S.card : ℝ) ≤ ((t : ℝ) ^ (5 * m)) := by
        exact_mod_cast le_trans (Finset.card_le_univ S) (by simp)
      exact (div_le_one (by positivity : (0 : ℝ) < (t : ℝ) ^ (5 * m))).mpr hc
    have hpow_le1 : (muGrid S) ^ (5 / (4 * ((5 * m : Nat) : ℝ))) ≤ 1 :=
      Real.rpow_le_one (by unfold muGrid; positivity) hmu_le1 (by positivity)
    exact le_trans (Nat.floor_le (by unfold muGrid; positivity))
      (mul_le_of_le_one_right (by positivity) hpow_le1)
  have hk_le_t : k ≤ t := by
    have : (k : ℝ) ≤ (t : ℝ) := le_trans hk_le_half (by linarith [show (0 : ℝ) ≤ t by positivity])
    exact_mod_cast this
  have hM_le_m : M ≤ m := by
    have h4M : M * (4 * t) ≤ m * k := by
      have hdiv : M = (m * k) / (4 * t) := by
        dsimp only [M]
        rw [show 5 * m * k = 5 * (m * k) by ring, show 20 * t = 5 * (4 * t) by ring,
          Nat.mul_div_mul_left _ _ (by decide : 0 < 5)]
      rw [hdiv]; exact Nat.div_mul_le_self _ _
    have hmt : M * (4 * t) ≤ m * t := le_trans h4M (Nat.mul_le_mul_left m hk_le_t)
    have hle_mt : M ≤ m * t := by nlinarith
    nlinarith
  have hshift := st13_lemma3_down S
  have hdown_ne : (shiftDown S).Nonempty := by
    rw [← Finset.card_pos, hshift.2.1]; exact hS.card_pos
  have hmu_eq : muGrid (shiftDown S) = muGrid S := by
    unfold muGrid; rw [hshift.2.1]
  have hlem5 := st13_lemma5_find_prod ht hm (shiftDown S) hdown_ne
  rw [hmu_eq] at hlem5
  obtain ⟨x_star, hx_down, hdense⟩ := hlem5
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hdense
  have hI_prop : ∀ j ∈ I, k ≤ (x_star j).val := fun j hj => (Finset.mem_filter.mp (hI_sub hj)).2
  let x' : GridVec t (5 * m) := fun j => if j ∈ I then ⟨k - 1, by omega⟩ else ⟨0, ht⟩
  have hx'_le : ∀ j : Fin (5 * m), x' j ≤ x_star j := fun j => by
    by_cases hj : j ∈ I
    · simp only [x', hj, ↓reduceIte]; change k - 1 ≤ (x_star j).val; have := hI_prop j hj; omega
    · simp only [x', hj, ↓reduceIte]; exact Fin.zero_le _
  have hx'_mem : x' ∈ shiftDown S := (hshift.2.2.2 x_star hx_down).1 (by
    simp only [boxOfVec, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx'_le)
  obtain ⟨hbox_sub, T, hT_sub, hT_down⟩ := hshift.2.2.2 x' hx'_mem
  have hP_card : (boxOfVec x').card = k ^ m := by
    rw [boxOfVec_card, ← Finset.prod_sdiff (Finset.subset_univ I)]
    have hA : (∏ j ∈ Finset.univ \ I, ((x' j).val + 1)) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [x', (Finset.mem_sdiff.mp hj).2]
    have hB : (∏ j ∈ I, ((x' j).val + 1)) = k ^ m := by
      calc ∏ j ∈ I, ((x' j).val + 1)
          = ∏ _j ∈ I, k := Finset.prod_congr rfl fun j hj => by simp [x', hj]; omega
        _ = k ^ m := by rw [Finset.prod_const, hI_card]
    rw [hA, hB, one_mul]
  have hT_card : T.card = k ^ m := by
    have := (st13_lemma3_down T).2.1
    rw [hT_down, hP_card] at this; exact this.symm
  have hbox_star_card : k ^ m < (boxOfVec x_star).card := by
    rw [boxOfVec_card]
    have hle_prod : (k + 1) ^ m ≤ ∏ j : Fin (5 * m), ((x_star j).val + 1) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ I)]
      have hA : 1 ≤ ∏ j ∈ Finset.univ \ I, ((x_star j).val + 1) :=
        Finset.one_le_prod fun _ _ => Nat.succ_pos _
      have hB : (k + 1) ^ m ≤ ∏ j ∈ I, ((x_star j).val + 1) := by
        calc (k + 1) ^ m = ∏ _j ∈ I, (k + 1) := by rw [Finset.prod_const, hI_card]
          _ ≤ ∏ j ∈ I, ((x_star j).val + 1) := Finset.prod_le_prod fun j hj => by
              have := hI_prop j hj; omega
      calc (k + 1) ^ m = 1 * (k + 1) ^ m := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul hA hB
    have hlt_pow : k ^ m < (k + 1) ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
    exact lt_of_lt_of_le hlt_pow hle_prod
  have hT_lt_S : T.card < S.card := by
    rw [hT_card, ← hshift.2.1]
    exact lt_of_lt_of_le hbox_star_card (Finset.card_le_card (hshift.2.2.2 x_star hx_down).1)
  have hex_xe : ∃ x_e ∈ S, x_e ∉ T := by
    by_contra hnone; push Not at hnone
    have : S.card ≤ T.card := Finset.card_le_card hnone
    omega
  obtain ⟨x_e, hx_e_S, hx_e_notT⟩ := hex_xe
  have hbox_empty : ∀ x : GridVec t (5 * m), (ballI I M x ∩ boxOfVec x').card = 0 ↔
      (I.filter fun j => (x j).val < k).card < M := by
    intro x
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hemp
      by_contra hge; push Not at hge
      obtain ⟨J₀, hJ₀_sub, hJ₀_card⟩ := Finset.exists_subset_card_eq hge
      let y : GridVec t (5 * m) := fun j =>
        if j ∈ I then (if j ∈ J₀ then x j else ⟨0, ht⟩) else ⟨0, ht⟩
      have hy_box : y ∈ boxOfVec x' := by
        simp only [boxOfVec, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j; by_cases hjI : j ∈ I
        · by_cases hj0 : j ∈ J₀
          · have hj_lt := (Finset.mem_filter.mp (hJ₀_sub hj0)).2
            simp only [y, x', hjI, hj0, ↓reduceIte]; change (x j).val ≤ k - 1; omega
          · simp only [y, x', hjI, hj0, ↓reduceIte]; exact Fin.zero_le _
        · simp only [y, x', hjI, ↓reduceIte]; exact Fin.zero_le _
      have hy_ball : y ∈ ballI I M x := by
        dsimp only [ballI]; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold matchCountOn
        rw [← hJ₀_card]
        refine Finset.card_le_card fun j hj0 => ?_
        have hjI : j ∈ I := (Finset.mem_filter.mp (hJ₀_sub hj0)).1
        simp only [Finset.mem_filter]
        exact ⟨hjI, by simp [y, hjI, hj0]⟩
      exact hemp y (Finset.mem_inter.mpr ⟨hy_ball, hy_box⟩)
    · intro hlt y hy
      have hym := Finset.mem_inter.mp hy
      have hy_ball := (Finset.mem_filter.mp hym.1).2
      have hy_box := Finset.mem_filter.mp hym.2
      have hsub : (I.filter fun j => x j = y j) ⊆ I.filter fun j => (x j).val < k := by
        intro j hj
        simp only [Finset.mem_filter] at hj ⊢
        have hjy := hy_box.2 j
        simp only [x', hj.1, ↓reduceIte] at hjy
        exact ⟨hj.1, by rw [hj.2]; exact lt_of_le_of_lt hjy (by omega : k - 1 < k)⟩
      have hle := Finset.card_le_card hsub
      unfold matchCountOn at hy_ball; omega
  have hchernoff : probEvent (unifProbDist (GridVec t (5 * m)))
      (fun x => (I.filter fun j => (x j).val < k).card < M) ≤ (5 : ℝ) ^ (-(M : ℝ)) := by
    by_cases hM0 : M = 0
    · have hz : probEvent (unifProbDist (GridVec t (5 * m)))
          (fun x => (I.filter fun j => (x j).val < k).card < M) = 0 := by
        unfold probEvent; refine Finset.sum_eq_zero fun x _ => ?_; simp [hM0]
      rw [hz]; positivity
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      let eqvI := I.equivFin
      let X : Fin m → GridVec t (5 * m) → Bool := fun r x =>
        decide ((x (eqvI.symm ⟨r.val, by rw [hI_card]; exact r.isLt⟩).val).val < k)
      have hhit_eq : ∀ x : GridVec t (5 * m), hitCount X x = (I.filter fun j => (x j).val < k).card := by
        intro x
        unfold hitCount PNP.IK10MomentMethodChernoffCore.hitSet
        refine Finset.card_bij (fun r _ => (eqvI.symm ⟨r.val, by rw [hI_card]; exact r.isLt⟩).val) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, X] at hr ⊢
          exact ⟨(eqvI.symm _).property, hr⟩
        · intro r₁ _ r₂ _ heq
          have hsub_eq : eqvI.symm ⟨r₁.val, by rw [hI_card]; exact r₁.isLt⟩ =
              eqvI.symm ⟨r₂.val, by rw [hI_card]; exact r₂.isLt⟩ := Subtype.ext heq
          exact Fin.ext (by simpa using congrArg Fin.val (eqvI.symm.injective hsub_eq))
        · intro j hj
          simp only [Finset.mem_filter] at hj
          let r0 : Fin m := ⟨(eqvI ⟨j, hj.1⟩).val, Nat.lt_of_lt_of_eq (eqvI ⟨j, hj.1⟩).isLt hI_card⟩
          have hr0_eq : eqvI.symm ⟨r0.val, by exact Nat.lt_of_lt_of_eq r0.isLt hI_card.symm⟩ = ⟨j, hj.1⟩ := by
            have hin_eq : (⟨r0.val, Nat.lt_of_lt_of_eq r0.isLt hI_card.symm⟩ : Fin I.card) = eqvI ⟨j, hj.1⟩ :=
              Fin.ext rfl
            rw [hin_eq, eqvI.symm_apply_apply]
          refine ⟨r0, ?_, by simp [hr0_eq]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, X]
          simpa [hr0_eq] using hj.2
      have hmono_ev : probEvent (unifProbDist (GridVec t (5 * m)))
          (fun x => (I.filter fun j => (x j).val < k).card < M) ≤
          probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (hitCount X x : ℝ) ≤ ((M : ℝ) / m) * (m : ℝ)) := by
        refine probEvent_mono _ fun x hx => ?_
        rw [hhit_eq x]
        have hlt_r : ((I.filter fun j => (x j).val < k).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : _ ≤ M)
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        rwa [div_mul_cancel₀ _ hm_ne]
      let γ : ℝ := (M : ℝ) / (m : ℝ)
      let δ : ℝ := (k : ℝ) / (t : ℝ)
      have h4γδ : 4 * γ ≤ δ := by
        have h4M : M * (4 * t) ≤ m * k := by
          have hdiv : M = (m * k) / (4 * t) := by
            dsimp only [M]
            rw [show 5 * m * k = 5 * (m * k) by ring, show 20 * t = 5 * (4 * t) by ring,
              Nat.mul_div_mul_left _ _ (by decide : 0 < 5)]
          rw [hdiv]; exact Nat.div_mul_le_self _ _
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
        dsimp only [γ, δ]
        rw [mul_div_assoc', div_le_div_iff₀ hm_pos ht_pos]
        have h4mt_le : 4 * M * t ≤ k * m := by nlinarith
        exact_mod_cast h4mt_le
      have hγ0 : 0 < γ := div_pos (by exact_mod_cast hM1) (by exact_mod_cast hm)
      have hγδ : γ < δ := by linarith
      have hδ1 : δ < 1 := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
        have hle_half_div : (k : ℝ) / (t : ℝ) ≤ 1 / 2 := (div_le_iff₀ ht_pos).mpr (by linarith)
        linarith
      have hComp : HasAllSubsetProdBound (unifProbDist (GridVec t (5 * m)))
          (fun r x => !X r x) (1 - δ) := by
        have hbase := hasAllSubsetProdBound_grid_ge hk_le_t I
        intro S_r
        let S_j : Finset (Fin (5 * m)) := S_r.image fun r =>
          (eqvI.symm ⟨r.val, by rw [hI_card]; exact r.isLt⟩).val
        have hprod_eq : ∀ x : GridVec t (5 * m),
            subsetProd (fun r x => !X r x) S_r x =
              subsetProd (fun j x => decide (j ∈ I ∧ k ≤ (x j).val)) S_j x := by
          intro x
          dsimp only [subsetProd, S_j]
          symm
          rw [Finset.prod_image]
          · refine Finset.prod_congr rfl fun r _ => ?_
            simp only [X, boolInd, (eqvI.symm _).property, true_and]
            by_cases hle : k ≤ (x (eqvI.symm ⟨r.val, by rw [hI_card]; exact r.isLt⟩).val).val
            · simp [hle]
            · simp [hle]
          · intro r₁ _ r₂ _ heq
            have hsub_eq := eqvI.symm.injective (Subtype.ext heq)
            exact Fin.ext (by simpa using congrArg Fin.val hsub_eq)
        have hexp_sub : expect (unifProbDist (GridVec t (5 * m))) (subsetProd (fun r x => !X r x) S_r) =
            expect (unifProbDist (GridVec t (5 * m))) (subsetProd (fun j x => decide (j ∈ I ∧ k ≤ (x j).val)) S_j) := by
          unfold expect; refine Finset.sum_congr rfl fun x _ => by rw [hprod_eq x]
        have hS_card : S_j.card = S_r.card := by
          refine Finset.card_image_of_injective _ fun r₁ r₂ heq => ?_
          have hsub_eq := eqvI.symm.injective (Subtype.ext heq)
          exact Fin.ext (by simpa using congrArg Fin.val hsub_eq)
        rw [hexp_sub, ← hS_card]
        exact hbase S_j
      have hkl_tail := ik10_chernoff_kl_lower (unifProbDist (GridVec t (5 * m))) X hγ0 hγδ hδ1 hComp
      have hdiv_ge := klDiv_four_mul_ge_log_five hγ0 h4γδ hδ1
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hexp_le : Real.exp (-(m : ℝ) * klDiv γ δ) ≤ (5 : ℝ) ^ (-(M : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
        apply Real.exp_le_exp.mpr
        have hmkl : (M : ℝ) * Real.log 5 ≤ (m : ℝ) * klDiv γ δ := by
          have hm0_r : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hmul := mul_le_mul_of_nonneg_left hdiv_ge hm0_r
          have hmγ : (m : ℝ) * γ = (M : ℝ) := by dsimp only [γ]; field_simp [hm_ne]
          rw [← mul_assoc, hmγ] at hmul
          exact hmul
        linarith
      exact hmono_ev.trans (hkl_tail.trans hexp_le)
  refine ⟨T, x_e, I, hT_sub, hT_card, hx_e_S, hx_e_notT, hI_card, ?_, ?_⟩
  · have hlem4 := st13_lemma4_list I M isConcaveNat_nonemptyConcave T
    rw [hT_down] at hlem4
    have hexp_eq_neg_prob : ∀ A : Finset (GridVec t (5 * m)),
        expect (unifProbDist (GridVec t (5 * m))) (fun x => nonemptyConcave (ballI I M x ∩ A).card) =
          -probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (ballI I M x ∩ A).card = 0) := by
      intro A
      unfold expect probEvent
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : (ballI I M x ∩ A).card = 0 <;> simp [nonemptyConcave, h0]
    rw [hexp_eq_neg_prob (boxOfVec x'), hexp_eq_neg_prob T] at hlem4
    have hprob_eq : probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (ballI I M x ∩ boxOfVec x').card = 0) =
        probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (I.filter fun j => (x j).val < k).card < M) := by
      unfold probEvent; refine Finset.sum_congr rfl fun x _ => by simp [hbox_empty x]
    linarith [hprob_eq ▸ hchernoff]
  · intro hk2
    have hlog_ge1 : 1 ≤ Real.logb 2 (k : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk2)
    have hlem4 := st13_lemma4_list I M isConcaveNat_logZero T
    rw [hT_down] at hlem4
    have hmatch_pt : ∀ x : GridVec t (5 * m),
        (ballI I M x ∩ boxOfVec x').card = 0 ∨ k ^ (m - M) ≤ (ballI I M x ∩ boxOfVec x').card := by
      intro x
      by_cases hlt : (I.filter fun j => (x j).val < k).card < M
      · left
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hym := Finset.mem_inter.mp hy
        have hy_ball := (Finset.mem_filter.mp hym.1).2
        have hy_box := Finset.mem_filter.mp hym.2
        have hsub : (I.filter fun j => x j = y j) ⊆ I.filter fun j => (x j).val < k := by
          intro j hj; simp only [Finset.mem_filter] at hj ⊢
          have hjy := hy_box.2 j; simp only [x', hj.1, ↓reduceIte] at hjy
          exact ⟨hj.1, by rw [hj.2]; exact lt_of_le_of_lt hjy (by omega : k - 1 < k)⟩
        have hle := Finset.card_le_card hsub
        unfold matchCountOn at hy_ball; omega
      · right
        push Not at hlt
        obtain ⟨J₀, hJ₀_sub, hJ₀_card⟩ := Finset.exists_subset_card_eq hlt
        let sets_x : Fin (5 * m) → Finset (Fin t) := fun j =>
          if j ∈ I then
            if j ∈ J₀ then {x j} else Finset.univ.filter fun v : Fin t => v.val < k
          else {⟨0, ht⟩}
        have hsub_P : gridProd sets_x ⊆ ballI I M x ∩ boxOfVec x' := by
          intro y hy
          simp only [gridProd, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · dsimp only [ballI]; rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            unfold matchCountOn
            rw [← hJ₀_card]
            refine Finset.card_le_card fun j hj0 => ?_
            have hjI : j ∈ I := (Finset.mem_filter.mp (hJ₀_sub hj0)).1
            have hyj := hy j
            simp only [sets_x, hjI, hj0, ↓reduceIte, Finset.mem_singleton] at hyj
            exact Finset.mem_filter.mpr ⟨hjI, hyj.symm⟩
          · simp only [boxOfVec, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j
            have hyj := hy j
            by_cases hjI : j ∈ I
            · by_cases hj0 : j ∈ J₀
              · simp only [sets_x, hjI, hj0, ↓reduceIte, Finset.mem_singleton] at hyj
                have hx_lt := (Finset.mem_filter.mp (hJ₀_sub hj0)).2
                simp only [x', hjI, ↓reduceIte, hyj]; change (x j).val ≤ k - 1; omega
              · simp only [sets_x, hjI, hj0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hyj
                simp only [x', hjI, ↓reduceIte]; change (y j).val ≤ k - 1; omega
            · simp only [sets_x, hjI, ↓reduceIte, Finset.mem_singleton] at hyj
              simp only [x', hjI, ↓reduceIte, hyj]; exact Fin.zero_le _
        have hPx_card : (gridProd sets_x).card = k ^ (m - M) := by
          rw [gridProd_card, ← Finset.prod_sdiff (Finset.subset_univ I)]
          have hA : (∏ j ∈ Finset.univ \ I, (sets_x j).card) = 1 :=
            Finset.prod_eq_one fun j hj => by simp [sets_x, (Finset.mem_sdiff.mp hj).2]
          have hJ₀_I : J₀ ⊆ I := Finset.Subset.trans hJ₀_sub (Finset.filter_subset _ _)
          have hB : (∏ j ∈ I, (sets_x j).card) = k ^ (m - M) := by
            rw [← Finset.prod_sdiff hJ₀_I]
            have hB1 : (∏ j ∈ I \ J₀, (sets_x j).card) = k ^ (m - M) := by
              have hc_diff : (I \ J₀).card = m - M := by rw [Finset.card_sdiff_of_subset hJ₀_I, hI_card, hJ₀_card]
              have hc_k : (Finset.univ.filter fun v : Fin t => v.val < k).card = k := by
                refine Finset.card_eq_of_bijective (fun a ha => ⟨a, Nat.lt_of_lt_of_le ha hk_le_t⟩) ?_ ?_ ?_
                · intro v hv; simp only [Finset.mem_filter] at hv; exact ⟨v.val, hv.2, Fin.ext rfl⟩
                · intro a ha; simp [ha]
                · intro a₁ _ a₂ _ heq; exact congrArg Fin.val heq
              calc ∏ j ∈ I \ J₀, (sets_x j).card
                  = ∏ _j ∈ I \ J₀, k := Finset.prod_congr rfl fun j hj => by
                      have hjI := (Finset.mem_sdiff.mp hj).1
                      have hj0 := (Finset.mem_sdiff.mp hj).2
                      simp [sets_x, hjI, hj0, hc_k]
                _ = k ^ (m - M) := by rw [Finset.prod_const, hc_diff]
            have hB2 : (∏ j ∈ J₀, (sets_x j).card) = 1 :=
              Finset.prod_eq_one fun j hj => by simp [sets_x, hJ₀_I hj, hj]
            rw [hB1, hB2, mul_one]
          rw [hA, hB, one_mul]
        exact hPx_card ▸ Finset.card_le_card hsub_P
    let q := probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (ballI I M x ∩ boxOfVec x').card = 0)
    have hq_sub : q ≤ (5 : ℝ) ^ (-(M : ℝ)) := by
      have hprob_eq : q =
          probEvent (unifProbDist (GridVec t (5 * m))) (fun x => (I.filter fun j => (x j).val < k).card < M) := by
        unfold q probEvent; refine Finset.sum_congr rfl fun x _ => by simp [hbox_empty x]
      exact hprob_eq ▸ hchernoff
    let A : ℝ := ((m : ℝ) - (M : ℝ)) * Real.logb 2 (k : ℝ)
    have hpt_le : ∀ x : GridVec t (5 * m),
        (if (ballI I M x ∩ boxOfVec x').card = 0 then (-1 : ℝ) else A) ≤
          logZero (ballI I M x ∩ boxOfVec x').card := by
      intro x
      rcases hmatch_pt x with h0 | hpow
      · simp [h0, logZero]
      · have hne0 : (ballI I M x ∩ boxOfVec x').card ≠ 0 := by
          have := Nat.pow_pos (by omega : 0 < k) (n := m - M); omega
        simp only [hne0, ↓reduceIte, logZero]
        have hA_eq : A = Real.logb 2 ((k ^ (m - M) : Nat) : ℝ) := by
          dsimp only [A]
          rw [Nat.cast_pow, Real.logb_pow, Nat.cast_sub hM_le_m]
        rw [hA_eq]
        exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.pow_pos (by omega : 0 < k) (n := m - M))
          (by exact_mod_cast hpow)
    have hexp_pt : expect (unifProbDist (GridVec t (5 * m)))
        (fun x => if (ballI I M x ∩ boxOfVec x').card = 0 then (-1 : ℝ) else A) ≤
        expect (unifProbDist (GridVec t (5 * m))) (fun x => logZero (ballI I M x ∩ boxOfVec x').card) := by
      unfold expect
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_le x) ((unifProbDist _).nonneg x)
    have hexp_A : expect (unifProbDist (GridVec t (5 * m)))
        (fun x => if (ballI I M x ∩ boxOfVec x').card = 0 then (-1 : ℝ) else A) = A - (A + 1) * q := by
      dsimp only [q]
      unfold expect probEvent
      have hpt : ∀ x : GridVec t (5 * m),
          (unifProbDist (GridVec t (5 * m))).p x *
            (if (ballI I M x ∩ boxOfVec x').card = 0 then (-1 : ℝ) else A) =
          (unifProbDist (GridVec t (5 * m))).p x * A -
            (A + 1) * (if (ballI I M x ∩ boxOfVec x').card = 0 then (unifProbDist (GridVec t (5 * m))).p x else 0) := by
        intro x; split_ifs <;> ring
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        (unifProbDist (GridVec t (5 * m))).sum_one, one_mul]
    have hA_nn : 0 ≤ A := by
      have hm_ge : (0 : ℝ) ≤ (m : ℝ) - (M : ℝ) := by
        have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM_le_m
        linarith
      exact mul_nonneg hm_ge (by linarith)
    have hAp1_le : A + 1 ≤ ((5 * m : Nat) : ℝ) * Real.logb 2 (k : ℝ) := by
      have hm_le : (m : ℝ) - (M : ℝ) ≤ (m : ℝ) := by linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
      have h1_le : (1 : ℝ) ≤ (m : ℝ) * Real.logb 2 (k : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have h5_eq : ((5 * m : Nat) : ℝ) * Real.logb 2 (k : ℝ) =
          (m : ℝ) * Real.logb 2 (k : ℝ) + 4 * ((m : ℝ) * Real.logb 2 (k : ℝ)) := by push_cast; ring
      nlinarith
    have hpow5_eq : (5 : ℝ) ^ (-(M : ℝ)) = 1 / (5 : ℝ) ^ (M : ℝ) := by
      rw [Real.rpow_neg (by norm_num), one_div]
    have hmul_q : (A + 1) * q ≤ ((5 * m : Nat) : ℝ) * Real.logb 2 (k : ℝ) / (5 : ℝ) ^ (M : ℝ) := by
      rw [div_eq_mul_one_div, ← hpow5_eq]
      exact mul_le_mul hAp1_le hq_sub (probEvent_nonneg _ _) (by positivity)
    linarith

end LemmaFiveAndTheoremThree

/-! ## Section 4: Finite-Alphabet Shearer Inequality (`ST13` Lemma 1) & KL / Entropy Tools -/

section ShearerAndEntropy
open PNP.MNSW98RoundEliminationCore (IsDist unifDist isDist_unifDist tvDist entropy
  pinsker_ineq entropy_le_log_card)
/-- Restrict a `GridVec t N` to a subset of coordinates `S ⊆ Fin N`. -/
def restrictGrid {N t : Nat} (S : Finset (Fin N)) (x : GridVec t N) : S → Fin t :=
  fun i => x i.1
/-- Marginal distribution of `p : GridVec t N → ℝ` on coordinates `S`. -/
noncomputable def gridMarg {N t : Nat} (p : GridVec t N → ℝ) (S : Finset (Fin N)) :
    (S → Fin t) → ℝ := by
  classical
  exact fun a => ∑ x ∈ Finset.univ.filter fun x : GridVec t N => restrictGrid S x = a, p x
/-- Subset Shannon entropy `H(X_S)` in nats over `Fin N → Fin t`. -/
noncomputable def gridSubEntropy {N t : Nat} (p : GridVec t N → ℝ) (S : Finset (Fin N)) : ℝ :=
  entropy (gridMarg p S)
/-- `gridMarg p S` is a valid probability distribution whenever `p` is. -/
theorem isDist_gridMarg {N t : Nat} {p : GridVec t N → ℝ} (hp : IsDist p) (S : Finset (Fin N)) :
    IsDist (gridMarg p S) := by
  classical
  refine ⟨fun a => Finset.sum_nonneg fun x _ => hp.nonneg x, ?_⟩
  unfold gridMarg
  have hpart :
      (∑ a : S → Fin t, ∑ x ∈ Finset.univ.filter fun x : GridVec t N => restrictGrid S x = a, p x) =
        ∑ x : GridVec t N, p x := by
    rw [Finset.sum_fiberwise_of_maps_to (g := restrictGrid S) (fun x _ => Finset.mem_univ (restrictGrid S x))]
  rw [hpart, hp.sum_eq_one]
/-- Full-subset entropy `gridSubEntropy p Finset.univ` equals `entropy p`. -/
theorem gridSubEntropy_univ {N t : Nat} (p : GridVec t N → ℝ) :
    gridSubEntropy p Finset.univ = entropy p := by
  classical
  unfold gridSubEntropy entropy
  let e : (↥(Finset.univ : Finset (Fin N)) → Fin t) ≃ GridVec t N :=
    { toFun := fun a i => a ⟨i, Finset.mem_univ i⟩
      invFun := fun x i => x i.1
      left_inv := fun _ => by funext ⟨i, _⟩; rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun a => ?_
  congr 1
  unfold gridMarg
  rw [Finset.sum_eq_single (e a)]
  · intro x hx hne
    exfalso; apply hne
    have hrest : restrictGrid Finset.univ x = a := (Finset.mem_filter.mp hx).2
    funext i; exact congrFun hrest ⟨i, Finset.mem_univ i⟩
  · intro hnot
    exfalso; apply hnot
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, funext fun ⟨_, _⟩ => rfl⟩
/-- Empty-subset entropy `gridSubEntropy p ∅` is `0`. -/
theorem gridSubEntropy_empty {N t : Nat} {p : GridVec t N → ℝ} (hp : IsDist p) :
    gridSubEntropy p ∅ = 0 := by
  classical
  unfold gridSubEntropy entropy gridMarg
  have huniq : ∀ b : (↥(∅ : Finset (Fin N)) → Fin t), b = fun i => False.elim (Finset.notMem_empty _ i.2) :=
    fun b => funext fun i => False.elim (Finset.notMem_empty _ i.2)
  let a0 : (↥(∅ : Finset (Fin N)) → Fin t) := fun i => False.elim (Finset.notMem_empty _ i.2)
  rw [Finset.sum_eq_single a0]
  · have hfilt : (Finset.univ.filter fun x : GridVec t N => restrictGrid ∅ x = a0) = Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact funext fun i => False.elim (Finset.notMem_empty i.1 i.2)
    rw [hfilt, hp.sum_eq_one, Real.negMulLog_one]
  · intro b _ hb; exact absurd (huniq b) hb
  · intro hm; exact absurd (Finset.mem_univ a0) hm
/-- Marginal fiber identity over `S ⊆ T`: summing `gridMarg p T` over extensions recovers `gridMarg p S`. -/
theorem sum_gridMarg_fiber {N t : Nat} (p : GridVec t N → ℝ) {S T : Finset (Fin N)} (hST : S ⊆ T)
    (c : S → Fin t) :
    (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => (fun i : S => a ⟨i.1, hST i.2⟩) = c),
      gridMarg p T a) = gridMarg p S c := by
  classical
  unfold gridMarg
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun a : T → Fin t => (fun i : S => a ⟨i.1, hST i.2⟩) = c))
      (fun a : T → Fin t => Finset.univ.filter fun x : GridVec t N => restrictGrid T x = a) := by
    intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx; exact ⟨restrictGrid T x, hx, rfl⟩
/-- Reindexing equivalence `(↥(insert e S) → Fin t) ≃ (S → Fin t) × Fin t` for `e ∉ S`. -/
def insertGridEquiv {N t : Nat} {S : Finset (Fin N)} {e : Fin N} (he : e ∉ S) :
    (↥(insert e S) → Fin t) ≃ (S → Fin t) × Fin t where
  toFun f := (fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩, f ⟨e, Finset.mem_insert_self e S⟩)
  invFun ab := fun i =>
    if h : i.1 = e then ab.2 else ab.1 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv f := by
    funext ⟨i, hi⟩
    by_cases h : i = e
    · subst h; simp
    · simp [h]
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    ext i
    · have hne : i.1 ≠ e := fun h => he (h ▸ i.2)
      simp [hne]
    · simp
/-- Exact marginal identity for `insert e S`: summing over coordinate `e` recovers `gridMarg p S`. -/
theorem sum_gridMarg_insert {N t : Nat} (p : GridVec t N → ℝ)
    {S : Finset (Fin N)} {e : Fin N} (he : e ∉ S) (a : S → Fin t) :
    (∑ b : Fin t, gridMarg p (insert e S) ((insertGridEquiv he).symm (a, b))) = gridMarg p S a := by
  classical
  have hsub : S ⊆ insert e S := Finset.subset_insert e S
  rw [← sum_gridMarg_fiber p hsub a]
  let φ : Fin t → (↥(insert e S) → Fin t) := fun b => (insertGridEquiv he).symm (a, b)
  refine Finset.sum_bij (fun b _ => φ b) ?_ ?_ ?_ ?_
  · intro b _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    funext i
    have hne : i.1 ≠ e := fun h => he (h ▸ i.2)
    simp [φ, insertGridEquiv, hne]
  · intro b₁ _ b₂ _ heq
    have h := congrFun heq ⟨e, Finset.mem_insert_self e S⟩
    simpa [φ, insertGridEquiv] using h
  · intro f hf
    have hfa := (Finset.mem_filter.mp hf).2
    refine ⟨f ⟨e, Finset.mem_insert_self e S⟩, Finset.mem_univ _, ?_⟩
    funext ⟨i, hi⟩
    by_cases hie : i = e
    · subst hie; simp [φ, insertGridEquiv]
    · have hval : φ (f ⟨e, Finset.mem_insert_self e S⟩) ⟨i, hi⟩ =
          a ⟨i, (Finset.mem_insert.mp hi).resolve_left hie⟩ := by
        simp [φ, insertGridEquiv, hie]
      rw [hval]
      exact (congrFun hfa ⟨i, (Finset.mem_insert.mp hi).resolve_left hie⟩).symm
  · intro _ _; rfl
/-- **Conditioning Reduces Entropy (`condGridEntropy_mono`):**
For `p : GridVec t N → ℝ`, `S ⊆ T`, and `e ∉ T`, `H(X_e | X_T) ≤ H(X_e | X_S)`. -/
theorem condGridEntropy_mono {N t : Nat} {p : GridVec t N → ℝ} (hp : IsDist p)
    {S T : Finset (Fin N)} (hST : S ⊆ T) {e : Fin N} (heT : e ∉ T) :
    gridSubEntropy p (insert e T) - gridSubEntropy p T ≤
      gridSubEntropy p (insert e S) - gridSubEntropy p S := by
  classical
  have heS : e ∉ S := fun h => heT (hST h)
  let π : (T → Fin t) → (S → Fin t) := fun a i => a ⟨i.1, hST i.2⟩
  let qT : (T → Fin t) × Fin t → ℝ := fun ab => gridMarg p (insert e T) ((insertGridEquiv heT).symm ab)
  let pT : (T → Fin t) → ℝ := gridMarg p T
  let qS : (S → Fin t) × Fin t → ℝ := fun cb => gridMarg p (insert e S) ((insertGridEquiv heS).symm cb)
  let pS : (S → Fin t) → ℝ := gridMarg p S
  let Q : (T → Fin t) × Fin t → ℝ := fun ab =>
    if pS (π ab.1) = 0 then 0 else pT ab.1 * qS (π ab.1, ab.2) / pS (π ab.1)
  have hpT_dist : IsDist pT := isDist_gridMarg hp T
  have hpS_dist : IsDist pS := isDist_gridMarg hp S
  have hqT_dist : IsDist qT := by
    have hm := isDist_gridMarg hp (insert e T)
    refine ⟨fun ab => hm.nonneg _, ?_⟩
    exact (Fintype.sum_equiv (insertGridEquiv heT).symm _ _ fun _ => rfl).trans hm.sum_eq_one
  have hqS_nn : ∀ cb, 0 ≤ qS cb := fun cb => (isDist_gridMarg hp (insert e S)).nonneg _
  have hsum_qT : ∀ a : T → Fin t, (∑ b : Fin t, qT (a, b)) = pT a :=
    fun a => sum_gridMarg_insert p heT a
  have hsum_qS : ∀ c : S → Fin t, (∑ b : Fin t, qS (c, b)) = pS c :=
    fun c => sum_gridMarg_insert p heS c
  have hsum_pT_fiber : ∀ c : S → Fin t,
      (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => π a = c), pT a) = pS c :=
    fun c => sum_gridMarg_fiber p hST c
  have hsum_qT_fiber : ∀ c : S → Fin t, ∀ b : Fin t,
      (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => π a = c), qT (a, b)) = qS (c, b) := by
    intro c b
    have hsub : insert e S ⊆ insert e T := Finset.insert_subset_insert e hST
    have hfib := sum_gridMarg_fiber p hsub ((insertGridEquiv heS).symm (c, b))
    change (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => π a = c), qT (a, b)) =
      gridMarg p (insert e S) ((insertGridEquiv heS).symm (c, b))
    rw [← hfib]
    refine Finset.sum_bij (fun a _ => (insertGridEquiv heT).symm (a, b)) ?_ ?_ ?_ ?_
    · intro a ha
      have hπa : π a = c := (Finset.mem_filter.mp ha).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext ⟨i, hi⟩
      by_cases hie : i = e
      · subst hie; simp [insertGridEquiv]
      · have h1 : (insertGridEquiv heT).symm (a, b) ⟨i, Finset.insert_subset_insert e hST hi⟩ =
            a ⟨i, hST ((Finset.mem_insert.mp hi).resolve_left hie)⟩ := by
          simp [insertGridEquiv, hie]
        have h2 : (insertGridEquiv heS).symm (c, b) ⟨i, hi⟩ =
            c ⟨i, (Finset.mem_insert.mp hi).resolve_left hie⟩ := by
          simp [insertGridEquiv, hie]
        rw [h1, h2]
        exact congrFun hπa ⟨i, (Finset.mem_insert.mp hi).resolve_left hie⟩
    · intro a₁ _ a₂ _ heq
      funext i
      have hne : i.1 ≠ e := fun h => heT (h ▸ i.2)
      have h := congrFun heq ⟨i.1, Finset.mem_insert_of_mem i.2⟩
      simpa [insertGridEquiv, hne] using h
    · intro f hf
      have hfc := (Finset.mem_filter.mp hf).2
      have hfe : f ⟨e, Finset.mem_insert_self e T⟩ = b := by
        have h := congrFun hfc ⟨e, Finset.mem_insert_self e S⟩
        simpa [insertGridEquiv] using h
      refine ⟨fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        have hne : i.1 ≠ e := fun h => heS (h ▸ i.2)
        have h := congrFun hfc ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        simpa [π, insertGridEquiv, hne] using h
      · funext ⟨i, hi⟩
        by_cases hie : i = e
        · subst hie; simp [insertGridEquiv, hfe]
        · simp [insertGridEquiv, hie]
    · intro _ _; rfl
  have hpT_le_pS : ∀ a : T → Fin t, pT a ≤ pS (π a) := by
    intro a; rw [← hsum_pT_fiber (π a)]
    exact Finset.single_le_sum (f := pT) (fun a' _ => hpT_dist.nonneg a')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
  have hqT_le_qS : ∀ a : T → Fin t, ∀ b : Fin t, qT (a, b) ≤ qS (π a, b) := by
    intro a b; rw [← hsum_qT_fiber (π a) b]
    exact Finset.single_le_sum (f := fun a' => qT (a', b)) (fun a' _ => hqT_dist.nonneg (a', b))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
  have hqT_le_pT : ∀ a : T → Fin t, ∀ b : Fin t, qT (a, b) ≤ pT a := by
    intro a b; rw [← hsum_qT a]
    exact Finset.single_le_sum (f := fun b' => qT (a, b'))
      (fun b' _ => hqT_dist.nonneg (a, b')) (Finset.mem_univ b)
  have hQ_dist : IsDist Q := by
    refine ⟨fun ab => ?_, ?_⟩
    · dsimp only [Q]; split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hpT_dist.nonneg ab.1) (hqS_nn _)) (hpS_dist.nonneg _)
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ a : T → Fin t, (∑ b : Fin t, Q (a, b)) = pT a := by
        intro a; dsimp only [Q]
        by_cases h0 : pS (π a) = 0
        · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
          have hle := hpT_le_pS a; have hnn := hpT_dist.nonneg a; linarith
        · simp only [h0, ↓reduceIte]
          have hpull : (∑ b : Fin t, pT a * qS (π a, b) / pS (π a)) =
              pT a / pS (π a) * ∑ b : Fin t, qS (π a, b) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          rw [hpull, hsum_qS (π a)]; field_simp [h0]
      simp_rw [hinner]; exact hpT_dist.sum_eq_one
  have hQ_ac : ∀ ab : (T → Fin t) × Fin t, 0 < qT ab → 0 < Q ab := by
    rintro ⟨a, b⟩ hpos
    have hpT_pos : 0 < pT a := lt_of_lt_of_le hpos (hqT_le_pT a b)
    have hqS_pos : 0 < qS (π a, b) := lt_of_lt_of_le hpos (hqT_le_qS a b)
    have hpS_pos : 0 < pS (π a) := lt_of_lt_of_le hpT_pos (hpT_le_pS a)
    dsimp only [Q]; simp only [hpS_pos.ne', ↓reduceIte]
    exact div_pos (mul_pos hpT_pos hqS_pos) hpS_pos
  have hkl_nn : 0 ≤ MNSW98RoundEliminationCore.klDiv qT Q := by
    have hpin := pinsker_ineq hqT_dist hQ_dist hQ_ac
    have hsq : 0 ≤ 2 * PNP.MNSW98RoundEliminationCore.tvDist qT Q ^ 2 := by positivity
    linarith
  have hkl_eq : MNSW98RoundEliminationCore.klDiv qT Q =
      (gridSubEntropy p (insert e S) - gridSubEntropy p S) -
      (gridSubEntropy p (insert e T) - gridSubEntropy p T) := by
    have hterm : ∀ ab : (T → Fin t) × Fin t,
        qT ab * Real.log (qT ab / Q ab) =
          -Real.negMulLog (qT ab) - qT ab * Real.log (pT ab.1) -
          qT ab * Real.log (qS (π ab.1, ab.2)) + qT ab * Real.log (pS (π ab.1)) := by
      rintro ⟨a, b⟩
      rcases (hqT_dist.nonneg (a, b)).eq_or_lt with h0 | hpos
      · rw [← h0]; simp [Real.negMulLog]
      · have hpT_pos : 0 < pT a := lt_of_lt_of_le hpos (hqT_le_pT a b)
        have hqS_pos : 0 < qS (π a, b) := lt_of_lt_of_le hpos (hqT_le_qS a b)
        have hpS_pos : 0 < pS (π a) := lt_of_lt_of_le hpT_pos (hpT_le_pS a)
        have hQ_eq : Q (a, b) = pT a * qS (π a, b) / pS (π a) := by
          dsimp only [Q]; simp [hpS_pos.ne']
        rw [hQ_eq]
        have hdiv : qT (a, b) / (pT a * qS (π a, b) / pS (π a)) =
            (qT (a, b) * pS (π a)) / (pT a * qS (π a, b)) := by
          field_simp [hpT_pos.ne', hqS_pos.ne', hpS_pos.ne']
        rw [hdiv, Real.log_div (mul_pos hpos hpS_pos).ne' (mul_pos hpT_pos hqS_pos).ne',
          Real.log_mul hpos.ne' hpS_pos.ne', Real.log_mul hpT_pos.ne' hqS_pos.ne']
        simp only [Real.negMulLog]; ring
    unfold MNSW98RoundEliminationCore.klDiv; simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ ab : (T → Fin t) × Fin t, -Real.negMulLog (qT ab)) = -gridSubEntropy p (insert e T) := by
      rw [Finset.sum_neg_distrib]; congr 1
      unfold gridSubEntropy entropy
      exact Fintype.sum_equiv (insertGridEquiv heT).symm _ _ fun _ => rfl
    have h2 : (∑ ab : (T → Fin t) × Fin t, qT ab * Real.log (pT ab.1)) = -gridSubEntropy p T := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : T → Fin t, (∑ b : Fin t, qT (a, b) * Real.log (pT a)) = -Real.negMulLog (pT a) := by
        intro a; rw [← Finset.sum_mul, hsum_qT a]; simp [Real.negMulLog]
      simp_rw [hrow, Finset.sum_neg_distrib]; rfl
    have h3 : (∑ ab : (T → Fin t) × Fin t, qT ab * Real.log (qS (π ab.1, ab.2))) =
        -gridSubEntropy p (insert e S) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hcol : ∀ b : Fin t,
          (∑ a : T → Fin t, qT (a, b) * Real.log (qS (π a, b))) =
          ∑ c : S → Fin t, -Real.negMulLog (qS (c, b)) := by
        intro b
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun a _ => Finset.mem_univ (π a))]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hconst : (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => π a = c),
            qT (a, b) * Real.log (qS (π a, b))) =
            (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => π a = c), qT (a, b)) *
              Real.log (qS (c, b)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
        rw [hconst, hsum_qT_fiber c b]; simp [Real.negMulLog]
      simp_rw [hcol, Finset.sum_neg_distrib]; rw [← Finset.sum_neg_distrib]
      have hswap : (∑ b : Fin t, ∑ c : S → Fin t, Real.negMulLog (qS (c, b))) =
          ∑ cb : (S → Fin t) × Fin t, Real.negMulLog (qS cb) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_neg_distrib, hswap]; congr 1
      unfold gridSubEntropy entropy
      exact Fintype.sum_equiv (insertGridEquiv heS).symm _ _ fun _ => rfl
    have h4 : (∑ ab : (T → Fin t) × Fin t, qT ab * Real.log (pS (π ab.1))) = -gridSubEntropy p S := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : T → Fin t,
          (∑ b : Fin t, qT (a, b) * Real.log (pS (π a))) = pT a * Real.log (pS (π a)) := by
        intro a; rw [← Finset.sum_mul, hsum_qT a]
      simp_rw [hrow]
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun a _ => Finset.mem_univ (π a))]
      have hfib : ∀ c : S → Fin t,
          (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => π a = c), pT a * Real.log (pS (π a))) =
          -Real.negMulLog (pS c) := by
        intro c
        have hconst : (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => π a = c),
            pT a * Real.log (pS (π a))) =
            (∑ a ∈ Finset.univ.filter (fun a : T → Fin t => π a = c), pT a) *
              Real.log (pS c) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
        rw [hconst, hsum_pT_fiber c]; simp [Real.negMulLog]
      simp_rw [hfib, Finset.sum_neg_distrib]; rfl
    rw [h1, h2, h3, h4]; ring
  linarith
/-- Telescoping coordinate-order chain rule over `gridSubEntropy`. -/
theorem gridSubEntropy_chain_le {N t : Nat} {p : GridVec t N → ℝ} (hp : IsDist p)
    (A : Finset (Fin N)) :
    ∑ i : Fin N, (if i ∈ A then
        gridSubEntropy p ((Finset.univ.filter fun j : Fin N => j < i) ∪ {i}) -
        gridSubEntropy p (Finset.univ.filter fun j : Fin N => j < i)
      else 0) ≤ gridSubEntropy p A := by
  let prefixOf (k : Nat) : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val < k
  have hprefix_A : ∀ (k : Nat) (hk : k ≤ N),
      ∑ i : Fin N, (if i.val < k ∧ i ∈ A then
          gridSubEntropy p (insert i (A ∩ prefixOf i.val)) -
          gridSubEntropy p (A ∩ prefixOf i.val)
        else 0) = gridSubEntropy p (A ∩ prefixOf k) := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : A ∩ prefixOf 0 = ∅ := by
          ext j; simp [prefixOf]
        rw [h0, gridSubEntropy_empty hp]
        exact Finset.sum_eq_zero fun i _ => by simp
    | succ k ih =>
        intro hk
        have hkN : k < N := by omega
        let idx : Fin N := ⟨k, hkN⟩
        have hsplit : A ∩ prefixOf (k + 1) =
            if idx ∈ A then insert idx (A ∩ prefixOf k) else A ∩ prefixOf k := by
          ext j
          simp only [prefixOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hidx : idx ∈ A
          · simp only [hidx, ↓reduceIte, Finset.mem_insert, Finset.mem_inter, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hjA, hjk⟩
              by_cases hj_eq : j.val = k
              · left; exact Fin.ext hj_eq
              · right; exact ⟨hjA, by omega⟩
            · rintro (rfl | ⟨hjA, hjk⟩)
              · exact ⟨hidx, Nat.lt_succ_self k⟩
              · exact ⟨hjA, Nat.lt_succ_of_lt hjk⟩
          · simp only [hidx, ↓reduceIte, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hjA, hjk⟩
              have hj_ne : j ≠ idx := fun h => hidx (h ▸ hjA)
              exact ⟨hjA, by have : j.val ≠ k := fun h => hj_ne (Fin.ext h); omega⟩
            · rintro ⟨hjA, hjk⟩; exact ⟨hjA, Nat.lt_succ_of_lt hjk⟩
        have hdiff :
            (∑ i : Fin N, if i.val < k + 1 ∧ i ∈ A then
                gridSubEntropy p (insert i (A ∩ prefixOf i.val)) -
                gridSubEntropy p (A ∩ prefixOf i.val) else 0) -
              (∑ i : Fin N, if i.val < k ∧ i ∈ A then
                gridSubEntropy p (insert i (A ∩ prefixOf i.val)) -
                gridSubEntropy p (A ∩ prefixOf i.val) else 0) =
            if idx ∈ A then
              gridSubEntropy p (insert idx (A ∩ prefixOf k)) - gridSubEntropy p (A ∩ prefixOf k)
            else 0 := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ i : Fin N,
              (if i.val < k + 1 ∧ i ∈ A then
                gridSubEntropy p (insert i (A ∩ prefixOf i.val)) -
                gridSubEntropy p (A ∩ prefixOf i.val) else 0) -
              (if i.val < k ∧ i ∈ A then
                gridSubEntropy p (insert i (A ∩ prefixOf i.val)) -
                gridSubEntropy p (A ∩ prefixOf i.val) else 0) =
              if i = idx ∧ idx ∈ A then
                gridSubEntropy p (insert idx (A ∩ prefixOf k)) - gridSubEntropy p (A ∩ prefixOf k)
              else 0 := by
            intro i
            by_cases hi_idx : i = idx
            · subst hi_idx
              by_cases hidxA : idx ∈ A
              · simp [idx, hidxA]
              · simp [idx, hidxA]
            · have hi_ne : i.val ≠ k := fun h => hi_idx (Fin.ext h)
              have hiff : i.val < k + 1 ↔ i.val < k := by omega
              simp [hi_idx, hiff]
          simp_rw [hterm]
          by_cases hidxA : idx ∈ A
          · simp only [hidxA, and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
          · simp only [hidxA, and_false, ↓reduceIte, Finset.sum_const_zero]
        have ihk := ih (by omega)
        rw [hsplit]
        by_cases hidxA : idx ∈ A
        · simp only [hidxA, ↓reduceIte] at hdiff ⊢; linarith
        · simp only [hidxA, ↓reduceIte] at hdiff ⊢; linarith
  have hN := hprefix_A N le_rfl
  have hprefix_N : A ∩ prefixOf N = A := by
    ext j; simp [prefixOf]
  rw [hprefix_N] at hN
  rw [← hN]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hiA : i ∈ A
  · simp only [hiA, i.isLt, true_and, ↓reduceIte]
    have hsub : A ∩ prefixOf i.val ⊆ Finset.univ.filter fun j : Fin N => j < i := by
      intro j hj
      simp only [Finset.mem_inter, prefixOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2
    have hnotin : i ∉ Finset.univ.filter fun j : Fin N => j < i := by simp
    have hmono := condGridEntropy_mono hp hsub hnotin
    have hU : (Finset.univ.filter fun j : Fin N => j < i) ∪ {i} =
        insert i (Finset.univ.filter fun j : Fin N => j < i) := by
      ext j; simp [Finset.mem_insert]
    rw [hU]
    exact hmono
  · simp [hiA]
/-- **ST13 Lemma 1 (`lem:shearer`, Finite-Alphabet Shearer Inequality):**
For `p : GridVec t N → ℝ` (`IsDist p`), a multiset/finset family indexed by `v : V` (`F : V → Finset (Fin N)`),
if every coordinate `i : Fin N` belongs to at least `r` sets `(F v)`, then
`r * entropy p ≤ ∑ v : V, gridSubEntropy p (F v)`. -/
theorem st13_lemma1_shearer {N t : Nat} {V : Type*} [Fintype V] {p : GridVec t N → ℝ}
    (hp : IsDist p) (F : V → Finset (Fin N)) (r : Nat)
    (hcover : ∀ i : Fin N, r ≤ (Finset.univ.filter fun v : V => i ∈ F v).card) :
    (r : ℝ) * entropy p ≤ ∑ v : V, gridSubEntropy p (F v) := by
  let prefixOf (i : Fin N) : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j < i
  let δ : Fin N → ℝ := fun i =>
    gridSubEntropy p (prefixOf i ∪ {i}) - gridSubEntropy p (prefixOf i)
  have hsum_full : ∑ i : Fin N, δ i = entropy p := by
    have hprefix_all : ∀ (k : Nat) (hk : k ≤ N),
        ∑ i : Fin N, (if i.val < k then δ i else 0) =
          gridSubEntropy p (Finset.univ.filter fun j : Fin N => j.val < k) := by
      intro k
      induction k with
      | zero =>
          intro _
          have hz : (Finset.univ.filter fun j : Fin N => j.val < 0) = ∅ := by ext j; simp
          rw [hz, gridSubEntropy_empty hp]
          exact Finset.sum_eq_zero fun i _ => by simp
      | succ k ih =>
          intro hk
          have hkN : k < N := by omega
          let idx : Fin N := ⟨k, hkN⟩
          have hsub : (∑ i : Fin N, if i.val < k + 1 then δ i else 0) -
              (∑ i : Fin N, if i.val < k then δ i else 0) = δ idx := by
            rw [← Finset.sum_sub_distrib]
            have hterm : ∀ i : Fin N,
                (if i.val < k + 1 then δ i else 0) - (if i.val < k then δ i else 0) =
                  if i = idx then δ idx else 0 := by
              intro i
              by_cases hi : i = idx
              · subst hi; simp [idx]
              · have hi_ne : i.val ≠ k := fun h => hi (Fin.ext h)
                have hiff : i.val < k + 1 ↔ i.val < k := by omega
                simp [hi, hiff]
            simp_rw [hterm]
            simp
          have hset : (Finset.univ.filter fun j : Fin N => j.val < k + 1) =
              prefixOf idx ∪ {idx} := by
            ext j
            simp only [prefixOf, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
              Finset.mem_univ, true_and, Fin.ext_iff, Fin.lt_def, idx]
            omega
          have hpref : (Finset.univ.filter fun j : Fin N => j.val < k) = prefixOf idx := by
            ext j
            simp only [prefixOf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, idx]
          have ihk := ih (by omega)
          rw [hset]
          rw [hpref] at ihk
          dsimp only [δ] at hsub
          linarith
    have hN := hprefix_all N le_rfl
    have huniv : (Finset.univ.filter fun j : Fin N => j.val < N) = Finset.univ := by
      ext j; simp
    have hif : (∑ i : Fin N, if i.val < N then δ i else 0) = ∑ i : Fin N, δ i :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [huniv, hif, gridSubEntropy_univ] at hN
    exact hN
  have hδ_nn : ∀ i : Fin N, 0 ≤ δ i := by
    intro i
    have hU : prefixOf i ∪ {i} = insert i (prefixOf i) := by
      ext j; simp [Finset.mem_insert]
    dsimp only [δ]; rw [hU]
    have hp_sub : IsDist (gridMarg p (insert i (prefixOf i))) := isDist_gridMarg hp _
    have hsum_ins : ∀ a : prefixOf i → Fin t,
        (∑ b : Fin t, gridMarg p (insert i (prefixOf i))
          ((insertGridEquiv (by simp [prefixOf] : i ∉ prefixOf i)).symm (a, b))) =
          gridMarg p (prefixOf i) a :=
      sum_gridMarg_insert p (by simp [prefixOf])
    have heq_ent : gridSubEntropy p (insert i (prefixOf i)) =
        entropy (fun ab : (prefixOf i → Fin t) × Fin t =>
          gridMarg p (insert i (prefixOf i)) ((insertGridEquiv (by simp [prefixOf] : i ∉ prefixOf i)).symm ab)) := by
      unfold gridSubEntropy entropy
      exact (Fintype.sum_equiv (insertGridEquiv (by simp [prefixOf] : i ∉ prefixOf i)).symm _ _ fun _ => rfl).symm
    rw [heq_ent]
    have h_le_sum : gridSubEntropy p (prefixOf i) ≤
        entropy (fun ab : (prefixOf i → Fin t) × Fin t =>
          gridMarg p (insert i (prefixOf i)) ((insertGridEquiv (by simp [prefixOf] : i ∉ prefixOf i)).symm ab)) := by
      unfold gridSubEntropy entropy
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← hsum_ins a]
      have hterm_le : ∀ b : Fin t,
          0 ≤ gridMarg p (insert i (prefixOf i))
            ((insertGridEquiv (by simp [prefixOf] : i ∉ prefixOf i)).symm (a, b)) :=
        fun b => hp_sub.nonneg _
      let q : Fin t → ℝ := fun b =>
        gridMarg p (insert i (prefixOf i)) ((insertGridEquiv (by simp [prefixOf] : i ∉ prefixOf i)).symm (a, b))
      change Real.negMulLog (∑ b : Fin t, q b) ≤ ∑ b : Fin t, Real.negMulLog (q b)
      have hsum_nn : 0 ≤ ∑ b : Fin t, q b := Finset.sum_nonneg fun b _ => hterm_le b
      rcases hsum_nn.eq_or_lt with hz | hpos
      · have hq0 : ∀ b : Fin t, q b = 0 := fun b =>
          le_antisymm
            ((Finset.single_le_sum (fun b' _ => hterm_le b') (Finset.mem_univ b)).trans hz.symm.le)
            (hterm_le b)
        simp [hq0]
      · calc Real.negMulLog (∑ b : Fin t, q b)
            = ∑ b : Fin t, q b * (-Real.log (∑ b' : Fin t, q b')) := by
              rw [← Finset.sum_mul]; simp [Real.negMulLog]
          _ ≤ ∑ b : Fin t, Real.negMulLog (q b) := by
              have hle_S : ∀ b : Fin t, q b ≤ ∑ b' : Fin t, q b' := fun b =>
                Finset.single_le_sum (fun b' _ => hterm_le b') (Finset.mem_univ b)
              refine Finset.sum_le_sum fun b _ => ?_
              rcases (hterm_le b).eq_or_lt with hzb | hpb
              · have hzb' : q b = 0 := hzb.symm
                simp [hzb']
              · simp only [Real.negMulLog]
                rw [mul_neg, neg_mul, neg_le_neg_iff]
                exact mul_le_mul_of_nonneg_left (Real.log_le_log hpb (hle_S b)) (hterm_le b)
    linarith
  have h1 : (r : ℝ) * entropy p ≤ ∑ i : Fin N, ((Finset.univ.filter fun v : V => i ∈ F v).card : ℝ) * δ i := by
    rw [← hsum_full, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcover i) (hδ_nn i)
  have h2 : (∑ i : Fin N, ((Finset.univ.filter fun v : V => i ∈ F v).card : ℝ) * δ i) =
      ∑ v : V, ∑ i : Fin N, (if i ∈ F v then δ i else 0) := by
    have hrw : ∀ i : Fin N,
        ((Finset.univ.filter fun v : V => i ∈ F v).card : ℝ) * δ i =
          ∑ v : V, (if i ∈ F v then δ i else 0) := by
      intro i
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    simp_rw [hrw]
    exact Finset.sum_comm
  have h3 : (∑ v : V, ∑ i : Fin N, (if i ∈ F v then δ i else 0)) ≤ ∑ v : V, gridSubEntropy p (F v) :=
    Finset.sum_le_sum fun v _ => gridSubEntropy_chain_le hp (F v)
  exact h1.trans (h2 ▸ h3)
/-- Entropy of any finite pair distribution splits into `H(A) + H(B | A)`. -/
noncomputable def pairMargA {A B : Type} [Fintype A] [Fintype B] (p : A × B → ℝ) : A → ℝ :=
  fun a => ∑ b : B, p (a, b)
/-- Second-coordinate marginal `p_B(b) = ∑ a, p (a, b)`. -/
noncomputable def pairMargB {A B : Type} [Fintype A] [Fintype B] (p : A × B → ℝ) : B → ℝ :=
  fun b => ∑ a : A, p (a, b)
/-- Conditional distribution of `B` given `A = a` (arbitrary when `pairMargA p a = 0`). -/
noncomputable def condPairB {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : A × B → ℝ) (a : A) : B → ℝ :=
  fun b => if pairMargA p a = 0 then unifDist b else p (a, b) / pairMargA p a
/-- Conditional Shannon entropy `H(B | A)` under joint law `p : A × B → ℝ`. -/
noncomputable def condEntropyPair {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : A × B → ℝ) : ℝ :=
  ∑ a : A, pairMargA p a * entropy (condPairB p a)
/-- Marginal `pairMargA` of a valid joint distribution is a valid distribution. -/
theorem isDist_pairMargA {A B : Type} [Fintype A] [Fintype B] {p : A × B → ℝ} (hp : IsDist p) :
    IsDist (pairMargA p) := by
  refine ⟨fun a => Finset.sum_nonneg fun b _ => hp.nonneg (a, b), ?_⟩
  unfold pairMargA
  rw [← Fintype.sum_prod_type]
  exact hp.sum_eq_one
/-- Marginal `pairMargB` of a valid joint distribution is a valid distribution. -/
theorem isDist_pairMargB {A B : Type} [Fintype A] [Fintype B] {p : A × B → ℝ} (hp : IsDist p) :
    IsDist (pairMargB p) := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => hp.nonneg (a, b), ?_⟩
  unfold pairMargB
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hp.sum_eq_one
/-- Conditional slice `condPairB p a` is a valid distribution for every `a`. -/
theorem isDist_condPairB {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    {p : A × B → ℝ} (hp : IsDist p) (a : A) :
    IsDist (condPairB p a) := by
  by_cases h0 : pairMargA p a = 0
  · refine ⟨fun b => by simp [condPairB, h0, (isDist_unifDist (α := B)).nonneg b], ?_⟩
    simp only [condPairB, h0, ↓reduceIte]
    exact (isDist_unifDist (α := B)).sum_eq_one
  · have hpos : 0 < pairMargA p a :=
      lt_of_le_of_ne ((isDist_pairMargA hp).nonneg a) (Ne.symm h0)
    refine ⟨fun b => by simp only [condPairB, h0, ↓reduceIte]; exact div_nonneg (hp.nonneg _) hpos.le, ?_⟩
    simp only [condPairB, h0, ↓reduceIte, ← Finset.sum_div]
    change pairMargA p a / pairMargA p a = 1
    exact div_self h0
/-- Exact chain rule for joint entropy: `H(A, B) = H(A) + H(B | A)`. -/
theorem entropy_pair_eq_add_cond {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    {p : A × B → ℝ} (hp : IsDist p) :
    entropy p = entropy (pairMargA p) + condEntropyPair p := by
  unfold entropy condEntropyPair
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : A,
      (∑ b : B, Real.negMulLog (p (a, b))) =
        Real.negMulLog (pairMargA p a) + pairMargA p a * ∑ b : B, Real.negMulLog (condPairB p a b) := by
    intro a
    by_cases h0 : pairMargA p a = 0
    · have hp0 : ∀ b : B, p (a, b) = 0 := fun b =>
        le_antisymm ((Finset.single_le_sum (fun b' _ => hp.nonneg (a, b')) (Finset.mem_univ b)).trans h0.le)
          (hp.nonneg (a, b))
      simp [h0, hp0]
    · have hpos : 0 < pairMargA p a := lt_of_le_of_ne ((isDist_pairMargA hp).nonneg a) (Ne.symm h0)
      have hterm : ∀ b : B,
          pairMargA p a * Real.negMulLog (condPairB p a b) =
            Real.negMulLog (p (a, b)) + p (a, b) * Real.log (pairMargA p a) := by
        intro b
        simp only [condPairB, h0, ↓reduceIte, Real.negMulLog]
        rcases (hp.nonneg (a, b)).eq_or_lt with hzb | hpb
        · simp [← hzb]
        · rw [Real.log_div hpb.ne' hpos.ne']
          field_simp [hpos.ne']; ring
      rw [Finset.mul_sum]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      change ∑ b : B, Real.negMulLog (p (a, b)) =
        Real.negMulLog (pairMargA p a) +
          ((∑ b : B, Real.negMulLog (p (a, b))) + pairMargA p a * Real.log (pairMargA p a))
      simp only [Real.negMulLog]; ring
  simp_rw [hrow, Finset.sum_add_distrib]
  rfl
/-- Conditioning cannot increase entropy: `H(B | A) ≤ H(B)`. -/
theorem condEntropyPair_le_entropy_B {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    {p : A × B → ℝ} (hp : IsDist p) :
    condEntropyPair p ≤ entropy (pairMargB p) := by
  let qB := pairMargB p
  have hB : IsDist qB := isDist_pairMargB hp
  have hterm : ∀ a : A, 0 < pairMargA p a →
      entropy (condPairB p a) ≤ ∑ b : B, -condPairB p a b * Real.log (qB b) := by
    intro a hpos
    have hca := isDist_condPairB hp a
    have hne : pairMargA p a ≠ 0 := hpos.ne'
    have h_ac : ∀ b : B, 0 < condPairB p a b → 0 < qB b := by
      intro b hb
      simp only [condPairB, hne, ↓reduceIte, div_pos_iff] at hb
      have hpb : 0 < p (a, b) := by rcases hb with h | h; exact h.1; linarith [hp.nonneg (a, b)]
      exact lt_of_lt_of_le hpb
        (Finset.single_le_sum (fun a' _ => hp.nonneg (a', b)) (Finset.mem_univ a))
    have hkl : 0 ≤ MNSW98RoundEliminationCore.klDiv (condPairB p a) qB := by
      have hpin := pinsker_ineq hca hB h_ac
      have hsq : 0 ≤ 2 * PNP.MNSW98RoundEliminationCore.tvDist (condPairB p a) qB ^ 2 := by positivity
      linarith
    have hsplit : MNSW98RoundEliminationCore.klDiv (condPairB p a) qB =
        (∑ b : B, -condPairB p a b * Real.log (qB b)) - entropy (condPairB p a) := by
      unfold MNSW98RoundEliminationCore.klDiv entropy
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases (hca.nonneg b).eq_or_lt with hzb | hpb
      · simp [← hzb, Real.negMulLog]
      · have hqb := h_ac b hpb
        rw [Real.log_div hpb.ne' hqb.ne']; simp only [Real.negMulLog]; ring
    linarith
  unfold condEntropyPair
  calc ∑ a : A, pairMargA p a * entropy (condPairB p a)
      ≤ ∑ a : A, pairMargA p a * ∑ b : B, -condPairB p a b * Real.log (qB b) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rcases ((isDist_pairMargA hp).nonneg a).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hterm a hpos) hpos.le
    _ = ∑ a : A, ∑ b : B, -p (a, b) * Real.log (qB b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h0 : pairMargA p a = 0
        · have hp0 : p (a, b) = 0 :=
            le_antisymm ((Finset.single_le_sum (fun b' _ => hp.nonneg (a, b')) (Finset.mem_univ b)).trans h0.le)
              (hp.nonneg (a, b))
          simp [h0, hp0]
        · simp only [condPairB, h0, ↓reduceIte]; field_simp [h0]
    _ = entropy (pairMargB p) := by
        rw [Finset.sum_comm]
        unfold entropy qB pairMargB
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
        simp [Real.negMulLog]
/-- Conditioning on a deterministic function `f a` can only decrease conditional entropy. -/
theorem condEntropyPair_of_proj_le {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] [DecidableEq C]
    {p : A × B → ℝ} (hp : IsDist p) (f : A → C) :
    condEntropyPair p ≤
      condEntropyPair (fun cb : C × B => ∑ a ∈ Finset.univ.filter (fun a => f a = cb.1), p (a, cb.2)) := by
  classical
  let q : (C × A) × B → ℝ := fun cab => if f cab.1.2 = cab.1.1 then p (cab.1.2, cab.2) else 0
  have hq : IsDist q := by
    refine ⟨fun cab => by dsimp only [q]; split_ifs; exact hp.nonneg _; exact le_rfl, ?_⟩
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ a : A, (∑ c : C, ∑ b : B, q ((c, a), b)) = ∑ b : B, p (a, b) := by
      intro a; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [q]
    simp_rw [hinner, ← Fintype.sum_prod_type]
    exact hp.sum_eq_one
  let pCB : C × B → ℝ := fun cb => ∑ a ∈ Finset.univ.filter (fun a => f a = cb.1), p (a, cb.2)
  have hpCB : IsDist pCB := by
    refine ⟨fun cb => Finset.sum_nonneg fun a _ => hp.nonneg _, ?_⟩
    rw [Fintype.sum_prod_type]
    have hswap : (∑ c : C, ∑ b : B, ∑ a ∈ Finset.univ.filter (fun a => f a = c), p (a, b)) =
        ∑ b : B, ∑ c : C, ∑ a ∈ Finset.univ.filter (fun a => f a = c), p (a, b) := Finset.sum_comm
    rw [hswap]
    have hfib : ∀ b : B, (∑ c : C, ∑ a ∈ Finset.univ.filter (fun a => f a = c), p (a, b)) =
        ∑ a : A, p (a, b) := fun b =>
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
        (fun a _ => Finset.mem_univ (f a)) (fun a => p (a, b))
    simp_rw [hfib]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hp.sum_eq_one
  have h_ca_eq : condEntropyPair p =
      ∑ c : C, pairMargA pCB c *
        condEntropyPair (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
          if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) := by
    have h1 : ∀ a : A, (∑ c : C, ∑ b : B, q ((c, a), b)) = pairMargA p a := by
      intro a; unfold pairMargA; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by simp [q]
    have hcomb : condEntropyPair p =
        ∑ ca : C × A, pairMargA q ca * entropy (condPairB q ca) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold condEntropyPair
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs : ∑ c : C, pairMargA q (c, a) * entropy (condPairB q (c, a)) =
          pairMargA q (f a, a) * entropy (condPairB q (f a, a)) := by
        refine Finset.sum_eq_single (f a) ?_ ?_
        · intro c _ hc
          have hz : pairMargA q (c, a) = 0 := by
            unfold pairMargA; refine Finset.sum_eq_zero fun b _ => by simp [q, hc.symm]
          simp [hz]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hs]
      have hma : pairMargA q (f a, a) = pairMargA p a := by
        unfold pairMargA; exact Finset.sum_congr rfl fun b _ => by simp [q]
      have hcb : condPairB q (f a, a) = condPairB p a := by
        funext b; unfold condPairB
        simp only [hma]
        by_cases h0 : pairMargA p a = 0
        · simp [h0]
        · simp [h0, q]
      rw [hma, hcb]
    rw [hcomb, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hmc : pairMargA pCB c = ∑ a ∈ Finset.univ.filter (fun a => f a = c), pairMargA p a := by
      unfold pairMargA pCB
      rw [Finset.sum_comm]
    by_cases hc0 : pairMargA pCB c = 0
    · have hp_zero : ∀ a ∈ Finset.univ.filter (fun a => f a = c), pairMargA p a = 0 := fun a ha =>
        le_antisymm ((Finset.single_le_sum (fun a' _ => (isDist_pairMargA hp).nonneg a') ha).trans
          (hmc ▸ hc0.le)) ((isDist_pairMargA hp).nonneg a)
      have hL0 : ∑ a : A, pairMargA q (c, a) * entropy (condPairB q (c, a)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : f a = c
        · have hma : pairMargA q (c, a) = pairMargA p a := by
            unfold pairMargA; refine Finset.sum_congr rfl fun b _ => by simp [q, ha]
          rw [hma, hp_zero a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩), zero_mul]
        · have hma0 : pairMargA q (c, a) = 0 := by
            unfold pairMargA; refine Finset.sum_eq_zero fun b _ => by simp [q, ha]
          rw [hma0, zero_mul]
      rw [hL0, hc0, zero_mul]
    · have hcpos : 0 < pairMargA pCB c := lt_of_le_of_ne ((isDist_pairMargA hpCB).nonneg c) (Ne.symm hc0)
      rw [show pairMargA pCB c * condEntropyPair (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
          if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) =
        ∑ a : A, pairMargA pCB c *
          (pairMargA (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
            if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) a *
          entropy (condPairB (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
            if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) a)) from by
        unfold condEntropyPair; rw [Finset.mul_sum]]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : f a = c
      · have hma : pairMargA q (c, a) = pairMargA p a := by
          unfold pairMargA; refine Finset.sum_congr rfl fun b _ => by simp [q, ha]
        have hslice_ma : pairMargA (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
            if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) a = pairMargA p a / pairMargA pCB c := by
          unfold pairMargA condPairB
          have htop : pairMargA (fun c_ab : C × (A × B) => if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c =
              pairMargA pCB c := by
            unfold pairMargA pCB
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_filter]
          simp only [htop, hc0, ↓reduceIte, ← Finset.sum_div, ha]
          rfl
        have hslice_cb : condPairB (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
            if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) a = condPairB q (c, a) := by
          funext b
          change (if pairMargA (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
              if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) a = 0 then unifDist b
            else condPairB (fun c_ab : C × (A × B) =>
              if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c (a, b) /
              pairMargA (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
                if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) a) = condPairB q (c, a) b
          have htop : pairMargA (fun c_ab : C × (A × B) => if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c =
              pairMargA pCB c := by
            unfold pairMargA pCB
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [← Finset.sum_filter]
          rw [hslice_ma]
          by_cases ha0 : pairMargA p a = 0
          · have : pairMargA p a / pairMargA pCB c = 0 := by simp [ha0]
            simp only [this, ↓reduceIte]
            change unifDist b = condPairB q (c, a) b
            simp [condPairB, hma, ha0]
          · have hne_div : pairMargA p a / pairMargA pCB c ≠ 0 := div_ne_zero ha0 hc0
            simp only [hne_div, ↓reduceIte]
            change condPairB (fun c_ab : C × (A × B) =>
                if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c (a, b) / (pairMargA p a / pairMargA pCB c) =
              condPairB q (c, a) b
            unfold condPairB
            simp only [htop, hc0, ↓reduceIte, hma, ha0, q, ha]
            field_simp [hc0, ha0]
        rw [hma, hslice_ma, hslice_cb, ← mul_assoc, mul_div_cancel₀ _ hc0]
      · have hma0 : pairMargA q (c, a) = 0 := by
          unfold pairMargA; refine Finset.sum_eq_zero fun b _ => by simp [q, ha]
        have hslice0 : pairMargA (fun ab : A × B => condPairB (fun c_ab : C × (A × B) =>
            if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) a = 0 := by
          unfold pairMargA condPairB
          have htop : pairMargA (fun c_ab : C × (A × B) => if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c =
              pairMargA pCB c := by
            unfold pairMargA pCB
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [← Finset.sum_filter]
          simp only [htop, hc0, ↓reduceIte, ha]
          refine Finset.sum_eq_zero fun b _ => by simp
        rw [hma0, hslice0]; simp
  rw [h_ca_eq]
  unfold condEntropyPair
  refine Finset.sum_le_sum fun c _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ((isDist_pairMargA hpCB).nonneg c)
  have hdist_top : IsDist (fun c_ab : C × (A × B) => if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) := by
    refine ⟨fun c_ab => by dsimp only; split_ifs <;> [exact hp.nonneg _; exact le_rfl], ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
    have h1 : ∀ a : A, (∑ b : B, ∑ c' : C, if f a = c' then p (a, b) else 0) = ∑ b : B, p (a, b) :=
      fun a => Finset.sum_congr rfl fun b _ => by simp
    simp_rw [h1, ← Fintype.sum_prod_type]
    exact hp.sum_eq_one
  have hdist_slice : IsDist (fun ab : A × B =>
      condPairB (fun c_ab : C × (A × B) => if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c ab) :=
    isDist_condPairB hdist_top c
  have hmono := condEntropyPair_le_entropy_B hdist_slice
  refine hmono.trans_eq ?_
  congr 1; funext b
  unfold pairMargB condPairB
  have htop : pairMargA (fun c_ab : C × (A × B) => if f c_ab.2.1 = c_ab.1 then p c_ab.2 else 0) c =
      pairMargA pCB c := by
    unfold pairMargA pCB
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_filter]
  rw [htop]
  by_cases hc0 : pairMargA pCB c = 0
  · change (∑ a : A, if pairMargA pCB c = 0 then unifDist (a, b) else _) = condPairB pCB c b
    simp only [hc0, ↓reduceIte, condPairB]
    unfold unifDist
    have hA_ne : (Fintype.card A : ℝ) ≠ 0 := by positivity
    have hB_ne : (Fintype.card B : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
    push_cast; field_simp [hA_ne, hB_ne]
  · change (∑ a : A, if pairMargA pCB c = 0 then unifDist (a, b)
        else (if f a = c then p (a, b) else 0) / pairMargA pCB c) = condPairB pCB c b
    simp only [hc0, ↓reduceIte, condPairB, ← Finset.sum_div]
    congr 1
    change (∑ a : A, if f a = c then p (a, b) else 0) = pCB (c, b)
    simp only [pCB, ← Finset.sum_filter]
/-- Deterministic maps never increase entropy (`H(f(X)) ≤ H(X)`). -/
theorem entropy_map_le {A C : Type} [Fintype A] [Fintype C] [Nonempty A] [Nonempty C] [DecidableEq C]
    {p : A → ℝ} (hp : IsDist p) (f : A → C) :
    entropy (fun c : C => ∑ a ∈ Finset.univ.filter (fun a => f a = c), p a) ≤ entropy p := by
  classical
  let q : C × A → ℝ := fun ca => if f ca.2 = ca.1 then p ca.2 else 0
  have hq : IsDist q := by
    refine ⟨fun ca => by dsimp only [q]; split_ifs <;> [exact hp.nonneg _; exact le_rfl], ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ a : A, (∑ c : C, q (c, a)) = p a := fun a => by simp [q]
    simp_rw [h1]; exact hp.sum_eq_one
  have hchain := entropy_pair_eq_add_cond hq
  have hcond_nn : 0 ≤ condEntropyPair q := by
    unfold condEntropyPair
    refine Finset.sum_nonneg fun c _ => mul_nonneg ((isDist_pairMargA hq).nonneg c) ?_
    unfold entropy
    refine Finset.sum_nonneg fun a _ => ?_
    exact Real.negMulLog_nonneg ((isDist_condPairB hq c).nonneg a) ((isDist_condPairB hq c).le_one a)
  have hmarg : pairMargA q = fun c : C => ∑ a ∈ Finset.univ.filter (fun a => f a = c), p a := by
    funext c; unfold pairMargA; simp [q, Finset.sum_filter, eq_comm]
  have hq_eq : entropy q = entropy p := by
    unfold entropy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp [q]
    · intro c _ hc; simp [q, hc.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hmarg, hq_eq] at hchain
  linarith
/-- Binary KL divergence helper `γ * ln(γ/δ) + (1 - γ) * ln((1 - γ)/(1 - δ))` (continuous at `γ = 1`). -/
noncomputable def klDivBin (γ δ : ℝ) : ℝ :=
  if γ = 1 then -Real.log δ else γ * Real.log (γ / δ) + (1 - γ) * Real.log ((1 - γ) / (1 - δ))
/-- **ST13 Lemma 7 (`lem:kl-err`, KL Data-Processing & Error Contraction):**
If `ν` and `μ` are probability distributions on `Ω` (`μ` strictly positive everywhere), `E : Ω → Prop`,
`e(ν) := Pr_ν[E]`, `e(μ) := Pr_μ[E]`, `2 * ε ≤ γ < 1`, `e(μ) ≤ 2 * ε`, `0 < 2 * ε`, and `KL(ν ‖ μ) ≤ klDivBin γ (2*ε)`,
then `e(ν) ≤ γ`. -/
theorem st13_lemma7_kl_err {Ω : Type} [Fintype Ω] {ν μ : Ω → ℝ} (hν : IsDist ν) (hμ : IsDist μ)
    (hμ_pos : ∀ ω, 0 < μ ω) (E : Ω → Prop) [DecidablePred E] {ε γ : ℝ}
    (h2ε_pos : 0 < 2 * ε) (hγ_ge : 2 * ε ≤ γ) (hγ_lt : γ < 1)
    (heμ_le : (∑ ω : Ω, if E ω then μ ω else 0) ≤ 2 * ε)
    (hkl_le : MNSW98RoundEliminationCore.klDiv ν μ ≤ klDivBin γ (2 * ε)) :
    (∑ ω : Ω, if E ω then ν ω else 0) ≤ γ := by
  by_contra hgt
  push Not at hgt
  let p : ℝ := ∑ ω : Ω, if E ω then ν ω else 0
  let q : ℝ := ∑ ω : Ω, if E ω then μ ω else 0
  have hp_gt : γ < p := hgt
  have hp_le1 : p ≤ 1 := by
    calc p ≤ ∑ ω : Ω, ν ω := Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact hν.nonneg ω]
      _ = 1 := hν.sum_eq_one
  have hp_pos : 0 < p := lt_trans (lt_of_lt_of_le h2ε_pos hγ_ge) hp_gt
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_nn : 0 ≤ q := Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact (hμ_pos ω).le; exact le_rfl]
    have hq_eq0 : q = 0 := le_antisymm (not_lt.mp hq0) hq_nn
    have hnoE : ∀ ω : Ω, ¬ E ω := fun ω hE => by
      have hle := Finset.single_le_sum (f := fun ω => if E ω then μ ω else 0)
        (fun ω' _ => by split_ifs <;> [exact (hμ_pos ω').le; exact le_rfl]) (Finset.mem_univ ω)
      simp only [hE, ↓reduceIte] at hle
      change μ ω ≤ q at hle
      linarith [hμ_pos ω]
    have hp0 : p = 0 := by
      dsimp only [p]
      refine Finset.sum_eq_zero fun ω _ => ?_
      simp [hnoE ω]
    linarith
  have h2ε_lt1 : 2 * ε < 1 := lt_of_le_of_lt hγ_ge hγ_lt
  have hq_lt1 : q < 1 := lt_of_le_of_lt heμ_le h2ε_lt1
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have h1m2ε_pos : 0 < 1 - 2 * ε := sub_pos.mpr h2ε_lt1
  have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le1
  have hnotE_μ : (∑ ω : Ω, if ¬ E ω then μ ω else 0) = 1 - q := by
    have hsplit : (∑ ω : Ω, (if E ω then μ ω else 0)) + (∑ ω : Ω, (if ¬ E ω then μ ω else 0)) =
        ∑ ω : Ω, μ ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hE : E ω <;> simp [hE]
    rw [hμ.sum_eq_one] at hsplit
    change q + (∑ ω : Ω, if ¬ E ω then μ ω else 0) = 1 at hsplit
    linarith
  have hnotE_ν : (∑ ω : Ω, if ¬ E ω then ν ω else 0) = 1 - p := by
    have hsplit : (∑ ω : Ω, (if E ω then ν ω else 0)) + (∑ ω : Ω, (if ¬ E ω then ν ω else 0)) =
        ∑ ω : Ω, ν ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hE : E ω <;> simp [hE]
    rw [hν.sum_eq_one] at hsplit
    change p + (∑ ω : Ω, if ¬ E ω then ν ω else 0) = 1 at hsplit
    linarith
  let Q : Ω → ℝ := fun ω => if E ω then (p / q) * μ ω else ((1 - p) / (1 - q)) * μ ω
  have hQ_dist : IsDist Q := by
    refine ⟨fun ω => ?_, ?_⟩
    · dsimp only [Q]; split_ifs
      · exact mul_nonneg (div_nonneg hp_pos.le hq_pos.le) (hμ_pos ω).le
      · exact mul_nonneg (div_nonneg h1mp_nn h1mq_pos.le) (hμ_pos ω).le
    · have hsum_Q : (∑ ω : Ω, Q ω) =
          (p / q) * (∑ ω : Ω, if E ω then μ ω else 0) +
            ((1 - p) / (1 - q)) * (∑ ω : Ω, if ¬ E ω then μ ω else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only [Q]
        by_cases hE : E ω <;> simp [hE]
      rw [hsum_Q]
      change (p / q) * q + ((1 - p) / (1 - q)) * (∑ ω : Ω, if ¬ E ω then μ ω else 0) = 1
      rw [hnotE_μ, div_mul_cancel₀ _ hq_pos.ne', div_mul_cancel₀ _ h1mq_pos.ne']
      ring
  have hQ_ac : ∀ ω : Ω, 0 < ν ω → 0 < Q ω := by
    intro ω hν_pos
    dsimp only [Q]
    by_cases hE : E ω
    · simp only [hE, ↓reduceIte]
      exact mul_pos (div_pos hp_pos hq_pos) (hμ_pos ω)
    · simp only [hE, ↓reduceIte]
      have hν_le_rest : ν ω ≤ 1 - p := by
        rw [← hnotE_ν]
        have hle := Finset.single_le_sum (f := fun ω' => if ¬ E ω' then ν ω' else 0)
          (fun ω' _ => by split_ifs <;> [exact le_rfl; exact hν.nonneg ω']) (Finset.mem_univ ω)
        simpa [hE] using hle
      have h1mp_pos : 0 < 1 - p := lt_of_lt_of_le hν_pos hν_le_rest
      exact mul_pos (div_pos h1mp_pos h1mq_pos) (hμ_pos ω)
  have hkl_nuQ_nn : 0 ≤ MNSW98RoundEliminationCore.klDiv ν Q := by
    have hpin := pinsker_ineq hν hQ_dist hQ_ac
    have hsq : 0 ≤ 2 * tvDist ν Q ^ 2 := by positivity
    linarith
  have hdpi : klDivBin p q ≤ MNSW98RoundEliminationCore.klDiv ν μ := by
    have hdiff :
        MNSW98RoundEliminationCore.klDiv ν μ - MNSW98RoundEliminationCore.klDiv ν Q =
          klDivBin p q := by
      unfold MNSW98RoundEliminationCore.klDiv
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ ω : Ω, ν ω * Real.log (ν ω / μ ω) - ν ω * Real.log (ν ω / Q ω) =
          (if E ω then ν ω * Real.log (p / q) else
            if p = 1 then 0 else ν ω * Real.log ((1 - p) / (1 - q))) := by
        intro ω
        rcases (hν.nonneg ω).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hQ_pos := hQ_ac ω hpos
          by_cases hE : E ω
          · simp only [hE, ↓reduceIte, Q]
            have hdiv : (ν ω / ((p / q) * μ ω)) = (ν ω / μ ω) / (p / q) := by
              field_simp [hq_pos.ne', hp_pos.ne', (hμ_pos ω).ne']
            rw [hdiv, Real.log_div (div_pos hpos (hμ_pos ω)).ne' (div_pos hp_pos hq_pos).ne']
            ring
          · have hν_le_rest : ν ω ≤ 1 - p := by
              rw [← hnotE_ν]
              have hle := Finset.single_le_sum (f := fun ω' => if ¬ E ω' then ν ω' else 0)
                (fun ω' _ => by split_ifs <;> [exact le_rfl; exact hν.nonneg ω']) (Finset.mem_univ ω)
              simpa [hE] using hle
            have hp_ne1 : p ≠ 1 := by linarith
            have h1mp_pos : 0 < 1 - p := by linarith
            simp only [hE, ↓reduceIte, hp_ne1, Q]
            have hdiv : (ν ω / (((1 - p) / (1 - q)) * μ ω)) = (ν ω / μ ω) / ((1 - p) / (1 - q)) := by
              field_simp [h1mq_pos.ne', h1mp_pos.ne', (hμ_pos ω).ne']
            rw [hdiv, Real.log_div (div_pos hpos (hμ_pos ω)).ne' (div_pos h1mp_pos h1mq_pos).ne']
            ring
      simp_rw [hterm]
      by_cases hp1 : p = 1
      · have hzero : ∀ ω : Ω, (if E ω then ν ω * Real.log (p / q) else
            if p = 1 then 0 else ν ω * Real.log ((1 - p) / (1 - q))) =
            (if E ω then ν ω else 0) * Real.log (p / q) := by
          intro ω; by_cases hE : E ω <;> simp [hE, hp1]
        simp_rw [hzero, ← Finset.sum_mul]
        change p * Real.log (p / q) = klDivBin p q
        simp [klDivBin, hp1, Real.log_inv]
      · have hsplit : ∀ ω : Ω, (if E ω then ν ω * Real.log (p / q) else
            if p = 1 then 0 else ν ω * Real.log ((1 - p) / (1 - q))) =
            (if E ω then ν ω else 0) * Real.log (p / q) +
              (if ¬ E ω then ν ω else 0) * Real.log ((1 - p) / (1 - q)) := by
          intro ω; by_cases hE : E ω <;> simp [hE, hp1]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hnotE_ν]
        change p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) = klDivBin p q
        simp [klDivBin, hp1]
    linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le h2ε_pos hγ_ge
  have hmono_q : klDivBin γ (2 * ε) ≤ klDivBin γ q := by
    have hsub_eq : klDivBin γ (2 * ε) - klDivBin γ q =
        γ * Real.log (q / (2 * ε)) + (1 - γ) * Real.log ((1 - q) / (1 - 2 * ε)) := by
      unfold klDivBin
      simp only [hγ_lt.ne, ↓reduceIte]
      rw [Real.log_div hγ_pos.ne' h2ε_pos.ne', Real.log_div h1mγ_pos.ne' h1m2ε_pos.ne',
        Real.log_div hγ_pos.ne' hq_pos.ne', Real.log_div h1mγ_pos.ne' h1mq_pos.ne',
        Real.log_div hq_pos.ne' h2ε_pos.ne', Real.log_div h1mq_pos.ne' h1m2ε_pos.ne']
      ring
    have hlog1 : Real.log (q / (2 * ε)) ≤ q / (2 * ε) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq_pos h2ε_pos)
    have hlog2 : Real.log ((1 - q) / (1 - 2 * ε)) ≤ (1 - q) / (1 - 2 * ε) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1mq_pos h1m2ε_pos)
    have hγ_pos' : 0 ≤ γ := hγ_pos.le
    have hε_ne : ε ≠ 0 := by linarith
    have hlin : γ * (q / (2 * ε) - 1) + (1 - γ) * ((1 - q) / (1 - 2 * ε) - 1) =
        (2 * ε - q) * (2 * ε - γ) / (2 * ε * (1 - 2 * ε)) := by
      field_simp [hε_ne, h2ε_pos.ne', h1m2ε_pos.ne']; ring
    have hnonpos : (2 * ε - q) * (2 * ε - γ) / (2 * ε * (1 - 2 * ε)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr heμ_le) (sub_nonpos.mpr hγ_ge))
        (mul_pos h2ε_pos h1m2ε_pos).le
    have hle : γ * Real.log (q / (2 * ε)) + (1 - γ) * Real.log ((1 - q) / (1 - 2 * ε)) ≤
        γ * (q / (2 * ε) - 1) + (1 - γ) * ((1 - q) / (1 - 2 * ε) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hlog1 hγ_pos') (mul_le_mul_of_nonneg_left hlog2 h1mγ_pos.le)
    linarith
  have hmono_p : klDivBin γ q < klDivBin p q := by
    let ν2 : Bool → ℝ := fun b => if b then p else 1 - p
    let μ2 : Bool → ℝ := fun b => if b then γ else 1 - γ
    have hν2 : IsDist ν2 := ⟨fun b => by cases b <;> simp [ν2] <;> linarith, by simp [ν2]⟩
    have hμ2 : IsDist μ2 := ⟨fun b => by cases b <;> simp [μ2] <;> linarith, by simp [μ2]⟩
    have hμ2_pos : ∀ b : Bool, 0 < μ2 b := fun b => by cases b <;> simp [μ2] <;> linarith
    have hpin := pinsker_ineq hν2 hμ2 (fun b _ => hμ2_pos b)
    have htv : tvDist ν2 μ2 = p - γ := by
      unfold tvDist
      simp only [Fintype.sum_bool]
      dsimp only [ν2, μ2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : |p - γ| = p - γ := abs_of_pos (sub_pos.mpr hp_gt)
      have h2 : |(1 - p) - (1 - γ)| = p - γ := by
        rw [show (1 - p) - (1 - γ) = -(p - γ) by ring, abs_neg, abs_of_pos (sub_pos.mpr hp_gt)]
      rw [h1, h2]; ring
    have hkl2_eq : MNSW98RoundEliminationCore.klDiv ν2 μ2 = klDivBin p γ := by
      unfold MNSW98RoundEliminationCore.klDiv klDivBin
      simp only [Fintype.sum_bool, ν2, μ2, ↓reduceIte]
      by_cases hp1 : p = 1
      · simp [hp1, Real.log_inv]
      · simp [hp1]
    have hkl_pos : 0 < klDivBin p γ := by
      rw [htv, hkl2_eq] at hpin
      have hsq_pos : 0 < 2 * (p - γ) ^ 2 := by positivity
      linarith
    have hthree : klDivBin p q - klDivBin γ q =
        klDivBin p γ + (p - γ) * Real.log ((γ * (1 - q)) / ((1 - γ) * q)) := by
      unfold klDivBin
      simp only [hγ_lt.ne, ↓reduceIte]
      by_cases hp1 : p = 1
      · simp only [hp1, ↓reduceIte]
        rw [Real.log_div hγ_pos.ne' hq_pos.ne', Real.log_div h1mγ_pos.ne' h1mq_pos.ne',
          Real.log_div (mul_pos hγ_pos h1mq_pos).ne' (mul_pos h1mγ_pos hq_pos).ne',
          Real.log_mul hγ_pos.ne' h1mq_pos.ne', Real.log_mul h1mγ_pos.ne' hq_pos.ne']
        ring
      · simp only [hp1, ↓reduceIte]
        have h1mp_pos : 0 < 1 - p := lt_of_le_of_ne h1mp_nn (fun h => hp1 (by linarith))
        rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div h1mp_pos.ne' h1mq_pos.ne',
          Real.log_div hγ_pos.ne' hq_pos.ne', Real.log_div h1mγ_pos.ne' h1mq_pos.ne',
          Real.log_div hp_pos.ne' hγ_pos.ne', Real.log_div h1mp_pos.ne' h1mγ_pos.ne',
          Real.log_div (mul_pos hγ_pos h1mq_pos).ne' (mul_pos h1mγ_pos hq_pos).ne',
          Real.log_mul hγ_pos.ne' h1mq_pos.ne', Real.log_mul h1mγ_pos.ne' hq_pos.ne']
        ring
    have hratio_ge1 : 1 ≤ (γ * (1 - q)) / ((1 - γ) * q) := by
      rw [one_le_div (mul_pos h1mγ_pos hq_pos)]
      nlinarith [heμ_le, hγ_ge]
    have hlog_nn : 0 ≤ (p - γ) * Real.log ((γ * (1 - q)) / ((1 - γ) * q)) :=
      mul_nonneg (sub_nonneg.mpr hp_gt.le) (Real.log_nonneg hratio_ge1)
    linarith
  linarith
/-- Pushforward distribution of `C : Ω → Fin (M + 1)` under `p : Ω → ℝ`. -/
noncomputable def pushFinDist {Ω : Type} [Fintype Ω] (M : Nat) (p : Ω → ℝ) (C : Ω → Fin (M + 1)) :
    Fin (M + 1) → ℝ :=
  fun k => ∑ ω ∈ Finset.univ.filter (fun ω => C ω = k), p ω
/-- `pushFinDist` is a probability distribution whenever `p` is. -/
theorem isDist_pushFinDist {Ω : Type} [Fintype Ω] (M : Nat) {p : Ω → ℝ} (hp : IsDist p)
    (C : Ω → Fin (M + 1)) : IsDist (pushFinDist M p C) := by
  refine ⟨fun k => Finset.sum_nonneg fun ω _ => hp.nonneg ω, ?_⟩
  unfold pushFinDist
  rw [Finset.sum_fiberwise_of_maps_to (g := C) (fun ω _ => Finset.mem_univ (C ω))]
  exact hp.sum_eq_one
/-- **Geometric-Reference Entropy Cap:**
For `C : Ω → Fin (M + 1)` under `p : Ω → ℝ` (`IsDist p`),
`H(C) ≤ (E_p[C] + 1) * Real.log 2`, proved via `q(k) = (1/2)^{k + 1}` and `log x ≤ x - 1`. -/
theorem entropy_geom_cap {Ω : Type} [Fintype Ω] (M : Nat) {p : Ω → ℝ} (hp : IsDist p)
    (C : Ω → Fin (M + 1)) :
    entropy (pushFinDist M p C) ≤ (∑ ω : Ω, p ω * ((C ω).val : ℝ) + 1) * Real.log 2 := by
  let ν := pushFinDist M p C
  have hν : IsDist ν := isDist_pushFinDist M hp C
  let q : Fin (M + 1) → ℝ := fun k => (1 / 2 : ℝ) ^ (k.val + 1)
  have hq_sum_le : ∑ k : Fin (M + 1), q k ≤ 1 := by
    have hsum_range : ∀ m : Nat, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hcast : ∑ k : Fin (M + 1), q k = ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (k + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hcast, hsum_range (M + 1)]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
    linarith
  have hgibbs : ∑ k : Fin (M + 1), (Real.negMulLog (ν k) + ν k * Real.log (q k)) ≤ 0 := by
    have hterm : ∀ k : Fin (M + 1), Real.negMulLog (ν k) + ν k * Real.log (q k) ≤ q k - ν k := by
      intro k
      rcases (hν.nonneg k).eq_or_lt with hz | hpos
      · simp [← hz]; dsimp only [q]; positivity
      · have hq_pos : 0 < q k := by dsimp only [q]; positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hpos)
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrw : ν k * Real.log (q k / ν k) = Real.negMulLog (ν k) + ν k * Real.log (q k) := by
          rw [Real.log_div hq_pos.ne' hpos.ne']; simp only [Real.negMulLog]; ring
        have hrhs : ν k * (q k / ν k - 1) = q k - ν k := by field_simp [hpos.ne']
        linarith
    calc ∑ k : Fin (M + 1), (Real.negMulLog (ν k) + ν k * Real.log (q k))
        ≤ ∑ k : Fin (M + 1), (q k - ν k) := Finset.sum_le_sum fun k _ => hterm k
      _ = (∑ k : Fin (M + 1), q k) - (∑ k : Fin (M + 1), ν k) := Finset.sum_sub_distrib (f := q) (g := ν)
      _ ≤ 1 - 1 := by linarith [hq_sum_le, hν.sum_eq_one]
      _ = 0 := by ring
  rw [Finset.sum_add_distrib] at hgibbs
  have hexp_eq : - (∑ k : Fin (M + 1), ν k * Real.log (q k)) =
      (∑ ω : Ω, p ω * ((C ω).val : ℝ) + 1) * Real.log 2 := by
    have hlog_q : ∀ k : Fin (M + 1), -Real.log (q k) = ((k.val : ℝ) + 1) * Real.log 2 := by
      intro k
      dsimp only [q]
      rw [one_div, inv_pow, Real.log_inv, neg_neg, Real.log_pow]
      push_cast; ring
    have h1 : - (∑ k : Fin (M + 1), ν k * Real.log (q k)) =
        ∑ k : Fin (M + 1), ν k * (((k.val : ℝ) + 1) * Real.log 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_neg, hlog_q k]
    have h2 : ∑ k : Fin (M + 1), ν k * (((k.val : ℝ) + 1) * Real.log 2) =
        ((∑ k : Fin (M + 1), ν k * (k.val : ℝ)) + 1) * Real.log 2 := by
      have hexp : ∑ k : Fin (M + 1), ν k * (((k.val : ℝ) + 1) * Real.log 2) =
          ((∑ k : Fin (M + 1), ν k * (k.val : ℝ)) + (∑ k : Fin (M + 1), ν k)) * Real.log 2 := by
        rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hexp, hν.sum_eq_one]
    have h3 : (∑ k : Fin (M + 1), ν k * (k.val : ℝ)) = ∑ ω : Ω, p ω * ((C ω).val : ℝ) := by
      have hfib : (∑ ω : Ω, p ω * ((C ω).val : ℝ)) =
          ∑ k : Fin (M + 1), ∑ ω ∈ Finset.univ.filter (fun ω => C ω = k), p ω * ((C ω).val : ℝ) := by
        rw [Finset.sum_fiberwise_of_maps_to (g := C) (fun ω _ => Finset.mem_univ (C ω))]
      rw [hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [ν, pushFinDist]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]
    rw [h1, h2, h3]
  unfold entropy
  linarith
end ShearerAndEntropy
end PNP.ST13DiscreteGridIsoperimetricCore
