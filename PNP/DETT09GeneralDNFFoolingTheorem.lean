/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.GMRTV12IteratedRestrictionPRGCore
import PNP.HL25ProbablyUniformPRGCore
import PNP.Boppana97AverageSensitivityCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.LT21DNFCoverEncodingCore
import PNP.DETT09SmallBiasSandwichCore
/-!
# General Depth-2 (`DNF`/`CNF`) Fooling by Small-Bias Spaces (`DETT09` Section 4 & Section 3)

Zero-black-box formalization of Section 4 (`Theorems 4.1–4.2`, `Lemmas 4.3–4.5`, `Observation 2.9`)
and the repaired Section 3 read-once Bonferroni guard (`[DETT09-E1]`) of Anindya De, Omid Etesami,
Luca Trevisan, and Madhur Tulsiani, *"Improved Pseudorandom Generators for Depth 2 Circuits"*,
*ECCC TR09-141* (`https://eccc.weizmann.ac.il/report/2009/141/`) / *RANDOM 2010*, LNCS 6302,
pp. 504–517 (`doi:10.1007/978-3-642-15369-3_38`):

1. **`Observation 2.9`, `[DETT09-E6]` Normalization, `Lemma 4.3`, & `Lemma 4.4` (`Section 1`):**
   - Exact term Fourier `L₁` norm (`≤ 1`, unconditional including contradictory terms) and exact
     uniform acceptance probability `2 ^ (-|T.vars|)` for non-contradictory terms.
   - `[DETT09-E6]` normalization prelude bridging `F.hasVarWidth w` to literal-length width
     `(dnfNormalize F).hasWidth w` required by `hastad_switching_lemma_rp`.
   - Inline algebraic proof of `Lemma 4.3` (zero `[Baz07]` black box) and Wigderson suffix
     telescoping + Cauchy–Schwarz `Lemma 4.4`.
2. **Direct Switching-Lemma Proof of `Lemma 4.5` (`Section 2`, Zero `[Man95]` Black Box):**
   - Exact decision-tree Fourier `L₁` (`≤ 2 ^ depth`) and degree (`> depth` vanishes) bounds.
   - Exact `R_p` first-moment restriction-Fourier identity and second-moment restriction-Parseval
     identity combined with binomial Chebyshev and live `hastad_switching_lemma_rp` at
     `p = 1 / (64 * w)` (`16 * w * p = 1 / 4`), proving `fourierL1 g₁ ≤ 2 * (64 * w) ^ k` and
     `𝔼_U[(φ - g₁)²] ≤ 2 * 4 ^ (-r)` at `k = 128 * w * r` (`r ≥ 4`).
3. **General Depth-2 Fooling (`Theorems 4.1–4.2`) & Read-Once Bridge (`[DETT09-E1]`, `Section 3`):**
   - `dett09_thm4_1_width_dnf_epsBiased`, `dett09_thm4_1_width_dnf_cyclotomicPRG`,
     `dett09_thm4_2_general_dnf_cyclotomicPRG`, and De Morgan dual
     `dett09_thm4_2_general_cnf_cyclotomicPRG` with repaired `[DETT09-E6]` truncation width
     `w = max 1 (Nat.clog 2 (4 * m * E))` and seed `O(log n + log²(m * E) * log log(m * E))`.
   - `[DETT09-E1]` refutation of printed Case 2 at `k ∈ {2, 4, 6}`, exact rational `τ = k / 6`
     repair, and computable `cyclotomicAGHPGen` bridge to `rocnf_bonferroni_epsBiased_fooling`.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PNP.DETT09GeneralDNFFoolingTheorem
open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.GMRTV12IteratedRestrictionPRGCore
open PNP.HL25ProbablyUniformPRGCore
open PNP.Boppana97AverageSensitivityCore
  (Restriction completeAssign coordPMF restrictPMF restrictPMF_nonneg restrictPMF_sum_eq_one
   DTree)
open PNP.Boppana97DNFInfluenceBoundCore
  (Lit Term Clause DNF CNF cdt cdt_eval hastad_switching_lemma_rp termSatVal)
open PNP.LT21DNFCoverEncodingCore
  (dnfClean dnfClean_eval dnfClean_not_contradictory dnfClean_length_le
   dnfNormalize dnfNormalize_eval dnfNormalize_hasWidth dnfNormalize_hasRead
   termDedupVars_eval termVarsList termVarsList_nodup termVarsList_length dnfHasRead)
open PNP.DETT09SmallBiasSandwichCore
/-! ## Section 1: `Observation 2.9`, `[DETT09-E6]` Prelude, `Lemma 4.3`, & `Lemma 4.4` -/
section ObservationAndLemmas4344
/-- Rational `{0, 1}`-valued indicator of a DNF term `T`. -/
def termEvalQ {n : Nat} (T : Term n) (x : Fin n → Bool) : ℚ := if T.eval x then 1 else 0
/-- Rational `{0, 1}`-valued indicator of a DNF formula `F`. -/
def dnfEvalQ {n : Nat} (F : DNF n) (x : Fin n → Bool) : ℚ := if F.eval x then 1 else 0
/-- Rational `{0, 1}`-valued indicator of a CNF formula `F`. -/
def cnfEvalQ {n : Nat} (F : CNF n) (x : Fin n → Bool) : ℚ := if F.eval x then 1 else 0
/-- Event probability of a DNF equals expectation of `dnfEvalQ`. -/
theorem probEvent_dnf_eq_expect {n : Nat} (D : QDist (Fin n → Bool)) (F : DNF n) :
    probEvent D F.eval = expect D (dnfEvalQ F) :=
  Finset.sum_congr rfl fun x _ => by unfold dnfEvalQ; cases F.eval x <;> simp
/-- Event probability of a CNF equals expectation of `cnfEvalQ`. -/
theorem probEvent_cnf_eq_expect {n : Nat} (D : QDist (Fin n → Bool)) (F : CNF n) :
    probEvent D F.eval = expect D (cnfEvalQ F) :=
  Finset.sum_congr rfl fun x _ => by unfold cnfEvalQ; cases F.eval x <;> simp
private theorem fourierL1_one_eq (n : Nat) : fourierL1 (fun _ : Fin n → Bool => (1 : ℚ)) = 1 := by
  rw [fourierL1_const]; norm_num
private theorem singleLit_indicator_fourier {n : Nat} (v : Fin n) (pos : Bool) :
    let f : (Fin n → Bool) → ℚ := fun x => if Lit.eval x ⟨v, pos⟩ then 1 else 0
    DependsOnlyOn ({v} : Finset (Fin n)) f ∧
    expect (unifDist (Fin n → Bool)) f = (1 : ℚ) / 2 ∧
    fourierL1 f = 1 := by
  intro f
  let s : ℚ := if pos then -1 else 1
  have hf_eq : f = fun x => ((1 : ℚ) / 2) * chi ∅ x + (s / 2) * chi {v} x := by
    funext x; unfold f Lit.eval chi boolSign
    simp only [Finset.prod_empty, Finset.prod_singleton]
    cases pos <;> cases x v <;> norm_num [s]
  have hdep : DependsOnlyOn ({v} : Finset (Fin n)) f := fun x y hxy => by
    unfold f Lit.eval; rw [hxy v (Finset.mem_singleton_self v)]
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff f S = if S = ∅ then (1 : ℚ) / 2 else if S = {v} then s / 2 else 0 := by
    intro S
    rw [hf_eq, fourierCoeff_add, fourierCoeff_smul, fourierCoeff_smul,
      fourierCoeff_chi, fourierCoeff_chi]
    have hne : (∅ : Finset (Fin n)) ≠ {v} := (Finset.singleton_ne_empty v).symm
    by_cases h0 : S = ∅
    · subst h0; simp [hne]
    · by_cases h1 : S = {v}
      · subst h1; simp [hne.symm]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  have hexp : expect (unifDist (Fin n → Bool)) f = (1 : ℚ) / 2 := by
    rw [← fourierCoeff_empty, hcoeff]; simp
  have hl1 : fourierL1 f = 1 := by
    unfold fourierL1; simp_rw [hcoeff]
    have hne : ({v} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have hv_mem : ({v} : Finset (Fin n)) ∈ Finset.univ.erase (∅ : Finset (Fin n)) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hv_mem]
    have hzero :
        ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))).erase {v},
          |if S = ∅ then (1 : ℚ) / 2 else if S = {v} then s / 2 else 0| = 0 :=
      Finset.sum_eq_zero fun S hS => by
        simp [(Finset.mem_erase.mp hS).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1]
    rw [hzero, add_zero]; simp only [↓reduceIte, hne]; cases pos <;> norm_num [s]
  exact ⟨hdep, hexp, hl1⟩
private theorem nodup_conj_expect_and_l1 {n : Nat} (pol : Fin n → Bool) :
    ∀ vs : List (Fin n), vs.Nodup →
      let f : (Fin n → Bool) → ℚ :=
        fun x => if (vs.map (fun v => Lit.mk v (pol v))).all (Lit.eval x) then 1 else 0
      DependsOnlyOn vs.toFinset f ∧
      expect (unifDist (Fin n → Bool)) f = (1 / 2 : ℚ) ^ vs.length ∧
      fourierL1 f = 1
  | [], _ =>
      ⟨fun _ _ _ => rfl, by simpa using expect_const_rat (unifDist (Fin n → Bool)) 1,
        by simpa using fourierL1_one_eq n⟩
  | v :: vs, hnd => by
      obtain ⟨hv_not, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨ih_dep, ih_exp, ih_l1⟩ := nodup_conj_expect_and_l1 pol vs hnd'
      obtain ⟨h1_dep, h1_exp, h1_l1⟩ := singleLit_indicator_fourier v (pol v)
      have hdisj : Disjoint ({v} : Finset (Fin n)) vs.toFinset := by
        rw [Finset.disjoint_singleton_left]; simpa using hv_not
      let f1 : (Fin n → Bool) → ℚ := fun x => if Lit.eval x ⟨v, pol v⟩ then 1 else 0
      let f2 : (Fin n → Bool) → ℚ :=
        fun x => if (vs.map (fun u => Lit.mk u (pol u))).all (Lit.eval x) then 1 else 0
      have hprod :
          (fun x : Fin n → Bool =>
            if ((v :: vs).map (fun u => Lit.mk u (pol u))).all (Lit.eval x) then (1 : ℚ) else 0) =
            fun x => f1 x * f2 x := by
        funext x; simp only [List.map_cons, List.all_cons, f1, f2]
        cases Lit.eval x ⟨v, pol v⟩ <;> cases (vs.map (fun u => Lit.mk u (pol u))).all (Lit.eval x) <;>
          norm_num
      have hdep : DependsOnlyOn (v :: vs).toFinset (fun x => f1 x * f2 x) := fun x y hxy => by
        have h1 := h1_dep x y fun u hu => hxy u (by simp [Finset.mem_singleton.mp hu])
        have h2 := ih_dep x y fun u hu => hxy u (by simp [List.mem_toFinset.mp hu])
        dsimp only [f1, f2] at h1 h2 ⊢; rw [h1, h2]
      rw [hprod]
      refine ⟨hdep, ?_, ?_⟩
      · rw [expect_mul_disjoint_unif hdisj h1_dep ih_dep, h1_exp, ih_exp, List.length_cons, pow_succ']
      · rw [fourierL1_mul_disjoint hdisj h1_dep ih_dep, h1_l1, ih_l1, mul_one]
/-- **DETT09 Observation 2.9 (`obs2_9_termEvalQ_fourierL1_le_one`):**
Every DNF term `T` (contradictory or non-contradictory) has `fourierL1 (termEvalQ T) ≤ 1`. -/
theorem obs2_9_termEvalQ_fourierL1_le_one {n : Nat} (T : Term n) :
    fourierL1 (termEvalQ T) ≤ 1 := by
  cases hc : T.isContradictory
  · have heq : termEvalQ T =
        fun x => if ((termVarsList T).map (fun v => Lit.mk v (termSatVal T v))).all (Lit.eval x)
          then (1 : ℚ) else 0 := by
      funext x; unfold termEvalQ; rw [← termDedupVars_eval hc x]; rfl
    rw [heq]
    exact le_of_eq (nodup_conj_expect_and_l1 (termSatVal T) (termVarsList T) (termVarsList_nodup T)).2.2
  · have hzero : termEvalQ T = fun _ => 0 := by
      funext x; unfold termEvalQ
      rw [Boppana97DNFInfluenceBoundCore.Term.eval_eq_false_of_contradictory hc x]; rfl
    rw [hzero, fourierL1_const, abs_zero]; norm_num
/-- Exact uniform acceptance probability of a non-contradictory term `T` is `(1/2) ^ T.vars.card`. -/
theorem termEvalQ_expect_unif_of_not_contradictory {n : Nat} {T : Term n}
    (hc : T.isContradictory = false) :
    expect (unifDist (Fin n → Bool)) (termEvalQ T) = (1 / 2 : ℚ) ^ T.vars.card := by
  have heq : termEvalQ T =
      fun x => if ((termVarsList T).map (fun v => Lit.mk v (termSatVal T v))).all (Lit.eval x)
        then (1 : ℚ) else 0 := by
    funext x; unfold termEvalQ; rw [← termDedupVars_eval hc x]; rfl
  rw [heq, (nodup_conj_expect_and_l1 (termSatVal T) (termVarsList T) (termVarsList_nodup T)).2.1,
    termVarsList_length]
/-- **`[DETT09-E6]` Term-Deduplication & Contradiction-Cleaning Normalization Prelude:**
Converts any DNF `F` with variable-width `F.hasVarWidth w` into an equivalent DNF `dnfNormalize F`
with literal-length width `hasWidth w` (as required by `hastad_switching_lemma_rp`), no more terms,
and preserved read-`k` bound. -/
theorem dett09_e6_dnfNormalize_bridge {n w k : Nat} (F : DNF n)
    (hw : F.hasVarWidth w) (hr : dnfHasRead F k) :
    (∀ x, (dnfNormalize F).eval x = F.eval x) ∧
    (dnfNormalize F).hasWidth w ∧
    (dnfNormalize F).length ≤ F.length ∧
    dnfHasRead (dnfNormalize F) k :=
  ⟨dnfNormalize_eval F, dnfNormalize_hasWidth hw,
    by simp [dnfNormalize, dnfClean_length_le], dnfNormalize_hasRead hr⟩
/-- Lower quadratic sandwich approximator `f_l(x) = 1 - (1 - g(x))²` (`DETT09 Lemma 4.3`). -/
def sandwichLower {n : Nat} (g : (Fin n → Bool) → ℚ) (x : Fin n → Bool) : ℚ := 1 - (1 - g x) ^ 2
/-- Upper quadratic sandwich approximator `f_u(x) = 1 - (1 - ∑_i A_i(x)) * (1 - g(x))²`
(`DETT09 Lemma 4.3`). -/
def sandwichUpper {n : Nat} (F : DNF n) (g : (Fin n → Bool) → ℚ) (x : Fin n → Bool) : ℚ :=
  1 - (1 - ∑ i : Fin F.length, termEvalQ (F.get i) x) * (1 - g x) ^ 2
/-- **DETT09 Lemma 4.3 (Zero-Black-Box Algebraic Quadratic Sandwich):**
For any DNF `F` and any function `g` vanishing whenever `F.eval x = false`, the pair
`(sandwichLower g, sandwichUpper F g)` sandwiches `dnfEvalQ F` with `L₁`-errors
`≤ 𝔼_U[(φ - g)²]` and `≤ |F| * 𝔼_U[(φ - g)²]` and explicit Fourier `L₁` norm bounds. -/
theorem dett09_lemma4_3_sandwich_of_l2_approx {n : Nat} (F : DNF n)
    (g : (Fin n → Bool) → ℚ) (hg0 : ∀ x, F.eval x = false → g x = 0) :
    (∀ x, sandwichLower g x ≤ dnfEvalQ F x ∧ dnfEvalQ F x ≤ sandwichUpper F g x) ∧
    expect (unifDist (Fin n → Bool)) (fun x => dnfEvalQ F x - sandwichLower g x) ≤
      expect (unifDist (Fin n → Bool)) (fun x => (dnfEvalQ F x - g x) ^ 2) ∧
    expect (unifDist (Fin n → Bool)) (fun x => sandwichUpper F g x - dnfEvalQ F x) ≤
      (F.length : ℚ) * expect (unifDist (Fin n → Bool)) (fun x => (dnfEvalQ F x - g x) ^ 2) ∧
    fourierL1 (sandwichLower g) ≤ 1 + (1 + fourierL1 g) ^ 2 ∧
    fourierL1 (sandwichUpper F g) ≤ 1 + (1 + (F.length : ℚ)) * (1 + fourierL1 g) ^ 2 := by
  have hS_bounds : ∀ x : Fin n → Bool,
      (F.eval x = false → ∑ i : Fin F.length, termEvalQ (F.get i) x = 0) ∧
      (F.eval x = true → 1 ≤ ∑ i : Fin F.length, termEvalQ (F.get i) x ∧
        ∑ i : Fin F.length, termEvalQ (F.get i) x ≤ (F.length : ℚ)) := by
    intro x; constructor
    · intro hf
      unfold Boppana97DNFInfluenceBoundCore.DNF.eval at hf
      refine Finset.sum_eq_zero fun i _ => ?_
      have hti : (F.get i).eval x = false := by
        have hall := List.any_eq_false.mp hf (F.get i) (List.get_mem F i)
        cases h : (F.get i).eval x <;> simp_all
      unfold termEvalQ; rw [hti]; rfl
    · intro ht
      unfold Boppana97DNFInfluenceBoundCore.DNF.eval at ht
      obtain ⟨T, hTF, hTx⟩ := List.any_eq_true.mp ht
      obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp hTF
      refine ⟨?_, ?_⟩
      · have hterm1 : termEvalQ (F.get i₀) x = 1 := by unfold termEvalQ; rw [hi₀, hTx]; rfl
        have hnn : ∀ i ∈ (Finset.univ : Finset (Fin F.length)), 0 ≤ termEvalQ (F.get i) x :=
          fun i _ => by unfold termEvalQ; split_ifs <;> norm_num
        linarith [Finset.single_le_sum hnn (Finset.mem_univ i₀)]
      · calc ∑ i : Fin F.length, termEvalQ (F.get i) x
            ≤ ∑ _i : Fin F.length, (1 : ℚ) := Finset.sum_le_sum fun i _ => by
                unfold termEvalQ; split_ifs <;> norm_num
          _ = (F.length : ℚ) := by simp
  have hpt : ∀ x : Fin n → Bool,
      sandwichLower g x ≤ dnfEvalQ F x ∧ dnfEvalQ F x ≤ sandwichUpper F g x ∧
      dnfEvalQ F x - sandwichLower g x ≤ (dnfEvalQ F x - g x) ^ 2 ∧
      sandwichUpper F g x - dnfEvalQ F x ≤ (F.length : ℚ) * (dnfEvalQ F x - g x) ^ 2 := by
    intro x
    cases hFx : F.eval x
    · have hgx := hg0 x hFx
      have hSx := (hS_bounds x).1 hFx
      unfold sandwichLower sandwichUpper dnfEvalQ
      rw [hFx, hgx, hSx]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hnn : (0 : ℚ) ≤ (F.length : ℚ) := Nat.cast_nonneg _
      exact ⟨by norm_num, by norm_num, by norm_num, by nlinarith⟩
    · obtain ⟨hS1, hSm⟩ := (hS_bounds x).2 hFx
      unfold sandwichLower sandwichUpper dnfEvalQ; rw [hFx]; simp only [↓reduceIte]
      have hsq : 0 ≤ (1 - g x) ^ 2 := sq_nonneg _
      exact ⟨by nlinarith, by nlinarith, by linarith, by nlinarith⟩
  have hL1_1mg : fourierL1 (fun x => 1 - g x) ≤ 1 + fourierL1 g :=
    (fourierL1_sub_le _ _).trans (by rw [fourierL1_one_eq])
  have hL1_sq : fourierL1 (fun x => (1 - g x) ^ 2) ≤ (1 + fourierL1 g) ^ 2 := by
    have hnn := fourierL1_nonneg (fun x => 1 - g x)
    have hnn2 : 0 ≤ 1 + fourierL1 g := by linarith [fourierL1_nonneg g]
    exact (fourierL1_sq_le _).trans (by nlinarith)
  have hL1_lo : fourierL1 (sandwichLower g) ≤ 1 + (1 + fourierL1 g) ^ 2 := by
    unfold sandwichLower
    exact (fourierL1_sub_le _ _).trans (by rw [fourierL1_one_eq]; linarith)
  have hL1_sumA : fourierL1 (fun x => ∑ i : Fin F.length, termEvalQ (F.get i) x) ≤ (F.length : ℚ) :=
    (fourierL1_finset_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ => obs2_9_termEvalQ_fourierL1_le_one (F.get i)).trans (by simp))
  have hL1_1mS : fourierL1 (fun x => 1 - ∑ i : Fin F.length, termEvalQ (F.get i) x) ≤
      1 + (F.length : ℚ) :=
    (fourierL1_sub_le _ _).trans (by rw [fourierL1_one_eq]; linarith)
  have hL1_hi : fourierL1 (sandwichUpper F g) ≤ 1 + (1 + (F.length : ℚ)) * (1 + fourierL1 g) ^ 2 := by
    unfold sandwichUpper
    have hmul := (fourierL1_mul_le (fun x => 1 - ∑ i : Fin F.length, termEvalQ (F.get i) x)
      (fun x => (1 - g x) ^ 2)).trans (mul_le_mul hL1_1mS hL1_sq (fourierL1_nonneg _) (by positivity))
    exact (fourierL1_sub_le _ _).trans (by rw [fourierL1_one_eq]; linarith)
  refine ⟨fun x => ⟨(hpt x).1, (hpt x).2.1⟩,
    expect_le_expect_rat _ fun x => (hpt x).2.2.1, ?_, hL1_lo, hL1_hi⟩
  rw [← expect_smul_rat]
  exact expect_le_expect_rat _ fun x => (hpt x).2.2.2
/-- Exact Wigderson suffix-telescoping identity for any DNF `F`. -/
theorem wigderson_suffix_telescoping {n : Nat} :
    ∀ (F : DNF n) (x : Fin n → Bool),
      dnfEvalQ F x =
        ∑ i : Fin F.length, termEvalQ (F.get i) x * (1 - dnfEvalQ (F.drop (i.1 + 1)) x)
  | [], _ => by simp [dnfEvalQ, Boppana97DNFInfluenceBoundCore.DNF.eval]
  | T :: Ts, x => by
      have hsum :
          ∑ i : Fin (T :: Ts).length,
              termEvalQ ((T :: Ts).get i) x * (1 - dnfEvalQ ((T :: Ts).drop (i.1 + 1)) x) =
            termEvalQ T x * (1 - dnfEvalQ Ts x) +
              ∑ i : Fin Ts.length,
                termEvalQ (Ts.get i) x * (1 - dnfEvalQ (Ts.drop (i.1 + 1)) x) :=
        Fin.sum_univ_succ (n := Ts.length)
          (fun i : Fin (Ts.length + 1) =>
            termEvalQ ((T :: Ts).get i) x * (1 - dnfEvalQ ((T :: Ts).drop (i.1 + 1)) x))
      rw [hsum, ← wigderson_suffix_telescoping Ts x]
      unfold dnfEvalQ termEvalQ Boppana97DNFInfluenceBoundCore.DNF.eval
      simp only [List.any_cons]
      by_cases h1 : T.eval x = true <;>
        by_cases h2 : Ts.any (Boppana97DNFInfluenceBoundCore.Term.eval x) = true <;>
        simp [h1, h2]
/-- Wigderson combined approximator `g(x) = ∑_i A_i(x) * (1 - g_i(x))` (`DETT09 Lemma 4.4`). -/
def wigdersonApprox {n : Nat} (F : DNF n) (gs : Fin F.length → (Fin n → Bool) → ℚ)
    (x : Fin n → Bool) : ℚ :=
  ∑ i : Fin F.length, termEvalQ (F.get i) x * (1 - gs i x)
/-- **DETT09 Lemma 4.4 (Wigderson Telescoping + Cauchy–Schwarz Combination):**
If each suffix `F.drop (i + 1)` is `L₂`-approximated within `η` by `gs i` with `fourierL1 ≤ L`,
then `wigdersonApprox F gs` vanishes whenever `F.eval x = false`, satisfies
`𝔼_U[(φ - g)²] ≤ |F|² * η`, and has `fourierL1 g ≤ |F| * (1 + L)`. -/
theorem dett09_lemma4_4_wigderson_telescoping {n : Nat} (F : DNF n)
    (gs : Fin F.length → (Fin n → Bool) → ℚ) {η L : ℚ}
    (hl2 : ∀ i : Fin F.length,
      expect (unifDist (Fin n → Bool)) (fun x => (dnfEvalQ (F.drop (i.1 + 1)) x - gs i x) ^ 2) ≤ η)
    (hl1 : ∀ i : Fin F.length, fourierL1 (gs i) ≤ L) :
    (∀ x, F.eval x = false → wigdersonApprox F gs x = 0) ∧
    expect (unifDist (Fin n → Bool)) (fun x => (dnfEvalQ F x - wigdersonApprox F gs x) ^ 2) ≤
      (F.length : ℚ) ^ 2 * η ∧
    fourierL1 (wigdersonApprox F gs) ≤ (F.length : ℚ) * (1 + L) := by
  have hvan : ∀ x, F.eval x = false → wigdersonApprox F gs x = 0 := fun x hf => by
    unfold wigdersonApprox
    unfold Boppana97DNFInfluenceBoundCore.DNF.eval at hf
    refine Finset.sum_eq_zero fun i _ => ?_
    have hti : (F.get i).eval x = false := by
      have hall := List.any_eq_false.mp hf (F.get i) (List.get_mem F i)
      cases h : (F.get i).eval x <;> simp_all
    unfold termEvalQ; rw [hti]; norm_num
  have hpt_sq : ∀ x : Fin n → Bool,
      (dnfEvalQ F x - wigdersonApprox F gs x) ^ 2 ≤
        (F.length : ℚ) * ∑ i : Fin F.length, (dnfEvalQ (F.drop (i.1 + 1)) x - gs i x) ^ 2 := by
    intro x
    have hdiff : dnfEvalQ F x - wigdersonApprox F gs x =
        ∑ i : Fin F.length,
          1 * (termEvalQ (F.get i) x * (gs i x - dnfEvalQ (F.drop (i.1 + 1)) x)) := by
      rw [wigderson_suffix_telescoping F x]; unfold wigdersonApprox; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    have hcs := sq_sum_mul_le (Finset.univ : Finset (Fin F.length)) (fun _ => (1 : ℚ))
      (fun i => termEvalQ (F.get i) x * (gs i x - dnfEvalQ (F.drop (i.1 + 1)) x))
    have hones : (∑ _i : Fin F.length, (1 : ℚ) ^ 2) = (F.length : ℚ) := by simp
    rw [hones] at hcs
    have hterm_le :
        ∑ i : Fin F.length, (termEvalQ (F.get i) x * (gs i x - dnfEvalQ (F.drop (i.1 + 1)) x)) ^ 2 ≤
          ∑ i : Fin F.length, (dnfEvalQ (F.drop (i.1 + 1)) x - gs i x) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hA : termEvalQ (F.get i) x = 0 ∨ termEvalQ (F.get i) x = 1 := by
        unfold termEvalQ; split_ifs <;> simp
      rcases hA with h0 | h1
      · rw [h0, zero_mul, zero_pow (by decide)]; exact sq_nonneg _
      · rw [h1, one_mul]; exact le_of_eq (by ring)
    exact hcs.trans (mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg _))
  have hl2_bd :
      expect (unifDist (Fin n → Bool)) (fun x => (dnfEvalQ F x - wigdersonApprox F gs x) ^ 2) ≤
        (F.length : ℚ) ^ 2 * η := by
    have hswap :
        expect (unifDist (Fin n → Bool))
          (fun x => (F.length : ℚ) *
            ∑ i : Fin F.length, (dnfEvalQ (F.drop (i.1 + 1)) x - gs i x) ^ 2) =
        (F.length : ℚ) * ∑ i : Fin F.length,
          expect (unifDist (Fin n → Bool))
            (fun x => (dnfEvalQ (F.drop (i.1 + 1)) x - gs i x) ^ 2) := by
      rw [expect_smul_rat]; congr 1; unfold expect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    calc expect (unifDist (Fin n → Bool)) (fun x => (dnfEvalQ F x - wigdersonApprox F gs x) ^ 2)
        ≤ (F.length : ℚ) * ∑ i : Fin F.length,
            expect (unifDist (Fin n → Bool))
              (fun x => (dnfEvalQ (F.drop (i.1 + 1)) x - gs i x) ^ 2) :=
          (expect_le_expect_rat _ hpt_sq).trans (le_of_eq hswap)
      _ ≤ (F.length : ℚ) * ∑ _i : Fin F.length, η :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hl2 i) (Nat.cast_nonneg _)
      _ = (F.length : ℚ) ^ 2 * η := by simp [sq]; ring
  have hl1_bd : fourierL1 (wigdersonApprox F gs) ≤ (F.length : ℚ) * (1 + L) := by
    unfold wigdersonApprox
    calc fourierL1 (fun x => ∑ i : Fin F.length, termEvalQ (F.get i) x * (1 - gs i x))
        ≤ ∑ i : Fin F.length, fourierL1 (termEvalQ (F.get i)) * fourierL1 (fun x => 1 - gs i x) :=
          (fourierL1_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ => fourierL1_mul_le _ _)
      _ ≤ ∑ _i : Fin F.length, (1 : ℚ) * (1 + L) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h2 : fourierL1 (fun x => 1 - gs i x) ≤ 1 + L :=
            (fourierL1_sub_le _ _).trans (by rw [fourierL1_one_eq]; linarith [hl1 i])
          exact mul_le_mul (obs2_9_termEvalQ_fourierL1_le_one _) h2 (fourierL1_nonneg _) (by norm_num)
      _ = (F.length : ℚ) * (1 + L) := by simp; ring
  exact ⟨hvan, hl2_bd, hl1_bd⟩
end ObservationAndLemmas4344
/-! ## Section 2: Zero-Black-Box `Lemma 4.5` via `hastad_switching_lemma_rp` -/
section Lemma45SwitchingFourier
/-- Rational `{0, 1}`-valued indicator of a decision tree `T : DTree n`. -/
def dtreeEvalQ {n : Nat} (T : DTree n) (x : Fin n → Bool) : ℚ := if T.eval x then 1 else 0
/-- Every decision tree `T` satisfies `fourierL1 (dtreeEvalQ T) ≤ 2 ^ T.depth`. -/
theorem dtree_fourierL1_le_two_pow_depth {n : Nat} :
    ∀ T : DTree n, fourierL1 (dtreeEvalQ T) ≤ (2 : ℚ) ^ T.depth
  | .leaf false => by
      have h : dtreeEvalQ (DTree.leaf false : DTree n) = fun _ => 0 := rfl
      rw [h, fourierL1_const, abs_zero]; norm_num [DTree.depth]
  | .leaf true => by
      have h : dtreeEvalQ (DTree.leaf true : DTree n) = fun _ => 1 := rfl
      rw [h, fourierL1_one_eq]; norm_num [DTree.depth]
  | .branch v lo hi => by
      let ind0 : (Fin n → Bool) → ℚ := fun x => if Lit.eval x ⟨v, false⟩ then 1 else 0
      let ind1 : (Fin n → Bool) → ℚ := fun x => if Lit.eval x ⟨v, true⟩ then 1 else 0
      have hsplit : dtreeEvalQ (DTree.branch v lo hi) =
          fun x => ind0 x * dtreeEvalQ lo x + ind1 x * dtreeEvalQ hi x := by
        funext x
        change (if (if x v then hi.eval x else lo.eval x) then (1 : ℚ) else 0) = _
        dsimp only [ind0, ind1, dtreeEvalQ, Lit.eval]
        by_cases hxv : x v = true <;> simp [hxv]
      rw [hsplit]
      have hl0 : fourierL1 ind0 = 1 := (singleLit_indicator_fourier v false).2.2
      have hl1 : fourierL1 ind1 = 1 := (singleLit_indicator_fourier v true).2.2
      have hmul0 : fourierL1 (fun x => ind0 x * dtreeEvalQ lo x) ≤ fourierL1 (dtreeEvalQ lo) := by
        simpa [hl0] using fourierL1_mul_le ind0 (dtreeEvalQ lo)
      have hmul1 : fourierL1 (fun x => ind1 x * dtreeEvalQ hi x) ≤ fourierL1 (dtreeEvalQ hi) := by
        simpa [hl1] using fourierL1_mul_le ind1 (dtreeEvalQ hi)
      have hpow_lo : (2 : ℚ) ^ lo.depth ≤ (2 : ℚ) ^ max lo.depth hi.depth := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)
      have hpow_hi : (2 : ℚ) ^ hi.depth ≤ (2 : ℚ) ^ max lo.depth hi.depth := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _)
      have hlo := (hmul0.trans (dtree_fourierL1_le_two_pow_depth lo)).trans hpow_lo
      have hhi := (hmul1.trans (dtree_fourierL1_le_two_pow_depth hi)).trans hpow_hi
      calc fourierL1 (fun x => ind0 x * dtreeEvalQ lo x + ind1 x * dtreeEvalQ hi x)
          ≤ (2 : ℚ) ^ max lo.depth hi.depth + (2 : ℚ) ^ max lo.depth hi.depth :=
            (fourierL1_add_le _ _).trans (add_le_add hlo hhi)
        _ = (2 : ℚ) ^ (DTree.branch v lo hi).depth := by
            simp only [DTree.depth, add_comm 1, pow_succ', two_mul]
private theorem fourierCoeff_chi_singleton_mul {n : Nat} (v : Fin n)
    (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => chi {v} x * f x) S = fourierCoeff f (symmDiff S {v}) := by
  unfold fourierCoeff; congr 1; funext x; rw [← chi_mul_chi S {v} x]; ring
/-- Every decision tree `T` has zero Fourier coefficients above `T.depth`. -/
theorem dtree_fourierCoeff_eq_zero_of_depth_lt {n : Nat} :
    ∀ (T : DTree n) (S : Finset (Fin n)), T.depth < S.card → fourierCoeff (dtreeEvalQ T) S = 0
  | .leaf false, S, _ => by
      have h : dtreeEvalQ (DTree.leaf false : DTree n) = fun _ => 0 := rfl
      rw [h, fourierCoeff_const]; simp
  | .leaf true, S, hlt => by
      have h : dtreeEvalQ (DTree.leaf true : DTree n) = fun _ => 1 := rfl
      have hne : S ≠ ∅ := (Finset.card_pos.mp (by simpa [DTree.depth] using hlt)).ne_empty
      rw [h, fourierCoeff_const]; simp [hne]
  | .branch v lo hi, S, hlt => by
      have hsplit : dtreeEvalQ (DTree.branch v lo hi) = fun x =>
          ((1 : ℚ) / 2) * dtreeEvalQ lo x + ((1 : ℚ) / 2) * (chi {v} x * dtreeEvalQ lo x) +
          (((1 : ℚ) / 2) * dtreeEvalQ hi x + (-(1 : ℚ) / 2) * (chi {v} x * dtreeEvalQ hi x)) := by
        funext x
        change (if (if x v then hi.eval x else lo.eval x) then (1 : ℚ) else 0) = _
        unfold dtreeEvalQ chi boolSign; simp only [Finset.prod_singleton]
        by_cases hxv : x v = true <;> by_cases hlo : lo.eval x = true <;>
          by_cases hhi : hi.eval x = true <;> simp [hxv, hlo, hhi] <;> norm_num
      rw [hsplit, fourierCoeff_add, fourierCoeff_add, fourierCoeff_add,
        fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_smul,
        fourierCoeff_chi_singleton_mul, fourierCoeff_chi_singleton_mul]
      have hcard_sd : S.card - 1 ≤ (symmDiff S {v}).card := by
        by_cases hv : v ∈ S
        · have heq : symmDiff S {v} = S.erase v := by
            ext u; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
            exact ⟨by rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩); exact ⟨h2, h1⟩; exact absurd hv h2,
              fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩⟩
          rw [heq, Finset.card_erase_of_mem hv]
        · have heq : symmDiff S {v} = insert v S := by
            ext u; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro (⟨hu, _⟩ | ⟨rfl, _⟩); exact Or.inr hu; exact Or.inl rfl
            · rintro (rfl | hu); exact Or.inr ⟨rfl, hv⟩; exact Or.inl ⟨hu, fun h => hv (h ▸ hu)⟩
          rw [heq, Finset.card_insert_of_notMem hv]; omega
      simp only [DTree.depth] at hlt
      rw [dtree_fourierCoeff_eq_zero_of_depth_lt lo S (by omega),
        dtree_fourierCoeff_eq_zero_of_depth_lt lo (symmDiff S {v}) (by omega),
        dtree_fourierCoeff_eq_zero_of_depth_lt hi S (by omega),
        dtree_fourierCoeff_eq_zero_of_depth_lt hi (symmDiff S {v}) (by omega)]
      ring
/-- Restricted rational function `f|_ρ(y) = f(completeAssign ρ y)`. -/
def restrictQ {n : Nat} (f : (Fin n → Bool) → ℚ) (ρ : Restriction n) (y : Fin n → Bool) : ℚ :=
  f (completeAssign ρ y)
private theorem single_coord_unweighted (p : ℝ) (c : Bool) :
    ∑ ob : Option Bool × Bool,
        (if ob.1.getD ob.2 = c then coordPMF p ob.1 * (2 : ℝ)⁻¹ else 0) = (2 : ℝ)⁻¹ := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]; cases c <;> simp [coordPMF] <;> ring
private theorem single_coord_signed (p : ℝ) (c : Bool) :
    ∑ ob : Option Bool × Bool,
        (if ob.1.getD ob.2 = c then coordPMF p ob.1 * (2 : ℝ)⁻¹ * (boolSign ob.2 : ℝ) else 0) =
      p * (2 : ℝ)⁻¹ * (boolSign c : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]; cases c <;> simp [coordPMF, boolSign]
private theorem fourierCoeff_cast_real {n : Nat} (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    (fourierCoeff f S : ℝ) =
      (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (f x : ℝ) * (chi S x : ℝ) := by
  unfold fourierCoeff expect unifDist
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [← Finset.mul_sum, hcard]; push_cast; rw [inv_pow]
/-- **Exact First-Moment Restriction-Fourier Identity:**
`𝔼_{ρ ~ R_p}[f̂|_ρ(S)] = p ^ |S| * f̂(S)` for every `p : ℝ`, `f : (Fin n → Bool) → ℚ`, and
`S : Finset (Fin n)`. -/
theorem expect_restrictPMF_fourierCoeff {n : Nat} (p : ℝ) (f : (Fin n → Bool) → ℚ)
    (S : Finset (Fin n)) :
    ∑ ρ : Restriction n, restrictPMF p ρ * (fourierCoeff (restrictQ f ρ) S : ℝ) =
      p ^ S.card * (fourierCoeff f S : ℝ) := by
  simp_rw [fourierCoeff_cast_real, restrictQ]
  have hgroup :
      ∑ ρ : Restriction n, restrictPMF p ρ *
          ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, (f (completeAssign ρ y) : ℝ) * (chi S y : ℝ)) =
        ∑ x : Fin n → Bool, (f x : ℝ) *
          ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
            if completeAssign ρ y = x then
              restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n * (chi S y : ℝ) else 0 := by
    have h1 : ∀ ρ : Restriction n,
        restrictPMF p ρ *
            ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, (f (completeAssign ρ y) : ℝ) * (chi S y : ℝ)) =
          ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
            if completeAssign ρ y = x then
              (f x : ℝ) * (restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n * (chi S y : ℝ)) else 0 := fun ρ => by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (completeAssign ρ y)]
      · simp; ring
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    trans (∑ ρ : Restriction n, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      if completeAssign ρ y = x then
        (f x : ℝ) * (restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n * (chi S y : ℝ)) else 0)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [hgroup]
  have hfiber : ∀ x : Fin n → Bool,
      ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
          (if completeAssign ρ y = x then
            restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n * (chi S y : ℝ) else 0) =
        p ^ S.card * (2 : ℝ)⁻¹ ^ n * (chi S x : ℝ) := by
    intro x
    let e : (Restriction n × (Fin n → Bool)) ≃ (Fin n → Option Bool × Bool) :=
      { toFun := fun q j => (q.1 j, q.2 j)
        invFun := fun z => (fun j => (z j).1, fun j => (z j).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hprod_form :
        ∑ ρ : Restriction n, ∑ y : Fin n → Bool,
            (if completeAssign ρ y = x then
              restrictPMF p ρ * (2 : ℝ)⁻¹ ^ n * (chi S y : ℝ) else 0) =
          ∑ z : Fin n → Option Bool × Bool, ∏ j : Fin n,
            if (z j).1.getD (z j).2 = x j then
              coordPMF p (z j).1 * (2 : ℝ)⁻¹ * (if j ∈ S then (boolSign (z j).2 : ℝ) else 1)
            else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨ρ, y⟩ => ?_
      have hcond : completeAssign ρ y = x ↔ ∀ j : Fin n, (ρ j).getD (y j) = x j :=
        ⟨fun h j => congrFun h j, fun h => funext h⟩
      by_cases hc : completeAssign ρ y = x
      · rw [ite_eq_left hc]
        have hall := hcond.mp hc
        have h1 : ∏ j : Fin n,
            (if (e (ρ, y) j).1.getD (e (ρ, y) j).2 = x j then
              coordPMF p (e (ρ, y) j).1 * (2 : ℝ)⁻¹ *
                (if j ∈ S then (boolSign (e (ρ, y) j).2 : ℝ) else 1) else 0) =
            ∏ j : Fin n, (coordPMF p (ρ j) * (2 : ℝ)⁻¹ *
              (if j ∈ S then (boolSign (y j) : ℝ) else 1)) :=
          Finset.prod_congr rfl fun j _ => by simp only [e, Equiv.coe_fn_mk, ite_eq_left (hall j)]
        rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hchi : ∏ j : Fin n, (if j ∈ S then (boolSign (y j) : ℝ) else 1) = (chi S y : ℝ) := by
          rw [← Finset.prod_filter, show Finset.univ.filter (fun j : Fin n => j ∈ S) = S by ext j; simp]
          unfold chi; push_cast; rfl
        rw [hchi]; simp [restrictPMF]
      · rw [ite_eq_right hc]
        have hnot : ¬ ∀ j : Fin n, (ρ j).getD (y j) = x j := fun h => hc (hcond.mpr h)
        push Not at hnot; obtain ⟨j, hj⟩ := hnot
        symm; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e, hj])
    rw [hprod_form, ← Fintype.prod_sum (fun j (ob : Option Bool × Bool) =>
      if ob.1.getD ob.2 = x j then
        coordPMF p ob.1 * (2 : ℝ)⁻¹ * (if j ∈ S then (boolSign ob.2 : ℝ) else 1) else 0)]
    have hcoord : ∀ j : Fin n,
        ∑ ob : Option Bool × Bool,
            (if ob.1.getD ob.2 = x j then
              coordPMF p ob.1 * (2 : ℝ)⁻¹ * (if j ∈ S then (boolSign ob.2 : ℝ) else 1) else 0) =
          (if j ∈ S then p else 1) * (2 : ℝ)⁻¹ * (if j ∈ S then (boolSign (x j) : ℝ) else 1) := by
      intro j
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]; exact single_coord_signed p (x j)
      · simp only [hj, ↓reduceIte, mul_one, one_mul]; exact single_coord_unweighted p (x j)
    simp_rw [hcoord, Finset.prod_mul_distrib]
    have hpS : ∏ j : Fin n, (if j ∈ S then p else (1 : ℝ)) = p ^ S.card := by
      rw [← Finset.prod_filter, show Finset.univ.filter (fun j : Fin n => j ∈ S) = S by ext j; simp,
        Finset.prod_const]
    have hchi : ∏ j : Fin n, (if j ∈ S then (boolSign (x j) : ℝ) else 1) = (chi S x : ℝ) := by
      rw [← Finset.prod_filter, show Finset.univ.filter (fun j : Fin n => j ∈ S) = S by ext j; simp]
      unfold chi; push_cast; rfl
    rw [hpS, hchi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hfiber]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring
/-- Binomial product PMF on free-variable subsets `J : Finset (Fin n)`. -/
def maskPMF {n : Nat} (p : ℝ) (J : Finset (Fin n)) : ℝ := ∏ i : Fin n, if i ∈ J then p else 1 - p
/-- Restriction leaving `J` free (`none`) and fixing every `i ∉ J` to `some (z i)`. -/
def mkRestrFromMask {n : Nat} (J : Finset (Fin n)) (z : Fin n → Bool) : Restriction n :=
  fun i => if i ∈ J then none else some (z i)
private def finsetBoolEquiv (n : Nat) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun J i := decide (i ∈ J)
  invFun b := Finset.univ.filter (fun i => b i = true)
  left_inv J := by ext i; simp
  right_inv b := by funext i; cases hb : b i <;> simp [hb]
/-- Decomposition of `R_p` expectation into a free-mask draw `J ~ maskPMF p` followed by an
independent uniform fill `z : Fin n → Bool`. -/
theorem expect_restrictPMF_eq_mask_avg {n : Nat} (p : ℝ) (g : Restriction n → ℝ) :
    ∑ ρ : Restriction n, restrictPMF p ρ * g ρ =
      ∑ J : Finset (Fin n), maskPMF p J *
        ((2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, g (mkRestrFromMask J z)) := by
  have hgroup :
      ∑ J : Finset (Fin n), maskPMF p J *
          ((2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, g (mkRestrFromMask J z)) =
        ∑ ρ : Restriction n, g ρ *
          ∑ J : Finset (Fin n), ∑ z : Fin n → Bool,
            if mkRestrFromMask J z = ρ then maskPMF p J * (2 : ℝ)⁻¹ ^ n else 0 := by
    have h1 : ∀ J : Finset (Fin n),
        maskPMF p J * ((2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, g (mkRestrFromMask J z)) =
          ∑ z : Fin n → Bool, ∑ ρ : Restriction n,
            if mkRestrFromMask J z = ρ then g ρ * (maskPMF p J * (2 : ℝ)⁻¹ ^ n) else 0 := fun J => by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (mkRestrFromMask J z)]
      · simp; ring
      · intro ρ _ hρ; simp [Ne.symm hρ]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    trans (∑ J : Finset (Fin n), ∑ ρ : Restriction n, ∑ z : Fin n → Bool,
      if mkRestrFromMask J z = ρ then g ρ * (maskPMF p J * (2 : ℝ)⁻¹ ^ n) else 0)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  rw [hgroup]
  have hfiber : ∀ ρ : Restriction n,
      ∑ J : Finset (Fin n), ∑ z : Fin n → Bool,
          (if mkRestrFromMask J z = ρ then maskPMF p J * (2 : ℝ)⁻¹ ^ n else 0) =
        restrictPMF p ρ := by
    intro ρ
    let eJ := finsetBoolEquiv n
    let e : (Finset (Fin n) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
      { toFun := fun q i => (eJ q.1 i, q.2 i)
        invFun := fun w => (eJ.symm (fun i => (w i).1), fun i => (w i).2)
        left_inv := fun ⟨J, z⟩ => by ext1; simp; rfl
        right_inv := fun w => by
          funext i; ext
          · change eJ (eJ.symm (fun j => (w j).1)) i = (w i).1; rw [eJ.apply_symm_apply]
          · rfl }
    have hprod_form :
        ∑ J : Finset (Fin n), ∑ z : Fin n → Bool,
            (if mkRestrFromMask J z = ρ then maskPMF p J * (2 : ℝ)⁻¹ ^ n else 0) =
          ∑ w : Fin n → Bool × Bool, ∏ i : Fin n,
            if (if (w i).1 then none else some (w i).2) = ρ i then
              (if (w i).1 then p else 1 - p) * (2 : ℝ)⁻¹ else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨J, z⟩ => ?_
      have hcond : mkRestrFromMask J z = ρ ↔
          ∀ i : Fin n, (if (e (J, z) i).1 then none else some (e (J, z) i).2) = ρ i := by
        constructor
        · intro h i; have hi := congrFun h i; unfold mkRestrFromMask at hi
          simp only [e, eJ, finsetBoolEquiv, Equiv.coe_fn_mk]
          by_cases hmem : i ∈ J <;> simpa [hmem] using hi
        · intro h; funext i; have hi := h i; unfold mkRestrFromMask
          simp only [e, eJ, finsetBoolEquiv, Equiv.coe_fn_mk] at hi
          by_cases hmem : i ∈ J <;> simpa [hmem] using hi
      by_cases hc : mkRestrFromMask J z = ρ
      · rw [ite_eq_left hc]
        have hall := hcond.mp hc
        have h1 : ∏ i : Fin n,
            (if (if (e (J, z) i).1 then none else some (e (J, z) i).2) = ρ i then
              (if (e (J, z) i).1 then p else 1 - p) * (2 : ℝ)⁻¹ else 0) =
            ∏ i : Fin n, ((if i ∈ J then p else 1 - p) * (2 : ℝ)⁻¹) :=
          Finset.prod_congr rfl fun i _ => by
            rw [ite_eq_left (hall i)]; simp [e, eJ, finsetBoolEquiv]
        rw [h1, Finset.prod_mul_distrib]; simp [maskPMF]
      · rw [ite_eq_right hc]
        have hnot : ¬ ∀ i : Fin n, (if (e (J, z) i).1 then none else some (e (J, z) i).2) = ρ i :=
          fun h => hc (hcond.mpr h)
        push Not at hnot; obtain ⟨i, hi⟩ := hnot
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hprod_form, ← Fintype.prod_sum (fun i (wb : Bool × Bool) =>
      if (if wb.1 then none else some wb.2) = ρ i then
        (if wb.1 then p else 1 - p) * (2 : ℝ)⁻¹ else 0)]
    unfold restrictPMF
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    cases ρ i with
    | none => simp [coordPMF]; ring
    | some b => cases b <;> simp [coordPMF] <;> ring
  simp_rw [hfiber]
  exact Finset.sum_congr rfl fun ρ _ => mul_comm _ _
/-- Exact Fourier coefficient of a restricted function `restrictQ f (mkRestrFromMask J z)`. -/
theorem fourierCoeff_restrictQ_mkRestr {n : Nat} (f : (Fin n → Bool) → ℚ)
    (J : Finset (Fin n)) (z : Fin n → Bool) (U : Finset (Fin n)) :
    fourierCoeff (restrictQ f (mkRestrFromMask J z)) U =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ∩ J = U),
        fourierCoeff f T * chi (T \ J) z := by
  have hcomp : ∀ y : Fin n → Bool,
      restrictQ f (mkRestrFromMask J z) y =
        ∑ T : Finset (Fin n), (fourierCoeff f T * chi (T \ J) z) * chi (T ∩ J) y := by
    intro y; unfold restrictQ
    rw [fourier_inversion f (completeAssign (mkRestrFromMask J z) y)]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTsplit : T = (T ∩ J) ∪ (T \ J) := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (T ∩ J) (T \ J) :=
      Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hchi1 : chi (T ∩ J) (completeAssign (mkRestrFromMask J z) y) = chi (T ∩ J) y := by
      unfold chi; exact Finset.prod_congr rfl fun i hi => by
        simp [completeAssign, mkRestrFromMask, (Finset.mem_inter.mp hi).2]
    have hchi2 : chi (T \ J) (completeAssign (mkRestrFromMask J z) y) = chi (T \ J) z := by
      unfold chi; exact Finset.prod_congr rfl fun i hi => by
        simp [completeAssign, mkRestrFromMask, (Finset.mem_sdiff.mp hi).2]
    have hchiT : chi T (completeAssign (mkRestrFromMask J z) y) = chi (T ∩ J) y * chi (T \ J) z := by
      conv_lhs => rw [hTsplit]
      rw [chi_union_disjoint hdisj, hchi1, hchi2]
    rw [hchiT]; ring
  change ∑ y : Fin n → Bool, (unifDist (Fin n → Bool)).p y *
      (restrictQ f (mkRestrFromMask J z) y * chi U y) = _
  simp_rw [hcomp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ T : Finset (Fin n),
      (∑ y : Fin n → Bool, (unifDist (Fin n → Bool)).p y *
          (fourierCoeff f T * chi (T \ J) z * chi (T ∩ J) y * chi U y)) =
        if T ∩ J = U then fourierCoeff f T * chi (T \ J) z else 0 := fun T => by
    have hlin :
        (∑ y : Fin n → Bool, (unifDist (Fin n → Bool)).p y *
            (fourierCoeff f T * chi (T \ J) z * chi (T ∩ J) y * chi U y)) =
          (fourierCoeff f T * chi (T \ J) z) *
            expect (unifDist (Fin n → Bool)) (fun y => chi (T ∩ J) y * chi U y) := by
      unfold expect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hlin, expect_unif_chi_mul]; split_ifs <;> ring
  simp_rw [hterm]; rw [Finset.sum_filter]
/-- **Exact Second-Moment Restriction-Parseval Identity:**
`𝔼_{ρ ~ R_p}[∑_{|U| > t} f̂|_ρ(U)²] = ∑_T f̂(T)² * Pr_{J ~ maskPMF p}[|T ∩ J| > t]`. -/
theorem expect_restrictPMF_high_fourier_sq {n : Nat} (p : ℝ) (f : (Fin n → Bool) → ℚ) (t : Nat) :
    ∑ ρ : Restriction n, restrictPMF p ρ *
        (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => t < U.card),
          (fourierCoeff (restrictQ f ρ) U : ℝ) ^ 2) =
      ∑ T : Finset (Fin n), (fourierCoeff f T : ℝ) ^ 2 *
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => t < (T ∩ J).card), maskPMF p J := by
  rw [expect_restrictPMF_eq_mask_avg]
  have hfixedJ : ∀ J : Finset (Fin n),
      (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool,
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => t < U.card),
            (fourierCoeff (restrictQ f (mkRestrFromMask J z)) U : ℝ) ^ 2 =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => t < (T ∩ J).card),
          (fourierCoeff f T : ℝ) ^ 2 := by
    intro J
    have hsingleQ : ∀ U : Finset (Fin n),
        expect (unifDist (Fin n → Bool))
          (fun z => fourierCoeff (restrictQ f (mkRestrFromMask J z)) U ^ 2) =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ∩ J = U),
            fourierCoeff f T ^ 2 := by
      intro U
      let S_U := Finset.univ.filter (fun T : Finset (Fin n) => T ∩ J = U)
      have hexp : ∀ z : Fin n → Bool,
          fourierCoeff (restrictQ f (mkRestrFromMask J z)) U ^ 2 =
            ∑ T₁ ∈ S_U, ∑ T₂ ∈ S_U,
              (fourierCoeff f T₁ * fourierCoeff f T₂) * (chi (T₁ \ J) z * chi (T₂ \ J) z) := fun z => by
        rw [fourierCoeff_restrictQ_mkRestr, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T₂ _ => by ring
      unfold expect; simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
      rw [Finset.sum_comm]
      have hT1U : T₁ ∩ J = U := (Finset.mem_filter.mp hT₁).2
      have hterm : ∀ T₂ ∈ S_U,
          (∑ z : Fin n → Bool, (unifDist (Fin n → Bool)).p z *
              (fourierCoeff f T₁ * fourierCoeff f T₂ * (chi (T₁ \ J) z * chi (T₂ \ J) z))) =
            if T₂ = T₁ then fourierCoeff f T₁ ^ 2 else 0 := by
        intro T₂ hT₂
        have hT2U : T₂ ∩ J = U := (Finset.mem_filter.mp hT₂).2
        have hlin :
            (∑ z : Fin n → Bool, (unifDist (Fin n → Bool)).p z *
                (fourierCoeff f T₁ * fourierCoeff f T₂ * (chi (T₁ \ J) z * chi (T₂ \ J) z))) =
              (fourierCoeff f T₁ * fourierCoeff f T₂) *
                expect (unifDist (Fin n → Bool)) (fun z => chi (T₁ \ J) z * chi (T₂ \ J) z) := by
          unfold expect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        rw [hlin, expect_unif_chi_mul]
        have hiff : T₁ \ J = T₂ \ J ↔ T₂ = T₁ := by
          constructor
          · intro hsd; ext i; by_cases hi : i ∈ J
            · have h1 : i ∈ T₁ ↔ i ∈ U := by rw [← hT1U]; simp [hi]
              have h2 : i ∈ T₂ ↔ i ∈ U := by rw [← hT2U]; simp [hi]
              exact h2.trans h1.symm
            · have h1 : i ∈ T₁ ↔ i ∈ T₁ \ J := by simp [hi]
              have h2 : i ∈ T₂ ↔ i ∈ T₂ \ J := by simp [hi]
              rw [h2, ← hsd, ← h1]
          · rintro rfl; rfl
        by_cases h : T₂ = T₁
        · subst h; simp [sq]
        · simp [h, show T₁ \ J ≠ T₂ \ J from fun heq => h (hiff.mp heq)]
      have hT₁' : T₁ ∈ S_U := hT₁
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S_U T₁]; simp [hT₁']
    have hsumQ :
        expect (unifDist (Fin n → Bool))
          (fun z => ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => t < U.card),
            fourierCoeff (restrictQ f (mkRestrFromMask J z)) U ^ 2) =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => t < (T ∩ J).card),
            fourierCoeff f T ^ 2 := by
      have hcomm :
          expect (unifDist (Fin n → Bool))
            (fun z => ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => t < U.card),
              fourierCoeff (restrictQ f (mkRestrFromMask J z)) U ^ 2) =
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => t < U.card),
            expect (unifDist (Fin n → Bool))
              (fun z => fourierCoeff (restrictQ f (mkRestrFromMask J z)) U ^ 2) := by
        unfold expect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hcomm]; simp_rw [hsingleQ]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin n) => T ∩ J)
        (t := Finset.univ.filter (fun U : Finset (Fin n) => t < U.card))
        (s := Finset.univ.filter (fun T : Finset (Fin n) => t < (T ∩ J).card))]
      · refine Finset.sum_congr rfl fun U hU => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext T; have hUt : t < U.card := (Finset.mem_filter.mp hU).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ hUt, h⟩, fun h => h.2⟩
      · intro T hT; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩
    have hcast := congrArg (Rat.cast (K := ℝ)) hsumQ
    unfold expect unifDist at hcast
    have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [← Finset.mul_sum, hcard] at hcast
    push_cast at hcast
    rwa [← inv_pow] at hcast
  simp_rw [hfixedJ, Finset.mul_sum]
  trans (∑ J : Finset (Fin n), ∑ T : Finset (Fin n),
    if t < (T ∩ J).card then maskPMF p J * (fourierCoeff f T : ℝ) ^ 2 else 0)
  · exact Finset.sum_congr rfl fun J _ => Finset.sum_filter _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
private theorem maskPMF_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (J : Finset (Fin n)) : 0 ≤ maskPMF p J :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
private theorem maskPMF_sum_eq_one {n : Nat} (p : ℝ) :
    ∑ J : Finset (Fin n), maskPMF p J = 1 := by
  have h1 : ∑ J : Finset (Fin n), maskPMF p J =
      ∑ b : Fin n → Bool, ∏ i : Fin n, (if b i then p else 1 - p) :=
    Fintype.sum_equiv (finsetBoolEquiv n) _ _ fun J => by
      unfold maskPMF; exact Finset.prod_congr rfl fun i _ => by simp [finsetBoolEquiv]
  rw [h1, ← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)]
  exact Finset.prod_eq_one fun _ _ => by simp
private theorem maskPMF_centered_moments {n : Nat} (p : ℝ) (i j : Fin n) :
    ∑ J : Finset (Fin n), maskPMF p J *
        (((if i ∈ J then (1 : ℝ) else 0) - p) * ((if j ∈ J then (1 : ℝ) else 0) - p)) =
      if i = j then p * (1 - p) else 0 := by
  let eJ := finsetBoolEquiv n
  let g (k : Fin n) (b : Bool) : ℝ :=
    (if b then p else 1 - p) *
      (if k = i then (if b then 1 else 0) - p else 1) *
      (if k = j then (if b then 1 else 0) - p else 1)
  have h1 :
      ∑ J : Finset (Fin n), maskPMF p J *
          (((if i ∈ J then (1 : ℝ) else 0) - p) * ((if j ∈ J then (1 : ℝ) else 0) - p)) =
        ∑ b : Fin n → Bool, ∏ k : Fin n, g k (b k) := by
    refine Fintype.sum_equiv eJ _ _ fun J => ?_
    unfold maskPMF g; simp_rw [Finset.prod_mul_distrib]
    have hp1 : ∏ k : Fin n, (if k = i then (if eJ J k then (1 : ℝ) else 0) - p else 1) =
        (if i ∈ J then (1 : ℝ) else 0) - p := by
      rw [Finset.prod_eq_single i]
      · simp [eJ, finsetBoolEquiv]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hp2 : ∏ k : Fin n, (if k = j then (if eJ J k then (1 : ℝ) else 0) - p else 1) =
        (if j ∈ J then (1 : ℝ) else 0) - p := by
      rw [Finset.prod_eq_single j]
      · simp [eJ, finsetBoolEquiv]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hp0 : ∏ k : Fin n, (if eJ J k then p else 1 - p) =
        ∏ k : Fin n, (if k ∈ J then p else 1 - p) :=
      Finset.prod_congr rfl fun k _ => by simp [eJ, finsetBoolEquiv]
    rw [hp0, hp1, hp2]; ring
  rw [h1, ← Fintype.prod_sum g]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.prod_eq_single i]
    · simp [g]; ring
    · intro k _ hk; simp [g, hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [ite_eq_right hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hij]; ring)
/-- **Binomial Chebyshev Lower Bound under `maskPMF p`:**
If `0 < p ≤ 1`, `4 ≤ r`, and `2 * r ≤ p * |T|`, then `Pr_{J ~ maskPMF p}[|T ∩ J| > r] ≥ 1/2`. -/
theorem maskPMF_card_inter_gt_ge_half {n r : Nat} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hr : 4 ≤ r) (T : Finset (Fin n)) (hmean : 2 * (r : ℝ) ≤ p * (T.card : ℝ)) :
    (1 : ℝ) / 2 ≤
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => r < (T ∩ J).card), maskPMF p J := by
  let μ : ℝ := p * (T.card : ℝ)
  have hμ_ge : 8 ≤ μ := by
    have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp [μ]; linarith
  have hvar :
      ∑ J : Finset (Fin n), maskPMF p J * (((T ∩ J).card : ℝ) - μ) ^ 2 =
        p * (1 - p) * (T.card : ℝ) := by
    have hdiff : ∀ J : Finset (Fin n),
        ((T ∩ J).card : ℝ) - μ = ∑ i ∈ T, ((if i ∈ J then (1 : ℝ) else 0) - p) := fun J => by
      have hc : ((T ∩ J).card : ℝ) = ∑ i ∈ T, (if i ∈ J then (1 : ℝ) else 0) := by
        rw [show T ∩ J = T.filter (fun i => i ∈ J) by ext i; simp, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; dsimp [μ]; ring
    have hexp : ∀ J : Finset (Fin n),
        (((T ∩ J).card : ℝ) - μ) ^ 2 =
          ∑ i ∈ T, ∑ j ∈ T,
            (((if i ∈ J then (1 : ℝ) else 0) - p) * ((if j ∈ J then (1 : ℝ) else 0) - p)) := fun J => by
      rw [hdiff J, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
    trans (∑ i ∈ T, ∑ j ∈ T, ∑ J : Finset (Fin n), maskPMF p J *
        (((if i ∈ J then (1 : ℝ) else 0) - p) * ((if j ∈ J then (1 : ℝ) else 0) - p)))
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · simp_rw [maskPMF_centered_moments]
      have hinner : ∀ i ∈ T, (∑ j ∈ T, if i = j then p * (1 - p) else 0) = p * (1 - p) :=
        fun i hi => by rw [Finset.sum_ite_eq T i]; simp [hi]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
  have hvar_le : ∑ J : Finset (Fin n), maskPMF p J * (((T ∩ J).card : ℝ) - μ) ^ 2 ≤ μ := by
    rw [hvar]; have : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _; dsimp [μ]; nlinarith
  let Bad := Finset.univ.filter (fun J : Finset (Fin n) => (T ∩ J).card ≤ r)
  have hbad_nn : 0 ≤ ∑ J ∈ Bad, maskPMF p J :=
    Finset.sum_nonneg fun J _ => maskPMF_nonneg hp0.le hp1 J
  have hbad_le : (μ ^ 2 / 4) * ∑ J ∈ Bad, maskPMF p J ≤ μ := by
    calc (μ ^ 2 / 4) * ∑ J ∈ Bad, maskPMF p J
        = ∑ J ∈ Bad, maskPMF p J * (μ ^ 2 / 4) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ J ∈ Bad, maskPMF p J * (((T ∩ J).card : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun J hJ => ?_
          have hle : ((T ∩ J).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hJ).2
          have hgap : μ / 2 ≤ μ - ((T ∩ J).card : ℝ) := by dsimp [μ] at hmean ⊢; linarith
          exact mul_le_mul_of_nonneg_left (by nlinarith) (maskPMF_nonneg hp0.le hp1 J)
      _ ≤ ∑ J : Finset (Fin n), maskPMF p J * (((T ∩ J).card : ℝ) - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun J =>
            mul_nonneg (maskPMF_nonneg hp0.le hp1 J) (sq_nonneg _)
      _ ≤ μ := hvar_le
  have hbad_half : ∑ J ∈ Bad, maskPMF p J ≤ (1 : ℝ) / 2 := by
    have h2mu : 2 * μ ≤ μ ^ 2 / 4 := by nlinarith
    have h1 : 2 * μ * ∑ J ∈ Bad, maskPMF p J ≤ μ :=
      (mul_le_mul_of_nonneg_right h2mu hbad_nn).trans hbad_le
    nlinarith
  have hpart :
      (∑ J ∈ Bad, maskPMF p J) +
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => r < (T ∩ J).card), maskPMF p J) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun J : Finset (Fin n) => (T ∩ J).card ≤ r) (maskPMF p)
    rw [maskPMF_sum_eq_one] at h
    have hnot : Finset.univ.filter (fun J : Finset (Fin n) => ¬ (T ∩ J).card ≤ r) =
        Finset.univ.filter (fun J : Finset (Fin n) => r < (T ∩ J).card) := by
      ext J; simp [Nat.not_le]
    rwa [hnot] at h
  linarith
/-- Degree-`k` Fourier truncation `f^{≤k}(x) = ∑_{|S| ≤ k} f̂(S) χ_S(x)`. -/
def fourierTrunc {n : Nat} (f : (Fin n → Bool) → ℚ) (k : Nat) (x : Fin n → Bool) : ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k), fourierCoeff f S * chi S x
/-- Exact Fourier coefficients of `fourierTrunc f k`. -/
theorem fourierCoeff_fourierTrunc {n : Nat} (f : (Fin n → Bool) → ℚ) (k : Nat)
    (S : Finset (Fin n)) :
    fourierCoeff (fourierTrunc f k) S = if S.card ≤ k then fourierCoeff f S else 0 := by
  have hrew : fourierTrunc f k =
      fun x => ∑ T : Finset (Fin n), (if T.card ≤ k then fourierCoeff f T else 0) * chi T x := by
    funext x; unfold fourierTrunc; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
  rw [hrew, fourierCoeff_sum_chi]
/-- Exact `L₂` tail formula for `f - fourierTrunc f k` via Parseval. -/
theorem expect_sq_sub_fourierTrunc {n : Nat} (f : (Fin n → Bool) → ℚ) (k : Nat) :
    expect (unifDist (Fin n → Bool)) (fun x => (f x - fourierTrunc f k x) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k < S.card), fourierCoeff f S ^ 2 := by
  rw [parseval_eq]
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff (fun x => f x - fourierTrunc f k x) S ^ 2 =
        if k < S.card then fourierCoeff f S ^ 2 else 0 := fun S => by
    rw [fourierCoeff_sub, fourierCoeff_fourierTrunc]
    by_cases h : S.card ≤ k
    · simp [h, show ¬ k < S.card by omega]
    · simp [h, show k < S.card by omega]
  simp_rw [hcoeff]; rw [Finset.sum_filter]
/-- Exact `fourierL1` formula for `fourierTrunc f k`. -/
theorem fourierL1_fourierTrunc {n : Nat} (f : (Fin n → Bool) → ℚ) (k : Nat) :
    fourierL1 (fourierTrunc f k) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k), |fourierCoeff f S| := by
  unfold fourierL1; simp_rw [fourierCoeff_fourierTrunc]; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
private theorem two_pow_eq_one_add_tail_sum {d D : Nat} (hd : d ≤ D) :
    (2 : ℝ) ^ d = 1 + ∑ t ∈ Finset.Icc 1 D, if t ≤ d then (2 : ℝ) ^ (t - 1) else 0 := by
  induction d with
  | zero =>
      have h0 : ∑ t ∈ Finset.Icc 1 D, (if t ≤ 0 then (2 : ℝ) ^ (t - 1) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [show ¬ t ≤ 0 by have := (Finset.mem_Icc.mp ht).1; omega]
      rw [h0]; norm_num
  | succ d ih =>
      have hih := ih (by omega)
      have hdiff :
          (∑ t ∈ Finset.Icc 1 D, if t ≤ d + 1 then (2 : ℝ) ^ (t - 1) else 0) -
          (∑ t ∈ Finset.Icc 1 D, if t ≤ d then (2 : ℝ) ^ (t - 1) else 0) = (2 : ℝ) ^ d := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (d + 1)]
        · simp
        · intro t _ hne
          by_cases htd : t ≤ d <;> simp [htd, show t ≤ d + 1 ↔ t ≤ d by omega]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hd⟩) hnot
      rw [pow_succ']; linarith
private theorem geom_half_sum_le_one (D : Nat) :
    ∑ t ∈ Finset.Icc 1 D, ((1 : ℝ) / 2) ^ t ≤ 1 := by
  have h1 : ∀ m : Nat, ∑ t ∈ Finset.Icc 1 m, ((1 : ℝ) / 2) ^ t = 1 - ((1 : ℝ) / 2) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]; ring
  rw [h1 D]; linarith [show (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ D by positivity]
/-- **DETT09 Lemma 4.5 (Zero-Black-Box Switching-Lemma Fourier `L₁` & `L₂` Tail Bound):**
For every DNF `F` with variable-width `F.hasVarWidth w` (`1 ≤ w`) and every `r ≥ 4`, setting
`k := 128 * w * r`, the degree-`k` Fourier truncation `g₁ := fourierTrunc (dnfEvalQ F) k` satisfies
`fourierL1 g₁ ≤ 2 * (64 * w) ^ k` and `𝔼_U[(dnfEvalQ F - g₁)²] ≤ 2 / 4 ^ r`. -/
theorem dett09_lemma4_5_dnf_fourier_truncation {n w r : Nat} (F : DNF n)
    (hw : F.hasVarWidth w) (hw1 : 1 ≤ w) (hr : 4 ≤ r) :
    let k := 128 * w * r
    let g₁ := fourierTrunc (dnfEvalQ F) k
    fourierL1 g₁ ≤ 2 * (64 * (w : ℚ)) ^ k ∧
    expect (unifDist (Fin n → Bool)) (fun x => (dnfEvalQ F x - g₁ x) ^ 2) ≤
      (2 : ℚ) / (4 : ℚ) ^ r := by
  intro k g₁
  let F' : DNF n := dnfNormalize F
  have hF'_eval : dnfEvalQ F' = dnfEvalQ F := funext fun x => by
    unfold dnfEvalQ; rw [dnfNormalize_eval]
  have hF'_w : F'.hasWidth w := dnfNormalize_hasWidth hw
  let p : ℝ := 1 / (64 * (w : ℝ))
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp [p]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hp_le_one : p ≤ 1 := by linarith
  have h16wp : 16 * (w : ℝ) * p = 1 / 4 := by
    dsimp [p]; rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
  have hsw : ∀ t : Nat,
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ (cdt F' ρ).depth),
        restrictPMF p ρ ≤ ((1 : ℝ) / 4) ^ t := fun t => by
    have h := hastad_switching_lemma_rp (t := t) F' hF'_w hp_pos.le hp_le_half
    rwa [h16wp] at h
  have hL1_real : ((fourierL1 g₁ : ℚ) : ℝ) ≤ ((2 * (64 * (w : ℚ)) ^ k : ℚ) : ℝ) := by
    have hpk_mul : p ^ k * ((fourierL1 g₁ : ℚ) : ℝ) ≤ 2 := by
      rw [fourierL1_fourierTrunc]; push_cast; rw [Finset.mul_sum]
      calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
              p ^ k * |(fourierCoeff (dnfEvalQ F) S : ℝ)|
          ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
              p ^ S.card * |(fourierCoeff (dnfEvalQ F) S : ℝ)| :=
            Finset.sum_le_sum fun S hS =>
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hp_pos.le hp_le_one (Finset.mem_filter.mp hS).2) (abs_nonneg _)
        _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
              |∑ ρ : Restriction n, restrictPMF p ρ * (fourierCoeff (restrictQ (dnfEvalQ F) ρ) S : ℝ)| :=
            Finset.sum_congr rfl fun S _ => by
              rw [expect_restrictPMF_fourierCoeff p (dnfEvalQ F) S, abs_mul,
                abs_of_nonneg (pow_nonneg hp_pos.le _)]
        _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
              ∑ ρ : Restriction n, restrictPMF p ρ * |(fourierCoeff (restrictQ (dnfEvalQ F) ρ) S : ℝ)| :=
            Finset.sum_le_sum fun S _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun ρ _ => by
                rw [abs_mul, abs_of_nonneg (restrictPMF_nonneg hp_pos.le hp_le_one ρ)]))
        _ = ∑ ρ : Restriction n, restrictPMF p ρ *
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
                |(fourierCoeff (restrictQ (dnfEvalQ F) ρ) S : ℝ)| := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ ρ : Restriction n, restrictPMF p ρ * (2 : ℝ) ^ (cdt F' ρ).depth := by
            refine Finset.sum_le_sum fun ρ _ =>
              mul_le_mul_of_nonneg_left ?_ (restrictPMF_nonneg hp_pos.le hp_le_one ρ)
            have heq_cdt : restrictQ (dnfEvalQ F) ρ = dtreeEvalQ (cdt F' ρ) := by
              funext y; rw [← hF'_eval]; unfold restrictQ dnfEvalQ dtreeEvalQ; rw [cdt_eval F' ρ y]
            have hle_all :
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
                  |(fourierCoeff (restrictQ (dnfEvalQ F) ρ) S : ℝ)| ≤
                ((fourierL1 (dtreeEvalQ (cdt F' ρ)) : ℚ) : ℝ) := by
              rw [heq_cdt]; unfold fourierL1; push_cast
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
            have hdt : ((fourierL1 (dtreeEvalQ (cdt F' ρ)) : ℚ) : ℝ) ≤ (2 : ℝ) ^ (cdt F' ρ).depth := by
              exact_mod_cast dtree_fourierL1_le_two_pow_depth (cdt F' ρ)
            exact hle_all.trans hdt
        _ ≤ 2 := by
            let Dmax : Nat := Finset.univ.sup (fun ρ : Restriction n => (cdt F' ρ).depth)
            have hleD : ∀ ρ : Restriction n, (cdt F' ρ).depth ≤ Dmax := fun ρ =>
              Finset.le_sup (f := fun ρ : Restriction n => (cdt F' ρ).depth) (Finset.mem_univ ρ)
            have hexpD :
                ∑ ρ : Restriction n, restrictPMF p ρ * (2 : ℝ) ^ (cdt F' ρ).depth =
                  1 + ∑ t ∈ Finset.Icc 1 Dmax, (2 : ℝ) ^ (t - 1) *
                    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ (cdt F' ρ).depth),
                      restrictPMF p ρ := by
              have hrew : ∀ ρ : Restriction n,
                  restrictPMF p ρ * (2 : ℝ) ^ (cdt F' ρ).depth =
                    restrictPMF p ρ + ∑ t ∈ Finset.Icc 1 Dmax,
                      if t ≤ (cdt F' ρ).depth then restrictPMF p ρ * (2 : ℝ) ^ (t - 1) else 0 := fun ρ => by
                rw [two_pow_eq_one_add_tail_sum (hleD ρ), mul_add, mul_one, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
              simp_rw [hrew, Finset.sum_add_distrib, restrictPMF_sum_eq_one]
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
            rw [hexpD]
            have hsum_bd :
                ∑ t ∈ Finset.Icc 1 Dmax, (2 : ℝ) ^ (t - 1) *
                    ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => t ≤ (cdt F' ρ).depth),
                      restrictPMF p ρ ≤
                  ∑ t ∈ Finset.Icc 1 Dmax, ((1 : ℝ) / 2) ^ t := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
              have h1 := mul_le_mul_of_nonneg_left (hsw t) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (t - 1))
              have h2 : (2 : ℝ) ^ (t - 1) * ((1 : ℝ) / 4) ^ t = (1 / 2 : ℝ) * ((1 : ℝ) / 2) ^ t := by
                cases t with
                | zero => omega
                | succ m =>
                    simp only [Nat.add_sub_cancel, pow_succ]
                    rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num]; ring
              have h3 : (1 / 2 : ℝ) * ((1 : ℝ) / 2) ^ t ≤ ((1 : ℝ) / 2) ^ t := by
                have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ t := by positivity
                linarith
              exact h1.trans (h2.le.trans h3)
            linarith [geom_half_sum_le_one Dmax]
    push_cast
    have hinv : p ^ k * (64 * (w : ℝ)) ^ k = 1 := by
      dsimp [p]; rw [← mul_pow]; have hne : (64 * (w : ℝ)) ≠ 0 := by positivity
      field_simp [hne]; norm_num
    calc ((fourierL1 g₁ : ℚ) : ℝ)
        = (64 * (w : ℝ)) ^ k * (p ^ k * ((fourierL1 g₁ : ℚ) : ℝ)) := by
          rw [← mul_assoc, mul_comm ((64 * (w : ℝ)) ^ k), hinv, one_mul]
      _ ≤ (64 * (w : ℝ)) ^ k * 2 := mul_le_mul_of_nonneg_left hpk_mul (by positivity)
      _ = 2 * (64 * (w : ℝ)) ^ k := by ring
  have hL2_real :
      ((expect (unifDist (Fin n → Bool)) (fun x => (dnfEvalQ F x - g₁ x) ^ 2) : ℚ) : ℝ) ≤
        (((2 : ℚ) / (4 : ℚ) ^ r : ℚ) : ℝ) := by
    rw [expect_sq_sub_fourierTrunc]; push_cast
    have hmean : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => k < T.card),
        2 * (r : ℝ) ≤ p * (T.card : ℝ) := fun T hT => by
      have hTkR : (128 * (w : ℝ) * (r : ℝ)) ≤ (T.card : ℝ) := by
        have h1 : 128 * w * r ≤ T.card := Nat.le_of_lt (Finset.mem_filter.mp hT).2
        exact_mod_cast h1
      dsimp [p]; rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
    have hlow :
        ((1 : ℝ) / 2) *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => k < T.card),
            (fourierCoeff (dnfEvalQ F) T : ℝ) ^ 2 ≤
          ∑ T : Finset (Fin n), (fourierCoeff (dnfEvalQ F) T : ℝ) ^ 2 *
            ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => r < (T ∩ J).card), maskPMF p J := by
      rw [Finset.mul_sum]
      calc ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => k < T.card),
              (1 / 2 : ℝ) * (fourierCoeff (dnfEvalQ F) T : ℝ) ^ 2
          ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => k < T.card),
              (fourierCoeff (dnfEvalQ F) T : ℝ) ^ 2 *
                ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => r < (T ∩ J).card), maskPMF p J :=
            Finset.sum_le_sum fun T hT => by
              rw [mul_comm ((1 / 2 : ℝ))]
              exact mul_le_mul_of_nonneg_left
                (maskPMF_card_inter_gt_ge_half hp_pos hp_le_one hr T (hmean T hT)) (sq_nonneg _)
        _ ≤ ∑ T : Finset (Fin n), (fourierCoeff (dnfEvalQ F) T : ℝ) ^ 2 *
              ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => r < (T ∩ J).card), maskPMF p J :=
            Finset.sum_le_univ_sum_of_nonneg fun T =>
              mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun J _ => maskPMF_nonneg hp_pos.le hp_le_one J)
    have hhi :
        ∑ T : Finset (Fin n), (fourierCoeff (dnfEvalQ F) T : ℝ) ^ 2 *
            ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => r < (T ∩ J).card), maskPMF p J ≤
          ((1 : ℝ) / 4) ^ (r + 1) := by
      rw [← expect_restrictPMF_high_fourier_sq p (dnfEvalQ F) r]
      calc ∑ ρ : Restriction n, restrictPMF p ρ *
              ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => r < U.card),
                (fourierCoeff (restrictQ (dnfEvalQ F) ρ) U : ℝ) ^ 2
          ≤ ∑ ρ : Restriction n,
              if r + 1 ≤ (cdt F' ρ).depth then restrictPMF p ρ else 0 := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            have heq_cdt : restrictQ (dnfEvalQ F) ρ = dtreeEvalQ (cdt F' ρ) := by
              funext y; rw [← hF'_eval]; unfold restrictQ dnfEvalQ dtreeEvalQ; rw [cdt_eval F' ρ y]
            by_cases hdep : r + 1 ≤ (cdt F' ρ).depth
            · rw [ite_eq_left hdep]
              have hpars :
                  ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => r < U.card),
                    (fourierCoeff (restrictQ (dnfEvalQ F) ρ) U : ℝ) ^ 2 ≤ 1 := by
                have hq : ∑ U : Finset (Fin n), fourierCoeff (restrictQ (dnfEvalQ F) ρ) U ^ 2 ≤ 1 := by
                  rw [← parseval_eq]
                  exact (expect_le_expect_rat _ fun y => by
                    unfold restrictQ dnfEvalQ; split_ifs <;> norm_num).trans
                    (le_of_eq (expect_const_rat _ 1))
                have hqR : ∑ U : Finset (Fin n), (fourierCoeff (restrictQ (dnfEvalQ F) ρ) U : ℝ) ^ 2 ≤ 1 := by
                  exact_mod_cast hq
                exact (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hqR
              exact (mul_le_mul_of_nonneg_left hpars (restrictPMF_nonneg hp_pos.le hp_le_one ρ)).trans
                (le_of_eq (mul_one _))
            · rw [ite_eq_right hdep]
              have hzero :
                  ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => r < U.card),
                    (fourierCoeff (restrictQ (dnfEvalQ F) ρ) U : ℝ) ^ 2 = 0 :=
                Finset.sum_eq_zero fun U hU => by
                  rw [heq_cdt, dtree_fourierCoeff_eq_zero_of_depth_lt (cdt F' ρ) U
                    (by have := (Finset.mem_filter.mp hU).2; omega)]; simp
              rw [hzero, mul_zero]
        _ = ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => r + 1 ≤ (cdt F' ρ).depth),
              restrictPMF p ρ := (Finset.sum_filter _ _).symm
        _ ≤ ((1 : ℝ) / 4) ^ (r + 1) := hsw (r + 1)
    have h4pow : ((1 : ℝ) / 4) ^ (r + 1) = (1 / 4 : ℝ) * (1 / (4 : ℝ) ^ r) := by
      rw [pow_succ, one_div_pow]; ring
    have hpos4 : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ r := by positivity
    have hcomb := hlow.trans hhi
    rw [h4pow] at hcomb
    have h2 : (2 : ℝ) / (4 : ℝ) ^ r = 2 * (1 / (4 : ℝ) ^ r) := by ring
    linarith
  exact ⟨Rat.cast_le.mp hL1_real, Rat.cast_le.mp hL2_real⟩
end Lemma45SwitchingFourier
/-! ## Section 3: General Depth-2 Fooling (`Theorems 4.1–4.2`) & Read-Once Bridge (`[DETT09-E1]`) -/
section MainFoolingTheorems
/-- Width-`w` DNF fooling parameter `r(m, E) = max 4 (Nat.clog 2 (4 * m ^ 3 * E))`. -/
def dett09ParamR (m E : Nat) : Nat := max 4 (Nat.clog 2 (4 * m ^ 3 * E))
/-- Width-`w` DNF target field degree `d(n, m, w, E)` for `cyclotomicAGHPGen`. -/
def dett09WidthDegree (n m w E : Nat) : Nat :=
  let r := dett09ParamR m E
  let k := 128 * w * r
  Nat.clog 2 (n + 1) + 6 + 3 * Nat.clog 2 (m + 1) + 2 * k * (6 + Nat.clog 2 (w + 1)) +
    Nat.clog 2 (2 * E) + 1
/-- Repaired `[DETT09-E6]` width truncation cutoff `w(m, E) = max 1 (Nat.clog 2 (4 * m * E))`. -/
def dett09TruncWidth (m E : Nat) : Nat := max 1 (Nat.clog 2 (4 * m * E))
/-- General `m`-term DNF/CNF target field degree for `cyclotomicAGHPGen` (`Theorem 4.2`):
`O(log n + log²(m * E) * log log(m * E))`. -/
def dett09GeneralDegree (n m E : Nat) : Nat := dett09WidthDegree n m (dett09TruncWidth m E) (2 * E)
/-- **DETT09 Theorem 4.1 (Width-`w` `m`-Term DNF Fooling by `ε`-Biased Spaces):**
For every DNF `F` with `F.hasVarWidth w` (`1 ≤ w`), `F.length ≤ m` (`1 ≤ m`), and `1 ≤ E`,
every `ε`-biased distribution `D` (`0 ≤ ε`) with
`ε * (64 * m ^ 3 * (64 * w) ^ (256 * w * dett09ParamR m E)) ≤ 1 / (2 * E)`
fools `F` within `1 / E`. -/
theorem dett09_thm4_1_width_dnf_epsBiased {n m w E : Nat} {D : QDist (Fin n → Bool)} {ε : ℚ}
    (hD : IsEpsBiased D ε) (hε : 0 ≤ ε) (F : DNF n)
    (hw : F.hasVarWidth w) (hw1 : 1 ≤ w) (hm : F.length ≤ m) (hm1 : 1 ≤ m) (hE : 1 ≤ E)
    (heps : ε * (64 * (m : ℚ) ^ 3 * (64 * (w : ℚ)) ^ (2 * (128 * w * dett09ParamR m E))) ≤
      (1 : ℚ) / (2 * (E : ℚ))) :
    |probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval| ≤ (1 : ℚ) / (E : ℚ) := by
  rw [probEvent_dnf_eq_expect, probEvent_dnf_eq_expect]
  let r : Nat := dett09ParamR m E
  let k : Nat := 128 * w * r
  have hr4 : 4 ≤ r := le_max_left 4 _
  let gs : Fin F.length → (Fin n → Bool) → ℚ :=
    fun i => fourierTrunc (dnfEvalQ (F.drop (i.1 + 1))) k
  have hdrop_w : ∀ i : Fin F.length,
      Boppana97DNFInfluenceBoundCore.DNF.hasVarWidth (F.drop (i.1 + 1)) w := fun i T hT =>
    hw T (List.mem_of_mem_drop hT)
  have hgs_spec : ∀ i : Fin F.length,
      fourierL1 (gs i) ≤ 2 * (64 * (w : ℚ)) ^ k ∧
      expect (unifDist (Fin n → Bool))
        (fun x => (dnfEvalQ (F.drop (i.1 + 1)) x - gs i x) ^ 2) ≤ (2 : ℚ) / (4 : ℚ) ^ r :=
    fun i => dett09_lemma4_5_dnf_fourier_truncation (F.drop (i.1 + 1)) (hdrop_w i) hw1 hr4
  obtain ⟨hvan, hl2_g, hl1_g⟩ :=
    dett09_lemma4_4_wigderson_telescoping F gs (fun i => (hgs_spec i).2) (fun i => (hgs_spec i).1)
  obtain ⟨hsand, hdl, hdu, hl1_lo, hl1_hi⟩ :=
    dett09_lemma4_3_sandwich_of_l2_approx F (wigdersonApprox F gs) hvan
  have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
  have hFnn : (0 : ℚ) ≤ (F.length : ℚ) := Nat.cast_nonneg _
  have hFmQ : (F.length : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hm2_le_m3 : (m : ℚ) ^ 2 ≤ (m : ℚ) ^ 3 := by
    have : (m : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
    nlinarith
  have h4r_ge : (4 * (m : ℚ) ^ 3 * (E : ℚ)) ≤ (4 : ℚ) ^ r := by
    have hclog : 4 * m ^ 3 * E ≤ 2 ^ r :=
      (Nat.le_pow_clog (by decide : 1 < 2) (4 * m ^ 3 * E)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right 4 _))
    exact_mod_cast hclog.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) r)
  have hη_bd : (m : ℚ) ^ 3 * ((2 : ℚ) / (4 : ℚ) ^ r) ≤ (1 : ℚ) / (2 * (E : ℚ)) := by
    have hEpos : (0 : ℚ) < (E : ℚ) := by exact_mod_cast hE
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hFsq_le_msq : (F.length : ℚ) ^ 2 ≤ (m : ℚ) ^ 2 := by nlinarith
  have hdl_bd : expect (unifDist (Fin n → Bool))
      (fun x => dnfEvalQ F x - sandwichLower (wigdersonApprox F gs) x) ≤
      (1 : ℚ) / (2 * (E : ℚ)) := by
    have h1 : (F.length : ℚ) ^ 2 ≤ (m : ℚ) ^ 3 := hFsq_le_msq.trans hm2_le_m3
    have h2 : (F.length : ℚ) ^ 2 * ((2 : ℚ) / (4 : ℚ) ^ r) ≤
        (m : ℚ) ^ 3 * ((2 : ℚ) / (4 : ℚ) ^ r) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    exact (hdl.trans hl2_g).trans (h2.trans hη_bd)
  have hdu_bd : expect (unifDist (Fin n → Bool))
      (fun x => sandwichUpper F (wigdersonApprox F gs) x - dnfEvalQ F x) ≤
      (1 : ℚ) / (2 * (E : ℚ)) := by
    have hpow : (F.length : ℚ) * (F.length : ℚ) ^ 2 ≤ (m : ℚ) ^ 3 :=
      (mul_le_mul hFmQ hFsq_le_msq (sq_nonneg _) (by linarith)).trans (le_of_eq (by ring))
    have h1 : (F.length : ℚ) * ((F.length : ℚ) ^ 2 * ((2 : ℚ) / (4 : ℚ) ^ r)) ≤
        (m : ℚ) ^ 3 * ((2 : ℚ) / (4 : ℚ) ^ r) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
    exact (hdu.trans (mul_le_mul_of_nonneg_left hl2_g (Nat.cast_nonneg _))).trans (h1.trans hη_bd)
  let B : ℚ := (64 * (w : ℚ)) ^ k
  have hB1 : 1 ≤ B := by
    have hwQ : (1 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw1
    exact one_le_pow₀ (by linarith)
  have hBsq : B ^ 2 = (64 * (w : ℚ)) ^ (2 * k) := by dsimp [B]; rw [← pow_mul, mul_comm k 2]
  have h1g : 1 + fourierL1 (wigdersonApprox F gs) ≤ 4 * (m : ℚ) * B := by
    have h2 : (F.length : ℚ) * (1 + 2 * B) ≤ (m : ℚ) * (3 * B) :=
      mul_le_mul hFmQ (by linarith) (by linarith) (by linarith)
    have hlg : fourierL1 (wigdersonApprox F gs) ≤ (F.length : ℚ) * (1 + 2 * B) := hl1_g
    nlinarith
  have h1g_sq : (1 + fourierL1 (wigdersonApprox F gs)) ^ 2 ≤ 16 * (m : ℚ) ^ 2 * B ^ 2 := by
    have hnn : 0 ≤ 1 + fourierL1 (wigdersonApprox F gs) :=
      by linarith [fourierL1_nonneg (wigdersonApprox F gs)]
    nlinarith
  have hm3B2 : 1 ≤ (m : ℚ) ^ 3 * B ^ 2 := by
    have hm3_1 : (1 : ℚ) ≤ (m : ℚ) ^ 3 := one_le_pow₀ hmQ
    have hB2_1 : (1 : ℚ) ≤ B ^ 2 := one_le_pow₀ hB1
    nlinarith
  have hL_hi : fourierL1 (sandwichUpper F (wigdersonApprox F gs)) ≤
      64 * (m : ℚ) ^ 3 * (64 * (w : ℚ)) ^ (2 * k) := by
    rw [← hBsq]
    have hprod : (1 + (F.length : ℚ)) * (1 + fourierL1 (wigdersonApprox F gs)) ^ 2 ≤
        (2 * (m : ℚ)) * (16 * (m : ℚ) ^ 2 * B ^ 2) :=
      mul_le_mul (by linarith) h1g_sq (sq_nonneg _) (by linarith)
    linarith
  have hL_lo : fourierL1 (sandwichLower (wigdersonApprox F gs)) ≤
      64 * (m : ℚ) ^ 3 * (64 * (w : ℚ)) ^ (2 * k) := by
    rw [← hBsq]
    have hm23 : (m : ℚ) ^ 2 ≤ (m : ℚ) ^ 3 := by nlinarith
    nlinarith
  have hfool := dett09_prop2_6_unified_sandwich_fooling hD hε
    (fun x => (hsand x).1) (fun x => (hsand x).2) hdl_bd hdu_bd hL_lo hL_hi
  unfold Fools at hfool
  have hhalf : (1 : ℚ) / (2 * (E : ℚ)) + (1 : ℚ) / (2 * (E : ℚ)) = (1 : ℚ) / (E : ℚ) := by ring
  have heps' : ε * (64 * (m : ℚ) ^ 3 * (64 * (w : ℚ)) ^ (2 * k)) ≤ (1 : ℚ) / (2 * (E : ℚ)) := heps
  linarith
private theorem dett09_width_degree_bias_le (n m w E : Nat) (hE : 1 ≤ E) :
    (((n - 1 : Nat) : ℚ) / (2 : ℚ) ^ dett09WidthDegree n m w E) *
        (64 * (m : ℚ) ^ 3 * (64 * (w : ℚ)) ^ (2 * (128 * w * dett09ParamR m E))) ≤
      (1 : ℚ) / (2 * (E : ℚ)) := by
  let r := dett09ParamR m E
  let k := 128 * w * r
  let d := dett09WidthDegree n m w E
  have hn : n - 1 ≤ 2 ^ Nat.clog 2 (n + 1) :=
    le_trans (by omega) (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
  have hm3 : m ^ 3 ≤ 2 ^ (3 * Nat.clog 2 (m + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left
      (le_trans (Nat.le_succ m) (Nat.le_pow_clog (by decide : 1 < 2) (m + 1))) 3
  have h64w : (64 * w) ^ (2 * k) ≤ 2 ^ (2 * k * (6 + Nat.clog 2 (w + 1))) := by
    have h1 : 64 * w ≤ 2 ^ (6 + Nat.clog 2 (w + 1)) := by
      rw [pow_add]
      exact Nat.mul_le_mul (by decide : 64 ≤ 2 ^ 6)
        (le_trans (Nat.le_succ w) (Nat.le_pow_clog (by decide : 1 < 2) (w + 1)))
    calc (64 * w) ^ (2 * k) ≤ (2 ^ (6 + Nat.clog 2 (w + 1))) ^ (2 * k) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (2 * k * (6 + Nat.clog 2 (w + 1))) := by rw [← pow_mul, mul_comm]
  have h2E : 2 * E ≤ 2 ^ Nat.clog 2 (2 * E) := Nat.le_pow_clog (by decide : 1 < 2) (2 * E)
  have hnat : (n - 1) * (64 * m ^ 3 * (64 * w) ^ (2 * k)) * (2 * E) ≤ 2 ^ d := by
    calc (n - 1) * (64 * m ^ 3 * (64 * w) ^ (2 * k)) * (2 * E)
        ≤ 2 ^ Nat.clog 2 (n + 1) *
            (2 ^ 6 * 2 ^ (3 * Nat.clog 2 (m + 1)) * 2 ^ (2 * k * (6 + Nat.clog 2 (w + 1)))) *
            2 ^ Nat.clog 2 (2 * E) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hm3) h64w)) h2E
      _ = 2 ^ (Nat.clog 2 (n + 1) + 6 + 3 * Nat.clog 2 (m + 1) +
            2 * k * (6 + Nat.clog 2 (w + 1)) + Nat.clog 2 (2 * E)) := by
          simp only [← pow_add, Nat.add_assoc]
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [d, dett09WidthDegree, k, r]; omega)
  have hq : ((n - 1 : Nat) : ℚ) * (64 * (m : ℚ) ^ 3 * (64 * (w : ℚ)) ^ (2 * k)) * (2 * (E : ℚ)) ≤
      (2 : ℚ) ^ d := by exact_mod_cast hnat
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hq
/-- **DETT09 Theorem 4.1 (Computable Cyclotomic PRG Instantiation):**
`cyclotomicAGHPGen (cyclotomicRank (dett09WidthDegree n m w E)) n` fools every `m`-term
variable-width-`w` DNF (`1 ≤ w, 1 ≤ m, 1 ≤ E`) within `1 / E`. -/
theorem dett09_thm4_1_width_dnf_cyclotomicPRG (n m w E : Nat)
    (hw1 : 1 ≤ w) (hm1 : 1 ≤ m) (hE : 1 ≤ E) :
    let d := dett09WidthDegree n m w E
    let r := cyclotomicRank d
    let D := mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool))
    4 * 3 ^ r ≤ max 4 (6 * d) ∧
    ∀ F : DNF n, F.hasVarWidth w → F.length ≤ m →
      |probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval| ≤ (1 : ℚ) / (E : ℚ) := by
  intro d r D
  obtain ⟨hseed, hbias⟩ := cyclotomicAGHP_for_degree n d
  exact ⟨hseed, fun F hFw hFm =>
    dett09_thm4_1_width_dnf_epsBiased hbias (by positivity) F hFw hw1 hFm hm1 hE
      (dett09_width_degree_bias_le n m w E hE)⟩
/-- **DETT09 Theorem 4.2 (Arbitrary `m`-Term DNF Fooling via Repaired `[DETT09-E6]` Truncation):**
With repaired width `w = max 1 (Nat.clog 2 (4 * m * E))`, every `ε`-biased distribution satisfying
the `Theorem 4.1` bias bound at `(w, 2 * E)` and `m * ε ≤ 1 / (4 * E)` fools EVERY `m`-term DNF
`F` (of arbitrary width!) within `1 / E`. -/
theorem dett09_thm4_2_general_dnf_epsBiased {n m E : Nat} {D : QDist (Fin n → Bool)} {ε : ℚ}
    (hD : IsEpsBiased D ε) (hε : 0 ≤ ε) (F : DNF n)
    (hm : F.length ≤ m) (hm1 : 1 ≤ m) (hE : 1 ≤ E)
    (heps_short : ε * (64 * (m : ℚ) ^ 3 *
      (64 * (dett09TruncWidth m E : ℚ)) ^ (2 * (128 * dett09TruncWidth m E * dett09ParamR m (2 * E)))) ≤
      (1 : ℚ) / (2 * ((2 * E : Nat) : ℚ)))
    (heps_long : (m : ℚ) * ε ≤ (1 : ℚ) / (4 * (E : ℚ))) :
    |probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval| ≤ (1 : ℚ) / (E : ℚ) := by
  let w : Nat := dett09TruncWidth m E
  have hw1 : 1 ≤ w := le_max_left 1 _
  let Fc : DNF n := dnfClean F
  let Fshort : DNF n := Fc.filter (fun T => decide (T.vars.card ≤ w))
  let Flong : DNF n := Fc.filter (fun T => decide (w < T.vars.card))
  have hFshort_w : Fshort.hasVarWidth w := fun T hT => of_decide_eq_true (List.mem_filter.mp hT).2
  have hFshort_len : Fshort.length ≤ m :=
    (List.length_filter_le _ _).trans ((dnfClean_length_le F).trans hm)
  have hshort_fool := dett09_thm4_1_width_dnf_epsBiased hD hε Fshort hFshort_w hw1
    hFshort_len hm1 (by omega : 1 ≤ 2 * E) heps_short
  have hpt_lo : ∀ x : Fin n → Bool, dnfEvalQ Fshort x ≤ dnfEvalQ F x := fun x => by
    unfold dnfEvalQ; rw [← dnfClean_eval F x]
    cases hs : Fshort.eval x
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    · unfold Boppana97DNFInfluenceBoundCore.DNF.eval at hs ⊢
      obtain ⟨T, hTs, hTx⟩ := List.any_eq_true.mp hs
      have hFc : Fc.any (Boppana97DNFInfluenceBoundCore.Term.eval x) = true :=
        List.any_eq_true.mpr ⟨T, (List.mem_filter.mp hTs).1, hTx⟩
      change (if true = true then (1 : ℚ) else 0) ≤
        if Fc.any (Boppana97DNFInfluenceBoundCore.Term.eval x) = true then 1 else 0
      rw [hFc]
  have hpt_diff : ∀ x : Fin n → Bool,
      dnfEvalQ F x - dnfEvalQ Fshort x ≤ ∑ i : Fin Flong.length, termEvalQ (Flong.get i) x := by
    intro x; unfold dnfEvalQ; rw [← dnfClean_eval F x]
    cases hFc : Fc.eval x
    · have hs : Fshort.eval x = false := by
        unfold Boppana97DNFInfluenceBoundCore.DNF.eval at hFc ⊢
        exact List.any_eq_false.mpr fun T hT =>
          List.any_eq_false.mp hFc T (List.mem_filter.mp hT).1
      rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte, sub_self]
      exact Finset.sum_nonneg fun i _ => by unfold termEvalQ; split_ifs <;> norm_num
    · cases hs : Fshort.eval x
      · simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
        unfold Boppana97DNFInfluenceBoundCore.DNF.eval at hFc hs
        obtain ⟨T, hTc, hTx⟩ := List.any_eq_true.mp hFc
        have hgt : w < T.vars.card := by
          by_contra hle
          have hmem : T ∈ Fshort := List.mem_filter.mpr ⟨hTc, decide_eq_true (by omega)⟩
          have : Fshort.any (Boppana97DNFInfluenceBoundCore.Term.eval x) = true :=
            List.any_eq_true.mpr ⟨T, hmem, hTx⟩
          rw [hs] at this; cases this
        have hmem_long : T ∈ Flong := List.mem_filter.mpr ⟨hTc, decide_eq_true hgt⟩
        obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp hmem_long
        have h1 : termEvalQ (Flong.get i₀) x = 1 := by unfold termEvalQ; rw [hi₀, hTx]; rfl
        have hnn : ∀ i ∈ (Finset.univ : Finset (Fin Flong.length)), 0 ≤ termEvalQ (Flong.get i) x :=
          fun i _ => by unfold termEvalQ; split_ifs <;> norm_num
        linarith [Finset.single_le_sum hnn (Finset.mem_univ i₀)]
      · simp only [↓reduceIte, sub_self]
        exact Finset.sum_nonneg fun i _ => by unfold termEvalQ; split_ifs <;> norm_num
  have h2w_ge : (4 * (m : ℚ) * (E : ℚ)) ≤ (2 : ℚ) ^ w := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (4 * m * E)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right 1 _))
  have hFlong_len : (Flong.length : ℚ) ≤ (m : ℚ) := by
    exact_mod_cast (List.length_filter_le _ _).trans ((dnfClean_length_le F).trans hm)
  have htermU : ∀ i : Fin Flong.length,
      expect (unifDist (Fin n → Bool)) (termEvalQ (Flong.get i)) ≤ (1 : ℚ) / (2 : ℚ) ^ w := fun i => by
    have hmem := List.get_mem Flong i
    have hgt : w < (Flong.get i).vars.card := of_decide_eq_true (List.mem_filter.mp hmem).2
    rw [termEvalQ_expect_unif_of_not_contradictory
      (dnfClean_not_contradictory F (List.mem_filter.mp hmem).1), one_div_pow]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hgt))
  have htermD : ∀ i : Fin Flong.length,
      expect D (termEvalQ (Flong.get i)) ≤ (1 : ℚ) / (2 : ℚ) ^ w + ε := fun i => by
    have hb := (abs_le.mp (epsBiased_expect_sub_le_l1 hD hε (termEvalQ (Flong.get i)))).2
    have hl1 := mul_le_mul_of_nonneg_left (obs2_9_termEvalQ_fourierL1_le_one (Flong.get i)) hε
    linarith [htermU i]
  have hm_div_2w : (m : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ w) ≤ (1 : ℚ) / (4 * (E : ℚ)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; nlinarith
  have hU_gap : expect (unifDist (Fin n → Bool)) (dnfEvalQ F) -
      expect (unifDist (Fin n → Bool)) (dnfEvalQ Fshort) ≤ (1 : ℚ) / (4 * (E : ℚ)) := by
    rw [← expect_sub_rat]
    calc expect (unifDist (Fin n → Bool)) (fun x => dnfEvalQ F x - dnfEvalQ Fshort x)
        ≤ ∑ i : Fin Flong.length, expect (unifDist (Fin n → Bool)) (termEvalQ (Flong.get i)) := by
          refine (expect_le_expect_rat _ hpt_diff).trans (le_of_eq ?_)
          unfold expect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ (Flong.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ w) :=
          (Finset.sum_le_sum fun i _ => htermU i).trans (by simp)
      _ ≤ (1 : ℚ) / (4 * (E : ℚ)) :=
          (mul_le_mul_of_nonneg_right hFlong_len (by positivity)).trans hm_div_2w
  have hD_gap : expect D (dnfEvalQ F) - expect D (dnfEvalQ Fshort) ≤ (1 : ℚ) / (2 * (E : ℚ)) := by
    rw [← expect_sub_rat]
    calc expect D (fun x => dnfEvalQ F x - dnfEvalQ Fshort x)
        ≤ ∑ i : Fin Flong.length, expect D (termEvalQ (Flong.get i)) := by
          refine (expect_le_expect_rat _ hpt_diff).trans (le_of_eq ?_)
          unfold expect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ (Flong.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ w + ε) :=
          (Finset.sum_le_sum fun i _ => htermD i).trans
            (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      _ ≤ (m : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ w + ε) :=
          mul_le_mul_of_nonneg_right hFlong_len (by positivity)
      _ = (m : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ w) + (m : ℚ) * ε := by ring
      _ ≤ (1 : ℚ) / (2 * (E : ℚ)) := by
          have h24 : (1 : ℚ) / (4 * (E : ℚ)) + (1 : ℚ) / (4 * (E : ℚ)) = (1 : ℚ) / (2 * (E : ℚ)) := by ring
          linarith [add_le_add hm_div_2w heps_long]
  have hU_nn : expect (unifDist (Fin n → Bool)) (dnfEvalQ Fshort) ≤
      expect (unifDist (Fin n → Bool)) (dnfEvalQ F) := expect_le_expect_rat _ hpt_lo
  have hD_nn : expect D (dnfEvalQ Fshort) ≤ expect D (dnfEvalQ F) := expect_le_expect_rat _ hpt_lo
  rw [probEvent_dnf_eq_expect, probEvent_dnf_eq_expect] at hshort_fool ⊢
  have hsf := abs_le.mp hshort_fool
  have h2E_cast : ((2 * E : Nat) : ℚ) = 2 * (E : ℚ) := by push_cast; ring
  rw [h2E_cast] at hsf
  have hquarter : (1 : ℚ) / (4 * (E : ℚ)) ≤ (1 : ℚ) / (2 * (E : ℚ)) := by
    have : (0 : ℚ) < (E : ℚ) := by exact_mod_cast hE
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hsum : (1 : ℚ) / (2 * (E : ℚ)) + (1 : ℚ) / (2 * (E : ℚ)) = (1 : ℚ) / (E : ℚ) := by ring
  rw [abs_le]; constructor <;> linarith
/-- **DETT09 Theorem 4.2 (Computable General `m`-Term DNF PRG):**
`cyclotomicAGHPGen (cyclotomicRank (dett09GeneralDegree n m E)) n` fools EVERY `m`-term DNF on
`n` variables within `1 / E`, with seed `≤ max 4 (6 * dett09GeneralDegree n m E)`. -/
theorem dett09_thm4_2_general_dnf_cyclotomicPRG (n m E : Nat) (hm1 : 1 ≤ m) (hE : 1 ≤ E) :
    let d := dett09GeneralDegree n m E
    let r := cyclotomicRank d
    let D := mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool))
    4 * 3 ^ r ≤ max 4 (6 * d) ∧
    ∀ F : DNF n, F.length ≤ m →
      |probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval| ≤ (1 : ℚ) / (E : ℚ) := by
  intro d r D
  obtain ⟨hseed, hbias⟩ := cyclotomicAGHP_for_degree n d
  have hshort := dett09_width_degree_bias_le n m (dett09TruncWidth m E) (2 * E) (by omega)
  have hlong : (m : ℚ) * (((n - 1 : Nat) : ℚ) / (2 : ℚ) ^ d) ≤ (1 : ℚ) / (4 * (E : ℚ)) := by
    have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
    have hwQ : (1 : ℚ) ≤ (dett09TruncWidth m E : ℚ) :=
      by exact_mod_cast (le_max_left 1 _ : 1 ≤ dett09TruncWidth m E)
    have h64 : (1 : ℚ) ≤ (64 * (dett09TruncWidth m E : ℚ)) ^
        (2 * (128 * dett09TruncWidth m E * dett09ParamR m (2 * E))) := one_le_pow₀ (by linarith)
    have hmul : (m : ℚ) ≤ 64 * (m : ℚ) ^ 3 *
        (64 * (dett09TruncWidth m E : ℚ)) ^
          (2 * (128 * dett09TruncWidth m E * dett09ParamR m (2 * E))) := by
      have hm2 : (m : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
      have hm3 : (m : ℚ) ≤ (m : ℚ) ^ 3 := by nlinarith
      nlinarith
    have h1 : (((n - 1 : Nat) : ℚ) / (2 : ℚ) ^ d) * (m : ℚ) ≤
        (((n - 1 : Nat) : ℚ) / (2 : ℚ) ^ d) * (64 * (m : ℚ) ^ 3 *
          (64 * (dett09TruncWidth m E : ℚ)) ^
            (2 * (128 * dett09TruncWidth m E * dett09ParamR m (2 * E)))) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have h4E : (1 : ℚ) / (2 * ((2 * E : Nat) : ℚ)) = (1 : ℚ) / (4 * (E : ℚ)) := by
      push_cast; ring
    rw [mul_comm (m : ℚ), ← h4E]
    exact h1.trans hshort
  exact ⟨hseed, fun F hFm =>
    dett09_thm4_2_general_dnf_epsBiased hbias (by positivity) F hFm hm1 hE hshort hlong⟩
/-- **DETT09 Theorem 4.2 (De Morgan Dual for Arbitrary `m`-Clause CNFs):**
The exact same computable `cyclotomicAGHPGen` fools EVERY `m`-clause CNF on `n` variables within
`1 / E`. -/
theorem dett09_thm4_2_general_cnf_cyclotomicPRG (n m E : Nat) (hm1 : 1 ≤ m) (hE : 1 ≤ E) :
    let d := dett09GeneralDegree n m E
    let r := cyclotomicRank d
    let D := mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool))
    4 * 3 ^ r ≤ max 4 (6 * d) ∧
    ∀ F : CNF n, F.length ≤ m →
      |probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval| ≤ (1 : ℚ) / (E : ℚ) := by
  intro d r D
  obtain ⟨hseed, hdnf⟩ := dett09_thm4_2_general_dnf_cyclotomicPRG n m E hm1 hE
  refine ⟨hseed, fun F hFm => ?_⟩
  have hD_compl : probEvent D F.negToDNF.eval = 1 - probEvent D F.eval := by
    have heq : F.negToDNF.eval = fun x => !(F.eval x) :=
      funext (Boppana97DNFInfluenceBoundCore.CNF.eval_negToDNF F)
    rw [heq, probEvent_compl]
  have hU_compl : probEvent (unifDist (Fin n → Bool)) F.negToDNF.eval =
      1 - probEvent (unifDist (Fin n → Bool)) F.eval := by
    have heq : F.negToDNF.eval = fun x => !(F.eval x) :=
      funext (Boppana97DNFInfluenceBoundCore.CNF.eval_negToDNF F)
    rw [heq, probEvent_compl]
  have hbd := hdnf F.negToDNF (by simpa using hFm)
  rw [hD_compl, hU_compl] at hbd
  have habs : |(1 - probEvent D F.eval) - (1 - probEvent (unifDist (Fin n → Bool)) F.eval)| =
      |probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval| := by
    rw [show (1 - probEvent D F.eval) - (1 - probEvent (unifDist (Fin n → Bool)) F.eval) =
      -(probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval) by ring, abs_neg]
  rwa [habs] at hbd
/-- **`[DETT09-E1]` Refutation of Printed `Theorem 3.1` Case 2 at `k ∈ {2, 4, 6}`:**
Since `e < 3` implies `k / (2e) + 1 > k / 6 + 1`, showing `(k / 6 + 1)^k / k! > 2^{-k}` at
`k = 2, 4, 6` refutes the printed inequality `(k / (2e) + 1)^k / k! ≤ 2^{-k}`. -/
theorem dett09_e1_printed_case2_refutation :
    ((1 : ℚ) / 2) ^ 2 < ((2 : ℚ) / 6 + 1) ^ 2 / (Nat.factorial 2 : ℚ) ∧
    ((1 : ℚ) / 2) ^ 4 < ((4 : ℚ) / 6 + 1) ^ 4 / (Nat.factorial 4 : ℚ) ∧
    ((1 : ℚ) / 2) ^ 6 < ((6 : ℚ) / 6 + 1) ^ 6 / (Nat.factorial 6 : ℚ) := by
  norm_num [Nat.factorial]
private theorem geom_half_range_eq (m : Nat) :
    ∑ i ∈ Finset.range m, ((1 : ℚ) / 2) ^ i = 2 - 2 * ((1 : ℚ) / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
private theorem succ_pow_le_three_mul_pow : ∀ k : Nat, 1 ≤ k → (k + 1) ^ k < 3 * k ^ k := by
  intro k hk
  have hbin : ((k + 1 : ℚ) / (k : ℚ)) ^ k < 3 := by
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
    have h1 : ((k + 1 : ℚ) / (k : ℚ)) ^ k = (1 + 1 / (k : ℚ)) ^ k := by
      congr 1; field_simp [hkpos.ne']
    rw [h1, add_pow]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (1 : ℚ) ^ j * (1 / (k : ℚ)) ^ (k - j) * (Nat.choose k j : ℚ) =
          (Nat.choose k (k - j) : ℚ) / (k : ℚ) ^ (k - j) := fun j hj => by
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, one_mul, Nat.choose_symm hjle, one_div_pow]; ring
    rw [Finset.sum_congr rfl hterm]
    have href : ∑ j ∈ Finset.range (k + 1), (Nat.choose k (k - j) : ℚ) / (k : ℚ) ^ (k - j) =
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℚ) / (k : ℚ) ^ i :=
      Finset.sum_bij (fun j _ => k - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun i hi => ⟨k - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
          by have := Finset.mem_range.mp hi; omega⟩) (fun _ _ => rfl)
    rw [href]
    have hchoose_le : ∀ i : Nat, (Nat.choose k i : ℚ) / (k : ℚ) ^ i ≤ (1 : ℚ) / (Nat.factorial i : ℚ) := by
      intro i
      have hdesc : Nat.choose k i * Nat.factorial i ≤ k ^ i := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow k i
      have hq : (Nat.choose k i : ℚ) * (Nat.factorial i : ℚ) ≤ (k : ℚ) ^ i := by exact_mod_cast hdesc
      have hfpos : (0 : ℚ) < (Nat.factorial i : ℚ) := by exact_mod_cast Nat.factorial_pos i
      rw [div_le_div_iff₀ (pow_pos hkpos i) hfpos, one_mul]; exact hq
    have hfac_ge : ∀ i : Nat, 1 ≤ i → 2 ^ (i - 1) ≤ Nat.factorial i := by
      intro i hi; induction i with
      | zero => omega
      | succ m ih =>
          cases m with
          | zero => decide
          | succ m' =>
              rw [Nat.add_sub_cancel, pow_succ', Nat.factorial_succ]
              exact Nat.mul_le_mul (by omega) (by simpa using ih (by omega))
    have hsum_le : ∑ i ∈ Finset.range (k + 1), (1 : ℚ) / (Nat.factorial i : ℚ) < 3 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, div_one]
      have hrest : ∑ i ∈ Finset.range k, (1 : ℚ) / (Nat.factorial (i + 1) : ℚ) ≤
          ∑ i ∈ Finset.range k, ((1 : ℚ) / 2) ^ i :=
        Finset.sum_le_sum fun i _ => by
          rw [one_div_pow]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (by exact_mod_cast hfac_ge (i + 1) (by omega))
      rw [geom_half_range_eq k] at hrest
      have hpos : (0 : ℚ) < 2 * ((1 : ℚ) / 2) ^ k := by positivity
      linarith
    exact (Finset.sum_le_sum fun i _ => hchoose_le i).trans_lt hsum_le
  have hkpos : (0 : ℚ) < (k : ℚ) ^ k := by positivity
  rw [div_pow, div_lt_iff₀ hkpos] at hbin
  exact_mod_cast hbin
/-- **`[DETT09-E1]` Exact Rational Threshold Repair (`τ = k / 6`):**
1. Case 1 (`∀ k ≥ 1`): `(k / 6) ^ k / k! < 2 ^ (-k)`.
2. Case 2 (`∀ k ≥ 6`): `(k / 6 + 1/2) ^ k / k! ≤ (3 / 4) ^ k`. -/
theorem dett09_e1_repaired_tau_bounds :
    (∀ k : Nat, 1 ≤ k → ((k : ℚ) / 6) ^ k / (Nat.factorial k : ℚ) < ((1 : ℚ) / 2) ^ k) ∧
    (∀ k : Nat, 6 ≤ k → ((k : ℚ) / 6 + 1 / 2) ^ k / (Nat.factorial k : ℚ) ≤ ((3 : ℚ) / 4) ^ k) := by
  constructor
  · intro k hk
    have hnat : ∀ m : Nat, 1 ≤ m → m ^ m < 3 ^ m * Nat.factorial m := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
          cases m with
          | zero => decide
          | succ m' =>
              have h1 := ih (by omega)
              have h2 := succ_pow_le_three_mul_pow (m' + 1) (by omega)
              calc (m' + 2) ^ (m' + 2) = (m' + 2) * (m' + 2) ^ (m' + 1) := by rw [pow_succ']
                _ < (m' + 2) * (3 * (m' + 1) ^ (m' + 1)) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
                _ < (m' + 2) * (3 * (3 ^ (m' + 1) * Nat.factorial (m' + 1))) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h1 (by decide)) (by omega)
                _ = 3 ^ (m' + 2) * Nat.factorial (m' + 2) := by
                    have hfac : Nat.factorial (m' + 2) = (m' + 2) * Nat.factorial (m' + 1) :=
                      Nat.factorial_succ (m' + 1)
                    have hpow : 3 ^ (m' + 2) = 3 * 3 ^ (m' + 1) := pow_succ' 3 (m' + 1)
                    rw [hfac, hpow]; ring
    have hq : (k : ℚ) ^ k < (3 : ℚ) ^ k * (Nat.factorial k : ℚ) := by exact_mod_cast hnat k hk
    have hfpos : (0 : ℚ) < (Nat.factorial k : ℚ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_lt_iff₀ hfpos, div_pow, one_div_pow]
    have h6 : (6 : ℚ) ^ k = (2 : ℚ) ^ k * (3 : ℚ) ^ k := by rw [← mul_pow]; norm_num
    rw [h6, div_lt_iff₀ (by positivity)]
    calc (k : ℚ) ^ k < (3 : ℚ) ^ k * (Nat.factorial k : ℚ) := hq
      _ = 1 / (2 : ℚ) ^ k * (Nat.factorial k : ℚ) * ((2 : ℚ) ^ k * (3 : ℚ) ^ k) := by field_simp
  · intro k hk
    have hnat : ∀ m : Nat, 6 ≤ m → (2 * m + 6) ^ m ≤ 9 ^ m * Nat.factorial m := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
          by_cases hm6 : m < 6
          · have hm5 : m = 5 := by omega
            subst hm5; decide
          · have hih := ih (by omega)
            have hstep : (2 * (m + 1) + 6) ^ m ≤ 3 * (2 * m + 6) ^ m := by
              have h1 := succ_pow_le_three_mul_pow (m + 3) (by omega)
              have hmul : (m + 4) ^ m * (m + 3) ^ 3 ≤ (m + 4) ^ (m + 3) := by
                rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
              have h2 : (m + 4) ^ m ≤ 3 * (m + 3) ^ m := by
                have h3 : (m + 4) ^ m * (m + 3) ^ 3 ≤ 3 * (m + 3) ^ m * (m + 3) ^ 3 :=
                  (hmul.trans (Nat.le_of_lt h1)).trans (le_of_eq (by rw [pow_add]; ring))
                exact Nat.le_of_mul_le_mul_right h3 (by positivity)
              have hpow2 : (2 * (m + 1) + 6) ^ m = 2 ^ m * (m + 4) ^ m := by
                rw [show 2 * (m + 1) + 6 = 2 * (m + 4) by omega, mul_pow]
              have hpow1 : (2 * m + 6) ^ m = 2 ^ m * (m + 3) ^ m := by
                rw [show 2 * m + 6 = 2 * (m + 3) by omega, mul_pow]
              rw [hpow2, hpow1]
              calc 2 ^ m * (m + 4) ^ m ≤ 2 ^ m * (3 * (m + 3) ^ m) := Nat.mul_le_mul_left _ h2
                _ = 3 * (2 ^ m * (m + 3) ^ m) := by ring
            have hlin : 2 * (m + 1) + 6 ≤ 3 * (m + 1) := by omega
            calc (2 * (m + 1) + 6) ^ (m + 1)
                = (2 * (m + 1) + 6) * (2 * (m + 1) + 6) ^ m := by rw [pow_succ']
              _ ≤ (3 * (m + 1)) * (3 * (2 * m + 6) ^ m) := Nat.mul_le_mul hlin hstep
              _ = 9 * (m + 1) * (2 * m + 6) ^ m := by ring
              _ ≤ 9 * (m + 1) * (9 ^ m * Nat.factorial m) := Nat.mul_le_mul_left _ hih
              _ = 9 ^ (m + 1) * Nat.factorial (m + 1) := by rw [pow_succ', Nat.factorial_succ]; ring
    have hq : (2 * (k : ℚ) + 6) ^ k ≤ (9 : ℚ) ^ k * (Nat.factorial k : ℚ) := by exact_mod_cast hnat k hk
    have hfpos : (0 : ℚ) < (Nat.factorial k : ℚ) := by exact_mod_cast Nat.factorial_pos k
    have hrew : ((k : ℚ) / 6 + 1 / 2) = (2 * (k : ℚ) + 6) / 12 := by ring
    rw [hrew, div_pow, div_pow, div_le_iff₀ hfpos]
    have h12 : (12 : ℚ) ^ k = (3 : ℚ) ^ k * (4 : ℚ) ^ k := by rw [← mul_pow]; norm_num
    rw [h12, div_le_iff₀ (by positivity)]
    have h9 : (3 : ℚ) ^ k * (3 : ℚ) ^ k = (9 : ℚ) ^ k := by rw [← mul_pow]; norm_num
    calc (2 * (k : ℚ) + 6) ^ k ≤ (9 : ℚ) ^ k * (Nat.factorial k : ℚ) := hq
      _ = (3 : ℚ) ^ k / (4 : ℚ) ^ k * (Nat.factorial k : ℚ) * ((3 : ℚ) ^ k * (4 : ℚ) ^ k) := by
          rw [← h9]; field_simp
/-- **DETT09 Theorem 3.1 + Live `GMRTV12` Computable Cyclotomic Read-Once Bridge:**
Instantiates live `GMRTV12IteratedRestrictionPRGCore.rocnf_bonferroni_epsBiased_fooling` with our
100% computable `cyclotomicAGHPGen`, fooling every `M`-clause read-once CNF/DNF within
`3 / 2 ^ t` with seed `≤ max 4 (6 * d)`. -/
theorem dett09_thm3_1_readOnce_cyclotomic_bridge (n M t : Nat) :
    let d := Nat.clog 2 (n + 1) + (9 * t + 6) * Nat.clog 2 (M + 1) + t + 1
    let r := cyclotomicRank d
    let D := mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool))
    4 * 3 ^ r ≤ max 4 (6 * d) ∧
    ∀ f : ROCNF n, f.clauses.length ≤ M →
      |probEvent D f.eval - probEvent (unifDist (Fin n → Bool)) f.eval| ≤
        (3 : ℚ) / (2 : ℚ) ^ t := by
  intro d r D
  obtain ⟨hseed, hbias⟩ := cyclotomicAGHP_for_degree n d
  refine ⟨hseed, fun f hlen => ?_⟩
  have hbonf := rocnf_bonferroni_epsBiased_fooling (M := M) (t := t) hbias (by positivity) f hlen
  have htail : (((n - 1 : Nat) : ℚ) / (2 : ℚ) ^ d) * ((M + 1 : Nat) : ℚ) ^ (8 * t + t + 6) ≤
      (1 : ℚ) / (2 : ℚ) ^ t := by
    have hn : n - 1 ≤ 2 ^ Nat.clog 2 (n + 1) :=
      le_trans (by omega) (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
    have hM : (M + 1) ^ (8 * t + t + 6) ≤ 2 ^ ((9 * t + 6) * Nat.clog 2 (M + 1)) := by
      rw [show 8 * t + t + 6 = 9 * t + 6 by omega, mul_comm (9 * t + 6), pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (M + 1)) (9 * t + 6)
    have hnat : (n - 1) * (M + 1) ^ (8 * t + t + 6) * 2 ^ t ≤ 2 ^ d := by
      calc (n - 1) * (M + 1) ^ (8 * t + t + 6) * 2 ^ t
          ≤ 2 ^ Nat.clog 2 (n + 1) * 2 ^ ((9 * t + 6) * Nat.clog 2 (M + 1)) * 2 ^ t :=
            Nat.mul_le_mul (Nat.mul_le_mul hn hM) le_rfl
        _ = 2 ^ (Nat.clog 2 (n + 1) + (9 * t + 6) * Nat.clog 2 (M + 1) + t) := by
            simp only [← pow_add, Nat.add_assoc]
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [d]; omega)
    have hq : ((n - 1 : Nat) : ℚ) * ((M + 1 : Nat) : ℚ) ^ (8 * t + t + 6) * (2 : ℚ) ^ t ≤
        (2 : ℚ) ^ d := by exact_mod_cast hnat
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hq
  have h32 : (3 : ℚ) / (2 : ℚ) ^ t = (2 : ℚ) / (2 : ℚ) ^ t + (1 : ℚ) / (2 : ℚ) ^ t := by ring
  linarith
end MainFoolingTheorems
end PNP.DETT09GeneralDNFFoolingTheorem
