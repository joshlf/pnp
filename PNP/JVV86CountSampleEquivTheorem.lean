/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import PNP.JVV86ApproxCountFromSamplerCore

/-!
# Direction 2 (`FPRAS → FPAUS`), JVV (1986) Counting–Sampling Equivalence & Sharpness

This module completes the formalization of Mark R. Jerrum, Leslie G. Valiant, and Vijay V. Vazirani,
*Random generation of combinatorial structures from a uniform distribution* (*Theoretical Computer
Science* 43:169–188, 1986, `doi:10.1016/0304-3975(86)90174-x`):

## Contents

1. **Direction 2 — `FPRAS → FPAUS` (`Section 1`):**
   - Given a randomized `(η, δc)`-approximate counter `C` on a self-reducible tree `T`, constructs
     the root-to-leaf weighted-branch sampler `jvvSampleFromCounter` making at most `b * d` calls
     to `C` per sample.
   - Proves `jvv_fpras_to_fpaus_tv`: for `0 ≤ η ≤ 1 / 3` and `0 ≤ δc`,
     `tvDist (jvvSampleFromCounter T C k x) (T.unifWitness x hc) ≤ depth x * ((3 / 2) * η + b * δc)`.
   - Specializes to `η = ε / (4 * d)` and `δc ≤ ε / (2 * b * d)` (`jvvSamplerFromCounter`),
     yielding an `AlmostUniformSampler T ε` (`tvDist ≤ (7 / 8) * ε ≤ ε`).
   - For a succeeding / deterministic `(1 ± η)`-counter (`detC`), proves exact pointwise
     multiplicative closeness `DistMultClose ε (jvvDetCounterSample T detC d x) (T.unifWitness x hc)`
     at `η = ε / (4 * d)` (`jvv_fpras_to_fpaus_multClose`).
2. **Unified JVV (1986) Counting–Sampling Equivalence (`Section 2`):**
   - Quantitative black-box equivalence (`jvv86_quantitative_count_sample_equiv`) uniting Direction 1
     (`FPAUS → FPRAS`) and Direction 2 (`FPRAS → FPAUS`) with explicit polynomial query bounds.
   - Resource-closed model equivalence (`HasFPRAS M R ↔ HasFPAUS M R`, `jvv86_count_sample_equiv`)
     for every polynomially balanced self-reducible family `R`.
3. **Exact Rejection-Sampling Upgrade (`Section 3`, JVV86 Section 3):**
   - Exact `#P` counting oracle (`η = 0`) yields exact uniform generation (`tvDist = 0`,
     `exactCounter_gives_exactUniform`).
   - Exact rejection-sampling lemma (`rejection_sampling_exact_uniform`) and multiplicative-to-exact
     uniform upgrade (`multUniform_rejection_exact_uniform`), proving that exact rejection with
     acceptance probability `1 - ε` yields `tvDist = 0` conditioned on acceptance, with multi-trial
     non-acceptance probability `ε ^ k`.
4. **Concrete Non-Vacuity Witnesses & Heavy-Child Sharpness (`Section 4`):**
   - `k33MatchingTree`: perfect matchings in `K_{3, 3}` (depth `3`, branching `3`, `6` matchings,
     verified telescoping product `3 * 2 * 1 = 6`).
   - `c4IndSetTree`: independent sets on the 4-cycle `C_4` (depth `4`, branching `2`, `7`
     independent sets, non-uniform branch ratios `5 / 7` and `2 / 7`, verified telescoping paths).
   - `skewedTree d`: binary self-reducible tree of depth `d + 1` with `2 ^ d + 1` witnesses proving
     unconditionally (`skewedTree_light_child_needs_exp_samples`) that picking an arbitrary light
     child (`p_1 = 1 / (2 ^ d + 1)`) forces `Ω(2 ^ d)` samples to avoid zero empirical hits with
     probability `≥ 3 / 4`, demonstrating that heavy-child selection (`p_{i, j*} ≥ Ω(1 / b)`) is
     essential.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.JVV86CountSampleEquivTheorem

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.JVV86ApproxCountFromSamplerCore

/-! ## Section 1: Direction 2 — Almost-Uniform Sampling From Approximate Counting (`FPRAS → FPAUS`) -/

section SampleFromCounter

variable {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]

/-- Independent dependent product distribution over a finite family `D : ∀ i, RatDist (α i)`. -/
def piDist {ι : Type} {α : ι → Type} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (D : ∀ i : ι, RatDist (α i)) : RatDist (∀ i : ι, α i) where
  p v := ∏ i : ι, (D i).p (v i)
  nonneg v := Finset.prod_nonneg fun i _ => (D i).nonneg (v i)
  sum_one := by
    have hps := (Fintype.prod_sum (fun (i : ι) (a : α i) => (D i).p a)).symm
    rw [hps]
    simp [fun i => (D i).sum_one]

/-- Single-coordinate event probability under `piDist D` equals its marginal probability. -/
theorem probEvent_piDist_coord {ι : Type} {α : ι → Type} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] (D : ∀ i : ι, RatDist (α i)) (i₀ : ι) (E : α i₀ → Bool) :
    probEvent (piDist D) (fun v => E (v i₀)) = probEvent (D i₀) E := by
  rw [← expect_indBool, ← expect_indBool]
  unfold expect piDist
  have hterm : ∀ v : (∀ i, α i),
      (∏ i : ι, (D i).p (v i)) * indBool (fun w => E (w i₀)) v =
        ∏ i : ι, ((D i).p (v i) * (if h : i = i₀ then indBool E (h ▸ v i) else 1)) := fun v => by
    have hprod : ∏ i : ι, (if h : i = i₀ then indBool E (h ▸ v i) else 1) = indBool E (v i₀) := by
      have hsplit : (Finset.univ : Finset ι) = insert i₀ (Finset.univ.erase i₀) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and]; tauto
      rw [hsplit, Finset.prod_insert (by simp)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀,
          (if h : i = i₀ then indBool E (h ▸ v i) else 1) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [hne]
      rw [hrest, mul_one]
      simp
    change (∏ i : ι, (D i).p (v i)) * indBool E (v i₀) = _
    rw [← hprod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (i : ι) (a : α i) =>
    (D i).p a * (if h : i = i₀ then indBool E (h ▸ a) else 1))).symm
  rw [hps]
  have hsplit : (Finset.univ : Finset ι) = insert i₀ (Finset.univ.erase i₀) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and]; tauto
  rw [hsplit, Finset.prod_insert (by simp)]
  have hrest : ∏ i ∈ Finset.univ.erase i₀,
      ∑ a : α i, (D i).p a * (if h : i = i₀ then indBool E (h ▸ a) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [hne, (D i).sum_one]
  rw [hrest, mul_one]
  simp

/-- Finite union bound across coordinates of `piDist D` using `List.finRange`. -/
theorem probEvent_piDist_anyFin_le {n : Nat} {α : Fin n → Type} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin n, RatDist (α i)) (E : ∀ i : Fin n, α i → Bool) :
    probEvent (piDist D) (fun v => (List.finRange n).any (fun i => E i (v i))) ≤
      ∑ i : Fin n, probEvent (D i) (E i) := by
  have h1 : probEvent (piDist D) (fun v => (List.finRange n).any (fun i => E i (v i))) ≤
      ∑ i : Fin n, probEvent (piDist D) (fun v => E i (v i)) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : (List.finRange n).any (fun i => E i (v i)) = true
    · simp only [h, ↓reduceIte]
      rw [List.any_eq_true] at h
      obtain ⟨i₀, _, hi₀⟩ := h
      calc
        (piDist D).p v = (if E i₀ (v i₀) = true then (piDist D).p v else 0) := by simp [hi₀]
        _ ≤ ∑ i : Fin n, (if E i (v i) = true then (piDist D).p v else 0) :=
              Finset.single_le_sum (f := fun i => if E i (v i) = true then (piDist D).p v else 0)
                (fun i _ => by split_ifs <;> [exact (piDist D).nonneg v; exact le_rfl])
                (Finset.mem_univ i₀)
    · have hf : (List.finRange n).any (fun i => E i (v i)) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact (piDist D).nonneg v; exact le_rfl]
  refine le_trans h1 (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => probEvent_piDist_coord D i (E i)

/-- Leaf distribution: returns `diracDist w` when `leafWitness x = some w`, else `unifDist Witness`. -/
def leafDist [Nonempty Witness] (T : SelfReducibleTree Node Witness) (x : Node) :
    RatDist Witness :=
  match T.leafWitness x with
  | some w => diracDist w
  | none => unifDist Witness

/-- At a nonempty leaf, `leafDist T x` equals `T.unifWitness x hc` identically. -/
theorem leafDist_eq_unifWitness [Nonempty Witness] (T : SelfReducibleTree Node Witness)
    {x : Node} (hleaf : T.depth x = 0) (hc : 0 < T.count x) :
    leafDist T x = T.unifWitness x hc := by
  obtain ⟨w, hlw, hsing, hc1⟩ := T.leaf_unique_of_pos hleaf hc
  ext y
  simp only [leafDist, hlw, diracDist, SelfReducibleTree.unifWitness, unifOn, hsing,
    Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, inv_one]

/-- Exact child-mixture decomposition of `T.unifWitness x hc` at every nonempty internal node `x`. -/
theorem unifWitness_eq_mixDist [Nonempty Witness] (T : SelfReducibleTree Node Witness)
    {x : Node} (hd : 0 < T.depth x) (hc : 0 < T.count x) :
    T.unifWitness x hc =
      mixDist (T.branchDist x hd hc) (fun j =>
        if h : 0 < T.count (T.child x j) then T.unifWitness (T.child x j) h else unifDist Witness) := by
  ext w
  simp only [mixDist_apply, SelfReducibleTree.branchDist, SelfReducibleTree.unifWitness, unifOn]
  by_cases hwx : w ∈ T.witnesses x
  · simp only [hwx, ↓reduceIte]
    have hbi := T.child_biUnion x hd
    rw [hbi, Finset.mem_biUnion] at hwx
    obtain ⟨j₀, _, hwj₀⟩ := hwx
    have hcc₀ : 0 < T.count (T.child x j₀) := Finset.card_pos.mpr ⟨w, hwj₀⟩
    have hterm : ∀ j : Fin T.branch,
        T.branchProb x j *
          (if h : 0 < T.count (T.child x j) then T.unifWitness (T.child x j) h else unifDist Witness).p w =
        if j = j₀ then ((T.witnesses x).card : ℚ)⁻¹ else 0 := fun j => by
      by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte, hcc₀, ↓reduceDIte, SelfReducibleTree.unifWitness, unifOn_apply, hwj₀]
        unfold SelfReducibleTree.branchProb SelfReducibleTree.count
        have hcc_ne : ((T.witnesses (T.child x j)).card : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcc₀)
        have hcx_ne : ((T.witnesses x).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
        field_simp [hcc_ne, hcx_ne]
      · simp only [hj, ↓reduceIte]
        have hnotmem : w ∉ T.witnesses (T.child x j) :=
          Finset.disjoint_left.mp (T.child_disjoint x hd j₀ j (Ne.symm hj)) hwj₀
        by_cases hcc : 0 < T.count (T.child x j)
        · simp [hcc, SelfReducibleTree.unifWitness, hnotmem]
        · have hc0 : T.count (T.child x j) = 0 := by omega
          simp [SelfReducibleTree.branchProb, hc0]
    symm
    change ∑ j : Fin T.branch, T.branchProb x j *
        (if h : 0 < T.count (T.child x j) then T.unifWitness (T.child x j) h else unifDist Witness).p w =
      ((T.witnesses x).card : ℚ)⁻¹
    calc
      ∑ j : Fin T.branch, T.branchProb x j *
          (if h : 0 < T.count (T.child x j) then T.unifWitness (T.child x j) h else unifDist Witness).p w
          = ∑ j : Fin T.branch, (if j = j₀ then ((T.witnesses x).card : ℚ)⁻¹ else 0) :=
            Finset.sum_congr rfl fun j _ => hterm j
      _ = ((T.witnesses x).card : ℚ)⁻¹ := by simp [Finset.sum_ite_eq']
  · simp only [hwx, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnotmem : w ∉ T.witnesses (T.child x j) := fun hm =>
      hwx (T.child_witnesses_subset hd j hm)
    by_cases hcc : 0 < T.count (T.child x j)
    · simp [hcc, SelfReducibleTree.unifWitness, hnotmem]
    · have hc0 : T.count (T.child x j) = 0 := by omega
      simp [SelfReducibleTree.branchProb, hc0]

/-- Normalize a nonnegative weight vector `w : Fin b → ℚ` into a probability distribution on `Fin b`
(falling back to `unifDist (Fin b)` if `∑ j, w j = 0`). -/
def normalizedChildDist {b : Nat} (hb : 0 < b) (w : Fin b → ℚ) (hnn : ∀ j, 0 ≤ w j) :
    RatDist (Fin b) :=
  if hpos : 0 < ∑ j : Fin b, w j then
    { p := fun j => w j / ∑ r : Fin b, w r
      nonneg := fun j => div_nonneg (hnn j) (le_of_lt hpos)
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hpos) }
  else
    @unifDist (Fin b) _ ⟨⟨0, hb⟩⟩

/-- When every child estimate `w j` is `MultClose η` to `T.count (T.child x j)` (`0 ≤ η ≤ 1 / 3`),
the normalized transition distribution `normalizedChildDist` is `DistMultClose (3 * η)` to
`T.branchDist x hd hc` (and hence has TV distance at most `(3 / 2) * η`). -/
theorem normalizedChildDist_multClose (T : SelfReducibleTree Node Witness)
    {x : Node} (hd : 0 < T.depth x) (hc : 0 < T.count x) {η : ℚ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 3) (w : Fin T.branch → ℚ) (hnn : ∀ j, 0 ≤ w j)
    (hclose : ∀ j : Fin T.branch, MultClose η (T.count (T.child x j) : ℚ) (w j)) :
    0 < ∑ j : Fin T.branch, w j ∧
      DistMultClose (3 * η) (normalizedChildDist T.branch_pos w hnn) (T.branchDist x hd hc) := by
  have hsum_true : (∑ j : Fin T.branch, (T.count (T.child x j) : ℚ)) = (T.count x : ℚ) := by
    rw [← Nat.cast_sum, ← T.count_eq_sum_children hd]
  have hsum_close : MultClose η (T.count x : ℚ) (∑ j : Fin T.branch, w j) := by
    constructor
    · calc
        (1 - η) * (T.count x : ℚ)
            = ∑ j : Fin T.branch, (1 - η) * (T.count (T.child x j) : ℚ) := by
              rw [← Finset.mul_sum, hsum_true]
        _ ≤ ∑ j : Fin T.branch, w j := Finset.sum_le_sum fun j _ => (hclose j).1
    · calc
        ∑ j : Fin T.branch, w j
            ≤ ∑ j : Fin T.branch, (1 + η) * (T.count (T.child x j) : ℚ) :=
              Finset.sum_le_sum fun j _ => (hclose j).2
        _ = (1 + η) * (T.count x : ℚ) := by rw [← Finset.mul_sum, hsum_true]
  have hcx_pos : (0 : ℚ) < (T.count x : ℚ) := Nat.cast_pos.mpr hc
  have hsum_pos : 0 < ∑ j : Fin T.branch, w j := by
    have h1m : 0 < 1 - η := by linarith
    exact lt_of_lt_of_le (mul_pos h1m hcx_pos) hsum_close.1
  refine ⟨hsum_pos, fun j => ?_⟩
  simp only [normalizedChildDist, hsum_pos, ↓reduceDIte, SelfReducibleTree.branchDist,
    SelfReducibleTree.branchProb]
  exact (multClose_div hη0 hη (Nat.cast_nonneg _) hcx_pos (hclose j) hsum_close).2

/-- **Direction 2 Construction (`jvvSampleFromCounter`):**
Given a randomized `(η, δc)`-approximate counter `C`, defines the recursive root-to-leaf
tree-walk sampler making at most `b * k` counter queries per sample. -/
def jvvSampleFromCounter [Nonempty Witness] (T : SelfReducibleTree Node Witness) {η δc : ℚ}
    (C : ApproxCounter T η δc) : (k : Nat) → Node → RatDist Witness
  | 0, x => leafDist T x
  | k + 1, x =>
      if T.depth x = 0 then
        leafDist T x
      else
        letI : ∀ j : Fin T.branch, Fintype (C.Ω (T.child x j)) := fun j => C.fintypeΩ (T.child x j)
        let stepRandD := piDist (fun j : Fin T.branch => C.dist (T.child x j))
        mixDist stepRandD fun ωs =>
          let w : Fin T.branch → ℚ := fun j => C.est (T.child x j) (ωs j)
          let hnn : ∀ j, 0 ≤ w j := fun j => C.est_nonneg (T.child x j) (ωs j)
          mixDist (normalizedChildDist T.branch_pos w hnn) fun j =>
            jvvSampleFromCounter T C k (T.child x j)

/-- **Direction 2 Total-Variation Theorem (`jvv_fpras_to_fpaus_tv`):**
For every `(η, δc)`-approximate counter `C` with `0 ≤ η ≤ 1 / 3` and `0 ≤ δc`, the induced
leaf distribution `jvvSampleFromCounter T C k x` satisfies
`tvDist ≤ depth x * ((3 / 2) * η + branch * δc)` whenever `depth x ≤ k` and `0 < count x`. -/
theorem jvv_fpras_to_fpaus_tv [Nonempty Witness] (T : SelfReducibleTree Node Witness) {η δc : ℚ}
    (C : ApproxCounter T η δc) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 3) (hδ0 : 0 ≤ δc) :
    ∀ (k : Nat) (x : Node), T.depth x ≤ k → (hc : 0 < T.count x) →
      tvDist (jvvSampleFromCounter T C k x) (T.unifWitness x hc) ≤
        (T.depth x : ℚ) * ((3 / 2 : ℚ) * η + (T.branch : ℚ) * δc) := by
  have hstep_nn : 0 ≤ (3 / 2 : ℚ) * η + (T.branch : ℚ) * δc := by positivity
  intro k
  induction k with
  | zero =>
    intro x hdk hc
    have h0 : T.depth x = 0 := by omega
    simp only [jvvSampleFromCounter, leafDist_eq_unifWitness T h0 hc, tvDist_self, h0,
      Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    intro x hdk hc
    by_cases h0 : T.depth x = 0
    · simp only [jvvSampleFromCounter, h0, ↓reduceIte, leafDist_eq_unifWitness T h0 hc,
        tvDist_self, Nat.cast_zero, zero_mul, le_refl]
    · have hd : 0 < T.depth x := by omega
      let _ : ∀ j : Fin T.branch, Fintype (C.Ω (T.child x j)) := fun j => C.fintypeΩ (T.child x j)
      let stepRandD := piDist (fun j : Fin T.branch => C.dist (T.child x j))
      let K : (∀ j : Fin T.branch, C.Ω (T.child x j)) → RatDist Witness := fun ωs =>
        mixDist (normalizedChildDist T.branch_pos (fun j => C.est (T.child x j) (ωs j))
          (fun j => C.est_nonneg (T.child x j) (ωs j)))
          (fun j => jvvSampleFromCounter T C k (T.child x j))
      have hsample_eq : jvvSampleFromCounter T C (k + 1) x = mixDist stepRandD K := by
        simp [jvvSampleFromCounter, h0, stepRandD, K]
      rw [hsample_eq]
      have hunif_const : T.unifWitness x hc = mixDist stepRandD (fun _ => T.unifWitness x hc) := by
        ext w
        simp [mixDist_apply, ← Finset.sum_mul, stepRandD.sum_one]
      have hconv : tvDist (mixDist stepRandD K) (T.unifWitness x hc) ≤
          ∑ ωs, stepRandD.p ωs * tvDist (K ωs) (T.unifWitness x hc) := by
        conv_lhs => rw [hunif_const]
        exact tvDist_mixDist_right_le stepRandD K (fun _ => T.unifWitness x hc)
      -- Split outcomes `ωs` into all-good vs any-bad counter calls.
      let badJ : ∀ j : Fin T.branch, C.Ω (T.child x j) → Bool := fun j ω =>
        !decide (MultClose η (T.count (T.child x j) : ℚ) (C.est (T.child x j) ω))
      let anyBad : (∀ j : Fin T.branch, C.Ω (T.child x j)) → Bool := fun ωs =>
        (List.finRange T.branch).any (fun j => badJ j (ωs j))
      have hanyBad_le : probEvent stepRandD anyBad ≤ (T.branch : ℚ) * δc := by
        calc
          probEvent stepRandD anyBad
              ≤ ∑ j : Fin T.branch, probEvent (C.dist (T.child x j)) (badJ j) :=
                probEvent_piDist_anyFin_le (fun j => C.dist (T.child x j)) badJ
          _ ≤ ∑ _j : Fin T.branch, δc :=
                Finset.sum_le_sum fun j _ => C.prob_bad_le (T.child x j)
          _ = (T.branch : ℚ) * δc := by simp [Finset.sum_const, nsmul_eq_mul]
      let childBudget : ℚ := ((T.depth x - 1 : Nat) : ℚ) * ((3 / 2 : ℚ) * η + (T.branch : ℚ) * δc)
      have hgood_bound : ∀ ωs, anyBad ωs = false →
          tvDist (K ωs) (T.unifWitness x hc) ≤ (3 / 2 : ℚ) * η + childBudget := by
        intro ωs hok
        have hall : ∀ j : Fin T.branch,
            MultClose η (T.count (T.child x j) : ℚ) (C.est (T.child x j) (ωs j)) := by
          intro j
          have hbf : badJ j (ωs j) = false := by
            by_contra hne
            have hbt : badJ j (ωs j) = true := Bool.eq_true_of_not_eq_false hne
            have hany : anyBad ωs = true := List.any_eq_true.mpr ⟨j, List.mem_finRange j, hbt⟩
            rw [hany] at hok; exact Bool.noConfusion hok
          have hdt : decide (MultClose η (T.count (T.child x j) : ℚ)
              (C.est (T.child x j) (ωs j))) = true := by
            simp only [badJ, Bool.not_eq_false'] at hbf; exact hbf
          exact of_decide_eq_true hdt
        obtain ⟨_, hmult⟩ := normalizedChildDist_multClose T hd hc hη0 hη
          (fun j => C.est (T.child x j) (ωs j)) (fun j => C.est_nonneg (T.child x j) (ωs j)) hall
        have htv_branch : tvDist (normalizedChildDist T.branch_pos
            (fun j => C.est (T.child x j) (ωs j)) (fun j => C.est_nonneg (T.child x j) (ωs j)))
            (T.branchDist x hd hc) ≤ (3 / 2 : ℚ) * η := by
          have := tvDist_le_of_distMultClose hmult
          linarith
        rw [unifWitness_eq_mixDist T hd hc]
        have hmix := tvDist_mixDist_le
          (normalizedChildDist T.branch_pos (fun j => C.est (T.child x j) (ωs j))
            (fun j => C.est_nonneg (T.child x j) (ωs j)))
          (T.branchDist x hd hc)
          (fun j => jvvSampleFromCounter T C k (T.child x j))
          (fun j => if h : 0 < T.count (T.child x j) then T.unifWitness (T.child x j) h else unifDist Witness)
        have hchild_sum :
            ∑ j : Fin T.branch, (T.branchDist x hd hc).p j *
              tvDist (jvvSampleFromCounter T C k (T.child x j))
                (if h : 0 < T.count (T.child x j) then T.unifWitness (T.child x j) h else unifDist Witness) ≤
            childBudget := by
          calc
            ∑ j : Fin T.branch, (T.branchDist x hd hc).p j *
                tvDist (jvvSampleFromCounter T C k (T.child x j))
                  (if h : 0 < T.count (T.child x j) then T.unifWitness (T.child x j) h else unifDist Witness)
                ≤ ∑ j : Fin T.branch, (T.branchDist x hd hc).p j * childBudget := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  by_cases hcc : 0 < T.count (T.child x j)
                  · simp only [hcc, ↓reduceDIte]
                    have hcd : T.depth (T.child x j) < T.depth x := T.child_depth x hd j
                    have hih := ih (T.child x j) (by omega) hcc
                    have hcast : (T.depth (T.child x j) : ℚ) ≤ ((T.depth x - 1 : Nat) : ℚ) :=
                      Nat.cast_le.mpr (by omega)
                    have hle : tvDist (jvvSampleFromCounter T C k (T.child x j))
                        (T.unifWitness (T.child x j) hcc) ≤ childBudget :=
                      le_trans hih (mul_le_mul_of_nonneg_right hcast hstep_nn)
                    exact mul_le_mul_of_nonneg_left hle ((T.branchDist x hd hc).nonneg j)
                  · have hc0 : T.count (T.child x j) = 0 := by omega
                    have hp0 : (T.branchDist x hd hc).p j = 0 := by
                      simp [SelfReducibleTree.branchDist, SelfReducibleTree.branchProb, hc0]
                    simp [hp0]
            _ = (∑ j : Fin T.branch, (T.branchDist x hd hc).p j) * childBudget :=
                  (Finset.sum_mul _ _ _).symm
            _ = childBudget := by rw [(T.branchDist x hd hc).sum_one, one_mul]
        exact le_trans hmix (add_le_add htv_branch hchild_sum)
      -- Average over `ωs` using `tvDist ≤ 1` on bad counter outcomes.
      have hterm_le : ∀ ωs,
          stepRandD.p ωs * tvDist (K ωs) (T.unifWitness x hc) ≤
          stepRandD.p ωs * ((3 / 2 : ℚ) * η + childBudget) +
            (if anyBad ωs = true then stepRandD.p ωs else 0) := by
        intro ωs
        by_cases hb : anyBad ωs = true
        · simp only [hb, ↓reduceIte]
          have h1 : tvDist (K ωs) (T.unifWitness x hc) ≤ 1 := tvDist_le_one _ _
          have hnn : 0 ≤ (3 / 2 : ℚ) * η + childBudget := by
            have : 0 ≤ childBudget := mul_nonneg (Nat.cast_nonneg _) hstep_nn
            linarith
          have hp := stepRandD.nonneg ωs
          nlinarith
        · have hf : anyBad ωs = false := Bool.eq_false_iff.mpr hb
          simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact mul_le_mul_of_nonneg_left (hgood_bound ωs hf) (stepRandD.nonneg ωs)
      calc
        tvDist (mixDist stepRandD K) (T.unifWitness x hc)
            ≤ ∑ ωs, stepRandD.p ωs * tvDist (K ωs) (T.unifWitness x hc) := hconv
        _ ≤ ∑ ωs, (stepRandD.p ωs * ((3 / 2 : ℚ) * η + childBudget) +
              (if anyBad ωs = true then stepRandD.p ωs else 0)) :=
              Finset.sum_le_sum fun ωs _ => hterm_le ωs
        _ = (∑ ωs, stepRandD.p ωs * ((3 / 2 : ℚ) * η + childBudget)) +
              probEvent stepRandD anyBad := Finset.sum_add_distrib
        _ = ((3 / 2 : ℚ) * η + childBudget) + probEvent stepRandD anyBad := by
              rw [← Finset.sum_mul, stepRandD.sum_one, one_mul]
        _ ≤ ((3 / 2 : ℚ) * η + childBudget) + (T.branch : ℚ) * δc := by
              linarith
        _ = (T.depth x : ℚ) * ((3 / 2 : ℚ) * η + (T.branch : ℚ) * δc) := by
              have hsub1 : ((T.depth x - 1 : Nat) : ℚ) = (T.depth x : ℚ) - 1 := by
                rw [Nat.cast_sub hd]; simp
              dsimp only [childBudget]
              rw [hsub1]; ring

/-- **Headline Direction 2 (`jvvSamplerFromCounter`):**
From any `(ε / (4 * d), ε / (2 * b * d))`-approximate counter `C` (`0 < ε ≤ 1`, `1 ≤ d`),
constructs an `AlmostUniformSampler T ε` (`tvDist ≤ (7 / 8) * ε ≤ ε`) making at most `b * d`
counter calls per sample. -/
def jvvSamplerFromCounter [Nonempty Witness] (T : SelfReducibleTree Node Witness)
    {ε : ℚ} (d : Nat) (hd1 : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (C : ApproxCounter T (ε / (4 * (d : ℚ))) (ε / (2 * (T.branch : ℚ) * (d : ℚ))))
    (hdepth : ∀ x, T.depth x ≤ d) : AlmostUniformSampler T ε where
  sample x _ := jvvSampleFromCounter T C d x
  tv_le x hc := by
    have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
    have hb_q : (0 : ℚ) < (T.branch : ℚ) := Nat.cast_pos.mpr T.branch_pos
    have hη0 : 0 ≤ ε / (4 * (d : ℚ)) := by positivity
    have hη : ε / (4 * (d : ℚ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hd1_q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
      nlinarith
    have hδ0 : 0 ≤ ε / (2 * (T.branch : ℚ) * (d : ℚ)) := by positivity
    have htv := jvv_fpras_to_fpaus_tv T C hη0 hη hδ0 d x (hdepth x) hc
    have hdx_q : (T.depth x : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr (hdepth x)
    have hstep_nn : 0 ≤ (3 / 2 : ℚ) * (ε / (4 * (d : ℚ))) +
        (T.branch : ℚ) * (ε / (2 * (T.branch : ℚ) * (d : ℚ))) := by positivity
    have h1 : (T.depth x : ℚ) * ((3 / 2 : ℚ) * (ε / (4 * (d : ℚ))) +
        (T.branch : ℚ) * (ε / (2 * (T.branch : ℚ) * (d : ℚ)))) ≤
        (d : ℚ) * ((3 / 2 : ℚ) * (ε / (4 * (d : ℚ))) +
          (T.branch : ℚ) * (ε / (2 * (T.branch : ℚ) * (d : ℚ)))) :=
      mul_le_mul_of_nonneg_right hdx_q hstep_nn
    have h2 : (d : ℚ) * ((3 / 2 : ℚ) * (ε / (4 * (d : ℚ))) +
        (T.branch : ℚ) * (ε / (2 * (T.branch : ℚ) * (d : ℚ)))) = (7 / 8 : ℚ) * ε := by
      field_simp [ne_of_gt hd_q, ne_of_gt hb_q]; ring
    linarith

/-- Root-to-leaf sampler driven by a deterministic (or conditioned-on-success) approximate count
oracle `detC : Node → ℚ` (`hnn : ∀ y, 0 ≤ detC y`). -/
def jvvDetCounterSample [Nonempty Witness] (T : SelfReducibleTree Node Witness)
    (detC : Node → ℚ) (hnn : ∀ y, 0 ≤ detC y) : (k : Nat) → Node → RatDist Witness
  | 0, x => leafDist T x
  | k + 1, x =>
      if T.depth x = 0 then
        leafDist T x
      else
        mixDist (normalizedChildDist T.branch_pos (fun j => detC (T.child x j))
          (fun j => hnn (T.child x j))) fun j =>
          jvvDetCounterSample T detC hnn k (T.child x j)

/-- Exact pointwise ratio sandwich for `jvvDetCounterSample` under a `(1 ± η)`-accurate counter:
every witness `w` has mass between `((1 - η) / (1 + η)) ^ (depth x)` and
`((1 + η) / (1 - η)) ^ (depth x)` times `(T.unifWitness x hc).p w`. -/
theorem jvvDetCounterSample_pointwise_bounds [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) (detC : Node → ℚ) (hnn : ∀ y, 0 ≤ detC y)
    {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hacc : ∀ y, MultClose η (T.count y : ℚ) (detC y)) :
    ∀ (k : Nat) (x : Node), T.depth x ≤ k → (hc : 0 < T.count x) → ∀ w : Witness,
      ((1 - η) / (1 + η)) ^ (T.depth x) * (T.unifWitness x hc).p w ≤
        (jvvDetCounterSample T detC hnn k x).p w ∧
      (jvvDetCounterSample T detC hnn k x).p w ≤
        ((1 + η) / (1 - η)) ^ (T.depth x) * (T.unifWitness x hc).p w := by
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hlow_nn : 0 ≤ (1 - η) / (1 + η) := div_nonneg (le_of_lt h1m) (le_of_lt h1p)
  have hlow_le1 : (1 - η) / (1 + η) ≤ 1 := (div_le_one h1p).mpr (by linarith)
  have hhi_ge1 : 1 ≤ (1 + η) / (1 - η) := (one_le_div h1m).mpr (by linarith)
  intro k
  induction k with
  | zero =>
    intro x hdk hc w
    have h0 : T.depth x = 0 := by omega
    simp [jvvDetCounterSample, leafDist_eq_unifWitness T h0 hc, h0]
  | succ k ih =>
    intro x hdk hc w
    by_cases h0 : T.depth x = 0
    · simp [jvvDetCounterSample, leafDist_eq_unifWitness T h0 hc, h0]
    · have hd : 0 < T.depth x := by omega
      have hsum_true : (∑ j : Fin T.branch, (T.count (T.child x j) : ℚ)) = (T.count x : ℚ) := by
        rw [← Nat.cast_sum, ← T.count_eq_sum_children hd]
      have hsum_low : (1 - η) * (T.count x : ℚ) ≤ ∑ j : Fin T.branch, detC (T.child x j) := by
        calc
          (1 - η) * (T.count x : ℚ)
              = ∑ j : Fin T.branch, (1 - η) * (T.count (T.child x j) : ℚ) := by
                rw [← Finset.mul_sum, hsum_true]
          _ ≤ ∑ j : Fin T.branch, detC (T.child x j) :=
                Finset.sum_le_sum fun j _ => (hacc (T.child x j)).1
      have hsum_hi : ∑ j : Fin T.branch, detC (T.child x j) ≤ (1 + η) * (T.count x : ℚ) := by
        calc
          ∑ j : Fin T.branch, detC (T.child x j)
              ≤ ∑ j : Fin T.branch, (1 + η) * (T.count (T.child x j) : ℚ) :=
                Finset.sum_le_sum fun j _ => (hacc (T.child x j)).2
          _ = (1 + η) * (T.count x : ℚ) := by rw [← Finset.mul_sum, hsum_true]
      have hcx_pos : (0 : ℚ) < (T.count x : ℚ) := Nat.cast_pos.mpr hc
      have hsum_pos : 0 < ∑ j : Fin T.branch, detC (T.child x j) :=
        lt_of_lt_of_le (mul_pos h1m hcx_pos) hsum_low
      have hstep_bounds : ∀ j : Fin T.branch,
          ((1 - η) / (1 + η)) * T.branchProb x j ≤
            (normalizedChildDist T.branch_pos (fun r => detC (T.child x r))
              (fun r => hnn (T.child x r))).p j ∧
          (normalizedChildDist T.branch_pos (fun r => detC (T.child x r))
              (fun r => hnn (T.child x r))).p j ≤
            ((1 + η) / (1 - η)) * T.branchProb x j := by
        intro j
        simp only [normalizedChildDist, hsum_pos, ↓reduceDIte, SelfReducibleTree.branchProb]
        have hcj_nn : 0 ≤ (T.count (T.child x j) : ℚ) := Nat.cast_nonneg _
        rcases hacc (T.child x j) with ⟨hcL, hcU⟩
        constructor
        · rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1p hcx_pos) hsum_pos]
          have h1 : (1 - η) * (T.count (T.child x j) : ℚ) * (∑ r : Fin T.branch, detC (T.child x r)) ≤
              detC (T.child x j) * ((1 + η) * (T.count x : ℚ)) :=
            mul_le_mul hcL hsum_hi (le_of_lt hsum_pos) (hnn (T.child x j))
          linarith
        · rw [div_mul_div_comm, div_le_div_iff₀ hsum_pos (mul_pos h1m hcx_pos)]
          have h2 : detC (T.child x j) * ((1 - η) * (T.count x : ℚ)) ≤
              (1 + η) * (T.count (T.child x j) : ℚ) * (∑ r : Fin T.branch, detC (T.child x r)) :=
            mul_le_mul hcU hsum_low (le_of_lt (mul_pos h1m hcx_pos)) (mul_nonneg (le_of_lt h1p) hcj_nn)
          linarith
      simp only [jvvDetCounterSample, h0, ↓reduceIte, mixDist_apply]
      rw [unifWitness_eq_mixDist T hd hc]
      simp only [mixDist_apply, SelfReducibleTree.branchDist]
      rw [Finset.mul_sum, Finset.mul_sum]
      constructor
      · refine Finset.sum_le_sum fun j _ => ?_
        by_cases hcc : 0 < T.count (T.child x j)
        · simp only [hcc, ↓reduceDIte]
          have hcd : T.depth (T.child x j) < T.depth x := T.child_depth x hd j
          have hih_l := (ih (T.child x j) (by omega) hcc w).1
          have hpow_le : ((1 - η) / (1 + η)) ^ (T.depth x - 1) ≤
              ((1 - η) / (1 + η)) ^ (T.depth (T.child x j)) :=
            pow_le_pow_of_le_one hlow_nn hlow_le1 (by omega)
          have hchild_l : ((1 - η) / (1 + η)) ^ (T.depth x - 1) * (T.unifWitness (T.child x j) hcc).p w ≤
              (jvvDetCounterSample T detC hnn k (T.child x j)).p w :=
            le_trans (mul_le_mul_of_nonneg_right hpow_le ((T.unifWitness (T.child x j) hcc).nonneg w)) hih_l
          have hpow_split : ((1 - η) / (1 + η)) ^ (T.depth x) =
              ((1 - η) / (1 + η)) * ((1 - η) / (1 + η)) ^ (T.depth x - 1) := by
            rw [mul_comm, ← pow_succ]; congr 1; omega
          rw [hpow_split]
          calc
            ((1 - η) / (1 + η)) * ((1 - η) / (1 + η)) ^ (T.depth x - 1) *
                (T.branchProb x j * (T.unifWitness (T.child x j) hcc).p w)
                = (((1 - η) / (1 + η)) * T.branchProb x j) *
                    (((1 - η) / (1 + η)) ^ (T.depth x - 1) * (T.unifWitness (T.child x j) hcc).p w) := by
                  ring
            _ ≤ (normalizedChildDist T.branch_pos (fun r => detC (T.child x r))
                  (fun r => hnn (T.child x r))).p j *
                  (jvvDetCounterSample T detC hnn k (T.child x j)).p w :=
                  mul_le_mul (hstep_bounds j).1 hchild_l
                    (mul_nonneg (pow_nonneg hlow_nn _) ((T.unifWitness (T.child x j) hcc).nonneg w))
                    ((normalizedChildDist T.branch_pos _ _).nonneg j)
        · have hc0 : T.count (T.child x j) = 0 := by omega
          have hp0 : T.branchProb x j = 0 := by simp [SelfReducibleTree.branchProb, hc0]
          simp only [hp0, zero_mul, mul_zero]
          exact mul_nonneg ((normalizedChildDist T.branch_pos _ _).nonneg j)
            ((jvvDetCounterSample T detC hnn k (T.child x j)).nonneg w)
      · refine Finset.sum_le_sum fun j _ => ?_
        by_cases hcc : 0 < T.count (T.child x j)
        · simp only [hcc, ↓reduceDIte]
          have hcd : T.depth (T.child x j) < T.depth x := T.child_depth x hd j
          have hih_u := (ih (T.child x j) (by omega) hcc w).2
          have hpow_le : ((1 + η) / (1 - η)) ^ (T.depth (T.child x j)) ≤
              ((1 + η) / (1 - η)) ^ (T.depth x - 1) :=
            pow_le_pow_right₀ hhi_ge1 (by omega)
          have hchild_u : (jvvDetCounterSample T detC hnn k (T.child x j)).p w ≤
              ((1 + η) / (1 - η)) ^ (T.depth x - 1) * (T.unifWitness (T.child x j) hcc).p w :=
            le_trans hih_u (mul_le_mul_of_nonneg_right hpow_le ((T.unifWitness (T.child x j) hcc).nonneg w))
          have hpow_split : ((1 + η) / (1 - η)) ^ (T.depth x) =
              ((1 + η) / (1 - η)) * ((1 + η) / (1 - η)) ^ (T.depth x - 1) := by
            rw [mul_comm, ← pow_succ]; congr 1; omega
          rw [hpow_split]
          calc
            (normalizedChildDist T.branch_pos (fun r => detC (T.child x r))
                (fun r => hnn (T.child x r))).p j *
                (jvvDetCounterSample T detC hnn k (T.child x j)).p w
                ≤ (((1 + η) / (1 - η)) * T.branchProb x j) *
                    (((1 + η) / (1 - η)) ^ (T.depth x - 1) * (T.unifWitness (T.child x j) hcc).p w) :=
                  mul_le_mul (hstep_bounds j).2 hchild_u
                    ((jvvDetCounterSample T detC hnn k (T.child x j)).nonneg w)
                    (mul_nonneg (by positivity) (T.branchProb_nonneg x j))
            _ = ((1 + η) / (1 - η)) * ((1 + η) / (1 - η)) ^ (T.depth x - 1) *
                  (T.branchProb x j * (T.unifWitness (T.child x j) hcc).p w) := by ring
        · have hc0 : T.count (T.child x j) = 0 := by omega
          have hp0 : T.branchProb x j = 0 := by simp [SelfReducibleTree.branchProb, hc0]
          have hdet0 : detC (T.child x j) = 0 := by
            have := hacc (T.child x j); rw [hc0, Nat.cast_zero, multClose_zero_iff] at this; exact this
          have hnorm0 : (normalizedChildDist T.branch_pos (fun r => detC (T.child x r))
              (fun r => hnn (T.child x r))).p j = 0 := by
            simp [normalizedChildDist, hsum_pos, hdet0]
          simp [hp0, hnorm0]

/-- **Direction 2 Pointwise Multiplicative Closeness (`jvv_fpras_to_fpaus_multClose`):**
At `η = ε / (4 * d)` (`0 < ε ≤ 1`, `1 ≤ d`), whenever the approximate counter succeeds across
the tree, `jvvDetCounterSample` satisfies exact multiplicative closeness `DistMultClose ε`
to `T.unifWitness x hc` (and hence `tvDist ≤ ε / 2 ≤ ε`). -/
theorem jvv_fpras_to_fpaus_multClose [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) (detC : Node → ℚ) (hnn : ∀ y, 0 ≤ detC y)
    {ε : ℚ} (d : Nat) (hd1 : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hacc : ∀ y, MultClose (ε / (4 * (d : ℚ))) (T.count y : ℚ) (detC y))
    (x : Node) (hdx : T.depth x ≤ d) (hc : 0 < T.count x) :
    DistMultClose ε (jvvDetCounterSample T detC hnn d x) (T.unifWitness x hc) ∧
      tvDist (jvvDetCounterSample T detC hnn d x) (T.unifWitness x hc) ≤ ε / 2 := by
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd1_q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
  set η := ε / (4 * (d : ℚ))
  have hη0 : 0 ≤ η := by positivity
  have hdη : (d : ℚ) * η = ε / 4 := by dsimp only [η]; field_simp [ne_of_gt hd_q]
  have hη1 : η < 1 := by
    have : η ≤ 1 / 4 := by
      dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h1m_pos : 0 < 1 - η := by linarith
  have h1p_pos : 0 < 1 + η := by linarith
  have hlow_d : 1 - ε ≤ ((1 - η) / (1 + η)) ^ d := by
    rw [div_pow]
    have hnum : 1 - ε / 4 ≤ (1 - η) ^ d := by
      have := one_sub_pow_ge (le_of_lt hη1) d; linarith
    have hden : (1 + η) ^ d ≤ 1 / (1 - ε / 4) := by
      have := one_add_pow_le_inv hη0 d (by linarith); rwa [hdη] at this
    have hdiv : (1 - ε / 4) / (1 / (1 - ε / 4)) ≤ (1 - η) ^ d / (1 + η) ^ d := by
      have h1 : (1 - ε / 4) * (1 + η) ^ d ≤ (1 - η) ^ d * (1 / (1 - ε / 4)) := by
        have hstep1 : (1 - ε / 4) * (1 + η) ^ d ≤ (1 - ε / 4) * (1 / (1 - ε / 4)) :=
          mul_le_mul_of_nonneg_left hden (by linarith)
        have hstep2 : (1 - ε / 4) * (1 / (1 - ε / 4)) = 1 :=
          mul_one_div_cancel (by linarith)
        have hstep3 : 1 ≤ (1 - η) ^ d * (1 / (1 - ε / 4)) := by
          have := mul_le_mul_of_nonneg_right hnum (show (0 : ℚ) ≤ 1 / (1 - ε / 4) by
            exact one_div_nonneg.mpr (by linarith))
          linarith
        linarith
      exact (div_le_div_iff₀ (one_div_pos.mpr (by linarith)) (pow_pos h1p_pos d)).mpr h1
    have hsimp : (1 - ε / 4) / (1 / (1 - ε / 4)) = (1 - ε / 4) ^ 2 := by
      field_simp [show (1 - ε / 4 : ℚ) ≠ 0 by linarith]
    have hquad : 1 - ε ≤ (1 - ε / 4) ^ 2 := by nlinarith
    linarith
  have hhi_d : ((1 + η) / (1 - η)) ^ d ≤ 1 + ε := by
    rw [div_pow]
    have hnum : (1 + η) ^ d ≤ 1 / (1 - ε / 4) := by
      have := one_add_pow_le_inv hη0 d (by linarith); rwa [hdη] at this
    have hden : 1 - ε / 4 ≤ (1 - η) ^ d := by
      have := one_sub_pow_ge (le_of_lt hη1) d; linarith
    have hdiv : (1 + η) ^ d / (1 - η) ^ d ≤ (1 / (1 - ε / 4)) / (1 - ε / 4) := by
      exact div_le_div₀ (one_div_nonneg.mpr (by linarith)) hnum (by linarith) hden
    have hsimp : (1 / (1 - ε / 4)) / (1 - ε / 4) = 1 / (1 - ε / 4) ^ 2 := by
      rw [div_div, sq]
    have hquad : 1 / (1 - ε / 4) ^ 2 ≤ 1 + ε := by
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
      have hfactor : (1 + ε) * (1 - ε / 4) ^ 2 - 1 =
          (ε / 16) * ((1 - ε) * (8 - ε) + 2 * ε) := by ring
      have hnn : 0 ≤ (ε / 16) * ((1 - ε) * (8 - ε) + 2 * ε) := by
        refine mul_nonneg (by positivity) ?_
        have h1 : 0 ≤ (1 - ε) * (8 - ε) := mul_nonneg (by linarith) (by linarith)
        linarith
      linarith
    linarith
  have hmult : DistMultClose ε (jvvDetCounterSample T detC hnn d x) (T.unifWitness x hc) := by
    intro w
    obtain ⟨hl, hu⟩ := jvvDetCounterSample_pointwise_bounds T detC hnn hη0 hη1 hacc d x hdx hc w
    have hp_nn : 0 ≤ (T.unifWitness x hc).p w := (T.unifWitness x hc).nonneg w
    have hlow_mono : ((1 - η) / (1 + η)) ^ d ≤ ((1 - η) / (1 + η)) ^ (T.depth x) :=
      pow_le_pow_of_le_one (div_nonneg (le_of_lt h1m_pos) (le_of_lt h1p_pos))
        ((div_le_one h1p_pos).mpr (by linarith)) hdx
    have hhi_mono : ((1 + η) / (1 - η)) ^ (T.depth x) ≤ ((1 + η) / (1 - η)) ^ d :=
      pow_le_pow_right₀ ((one_le_div h1m_pos).mpr (by linarith)) hdx
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right (le_trans hlow_d hlow_mono) hp_nn) hl
    · exact le_trans hu (mul_le_mul_of_nonneg_right (le_trans hhi_mono hhi_d) hp_nn)
  exact ⟨hmult, tvDist_le_of_distMultClose hmult⟩

end SampleFromCounter

/-! ## Section 2: Unified JVV (1986) Counting–Sampling Equivalence Theorem -/

section EquivalenceTheorem

/-- **Quantitative JVV (1986) Counting–Sampling Equivalence (`jvv86_quantitative_count_sample_equiv`):**
For every self-reducible tree `T` with depth at most `d ≥ 1`, branching `b = T.branch`, and
nonempty nodes, and every `0 < ε ≤ 1`, `0 < δ`:
1. Any `AlmostUniformSampler T (ε / (512 * b * d ^ 2))` compiles to an `ApproxCounter T ε δ`
   using at most `(2 * medianAmplifyHalfRounds δ + 1) * polyPathTotalCalls b d ε`
   (`O(b * d^3 / ε^2 * log(1 / δ))`) sampler calls.
2. Any `ApproxCounter T (ε / (4 * d)) (ε / (2 * b * d))` compiles to an `AlmostUniformSampler T ε`
   using at most `b * d` counter calls per sample. -/
theorem jvv86_quantitative_count_sample_equiv {Node Witness : Type}
    [Fintype Witness] [DecidableEq Witness] [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) (d : Nat) (hd1 : 1 ≤ d)
    (hdepth : ∀ x, T.depth x ≤ d) (hnonempty : ∀ x, 0 < T.count x)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    (Nonempty (AlmostUniformSampler T (ε / (512 * (T.branch : ℚ) * (d : ℚ) ^ 2))) →
      Nonempty (ApproxCounter T ε δ)) ∧
    (Nonempty (ApproxCounter T (ε / (4 * (d : ℚ))) (ε / (2 * (T.branch : ℚ) * (d : ℚ)))) →
      Nonempty (AlmostUniformSampler T ε)) := by
  constructor
  · rintro ⟨S⟩
    exact ⟨jvv86_fpaus_to_fpras T S d hd1 hε0 hε1 hδ (by positivity) le_rfl hdepth hnonempty⟩
  · rintro ⟨C⟩
    exact ⟨jvvSamplerFromCounter T d hd1 hε0 hε1 C hdepth⟩

/-- A complexity-bounded family of randomized counters/samplers over a `PolyBalancedSelfReducible`
relation `R` that is closed under the two explicit JVV (1986) polynomial-overhead black-box
reductions (`jvv86_fpaus_to_fpras` and `jvvSamplerFromCounter`). -/
structure JVVPolyReductionModel (R : PolyBalancedSelfReducible)
    (hnonemptyW : ∀ x, Nonempty (R.Witness x))
    (hdepthAll : ∀ x y,
      @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) y ≤
        R.depthBound.eval (R.size x) + 1)
    (hnonemptyAll : ∀ x y,
      0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
        (R.tree x) y) where
  -- Predicate classifying which `(ε, δ)`-approximate counters on instance `x` are efficiently
  -- realizable within a polynomial time/query bound `P`.
  EfficientCounter : (x : R.Inst) → (ε δ : ℚ) →
    @ApproxCounter (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) ε δ →
    PolyBound → Prop
  -- Predicate classifying which `ε`-almost-uniform samplers on instance `x` are efficiently
  -- realizable within a polynomial time/query bound `P`.
  EfficientSampler : (x : R.Inst) → (ε : ℚ) →
    @AlmostUniformSampler (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) ε →
    PolyBound → Prop
  -- Closure under Direction 1 (`jvv86_fpaus_to_fpras`, `O(b * d^3 / ε^2 * log(1 / δ))` calls).
  closed_fpaus_to_fpras :
    ∀ P : PolyBound, ∃ Q : PolyBound,
      ∀ (x : R.Inst) (ε δ : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ),
        let d := R.depthBound.eval (R.size x) + 1
        let b := @SelfReducibleTree.branch (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
          (R.tree x)
        let ε' := ε / (512 * (b : ℚ) * (d : ℚ) ^ 2)
        ∀ (S : @AlmostUniformSampler (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) ε'),
          EfficientSampler x ε' S P →
          EfficientCounter x ε δ
            (@jvv86_fpaus_to_fpras (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
              (hnonemptyW x) (R.tree x) ε ε' δ S d (by omega) hε0 hε1 hδ
              (div_nonneg (le_of_lt hε0) (by positivity))
              le_rfl (hdepthAll x) (hnonemptyAll x)) Q
  -- Closure under Direction 2 (`jvvSamplerFromCounter`, `b * d` calls).
  closed_fpras_to_fpaus :
    ∀ P : PolyBound, ∃ Q : PolyBound,
      ∀ (x : R.Inst) (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1),
        let d := R.depthBound.eval (R.size x) + 1
        let b := @SelfReducibleTree.branch (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
          (R.tree x)
        let η := ε / (4 * (d : ℚ))
        let δc := ε / (2 * (b : ℚ) * (d : ℚ))
        ∀ (C : @ApproxCounter (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) η δc),
          EfficientCounter x η δc C P →
          EfficientSampler x ε
            (@jvvSamplerFromCounter (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
              (hnonemptyW x) (R.tree x) ε d (by omega) hε0 hε1 C (hdepthAll x)) Q

/-- `R` admits an `FPRAS` in resource model `M`. -/
def HasFPRAS {R : PolyBalancedSelfReducible}
    {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
    {hdepthAll : ∀ x y,
      @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) y ≤
        R.depthBound.eval (R.size x) + 1}
    {hnonemptyAll : ∀ x y,
      0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
        (R.tree x) y}
    (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll) : Prop :=
  ∃ P : PolyBound, ∀ (x : R.Inst) (ε δ : ℚ), 0 < ε → ε ≤ 1 → 0 < δ →
    ∃ C : @ApproxCounter (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) ε δ,
      M.EfficientCounter x ε δ C P

/-- `R` admits an `FPAUS` in resource model `M`. -/
def HasFPAUS {R : PolyBalancedSelfReducible}
    {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
    {hdepthAll : ∀ x y,
      @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) y ≤
        R.depthBound.eval (R.size x) + 1}
    {hnonemptyAll : ∀ x y,
      0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
        (R.tree x) y}
    (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll) : Prop :=
  ∃ P : PolyBound, ∀ (x : R.Inst) (ε : ℚ), 0 < ε → ε ≤ 1 →
    ∃ S : @AlmostUniformSampler (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) ε,
      M.EfficientSampler x ε S P

/-- **Unified JVV (1986) Counting–Sampling Equivalence Theorem (`jvv86_count_sample_equiv`):**
For every polynomially balanced self-reducible combinatorial relation `R` and every
polynomial-reduction-closed resource model `M`, `HasFPRAS M R ↔ HasFPAUS M R`. -/
theorem jvv86_count_sample_equiv {R : PolyBalancedSelfReducible}
    {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
    {hdepthAll : ∀ x y,
      @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) y ≤
        R.depthBound.eval (R.size x) + 1}
    {hnonemptyAll : ∀ x y,
      0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
        (R.tree x) y}
    (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll) :
    HasFPRAS M ↔ HasFPAUS M := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨Q, hQ⟩ := M.closed_fpras_to_fpaus P
    refine ⟨Q, fun x ε hε0 hε1 => ?_⟩
    let d := R.depthBound.eval (R.size x) + 1
    let b := @SelfReducibleTree.branch (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
      (R.tree x)
    have hb_pos_nat : 0 < b :=
      @SelfReducibleTree.branch_pos (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x)
    have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos_nat
    have hη0 : 0 < ε / (4 * (d : ℚ)) := by positivity
    have hη1 : ε / (4 * (d : ℚ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 1 ≤ d by omega)
      nlinarith
    have hδ0 : 0 < ε / (2 * (b : ℚ) * (d : ℚ)) := by positivity
    obtain ⟨C, hC⟩ := hP x _ _ hη0 hη1 hδ0
    exact ⟨_, hQ x ε hε0 hε1 C hC⟩
  · rintro ⟨P, hP⟩
    obtain ⟨Q, hQ⟩ := M.closed_fpaus_to_fpras P
    refine ⟨Q, fun x ε δ hε0 hε1 hδ => ?_⟩
    let d := R.depthBound.eval (R.size x) + 1
    let b := @SelfReducibleTree.branch (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
      (R.tree x)
    have hb_pos_nat : 0 < b :=
      @SelfReducibleTree.branch_pos (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x)
    have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos_nat
    have hε'0 : 0 < ε / (512 * (b : ℚ) * (d : ℚ) ^ 2) := by positivity
    have hε'1 : ε / (512 * (b : ℚ) * (d : ℚ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hb1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb_pos_nat
      have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 1 ≤ d by omega)
      have hd2 : (1 : ℚ) ≤ (d : ℚ) ^ 2 := by nlinarith
      nlinarith
    obtain ⟨S, hS⟩ := hP x _ hε'0 hε'1
    exact ⟨_, hQ x ε δ hε0 hε1 hδ S hS⟩

end EquivalenceTheorem

/-! ## Section 3: Exact Uniform Generation via `#P` Oracles & Rejection Sampling (JVV86 Section 3) -/

section ExactRejectionSampling

variable {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]

/-- **Exact `#P` Oracle Upgrade (`exactCounter_gives_exactUniform`):**
Given an exact `#P` counting oracle `detC y = T.count y`, the root-to-leaf walk
`jvvDetCounterSample` produces the exact uniform distribution `T.unifWitness x hc` (`tvDist = 0`)
in at most `b * d` oracle calls. -/
theorem exactCounter_gives_exactUniform [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) (k : Nat) (x : Node)
    (hdx : T.depth x ≤ k) (hc : 0 < T.count x) :
    jvvDetCounterSample T (fun y => (T.count y : ℚ)) (fun _ => Nat.cast_nonneg _) k x =
      T.unifWitness x hc ∧
    tvDist (jvvDetCounterSample T (fun y => (T.count y : ℚ)) (fun _ => Nat.cast_nonneg _) k x)
      (T.unifWitness x hc) = 0 := by
  have hacc : ∀ y, MultClose 0 (T.count y : ℚ) (T.count y : ℚ) :=
    fun y => multClose_refl le_rfl (Nat.cast_nonneg _)
  have heq : jvvDetCounterSample T (fun y => (T.count y : ℚ)) (fun _ => Nat.cast_nonneg _) k x =
      T.unifWitness x hc := by
    ext w
    obtain ⟨hl, hu⟩ := jvvDetCounterSample_pointwise_bounds T (fun y => (T.count y : ℚ))
      (fun _ => Nat.cast_nonneg _) le_rfl (by norm_num) hacc k x hdx hc w
    simp only [sub_zero, add_zero, div_one, one_pow, one_mul] at hl hu
    linarith
  exact ⟨heq, by rw [heq, tvDist_self]⟩

/-- Total acceptance probability `∑ w, Q.p w * acc w` of a rejection sampler with proposal `Q` and
acceptance probability `acc : Witness → ℚ`. -/
def acceptProb {α : Type} [Fintype α] (Q : RatDist α) (acc : α → ℚ) : ℚ :=
  ∑ w : α, Q.p w * acc w

/-- Conditional output distribution of a rejection sampler given acceptance (`0 < acceptProb Q acc`). -/
def condAcceptDist {α : Type} [Fintype α] (Q : RatDist α) (acc : α → ℚ)
    (hacc0 : ∀ w, 0 ≤ acc w) (hpos : 0 < acceptProb Q acc) : RatDist α where
  p w := Q.p w * acc w / acceptProb Q acc
  nonneg w := div_nonneg (mul_nonneg (Q.nonneg w) (hacc0 w)) (le_of_lt hpos)
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hpos)

/-- **Exact Rejection-Sampling Theorem (`rejection_sampling_exact_uniform`, JVV86 Section 3):**
If `Q.p w * acc w = c` (constant `c > 0`) for every `w ∈ S` and `0` outside `S`, then
`acceptProb Q acc = c * S.card > 0` and conditioned on acceptance the output distribution is
EXACTLY `unifOn S hS` (`tvDist = 0`). -/
theorem rejection_sampling_exact_uniform {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (Q : RatDist α) (acc : α → ℚ)
    (hacc0 : ∀ w, 0 ≤ acc w) {c : ℚ} (hc : 0 < c)
    (hconst : ∀ w, Q.p w * acc w = if w ∈ S then c else 0) :
    acceptProb Q acc = c * (S.card : ℚ) ∧
      ∃ hpos : 0 < acceptProb Q acc,
        condAcceptDist Q acc hacc0 hpos = unifOn S hS ∧
        tvDist (condAcceptDist Q acc hacc0 hpos) (unifOn S hS) = 0 := by
  have hcard_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hacc_eq : acceptProb Q acc = c * (S.card : ℚ) := by
    unfold acceptProb
    simp_rw [hconst, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun w : α => w ∈ S) = S := by ext w; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpos : 0 < acceptProb Q acc := by rw [hacc_eq]; exact mul_pos hc hcard_pos
  refine ⟨hacc_eq, hpos, ?_, ?_⟩
  · ext w
    simp only [condAcceptDist, unifOn, hconst, hacc_eq]
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte]
      field_simp [ne_of_gt hc, ne_of_gt hcard_pos]
    · simp [hw]
  · have heq : condAcceptDist Q acc hacc0 hpos = unifOn S hS := by
      ext w
      simp only [condAcceptDist, unifOn, hconst, hacc_eq]
      by_cases hw : w ∈ S
      · simp only [hw, ↓reduceIte]
        field_simp [ne_of_gt hc, ne_of_gt hcard_pos]
      · simp [hw]
    rw [heq, tvDist_self]

/-- **Multiplicative-to-Exact Uniform Rejection Upgrade (`multUniform_rejection_exact_uniform`):**
Given any multiplicative `ε`-uniform proposal `Q` on nonempty `S` (`0 ≤ ε < 1`), rejection with
acceptance probability `acc w = ((1 - ε) / |S|) / Q.p w` on `S`:
1. is a valid probability (`0 ≤ acc w ≤ 1`),
2. achieves exact total acceptance probability `acceptProb Q acc = 1 - ε` (hence failing `k`
   independent rounds with probability `(1 - acceptProb Q acc) ^ k = ε ^ k`), and
3. outputs the **exact** uniform distribution `unifOn S hS` (`tvDist = 0`) conditioned on acceptance. -/
theorem multUniform_rejection_exact_uniform {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (Q : RatDist α) {ε : ℚ}
    (hε1 : ε < 1) (hmult : DistMultClose ε Q (unifOn S hS)) :
    let acc : α → ℚ := fun w => if w ∈ S then ((1 - ε) / (S.card : ℚ)) / Q.p w else 0
    (∀ w, 0 ≤ acc w ∧ acc w ≤ 1) ∧
    acceptProb Q acc = 1 - ε ∧
    (∀ k : Nat, (1 - acceptProb Q acc) ^ k = ε ^ k) ∧
    ∃ hpos : 0 < acceptProb Q acc,
      condAcceptDist Q acc (fun w => by
        dsimp only [acc]
        split_ifs
        · exact div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Q.nonneg w)
        · exact le_rfl) hpos = unifOn S hS := by
  intro acc
  have hcard_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have h1m : 0 < 1 - ε := by linarith
  have hQp_ge : ∀ w ∈ S, (1 - ε) / (S.card : ℚ) ≤ Q.p w := fun w hw => by
    have h := (hmult w).1
    simp only [unifOn_apply, hw, ↓reduceIte] at h
    rwa [← div_eq_mul_inv] at h
  have hQp_pos : ∀ w ∈ S, 0 < Q.p w := fun w hw =>
    lt_of_lt_of_le (div_pos h1m hcard_pos) (hQp_ge w hw)
  have hacc_bounds : ∀ w, 0 ≤ acc w ∧ acc w ≤ 1 := fun w => by
    dsimp only [acc]
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte]
      have hqp := hQp_pos w hw
      exact ⟨div_nonneg (div_nonneg (le_of_lt h1m) (le_of_lt hcard_pos)) (le_of_lt hqp),
        (div_le_one hqp).mpr (hQp_ge w hw)⟩
    · simp [hw]
  have hconst : ∀ w, Q.p w * acc w = if w ∈ S then (1 - ε) / (S.card : ℚ) else 0 := fun w => by
    dsimp only [acc]
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte]
      field_simp [ne_of_gt (hQp_pos w hw)]
    · simp [hw]
  obtain ⟨hacc_eq, hpos, heq, _⟩ := rejection_sampling_exact_uniform S hS Q acc
    (fun w => (hacc_bounds w).1) (div_pos h1m hcard_pos) hconst
  have hacc_1m : acceptProb Q acc = 1 - ε := by
    rw [hacc_eq]; field_simp [ne_of_gt hcard_pos]
  refine ⟨hacc_bounds, hacc_1m, fun k => ?_, hpos, heq⟩
  rw [hacc_1m, show 1 - (1 - ε) = ε by ring]

end ExactRejectionSampling

/-! ## Section 4: Concrete Non-Vacuity Witnesses and Heavy-Child Sharpness Counterexample -/

section ConcreteWitnesses

/-- Predicate testing whether `f : Fin 3 → Fin 3` is a perfect matching (bijection) of `K_{3, 3}`. -/
def isMatchingK33 (f : Fin 3 → Fin 3) : Bool :=
  (f 0 != f 1) && (f 0 != f 2) && (f 1 != f 2)

/-- Prefix compatibility predicate for partial matchings `p : List (Fin 3)` of `K_{3, 3}`. -/
def matchesPrefixK33 (p : List (Fin 3)) (f : Fin 3 → Fin 3) : Bool :=
  (match p[0]? with | none => true | some y => f 0 == y) &&
  (match p[1]? with | none => true | some y => f 1 == y) &&
  (match p[2]? with | none => true | some y => f 2 == y)

/-- Decidable witness set for partial matching prefix `p` in `K_{3, 3}`. -/
def k33Witnesses (p : List (Fin 3)) : Finset (Fin 3 → Fin 3) :=
  if p.length ≤ 3 then
    Finset.univ.filter (fun f => isMatchingK33 f && matchesPrefixK33 p f)
  else ∅

/-- Decidable `O(1)` leaf witness decider for `K_{3, 3}` prefixes. -/
def k33LeafWitness (p : List (Fin 3)) : Option (Fin 3 → Fin 3) :=
  if p.length = 3 then
    let f : Fin 3 → Fin 3 := fun i => p.getD i.1 0
    if isMatchingK33 f then some f else none
  else none

/-- Concrete self-reducible tree for **Perfect Matchings in `K_{3, 3}`**:
depth `3`, branching `3`, `6` total matchings (`3! = 6`). -/
def k33MatchingTree : SelfReducibleTree (List (Fin 3)) (Fin 3 → Fin 3) where
  branch := 3
  branch_pos := by omega
  depth p := 3 - p.length
  witnesses := k33Witnesses
  leafWitness := k33LeafWitness
  child p j := p ++ [j]
  leaf_spec := by
    intro p hleaf
    have hge : 3 ≤ p.length := by omega
    by_cases h3 : p.length = 3
    · rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h3
      unfold k33Witnesses k33LeafWitness
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, le_refl, ↓reduceIte]
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Option.mem_toFinset]
      have hmatch : matchesPrefixK33 [a, b, c] f = true ↔
          f = fun i : Fin 3 => [a, b, c].getD i.1 0 := by
        constructor
        · intro hm
          funext i
          simp only [matchesPrefixK33, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Bool.and_eq_true, beq_iff_eq] at hm
          fin_cases i <;> simp [hm.1.1, hm.1.2, hm.2]
        · intro heq
          subst heq
          simp [matchesPrefixK33]
      by_cases his : isMatchingK33 (fun i : Fin 3 => [a, b, c].getD i.1 0) = true
      · simp only [his, ↓reduceIte, Option.mem_def, Option.some.injEq]
        constructor
        · rintro ⟨_, hm⟩; exact (hmatch.mp hm).symm
        · intro heq; subst heq; exact ⟨his, hmatch.mpr rfl⟩
      · simp only [his, ↓reduceIte, Option.mem_def, reduceCtorEq, iff_false]
        rintro ⟨hf, hm⟩
        rw [hmatch.mp hm] at hf
        exact his hf
    · have hgt : ¬(p.length ≤ 3) := by omega
      simp [k33Witnesses, k33LeafWitness, h3, hgt]
  child_depth := by
    intro p hd j
    simp only [List.length_append, List.length_singleton]
    omega
  child_disjoint := by
    intro p hd j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro f h1 h2
    have hlt : p.length < 3 := by omega
    unfold k33Witnesses at h1 h2
    have hle : (p ++ [j₁]).length ≤ 3 := by simp; omega
    have hle2 : (p ++ [j₂]).length ≤ 3 := by simp; omega
    simp only [hle, hle2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true] at h1 h2
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · simp only [List.nil_append, matchesPrefixK33, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Bool.and_true, beq_iff_eq] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    · simp only [List.cons_append, List.nil_append, matchesPrefixK33, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Bool.and_true, Bool.and_eq_true,
        beq_iff_eq] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
    · simp only [List.cons_append, List.nil_append, matchesPrefixK33, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Bool.and_eq_true, beq_iff_eq] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
    · exfalso; simp at hlt; omega
  child_biUnion := by
    intro p hd
    have hlt : p.length < 3 := by omega
    ext f
    unfold k33Witnesses
    have hle : p.length ≤ 3 := by omega
    have hle_c : ∀ j : Fin 3, (p ++ [j]).length ≤ 3 := fun j => by simp; omega
    simp only [hle, hle_c, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Bool.and_eq_true]
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · constructor
      · rintro ⟨hm, _⟩
        exact ⟨f 0, hm, by simp [matchesPrefixK33]⟩
      · rintro ⟨j, hm, _⟩
        exact ⟨hm, by simp [matchesPrefixK33]⟩
    · constructor
      · rintro ⟨hm, hp⟩
        refine ⟨f 1, hm, ?_⟩
        simp only [matchesPrefixK33, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Bool.and_true, beq_iff_eq] at hp
        simp [matchesPrefixK33, hp]
      · rintro ⟨j, hm, hp⟩
        simp only [List.cons_append, List.nil_append, matchesPrefixK33, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.getElem?_nil, Bool.and_true, Bool.and_eq_true,
          beq_iff_eq] at hp
        exact ⟨hm, by simp [matchesPrefixK33, hp.1]⟩
    · constructor
      · rintro ⟨hm, hp⟩
        refine ⟨f 2, hm, ?_⟩
        simp only [matchesPrefixK33, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hp
        simp [matchesPrefixK33, hp.1, hp.2]
      · rintro ⟨j, hm, hp⟩
        simp only [List.cons_append, List.nil_append, matchesPrefixK33, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.getElem?_nil, Bool.and_eq_true, beq_iff_eq] at hp
        exact ⟨hm, by simp [matchesPrefixK33, hp.1.1, hp.1.2]⟩
    · exfalso; simp at hlt; omega

/-- **Verified `K_{3, 3}` Perfect-Matching Witness:** `|W(root)| = 6`, branch ratios along the
identity matching path `[0, 1, 2]` are `(1 / 3, 1 / 2, 1)`, and the telescoping reciprocal
product equals `3 * 2 * 1 = 6`. -/
theorem k33MatchingTree_verified :
    let j0 : Fin k33MatchingTree.branch := ⟨0, by decide⟩
    let j1 : Fin k33MatchingTree.branch := ⟨1, by decide⟩
    let j2 : Fin k33MatchingTree.branch := ⟨2, by decide⟩
    k33MatchingTree.count [] = 6 ∧
    k33MatchingTree.branchProb [] j0 = 1 / 3 ∧
    k33MatchingTree.branchProb [0] j1 = 1 / 2 ∧
    k33MatchingTree.branchProb [0, 1] j2 = 1 ∧
    k33MatchingTree.ValidWitnessPath [] [j0, j1, j2] ∧
    k33MatchingTree.pathInvBranchProd [] [j0, j1, j2] = 6 := by
  intro j0 j1 j2
  have hc0 : k33MatchingTree.count [] = 6 := by decide
  have hc1 : k33MatchingTree.count [0] = 2 := by decide
  have hc2 : k33MatchingTree.count [0, 1] = 1 := by decide
  have hc3 : k33MatchingTree.count [0, 1, 2] = 1 := by decide
  have hval : k33MatchingTree.ValidWitnessPath [] [j0, j1, j2] := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, hc3⟩
  have hbp0 : k33MatchingTree.branchProb [] j0 = 1 / 3 := by
    change (k33MatchingTree.count [0] : ℚ) / (k33MatchingTree.count [] : ℚ) = 1 / 3
    rw [hc1, hc0]; norm_num
  have hbp1 : k33MatchingTree.branchProb [0] j1 = 1 / 2 := by
    change (k33MatchingTree.count [0, 1] : ℚ) / (k33MatchingTree.count [0] : ℚ) = 1 / 2
    rw [hc2, hc1]; norm_num
  have hbp2 : k33MatchingTree.branchProb [0, 1] j2 = 1 := by
    change (k33MatchingTree.count [0, 1, 2] : ℚ) / (k33MatchingTree.count [0, 1] : ℚ) = 1
    rw [hc3, hc2]; norm_num
  have htel := k33MatchingTree.telescoping_count_eq_prod_inv [] [j0, j1, j2] hval
  rw [hc0] at htel
  exact ⟨hc0, hbp0, hbp1, hbp2, hval, htel.symm⟩

/-- Predicate testing whether `s : Fin 4 → Bool` is an independent set of the 4-cycle `C_4`. -/
def isIndSetC4 (s : Fin 4 → Bool) : Bool :=
  !(s 0 && s 1) && !(s 1 && s 2) && !(s 2 && s 3) && !(s 3 && s 0)

/-- Prefix compatibility predicate for partial vertex-inclusion vectors `p : List Bool` on `C_4`. -/
def matchesPrefixC4 (p : List Bool) (s : Fin 4 → Bool) : Bool :=
  (match p[0]? with | none => true | some b => s 0 == b) &&
  (match p[1]? with | none => true | some b => s 1 == b) &&
  (match p[2]? with | none => true | some b => s 2 == b) &&
  (match p[3]? with | none => true | some b => s 3 == b)

/-- Witness set for prefix `p` in the `C_4` independent-set tree. -/
def c4Witnesses (p : List Bool) : Finset (Fin 4 → Bool) :=
  if p.length ≤ 4 then
    Finset.univ.filter (fun s => isIndSetC4 s && matchesPrefixC4 p s)
  else ∅

/-- Decidable `O(1)` leaf witness decider for `C_4` independent sets. -/
def c4LeafWitness (p : List Bool) : Option (Fin 4 → Bool) :=
  if p.length = 4 then
    let s : Fin 4 → Bool := fun i => p.getD i.1 false
    if isIndSetC4 s then some s else none
  else none

/-- Concrete self-reducible tree for **Independent Sets on the 4-Cycle `C_4`**:
depth `4`, branching `2`, `7` independent sets with non-uniform branch ratios `5 / 7` and `2 / 7`. -/
def c4IndSetTree : SelfReducibleTree (List Bool) (Fin 4 → Bool) where
  branch := 2
  branch_pos := by omega
  depth p := 4 - p.length
  witnesses := c4Witnesses
  leafWitness := c4LeafWitness
  child p j := p ++ [decide (j.1 = 1)]
  leaf_spec := by
    intro p hleaf
    have hge : 4 ≤ p.length := by omega
    by_cases h4 : p.length = 4
    · rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at h4
      unfold c4Witnesses c4LeafWitness
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, le_refl, ↓reduceIte]
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Option.mem_toFinset]
      have hmatch : matchesPrefixC4 [a, b, c, d] s = true ↔
          s = fun i : Fin 4 => [a, b, c, d].getD i.1 false := by
        constructor
        · intro hm
          funext i
          simp only [matchesPrefixC4, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Bool.and_eq_true, beq_iff_eq] at hm
          fin_cases i <;> simp [hm.1.1.1, hm.1.1.2, hm.1.2, hm.2]
        · intro heq; subst heq; simp [matchesPrefixC4]
      by_cases his : isIndSetC4 (fun i : Fin 4 => [a, b, c, d].getD i.1 false) = true
      · simp only [his, ↓reduceIte, Option.mem_def, Option.some.injEq]
        constructor
        · rintro ⟨_, hm⟩; exact (hmatch.mp hm).symm
        · intro heq; subst heq; exact ⟨his, hmatch.mpr rfl⟩
      · simp only [his, ↓reduceIte, Option.mem_def, reduceCtorEq, iff_false]
        rintro ⟨hs, hm⟩
        rw [hmatch.mp hm] at hs
        exact his hs
    · have hgt : ¬(p.length ≤ 4) := by omega
      simp [c4Witnesses, c4LeafWitness, h4, hgt]
  child_depth := by
    intro p hd j
    simp only [List.length_append, List.length_singleton]
    omega
  child_disjoint := by
    intro p hd j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro s h1 h2
    have hlt : p.length < 4 := by omega
    unfold c4Witnesses at h1 h2
    have hle1 : (p ++ [decide (j₁.1 = 1)]).length ≤ 4 := by simp; omega
    have hle2 : (p ++ [decide (j₂.1 = 1)]).length ≤ 4 := by simp; omega
    simp only [hle1, hle2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true] at h1 h2
    have hbj : decide (j₁.1 = 1) ≠ decide (j₂.1 = 1) := by
      intro heq
      apply hne
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
    · simp only [List.nil_append, matchesPrefixC4, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Bool.and_true, beq_iff_eq] at h1 h2
      exact hbj (h1.2.symm.trans h2.2)
    · simp only [List.cons_append, List.nil_append, matchesPrefixC4, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Bool.and_true, Bool.and_eq_true,
        beq_iff_eq] at h1 h2
      exact hbj (h1.2.2.symm.trans h2.2.2)
    · simp only [List.cons_append, List.nil_append, matchesPrefixC4, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Bool.and_true, Bool.and_eq_true,
        beq_iff_eq] at h1 h2
      exact hbj (h1.2.2.symm.trans h2.2.2)
    · simp only [List.cons_append, List.nil_append, matchesPrefixC4, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Bool.and_eq_true, beq_iff_eq] at h1 h2
      exact hbj (h1.2.2.symm.trans h2.2.2)
    · exfalso; simp at hlt; omega
  child_biUnion := by
    intro p hd
    have hlt : p.length < 4 := by omega
    ext s
    unfold c4Witnesses
    have hle : p.length ≤ 4 := by omega
    have hle_c : ∀ j : Fin 2, (p ++ [decide (j.1 = 1)]).length ≤ 4 := fun j => by simp; omega
    simp only [hle, hle_c, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Bool.and_eq_true]
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
    · constructor
      · rintro ⟨hs, _⟩
        refine ⟨if s 0 then 1 else 0, hs, ?_⟩
        cases h0 : s 0 <;> simp [matchesPrefixC4, h0]
      · rintro ⟨j, hs, _⟩
        exact ⟨hs, by simp [matchesPrefixC4]⟩
    · constructor
      · rintro ⟨hs, hp⟩
        simp only [matchesPrefixC4, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Bool.and_true, beq_iff_eq] at hp
        refine ⟨if s 1 then 1 else 0, hs, ?_⟩
        cases h1 : s 1 <;> simp [matchesPrefixC4, hp, h1]
      · rintro ⟨j, hs, hp⟩
        simp only [List.cons_append, List.nil_append, matchesPrefixC4, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.getElem?_nil, Bool.and_true, Bool.and_eq_true,
          beq_iff_eq] at hp
        exact ⟨hs, by simp [matchesPrefixC4, hp.1]⟩
    · constructor
      · rintro ⟨hs, hp⟩
        simp only [matchesPrefixC4, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hp
        refine ⟨if s 2 then 1 else 0, hs, ?_⟩
        cases h2 : s 2 <;> simp [matchesPrefixC4, hp.1, hp.2, h2]
      · rintro ⟨j, hs, hp⟩
        simp only [List.cons_append, List.nil_append, matchesPrefixC4, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.getElem?_nil, Bool.and_true, Bool.and_eq_true,
          beq_iff_eq] at hp
        exact ⟨hs, by simp [matchesPrefixC4, hp.1.1, hp.1.2]⟩
    · constructor
      · rintro ⟨hs, hp⟩
        simp only [matchesPrefixC4, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hp
        refine ⟨if s 3 then 1 else 0, hs, ?_⟩
        cases h3 : s 3 <;> simp [matchesPrefixC4, hp.1.1, hp.1.2, hp.2, h3]
      · rintro ⟨j, hs, hp⟩
        simp only [List.cons_append, List.nil_append, matchesPrefixC4, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.getElem?_nil, Bool.and_eq_true, beq_iff_eq] at hp
        exact ⟨hs, by simp [matchesPrefixC4, hp.1.1.1, hp.1.1.2, hp.1.2]⟩
    · exfalso; simp at hlt; omega

/-- **Verified `C_4` Independent-Set Witness:** `|W(root)| = 7`, non-uniform root branch ratios
`5 / 7` (`0 ∉ S`) and `2 / 7` (`0 ∈ S`), and exact telescoping reciprocal products equal `7`
along both the empty-set path `[0, 0, 0, 0]` (`(7/5)*(5/3)*(3/2)*2 = 7`) and the `{0, 2}` path
`[1, 0, 1, 0]` (`(7/2)*1*2*1 = 7`). -/
theorem c4IndSetTree_verified :
    let j0 : Fin c4IndSetTree.branch := ⟨0, by decide⟩
    let j1 : Fin c4IndSetTree.branch := ⟨1, by decide⟩
    c4IndSetTree.count [] = 7 ∧
    c4IndSetTree.branchProb [] j0 = 5 / 7 ∧
    c4IndSetTree.branchProb [] j1 = 2 / 7 ∧
    c4IndSetTree.pathInvBranchProd [] [j0, j0, j0, j0] = 7 ∧
    c4IndSetTree.pathInvBranchProd [] [j1, j0, j1, j0] = 7 := by
  intro j0 j1
  have hc0 : c4IndSetTree.count [] = 7 := by decide
  have hcF : c4IndSetTree.count [false] = 5 := by decide
  have hcT : c4IndSetTree.count [true] = 2 := by decide
  have hbp0 : c4IndSetTree.branchProb [] j0 = 5 / 7 := by
    change (c4IndSetTree.count [false] : ℚ) / (c4IndSetTree.count [] : ℚ) = 5 / 7
    rw [hcF, hc0]; norm_num
  have hbp1 : c4IndSetTree.branchProb [] j1 = 2 / 7 := by
    change (c4IndSetTree.count [true] : ℚ) / (c4IndSetTree.count [] : ℚ) = 2 / 7
    rw [hcT, hc0]; norm_num
  have hval0 : c4IndSetTree.ValidWitnessPath [] [j0, j0, j0, j0] := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hval1 : c4IndSetTree.ValidWitnessPath [] [j1, j0, j1, j0] := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have ht0 := c4IndSetTree.telescoping_count_eq_prod_inv [] [j0, j0, j0, j0] hval0
  have ht1 := c4IndSetTree.telescoping_count_eq_prod_inv [] [j1, j0, j1, j0] hval1
  rw [hc0] at ht0 ht1
  exact ⟨hc0, hbp0, hbp1, ht0.symm, ht1.symm⟩

/-- Witness predicate for the skewed sharpness tree of depth `d + 1`:
either `w 0 = false` (`2 ^ d` witnesses) or `w` is the all-true bitstring (`1` witness). -/
def isSkewedWitness (d : Nat) (w : Fin (d + 1) → Bool) : Bool :=
  !w 0 || (List.finRange (d + 1)).all (fun i => w i)

/-- Prefix compatibility predicate for `skewedTree d`. -/
def matchesPrefixSkewed (d : Nat) (p : List Bool) (w : Fin (d + 1) → Bool) : Bool :=
  (List.finRange (d + 1)).all fun i =>
    match p[i.1]? with
    | none => true
    | some b => w i == b

/-- Witness set at prefix `p` in `skewedTree d`. -/
def skewedWitnesses (d : Nat) (p : List Bool) : Finset (Fin (d + 1) → Bool) :=
  if p.length ≤ d + 1 then
    Finset.univ.filter (fun w => isSkewedWitness d w && matchesPrefixSkewed d p w)
  else ∅

/-- Leaf witness decider for `skewedTree d`. -/
def skewedLeafWitness (d : Nat) (p : List Bool) : Option (Fin (d + 1) → Bool) :=
  if p.length = d + 1 then
    let w : Fin (d + 1) → Bool := fun i => p.getD i.1 false
    if isSkewedWitness d w then some w else none
  else none

/-- Concrete binary self-reducible tree `skewedTree d` of depth `d + 1` with `2 ^ d + 1` total
witnesses: child `0` has `2 ^ d` witnesses (`p_0 = 2 ^ d / (2 ^ d + 1) ≥ 1 / 2`) while child `1`
has only `1` witness (`p_1 = 1 / (2 ^ d + 1)`). -/
def skewedTree (d : Nat) : SelfReducibleTree (List Bool) (Fin (d + 1) → Bool) where
  branch := 2
  branch_pos := by omega
  depth p := (d + 1) - p.length
  witnesses := skewedWitnesses d
  leafWitness := skewedLeafWitness d
  child p j := p ++ [decide (j.1 = 1)]
  leaf_spec := by
    intro p hleaf
    have hge : d + 1 ≤ p.length := by omega
    by_cases hlen : p.length = d + 1
    · unfold skewedWitnesses skewedLeafWitness
      simp only [hlen, le_refl, ↓reduceIte]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Option.mem_toFinset]
      have hmatch : matchesPrefixSkewed d p w = true ↔ w = fun i : Fin (d + 1) => p.getD i.1 false := by
        unfold matchesPrefixSkewed
        rw [List.all_eq_true]
        constructor
        · intro hall
          funext i
          have hi := hall i (List.mem_finRange i)
          have hlt : i.1 < p.length := by omega
          rw [List.getElem?_eq_getElem hlt] at hi
          simp only [beq_iff_eq] at hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact hi
        · intro heq
          subst heq
          intro i _
          have hlt : i.1 < p.length := by omega
          rw [List.getElem?_eq_getElem hlt]
          dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp
      by_cases his : isSkewedWitness d (fun i : Fin (d + 1) => p.getD i.1 false) = true
      · simp only [his, ↓reduceIte, Option.mem_def, Option.some.injEq]
        constructor
        · rintro ⟨_, hm⟩; exact (hmatch.mp hm).symm
        · intro heq; subst heq; exact ⟨his, hmatch.mpr rfl⟩
      · simp only [his, ↓reduceIte, Option.mem_def, reduceCtorEq, iff_false]
        rintro ⟨hw, hm⟩
        rw [hmatch.mp hm] at hw
        exact his hw
    · have hgt : ¬(p.length ≤ d + 1) := by omega
      simp [skewedWitnesses, skewedLeafWitness, hlen, hgt]
  child_depth := by
    intro p hd j
    simp only [List.length_append, List.length_singleton]
    omega
  child_disjoint := by
    intro p hd j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hlt : p.length < d + 1 := by omega
    unfold skewedWitnesses at h1 h2
    have hle1 : (p ++ [decide (j₁.1 = 1)]).length ≤ d + 1 := by simp; omega
    have hle2 : (p ++ [decide (j₂.1 = 1)]).length ≤ d + 1 := by simp; omega
    simp only [hle1, hle2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true] at h1 h2
    let idx : Fin (d + 1) := ⟨p.length, hlt⟩
    have hm1 := (List.all_eq_true.mp h1.2) idx (List.mem_finRange idx)
    have hm2 := (List.all_eq_true.mp h2.2) idx (List.mem_finRange idx)
    have hget1 : (p ++ [decide (j₁.1 = 1)])[p.length]? = some (decide (j₁.1 = 1)) := by
      rw [List.getElem?_append_right (le_refl _)]
      simp
    have hget2 : (p ++ [decide (j₂.1 = 1)])[p.length]? = some (decide (j₂.1 = 1)) := by
      rw [List.getElem?_append_right (le_refl _)]
      simp
    simp only [idx, hget1, hget2, beq_iff_eq] at hm1 hm2
    have hbj : decide (j₁.1 = 1) = decide (j₂.1 = 1) := hm1.symm.trans hm2
    apply hne
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  child_biUnion := by
    intro p hd
    have hlt : p.length < d + 1 := by omega
    ext w
    unfold skewedWitnesses
    have hle : p.length ≤ d + 1 := by omega
    have hle_c : ∀ j : Fin 2, (p ++ [decide (j.1 = 1)]).length ≤ d + 1 := fun j => by simp; omega
    simp only [hle, hle_c, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Bool.and_eq_true]
    constructor
    · rintro ⟨hw, hp⟩
      let idx : Fin (d + 1) := ⟨p.length, hlt⟩
      let j : Fin 2 := if w idx then 1 else 0
      refine ⟨j, hw, ?_⟩
      unfold matchesPrefixSkewed
      rw [List.all_eq_true]
      intro i _
      by_cases hi : i.1 < p.length
      · have hget : (p ++ [decide (j.1 = 1)])[i.1]? = p[i.1]? := List.getElem?_append_left hi
        rw [hget]
        exact List.all_eq_true.mp hp i (List.mem_finRange i)
      · by_cases heq : i.1 = p.length
        · have hi_eq : i = idx := Fin.ext heq
          rw [hi_eq]
          have hget : (p ++ [decide (j.1 = 1)])[p.length]? = some (decide (j.1 = 1)) := by
            rw [List.getElem?_append_right (le_refl _)]; simp
          simp only [idx, hget, beq_iff_eq]
          change w idx = decide ((if w idx = true then (1 : Fin 2) else 0).1 = 1)
          cases w idx <;> rfl
        · have hgt : (p ++ [decide (j.1 = 1)]).length ≤ i.1 := by simp; omega
          rw [List.getElem?_eq_none hgt]
    · rintro ⟨j, hw, hp⟩
      refine ⟨hw, ?_⟩
      unfold matchesPrefixSkewed
      rw [List.all_eq_true]
      intro i _
      by_cases hi : i.1 < p.length
      · have hget : (p ++ [decide (j.1 = 1)])[i.1]? = p[i.1]? := List.getElem?_append_left hi
        have := List.all_eq_true.mp hp i (List.mem_finRange i)
        rwa [hget] at this
      · rw [List.getElem?_eq_none (by omega)]

/-- Exact witness counts of `skewedTree d` at the root and its two children:
child `0` has `2 ^ d` witnesses, child `1` has `1` witness, and the root has `2 ^ d + 1`. -/
theorem skewedTree_counts (d : Nat) :
    (skewedTree d).count [false] = 2 ^ d ∧
    (skewedTree d).count [true] = 1 ∧
    (skewedTree d).count [] = 2 ^ d + 1 := by
  have h1le : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
  have h1 : (skewedTree d).witnesses [true] = {fun _ => true} := by
    ext w
    unfold skewedTree skewedWitnesses
    simp only [List.length_singleton, h1le, ↓reduceIte,
      Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hp⟩
      have h0 := List.all_eq_true.mp hp 0 (List.mem_finRange 0)
      simp only [Fin.val_zero, List.getElem?_cons_zero, beq_iff_eq] at h0
      unfold isSkewedWitness at hw
      simp only [h0, Bool.not_true, Bool.false_or, List.all_eq_true] at hw
      funext i
      exact hw i (List.mem_finRange i)
    · intro heq
      subst heq
      constructor
      · unfold isSkewedWitness; simp
      · unfold matchesPrefixSkewed
        rw [List.all_eq_true]
        intro i _
        rcases i with ⟨_ | k, hk⟩ <;> simp
  have hc1 : (skewedTree d).count [true] = 1 := by
    unfold SelfReducibleTree.count; rw [h1]; simp
  have h0_set : (skewedTree d).witnesses [false] =
      Finset.univ.filter (fun w : Fin (d + 1) → Bool => w 0 = false) := by
    ext w
    unfold skewedTree skewedWitnesses
    simp only [List.length_singleton, h1le, ↓reduceIte,
      Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨_, hp⟩
      have h0 := List.all_eq_true.mp hp 0 (List.mem_finRange 0)
      simp only [Fin.val_zero, List.getElem?_cons_zero, beq_iff_eq] at h0
      exact h0
    · intro hw0
      constructor
      · unfold isSkewedWitness; simp [hw0]
      · unfold matchesPrefixSkewed
        rw [List.all_eq_true]
        intro i _
        rcases i with ⟨_ | k, hk⟩
        · simp [hw0]
        · simp
  have hc0 : (skewedTree d).count [false] = 2 ^ d := by
    unfold SelfReducibleTree.count
    rw [h0_set]
    let e : (Fin d → Bool) ≃ {w : Fin (d + 1) → Bool // w 0 = false} :=
      { toFun := fun f => ⟨Fin.cons false f, rfl⟩
        invFun := fun ⟨w, _⟩ => fun i => w i.succ
        left_inv := fun f => by funext i; simp
        right_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hw.symm
          · simp }
    have hcard : (Finset.univ.filter (fun w : Fin (d + 1) → Bool => w 0 = false)).card =
        Fintype.card {w : Fin (d + 1) → Bool // w 0 = false} :=
      (Fintype.card_subtype _).symm
    rw [hcard, ← Fintype.card_congr e]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hroot : (skewedTree d).count [] = 2 ^ d + 1 := by
    have hsum := (skewedTree d).count_eq_sum_children (x := [])
      (by change 0 < (d + 1) - [].length; simp)
    change (skewedTree d).count [] =
      ∑ j : Fin 2, (skewedTree d).count ((skewedTree d).child [] j) at hsum
    rw [Fin.sum_univ_two] at hsum
    change (skewedTree d).count [] = (skewedTree d).count [false] + (skewedTree d).count [true] at hsum
    omega
  exact ⟨hc0, hc1, hroot⟩

/-- Heavy child index `0` of `skewedTree d`. -/
def skewedChild0 (d : Nat) : Fin (skewedTree d).branch := ⟨0, by simp [skewedTree]⟩

/-- Light child index `1` of `skewedTree d`. -/
def skewedChild1 (d : Nat) : Fin (skewedTree d).branch := ⟨1, by simp [skewedTree]⟩

/-- **Heavy-Child Sharpness Counterexample (`skewedTree_light_child_needs_exp_samples`):**
In `skewedTree d`, child `0` is heavy (`branchProb ≥ 1 / 2`) while child `1` has exponentially
small probability `1 / (2 ^ d + 1)`. Using `N` i.i.d. samples from the **exact** uniform
distribution `unifWitness (skewedTree d) []`, the probability that the light child receives
ZERO hits (making `empiricalChildFreq = 0`, which violates `MultClose ε` for every `ε < 1`) is
exactly `(1 - 1 / (2 ^ d + 1)) ^ N ≥ 1 - N / (2 ^ d + 1)`.
Consequently, whenever `N ≤ 2 ^ d / 2`, the light-child estimator fails with probability `≥ 1 / 2`
(cannot achieve `3 / 4` success without `Ω(2 ^ d)` samples!). -/
theorem skewedTree_light_child_needs_exp_samples (d N : Nat) :
    have hc : 0 < (skewedTree d).count [] := by
      rw [(skewedTree_counts d).2.2]; exact Nat.succ_pos _
    (1 / 2 : ℚ) ≤ (skewedTree d).branchProb [] (skewedChild0 d) ∧
    (skewedTree d).branchProb [] (skewedChild1 d) = 1 / ((2 ^ d + 1 : Nat) : ℚ) ∧
    (1 - (N : ℚ) / ((2 ^ d + 1 : Nat) : ℚ) ≤
      probEvent (iidDist ((skewedTree d).unifWitness [] hc) N)
        (fun v => decide (hitCount ((skewedTree d).inChild [] (skewedChild1 d)) N v = 0))) ∧
    (2 * N ≤ 2 ^ d →
      (1 / 2 : ℚ) ≤
        probEvent (iidDist ((skewedTree d).unifWitness [] hc) N)
          (fun v => decide (empiricalChildFreq (skewedTree d) [] (skewedChild1 d) N v = 0))) := by
  have hc : 0 < (skewedTree d).count [] := by
    rw [(skewedTree_counts d).2.2]; exact Nat.succ_pos _
  obtain ⟨hc0, hc1, hcR⟩ := skewedTree_counts d
  have hden_pos : (0 : ℚ) < ((2 ^ d + 1 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hbp0 : (1 / 2 : ℚ) ≤ (skewedTree d).branchProb [] (skewedChild0 d) := by
    change (1 / 2 : ℚ) ≤ ((skewedTree d).count [false] : ℚ) / ((skewedTree d).count [] : ℚ)
    rw [hc0, hcR, div_le_div_iff₀ (by norm_num) hden_pos]
    push_cast
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  have hbp1 : (skewedTree d).branchProb [] (skewedChild1 d) = 1 / ((2 ^ d + 1 : Nat) : ℚ) := by
    change ((skewedTree d).count [true] : ℚ) / ((skewedTree d).count [] : ℚ) =
      1 / ((2 ^ d + 1 : Nat) : ℚ)
    rw [hc1, hcR]; simp
  let D := (skewedTree d).unifWitness [] hc
  have hp1 : probEvent D ((skewedTree d).inChild [] (skewedChild1 d)) =
      1 / ((2 ^ d + 1 : Nat) : ℚ) := by
    rw [(skewedTree d).probEvent_unifWitness_inChild (by simp [skewedTree]) hc (skewedChild1 d),
      hbp1]
  have hzero_exact :
      probEvent (iidDist D N)
        (fun v => decide (hitCount ((skewedTree d).inChild [] (skewedChild1 d)) N v = 0)) =
        (1 - 1 / ((2 ^ d + 1 : Nat) : ℚ)) ^ N := by
    rw [← expect_indBool]
    have hfun : indBool
        (fun v => decide (hitCount ((skewedTree d).inChild [] (skewedChild1 d)) N v = 0)) =
        fun v => ∏ i : Fin N,
          (if (skewedTree d).inChild [] (skewedChild1 d) (v i) = true then (0 : ℚ) else 1) := by
      funext v
      unfold indBool hitCount
      by_cases h0 : (Finset.univ.filter (fun i : Fin N =>
          (skewedTree d).inChild [] (skewedChild1 d) (v i) = true)).card = 0
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        have hdec : decide ((Finset.univ.filter (fun i : Fin N =>
            (skewedTree d).inChild [] (skewedChild1 d) (v i) = true)).card = 0) = true :=
          decide_eq_true (by rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h0)
        simp only [hdec, ↓reduceIte]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        have hf : (skewedTree d).inChild [] (skewedChild1 d) (v i) ≠ true := h0 (Finset.mem_univ i)
        simp [hf]
      · have hdec : decide ((Finset.univ.filter (fun i : Fin N =>
            (skewedTree d).inChild [] (skewedChild1 d) (v i) = true)).card = 0) = false :=
          decide_eq_false h0
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        have hne : (Finset.univ.filter (fun i : Fin N =>
            (skewedTree d).inChild [] (skewedChild1 d) (v i) = true)).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨i₀, hi₀⟩ := hne
        have ht : (skewedTree d).inChild [] (skewedChild1 d) (v i₀) = true :=
          (Finset.mem_filter.mp hi₀).2
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ht])
    rw [hfun, expect_iid_prod D N
      (fun _ w => if (skewedTree d).inChild [] (skewedChild1 d) w = true then (0 : ℚ) else 1)]
    have hsingle : expect D
        (fun w => if (skewedTree d).inChild [] (skewedChild1 d) w = true then (0 : ℚ) else 1) =
        1 - 1 / ((2 ^ d + 1 : Nat) : ℚ) := by
      have hsplit : (fun w =>
            if (skewedTree d).inChild [] (skewedChild1 d) w = true then (0 : ℚ) else 1) =
          fun w => (1 : ℚ) - indBool ((skewedTree d).inChild [] (skewedChild1 d)) w := by
        funext w; unfold indBool; split_ifs <;> ring
      rw [hsplit, expect_sub, expect_const, expect_indBool, hp1]
    simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbern : 1 - (N : ℚ) / ((2 ^ d + 1 : Nat) : ℚ) ≤
      probEvent (iidDist D N)
        (fun v => decide (hitCount ((skewedTree d).inChild [] (skewedChild1 d)) N v = 0)) := by
    rw [hzero_exact]
    have hle1 : (1 : ℚ) / ((2 ^ d + 1 : Nat) : ℚ) ≤ 1 :=
      (div_le_one hden_pos).mpr (by exact_mod_cast (show 1 ≤ 2 ^ d + 1 by omega))
    have hb := one_sub_pow_ge hle1 N
    rwa [mul_one_div] at hb
  refine ⟨hbp0, hbp1, hbern, fun hN => ?_⟩
  have hmono : probEvent (iidDist D N)
        (fun v => decide (hitCount ((skewedTree d).inChild [] (skewedChild1 d)) N v = 0)) ≤
      probEvent (iidDist D N)
        (fun v => decide (empiricalChildFreq (skewedTree d) [] (skewedChild1 d) N v = 0)) := by
    refine probEvent_mono (iidDist D N) fun v hv => ?_
    have h0 : hitCount ((skewedTree d).inChild [] (skewedChild1 d)) N v = 0 := of_decide_eq_true hv
    unfold empiricalChildFreq
    rw [sampleMean_indBool_eq_hitCount_div, h0]
    simp
  have hhalf : (N : ℚ) / ((2 ^ d + 1 : Nat) : ℚ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hN_q : (2 : ℚ) * (N : ℚ) ≤ ((2 ^ d : Nat) : ℚ) := by exact_mod_cast hN
    have hadd : ((2 ^ d + 1 : Nat) : ℚ) = ((2 ^ d : Nat) : ℚ) + 1 := by push_cast; ring
    linarith
  linarith

end ConcreteWitnesses

end PNP.JVV86CountSampleEquivTheorem
