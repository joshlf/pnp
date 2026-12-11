/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP17DepthTwoMajorityBoundsCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# KP17 Depth-2 Randomized Majority Equivalence and Upper Bound

This module formalizes **Section 4.1 (`Lemma 8`, `Theorem 9`)** of Alexander S. Kulikov and
Vladimir V. Podolskii, *"Computing Majority by Constant Depth Majority Circuits with Low Fan-in
Gates"* (*34th STACS*, 2017, LIPIcs Vol. 66, pp. 49:1–49:14, `doi:10.4230/LIPIcs.STACS.2017.49`;
full proofs in ECCC `TR16-158`; *TOCS* 2019, `doi:10.1007/s00224-018-9900-3`):

1. **Randomized vs. Minterm/Maxterm Equivalence (`Section 1`, `Lemma 8`):**
   - `mintermFinset`, `maxtermFinset`, and exact uniform coordinate-permutation pushforward
     `probEvent_perm_comp_eq_uniform`.
   - `lemma8_rand_to_det_min_max`: Any randomized `MajDepth2 n k` circuit with worst-case error
     `≤ ε` yields a deterministic circuit in its support with error `≤ ε` on minterms and maxterms.
   - `lemma8_det_sep_to_rand` & `lemma8_det_to_rand_odd`: Any deterministic `MajDepth2 n k` circuit
     with minterm error `≤ ε₁` and maxterm error `≤ ε₂` induces (by uniform coordinate permutation)
     a randomized circuit with worst-case error `≤ max ε₁ ε₂` on all `{0,1}^n` (yielding `≤ 2 * ε`
     on combined minterms/maxterms when `n` is odd).
2. **`O(n^{2/3} log^{1/2} n)` Depth-2 Randomized Construction (`Section 2`, `Theorem 9`, `[KP17-E5, E6]`):**
   - `blockMajDepth2`: Partitions `Fin n` into `m = ⌈n / p⌉` blocks (`p = 2 * q`) and emits `2 * h`
     shifted threshold gates `[q - h + 1 .. q + h]` per block (`[KP17-E5]`, `0` errors whenever all
     block weights fall in `[q - h .. q + h]`, uniformly accommodating remainder blocks).
   - `theorem9_majDepth2_rand_ub` & `theorem9_majDepth2_rand_ub_all_n`: For any `d`, proves
     worst-case error `≤ 1 / n^d` using fan-in `O_d(n^{2/3} log^{1/2} n)` via `exists_minterm_le`,
     `exists_maxterm_ge`, `MajDepth2.eval_monotone`, and `probEvent_perm_weightOn_two_sided`
     (`[KP17-E6]`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KP17DepthTwoRandomizedBoundsCore

open PNP.IK10MomentMethodChernoffCore
open PNP.KP17MajorityFormulaPrelimsCore
open PNP.KP17HypergeometricBoundsCore
open PNP.KP17DepthTwoMajorityBoundsCore

/-! ## Section 1: Lemma 8 (Randomized vs. Minterm/Maxterm Error Equivalence) -/

section Lemma8

/-- Finite set of all minterms of `MAJ_n` (inputs of Hamming weight `(n + 1) / 2`). -/
def mintermFinset (n : Nat) : Finset (Assign n) :=
  Finset.univ.filter fun A : Assign n => hammingWeight A = (n + 1) / 2

/-- Finite set of all maxterms of `MAJ_n` (inputs of Hamming weight `(n - 1) / 2`). -/
def maxtermFinset (n : Nat) : Finset (Assign n) :=
  Finset.univ.filter fun A : Assign n => hammingWeight A = (n - 1) / 2

/-- Membership in `mintermFinset n` characterizes `IsMinterm n` for all `1 ≤ n`. -/
theorem mem_mintermFinset_iff {n : Nat} (hn : 1 ≤ n) (A : Assign n) :
    A ∈ mintermFinset n ↔ IsMinterm n A := by
  simp only [mintermFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (isMinterm_iff_hammingWeight hn A).symm

/-- Membership in `maxtermFinset n` characterizes `IsMaxterm n` for all `1 ≤ n`. -/
theorem mem_maxtermFinset_iff {n : Nat} (hn : 1 ≤ n) (A : Assign n) :
    A ∈ maxtermFinset n ↔ IsMaxterm n A := by
  simp only [maxtermFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (isMaxterm_iff_hammingWeight hn A).symm

/-- Exact cardinality of `mintermFinset n`. -/
theorem mintermFinset_card (n : Nat) : (mintermFinset n).card = Nat.choose n ((n + 1) / 2) :=
  card_filter_hammingWeight

/-- Exact cardinality of `maxtermFinset n`. -/
theorem maxtermFinset_card (n : Nat) : (maxtermFinset n).card = Nat.choose n ((n - 1) / 2) :=
  card_filter_hammingWeight

/-- `mintermFinset n` is nonempty for all `1 ≤ n`. -/
theorem mintermFinset_nonempty {n : Nat} (hn : 1 ≤ n) : (mintermFinset n).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have hc := congrArg Finset.card he
  rw [mintermFinset_card, Finset.card_empty] at hc
  exact Nat.ne_of_gt (Nat.choose_pos (by omega : (n + 1) / 2 ≤ n)) hc

/-- `maxtermFinset n` is nonempty for all `1 ≤ n`. -/
theorem maxtermFinset_nonempty {n : Nat} (hn : 1 ≤ n) : (maxtermFinset n).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have hc := congrArg Finset.card he
  rw [maxtermFinset_card, Finset.card_empty] at hc
  exact Nat.ne_of_gt (Nat.choose_pos (by omega : (n - 1) / 2 ≤ n)) hc

/-- `mintermFinset n` and `maxtermFinset n` are disjoint for all `1 ≤ n`. -/
theorem disjoint_mintermFinset_maxtermFinset {n : Nat} (hn : 1 ≤ n) :
    Disjoint (mintermFinset n) (maxtermFinset n) := by
  rw [Finset.disjoint_left]
  intro A hmin hmax
  simp only [mintermFinset, maxtermFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmin hmax
  omega

/-- For odd `n`, `mintermFinset n` and `maxtermFinset n` have equal cardinalities. -/
theorem mintermFinset_card_eq_maxtermFinset_card_of_odd {n : Nat} (hodd : n % 2 = 1) :
    (mintermFinset n).card = (maxtermFinset n).card := by
  rw [mintermFinset_card, maxtermFinset_card]
  exact Nat.choose_symm_of_eq_add (by omega : n = (n + 1) / 2 + (n - 1) / 2)

/-- Permuting coordinates preserves `hammingWeight`. -/
theorem hammingWeight_comp_perm {n : Nat} (A : Assign n) (σ : Equiv.Perm (Fin n)) :
    hammingWeight (fun i => A (σ i)) = hammingWeight A := by
  unfold hammingWeight
  refine Finset.card_bij (fun i _ => σ i) ?_ (fun a _ b _ h => σ.injective h) ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro y hy
    refine ⟨σ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply σ y⟩
    simpa using (Finset.mem_filter.mp hy).2

/-- Permuting coordinates preserves `majN`. -/
theorem majN_comp_perm {n : Nat} (A : Assign n) (σ : Equiv.Perm (Fin n)) :
    majN n (fun i => A (σ i)) = majN n A := by
  unfold majN
  rw [hammingWeight_comp_perm]

/-- Any two assignments of equal Hamming weight are related by a coordinate permutation. -/
theorem exists_perm_comp_eq_of_hammingWeight_eq {n : Nat} {A B : Assign n}
    (hw : hammingWeight A = hammingWeight B) :
    ∃ τ : Equiv.Perm (Fin n), (fun i => A (τ i)) = B := by
  let SA₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => A i = true
  let SB₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => B i = true
  let SA₀ : Finset (Fin n) := Finset.univ \ SA₁
  let SB₀ : Finset (Fin n) := Finset.univ \ SB₁
  have h1 : SB₁.card = SA₁.card := hw.symm
  have h0 : SB₀.card = SA₀.card := by
    dsimp [SA₀, SB₀]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    omega
  let e₁ : SB₁ ≃ SA₁ := Fintype.equivOfCardEq (by simp [h1])
  let e₀ : SB₀ ≃ SA₀ := Fintype.equivOfCardEq (by simp [h0])
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun j =>
        if hj : B j = true then (e₁ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
        else (e₀ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
          fun ht => hj (Finset.mem_filter.mp ht).2⟩⟩).1
      invFun := fun i =>
        if hi : A i = true then (e₁.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
        else (e₀.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          fun ht => hi (Finset.mem_filter.mp ht).2⟩⟩).1
      left_inv := fun j => by
        dsimp only
        by_cases hj : B j = true
        · simp only [hj, ↓reduceDIte]
          have hA : A (e₁ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 = true :=
            (Finset.mem_filter.mp (e₁ ⟨j, _⟩).2).2
          simp only [hA, ↓reduceDIte]
          have hsub : (⟨(e₁ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩⟩ : SA₁) = e₁ ⟨j, _⟩ := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
        · have hBj : B j = false := Bool.eq_false_iff.mpr hj
          simp only [hBj, Bool.false_eq_true, ↓reduceDIte]
          have hmem : (e₀ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
              fun ht => hj (Finset.mem_filter.mp ht).2⟩⟩).1 ∈ SA₀ := (e₀ ⟨j, _⟩).2
          have hAf : A (e₀ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
              fun ht => hj (Finset.mem_filter.mp ht).2⟩⟩).1 = false :=
            Bool.eq_false_iff.mpr fun ht =>
              (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
          simp only [hAf, Bool.false_eq_true, ↓reduceDIte]
          have hsub : (⟨(e₀ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
              fun ht => hj (Finset.mem_filter.mp ht).2⟩⟩).1,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun ht => Bool.false_ne_true (hAf ▸ (Finset.mem_filter.mp ht).2)⟩⟩ : SA₀) =
              e₀ ⟨j, _⟩ := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
      right_inv := fun i => by
        dsimp only
        by_cases hi : A i = true
        · simp only [hi, ↓reduceDIte]
          have hB : B (e₁.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 = true :=
            (Finset.mem_filter.mp (e₁.symm ⟨i, _⟩).2).2
          simp only [hB, ↓reduceDIte]
          have hsub : (⟨(e₁.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩ : SB₁) = e₁.symm ⟨i, _⟩ :=
            Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · have hAi : A i = false := Bool.eq_false_iff.mpr hi
          simp only [hAi, Bool.false_eq_true, ↓reduceDIte]
          have hmem : (e₀.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
              fun ht => hi (Finset.mem_filter.mp ht).2⟩⟩).1 ∈ SB₀ := (e₀.symm ⟨i, _⟩).2
          have hBf : B (e₀.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
              fun ht => hi (Finset.mem_filter.mp ht).2⟩⟩).1 = false :=
            Bool.eq_false_iff.mpr fun ht =>
              (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
          simp only [hBf, Bool.false_eq_true, ↓reduceDIte]
          have hsub : (⟨(e₀.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
              fun ht => hi (Finset.mem_filter.mp ht).2⟩⟩).1,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun ht => Bool.false_ne_true (hBf ▸ (Finset.mem_filter.mp ht).2)⟩⟩ : SB₀) =
              e₀.symm ⟨i, _⟩ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply] }
  refine ⟨τ, funext fun j => ?_⟩
  by_cases hj : B j = true
  · have hmem : τ j ∈ SA₁ := by
      simp only [τ, Equiv.coe_fn_mk, hj, ↓reduceDIte]
      exact (e₁ ⟨j, _⟩).2
    have hA : A (τ j) = true := (Finset.mem_filter.mp hmem).2
    rw [hA, hj]
  · have hBj : B j = false := Bool.eq_false_iff.mpr hj
    have hmem : τ j ∈ SA₀ := by
      simp only [τ, Equiv.coe_fn_mk, hBj, Bool.false_eq_true, ↓reduceDIte]
      exact (e₀ ⟨j, _⟩).2
    have hA : A (τ j) ≠ true :=
      fun ht => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    rw [Bool.eq_false_iff.mpr hA, hBj]

/-- Pushing forward a fixed assignment `A₀` of weight `w` by a uniform coordinate permutation
`σ : Equiv.Perm (Fin n)` yields the exact uniform distribution on weight-`w` assignments. -/
theorem probEvent_perm_comp_eq_uniform {n w : Nat} (A₀ : Assign n) (hw : hammingWeight A₀ = w)
    (P : Assign n → Prop) [DecidablePred P] :
    let W : Finset (Assign n) := Finset.univ.filter fun B : Assign n => hammingWeight B = w
    probEvent (unifProbDist (Equiv.Perm (Fin n))) (fun σ => P (fun i => A₀ (σ i))) =
      ((W.filter P).card : ℝ) / (W.card : ℝ) := by
  intro W
  let Fib : Assign n → Finset (Equiv.Perm (Fin n)) := fun B =>
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (fun i => A₀ (σ i)) = B
  have hfib_eq : ∀ B ∈ W, (Fib B).card = (Fib A₀).card := by
    intro B hB
    have hwB : hammingWeight B = w := (Finset.mem_filter.mp hB).2
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_hammingWeight_eq (hw.trans hwB.symm)
    refine Finset.card_bij (fun σ _ => σ * τ⁻¹) ?_
      (fun a _ b _ h => mul_right_cancel h) ?_
    · intro σ hσ
      have hσ' : (fun i => A₀ (σ i)) = B := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
      rw [Equiv.Perm.mul_apply]
      have h1 : A₀ (σ (τ⁻¹ i)) = B (τ⁻¹ i) := congrFun hσ' (τ⁻¹ i)
      have h2 : A₀ (τ (τ⁻¹ i)) = B (τ⁻¹ i) := congrFun hτ (τ⁻¹ i)
      rw [h1, ← h2]
      simp
    · intro σ' hσ'
      have hσ'' : (fun i => A₀ (σ' i)) = A₀ := (Finset.mem_filter.mp hσ').2
      refine ⟨σ' * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩, ?_⟩
      · rw [Equiv.Perm.mul_apply]
        have h1 : A₀ (σ' (τ i)) = A₀ (τ i) := congrFun hσ'' (τ i)
        rw [h1]
        exact congrFun hτ i
      · exact mul_inv_cancel_right σ' τ
  have hall_part :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card = ∑ B ∈ W, (Fib B).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin n) => fun i => A₀ (σ i))
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := W)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hammingWeight_comp_perm, hw]⟩)]
  have hfilt_part :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P (fun i => A₀ (σ i))).card =
        ∑ B ∈ W.filter P, (Fib B).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin n) => fun i => A₀ (σ i))
      (s := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P (fun i => A₀ (σ i)))
      (t := W.filter P)
      (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hammingWeight_comp_perm, hw]⟩, (Finset.mem_filter.mp hσ).2⟩)]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hPB : P B := (Finset.mem_filter.mp hB).2
    congr 1; ext σ
    simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hPB, h⟩⟩
  have hW_sum : (∑ B ∈ W, (Fib B).card) = W.card * (Fib A₀).card := by
    calc (∑ B ∈ W, (Fib B).card)
        = ∑ _B ∈ W, (Fib A₀).card := Finset.sum_congr rfl hfib_eq
      _ = W.card * (Fib A₀).card := by rw [Finset.sum_const, smul_eq_mul]
  have hFP_sum : (∑ B ∈ W.filter P, (Fib B).card) = (W.filter P).card * (Fib A₀).card := by
    calc (∑ B ∈ W.filter P, (Fib B).card)
        = ∑ _B ∈ W.filter P, (Fib A₀).card :=
            Finset.sum_congr rfl fun B hB => hfib_eq B (Finset.mem_filter.mp hB).1
      _ = (W.filter P).card * (Fib A₀).card := by rw [Finset.sum_const, smul_eq_mul]
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hF_pos : (0 : ℝ) < ((Fib A₀).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨(1 : Equiv.Perm (Fin n)), by simp [Fib]⟩
  unfold probEvent unifProbDist
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hden : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (W.card : ℝ) * ((Fib A₀).card : ℝ) := by
    have hnat : Fintype.card (Equiv.Perm (Fin n)) = W.card * (Fib A₀).card := by
      calc Fintype.card (Equiv.Perm (Fin n))
          = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := (Finset.card_univ).symm
        _ = ∑ B ∈ W, (Fib B).card := hall_part
        _ = W.card * (Fib A₀).card := hW_sum
    exact_mod_cast hnat
  have hnum : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P (fun i => A₀ (σ i))).card : ℝ) =
      ((W.filter P).card : ℝ) * ((Fib A₀).card : ℝ) := by
    have hnat : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P (fun i => A₀ (σ i))).card =
        (W.filter P).card * (Fib A₀).card := by
      rw [hfilt_part, hFP_sum]
    exact_mod_cast hnat
  rw [hnum, hden]
  field_simp [hW_pos.ne', hF_pos.ne']

/-- **KP17 Lemma 8 (Direction 1: Randomized to Deterministic on Minterms & Maxterms):**
If a randomized depth-2 majority circuit `R : Ω → MajDepth2 n k` under distribution `D` computes
`MAJ_n(A)` correctly with probability at least `1 - ε` for every input `A`, then there exists
`ω : Ω` such that `R ω` errs on at most an `ε` fraction of `mintermFinset n ∪ maxtermFinset n`. -/
theorem lemma8_rand_to_det_min_max {Ω : Type} [Fintype Ω] (D : ProbDist Ω)
    {n k : Nat} (hn : 1 ≤ n) (R : Ω → MajDepth2 n k) {ε : ℝ}
    (hR : ∀ A : Assign n, probEvent D (fun ω => (R ω).eval A ≠ majN n A) ≤ ε) :
    ∃ ω : Ω,
      (((mintermFinset n ∪ maxtermFinset n).filter fun A =>
          (R ω).eval A ≠ majN n A).card : ℝ) /
        ((mintermFinset n ∪ maxtermFinset n).card : ℝ) ≤ ε := by
  let U : Finset (Assign n) := mintermFinset n ∪ maxtermFinset n
  have hU_nonempty : U.Nonempty := (mintermFinset_nonempty hn).mono Finset.subset_union_left
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hU_nonempty
  let f : Ω → ℝ := fun ω =>
    ((U.filter fun A => (R ω).eval A ≠ majN n A).card : ℝ) / (U.card : ℝ)
  have hfub : expect D f = (1 / (U.card : ℝ)) *
      ∑ A ∈ U, probEvent D (fun ω => (R ω).eval A ≠ majN n A) := by
    unfold expect probEvent f
    have hpt : ∀ ω : Ω,
        D.p ω * (((U.filter fun A => (R ω).eval A ≠ majN n A).card : ℝ) / (U.card : ℝ)) =
          (1 / (U.card : ℝ)) *
            ∑ A ∈ U, (if (R ω).eval A ≠ majN n A then D.p ω else 0) := by
      intro ω
      have hcard : ((U.filter fun A => (R ω).eval A ≠ majN n A).card : ℝ) =
          ∑ A ∈ U, (if (R ω).eval A ≠ majN n A then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]
      have hsum : (∑ A ∈ U, (if (R ω).eval A ≠ majN n A then D.p ω else 0)) =
          D.p ω * ∑ A ∈ U, (if (R ω).eval A ≠ majN n A then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs <;> ring
      rw [hsum, ← hcard]
      field_simp [hU_pos.ne']
    calc (∑ ω : Ω, D.p ω * f ω)
        = ∑ ω : Ω, (1 / (U.card : ℝ)) *
            ∑ A ∈ U, (if (R ω).eval A ≠ majN n A then D.p ω else 0) :=
            Finset.sum_congr rfl fun ω _ => hpt ω
      _ = (1 / (U.card : ℝ)) *
            ∑ ω : Ω, ∑ A ∈ U, (if (R ω).eval A ≠ majN n A then D.p ω else 0) := by
            rw [← Finset.mul_sum]
      _ = (1 / (U.card : ℝ)) *
            ∑ A ∈ U, ∑ ω : Ω, (if (R ω).eval A ≠ majN n A then D.p ω else 0) := by
            rw [Finset.sum_comm]
  have hexp_le : expect D f ≤ ε := by
    rw [hfub]
    have hsum : (∑ A ∈ U, probEvent D (fun ω => (R ω).eval A ≠ majN n A)) ≤
        ∑ _A ∈ U, ε := Finset.sum_le_sum fun A _ => hR A
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc (1 / (U.card : ℝ)) * ∑ A ∈ U, probEvent D (fun ω => (R ω).eval A ≠ majN n A)
        ≤ (1 / (U.card : ℝ)) * ((U.card : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε := by field_simp [hU_pos.ne']
  obtain ⟨ω, hω⟩ := exists_le_expect D f
  exact ⟨ω, le_trans hω hexp_le⟩

/-- **KP17 Lemma 8 (Direction 2, General `1 ≤ n` Parity-Agnostic Form):**
If a deterministic `C₀ : MajDepth2 n k` errs on at most an `ε₁` fraction of `mintermFinset n`
and at most an `ε₂` fraction of `maxtermFinset n`, then randomly permuting `C₀`'s inputs yields
worst-case error probability at most `max ε₁ ε₂` on EVERY `A : Assign n`. -/
theorem lemma8_det_sep_to_rand {n k : Nat} (hn : 1 ≤ n) (C₀ : MajDepth2 n k)
    {ε₁ ε₂ : ℝ}
    (hmin : (((mintermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) /
      ((mintermFinset n).card : ℝ) ≤ ε₁)
    (hmax : (((maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) /
      ((maxtermFinset n).card : ℝ) ≤ ε₂) :
    ∀ A : Assign n,
      probEvent (unifProbDist (Equiv.Perm (Fin n)))
        (fun σ => (C₀.permute σ).eval A ≠ majN n A) ≤ max ε₁ ε₂ := by
  intro A
  rcases Bool.dichotomy (majN n A) with hmaj | hmaj
  · obtain ⟨A₁, hA1_max, hle⟩ := exists_maxterm_ge hn hmaj
    have hw1 : hammingWeight A₁ = (n - 1) / 2 := (isMaxterm_iff_hammingWeight hn A₁).mp hA1_max
    have hsub : ∀ σ : Equiv.Perm (Fin n),
        (C₀.permute σ).eval A ≠ majN n A →
        C₀.eval (fun i => A₁ (σ i)) ≠ majN n (fun i => A₁ (σ i)) := by
      intro σ hσ
      have hAt : (C₀.permute σ).eval A = true := by
        cases hc : (C₀.permute σ).eval A
        · exfalso; exact hσ (hc.trans hmaj.symm)
        · rfl
      have hA1t : C₀.eval (fun i => A₁ (σ i)) = true := by
        have h1 := (C₀.permute σ).eval_monotone hle hAt
        rwa [MajDepth2.eval_permute] at h1
      have hA1_maj : majN n (fun i => A₁ (σ i)) = false := by
        rw [majN_comp_perm]; exact hA1_max.1
      rw [hA1t, hA1_maj]
      decide
    have hprob1 := probEvent_mono (unifProbDist (Equiv.Perm (Fin n))) hsub
    have hunif := probEvent_perm_comp_eq_uniform A₁ hw1 (fun B => C₀.eval B ≠ majN n B)
    have hmax_eq : probEvent (unifProbDist (Equiv.Perm (Fin n)))
        (fun σ => C₀.eval (fun i => A₁ (σ i)) ≠ majN n (fun i => A₁ (σ i))) =
        (((maxtermFinset n).filter fun B => C₀.eval B ≠ majN n B).card : ℝ) /
          ((maxtermFinset n).card : ℝ) := hunif
    rw [hmax_eq] at hprob1
    exact le_trans hprob1 (le_trans hmax (le_max_right ε₁ ε₂))
  · obtain ⟨A₀, hA0_min, hle⟩ := exists_minterm_le hn hmaj
    have hw0 : hammingWeight A₀ = (n + 1) / 2 := (isMinterm_iff_hammingWeight hn A₀).mp hA0_min
    have hsub : ∀ σ : Equiv.Perm (Fin n),
        (C₀.permute σ).eval A ≠ majN n A →
        C₀.eval (fun i => A₀ (σ i)) ≠ majN n (fun i => A₀ (σ i)) := by
      intro σ hσ
      have hAf : (C₀.permute σ).eval A = false := by
        cases hc : (C₀.permute σ).eval A
        · rfl
        · exfalso; exact hσ (hc.trans hmaj.symm)
      have hA0f : C₀.eval (fun i => A₀ (σ i)) = false := by
        cases hc : (C₀.permute σ).eval A₀
        · rwa [MajDepth2.eval_permute] at hc
        · exfalso
          have hAt := (C₀.permute σ).eval_monotone hle hc
          rw [hAt] at hAf; cases hAf
      have hA0_maj : majN n (fun i => A₀ (σ i)) = true := by
        rw [majN_comp_perm]; exact hA0_min.1
      rw [hA0f, hA0_maj]
      decide
    have hprob1 := probEvent_mono (unifProbDist (Equiv.Perm (Fin n))) hsub
    have hunif := probEvent_perm_comp_eq_uniform A₀ hw0 (fun B => C₀.eval B ≠ majN n B)
    have hmin_eq : probEvent (unifProbDist (Equiv.Perm (Fin n)))
        (fun σ => C₀.eval (fun i => A₀ (σ i)) ≠ majN n (fun i => A₀ (σ i))) =
        (((mintermFinset n).filter fun B => C₀.eval B ≠ majN n B).card : ℝ) /
          ((mintermFinset n).card : ℝ) := hunif
    rw [hmin_eq] at hprob1
    exact le_trans hprob1 (le_trans hmin (le_max_left ε₁ ε₂))

/-- **KP17 Lemma 8 (Direction 2, Odd-`n` Combined Form):**
When `n` is odd, a deterministic `C₀ : MajDepth2 n k` erring on at most an `ε` fraction of
`mintermFinset n ∪ maxtermFinset n` yields a randomized circuit with worst-case error `≤ 2 * ε`. -/
theorem lemma8_det_to_rand_odd {n k : Nat} (hodd : n % 2 = 1) (C₀ : MajDepth2 n k) {ε : ℝ}
    (herr : (((mintermFinset n ∪ maxtermFinset n).filter fun A =>
        C₀.eval A ≠ majN n A).card : ℝ) /
      ((mintermFinset n ∪ maxtermFinset n).card : ℝ) ≤ ε) :
    ∀ A : Assign n,
      probEvent (unifProbDist (Equiv.Perm (Fin n)))
        (fun σ => (C₀.permute σ).eval A ≠ majN n A) ≤ 2 * ε := by
  have hn : 1 ≤ n := by omega
  have hdisj := disjoint_mintermFinset_maxtermFinset hn
  have hcard_eq := mintermFinset_card_eq_maxtermFinset_card_of_odd hodd
  have hu_card : (mintermFinset n ∪ maxtermFinset n).card = 2 * (mintermFinset n).card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq]; omega
  have hu_pos : (0 : ℝ) < ((mintermFinset n).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (mintermFinset_nonempty hn)
  have hmin : (((mintermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) /
      ((mintermFinset n).card : ℝ) ≤ 2 * ε := by
    have hsub : ((mintermFinset n).filter fun A => C₀.eval A ≠ majN n A).card ≤
        ((mintermFinset n ∪ maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
    have hsub_r : (((mintermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) ≤
        (((mintermFinset n ∪ maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) :=
      by exact_mod_cast hsub
    have hu_r : ((mintermFinset n ∪ maxtermFinset n).card : ℝ) =
        2 * ((mintermFinset n).card : ℝ) := by exact_mod_cast hu_card
    calc (((mintermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) /
          ((mintermFinset n).card : ℝ)
        ≤ 2 * ((((mintermFinset n ∪ maxtermFinset n).filter fun A =>
            C₀.eval A ≠ majN n A).card : ℝ) /
            ((mintermFinset n ∪ maxtermFinset n).card : ℝ)) := by
            rw [hu_r]
            have := div_le_div_of_nonneg_right hsub_r hu_pos.le
            field_simp [hu_pos.ne'] at this ⊢
            linarith only [this]
      _ ≤ 2 * ε := by linarith only [herr]
  have hmax : (((maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) /
      ((maxtermFinset n).card : ℝ) ≤ 2 * ε := by
    have hsub : ((maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card ≤
        ((mintermFinset n ∪ maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)
    have hsub_r : (((maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) ≤
        (((mintermFinset n ∪ maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) :=
      by exact_mod_cast hsub
    have hu_r : ((mintermFinset n ∪ maxtermFinset n).card : ℝ) =
        2 * ((maxtermFinset n).card : ℝ) := by
      have hu2 : (mintermFinset n ∪ maxtermFinset n).card = 2 * (maxtermFinset n).card := by
        rw [hu_card, hcard_eq]
      exact_mod_cast hu2
    have hmax_pos : (0 : ℝ) < ((maxtermFinset n).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (maxtermFinset_nonempty hn)
    calc (((maxtermFinset n).filter fun A => C₀.eval A ≠ majN n A).card : ℝ) /
          ((maxtermFinset n).card : ℝ)
        ≤ 2 * ((((mintermFinset n ∪ maxtermFinset n).filter fun A =>
            C₀.eval A ≠ majN n A).card : ℝ) /
            ((mintermFinset n ∪ maxtermFinset n).card : ℝ)) := by
            rw [hu_r]
            have := div_le_div_of_nonneg_right hsub_r hmax_pos.le
            field_simp [hmax_pos.ne'] at this ⊢
            linarith only [this]
      _ ≤ 2 * ε := by linarith only [herr]
  have hr := lemma8_det_sep_to_rand hn C₀ hmin hmax
  simpa only [max_self] using hr

end Lemma8

/-!
## Section 2: Theorem 9 (`O(n^{2/3} log^{1/2} n)` Depth-2 Randomized Upper Bound, `[KP17-E5, E6]`)

Partition `Fin n` into `m = (n + p - 1) / p` contiguous blocks `B_j` (`p = 2 * q`) padded uniformly
by virtual weights `c1_j = (p - |B_j|) / 2`, emit `2 * h` gates `[q - h + 1 .. q + h]` per block
(`[KP17-E5]`), and take the unweighted top majority. Error reduces to block-weight concentration via
`exists_minterm_le`/`exists_maxterm_ge`, monotonicity, and `probEvent_perm_weightOn_two_sided`
(`[KP17-E6]`).
-/

section Theorem9

/-- Contiguous coordinate block `j` of length at most `p` in `Fin n`. -/
def blockSet (n p : Nat) (j : Fin ((n + p - 1) / p)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => j.val * p ≤ i.val ∧ i.val < (j.val + 1) * p

/-- Distinct blocks `blockSet n p j₁` and `blockSet n p j₂` are disjoint. -/
theorem blockSet_disjoint {n p : Nat} {j₁ j₂ : Fin ((n + p - 1) / p)} (hne : j₁ ≠ j₂) :
    Disjoint (blockSet n p j₁) (blockSet n p j₂) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
  have hjne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hjne with hlt | hgt
  · have hmul : (j₁.val + 1) * p ≤ j₂.val * p := Nat.mul_le_mul_right p hlt
    omega
  · have hmul : (j₂.val + 1) * p ≤ j₁.val * p := Nat.mul_le_mul_right p hgt
    omega

/-- The blocks `blockSet n p j` cover `Fin n` whenever `1 ≤ n` and `1 ≤ p`. -/
theorem blockSet_biUnion {n p : Nat} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (Finset.univ : Finset (Fin ((n + p - 1) / p))).biUnion (blockSet n p) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blockSet, Finset.mem_filter]
  constructor
  · intro _; trivial
  · intro _
    have hlt_mul : i.val < ((n + p - 1) / p) * p := by
      have hdiv : ((n + p - 1) / p) * p + (n + p - 1) % p = n + p - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (n + p - 1) p
      have hmod : (n + p - 1) % p < p := Nat.mod_lt _ hp
      have hilt : i.val < n := i.isLt
      omega
    have hj_lt : i.val / p < (n + p - 1) / p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    refine ⟨⟨i.val / p, hj_lt⟩, ?_, ?_⟩
    · exact Nat.div_mul_le_self i.val p
    · have hdiv := Nat.div_add_mod i.val p
      have hmod : i.val % p < p := Nat.mod_lt _ hp
      nlinarith only [hdiv, hmod]

/-- Each block `blockSet n p j` has cardinality at most `p` whenever `1 ≤ p`. -/
theorem card_blockSet_le {n p : Nat} (_hp : 1 ≤ p) (j : Fin ((n + p - 1) / p)) :
    (blockSet n p j).card ≤ p := by
  have hcard : (blockSet n p j).card ≤ (Finset.Ico (j.val * p) ((j.val + 1) * p)).card := by
    refine Finset.card_le_card_of_injOn Fin.val
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi
        simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr hi'))
      (fun a _ b _ h => Fin.ext h)
  have hIco : (Finset.Ico (j.val * p) ((j.val + 1) * p)).card = p := by
    rw [Nat.card_Ico]
    have hexp : (j.val + 1) * p = j.val * p + p := by ring
    omega
  omega

/-- Non-final blocks (`j.val + 1 < (n + p - 1) / p`) have exact cardinality `p`. -/
theorem card_blockSet_eq_of_lt {n p : Nat} (hp : 1 ≤ p) {j : Fin ((n + p - 1) / p)}
    (hlt : j.val + 1 < (n + p - 1) / p) :
    (blockSet n p j).card = p := by
  have hexp : (j.val + 1) * p = j.val * p + p := by ring
  have hmul_le : (j.val + 1) * p ≤ n := by
    have hm1 : 1 ≤ (n + p - 1) / p := by omega
    have hlt' : (j.val + 1) + 1 ≤ (n + p - 1) / p := by omega
    have hdiv : ((n + p - 1) / p) * p + (n + p - 1) % p = n + p - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (n + p - 1) p
    have hm_le : ((j.val + 1) + 1) * p ≤ ((n + p - 1) / p) * p :=
      Nat.mul_le_mul_right p hlt'
    have hsum : (j.val + 1) * p + p = ((j.val + 1) + 1) * p := by ring
    omega
  have heq : blockSet n p j = (Finset.univ : Finset (Fin p)).image
      fun d : Fin p => ⟨j.val * p + d.val, by
        have hd := d.isLt
        have hsum : j.val * p + d.val < (j.val + 1) * p := by omega
        exact lt_of_lt_of_le hsum hmul_le⟩ := by
    ext i
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨i.val - j.val * p, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨d, rfl⟩
      have hd := d.isLt
      dsimp only
      exact ⟨Nat.le_add_right _ _, by omega⟩
  have hinj : Function.Injective (fun d : Fin p =>
      (⟨j.val * p + d.val, by
        have hd := d.isLt
        have hsum : j.val * p + d.val < (j.val + 1) * p := by omega
        exact lt_of_lt_of_le hsum hmul_le⟩ : Fin n)) := by
    intro a b h
    have hv := congrArg (Fin.val (n := n)) h
    dsimp only at hv
    exact Fin.ext (by omega)
  rw [heq, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]

/-- Exact cardinality of the final block `j = (n + p - 1) / p - 1`. -/
theorem card_blockSet_last {n p : Nat} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    let m : Nat := (n + p - 1) / p
    have hm : 1 ≤ m := Nat.div_pos (by omega) hp
    (blockSet n p ⟨m - 1, by omega⟩).card = n - (m - 1) * p := by
  intro m hm
  have hdiv : m * p + (n + p - 1) % p = n + p - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (n + p - 1) p
  have hmod : (n + p - 1) % p < p := Nat.mod_lt _ hp
  have hmul_m : (m - 1) * p + p = m * p := by
    calc (m - 1) * p + p = ((m - 1) + 1) * p := by ring
      _ = m * p := by rw [Nat.sub_add_cancel hm]
  have hlt_n : (m - 1) * p < n := by omega
  have hn_le : n ≤ m * p := by omega
  let rem : Nat := n - (m - 1) * p
  have hrem_lt : rem ≤ p := by dsimp [rem]; omega
  have heq : blockSet n p ⟨m - 1, by omega⟩ =
      (Finset.univ : Finset (Fin rem)).image fun d : Fin rem =>
        ⟨(m - 1) * p + d.val, by have hd := d.isLt; dsimp [rem] at hd; omega⟩ := by
    ext i
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      have hi2 : i.val < n := i.isLt
      refine ⟨⟨i.val - (m - 1) * p, by dsimp [rem]; omega⟩, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨d, rfl⟩
      have hd := d.isLt
      dsimp [rem] at hd
      dsimp only
      have hmp' : (m - 1 + 1) * p = m * p := by rw [Nat.sub_add_cancel hm]
      rw [hmp']
      exact ⟨Nat.le_add_right _ _, by omega⟩
  have hinj : Function.Injective (fun d : Fin rem =>
      (⟨(m - 1) * p + d.val, by have hd := d.isLt; dsimp [rem] at hd; omega⟩ : Fin n)) := by
    intro a b h
    have hv := congrArg (Fin.val (n := n)) h
    dsimp only at hv
    exact Fin.ext (by omega)
  rw [heq, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]

/-- Total block weight `∑ j, weightOn (blockSet n p j) A` equals `hammingWeight A`. -/
theorem sum_weightOn_blockSet {n p : Nat} (hn : 1 ≤ n) (hp : 1 ≤ p) (A : Assign n) :
    (∑ j : Fin ((n + p - 1) / p), weightOn (blockSet n p j) A) = hammingWeight A := by
  unfold weightOn hammingWeight
  have hpart : (Finset.univ.filter fun i : Fin n => A i = true) =
      (Finset.univ : Finset (Fin ((n + p - 1) / p))).biUnion
        fun j => (blockSet n p j).filter fun i => A i = true := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hi
      have hun := blockSet_biUnion hn hp
      have hiU : i ∈ (Finset.univ : Finset (Fin ((n + p - 1) / p))).biUnion (blockSet n p) := by
        rw [hun]; exact Finset.mem_univ i
      rcases Finset.mem_biUnion.mp hiU with ⟨j, _, hj⟩
      exact ⟨j, hj, hi⟩
    · rintro ⟨j, _, hA⟩; exact hA
  rw [hpart, Finset.card_biUnion]
  intro j₁ _ j₂ _ hne
  exact Finset.disjoint_filter_filter (blockSet_disjoint hne)

/-- Sum of uniform block offsets `∑ j, (2 * q - (blockSet n (2 * q) j).card) / 2` equals
`((m * (2 * q)) - n) / 2`, where `m = (n + 2 * q - 1) / (2 * q)`. -/
theorem sum_c1_blockSet_eq {n q : Nat} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    let p : Nat := 2 * q
    let m : Nat := (n + p - 1) / p
    (∑ j : Fin m, (p - (blockSet n p j).card) / 2) = (m * p - n) / 2 := by
  intro p m
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hm : 1 ≤ m := Nat.div_pos (by omega) hp
  let jlast : Fin m := ⟨m - 1, by omega⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun j => (p - (blockSet n p j).card) / 2) (Finset.mem_univ jlast)
  have hzeros : ∑ j ∈ Finset.univ.erase jlast, (p - (blockSet n p j).card) / 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjne : j ≠ jlast := (Finset.mem_erase.mp hj).1
    have hlt : j.val + 1 < m := by
      have h1 : j.val ≠ m - 1 := fun h => hjne (Fin.ext h)
      omega
    rw [card_blockSet_eq_of_lt hp hlt]
    simp
  have hlast := card_blockSet_last hn hp
  have hdiv : m * p + (n + p - 1) % p = n + p - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (n + p - 1) p
  have hmod : (n + p - 1) % p < p := Nat.mod_lt _ hp
  have hmp_ge_n : n ≤ m * p := by omega
  have hp_sub : p - (blockSet n p jlast).card = m * p - n := by
    rw [show (blockSet n p jlast).card = n - (m - 1) * p from hlast]
    have hmp : (m - 1) * p + p = m * p := by
      calc (m - 1) * p + p = ((m - 1) + 1) * p := by ring
        _ = m * p := by rw [Nat.sub_add_cancel hm]
    omega
  rw [hp_sub, hzeros, add_zero] at hsplit
  exact hsplit.symm

/-- Single bottom threshold gate in `blockMajDepth2`: tests whether padded block weight
`weightOn (blockSet n (2*q) j) A + c1 j` is at least `(q - h) + off.val + 1`. -/
def blockWindowGate (n q h : Nat)
    (j : Fin ((n + 2 * q - 1) / (2 * q))) (off : Fin (2 * h)) : PosThrGate n :=
  let p := 2 * q
  let S := blockSet n p j
  let c1 := (p - S.card) / 2
  let θ := (q - h) + off.val + 1
  if c1 ≤ θ then PosThrGate.ofSubVars S (θ - c1)
  else ⟨[], 0⟩

/-- Each `blockWindowGate` has `totalWeight ≤ 2 * q`. -/
theorem totalWeight_blockWindowGate_le {n q h : Nat} (hq : 1 ≤ q)
    (j : Fin ((n + 2 * q - 1) / (2 * q))) (off : Fin (2 * h)) :
    (blockWindowGate n q h j off).totalWeight ≤ 2 * q := by
  unfold blockWindowGate
  dsimp only
  split_ifs
  · rw [PosThrGate.totalWeight_ofSubVars]
    exact card_blockSet_le (by omega) j
  · simp [PosThrGate.totalWeight]

/-- Exact evaluation formula for `blockWindowGate` with uniform remainder padding `c1`. -/
theorem eval_blockWindowGate {n q h : Nat}
    (j : Fin ((n + 2 * q - 1) / (2 * q))) (off : Fin (2 * h)) (A : Assign n) :
    (blockWindowGate n q h j off).eval A =
      decide ((q - h) + off.val + 1 ≤
        weightOn (blockSet n (2 * q) j) A + (2 * q - (blockSet n (2 * q) j).card) / 2) := by
  unfold blockWindowGate
  dsimp only
  split_ifs with hle
  · rw [PosThrGate.eval_ofSubVars]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · have htr : (({ terms := [], threshold := 0 } : PosThrGate n)).eval A = true := by
      simp [PosThrGate.eval, PosThrGate.evalWeight]
    rw [htr]
    symm
    rw [decide_eq_true_eq]
    omega

/-- **KP17 Theorem 9 Depth-2 Block-Sorted Majority Construction (`[KP17-E5]`):**
Partitions `Fin n` into `m = (n + 2*q - 1) / (2*q)` blocks of size `≤ 2*q` and emits ONLY the
`2 * h` middle threshold gates `[q - h + 1 .. q + h]` per block (`m * (2 * h)` bottom gates
total), with unweighted majority at the top gate. -/
def blockMajDepth2 (n q h : Nat) (_hn : 1 ≤ n) (hq : 1 ≤ q) (hh : 1 ≤ h) (_hhq : h ≤ q) :
    MajDepth2 n (max (2 * q) (((n + 2 * q - 1) / (2 * q)) * (2 * h))) :=
  let m : Nat := (n + 2 * q - 1) / (2 * q)
  have h2h : 1 ≤ 2 * h := by omega
  let gs : List (PosThrGate n) :=
    (List.finRange (m * (2 * h))).map fun idx : Fin (m * (2 * h)) =>
      have hj : idx.val / (2 * h) < m :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm m (2 * h)))
      blockWindowGate n q h ⟨idx.val / (2 * h), hj⟩ ⟨idx.val % (2 * h), Nat.mod_lt _ h2h⟩
  { bottom := gs
    top := PosThrGate.majOfList (List.finRange gs.length)
    bottom_len := by
      dsimp [gs]
      rw [List.length_map, List.length_finRange]
      exact le_max_right _ _
    bottom_fanIn := by
      intro g hg
      dsimp [gs] at hg
      rw [List.mem_map] at hg
      rcases hg with ⟨idx, _, rfl⟩
      exact le_trans (totalWeight_blockWindowGate_le hq _ _) (le_max_left _ _)
    top_fanIn := by
      unfold PosThrGate.majOfList
      rw [PosThrGate.totalWeight_ofVars, List.length_finRange]
      dsimp [gs]
      rw [List.length_map, List.length_finRange]
      exact le_max_right _ _ }

/-- Whenever every block's padded weight `weightOn (blockSet n (2*q) j) A + c1 j` lies in
`[q - h, q + h]`, `blockMajDepth2` computes `MAJ_n(A)` with ZERO error (`[KP17-E5]`). -/
theorem blockMajDepth2_eval_eq_of_blocks_in_window {n q h : Nat}
    (hn : 1 ≤ n) (hq : 1 ≤ q) (hh : 1 ≤ h) (hhq : h ≤ q) (A : Assign n)
    (hwin : ∀ j : Fin ((n + 2 * q - 1) / (2 * q)),
      let v : Nat := weightOn (blockSet n (2 * q) j) A +
        (2 * q - (blockSet n (2 * q) j).card) / 2
      q - h ≤ v ∧ v ≤ q + h) :
    (blockMajDepth2 n q h hn hq hh hhq).eval A = majN n A := by
  let p : Nat := 2 * q
  let m : Nat := (n + p - 1) / p
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hm : 1 ≤ m := Nat.div_pos (by omega) hp
  have h2h : 1 ≤ 2 * h := by omega
  let v : Fin m → Nat := fun j =>
    weightOn (blockSet n p j) A + (p - (blockSet n p j).card) / 2
  let gs : List (PosThrGate n) :=
    (List.finRange (m * (2 * h))).map fun idx : Fin (m * (2 * h)) =>
      have hj : idx.val / (2 * h) < m :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm m (2 * h)))
      blockWindowGate n q h ⟨idx.val / (2 * h), hj⟩ ⟨idx.val % (2 * h), Nat.mod_lt _ h2h⟩
  have hgs_len : gs.length = m * (2 * h) := by
    dsimp [gs]; rw [List.length_map, List.length_finRange]
  have htop_len : (List.finRange gs.length).length = m * (2 * h) := by
    rw [List.length_finRange, hgs_len]
  have hcount :
      (List.finRange gs.length).countP (fun k => gs[k].eval A) =
        ∑ j : Fin m, (v j - (q - h)) := by
    rw [List.countP_eq_length_filter]
    have hnodup : ((List.finRange gs.length).filter (fun k => gs[k].eval A)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hfin_eq :
        ((List.finRange gs.length).filter (fun k => gs[k].eval A)).toFinset.card =
          (Finset.univ.filter fun idx : Fin (m * (2 * h)) =>
            (q - h) + idx.val % (2 * h) + 1 ≤
              v ⟨idx.val / (2 * h),
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm m (2 * h)))⟩).card := by
      refine Finset.card_bij (fun k _ => ⟨k.val, by omega⟩) ?_ ?_ ?_
      · intro k hk
        rw [List.mem_toFinset, List.mem_filter] at hk
        have hk2 := hk.2
        have hkm2h : k.val < m * (2 * h) := by omega
        have hjlt : k.val / (2 * h) < m :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hkm2h (mul_comm m (2 * h)))
        have heval : gs[k].eval A = decide ((q - h) + k.val % (2 * h) + 1 ≤
            v ⟨k.val / (2 * h), hjlt⟩) := by
          dsimp [gs]
          simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]
          exact eval_blockWindowGate ⟨k.val / (2 * h), hjlt⟩ ⟨k.val % (2 * h), Nat.mod_lt _ h2h⟩ A
        rw [heval, decide_eq_true_eq] at hk2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩
      · intro a _ b _ hab
        exact Fin.ext (congrArg (Fin.val (n := m * (2 * h))) hab)
      · intro idx hidx
        have hidx2 := (Finset.mem_filter.mp hidx).2
        refine ⟨⟨idx.val, by omega⟩, ?_, Fin.ext rfl⟩
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        dsimp [gs]
        simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]
        rw [eval_blockWindowGate]
        exact decide_eq_true_eq.mpr hidx2
    rw [hfin_eq]
    have hprod_eq :
        (Finset.univ.filter fun idx : Fin (m * (2 * h)) =>
            (q - h) + idx.val % (2 * h) + 1 ≤
              v ⟨idx.val / (2 * h),
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm m (2 * h)))⟩).card =
          ∑ j : Fin m, (Finset.univ.filter fun off : Fin (2 * h) =>
            (q - h) + off.val + 1 ≤ v j).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun idx : Fin (m * (2 * h)) =>
          (⟨idx.val / (2 * h),
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm m (2 * h)))⟩ : Fin m))
        (t := (Finset.univ : Finset (Fin m)))]
      · refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.card_bij
          (fun idx _ => ⟨idx.val % (2 * h), Nat.mod_lt _ h2h⟩) ?_ ?_ ?_
        · intro idx hidx
          have hmem := Finset.mem_filter.mp hidx
          have hc1 := (Finset.mem_filter.mp hmem.1).2
          have hj_val : idx.val / (2 * h) = j.val := congrArg (Fin.val (n := m)) hmem.2
          have hj_eq : (⟨idx.val / (2 * h),
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm m (2 * h)))⟩ : Fin m) = j :=
            Fin.ext hj_val
          rw [hj_eq] at hc1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
        · intro a ha b hb hmod
          have ha_j : a.val / (2 * h) = j.val :=
            congrArg (Fin.val (n := m)) (Finset.mem_filter.mp ha).2
          have hb_j : b.val / (2 * h) = j.val :=
            congrArg (Fin.val (n := m)) (Finset.mem_filter.mp hb).2
          have hmod_eq : a.val % (2 * h) = b.val % (2 * h) :=
            congrArg (Fin.val (n := 2 * h)) hmod
          exact Fin.ext (by
            have hda := Nat.div_add_mod a.val (2 * h)
            have hdb := Nat.div_add_mod b.val (2 * h)
            rw [← hda, ← hdb, ha_j, hb_j, hmod_eq])
        · intro off hoff
          have hoff2 := (Finset.mem_filter.mp hoff).2
          have hlt_prod : j.val * (2 * h) + off.val < m * (2 * h) := by
            have h1 := j.isLt
            have h2 := off.isLt
            nlinarith only [h1, h2]
          let idx : Fin (m * (2 * h)) := ⟨j.val * (2 * h) + off.val, hlt_prod⟩
          have hdiv : idx.val / (2 * h) = j.val := by
            rw [show idx.val = off.val + (2 * h) * j.val by dsimp [idx]; ring,
              Nat.add_mul_div_left _ _ h2h, Nat.div_eq_of_lt off.isLt, Nat.zero_add]
          have hmod : idx.val % (2 * h) = off.val := by
            rw [show idx.val = off.val + (2 * h) * j.val by dsimp [idx]; ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt off.isLt]
          refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [show (⟨idx.val / (2 * h), _⟩ : Fin m) = j from Fin.ext hdiv, hmod]
            exact hoff2
          · exact Fin.ext hdiv
          · exact Fin.ext hmod
      · intro idx _; exact Finset.mem_univ _
    rw [hprod_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjw := hwin j
    rw [show v j - (q - h) = (Finset.univ : Finset (Fin (v j - (q - h)))).card by simp]
    refine Finset.card_bij
      (s := Finset.univ.filter fun off : Fin (2 * h) => (q - h) + off.val + 1 ≤ v j)
      (t := (Finset.univ : Finset (Fin (v j - (q - h)))))
      (fun off hoff =>
        ⟨off.val, by
          have hoff' := (Finset.mem_filter.mp hoff).2
          omega⟩)
      ?_ ?_ ?_
    · intro off _
      exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (congrArg (Fin.val (n := v j - (q - h))) hab)
    · intro d _
      have hd := d.isLt
      have hle_2h : v j - (q - h) ≤ 2 * h := by
        dsimp [v, p] at hjw ⊢; omega
      have hdv : (q - h) + d.val + 1 ≤ v j := by omega
      refine ⟨⟨d.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩, Fin.ext rfl⟩
  have heval_iff : (blockMajDepth2 n q h hn hq hh hhq).eval A = true ↔ majN n A = true := by
    unfold blockMajDepth2 MajDepth2.eval
    dsimp only
    rw [PosThrGate.eval_majOfList, decide_eq_true_eq, htop_len, hcount, majN_eq_true_iff]
    have hsum_v : (∑ j : Fin m, v j) = hammingWeight A + (m * p - n) / 2 := by
      dsimp [v]
      rw [Finset.sum_add_distrib, sum_weightOn_blockSet hn hp A, sum_c1_blockSet_eq hn hq]
    have hsum_sub :
        (∑ j : Fin m, (v j - (q - h))) + m * (q - h) = ∑ j : Fin m, v j := by
      have hconst : ∑ _j : Fin m, (q - h) = m * (q - h) := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      rw [← hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjw := hwin j
      dsimp [v, p] at hjw ⊢
      omega
    have hdiv : m * p + (n + p - 1) % p = n + p - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (n + p - 1) p
    have hmod : (n + p - 1) % p < p := Nat.mod_lt _ hp
    have hmp_ge_n : n ≤ m * p := by omega
    have hmp_2mq : m * p = 2 * (m * q) := by dsimp [p]; ring
    have hm2h_2mh : m * (2 * h) = 2 * (m * h) := by ring
    rw [hmp_2mq] at hmp_ge_n hsum_v
    rw [hm2h_2mh]
    have hmq_id : m * q = (n + 1) / 2 + (2 * (m * q) - n) / 2 := by omega
    have hsub_h : m * (q - h) + m * h = m * q := by
      have : (q - h) + h = q := by omega
      nlinarith only [this]
    omega
  exact Bool.eq_iff_iff.mpr heval_iff

/-- Finite union bound for `probEvent` over `Fin m`. -/
theorem probEvent_exists_fin_le {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) :
    ∀ {m : Nat} (P : Fin m → Ω → Prop) [∀ j, DecidablePred (P j)],
      probEvent D (fun ω => ∃ j : Fin m, P j ω) ≤ ∑ j : Fin m, probEvent D (P j)
  | 0, P, _ => by
      unfold probEvent
      simp only [Finset.sum_empty]
      have hempty : (Finset.univ.filter fun ω : Ω => ∃ j : Fin 0, P j ω) = ∅ := by
        ext ω; simp
      simp [← Finset.sum_filter, hempty]
  | m + 1, P, _ => by
      have hor := probEvent_or_le D (P 0) (fun ω => ∃ j : Fin m, P j.succ ω)
      have hrec := probEvent_exists_fin_le D (fun j : Fin m => P j.succ)
      rw [Fin.sum_univ_succ]
      have hpr_eq : probEvent D (fun ω => ∃ j : Fin (m + 1), P j ω) =
          probEvent D (fun ω => P 0 ω ∨ ∃ j : Fin m, P j.succ ω) := by
        unfold probEvent; congr 1; funext ω
        have hp : (∃ j : Fin (m + 1), P j ω) ↔ (P 0 ω ∨ ∃ j : Fin m, P j.succ ω) :=
          Fin.exists_fin_succ
        simp only [hp]
      rw [hpr_eq]
      exact le_trans hor (add_le_add le_rfl hrec)

/-- Elementary bound `Real.log x ≤ 6 * x ^ (1 / 6 : ℝ)` for all `1 ≤ x`. -/
private theorem real_log_le_six_rpow_one_sixth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by
  have hx0 : 0 < x := by linarith only [hx]
  have h16 : (1 : ℝ) / 6 * Real.log x = Real.log (x ^ ((1 : ℝ) / 6)) :=
    (Real.log_rpow hx0 ((1 : ℝ) / 6)).symm
  have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 6))
  linarith only [h16, hsub]

/-- Core `Theorem 9` probability bound for a single balanced parameter triple `(n, q, h)`. -/
private theorem blockMajDepth2_perm_err_le {n q h : Nat}
    (hn : 4 ≤ n) (hq : 1 ≤ q) (hh : 2 ≤ h) (hhq : h ≤ q)
    (h4hn : 4 * h ≤ n) (h4qn : 4 * q ≤ n) (A : Assign n) :
    let p : Nat := 2 * q
    let m : Nat := (n + p - 1) / p
    let C₀ := blockMajDepth2 n q h (by omega) hq (by omega) hhq
    probEvent (unifProbDist (Equiv.Perm (Fin n)))
        (fun σ => (C₀.permute σ).eval A ≠ majN n A) ≤
      (m : ℝ) * (2 * Real.exp (-2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ))) := by
  intro p m C₀
  have hn1 : 1 ≤ n := by omega
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hh1 : 1 ≤ h := by omega
  have hpn : p ≤ n := by dsimp [p]; omega
  -- Reduce arbitrary `A` to a minterm or maxterm `A₀` via monotonicity.
  have hA0_ex : ∃ A₀ : Assign n,
      (hammingWeight A₀ = (n + 1) / 2 ∨ hammingWeight A₀ = (n - 1) / 2) ∧
      ∀ σ : Equiv.Perm (Fin n),
        (C₀.permute σ).eval A ≠ majN n A → (C₀.permute σ).eval A₀ ≠ majN n A₀ := by
    rcases Bool.dichotomy (majN n A) with hmaj | hmaj
    · obtain ⟨A₀, hA0_max, hle⟩ := exists_maxterm_ge hn1 hmaj
      refine ⟨A₀, Or.inr ((isMaxterm_iff_hammingWeight hn1 A₀).mp hA0_max), fun σ hσ => ?_⟩
      have hAt : (C₀.permute σ).eval A = true := by
        cases hc : (C₀.permute σ).eval A
        · exfalso; exact hσ (hc.trans hmaj.symm)
        · rfl
      have hA0t : (C₀.permute σ).eval A₀ = true := (C₀.permute σ).eval_monotone hle hAt
      rw [hA0t, hA0_max.1]; decide
    · obtain ⟨A₀, hA0_min, hle⟩ := exists_minterm_le hn1 hmaj
      refine ⟨A₀, Or.inl ((isMinterm_iff_hammingWeight hn1 A₀).mp hA0_min), fun σ hσ => ?_⟩
      have hAf : (C₀.permute σ).eval A = false := by
        cases hc : (C₀.permute σ).eval A
        · rfl
        · exfalso; exact hσ (hc.trans hmaj.symm)
      have hA0f : (C₀.permute σ).eval A₀ = false := by
        cases hc : (C₀.permute σ).eval A₀
        · rfl
        · exfalso
          have hAt := (C₀.permute σ).eval_monotone hle hc
          rw [hAt] at hAf; cases hAf
      rw [hA0f, hA0_min.1]; decide
  obtain ⟨A₀, hA0_w, hA0_mono⟩ := hA0_ex
  have hprob_mono : probEvent (unifProbDist (Equiv.Perm (Fin n)))
      (fun σ => (C₀.permute σ).eval A ≠ majN n A) ≤
      probEvent (unifProbDist (Equiv.Perm (Fin n)))
        (fun σ => (C₀.permute σ).eval A₀ ≠ majN n A₀) :=
    probEvent_mono (unifProbDist (Equiv.Perm (Fin n))) hA0_mono
  -- Contrapositive of `blockMajDepth2_eval_eq_of_blocks_in_window`: at least one block exits `[q-h, q+h]`.
  let Bad : Fin m → Equiv.Perm (Fin n) → Prop := fun j σ =>
    let v : Nat := weightOn (blockSet n p j) (fun i => A₀ (σ i)) +
      (p - (blockSet n p j).card) / 2
    ¬(q - h ≤ v ∧ v ≤ q + h)
  have hbad_sub : ∀ σ : Equiv.Perm (Fin n),
      (C₀.permute σ).eval A₀ ≠ majN n A₀ → ∃ j : Fin m, Bad j σ := by
    intro σ hσ
    by_contra hnone
    push Not at hnone
    have heval := blockMajDepth2_eval_eq_of_blocks_in_window hn1 hq hh1 hhq (fun i => A₀ (σ i)) hnone
    rw [MajDepth2.eval_permute] at hσ
    change (blockMajDepth2 n q h hn1 hq hh1 hhq).eval (fun i => A₀ (σ i)) ≠ majN n A₀ at hσ
    rw [heval, majN_comp_perm] at hσ
    exact hσ rfl
  have hprob_bad : probEvent (unifProbDist (Equiv.Perm (Fin n)))
      (fun σ => (C₀.permute σ).eval A₀ ≠ majN n A₀) ≤
      ∑ j : Fin m, probEvent (unifProbDist (Equiv.Perm (Fin n))) (Bad j) :=
    le_trans (probEvent_mono _ hbad_sub) (probEvent_exists_fin_le _ Bad)
  -- Bound each block's failure probability via hypergeometric Hoeffding (`[KP17-E6]`).
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hwA0_mid : |(hammingWeight A₀ : ℝ) / (n : ℝ) - 1 / 2| ≤ 1 / (n : ℝ) := by
    have hnat : 2 * hammingWeight A₀ ≤ n + 1 ∧ n ≤ 2 * hammingWeight A₀ + 2 := by
      rcases hA0_w with h1 | h2 <;> omega
    have hr1 : 2 * (hammingWeight A₀ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat.1
    have hr2 : (n : ℝ) ≤ 2 * (hammingWeight A₀ : ℝ) + 2 := by exact_mod_cast hnat.2
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add]
      have : (hammingWeight A₀ : ℝ) ≤ (n : ℝ) / 2 + 1 := by linarith only [hr1]
      calc (hammingWeight A₀ : ℝ) / (n : ℝ)
          ≤ ((n : ℝ) / 2 + 1) / (n : ℝ) := div_le_div_of_nonneg_right this hn_pos.le
        _ = 1 / (n : ℝ) + 1 / 2 := by field_simp [hn_pos.ne']; ring
    · rw [sub_le_iff_le_add]
      have : (n : ℝ) / 2 - 1 ≤ (hammingWeight A₀ : ℝ) := by linarith only [hr2]
      calc (1 : ℝ) / 2
          = ((n : ℝ) / 2) / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ ((hammingWeight A₀ : ℝ) + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [this]) hn_pos.le
        _ = 1 / (n : ℝ) + (hammingWeight A₀ : ℝ) / (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
  have hblock_le : ∀ j : Fin m,
      probEvent (unifProbDist (Equiv.Perm (Fin n))) (Bad j) ≤
        2 * Real.exp (-2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ)) := by
    intro j
    let S := blockSet n p j
    let s := S.card
    have hsp : s ≤ p := card_blockSet_le hp j
    by_cases hs : s < 2 * h
    · have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Bad j σ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ hbad
        apply hbad
        have hwle : weightOn S (fun i => A₀ (σ i)) ≤ s := weightOn_le S _
        dsimp [S, s, p] at hwle hsp hs ⊢
        omega
      unfold probEvent
      simp only [← Finset.sum_filter, hempty, Finset.sum_empty]
      positivity
    · push Not at hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      let η : ℝ := ((h : ℝ) - 1) / (s : ℝ)
      have hη0 : 0 ≤ η := div_nonneg (by
        have hh_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
        linarith only [hh_r]) hs_pos.le
      have hη_ub : η ≤ 1 / 2 - 1 / (2 * (h : ℝ)) := by
        have hs2h : (2 : ℝ) * (h : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hh1_r : (0 : ℝ) ≤ (h : ℝ) - 1 := by
          have hh_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
          linarith only [hh_r]
        have hdiv := div_le_div_of_nonneg_left hh1_r (by positivity : (0 : ℝ) < 2 * (h : ℝ)) hs2h
        have hid : ((h : ℝ) - 1) / (2 * (h : ℝ)) = 1 / 2 - 1 / (2 * (h : ℝ)) := by
          field_simp [hh_pos.ne']
        linarith only [hdiv, hid]
      have h1hn : 1 / (n : ℝ) < 1 / (2 * (h : ℝ)) := by
        have hlt : (2 * (h : ℝ)) < (n : ℝ) := by exact_mod_cast (by omega : 2 * h < n)
        exact div_lt_div_of_pos_left one_pos (by positivity) hlt
      have hw_bounds := abs_le.mp hwA0_mid
      have hlo : η ≤ (hammingWeight A₀ : ℝ) / (n : ℝ) := by
        linarith only [hη_ub, h1hn, hw_bounds.1]
      have hhi : (hammingWeight A₀ : ℝ) / (n : ℝ) + η ≤ 1 := by
        linarith only [hη_ub, h1hn, hw_bounds.2]
      have hsub_ev : ∀ σ : Equiv.Perm (Fin n),
          Bad j σ →
          η * (s : ℝ) ≤ |(weightOn S (fun i => A₀ (σ i)) : ℝ) -
            ((hammingWeight A₀ : ℝ) / (n : ℝ)) * (s : ℝ)| := by
        intro σ hσ
        by_contra hlt_ev
        push Not at hlt_ev
        apply hσ
        have h1 : |(weightOn S (fun i => A₀ (σ i)) : ℝ) -
            ((hammingWeight A₀ : ℝ) / (n : ℝ)) * (s : ℝ)| < (h : ℝ) - 1 := by
          have hid : η * (s : ℝ) = (h : ℝ) - 1 := div_mul_cancel₀ _ hs_pos.ne'
          linarith only [hlt_ev, hid]
        have h2 : |(((hammingWeight A₀ : ℝ) / (n : ℝ) - 1 / 2) * (s : ℝ))| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg hs_pos.le]
          have hsn_r : (s : ℝ) ≤ (n : ℝ) / 2 := by
            have h2s : 2 * s ≤ n := by dsimp [S, s, p] at hsp ⊢; omega
            have h2s_r : 2 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2s
            linarith only [h2s_r]
          calc |(hammingWeight A₀ : ℝ) / (n : ℝ) - 1 / 2| * (s : ℝ)
              ≤ (1 / (n : ℝ)) * ((n : ℝ) / 2) :=
                  mul_le_mul hwA0_mid hsn_r hs_pos.le (by positivity)
            _ = 1 / 2 := by field_simp [hn_pos.ne']
        have h3 : |(s : ℝ) / 2 + (((p - s) / 2 : Nat) : ℝ) - (q : ℝ)| ≤ 1 / 2 := by
          have hnat_bd : p - 1 ≤ s + 2 * ((p - s) / 2) ∧ s + 2 * ((p - s) / 2) ≤ p := by omega
          have hr_lo : (p : ℝ) - 1 ≤ (s : ℝ) + 2 * (((p - s) / 2 : Nat) : ℝ) := by
            have : p ≤ s + 2 * ((p - s) / 2) + 1 := by omega
            have h' : (p : ℝ) ≤ (s : ℝ) + 2 * (((p - s) / 2 : Nat) : ℝ) + 1 := by exact_mod_cast this
            linarith only [h']
          have hr_hi : (s : ℝ) + 2 * (((p - s) / 2 : Nat) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast hnat_bd.2
          have hp2q : (p : ℝ) = 2 * (q : ℝ) := by dsimp [p]; push_cast; ring
          rw [abs_sub_le_iff]
          constructor <;> linarith only [hr_lo, hr_hi, hp2q]
        have hv_abs : |(weightOn S (fun i => A₀ (σ i)) : ℝ) +
            (((p - s) / 2 : Nat) : ℝ) - (q : ℝ)| ≤ (h : ℝ) := by
          have hb1 := abs_lt.mp h1
          have hb2 := abs_le.mp h2
          have hb3 := abs_le.mp h3
          have heq1 : ((hammingWeight A₀ : ℝ) / (n : ℝ)) * (s : ℝ) =
              ((hammingWeight A₀ : ℝ) / (n : ℝ) - 1 / 2) * (s : ℝ) + (s : ℝ) / 2 := by ring
          rw [abs_sub_le_iff]
          constructor <;> linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, heq1]
        have hv_bds := abs_le.mp hv_abs
        have hqr : (q : ℝ) ≤ (weightOn S (fun i => A₀ (σ i)) : ℝ) +
            (((p - s) / 2 : Nat) : ℝ) + (h : ℝ) := by linarith only [hv_bds.1]
        have hql : (weightOn S (fun i => A₀ (σ i)) : ℝ) +
            (((p - s) / 2 : Nat) : ℝ) ≤ (q : ℝ) + (h : ℝ) := by linarith only [hv_bds.2]
        have hq_nat : q ≤ weightOn S (fun i => A₀ (σ i)) + (p - s) / 2 + h := by
          exact_mod_cast hqr
        have hq_nat2 : weightOn S (fun i => A₀ (σ i)) + (p - s) / 2 ≤ q + h := by
          exact_mod_cast hql
        dsimp [S, s, p] at hq_nat hq_nat2 ⊢
        omega
      have hhoeff := le_trans (probEvent_mono _ hsub_ev)
        (probEvent_perm_weightOn_two_sided hn1 S A₀ hη0 hlo hhi)
      have hexp_cmp : 2 * Real.exp (-2 * η ^ 2 * (s : ℝ)) ≤
          2 * Real.exp (-2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ)) := by
        have hid_s : 2 * η ^ 2 * (s : ℝ) = 2 * ((h : ℝ) - 1) ^ 2 / (s : ℝ) := by
          dsimp [η]; field_simp [hs_pos.ne']
        have hsp_r : (s : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsp
        have hnum_nn : 0 ≤ 2 * ((h : ℝ) - 1) ^ 2 := by positivity
        have hdiv_le : 2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ) ≤ 2 * ((h : ℝ) - 1) ^ 2 / (s : ℝ) :=
          div_le_div_of_nonneg_left hnum_nn hs_pos hsp_r
        have harg : -2 * η ^ 2 * (s : ℝ) ≤ -2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ) := by
          linarith only [hid_s, hdiv_le, show -2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ) =
            -(2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
      exact le_trans hhoeff hexp_cmp
  have hsum_le :
      (∑ j : Fin m, probEvent (unifProbDist (Equiv.Perm (Fin n))) (Bad j)) ≤
        (m : ℝ) * (2 * Real.exp (-2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ))) := by
    calc (∑ j : Fin m, probEvent (unifProbDist (Equiv.Perm (Fin n))) (Bad j))
        ≤ ∑ _j : Fin m, (2 * Real.exp (-2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ))) :=
            Finset.sum_le_sum fun j _ => hblock_le j
      _ = (m : ℝ) * (2 * Real.exp (-2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact le_trans hprob_mono (le_trans hprob_bad hsum_le)

/-- **KP17 Theorem 9 (Asymptotic `N₀ ≤ n` Form with `log n`):**
For every polynomial error exponent `d : Nat`, there exist `C > 0` and `N₀ : Nat` such that for
all `n ≥ N₀`, there exists a deterministic `C₀ : MajDepth2 n k` (`1 ≤ k`, `k ≤ C * n^{2/3} * √(log n)`)
whose uniform coordinate permutation achieves worst-case error at most `1 / n^d` on every
`A : Assign n`. -/
theorem theorem9_majDepth2_rand_ub (d : Nat) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : Nat, ∀ {n : Nat}, N₀ ≤ n →
      ∃ k : Nat, 1 ≤ k ∧
        (k : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
        ∃ C₀ : MajDepth2 n k, ∀ A : Assign n,
          probEvent (unifProbDist (Equiv.Perm (Fin n)))
            (fun σ => (C₀.permute σ).eval A ≠ majN n A) ≤ 1 / (n : ℝ) ^ d := by
  let M : Nat := Nat.ceil (6 * Real.sqrt ((d + 2 : Nat) : ℝ) + 4)
  let N₀ : Nat := max 512 (M ^ 4)
  let C : ℝ := 4 * Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 7
  refine ⟨C, by positivity, N₀, fun {n} hn => ?_⟩
  have hn512 : 512 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ^ 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn1 : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := by
      have ha := Real.add_one_le_exp (1 / 6 : ℝ)
      have he6 : Real.exp 1 ≤ (5 : ℝ) ^ 1 := by
        rw [pow_one]
        have hsub : 1 - (1 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 6 : ℝ))
          linarith only [this]
        have hinv : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
          rw [← inv_inv (Real.exp (1 / 6 : ℝ)), ← Real.exp_neg]
          have hpos : (0 : ℝ) < Real.exp (-(1 / 6 : ℝ)) := Real.exp_pos _
          rw [inv_le_comm₀ hpos (by norm_num)]
          linarith only [hsub]
        have he1 : Real.exp (1 : ℝ) = Real.exp (1 / 6 : ℝ) ^ 6 := by
          rw [← Real.exp_nat_mul]; norm_num
        calc Real.exp (1 : ℝ)
            = Real.exp (1 / 6 : ℝ) ^ 6 := he1
          _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le hinv 6
          _ ≤ 5 := by norm_num
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
      linarith only [he6, hn5]
    exact (Real.le_log_iff_exp_le hn_pos).mpr hexp
  have hsqlog_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogn1
  -- Integer bounds for `n^(1/3)` and `n^(1/4)` (`512 = 8^3 ≤ n`, `M^4 ≤ n`).
  have hn13_ge8 : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (Real.rpow_nonneg hn_pos.le _)
      (by norm_num : (0 : ℝ) < 3), ← Real.rpow_mul hn_pos.le]
    norm_num
    exact_mod_cast hn512
  have hn14_geM : (M : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_le_rpow_iff (Nat.cast_nonneg M) (Real.rpow_nonneg hn_pos.le _)
      (by norm_num : (0 : ℝ) < 4), ← Real.rpow_mul hn_pos.le]
    norm_num
    exact_mod_cast hnM
  have hn23_eq : (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hn23_ge64 : (64 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hn23_eq]; nlinarith only [hn13_ge8]
  have hn23_le_n : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  let q : Nat := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
  let p : Nat := 2 * q
  let h : Nat := Nat.ceil (Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ))) + 2
  have hq_lb : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_ub : (q : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le _)).le
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ (q : ℝ) := by linarith only [hq_lb, hn23_ge64]
    exact_mod_cast this
  have hp_ub : (p : ℝ) ≤ 3 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have : (p : ℝ) = 2 * (q : ℝ) := by dsimp [p]; push_cast; ring
    linarith only [this, hq_ub, hn23_ge64]
  have hp_le_n : p ≤ n := by
    have hr : (p : ℝ) ≤ (n : ℝ) := by
      have hmul : 3 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
        conv_rhs => rw [← hn23_le_n]
        nlinarith only [hn13_ge8, hn23_ge64]
      linarith only [hp_ub, hmul]
    exact_mod_cast hr
  have h4qn : 4 * q ≤ n := by
    have hr : 4 * (q : ℝ) ≤ (n : ℝ) := by
      have h1 : 4 * (q : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) + 4 := by linarith only [hq_ub]
      have h2 : 4 * (n : ℝ) ^ ((2 : ℝ) / 3) + 4 ≤ (n : ℝ) := by
        conv_rhs => rw [← hn23_le_n]
        nlinarith only [hn13_ge8, hn23_ge64]
      linarith only [h1, h2]
    exact_mod_cast hr
  have hlog_ub : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 6) :=
    real_log_le_six_rpow_one_sixth (by exact_mod_cast (by omega : 1 ≤ n))
  have hh_sq_ub : ((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ) ≤
      (6 * Real.sqrt ((d + 2 : Nat) : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 12)) ^ 2 := by
    have hd_pos : (0 : ℝ) ≤ ((d + 2 : Nat) : ℝ) := Nat.cast_nonneg _
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [hlogn1]
    have hrpow : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) =
        ((n : ℝ) ^ ((5 : ℝ) / 12)) ^ 2 := by
      rw [← Real.rpow_add hn_pos, sq, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    have hprod : ((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ) ≤
        ((d + 2 : Nat) : ℝ) * (3 * (n : ℝ) ^ ((2 : ℝ) / 3)) * (6 * (n : ℝ) ^ ((1 : ℝ) / 6)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hp_ub hd_pos) hlog_ub hlog_nn (by positivity)
    have h18 : ((d + 2 : Nat) : ℝ) * (3 * (n : ℝ) ^ ((2 : ℝ) / 3)) * (6 * (n : ℝ) ^ ((1 : ℝ) / 6)) =
        18 * ((d + 2 : Nat) : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 12)) ^ 2 := by
      rw [← hrpow]; ring
    have h36 : 18 * ((d + 2 : Nat) : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 12)) ^ 2 ≤
        (6 * Real.sqrt ((d + 2 : Nat) : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 12)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos]
      nlinarith only [show (0 : ℝ) ≤ ((n : ℝ) ^ ((5 : ℝ) / 12)) ^ 2 by positivity, hd_pos]
    linarith only [hprod, h18, h36]
  have hh_r_le : (h : ℝ) ≤ 6 * Real.sqrt ((d + 2 : Nat) : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 12) + 3 := by
    have hsq_le : Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤
        6 * Real.sqrt ((d + 2 : Nat) : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 12) := by
      rw [← Real.sqrt_sq (by positivity :
        0 ≤ 6 * Real.sqrt ((d + 2 : Nat) : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 12))]
      exact Real.sqrt_le_sqrt hh_sq_ub
    have hc : (Nat.ceil (Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ))) : ℝ) ≤
        Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have hh_eq : (h : ℝ) =
        (Nat.ceil (Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ))) : ℝ) + 2 := by
      dsimp [h]; push_cast; ring
    linarith only [hh_eq, hc, hsq_le]
  have hhq_r : (h : ℝ) ≤ (q : ℝ) := by
    have hM_le : 6 * Real.sqrt ((d + 2 : Nat) : ℝ) + 3 ≤ (M : ℝ) := by
      have hc := Nat.le_ceil (6 * Real.sqrt ((d + 2 : Nat) : ℝ) + 4)
      have hc' : (6 * Real.sqrt ((d + 2 : Nat) : ℝ) + 4) ≤ (M : ℝ) := hc
      linarith only [hc']
    have hn512_ge1 : 1 ≤ (n : ℝ) ^ ((5 : ℝ) / 12) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hn512_14 : (n : ℝ) ^ ((5 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 4) =
        (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul : (6 * Real.sqrt ((d + 2 : Nat) : ℝ) + 3) * (n : ℝ) ^ ((5 : ℝ) / 12) ≤
        (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (6 * Real.sqrt ((d + 2 : Nat) : ℝ) + 3) * (n : ℝ) ^ ((5 : ℝ) / 12)
          ≤ (M : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 12) := by
              exact mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((5 : ℝ) / 12) :=
              mul_le_mul_of_nonneg_right hn14_geM (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_comm, hn512_14]
    have hcomb : 6 * Real.sqrt ((d + 2 : Nat) : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 12) + 3 ≤
        (6 * Real.sqrt ((d + 2 : Nat) : ℝ) + 3) * (n : ℝ) ^ ((5 : ℝ) / 12) := by
      nlinarith only [hn512_ge1]
    linarith only [hh_r_le, hcomb, hmul, hq_lb]
  have hhq : h ≤ q := by exact_mod_cast hhq_r
  have hh2 : 2 ≤ h := by dsimp [h]; omega
  have h4hn : 4 * h ≤ n := by omega
  let m : Nat := (n + p - 1) / p
  let k : Nat := max p (m * (2 * h))
  have hk1 : 1 ≤ k := le_trans (by dsimp [p]; omega : 1 ≤ p) (le_max_left _ _)
  have hk_ub : (k : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
    have hp_k : (p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
      have hC7 : 7 ≤ C := by
        have hs0 : 0 ≤ 4 * Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) := by positivity
        dsimp [C]; linarith only [hs0]
      calc (p : ℝ)
          ≤ 3 * (n : ℝ) ^ ((2 : ℝ) / 3) := hp_ub
        _ ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * 1 := by
              nlinarith only [hC7, hn23_ge64]
        _ ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqlog_ge1 (by positivity)
    have hm_le : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hm_nat : m ≤ n / p + 1 := by
        dsimp [m]
        have hdiv := Nat.div_add_mod n p
        have hmod := Nat.mod_lt n (by dsimp [p]; omega : 0 < p)
        have hsum : n + p - 1 < (n / p + 2) * p := by
          have hexp : (n / p + 2) * p = p * (n / p) + 2 * p := by ring
          have hp1 : 1 ≤ p := by dsimp [p]; omega
          omega
        have hlt : (n + p - 1) / p < n / p + 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        omega
      have hm_r : (m : ℝ) ≤ (n : ℝ) / (p : ℝ) + 1 := by
        have hm1 : (m : ℝ) ≤ ((n / p : Nat) : ℝ) + 1 := by exact_mod_cast hm_nat
        have hndiv : ((n / p : Nat) : ℝ) ≤ (n : ℝ) / (p : ℝ) :=
          Nat.cast_div_le
        linarith only [hm1, hndiv]
      have hnp : (n : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have hp2 : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (p : ℝ) := by
          have : (p : ℝ) = 2 * (q : ℝ) := by dsimp [p]; push_cast; ring
          linarith only [this, hq_lb]
        calc (n : ℝ) / (p : ℝ)
            ≤ (n : ℝ) / (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
                div_le_div_of_nonneg_left hn_pos.le (by positivity) hp2
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
                have hne : (n : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by linarith only [hn23_ge64]
                rw [show (n : ℝ) / (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) =
                  ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) /
                    (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) by rw [hn23_le_n]]
                field_simp [hne]
      nlinarith only [hm_r, hnp, hn13_ge8]
    have hh_r_le2 : (h : ℝ) ≤
        (Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 3) * (n : ℝ) ^ ((1 : ℝ) / 3) *
          Real.sqrt (Real.log (n : ℝ)) := by
      have hsq_p : Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤
          Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (n : ℝ)) := by
        have hprod_p : ((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ) ≤
            (Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 3) *
              Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
          have hs3 : (Real.sqrt (3 * ((d + 2 : Nat) : ℝ))) ^ 2 = 3 * ((d + 2 : Nat) : ℝ) :=
            Real.sq_sqrt (by positivity)
          have hsn : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [sq, ← Real.rpow_add hn_pos]; norm_num
          have hsl : (Real.sqrt (Real.log (n : ℝ))) ^ 2 = Real.log (n : ℝ) :=
            Real.sq_sqrt (by linarith only [hlogn1])
          rw [mul_pow, mul_pow, hs3, hsn, hsl]
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [hlogn1]
          have hd_nn : (0 : ℝ) ≤ ((d + 2 : Nat) : ℝ) := Nat.cast_nonneg _
          have h1 := mul_le_mul_of_nonneg_left hp_ub hd_nn
          have h2 := mul_le_mul_of_nonneg_right h1 hlog_nn
          linarith only [h2]
        rw [← Real.sqrt_sq (by positivity :
          0 ≤ Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (n : ℝ)))]
        exact Real.sqrt_le_sqrt hprod_p
      have hc : (Nat.ceil (Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ))) : ℝ) ≤
          Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
      have hh_eq : (h : ℝ) =
          (Nat.ceil (Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ))) : ℝ) + 2 := by
        dsimp [h]; push_cast; ring
      have h3 : (3 : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
        nlinarith only [hn13_ge8, hsqlog_ge1]
      linarith only [hh_eq, hc, hsq_p, h3, show (Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 3) *
        (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) =
        Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) +
        3 * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) by ring]
    have hm2h_k : ((m * (2 * h) : Nat) : ℝ) ≤
        C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
      have hm2h_eq : ((m * (2 * h) : Nat) : ℝ) = 2 * ((m : ℝ) * (h : ℝ)) := by push_cast; ring
      have hmul : (m : ℝ) * (h : ℝ) ≤
          ((n : ℝ) ^ ((1 : ℝ) / 3)) * ((Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 3) *
            (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul hm_le hh_r_le2 (Nat.cast_nonneg h) (by positivity)
      have hid : 2 * (((n : ℝ) ^ ((1 : ℝ) / 3)) * ((Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 3) *
            (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)))) =
          (2 * Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 6) * (n : ℝ) ^ ((2 : ℝ) / 3) *
            Real.sqrt (Real.log (n : ℝ)) := by
        rw [show (n : ℝ) ^ ((1 : ℝ) / 3) * ((Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 3) *
            (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))) =
          (Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 3) *
            ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) * Real.sqrt (Real.log (n : ℝ)) by ring]
        rw [← hn23_eq]; ring
      have hC_ge : 2 * Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 6 ≤ C := by
        dsimp [C]; linarith only [Real.sqrt_nonneg (3 * ((d + 2 : Nat) : ℝ))]
      have hpos_prod : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by positivity
      calc ((m * (2 * h) : Nat) : ℝ)
          = 2 * ((m : ℝ) * (h : ℝ)) := hm2h_eq
        _ ≤ (2 * Real.sqrt (3 * ((d + 2 : Nat) : ℝ)) + 6) * (n : ℝ) ^ ((2 : ℝ) / 3) *
              Real.sqrt (Real.log (n : ℝ)) := by linarith only [hmul, hid]
        _ ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
              nlinarith only [hC_ge, hpos_prod]
    have hm2h_k' : (m : ℝ) * (2 * (h : ℝ)) ≤
        C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
      have hcast : (m : ℝ) * (2 * (h : ℝ)) = ((m * (2 * h) : Nat) : ℝ) := by push_cast; ring
      linarith only [hm2h_k, hcast]
    dsimp [k]; push_cast; exact max_le hp_k hm2h_k'
  let C₀ := blockMajDepth2 n q h (by omega : 1 ≤ n) hq1 (by omega) hhq
  refine ⟨k, hk1, hk_ub, C₀, fun A => ?_⟩
  have hbd := blockMajDepth2_perm_err_le (by omega : 4 ≤ n) hq1 hh2 hhq h4hn h4qn A
  have hexp_n : Real.exp (-2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ)) ≤ 1 / (n : ℝ) ^ (2 * (d + 2)) := by
    have hh_sub1 : Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤ (h : ℝ) - 1 := by
      have hc := Nat.le_ceil (Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ)))
      have hh_eq : (h : ℝ) =
          (Nat.ceil (Real.sqrt (((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ))) : ℝ) + 2 := by
        dsimp [h]; push_cast; ring
      linarith only [hc, hh_eq]
    have hsq_lb : ((d + 2 : Nat) : ℝ) * (p : ℝ) * Real.log (n : ℝ) ≤ ((h : ℝ) - 1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh_sub1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp [p]; exact_mod_cast (by omega : 0 < 2 * q)
    have hdiv : ((d + 2 : Nat) : ℝ) * Real.log (n : ℝ) ≤ ((h : ℝ) - 1) ^ 2 / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      linarith only [hsq_lb]
    have harg : -2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ) ≤ -(((2 * (d + 2) : Nat) : ℝ) * Real.log (n : ℝ)) := by
      have hd_cast : ((2 * (d + 2) : Nat) : ℝ) = 2 * ((d + 2 : Nat) : ℝ) := by push_cast; ring
      rw [hd_cast]
      linarith only [hdiv, show -2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ) = -2 * (((h : ℝ) - 1) ^ 2 / (p : ℝ)) by ring]
    have hexp_id : Real.exp (-(((2 * (d + 2) : Nat) : ℝ) * Real.log (n : ℝ))) =
        1 / (n : ℝ) ^ (2 * (d + 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    exact le_trans (Real.exp_le_exp.mpr harg) (le_of_eq hexp_id)
  have hm_le_2n : (m : ℝ) ≤ 2 * (n : ℝ) := by
    have hm_nat : m ≤ n := by
      dsimp [m, p]
      have hnq : n ≤ n * q := Nat.le_mul_of_pos_right n hq1
      have hlt : n + 2 * q - 1 < (n + 1) * (2 * q) := by
        have hexp : (n + 1) * (2 * q) = 2 * (n * q) + 2 * q := by ring
        omega
      have hd := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega
    have hm_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_nat
    linarith only [hm_r]
  have herr_nd : (m : ℝ) * (2 * Real.exp (-2 * ((h : ℝ) - 1) ^ 2 / (p : ℝ))) ≤
      1 / (n : ℝ) ^ d := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_n (by norm_num : (0 : ℝ) ≤ 2))
      (Nat.cast_nonneg m)
    have hm4 : (m : ℝ) * (2 * (1 / (n : ℝ) ^ (2 * (d + 2)))) ≤
        (2 * (n : ℝ)) * (2 * (1 / (n : ℝ) ^ (2 * (d + 2)))) :=
      mul_le_mul_of_nonneg_right hm_le_2n (by positivity)
    have hpow : (2 * (n : ℝ)) * (2 * (1 / (n : ℝ) ^ (2 * (d + 2)))) ≤ 1 / (n : ℝ) ^ d := by
      have h4n : (4 : ℝ) * (n : ℝ) * (n : ℝ) ^ d ≤ (n : ℝ) ^ (2 * (d + 2)) := by
        have hsplit : (n : ℝ) ^ (2 * (d + 2)) = (n : ℝ) ^ (d + 1) * (n : ℝ) ^ (d + 3) := by
          rw [← pow_add]; congr 1; omega
        have hn1_d : (n : ℝ) ^ d ≤ (n : ℝ) ^ (d + 3) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
        have hn1_1 : (n : ℝ) ≤ (n : ℝ) ^ (d + 1) :=
          le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
        have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ (d + 1) := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
          linarith only [this, hn1_1]
        have hnd3 : (4 : ℝ) * (n : ℝ) * (n : ℝ) ^ d ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ d := by
          have h4n3 : (4 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
            have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
            calc (4 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by nlinarith only [hn_r]
              _ ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by nlinarith only [hn_r]
              _ = (n : ℝ) ^ 3 := by ring
          exact mul_le_mul_of_nonneg_right h4n3 (by positivity)
        have hpow_le : (n : ℝ) ^ (d + 3) ≤ (n : ℝ) ^ (2 * (d + 2)) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
        rw [show (n : ℝ) ^ 3 * (n : ℝ) ^ d = (n : ℝ) ^ (d + 3) by rw [← pow_add]; ring] at hnd3
        exact le_trans hnd3 hpow_le
      have hpos1 : (0 : ℝ) < (n : ℝ) ^ (2 * (d + 2)) := by positivity
      have hpos2 : (0 : ℝ) < (n : ℝ) ^ d := by positivity
      have hid_l : 2 * (n : ℝ) * (2 * (1 / (n : ℝ) ^ (2 * (d + 2)))) =
          (4 * (n : ℝ)) / (n : ℝ) ^ (2 * (d + 2)) := by ring
      rw [hid_l]
      exact (div_le_div_iff₀ hpos1 hpos2).mpr (by simpa [one_mul] using h4n)
    exact le_trans hmul (le_trans hm4 hpow)
  exact le_trans hbd herr_nd

/-- **KP17 Theorem 9 (All `1 ≤ n` Form with `log (n + 2)`):**
For every polynomial error exponent `d : Nat`, there exists `C > 0` such that for ALL `1 ≤ n`,
there exists a deterministic `C₀ : MajDepth2 n k` (`1 ≤ k`,
`k ≤ C * n^{2/3} * √(log (n + 2))`) whose uniform coordinate permutation achieves worst-case
error at most `1 / n^d` on every input `A : Assign n`. -/
theorem theorem9_majDepth2_rand_ub_all_n (d : Nat) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : Nat}, 1 ≤ n →
      ∃ k : Nat, 1 ≤ k ∧
        (k : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log ((n : ℝ) + 2)) ∧
        ∃ C₀ : MajDepth2 n k, ∀ A : Assign n,
          probEvent (unifProbDist (Equiv.Perm (Fin n)))
            (fun σ => (C₀.permute σ).eval A ≠ majN n A) ≤ 1 / (n : ℝ) ^ d := by
  obtain ⟨C₀_bd, hC₀_pos, N₀, hN₀⟩ := theorem9_majDepth2_rand_ub d
  let M₀ : Nat := max 1 N₀
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h28 : Real.exp (1 : ℝ) < 3 := by
      have he := Real.exp_one_lt_d9
      linarith only [he]
    exact h28
  let C : ℝ := max C₀_bd (M₀ : ℝ)
  refine ⟨C, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun {n} hn => ?_⟩
  by_cases hn_ge : N₀ ≤ n
  · obtain ⟨k, hk1, hk_ub, C_det, hC_err⟩ := hN₀ hn_ge
    refine ⟨k, hk1, ?_, C_det, hC_err⟩
    have hlog_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log ((n : ℝ) + 2)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hn) (by linarith))
    have hC_le : C₀_bd ≤ C := le_max_left _ _
    have hn23_nn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc (k : ℝ)
        ≤ C₀_bd * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := hk_ub
      _ ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le hn23_nn) (Real.sqrt_nonneg _)
      _ ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
  · refine ⟨n, hn, ?_, exactSingleGateMaj2 n hn, fun A => ?_⟩
    · have hn_r : (n : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : n ≤ M₀)
      have hn_le_C : (n : ℝ) ≤ C := le_trans hn_r (le_max_right _ _)
      have hn23_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      have hlogn2 : 1 ≤ Real.log ((n : ℝ) + 2) := by
        have h3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
        exact le_trans hlog3_gt1.le (Real.log_le_log (by norm_num) h3)
      have hsq_ge1 : 1 ≤ Real.sqrt (Real.log ((n : ℝ) + 2)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogn2
      have h1_prod : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log ((n : ℝ) + 2)) := by
        nlinarith only [hn23_ge1, hsq_ge1]
      calc (n : ℝ)
          ≤ C := hn_le_C
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * ((n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log ((n : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left h1_prod (lt_of_lt_of_le hC₀_pos (le_max_left _ _)).le
        _ = C * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log ((n : ℝ) + 2)) := by ring
    · have hzero : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          ((exactSingleGateMaj2 n hn).permute σ).eval A ≠ majN n A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ hne
        apply hne
        rw [MajDepth2.eval_permute, exactSingleGateMaj2_eval]
        exact majN_comp_perm A σ
      unfold probEvent
      simp only [← Finset.sum_filter, hzero, Finset.sum_empty]
      positivity

end Theorem9

end PNP.KP17DepthTwoRandomizedBoundsCore
