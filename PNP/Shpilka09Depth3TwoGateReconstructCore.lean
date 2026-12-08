/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DS07LinearTwoQueryLDCCore
import PNP.SS11PolynomialTimePITAndSharpnessTheorem

/-!
# Black-Box Depth-3 `ΣΠΣ(2)` Circuit Reconstruction Core (Shpilka 2007 / 2009)

This module formalizes the core structural and algorithmic reconstruction theorems of
Amir Shpilka, *"Interpolation of Depth-3 Arithmetic Circuits with Two Multiplication Gates"*,
*STOC '07*, pp. 284–293 (`doi:10.1145/1250790.1250833`) and *SIAM Journal on Computing*
**38**(6):2130–2161 (2009), `doi:10.1137/070694879`.

Rather than re-proving depth-3 polynomial identity testing or 2-query linear locally decodable
code bounds (already established in `PNP.SS11PolynomialTimePITAndSharpnessTheorem` and
`PNP.DS07LinearTwoQueryLDCCore`, citing `doi:10.1137/090770679` and `doi:10.1137/05063605x`),
this module builds the exact algebraic reconstruction machinery on top of those foundations:

1. **Multilinear `ΣΠΣ(2)` Structure and Lifting (`Section 1`):**
   - `varSupport` and `IsMultilinearGate`: pairwise variable-disjointness of linear factors.
   - `shpilka09_lemma9_multilinear_no_extra_linear_factor` (*Lemma 9*): for any simple
     multilinear `ΣΠΣ(2)` circuit of degree `D ≥ 3`, no nonzero linear form divides the sum
     (equivalently, every linear factor of `f` divides both multiplication gates).
   - `shpilka09_lemma11_zero_var_no_linear_factors` (*Lemma 11*): for any `ΣΠΣ(2, d)` circuit in
     `n > 2d` variables with no linear factor, some coordinate `x_k` can be zeroed without
     introducing any linear factor.
   - `shpilka09_lemma12_multilinear_unique_lift_gt3` (*Lemma 12*): for any factor-free
     multilinear `ΣΠΣ(2)` circuit of degree `D ≥ 4`, extending by a fresh variable `x_t` admits
     at most one multilinear lift computing a target polynomial `g`.
2. **High-Rank Uniqueness and Exact `k`-Linear-Form Representations (`Section 2`):**
   - `shpilka09_cor7_sps2_uniqueness` (*Corollary 7*): using the unconditional arbitrary-field
     `ΣΠΣ(4, d)` rank bound `12 * (Nat.log 2 d + 2)` from `PNP.SS11`, any `ΣΠΣ(2, d)` circuit
     whose simplification has rank `> 12 * (Nat.log 2 d + 2)` is the unique `ΣΠΣ(2, d)` circuit
     computing its polynomial (up to swapping the two gates).
   - `DependsOnLinForms`, `DependsOnExactly` (*Definition 17*), `shpilka09_lem23_unique_span`
     (*Lemma 23*): two representations of a polynomial depending on exactly `k` linear forms
     have identical linear spans and differ by a unique invertible `k × k` transformation `T`,
     holding formally over **every** field `𝔽` with no field-size restriction.
   - `shpilka09_lem24_low_rank_lift_exact` (*Lemma 24*) and `shpilka09_alg3_basis_gluing_unique`:
     exact unique lifting of low-rank representations from a subspace `V` across codimension-1
     extensions `V_i = span(V, v_{s+i})`.
3. **Multi-Projection Gluing via 2-Query Linear LDCs (`Section 3`):**
   - `shpilka09_thm29_ldc_isolated_form_exists` (*Theorem 29*, *Algorithm 5*): directly invokes
     `PNP.DS07LinearTwoQueryLDCCore.ds07_gen_two_span_log_bound` to prove that for any multiset
     of `m > 0` linear forms in `t > 6 * (Nat.log 2 m + 1) + 1` variables (in particular
     `t > 60 * Nat.log 2 m + 61`), some projective class in `L|_{x₀=0}` stays isolated under
     deleting some second coordinate `x_i`, enabling exact iterative gluing of all `m` linear
     forms up to nonzero scalars (`shpilka09_thm29_alg5_full_reconstruct`).
4. **High-Rank Subspace Lifting and Sharpness Witnesses (`Section 4`):**
   - `shpilka09_thm31_high_rank_lifting_unique` (*Theorem 31*): unique lifting of high-rank
     `ΣΠΣ(2)` circuits from a subspace `V` preserving pairwise factor independence.
   - Explicit algebraic sharpness witnesses: non-multilinear Footnote 6 counterexample
     `(x + w)(x + y)(x + z) - w y z`, *Lemma 11* `n = 2d` boundary `x₀ x₁ + x₂ x₃`, and
     low-rank non-uniqueness `(x + y)² + (x - y)² = 2 x² + 2 y²`.
-/

set_option autoImplicit false

namespace PNP.Shpilka09Depth3Reconstruct

open scoped BigOperators
open Finset Submodule MvPolynomial
open PNP.SS11
open PNP.DS07LinearTwoQueryLDCCore

/-! ## Section 1: Multilinear `ΣΠΣ(2)` Structure, `Lemma 9`, `Lemma 11`, and `Lemma 12` -/

section MultilinearStructure

variable {𝔽 : Type*} [Field 𝔽]

/-- The support of a homogeneous linear form `v : Fin n → 𝔽`: the finset of coordinates with
nonzero coefficient. -/
noncomputable def varSupport {n : Nat} (v : Fin n → 𝔽) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter (fun i : Fin n => v i ≠ 0)

/-- Membership characterization for `varSupport v`. -/
@[simp] theorem mem_varSupport_iff {n : Nat} (v : Fin n → 𝔽) (i : Fin n) :
    i ∈ varSupport v ↔ v i ≠ 0 := by
  classical
  simp [varSupport]

/-- A linear form `v` is nonzero iff `varSupport v` is nonempty. -/
theorem varSupport_nonempty_iff {n : Nat} (v : Fin n → 𝔽) :
    (varSupport v).Nonempty ↔ v ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h0
    rw [mem_varSupport_iff, h0] at hi
    exact hi rfl
  · intro hv
    by_contra hemp
    apply hv
    funext i
    by_contra hvi
    exact hemp ⟨i, (mem_varSupport_iff v i).mpr hvi⟩

/-- If `u ∈ span 𝔽 {v, w}`, then `varSupport u ⊆ varSupport v ∪ varSupport w`. -/
theorem varSupport_subset_of_mem_span_pair {n : Nat} {u v w : Fin n → 𝔽}
    (h : ∃ a b : 𝔽, u = a • v + b • w) :
    varSupport u ⊆ varSupport v ∪ varSupport w := by
  rcases h with ⟨a, b, rfl⟩
  intro i hi
  rw [mem_varSupport_iff, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul] at hi
  rw [Finset.mem_union, mem_varSupport_iff, mem_varSupport_iff]
  by_contra hboth
  push Not at hboth
  rw [hboth.1, hboth.2] at hi
  simp at hi

/-- A list of linear forms is **variable-disjoint** (multilinear) when distinct list positions have
disjoint variable supports. -/
def PairwiseDisjointSupport {n : Nat} (L : List (Fin n → 𝔽)) : Prop :=
  L.Pairwise (fun u v => Disjoint (varSupport u) (varSupport v))

/-- A homogeneous multiplication gate `T` is **multilinear** when its factors have pairwise disjoint
variable supports. -/
def IsMultilinearGate {n d : Nat} (T : ProdGate 𝔽 n d) : Prop :=
  PairwiseDisjointSupport T.factors

/-- A homogeneous `ΣΠΣ(2, d)` circuit is **multilinear** when both multiplication gates are
multilinear. -/
def IsMultilinearSPS2 {n d : Nat} (C : SPSCircuit 𝔽 n 2 d) : Prop :=
  IsMultilinearGate (C 0) ∧ IsMultilinearGate (C 1)

/-- Helper: if a list `L` has pairwise disjoint variable supports, then the sum of intersection
cardinalities with any fixed finset `S` is at most `S.card`. -/
theorem sum_card_inter_le_of_pairwise_disjoint {n : Nat} {L : List (Fin n → 𝔽)}
    (hdisj : PairwiseDisjointSupport L) (S : Finset (Fin n)) :
    (L.map (fun v => (S ∩ varSupport v).card)).sum ≤ S.card := by
  classical
  induction L generalizing S with
  | nil => simp
  | cons u rest ih =>
    rw [PairwiseDisjointSupport, List.pairwise_cons] at hdisj
    rcases hdisj with ⟨hu_rest, hrest⟩
    simp only [List.map_cons, List.sum_cons]
    have hsub : ∀ v ∈ rest, S ∩ varSupport v = (S \ varSupport u) ∩ varSupport v := by
      intro v hv
      ext i
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hiS, hiv⟩
        refine ⟨⟨hiS, ?_⟩, hiv⟩
        intro hiu
        exact Finset.disjoint_left.mp (hu_rest v hv) hiu hiv
      · rintro ⟨⟨hiS, _⟩, hiv⟩
        exact ⟨hiS, hiv⟩
    have hmap : rest.map (fun v => (S ∩ varSupport v).card) =
        rest.map (fun v => ((S \ varSupport u) ∩ varSupport v).card) := by
      refine List.map_congr_left (fun v hv => ?_)
      rw [hsub v hv]
    rw [hmap]
    have hih := ih hrest (S \ varSupport u)
    have hpart : (S ∩ varSupport u).card + (S \ varSupport u).card = S.card :=
      Finset.card_inter_add_card_sdiff S (varSupport u)
    omega

/-- Permuting a list preserves `PairwiseDisjointSupport`. -/
theorem pairwiseDisjointSupport_of_perm {n : Nat} {L₁ L₂ : List (Fin n → 𝔽)}
    (hperm : L₁.Perm L₂) (hdisj : PairwiseDisjointSupport L₁) :
    PairwiseDisjointSupport L₂ := by
  unfold PairwiseDisjointSupport at *
  exact (List.Perm.pairwise_iff (fun h => Disjoint.symm h) hperm).mp hdisj

/-- **Shpilka (2007/2009) Lemma 9 (`shpilka09_lemma9_multilinear_no_extra_linear_factor`):**
Let `C : SPSCircuit 𝔽 n 2 d` be a simple multilinear `ΣΠΣ(2, d)` circuit with nonzero gate
coefficients and common degree `(C 0).factors.length ≥ 3`. Then NO nonzero linear form `linForm u`
divides `evalPoly C`. Consequently, for any non-product multilinear `ΣΠΣ(2)` circuit
`G · (M₁ + M₂)` of simplified degree `≥ 3`, every linear factor of the sum divides `G`. -/
theorem shpilka09_lemma9_multilinear_no_extra_linear_factor {n d : Nat}
    (C : SPSCircuit 𝔽 n 2 d) (hml : IsMultilinearSPS2 C) (hsimp : IsSimple C)
    (hc0 : (C 0).coeff ≠ 0) (hc1 : (C 1).coeff ≠ 0)
    (hdeg : 3 ≤ (C 0).factors.length)
    {u : Fin n → 𝔽} (hu : u ≠ 0) :
    ¬ (linForm u ∣ evalPoly C) := by
  classical
  intro hdvd
  let W : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 {u}
  have hzeroW : evalModSpan W (evalPoly C) = 0 :=
    (linForm_dvd_iff_evalModSpan_eq_zero u (evalPoly C)).mp hdvd
  have hnot0 : ∀ v ∈ (C 0).factors, v ∉ W := by
    intro v hv hvW
    have hd0 : linForm u ∣ evalGate (C 0) := by
      rw [linForm_dvd_iff_evalModSpan_eq_zero]
      exact (evalModSpan_evalGate_eq_zero_iff W (C 0)).mpr (Or.inr ⟨v, hv, hvW⟩)
    have hd1 : linForm u ∣ evalGate (C 1) := by
      have hsum : evalGate (C 1) = evalPoly C - evalGate (C 0) := by
        simp [evalPoly, Fin.sum_univ_two]
      rw [hsum]
      exact dvd_sub hdvd hd0
    refine hsimp u hu (fun i => ?_)
    fin_cases i
    · exact hd0
    · exact hd1
  have hnot1 : ∀ v ∈ (C 1).factors, v ∉ W := by
    intro v hv hvW
    have hd1 : linForm u ∣ evalGate (C 1) := by
      rw [linForm_dvd_iff_evalModSpan_eq_zero]
      exact (evalModSpan_evalGate_eq_zero_iff W (C 1)).mpr (Or.inr ⟨v, hv, hvW⟩)
    have hd0 : linForm u ∣ evalGate (C 0) := by
      have hsum : evalGate (C 0) = evalPoly C - evalGate (C 1) := by
        simp [evalPoly, Fin.sum_univ_two]
      rw [hsum]
      exact dvd_sub hdvd hd1
    refine hsimp u hu (fun i => ?_)
    fin_cases i
    · exact hd0
    · exact hd1
  have heq : evalModSpan W (MvPolynomial.C (C 0).coeff * ((C 0).factors.map linForm).prod) =
      evalModSpan W (MvPolynomial.C (-(C 1).coeff) * ((C 1).factors.map linForm).prod) := by
    have hsum : evalModSpan W (evalGate (C 0)) + evalModSpan W (evalGate (C 1)) = 0 := by
      have := hzeroW
      simp only [evalPoly, Fin.sum_univ_two, map_add] at this
      exact this
    have h1 : evalModSpan W (evalGate (C 0)) = -evalModSpan W (evalGate (C 1)) :=
      eq_neg_of_add_eq_zero_left hsum
    simpa [evalGate, map_neg, neg_mul] using h1
  have hmatch : IdealMatching W (C 0).factors (C 1).factors :=
    idealMatching_of_evalModSpan_eq W hc0 (neg_ne_zero.mpr hc1) hnot0 hnot1 heq
  obtain ⟨L₁', hperm, hfor⟩ := hmatch
  have hdisj1' : PairwiseDisjointSupport L₁' :=
    pairwiseDisjointSupport_of_perm hperm hml.2
  have hpair_cover : ∀ {v w : Fin n → 𝔽},
      v ∈ (C 0).factors → w ∈ (C 1).factors → MatchMod W v w →
      varSupport u ⊆ varSupport v ∪ varSupport w := by
    intro v w hv hw hm
    obtain ⟨c, hc, hvw⟩ := hm
    rw [Submodule.mem_span_singleton] at hvw
    obtain ⟨a, ha⟩ := hvw
    have ha0 : a ≠ 0 := by
      intro ha_zero
      rw [ha_zero, zero_smul] at ha
      have hveq : v = c • w := sub_eq_zero.mp ha.symm
      have hv_ne : v ≠ 0 := (C 0).factors_ne_zero v hv
      refine hsimp v hv_ne (fun i => ?_)
      fin_cases i
      · exact (linForm_dvd_evalGate_iff hv_ne hc0).mpr ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩
      · exact (linForm_dvd_evalGate_iff hv_ne hc1).mpr
          ⟨w, hw, c⁻¹, inv_ne_zero hc, by rw [hveq, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    refine varSupport_subset_of_mem_span_pair ⟨a⁻¹, -(a⁻¹ * c), ?_⟩
    have h1 : a • u = v - c • w := ha
    have h2 : u = a⁻¹ • (v - c • w) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [h2, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]
  have hsum_ge : ∀ {A B : List (Fin n → 𝔽)},
      (∀ v ∈ A, v ∈ (C 0).factors) → (∀ w ∈ B, w ∈ (C 1).factors) →
      List.Forall₂ (MatchMod W) A B →
      A.length * (varSupport u).card ≤
        (A.map (fun v => (varSupport u ∩ varSupport v).card)).sum +
        (B.map (fun w => (varSupport u ∩ varSupport w).card)).sum := by
    intro A B hA hB hAB
    induction hAB with
    | nil => simp
    | @cons v w l₁ l₂ hvw _ ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hcov : varSupport u ⊆ varSupport v ∪ varSupport w :=
        hpair_cover (hA v (List.mem_cons_self ..)) (hB w (List.mem_cons_self ..)) hvw
      have hcard_pair : (varSupport u).card ≤
          (varSupport u ∩ varSupport v).card + (varSupport u ∩ varSupport w).card := by
        calc (varSupport u).card
            = (varSupport u ∩ (varSupport v ∪ varSupport w)).card := by
              rw [Finset.inter_eq_left.mpr hcov]
          _ = ((varSupport u ∩ varSupport v) ∪ (varSupport u ∩ varSupport w)).card := by
              rw [Finset.inter_union_distrib_left]
          _ ≤ (varSupport u ∩ varSupport v).card + (varSupport u ∩ varSupport w).card :=
              Finset.card_union_le _ _
      have hih := ih (fun x hx => hA x (List.mem_cons_of_mem v hx))
        (fun y hy => hB y (List.mem_cons_of_mem w hy))
      nlinarith
  have hlow := hsum_ge (fun _ hv => hv) (fun _ hw => hperm.mem_iff.mpr hw) hfor
  have hup0 := sum_card_inter_le_of_pairwise_disjoint hml.1 (varSupport u)
  have hup1 := sum_card_inter_le_of_pairwise_disjoint hdisj1' (varSupport u)
  have hpos : 0 < (varSupport u).card :=
    Finset.card_pos.mpr ((varSupport_nonempty_iff u).mpr hu)
  have h3 : 3 * (varSupport u).card ≤ (C 0).factors.length * (varSupport u).card :=
    Nat.mul_le_mul_right _ hdeg
  omega

/-- Linear projection on coefficient vectors `Fin n → 𝔽` setting coordinate `k` to `0`, dual to
substituting `x_k ↦ 0` into a polynomial. -/
def zeroCoordMap {n : Nat} (k : Fin n) : (Fin n → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) where
  toFun v := Function.update v k 0
  map_add' u v := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update, hi]
  map_smul' c v := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update, hi]

/-- Applying `zeroCoordMap k` drops coordinate `k` and leaves all other coordinates unchanged. -/
@[simp] theorem zeroCoordMap_apply_same {n : Nat} (k : Fin n) (v : Fin n → 𝔽) :
    zeroCoordMap (𝔽 := 𝔽) k v k = 0 := by
  simp [zeroCoordMap]

/-- Applying `zeroCoordMap k` preserves coordinates `i ≠ k`. -/
@[simp] theorem zeroCoordMap_apply_ne {n : Nat} {k i : Fin n} (h : i ≠ k) (v : Fin n → 𝔽) :
    zeroCoordMap (𝔽 := 𝔽) k v i = v i := by
  simp [zeroCoordMap, h]

/-- `linAlgHom (zeroCoordMap k)` sends `X k` to `0` and leaves `X i` (`i ≠ k`) fixed. -/
theorem linAlgHom_zeroCoordMap_X {n : Nat} (k i : Fin n) :
    linAlgHom (zeroCoordMap (𝔽 := 𝔽) k) (MvPolynomial.X i) =
      if i = k then 0 else MvPolynomial.X i := by
  rw [linAlgHom_X]
  by_cases hi : i = k
  · subst hi
    have h0 : zeroCoordMap (𝔽 := 𝔽) i (Pi.single i (1 : 𝔽)) = 0 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [zeroCoordMap, hj]
    simp [h0]
  · have h1 : zeroCoordMap (𝔽 := 𝔽) k (Pi.single i (1 : 𝔽)) = Pi.single i (1 : 𝔽) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp [zeroCoordMap, hj]
    simp [hi, h1]

/-- **Shpilka (2007/2009) Lemma 11 (`shpilka09_lemma11_zero_var_no_linear_factors`):**
Let `C : SPSCircuit 𝔽 n 2 d` be a homogeneous `ΣΠΣ(2, d)` circuit in `n > 2 * d` variables whose
polynomial has no nonzero linear factors. Then there exists a variable index `k : Fin n` such that
setting `x_k = 0` via `linAlgHom (zeroCoordMap k)` produces a polynomial that STILL has no nonzero
linear factor (among linear forms not using `x_k`). -/
theorem shpilka09_lemma11_zero_var_no_linear_factors {n d : Nat}
    (C : SPSCircuit 𝔽 n 2 d) (hn : 2 * d < n)
    (hfree : ∀ u : Fin n → 𝔽, u ≠ 0 → ¬ (linForm u ∣ evalPoly C)) :
    ∃ k : Fin n, ∀ u : Fin n → 𝔽, u ≠ 0 → u k = 0 →
      ¬ (linForm u ∣ linAlgHom (zeroCoordMap (𝔽 := 𝔽) k) (evalPoly C)) := by
  classical
  have hrank_le : circuitRank C ≤ 2 * d := by
    let S : Finset (Fin n → 𝔽) := (C 0).factors.toFinset ∪ (C 1).factors.toFinset
    have hspan_le : circuitSpan C ≤ Submodule.span 𝔽 (S : Set (Fin n → 𝔽)) := by
      rw [circuitSpan, Submodule.span_le]
      rintro v ⟨i, hi⟩
      apply Submodule.subset_span
      simp only [Finset.mem_coe, S, Finset.mem_union, List.mem_toFinset]
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    have hcard : S.card ≤ 2 * d := by
      calc S.card ≤ (C 0).factors.toFinset.card + (C 1).factors.toFinset.card :=
            Finset.card_union_le _ _
        _ ≤ (C 0).factors.length + (C 1).factors.length :=
            Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
        _ ≤ d + d := Nat.add_le_add (C 0).factors_len_le (C 1).factors_len_le
        _ = 2 * d := by ring
    exact le_trans (Submodule.finrank_mono hspan_le)
      (by simpa using le_trans (finrank_span_le_card (S : Set (Fin n → 𝔽))) (by simpa using hcard))
  have hne_top : circuitSpan C ≠ ⊤ := by
    intro htop
    have hfr : circuitRank C = n := by
      unfold circuitRank
      rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  have hbasis_not : ∃ k : Fin n, Pi.single k (1 : 𝔽) ∉ circuitSpan C := by
    by_contra hall
    push Not at hall
    apply hne_top
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : 𝔽) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hall i))
  obtain ⟨k, hk⟩ := hbasis_not
  refine ⟨k, fun u hu huk hdvd => ?_⟩
  let e_k : Fin n → 𝔽 := Pi.single k (1 : 𝔽)
  have hdisj : Submodule.span 𝔽 {e_k} ⊓ circuitSpan C = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w ⟨hw1, hw2⟩
    have hw1' : w ∈ Submodule.span 𝔽 {e_k} := hw1
    rw [Submodule.mem_span_singleton] at hw1'
    obtain ⟨c, rfl⟩ := hw1'
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have : e_k = c⁻¹ • (c • e_k) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      change e_k ∉ circuitSpan C at hk
      rw [this] at hk
      exact hk (Submodule.smul_mem _ _ hw2)
  have hker_zero : LinearMap.ker (zeroCoordMap (𝔽 := 𝔽) k) = Submodule.span 𝔽 {e_k} := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton, e_k]
    constructor
    · intro hw
      refine ⟨w k, ?_⟩
      funext i
      by_cases hi : i = k
      · subst hi; simp
      · have hwi := congrFun hw i
        simp only [zeroCoordMap_apply_ne hi, Pi.zero_apply] at hwi
        simp [Pi.single_eq_of_ne hi, hwi]
    · rintro ⟨c, rfl⟩
      funext i
      by_cases hi : i = k
      · subst hi; simp
      · simp [zeroCoordMap_apply_ne hi, Pi.single_eq_of_ne hi]
  let Zk : Submodule 𝔽 (Fin n → 𝔽) := LinearMap.range (zeroCoordMap (𝔽 := 𝔽) k)
  have hZk_mem : ∀ w : Fin n → 𝔽, w ∈ Zk ↔ w k = 0 := by
    intro w
    constructor
    · rintro ⟨x, rfl⟩; simp
    · intro hwk
      refine ⟨w, ?_⟩
      funext i
      by_cases hi : i = k
      · subst hi; simp [hwk]
      · simp [zeroCoordMap_apply_ne hi]
  have hZk_fix : ∀ w ∈ Zk, zeroCoordMap (𝔽 := 𝔽) k w = w := by
    intro w hw
    rw [hZk_mem] at hw
    funext i
    by_cases hi : i = k
    · subst hi; simp [hw]
    · simp [zeroCoordMap_apply_ne hi]
  let restrictC : circuitSpan C →ₗ[𝔽] Zk :=
    (zeroCoordMap (𝔽 := 𝔽) k).rangeRestrict.comp (circuitSpan C).subtype
  have hrestrict_inj : Function.Injective restrictC := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨w, hwC⟩ hw0
    have hwker : w ∈ LinearMap.ker (zeroCoordMap (𝔽 := 𝔽) k) := by
      have h1 : (zeroCoordMap (𝔽 := 𝔽) k) w = 0 := congrArg Subtype.val hw0
      exact h1
    rw [hker_zero] at hwker
    have hbot : w ∈ Submodule.span 𝔽 {e_k} ⊓ circuitSpan C := ⟨hwker, hwC⟩
    rw [hdisj, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  let W1 : Submodule 𝔽 Zk := LinearMap.range restrictC
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W1
  let eW1 : W1 ≃ₗ[𝔽] circuitSpan C := (LinearEquiv.ofInjective restrictC hrestrict_inj).symm
  let eCompl : (W1 × U) ≃ₗ[𝔽] Zk := Submodule.prodEquivOfIsCompl W1 U hWU
  let liftPair : (W1 × U) →ₗ[𝔽] (Fin n → 𝔽) :=
    ((circuitSpan C).subtype.comp eW1.toLinearMap).comp (LinearMap.fst 𝔽 W1 U) +
      (Zk.subtype.comp U.subtype).comp (LinearMap.snd 𝔽 W1 U)
  let liftZk : Zk →ₗ[𝔽] (Fin n → 𝔽) := liftPair.comp eCompl.symm.toLinearMap
  let ψ : (Fin n → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) :=
    liftZk.comp (zeroCoordMap (𝔽 := 𝔽) k).rangeRestrict
  have hψ_right_inv : ∀ w ∈ Zk, zeroCoordMap (𝔽 := 𝔽) k (ψ w) = w := by
    intro w hw
    let z : Zk := ⟨w, hw⟩
    have hz_eq : (zeroCoordMap (𝔽 := 𝔽) k).rangeRestrict w = z := Subtype.ext (hZk_fix w hw)
    let p := eCompl.symm z
    have h1 : ψ w = (eW1 p.1 : Fin n → 𝔽) + (p.2 : Fin n → 𝔽) := by
      simp only [ψ, liftZk, liftPair, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, hz_eq, p]
    have h2 : zeroCoordMap (𝔽 := 𝔽) k (eW1 p.1 : Fin n → 𝔽) = (p.1 : Fin n → 𝔽) := by
      have happ : restrictC (eW1 p.1) = (p.1 : Zk) := by
        have h := (LinearEquiv.ofInjective restrictC hrestrict_inj).apply_symm_apply p.1
        exact congrArg Subtype.val h
      exact congrArg Subtype.val happ
    have h3 : zeroCoordMap (𝔽 := 𝔽) k (p.2 : Fin n → 𝔽) = (p.2 : Fin n → 𝔽) :=
      hZk_fix (p.2 : Fin n → 𝔽) p.2.1.2
    have hsum : (p.1 : Zk) + (p.2 : Zk) = z := by
      have h := eCompl.apply_symm_apply z
      simpa [eCompl, p] using h
    rw [h1, map_add, h2, h3]
    exact congrArg Subtype.val hsum
  have hψ_fix : ∀ v ∈ circuitSpan C, ψ (zeroCoordMap (𝔽 := 𝔽) k v) = v := by
    intro v hv
    let z : Zk := (zeroCoordMap (𝔽 := 𝔽) k).rangeRestrict v
    have hzW1 : z ∈ W1 := ⟨⟨v, hv⟩, rfl⟩
    have hz_rr : (zeroCoordMap (𝔽 := 𝔽) k).rangeRestrict (zeroCoordMap (𝔽 := 𝔽) k v) = z :=
      Subtype.ext (hZk_fix (zeroCoordMap (𝔽 := 𝔽) k v) z.2)
    have hp_eq : eCompl.symm z = (⟨z, hzW1⟩, 0) := by
      apply eCompl.injective
      rw [eCompl.apply_symm_apply]
      simp [eCompl]
    have h1 : ψ (zeroCoordMap (𝔽 := 𝔽) k v) = (eW1 ⟨z, hzW1⟩ : Fin n → 𝔽) + (0 : Fin n → 𝔽) := by
      simp only [ψ, liftZk, liftPair, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, hz_rr, hp_eq, ZeroMemClass.coe_zero]
    rw [h1, add_zero]
    have hpre : eW1 ⟨z, hzW1⟩ = ⟨v, hv⟩ := by
      apply eW1.symm.injective
      rw [eW1.symm_apply_apply]
      rfl
    exact congrArg Subtype.val hpre
  have hψ_eval : linAlgHom ψ (linAlgHom (zeroCoordMap (𝔽 := 𝔽) k) (evalPoly C)) = evalPoly C := by
    have hgate : ∀ i : Fin 2,
        linAlgHom ψ (linAlgHom (zeroCoordMap (𝔽 := 𝔽) k) (evalGate (C i))) = evalGate (C i) := by
      intro i
      unfold evalGate
      rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        MvPolynomial.algebraMap_eq]
      congr 1
      have hfac : ∀ v ∈ (C i).factors,
          linAlgHom ψ (linAlgHom (zeroCoordMap (𝔽 := 𝔽) k) (linForm v)) = linForm v := by
        intro v hv
        rw [linAlgHom_linForm, linAlgHom_linForm,
          hψ_fix v (Submodule.subset_span ⟨i, hv⟩)]
      generalize (C i).factors = L at hfac
      induction L with
      | nil => simp
      | cons v rest ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        rw [hfac v (List.mem_cons_self ..), ih (fun w hw => hfac w (List.mem_cons_of_mem v hw))]
    simp only [evalPoly, map_sum]
    exact Finset.sum_congr rfl (fun i _ => hgate i)
  have hψu_dvd : linForm (ψ u) ∣ evalPoly C := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨linAlgHom ψ q, ?_⟩
    rw [← hψ_eval, hq, map_mul, linAlgHom_linForm]
  have hψu_ne : ψ u ≠ 0 := by
    intro h0
    have hinv := hψ_right_inv u ((hZk_mem u).mpr huk)
    rw [h0, map_zero] at hinv
    exact hu hinv.symm
  exact hfree (ψ u) hψu_ne hψu_dvd

/-- Linear embedding `Fin n → 𝔽` into `Fin (n + 1) → 𝔽` placing `0` in the new last coordinate. -/
def embedInit {n : Nat} : (Fin n → 𝔽) →ₗ[𝔽] (Fin (n + 1) → 𝔽) where
  toFun v := Fin.snoc v 0
  map_add' u v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  map_smul' c v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

/-- `embedInit` is injective on coefficient vectors. -/
theorem embedInit_injective {n : Nat} : Function.Injective (embedInit (𝔽 := 𝔽) (n := n)) := by
  intro u v h
  funext i
  have hi := congrFun h (Fin.castSucc i)
  simpa [embedInit] using hi

/-- Adding a last-coordinate coefficient `α` to a linear form decomposes `linForm (Fin.snoc v α)`
as `linAlgHom embedInit (linForm v) + C α * X (Fin.last n)`. -/
theorem linForm_snoc_eq {n : Nat} (v : Fin n → 𝔽) (α : 𝔽) :
    linForm (Fin.snoc v α) =
      linAlgHom (embedInit (𝔽 := 𝔽)) (linForm v) + MvPolynomial.C α * MvPolynomial.X (Fin.last n) := by
  rw [linAlgHom_linForm]
  unfold linForm embedInit
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_mul,
    add_zero]

/-- A single-variable multilinear lift of a `ΣΠΣ(2, d)` circuit `A` on `Fin n` to `Fin (n + 1)`:
to preserve multilinearity, the fresh variable `X (Fin.last n)` may enter at most one linear factor
`idx0` of gate `0` (with coefficient `alpha0`) and at most one linear factor `idx1` of gate `1`
(with coefficient `alpha1`). -/
structure MultilinearVarLift {n d : Nat} (A : SPSCircuit 𝔽 n 2 d) where
  -- Chosen factor index in gate `0` receiving the fresh variable.
  idx0 : Fin (A 0).factors.length
  -- Coefficient of the fresh variable in factor `idx0` of gate `0`.
  alpha0 : 𝔽
  -- Chosen factor index in gate `1` receiving the fresh variable.
  idx1 : Fin (A 1).factors.length
  -- Coefficient of the fresh variable in factor `idx1` of gate `1`.
  alpha1 : 𝔽

namespace MultilinearVarLift

/-- Polynomial computed by gate `0` of a `MultilinearVarLift`. -/
noncomputable def evalGate0 {n d : Nat} {A : SPSCircuit 𝔽 n 2 d}
    (L : MultilinearVarLift A) : MvPolynomial (Fin (n + 1)) 𝔽 :=
  MvPolynomial.C (A 0).coeff *
    ∏ j : Fin (A 0).factors.length,
      linForm (Fin.snoc ((A 0).factors.get j) (if j = L.idx0 then L.alpha0 else 0))

/-- Polynomial computed by gate `1` of a `MultilinearVarLift`. -/
noncomputable def evalGate1 {n d : Nat} {A : SPSCircuit 𝔽 n 2 d}
    (L : MultilinearVarLift A) : MvPolynomial (Fin (n + 1)) 𝔽 :=
  MvPolynomial.C (A 1).coeff *
    ∏ j : Fin (A 1).factors.length,
      linForm (Fin.snoc ((A 1).factors.get j) (if j = L.idx1 then L.alpha1 else 0))

/-- Total polynomial computed by a `MultilinearVarLift`. -/
noncomputable def evalPoly {n d : Nat} {A : SPSCircuit 𝔽 n 2 d}
    (L : MultilinearVarLift A) : MvPolynomial (Fin (n + 1)) 𝔽 :=
  L.evalGate0 + L.evalGate1

/-- Helper: `linAlgHom L` fixes constant polynomials `MvPolynomial.C c`. -/
@[simp] theorem linAlgHom_C' {n m : Nat} (L : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) (c : 𝔽) :
    linAlgHom L (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

/-- Helper: product of `List.map f l` equals the `Finset.univ` product over `Fin l.length`. -/
private theorem prod_fin_get {α β : Type*} [CommMonoid β] (l : List α) (f : α → β) :
    (∏ j : Fin l.length, f (l.get j)) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Fin.prod_univ_succ]
    exact congrArg (f a * ·) ih

/-- Helper: expanding a lifted single gate in powers of `X (Fin.last n)`. -/
private theorem evalGate_expand {n d : Nat} (T : ProdGate 𝔽 n d)
    (idx : Fin T.factors.length) (α : 𝔽) :
    MvPolynomial.C T.coeff *
        ∏ j : Fin T.factors.length,
          linForm (Fin.snoc (T.factors.get j) (if j = idx then α else 0)) =
      linAlgHom (embedInit (𝔽 := 𝔽)) (evalGate T) +
        MvPolynomial.X (Fin.last n) *
          linAlgHom (embedInit (𝔽 := 𝔽))
            (MvPolynomial.C (T.coeff * α) *
              ∏ j ∈ Finset.univ.erase idx, linForm (T.factors.get j)) := by
  classical
  have hsplit :
      (∏ j : Fin T.factors.length,
        linForm (Fin.snoc (T.factors.get j) (if j = idx then α else 0))) =
      linForm (Fin.snoc (T.factors.get idx) α) *
        ∏ j ∈ Finset.univ.erase idx, linAlgHom (embedInit (𝔽 := 𝔽)) (linForm (T.factors.get j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
    simp only [hne, ↓reduceIte, linForm_snoc_eq, map_zero, zero_mul, add_zero]
  rw [hsplit, linForm_snoc_eq, add_mul, mul_add]
  have hbase :
      MvPolynomial.C T.coeff *
        (linAlgHom (embedInit (𝔽 := 𝔽)) (linForm (T.factors.get idx)) *
          ∏ j ∈ Finset.univ.erase idx, linAlgHom (embedInit (𝔽 := 𝔽)) (linForm (T.factors.get j))) =
      linAlgHom (embedInit (𝔽 := 𝔽)) (evalGate T) := by
    unfold evalGate
    rw [map_mul, linAlgHom_C', ← prod_fin_get, map_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
  have hlin :
      MvPolynomial.C T.coeff *
        (MvPolynomial.C α * MvPolynomial.X (Fin.last n) *
          ∏ j ∈ Finset.univ.erase idx, linAlgHom (embedInit (𝔽 := 𝔽)) (linForm (T.factors.get j))) =
      MvPolynomial.X (Fin.last n) *
        linAlgHom (embedInit (𝔽 := 𝔽))
          (MvPolynomial.C (T.coeff * α) *
            ∏ j ∈ Finset.univ.erase idx, linForm (T.factors.get j)) := by
    rw [map_mul, linAlgHom_C', map_prod, map_mul]
    ring
  rw [hbase, hlin]

end MultilinearVarLift

/-- Helper: two nonzero vectors with disjoint variable supports are non-proportional. -/
theorem not_proportional_of_disjoint_nonzero {n : Nat} {u v : Fin n → 𝔽}
    (hu : u ≠ 0) (hv : v ≠ 0) (hdisj : Disjoint (varSupport u) (varSupport v)) :
    ¬ ∃ c : 𝔽, c • u = v := by
  rintro ⟨c, hcu⟩
  obtain ⟨i, hi⟩ := (varSupport_nonempty_iff u).mpr hu
  have hvi : v i = 0 := by
    by_contra hv_ne
    exact Finset.disjoint_left.mp hdisj hi ((mem_varSupport_iff v i).mpr hv_ne)
  have hcu_i := congrFun hcu i
  simp only [Pi.smul_apply, smul_eq_mul, hvi] at hcu_i
  have hc0 : c = 0 := (mul_eq_zero.mp hcu_i).resolve_right ((mem_varSupport_iff u i).mp hi)
  rw [hc0, zero_smul] at hcu
  exact hv hcu.symm

/-- Helper: if a prime `linForm u` divides a product over a finset of linear forms, it divides one
of them. -/
theorem linForm_dvd_finset_prod_iff {n : Nat} {ι : Type*} [DecidableEq ι]
    {u : Fin n → 𝔽} (hu : u ≠ 0) (s : Finset ι) (f : ι → (Fin n → 𝔽)) :
    linForm u ∣ ∏ j ∈ s, linForm (f j) ↔ ∃ j ∈ s, ∃ c : 𝔽, c • u = f j := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro h
    exact (prime_linForm hu).not_isUnit (isUnit_of_dvd_one h)
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, (prime_linForm hu).dvd_mul, ih, linForm_dvd_linForm_iff]
    constructor
    · rintro (hc | ⟨j, hj, hc⟩)
      · exact ⟨a, Finset.mem_insert_self a t, hc⟩
      · exact ⟨j, Finset.mem_insert_of_mem hj, hc⟩
    · rintro ⟨j, hj, hc⟩
      rcases Finset.mem_insert.mp hj with rfl | hjt
      · exact Or.inl hc
      · exact Or.inr ⟨j, hjt, hc⟩

/-- **Shpilka (2007/2009) Lemma 12 (`shpilka09_lemma12_multilinear_unique_lift_gt3`):**
Let `A : SPSCircuit 𝔽 n 2 d` be a multilinear `ΣΠΣ(2, d)` circuit of degree `D ≥ 4` (on gate `0`)
with nonzero gate scalars whose polynomial `evalPoly A` has NO nonzero linear factors. Then any
two single-variable multilinear lifts `L₁, L₂ : MultilinearVarLift A` computing the same polynomial
on `Fin (n + 1)` have identical lifted gates (`L₁.evalGate0 = L₂.evalGate0 ∧ L₁.evalGate1 = L₂.evalGate1`). -/
theorem shpilka09_lemma12_multilinear_unique_lift_gt3 {n d : Nat}
    (A : SPSCircuit 𝔽 n 2 d) (hml : IsMultilinearSPS2 A)
    (hc0 : (A 0).coeff ≠ 0) (hc1 : (A 1).coeff ≠ 0)
    (hdeg : 4 ≤ (A 0).factors.length)
    (hfree : ∀ u : Fin n → 𝔽, u ≠ 0 → ¬ (linForm u ∣ evalPoly A))
    (L₁ L₂ : MultilinearVarLift A) (heq : L₁.evalPoly = L₂.evalPoly) :
    L₁.evalGate0 = L₂.evalGate0 ∧ L₁.evalGate1 = L₂.evalGate1 := by
  classical
  let Δ0 : MvPolynomial (Fin n) 𝔽 :=
    MvPolynomial.C ((A 0).coeff * L₁.alpha0) *
        (∏ j ∈ Finset.univ.erase L₁.idx0, linForm ((A 0).factors.get j)) -
      MvPolynomial.C ((A 0).coeff * L₂.alpha0) *
        (∏ j ∈ Finset.univ.erase L₂.idx0, linForm ((A 0).factors.get j))
  let Δ1 : MvPolynomial (Fin n) 𝔽 :=
    MvPolynomial.C ((A 1).coeff * L₁.alpha1) *
        (∏ j ∈ Finset.univ.erase L₁.idx1, linForm ((A 1).factors.get j)) -
      MvPolynomial.C ((A 1).coeff * L₂.alpha1) *
        (∏ j ∈ Finset.univ.erase L₂.idx1, linForm ((A 1).factors.get j))
  have hgate0_diff : L₁.evalGate0 - L₂.evalGate0 =
      MvPolynomial.X (Fin.last n) * linAlgHom (embedInit (𝔽 := 𝔽)) Δ0 := by
    unfold MultilinearVarLift.evalGate0
    rw [MultilinearVarLift.evalGate_expand (A 0) L₁.idx0 L₁.alpha0,
      MultilinearVarLift.evalGate_expand (A 0) L₂.idx0 L₂.alpha0]
    simp only [Δ0, map_sub]
    ring
  have hgate1_diff : L₁.evalGate1 - L₂.evalGate1 =
      MvPolynomial.X (Fin.last n) * linAlgHom (embedInit (𝔽 := 𝔽)) Δ1 := by
    unfold MultilinearVarLift.evalGate1
    rw [MultilinearVarLift.evalGate_expand (A 1) L₁.idx1 L₁.alpha1,
      MultilinearVarLift.evalGate_expand (A 1) L₂.idx1 L₂.alpha1]
    simp only [Δ1, map_sub]
    ring
  have hΔ_sum : Δ0 + Δ1 = 0 := by
    have hdiff0 : (L₁.evalGate0 - L₂.evalGate0) + (L₁.evalGate1 - L₂.evalGate1) = 0 := by
      have h1 : L₁.evalGate0 + L₁.evalGate1 = L₂.evalGate0 + L₂.evalGate1 := heq
      calc (L₁.evalGate0 - L₂.evalGate0) + (L₁.evalGate1 - L₂.evalGate1)
          = (L₁.evalGate0 + L₁.evalGate1) - (L₂.evalGate0 + L₂.evalGate1) := by ring
        _ = 0 := sub_eq_zero.mpr h1
    rw [hgate0_diff, hgate1_diff, ← mul_add, ← map_add] at hdiff0
    have hXne : (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) 𝔽) ≠ 0 :=
      MvPolynomial.X_ne_zero _
    have himg0 : linAlgHom (embedInit (𝔽 := 𝔽)) (Δ0 + Δ1) = 0 :=
      (mul_eq_zero.mp hdiff0).resolve_left hXne
    exact linAlgHom_injective embedInit_injective (himg0.trans (map_zero _).symm)
  have hΔ0_eq_zero : Δ0 = 0 := by
    by_contra hΔ0_ne
    have hΔ1_eq : Δ1 = -Δ0 := eq_neg_of_add_eq_zero_right hΔ_sum
    have hΔ1_ne : Δ1 ≠ 0 := by rw [hΔ1_eq]; exact neg_ne_zero.mpr hΔ0_ne
    let S0 : Finset (Fin (A 0).factors.length) :=
      (Finset.univ.erase L₁.idx0).erase L₂.idx0
    have hS0_card : 2 ≤ S0.card := by
      have h1 : (Finset.univ : Finset (Fin (A 0).factors.length)).card = (A 0).factors.length := by
        simp
      have h2 : (Finset.univ.erase L₁.idx0).card = (A 0).factors.length - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), h1]
      have h3 : (Finset.univ.erase L₁.idx0).card - 1 ≤ S0.card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < S0.card)
    have hdvd_Δ0 : ∀ j ∈ S0, linForm ((A 0).factors.get j) ∣ Δ0 := by
      intro j hj
      have hj1 : j ∈ Finset.univ.erase L₁.idx0 := Finset.mem_of_mem_erase hj
      have hj2 : j ∈ Finset.univ.erase L₂.idx0 :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
      have hd1 : linForm ((A 0).factors.get j) ∣
          ∏ k ∈ Finset.univ.erase L₁.idx0, linForm ((A 0).factors.get k) :=
        Finset.dvd_prod_of_mem _ hj1
      have hd2 : linForm ((A 0).factors.get j) ∣
          ∏ k ∈ Finset.univ.erase L₂.idx0, linForm ((A 0).factors.get k) :=
        Finset.dvd_prod_of_mem _ hj2
      exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    have hdvd_Δ1 : ∀ j ∈ S0, linForm ((A 0).factors.get j) ∣ Δ1 := by
      intro j hj
      rw [hΔ1_eq]
      exact (hdvd_Δ0 j hj).neg_right
    have hΔ1_factor :
        ∃ (M : Fin n → 𝔽) (cM : 𝔽),
          Δ1 = (if L₁.idx1 = L₂.idx1 then MvPolynomial.C cM else linForm M) *
            ∏ k ∈ (Finset.univ.erase L₁.idx1).erase L₂.idx1, linForm ((A 1).factors.get k) := by
      by_cases h12 : L₁.idx1 = L₂.idx1
      · refine ⟨0, (A 1).coeff * (L₁.alpha1 - L₂.alpha1), ?_⟩
        simp only [h12, ↓reduceIte, Finset.erase_idem, Δ1]
        rw [mul_sub, map_sub, sub_mul]
      · let T1 : Finset (Fin (A 1).factors.length) :=
          (Finset.univ.erase L₁.idx1).erase L₂.idx1
        have he1 : ∏ k ∈ Finset.univ.erase L₁.idx1, linForm ((A 1).factors.get k) =
            linForm ((A 1).factors.get L₂.idx1) * ∏ k ∈ T1, linForm ((A 1).factors.get k) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ _⟩)]
        have he2 : ∏ k ∈ Finset.univ.erase L₂.idx1, linForm ((A 1).factors.get k) =
            linForm ((A 1).factors.get L₁.idx1) * ∏ k ∈ T1, linForm ((A 1).factors.get k) := by
          have hT1_sym : T1 = (Finset.univ.erase L₂.idx1).erase L₁.idx1 :=
            Finset.erase_right_comm
          rw [hT1_sym,
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩)]
        refine ⟨((A 1).coeff * L₁.alpha1) • (A 1).factors.get L₂.idx1 -
            ((A 1).coeff * L₂.alpha1) • (A 1).factors.get L₁.idx1, 0, ?_⟩
        simp only [h12, ↓reduceIte]
        rw [linForm_sub, linForm_smul, linForm_smul]
        simp only [Δ1, he1, he2]
        ring
    obtain ⟨M, cM, hΔ1_eq_fac⟩ := hΔ1_factor
    have hnot_both_M : ∀ j ∈ S0,
        ¬ (linForm ((A 0).factors.get j) ∣
          ∏ k ∈ (Finset.univ.erase L₁.idx1).erase L₂.idx1, linForm ((A 1).factors.get k)) := by
      intro j _ hdiv_rest
      have hv_mem : (A 0).factors.get j ∈ (A 0).factors := List.get_mem _ _
      have hv_ne : (A 0).factors.get j ≠ 0 := (A 0).factors_ne_zero _ hv_mem
      have hd0 : linForm ((A 0).factors.get j) ∣ evalGate (A 0) :=
        (linForm_dvd_evalGate_iff hv_ne hc0).mpr ⟨_, hv_mem, 1, one_ne_zero, one_smul 𝔽 _⟩
      obtain ⟨k, _, c, hck⟩ := (linForm_dvd_finset_prod_iff hv_ne _ _).mp hdiv_rest
      have hk_mem : (A 1).factors.get k ∈ (A 1).factors := List.get_mem _ _
      have hc_ne : c ≠ 0 := by
        intro hc0'
        rw [hc0', zero_smul] at hck
        exact (A 1).factors_ne_zero _ hk_mem hck.symm
      have hd1 : linForm ((A 0).factors.get j) ∣ evalGate (A 1) :=
        (linForm_dvd_evalGate_iff hv_ne hc1).mpr ⟨_, hk_mem, c, hc_ne, hck⟩
      have hdsum : linForm ((A 0).factors.get j) ∣ evalPoly A := by
        simp only [evalPoly, Fin.sum_univ_two]
        exact dvd_add hd0 hd1
      exact hfree _ hv_ne hdsum
    have hdiv_front : ∀ j ∈ S0,
        linForm ((A 0).factors.get j) ∣
          (if L₁.idx1 = L₂.idx1 then MvPolynomial.C cM else linForm M) := by
      intro j hj
      have hdiv := hdvd_Δ1 j hj
      rw [hΔ1_eq_fac] at hdiv
      have hv_ne : (A 0).factors.get j ≠ 0 := (A 0).factors_ne_zero _ (List.get_mem _ _)
      exact ((prime_linForm hv_ne).dvd_mul.mp hdiv).resolve_right (hnot_both_M j hj)
    by_cases h12 : L₁.idx1 = L₂.idx1
    · have hd1 := hdiv_front j₁ hj₁
      simp only [h12, ↓reduceIte] at hd1 hΔ1_eq_fac
      have hcM_ne : cM ≠ 0 := by
        intro h0
        rw [h0, map_zero, zero_mul] at hΔ1_eq_fac
        exact hΔ1_ne hΔ1_eq_fac
      have hunit : IsUnit (MvPolynomial.C cM : MvPolynomial (Fin n) 𝔽) :=
        (isUnit_iff_ne_zero.mpr hcM_ne).map MvPolynomial.C
      have hv1_ne : (A 0).factors.get j₁ ≠ 0 := (A 0).factors_ne_zero _ (List.get_mem _ _)
      exact (prime_linForm hv1_ne).not_isUnit (isUnit_of_dvd_unit hd1 hunit)
    · have hd1 := hdiv_front j₁ hj₁
      have hd2 := hdiv_front j₂ hj₂
      simp only [h12, ↓reduceIte] at hd1 hd2 hΔ1_eq_fac
      have hM_ne : M ≠ 0 := by
        intro h0
        rw [h0, linForm_zero, zero_mul] at hΔ1_eq_fac
        exact hΔ1_ne hΔ1_eq_fac
      obtain ⟨c₁, hc₁⟩ := linForm_dvd_linForm_iff.mp hd1
      obtain ⟨c₂, hc₂⟩ := linForm_dvd_linForm_iff.mp hd2
      have hc₂_ne : c₂ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hc₂
        exact hM_ne hc₂.symm
      have hprop : ∃ c : 𝔽, c • (A 0).factors.get j₁ = (A 0).factors.get j₂ := by
        refine ⟨c₂⁻¹ * c₁, ?_⟩
        rw [mul_smul, hc₁, ← hc₂, smul_smul, inv_mul_cancel₀ hc₂_ne, one_smul]
      have hdisj : Disjoint (varSupport ((A 0).factors.get j₁))
          (varSupport ((A 0).factors.get j₂)) := by
        have hpw := List.pairwise_iff_get.mp hml.1
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · exact hpw j₁ j₂ hlt
        · exact (hpw j₂ j₁ hgt).symm
      exact not_proportional_of_disjoint_nonzero
        ((A 0).factors_ne_zero _ (List.get_mem _ _))
        ((A 0).factors_ne_zero _ (List.get_mem _ _)) hdisj hprop
  have hΔ1_eq_zero : Δ1 = 0 := by
    rw [hΔ0_eq_zero, zero_add] at hΔ_sum
    exact hΔ_sum
  constructor
  · apply sub_eq_zero.mp
    rw [hgate0_diff, hΔ0_eq_zero, map_zero, mul_zero]
  · apply sub_eq_zero.mp
    rw [hgate1_diff, hΔ1_eq_zero, map_zero, mul_zero]

end MultilinearStructure

/-! ## Section 2: High-Rank Uniqueness (`Corollary 7`) and Exact `k`-Linear-Form Representations -/

section HighRankUniquenessAndExactLinForms

variable {𝔽 : Type*} [Field 𝔽]

/-- Negate the scalar coefficient of a multiplication gate. -/
def negProdGate {n d : Nat} (T : ProdGate 𝔽 n d) : ProdGate 𝔽 n d where
  coeff := -T.coeff
  factors := T.factors
  factors_len_le := T.factors_len_le
  factors_ne_zero := T.factors_ne_zero

/-- Negating a gate negates its polynomial. -/
@[simp] theorem evalGate_negProdGate {n d : Nat} (T : ProdGate 𝔽 n d) :
    evalGate (negProdGate T) = -evalGate T := by
  simp [negProdGate, evalGate, map_neg, neg_mul]

/-- The unconditional Saxena–Seshadhri (2011) `k = 4` simple minimal zero rank bound
`12 * (Nat.log 2 d + 2)`. -/
def shpilkaR4Bound (d : Nat) : Nat :=
  12 * (Nat.log 2 d + 2)

/-- Helper: pull a member of a list to the head up to permutation. -/
private theorem exists_perm_cons {α : Type*} {a : α} {L : List α} (ha : a ∈ L) :
    ∃ rest : List α, L.Perm (a :: rest) := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact ⟨xs, List.Perm.refl _⟩
    · obtain ⟨rest, hperm⟩ := ih hxs
      exact ⟨x :: rest, (hperm.cons x).trans (List.Perm.swap a x rest)⟩

/-- Helper: strip a single common nonzero linear factor `linForm v` out of a nonzero `ProdGate`,
strictly decreasing its factor count while factoring out `linForm v`. -/
theorem strip_factor_from_gate {n d : Nat} (T : ProdGate 𝔽 n d) {v : Fin n → 𝔽}
    (hv : v ≠ 0) (hdvd : linForm v ∣ evalGate T) :
    ∃ T' : ProdGate 𝔽 n d,
      evalGate T = linForm v * evalGate T' ∧
      (T.coeff ≠ 0 → T'.factors.length + 1 = T.factors.length) ∧
      (T.coeff = 0 → T'.coeff = 0 ∧ T'.factors.length ≤ T.factors.length) := by
  by_cases hc : T.coeff = 0
  · refine ⟨⟨0, [], Nat.zero_le d, by intro _ h; cases h⟩, ?_, ?_, ?_⟩
    · simp [evalGate, hc]
    · intro hne; exact absurd hc hne
    · intro _; exact ⟨rfl, Nat.zero_le _⟩
  · obtain ⟨w, hw, c, hc_ne, hcw⟩ := (linForm_dvd_evalGate_iff hv hc).mp hdvd
    obtain ⟨rest, hperm⟩ := exists_perm_cons hw
    have hlen : rest.length + 1 = T.factors.length := by
      have := hperm.length_eq
      simpa using this.symm
    have hrest_le : rest.length ≤ d := by
      have hle := T.factors_len_le
      omega
    refine ⟨⟨T.coeff * c, rest, hrest_le,
        fun u hu => T.factors_ne_zero u (hperm.mem_iff.mpr (List.mem_cons_of_mem w hu))⟩,
      ?_, fun _ => hlen, fun h0 => absurd h0 hc⟩
    have hprod : (T.factors.map linForm).prod = linForm w * (rest.map linForm).prod := by
      have := (hperm.map linForm).prod_eq
      simpa using this
    unfold evalGate
    dsimp only
    rw [hprod, ← hcw, linForm_smul, map_mul]
    ring

/-- Helper: factor out all common linear factors from a `ΣΠΣ(k, d)` circuit `C` having at least one
nonzero gate `i₀`, yielding a **simple** circuit `C'` and a list `H` of nonzero linear forms such
that `evalGate (C i) = (H.map linForm).prod * evalGate (C' i)` for every `i : Fin k`. -/
theorem strip_all_common_factors {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (i₀ : Fin k) (hc₀ : (C i₀).coeff ≠ 0) :
    ∃ (H : List (Fin n → 𝔽)) (C' : SPSCircuit 𝔽 n k d),
      (∀ u ∈ H, u ≠ 0) ∧
      IsSimple C' ∧
      ∀ i : Fin k, evalGate (C i) = (H.map linForm).prod * evalGate (C' i) := by
  classical
  generalize hm : (C i₀).factors.length = m
  induction m generalizing C with
  | zero =>
    refine ⟨[], C, (fun _ h => by cases h), ?_, (fun i => by simp)⟩
    intro v hv hall
    obtain ⟨w, hw, _⟩ := (linForm_dvd_evalGate_iff hv hc₀).mp (hall i₀)
    have hnil : (C i₀).factors = [] := List.eq_nil_of_length_eq_zero hm
    rw [hnil] at hw
    cases hw
  | succ m' ih =>
    by_cases hsimp : IsSimple C
    · exact ⟨[], C, (fun _ h => by cases h), hsimp, (fun i => by simp)⟩
    · unfold IsSimple at hsimp
      push Not at hsimp
      obtain ⟨v, hv, hall⟩ := hsimp
      have hstep : ∀ i : Fin k, ∃ T' : ProdGate 𝔽 n d,
          evalGate (C i) = linForm v * evalGate T' ∧
          ((C i).coeff ≠ 0 → T'.factors.length + 1 = (C i).factors.length) ∧
          ((C i).coeff = 0 → T'.coeff = 0 ∧ T'.factors.length ≤ (C i).factors.length) :=
        fun i => strip_factor_from_gate (C i) hv (hall i)
      choose C1 hC1_eq hC1_len hC1_zero using hstep
      have hc1_ne : (C1 i₀).coeff ≠ 0 := by
        intro h0
        have heq := hC1_eq i₀
        rw [(evalGate_eq_zero_iff (C1 i₀)).mpr h0, mul_zero] at heq
        exact hc₀ ((evalGate_eq_zero_iff (C i₀)).mp heq)
      have hlen1 : (C1 i₀).factors.length = m' := by
        have := hC1_len i₀ hc₀
        omega
      obtain ⟨H, C', hH_ne, hC'_simp, hC'_eq⟩ := ih C1 hc1_ne hlen1
      refine ⟨v :: H, C', ?_, hC'_simp, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | huH
        · exact hv
        · exact hH_ne u huH
      · intro i
        simp only [List.map_cons, List.prod_cons, mul_assoc]
        rw [hC1_eq i, hC'_eq i]

/-- Helper: if a product of nonzero linear forms `H` divides both `G * A` and `G * B` where
`A, B` share no common nonzero linear factor, then `(H.map linForm).prod ∣ (G.map linForm).prod`. -/
theorem prod_linForm_dvd_of_coprime_gates {n d : Nat} {G H : List (Fin n → 𝔽)}
    (hG : ∀ u ∈ G, u ≠ 0) (hH : ∀ u ∈ H, u ≠ 0)
    (S : SPSCircuit 𝔽 n 2 d) (hsimp : IsSimple S)
    (hd0 : (H.map linForm).prod ∣ (G.map linForm).prod * evalGate (S 0))
    (hd1 : (H.map linForm).prod ∣ (G.map linForm).prod * evalGate (S 1)) :
    (H.map linForm).prod ∣ (G.map linForm).prod := by
  induction H generalizing G with
  | nil => simp
  | cons v rest ih =>
    have hv : v ≠ 0 := hH v (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u ≠ 0 := fun u hu => hH u (List.mem_cons_of_mem v hu)
    simp only [List.map_cons, List.prod_cons] at hd0 hd1 ⊢
    have hv_dvd0 : linForm v ∣ (G.map linForm).prod * evalGate (S 0) :=
      dvd_trans (dvd_mul_right _ _) hd0
    have hv_dvd1 : linForm v ∣ (G.map linForm).prod * evalGate (S 1) :=
      dvd_trans (dvd_mul_right _ _) hd1
    have hv_G : linForm v ∣ (G.map linForm).prod := by
      rcases (prime_linForm hv).dvd_mul.mp hv_dvd0 with h | hs0
      · exact h
      · rcases (prime_linForm hv).dvd_mul.mp hv_dvd1 with h | hs1
        · exact h
        · exfalso
          refine hsimp v hv (fun i => ?_)
          fin_cases i
          · exact hs0
          · exact hs1
    obtain ⟨w, hw, c, hcw⟩ := (linForm_dvd_prod_iff hv G).mp hv_G
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hcw
      exact hG w hw hcw.symm
    obtain ⟨G', hperm⟩ := exists_perm_cons hw
    have hG_prod : (G.map linForm).prod =
        linForm v * (MvPolynomial.C c * (G'.map linForm).prod) := by
      have hp := (hperm.map linForm).prod_eq
      simp only [List.map_cons, List.prod_cons] at hp
      rw [hp, ← hcw, linForm_smul]
      ring
    have hG'_ne : ∀ u ∈ G', u ≠ 0 := fun u hu =>
      hG u (hperm.mem_iff.mpr (List.mem_cons_of_mem w hu))
    have hd0' : (rest.map linForm).prod ∣ (G'.map linForm).prod * evalGate (S 0) := by
      rw [hG_prod] at hd0
      have hmul : linForm v * (rest.map linForm).prod ∣
          linForm v * (MvPolynomial.C c * ((G'.map linForm).prod * evalGate (S 0))) := by
        simpa [mul_assoc] using hd0
      have hcancel : (rest.map linForm).prod ∣
          MvPolynomial.C c * ((G'.map linForm).prod * evalGate (S 0)) := by
        rcases hmul with ⟨q, hq⟩
        refine ⟨q, mul_left_cancel₀ (linForm_ne_zero hv) ?_⟩
        simpa [mul_assoc] using hq
      have hunit : IsUnit (MvPolynomial.C c : MvPolynomial (Fin n) 𝔽) :=
        (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
      exact hunit.dvd_mul_left.mp hcancel
    have hd1' : (rest.map linForm).prod ∣ (G'.map linForm).prod * evalGate (S 1) := by
      rw [hG_prod] at hd1
      have hmul : linForm v * (rest.map linForm).prod ∣
          linForm v * (MvPolynomial.C c * ((G'.map linForm).prod * evalGate (S 1))) := by
        simpa [mul_assoc] using hd1
      have hcancel : (rest.map linForm).prod ∣
          MvPolynomial.C c * ((G'.map linForm).prod * evalGate (S 1)) := by
        rcases hmul with ⟨q, hq⟩
        refine ⟨q, mul_left_cancel₀ (linForm_ne_zero hv) ?_⟩
        simpa [mul_assoc] using hq
      have hunit : IsUnit (MvPolynomial.C c : MvPolynomial (Fin n) 𝔽) :=
        (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
      exact hunit.dvd_mul_left.mp hcancel
    have hrest_dvd : (rest.map linForm).prod ∣ (G'.map linForm).prod :=
      ih hG'_ne hrest hd0' hd1'
    rw [hG_prod]
    rcases hrest_dvd with ⟨q, hq⟩
    refine ⟨MvPolynomial.C c * q, ?_⟩
    rw [hq]
    ring

/-- Helper: a simple `ΣΠΣ(2, d)` circuit with nonzero gate scalars and positive rank computes a
nonzero polynomial. -/
theorem simple_pos_rank_evalPoly_ne_zero {n d : Nat} (S : SPSCircuit 𝔽 n 2 d)
    (hsimp : IsSimple S) (hc0 : (S 0).coeff ≠ 0) (hc1 : (S 1).coeff ≠ 0)
    (hrank : 0 < circuitRank S) :
    evalPoly S ≠ 0 := by
  intro hz
  have hform : ∃ (i : Fin 2) (v : Fin n → 𝔽), v ∈ (S i).factors := by
    by_contra hemp
    push Not at hemp
    have hbot : circuitSpan S = ⊥ := by
      rw [circuitSpan, Submodule.span_eq_bot]
      rintro v ⟨i, hi⟩
      exact absurd hi (hemp i v)
    have h0 : circuitRank S = 0 := by unfold circuitRank; rw [hbot]; simp
    omega
  have hsum : evalGate (S 0) + evalGate (S 1) = 0 := by
    simpa [evalPoly, Fin.sum_univ_two] using hz
  obtain ⟨i, v, hv⟩ := hform
  have hv_ne : v ≠ 0 := (S i).factors_ne_zero v hv
  refine hsimp v hv_ne (fun j => ?_)
  fin_cases i
  · have hd0 : linForm v ∣ evalGate (S 0) :=
      (linForm_dvd_evalGate_iff hv_ne hc0).mpr ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩
    fin_cases j
    · exact hd0
    · change linForm v ∣ evalGate (S 1)
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact hd0.neg_right
  · have hd1 : linForm v ∣ evalGate (S 1) :=
      (linForm_dvd_evalGate_iff hv_ne hc1).mpr ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩
    fin_cases j
    · change linForm v ∣ evalGate (S 0)
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact hd1.neg_right
    · exact hd1

/-- **Parametric `ΣΠΣ(2)` Uniqueness Above `ΣΠΣ(3)`/`ΣΠΣ(4)` Rank Bounds:**
Given any rank threshold `R4` bounding every simple minimal zero `ΣΠΣ(3, d)` and `ΣΠΣ(4, d)`
circuit over `𝔽`, let `C₁, C₂ : SPSCircuit 𝔽 n 2 d` compute the same polynomial, where `C₁`
factors as `(G.map linForm).prod * S₁` with `S₁` simple, both gates of `S₁` nonzero, and
`R4 < circuitRank S₁`. Then `C₁` and `C₂` have the exact same pair of gate polynomials (up to
swapping the two gates). -/
theorem sps2_uniqueness_of_rank_bounds {n d R4 : Nat}
    (hR3 : ∀ Z : SPSCircuit 𝔽 n 3 d, IsZero Z → IsSimple Z → IsMinimal Z → circuitRank Z ≤ R4)
    (hR4 : ∀ Z : SPSCircuit 𝔽 n 4 d, IsZero Z → IsSimple Z → IsMinimal Z → circuitRank Z ≤ R4)
    (C₁ C₂ : SPSCircuit 𝔽 n 2 d) (heq : evalPoly C₁ = evalPoly C₂)
    (G : List (Fin n → 𝔽)) (hG : ∀ u ∈ G, u ≠ 0)
    (S₁ : SPSCircuit 𝔽 n 2 d) (hsimp : IsSimple S₁)
    (hc0 : (S₁ 0).coeff ≠ 0) (hc1 : (S₁ 1).coeff ≠ 0)
    (hfac : ∀ i : Fin 2, evalGate (C₁ i) = (G.map linForm).prod * evalGate (S₁ i))
    (hrank : R4 < circuitRank S₁) :
    (evalGate (C₁ 0) = evalGate (C₂ 0) ∧ evalGate (C₁ 1) = evalGate (C₂ 1)) ∨
    (evalGate (C₁ 0) = evalGate (C₂ 1) ∧ evalGate (C₁ 1) = evalGate (C₂ 0)) := by
  classical
  have hS1_pos : 0 < circuitRank S₁ := by omega
  have hS1_nz : evalPoly S₁ ≠ 0 := simple_pos_rank_evalPoly_ne_zero S₁ hsimp hc0 hc1 hS1_pos
  have hG_nz : (G.map linForm).prod ≠ 0 := prod_linForm_ne_zero G hG
  have hC10_nz : evalGate (C₁ 0) ≠ 0 := by
    rw [hfac 0]; exact mul_ne_zero hG_nz (mt (evalGate_eq_zero_iff (S₁ 0)).mp hc0)
  have hC11_nz : evalGate (C₁ 1) ≠ 0 := by
    rw [hfac 1]; exact mul_ne_zero hG_nz (mt (evalGate_eq_zero_iff (S₁ 1)).mp hc1)
  have hC1_nz : evalPoly C₁ ≠ 0 := by
    have h1 : evalPoly C₁ = (G.map linForm).prod * evalPoly S₁ := by
      simp only [evalPoly, Fin.sum_univ_two, hfac, mul_add]
    rw [h1]; exact mul_ne_zero hG_nz hS1_nz
  let Z : SPSCircuit 𝔽 n 4 d := fun i =>
    match i with
    | ⟨0, _⟩ => C₁ 0
    | ⟨1, _⟩ => C₁ 1
    | ⟨2, _⟩ => negProdGate (C₂ 0)
    | ⟨3, _⟩ => negProdGate (C₂ 1)
  have hZ_zero : IsZero Z := by
    unfold IsZero evalPoly
    rw [Fin.sum_univ_four]
    simp only [Z, evalGate_negProdGate]
    have h1 : evalGate (C₁ 0) + evalGate (C₁ 1) = evalGate (C₂ 0) + evalGate (C₂ 1) := by
      simpa [evalPoly, Fin.sum_univ_two] using heq
    calc evalGate (C₁ 0) + evalGate (C₁ 1) + -evalGate (C₂ 0) + -evalGate (C₂ 1)
        = (evalGate (C₁ 0) + evalGate (C₁ 1)) - (evalGate (C₂ 0) + evalGate (C₂ 1)) := by ring
      _ = 0 := sub_eq_zero.mpr h1
  have hZ0_c : (Z 0).coeff ≠ 0 := mt (evalGate_eq_zero_iff (C₁ 0)).mpr hC10_nz
  obtain ⟨H, Z', hH_ne, hZ'_simp, hZ'_eq⟩ := strip_all_common_factors Z 0 hZ0_c
  have hH_nz : (H.map linForm).prod ≠ 0 := prod_linForm_ne_zero H hH_ne
  have hZ'_zero : IsZero Z' := by
    unfold IsZero evalPoly
    apply mul_left_cancel₀ hH_nz
    rw [mul_zero, Finset.mul_sum]
    have hsum : ∑ i : Fin 4, (H.map linForm).prod * evalGate (Z' i) = evalPoly Z := by
      unfold evalPoly
      exact Finset.sum_congr rfl (fun i _ => (hZ'_eq i).symm)
    rw [hsum]
    exact hZ_zero
  have hH_dvd_G : (H.map linForm).prod ∣ (G.map linForm).prod := by
    apply prod_linForm_dvd_of_coprime_gates hG hH_ne S₁ hsimp
    · rw [← hfac 0]; exact ⟨evalGate (Z' 0), hZ'_eq 0⟩
    · rw [← hfac 1]; exact ⟨evalGate (Z' 1), hZ'_eq 1⟩
  obtain ⟨r, hr⟩ := hH_dvd_G
  have hr_nz : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact hG_nz hr
  have hZ'0_eq : evalGate (Z' 0) = r * evalGate (S₁ 0) := by
    apply mul_left_cancel₀ hH_nz
    rw [← hZ'_eq 0]
    change evalGate (C₁ 0) = _
    rw [hfac 0, hr, mul_assoc]
  have hZ'1_eq : evalGate (Z' 1) = r * evalGate (S₁ 1) := by
    apply mul_left_cancel₀ hH_nz
    rw [← hZ'_eq 1]
    change evalGate (C₁ 1) = _
    rw [hfac 1, hr, mul_assoc]
  have hZ'0_c : (Z' 0).coeff ≠ 0 := by
    intro h0
    have hz0 := (evalGate_eq_zero_iff (Z' 0)).mpr h0
    rw [hZ'0_eq] at hz0
    exact mul_ne_zero hr_nz (mt (evalGate_eq_zero_iff (S₁ 0)).mp hc0) hz0
  have hZ'1_c : (Z' 1).coeff ≠ 0 := by
    intro h0
    have hz1 := (evalGate_eq_zero_iff (Z' 1)).mpr h0
    rw [hZ'1_eq] at hz1
    exact mul_ne_zero hr_nz (mt (evalGate_eq_zero_iff (S₁ 1)).mp hc1) hz1
  have hrank_le : circuitRank S₁ ≤ circuitRank Z' := by
    apply circuitRank_le_of_factors_subset S₁ (circuitSpan Z')
    intro i v hv
    have hv_ne : v ≠ 0 := (S₁ i).factors_ne_zero v hv
    fin_cases i
    · have hd : linForm v ∣ evalGate (Z' 0) := by
        rw [hZ'0_eq]
        exact dvd_mul_of_dvd_right
          ((linForm_dvd_evalGate_iff hv_ne hc0).mpr ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩) r
      obtain ⟨w, hw, c, hc_ne, hcw⟩ := (linForm_dvd_evalGate_iff hv_ne hZ'0_c).mp hd
      have hv_eq : v = c⁻¹ • w := by rw [← hcw, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, hw⟩)
    · have hd : linForm v ∣ evalGate (Z' 1) := by
        rw [hZ'1_eq]
        exact dvd_mul_of_dvd_right
          ((linForm_dvd_evalGate_iff hv_ne hc1).mpr ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩) r
      obtain ⟨w, hw, c, hc_ne, hcw⟩ := (linForm_dvd_evalGate_iff hv_ne hZ'1_c).mp hd
      have hv_eq : v = c⁻¹ • w := by rw [← hcw, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, hw⟩)
  have hnot_min : ¬ IsMinimal Z' := by
    intro hmin
    have hbd := hR4 Z' hZ'_zero hZ'_simp hmin
    omega
  -- Helper ruling out any 3-gate collapse `Z' 0 + Z' 1 + Z' j = 0` (`j ∈ {2, 3}`).
  have hno_three : ∀ j : Fin 4, j = 2 ∨ j = 3 →
      evalGate (Z' 0) + evalGate (Z' 1) + evalGate (Z' j) ≠ 0 := by
    intro j hj h3z
    let W3 : SPSCircuit 𝔽 n 3 d := fun t =>
      match t with
      | ⟨0, _⟩ => Z' 0
      | ⟨1, _⟩ => Z' 1
      | ⟨2, _⟩ => Z' j
    have hW3_zero : IsZero W3 := by
      unfold IsZero evalPoly
      rw [Fin.sum_univ_three]
      exact h3z
    obtain ⟨H3, W3', hH3_ne, hW3'_simp, hW3'_eq⟩ := strip_all_common_factors W3 0 hZ'0_c
    have hH3_nz : (H3.map linForm).prod ≠ 0 := prod_linForm_ne_zero H3 hH3_ne
    have hW3'_zero : IsZero W3' := by
      unfold IsZero evalPoly
      apply mul_left_cancel₀ hH3_nz
      rw [mul_zero, Finset.mul_sum]
      have hsum : ∑ i : Fin 3, (H3.map linForm).prod * evalGate (W3' i) = evalPoly W3 := by
        unfold evalPoly; exact Finset.sum_congr rfl (fun i _ => (hW3'_eq i).symm)
      rw [hsum]; exact hW3_zero
    have hHH3_dvd_G : ((H ++ H3).map linForm).prod ∣ (G.map linForm).prod := by
      have hHH3_ne : ∀ u ∈ H ++ H3, u ≠ 0 := by
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hH_ne u h1
        · exact hH3_ne u h2
      apply prod_linForm_dvd_of_coprime_gates hG hHH3_ne S₁ hsimp
      · rw [List.map_append, List.prod_append, ← hfac 0]
        refine ⟨evalGate (W3' 0), ?_⟩
        rw [mul_assoc, ← hW3'_eq 0]
        exact hZ'_eq 0
      · rw [List.map_append, List.prod_append, ← hfac 1]
        refine ⟨evalGate (W3' 1), ?_⟩
        rw [mul_assoc, ← hW3'_eq 1]
        exact hZ'_eq 1
    obtain ⟨r3, hr3⟩ := hHH3_dvd_G
    rw [List.map_append, List.prod_append] at hr3
    have hr3_nz : r3 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr3; exact hG_nz hr3
    have hW3'0_eq : evalGate (W3' 0) = r3 * evalGate (S₁ 0) := by
      apply mul_left_cancel₀ (mul_ne_zero hH_nz hH3_nz)
      have h1 : (H.map linForm).prod * (H3.map linForm).prod * evalGate (W3' 0) = evalGate (C₁ 0) := by
        rw [mul_assoc, ← hW3'_eq 0]; exact (hZ'_eq 0).symm
      rw [h1, hfac 0, hr3, mul_assoc]
    have hW3'1_eq : evalGate (W3' 1) = r3 * evalGate (S₁ 1) := by
      apply mul_left_cancel₀ (mul_ne_zero hH_nz hH3_nz)
      have h1 : (H.map linForm).prod * (H3.map linForm).prod * evalGate (W3' 1) = evalGate (C₁ 1) := by
        rw [mul_assoc, ← hW3'_eq 1]; exact (hZ'_eq 1).symm
      rw [h1, hfac 1, hr3, mul_assoc]
    have hW3'0_nz : evalGate (W3' 0) ≠ 0 := by
      rw [hW3'0_eq]; exact mul_ne_zero hr3_nz (mt (evalGate_eq_zero_iff (S₁ 0)).mp hc0)
    have hW3'1_nz : evalGate (W3' 1) ≠ 0 := by
      rw [hW3'1_eq]; exact mul_ne_zero hr3_nz (mt (evalGate_eq_zero_iff (S₁ 1)).mp hc1)
    have hW3'01_nz : evalGate (W3' 0) + evalGate (W3' 1) ≠ 0 := by
      rw [hW3'0_eq, hW3'1_eq, ← mul_add]
      exact mul_ne_zero hr3_nz (by simpa [evalPoly, Fin.sum_univ_two] using hS1_nz)
    have hW3'2_nz : evalGate (W3' 2) ≠ 0 := by
      intro h2
      have hz := hW3'_zero
      unfold IsZero evalPoly at hz
      rw [Fin.sum_univ_three, h2, add_zero] at hz
      exact hW3'01_nz hz
    have hW3'_min : IsMinimal W3' := by
      intro T hT_ne hT_univ hT_sum
      have hcompl : ∑ i ∈ Tᶜ, evalGate (W3' i) = 0 := by
        have htot : ∑ i ∈ T, evalGate (W3' i) + ∑ i ∈ Tᶜ, evalGate (W3' i) = 0 := by
          rw [Finset.sum_add_sum_compl]; exact hW3'_zero
        rw [hT_sum, zero_add] at htot
        exact htot
      have h0_or_c : T.card = 1 ∨ Tᶜ.card = 1 := by
        have htot_card : T.card + Tᶜ.card = 3 := by
          simp [Finset.card_add_card_compl]
        have hpos1 : 0 < T.card := Finset.card_pos.mpr hT_ne
        have hpos2 : 0 < Tᶜ.card := by
          apply Finset.card_pos.mpr
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
          exact hT_univ hemp
        omega
      rcases h0_or_c with hc | hc
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        rw [ha, Finset.sum_singleton] at hT_sum
        fin_cases a
        · exact hW3'0_nz hT_sum
        · exact hW3'1_nz hT_sum
        · exact hW3'2_nz hT_sum
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        rw [ha, Finset.sum_singleton] at hcompl
        fin_cases a
        · exact hW3'0_nz hcompl
        · exact hW3'1_nz hcompl
        · exact hW3'2_nz hcompl
    have hrank3 : circuitRank S₁ ≤ circuitRank W3' := by
      apply circuitRank_le_of_factors_subset S₁ (circuitSpan W3')
      intro i v hv
      have hv_ne : v ≠ 0 := (S₁ i).factors_ne_zero v hv
      have h0c : (W3' 0).coeff ≠ 0 := mt (evalGate_eq_zero_iff (W3' 0)).mpr hW3'0_nz
      have h1c : (W3' 1).coeff ≠ 0 := mt (evalGate_eq_zero_iff (W3' 1)).mpr hW3'1_nz
      fin_cases i
      · have hd : linForm v ∣ evalGate (W3' 0) := by
          rw [hW3'0_eq]
          exact dvd_mul_of_dvd_right
            ((linForm_dvd_evalGate_iff hv_ne hc0).mpr ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩) r3
        obtain ⟨w, hw, c, hc_ne, hcw⟩ := (linForm_dvd_evalGate_iff hv_ne h0c).mp hd
        have hv_eq : v = c⁻¹ • w := by rw [← hcw, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, hw⟩)
      · have hd : linForm v ∣ evalGate (W3' 1) := by
          rw [hW3'1_eq]
          exact dvd_mul_of_dvd_right
            ((linForm_dvd_evalGate_iff hv_ne hc1).mpr ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩) r3
        obtain ⟨w, hw, c, hc_ne, hcw⟩ := (linForm_dvd_evalGate_iff hv_ne h1c).mp hd
        have hv_eq : v = c⁻¹ • w := by rw [← hcw, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, hw⟩)
    have hbd3 := hR3 W3' hW3'_zero hW3'_simp hW3'_min
    omega
  -- Now extract a nonempty proper zero subset `T` of `Fin 4`.
  unfold IsMinimal at hnot_min
  push Not at hnot_min
  obtain ⟨T, hT_ne, hT_univ, hT_sum⟩ := hnot_min
  have hT_compl_sum : ∑ i ∈ Tᶜ, evalGate (Z' i) = 0 := by
    have htot : ∑ i ∈ T, evalGate (Z' i) + ∑ i ∈ Tᶜ, evalGate (Z' i) = 0 := by
      rw [Finset.sum_add_sum_compl]; exact hZ'_zero
    rw [hT_sum, zero_add] at htot
    exact htot
  have hZ'0_nz : evalGate (Z' 0) ≠ 0 := mt (evalGate_eq_zero_iff (Z' 0)).mp hZ'0_c
  have hZ'1_nz : evalGate (Z' 1) ≠ 0 := mt (evalGate_eq_zero_iff (Z' 1)).mp hZ'1_c
  have hZ'01_nz : evalGate (Z' 0) + evalGate (Z' 1) ≠ 0 := by
    rw [hZ'0_eq, hZ'1_eq, ← mul_add]
    exact mul_ne_zero hr_nz (by simpa [evalPoly, Fin.sum_univ_two] using hS1_nz)
  -- Rule out any single-gate vanishing in `Z'`.
  have hZ'2_nz : evalGate (Z' 2) ≠ 0 := by
    intro h2
    apply hno_three 3 (Or.inr rfl)
    have hz := hZ'_zero
    unfold IsZero evalPoly at hz
    rw [Fin.sum_univ_four, h2, add_zero] at hz
    exact hz
  have hZ'3_nz : evalGate (Z' 3) ≠ 0 := by
    intro h3
    apply hno_three 2 (Or.inl rfl)
    have hz := hZ'_zero
    unfold IsZero evalPoly at hz
    rw [Fin.sum_univ_four, h3, add_zero] at hz
    exact hz
  have hno_singleton : ∀ S : Finset (Fin 4), S.card = 1 → ∑ i ∈ S, evalGate (Z' i) ≠ 0 := by
    intro S hSc
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hSc
    rw [ha, Finset.sum_singleton]
    fin_cases a
    · exact hZ'0_nz
    · exact hZ'1_nz
    · exact hZ'2_nz
    · exact hZ'3_nz
  have hT_card2 : T.card = 2 := by
    have htot : T.card + Tᶜ.card = 4 := by simp [Finset.card_add_card_compl]
    have hpos1 : 0 < T.card := Finset.card_pos.mpr hT_ne
    have hpos2 : 0 < Tᶜ.card := by
      apply Finset.card_pos.mpr
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
      exact hT_univ hemp
    have hne1 : T.card ≠ 1 := fun h1 => hno_singleton T h1 hT_sum
    have hne3 : Tᶜ.card ≠ 1 := fun h1 => hno_singleton Tᶜ h1 hT_compl_sum
    omega
  -- Pick the unique partner of `0` inside `T` or `Tᶜ`.
  have hpair_zero : ∃ U : Finset (Fin 4), U.card = 2 ∧ (0 : Fin 4) ∈ U ∧
      ∑ i ∈ U, evalGate (Z' i) = 0 ∧ ∑ i ∈ Uᶜ, evalGate (Z' i) = 0 := by
    by_cases h0T : (0 : Fin 4) ∈ T
    · exact ⟨T, hT_card2, h0T, hT_sum, hT_compl_sum⟩
    · have hTc2 : Tᶜ.card = 2 := by
        have htot : T.card + Tᶜ.card = 4 := by simp [Finset.card_add_card_compl]
        omega
      refine ⟨Tᶜ, hTc2, Finset.mem_compl.mpr h0T, hT_compl_sum, ?_⟩
      simpa using hT_sum
  obtain ⟨U, hU2, h0U, hU_sum, hUc_sum⟩ := hpair_zero
  obtain ⟨b, hb_ne, hU_eq⟩ : ∃ b : Fin 4, b ≠ 0 ∧ U = {0, b} := by
    have he1 : (U.erase 0).card = 1 := by
      rw [Finset.card_erase_of_mem h0U, hU2]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp he1
    have hb_in : b ∈ U.erase 0 := by rw [hb]; exact Finset.mem_singleton_self b
    refine ⟨b, (Finset.mem_erase.mp hb_in).1, ?_⟩
    rw [← Finset.insert_erase h0U, hb]
  rw [hU_eq, Finset.sum_pair (Ne.symm hb_ne)] at hU_sum
  fin_cases b
  · exact absurd rfl hb_ne
  · exact absurd hU_sum hZ'01_nz
  · left
    have h02 : evalGate (C₁ 0) = evalGate (C₂ 0) := by
      have hm := congrArg ((H.map linForm).prod * ·) hU_sum
      dsimp only at hm
      have h2eq : (H.map linForm).prod * evalGate (Z' ⟨2, by decide⟩) = evalGate (Z ⟨2, by decide⟩) :=
        (hZ'_eq ⟨2, by decide⟩).symm
      rw [mul_add, mul_zero, ← hZ'_eq 0, h2eq] at hm
      simp only [Z, evalGate_negProdGate] at hm
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hm)
    have h13 : evalGate (C₁ 1) = evalGate (C₂ 1) := by
      have hsum : evalGate (C₁ 0) + evalGate (C₁ 1) = evalGate (C₂ 0) + evalGate (C₂ 1) := by
        simpa [evalPoly, Fin.sum_univ_two] using heq
      rw [h02] at hsum
      exact add_left_cancel hsum
    exact ⟨h02, h13⟩
  · right
    have h03 : evalGate (C₁ 0) = evalGate (C₂ 1) := by
      have hm := congrArg ((H.map linForm).prod * ·) hU_sum
      dsimp only at hm
      have h3eq : (H.map linForm).prod * evalGate (Z' ⟨3, by decide⟩) = evalGate (Z ⟨3, by decide⟩) :=
        (hZ'_eq ⟨3, by decide⟩).symm
      rw [mul_add, mul_zero, ← hZ'_eq 0, h3eq] at hm
      simp only [Z, evalGate_negProdGate] at hm
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hm)
    have h12 : evalGate (C₁ 1) = evalGate (C₂ 0) := by
      have hsum : evalGate (C₁ 0) + evalGate (C₁ 1) = evalGate (C₂ 0) + evalGate (C₂ 1) := by
        simpa [evalPoly, Fin.sum_univ_two] using heq
      rw [h03, add_comm (evalGate (C₂ 0))] at hsum
      exact add_left_cancel hsum
    exact ⟨h03, h12⟩

/-- **Shpilka (2007/2009) Corollary 7 (`shpilka09_cor7_sps2_uniqueness`):**
Unconditional arbitrary-field `ΣΠΣ(2, d)` uniqueness theorem instantiated directly via the
Saxena–Seshadhri (2011) rank bound `shpilkaR4Bound d = 12 * (Nat.log 2 d + 2)`:
if `C₁, C₂ : SPSCircuit 𝔽 n 2 d` (`1 ≤ d`) compute the same polynomial and the simplification `S₁`
of `C₁` has `circuitRank S₁ > 12 * (Nat.log 2 d + 2)`, then `C₁` and `C₂` have the exact same two
multiplication gates (up to swapping). -/
theorem shpilka09_cor7_sps2_uniqueness {n d : Nat}
    (C₁ C₂ : SPSCircuit 𝔽 n 2 d) (heq : evalPoly C₁ = evalPoly C₂)
    (G : List (Fin n → 𝔽)) (hG : ∀ u ∈ G, u ≠ 0)
    (S₁ : SPSCircuit 𝔽 n 2 d) (hsimp : IsSimple S₁)
    (hc0 : (S₁ 0).coeff ≠ 0) (hc1 : (S₁ 1).coeff ≠ 0)
    (hfac : ∀ i : Fin 2, evalGate (C₁ i) = (G.map linForm).prod * evalGate (S₁ i))
    (hrank : shpilkaR4Bound d < circuitRank S₁) :
    (evalGate (C₁ 0) = evalGate (C₂ 0) ∧ evalGate (C₁ 1) = evalGate (C₂ 1)) ∨
    (evalGate (C₁ 0) = evalGate (C₂ 1) ∧ evalGate (C₁ 1) = evalGate (C₂ 0)) := by
  refine sps2_uniqueness_of_rank_bounds (R4 := shpilkaR4Bound d) ?_ ?_ C₁ C₂ heq G hG S₁
    hsimp hc0 hc1 hfac hrank
  · intro Z hz hs hm
    have hbd := (ss11_depth3_almost_optimal_rank_bound Z (by omega) hz hs hm).1
    unfold shpilkaR4Bound
    omega
  · intro Z hz hs hm
    have hbd := (ss11_depth3_almost_optimal_rank_bound Z (by omega) hz hs hm).1
    unfold shpilkaR4Bound
    omega

/-- A polynomial `h : MvPolynomial (Fin n) 𝔽` **depends on `k` linear forms**
(*Shpilka Definition 17*) if it equals `MvPolynomial.aeval (fun i => linForm (L i)) P` for some
`L : Fin k → (Fin n → 𝔽)` and `P : MvPolynomial (Fin k) 𝔽`. -/
def DependsOnLinForms {n : Nat} (h : MvPolynomial (Fin n) 𝔽) (k : Nat) : Prop :=
  ∃ (L : Fin k → (Fin n → 𝔽)) (P : MvPolynomial (Fin k) 𝔽),
    h = MvPolynomial.aeval (fun i => linForm (L i)) P

/-- A polynomial `h` **depends on exactly `k` linear forms** (*Shpilka Definition 17*) if it
depends on `k` linear forms and on no strictly smaller number `k' < k`. -/
def DependsOnExactly {n : Nat} (k : Nat) (h : MvPolynomial (Fin n) 𝔽) : Prop :=
  DependsOnLinForms h k ∧ ∀ k' : Nat, k' < k → ¬ DependsOnLinForms h k'

/-- Linear map `(Fin k → 𝔽) →ₗ[𝔽] (Fin n → 𝔽)` sending the standard basis `e_i` to `L i`. -/
def linTupleMap {n k : Nat} (L : Fin k → (Fin n → 𝔽)) :
    (Fin k → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) :=
  LinearMap.lsum 𝔽 (fun _ => 𝔽) 𝔽 (fun i => LinearMap.smulRight LinearMap.id (L i))

/-- `linTupleMap L` sends the `i`-th standard basis vector to `L i`. -/
@[simp] theorem linTupleMap_single {n k : Nat} (L : Fin k → (Fin n → 𝔽)) (i : Fin k) :
    linTupleMap L (Pi.single i (1 : 𝔽)) = L i := by
  classical
  simp [linTupleMap]

/-- `MvPolynomial.aeval (fun i => linForm (L i))` equals `linAlgHom (linTupleMap L)`. -/
theorem aeval_linForm_eq_linAlgHom {n k : Nat} (L : Fin k → (Fin n → 𝔽)) :
    MvPolynomial.aeval (fun i => linForm (L i)) = linAlgHom (linTupleMap L) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linAlgHom]

/-- The range of `linTupleMap L` is `Submodule.span 𝔽 (Set.range L)`. -/
theorem range_linTupleMap {n k : Nat} (L : Fin k → (Fin n → 𝔽)) :
    LinearMap.range (linTupleMap L) = Submodule.span 𝔽 (Set.range L) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : 𝔽) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_smul, linTupleMap_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i (1 : 𝔽), linTupleMap_single L i⟩

/-- If `h = aeval (linForm ∘ L) P` and `h` depends on exactly `k` linear forms, then `L` is
linearly independent over `𝔽`. -/
theorem dependsOnExactly_linearIndependent {n k : Nat} {h : MvPolynomial (Fin n) 𝔽}
    (hex : DependsOnExactly k h) {L : Fin k → (Fin n → 𝔽)} {P : MvPolynomial (Fin k) 𝔽}
    (hrep : h = MvPolynomial.aeval (fun i => linForm (L i)) P) :
    LinearIndependent 𝔽 L := by
  by_contra hdep
  let U : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 (Set.range L)
  have hlt : Module.finrank 𝔽 U < k := by
    have hle : Module.finrank 𝔽 U ≤ k := by
      have h1 : Module.finrank 𝔽 (LinearMap.range (linTupleMap L)) ≤ Module.finrank 𝔽 (Fin k → 𝔽) :=
        LinearMap.finrank_range_le (linTupleMap L)
      rwa [range_linTupleMap, Module.finrank_fin_fun] at h1
    have hne : Module.finrank 𝔽 U ≠ k := by
      intro heq_rk
      apply hdep
      have hinj : Function.Injective (linTupleMap L) := by
        rw [← LinearMap.ker_eq_bot]
        have hrn := LinearMap.finrank_range_add_finrank_ker (linTupleMap L)
        rw [range_linTupleMap, heq_rk, Module.finrank_fin_fun] at hrn
        have hker0 : Module.finrank 𝔽 (LinearMap.ker (linTupleMap L)) = 0 := by omega
        exact Submodule.finrank_eq_zero.mp hker0
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hzero : linTupleMap L g = 0 := by
        have hgv : g = ∑ i : Fin k, g i • Pi.single i (1 : 𝔽) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hgv, map_sum]
        simpa [map_smul, linTupleMap_single] using hg
      have hg0 : g = 0 := hinj (hzero.trans (map_zero _).symm)
      intro i; exact congrFun hg0 i
    omega
  let r := Module.finrank 𝔽 U
  let b := Module.finBasis 𝔽 U
  let M : Fin r → (Fin n → 𝔽) := fun j => (b j : Fin n → 𝔽)
  let φ : (Fin k → 𝔽) →ₗ[𝔽] (Fin r → 𝔽) :=
    b.equivFun.toLinearMap.comp
      ((linTupleMap L).codRestrict U
        (fun v => by show linTupleMap L v ∈ Submodule.span 𝔽 (Set.range L)
                     rw [← range_linTupleMap]; exact ⟨v, rfl⟩))
  have hcomp : (linTupleMap M).comp φ = linTupleMap L := by
    apply LinearMap.ext
    intro v
    have h1 : (linTupleMap M) (φ v) = (b.equivFun.symm (φ v) : Fin n → 𝔽) := by
      have hfv : φ v = ∑ j : Fin r, (φ v j) • Pi.single j (1 : 𝔽) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hfv, map_sum]
      simp only [map_smul, linTupleMap_single, M]
      have hb : b.equivFun.symm (φ v) = ∑ j : Fin r, (φ v j) • b j := b.equivFun_symm_apply (φ v)
      rw [hb, Submodule.coe_sum]
      exact Finset.sum_congr rfl (fun j _ => rfl)
    rw [LinearMap.comp_apply, h1]
    simp [φ]
  have hdep_r : DependsOnLinForms h r := by
    refine ⟨M, linAlgHom φ P, ?_⟩
    rw [aeval_linForm_eq_linAlgHom, ← AlgHom.comp_apply, ← linAlgHom_comp, hcomp,
      ← aeval_linForm_eq_linAlgHom, hrep]
  exact hex.2 r hlt hdep_r

/-- **Shpilka (2007/2009) Lemma 23 (`shpilka09_lem23_unique_span`):**
Over **every** field `𝔽` (no field-size restriction!), if a polynomial `h` depends on **exactly**
`k` linear forms and admits two representations
`aeval (linForm ∘ L') P = h = aeval (linForm ∘ L) Q`, then:
1. `Submodule.span 𝔽 (Set.range L') = Submodule.span 𝔽 (Set.range L)`, and
2. there exists an invertible linear map `T : (Fin k → 𝔽) ≃ₗ[𝔽] (Fin k → 𝔽)` carrying
   `linTupleMap L` to `linTupleMap L'` such that `Q = linAlgEquiv T P`. -/
theorem shpilka09_lem23_unique_span {n k : Nat} {h : MvPolynomial (Fin n) 𝔽}
    (hex : DependsOnExactly k h)
    {L L' : Fin k → (Fin n → 𝔽)} {P Q : MvPolynomial (Fin k) 𝔽}
    (hP : h = MvPolynomial.aeval (fun i => linForm (L' i)) P)
    (hQ : h = MvPolynomial.aeval (fun i => linForm (L i)) Q) :
    Submodule.span 𝔽 (Set.range L') = Submodule.span 𝔽 (Set.range L) ∧
    ∃ T : (Fin k → 𝔽) ≃ₗ[𝔽] (Fin k → 𝔽),
      (linTupleMap L).comp T.toLinearMap = linTupleMap L' ∧
      Q = linAlgEquiv T P := by
  classical
  have hliL : LinearIndependent 𝔽 L := dependsOnExactly_linearIndependent hex hQ
  have hliL' : LinearIndependent 𝔽 L' := dependsOnExactly_linearIndependent hex hP
  have hinjL : Function.Injective (linTupleMap L) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_sum : v = ∑ i : Fin k, v i • Pi.single i (1 : 𝔽) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h0 : ∑ i : Fin k, v i • L i = 0 := by
      have h1 : linTupleMap L v = 0 := hv
      rw [hv_sum, map_sum] at h1
      simpa [map_smul, linTupleMap_single] using h1
    have hcoeff := Fintype.linearIndependent_iff.mp hliL v h0
    funext i; exact hcoeff i
  have hsub : ∀ i₀ : Fin k, L' i₀ ∈ Submodule.span 𝔽 (Set.range L) := by
    intro i₀
    by_contra hnot
    -- Extend `L` by `L' i₀`: since `L' i₀ ∉ span(L)`, `linTupleMap (Fin.snoc L (L' i₀))` is injective.
    let fExt : (Fin (k + 1) → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) := linTupleMap (Fin.snoc L (L' i₀))
    have hfExt_inj : Function.Injective fExt := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hv_sum : v = ∑ i : Fin (k + 1), v i • Pi.single i (1 : 𝔽) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : ∑ i : Fin k, v (Fin.castSucc i) • L i + v (Fin.last k) • L' i₀ = 0 := by
        have h1 : fExt v = 0 := hv
        rw [hv_sum, map_sum, Fin.sum_univ_castSucc] at h1
        simpa [fExt, map_smul, linTupleMap_single] using h1
      have hlast0 : v (Fin.last k) = 0 := by
        by_contra hne
        have hmem : L' i₀ ∈ Submodule.span 𝔽 (Set.range L) := by
          have heq_l : L' i₀ = (-(v (Fin.last k))⁻¹) • ∑ i : Fin k, v (Fin.castSucc i) • L i := by
            have h2 : v (Fin.last k) • L' i₀ = -∑ i : Fin k, v (Fin.castSucc i) • L i :=
              eq_neg_of_add_eq_zero_right h0
            rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ hne, one_smul]
          rw [heq_l]
          exact Submodule.smul_mem _ _
            (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
        exact hnot hmem
      rw [hlast0, zero_smul, add_zero] at h0
      have hcoeff := Fintype.linearIndependent_iff.mp hliL (fun i => v (Fin.castSucc i)) h0
      funext j
      refine Fin.lastCases hlast0 (fun i => hcoeff i) j
    obtain ⟨g, hg⟩ := fExt.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hfExt_inj)
    let dropLast : (Fin (k + 1) → 𝔽) →ₗ[𝔽] (Fin k → 𝔽) :=
      { toFun := fun v i => v (Fin.castSucc i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ρ : (Fin n → 𝔽) →ₗ[𝔽] (Fin k → 𝔽) := dropLast.comp g
    have hρ_L_pt : ∀ i : Fin k, ρ (L i) = Pi.single i (1 : 𝔽) := by
      intro i
      have h1 : g (fExt (Pi.single (Fin.castSucc i) (1 : 𝔽))) = Pi.single (Fin.castSucc i) (1 : 𝔽) :=
        LinearMap.congr_fun hg _
      have hf1 : fExt (Pi.single (Fin.castSucc i) (1 : 𝔽)) = L i := by
        simp [fExt]
      rw [hf1] at h1
      funext j
      change g (L i) (Fin.castSucc j) = (Pi.single i (1 : 𝔽) : Fin k → 𝔽) j
      rw [h1]
      by_cases hji : j = i
      · subst hji; simp
      · have hcs : Fin.castSucc j ≠ Fin.castSucc i := fun hc => hji (Fin.castSucc_inj.mp hc)
        simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hcs]
    have hρ_L : ρ.comp (linTupleMap L) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      have hv_sum : v = ∑ i : Fin k, v i • Pi.single i (1 : 𝔽) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [LinearMap.comp_apply, hv_sum, map_sum, map_sum]
      simp only [map_smul, linTupleMap_single, hρ_L_pt]
      exact hv_sum.symm
    have hρ_L'0 : ρ (L' i₀) = 0 := by
      have h1 : g (fExt (Pi.single (Fin.last k) (1 : 𝔽))) = Pi.single (Fin.last k) (1 : 𝔽) :=
        LinearMap.congr_fun hg _
      have hf1 : fExt (Pi.single (Fin.last k) (1 : 𝔽)) = L' i₀ := by
        simp [fExt]
      rw [hf1] at h1
      funext j
      change g (L' i₀) (Fin.castSucc j) = 0
      rw [h1]
      exact Pi.single_eq_of_ne (Fin.castSucc_ne_last j) 1
    have hPQ : linAlgHom (linTupleMap L) Q = linAlgHom (linTupleMap L') P := by
      rw [← aeval_linForm_eq_linAlgHom, ← aeval_linForm_eq_linAlgHom, ← hQ, ← hP]
    have hQ_eq : Q = linAlgHom (ρ.comp (linTupleMap L')) P := by
      have h1 := congrArg (linAlgHom ρ) hPQ
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← linAlgHom_comp, ← linAlgHom_comp,
        hρ_L, linAlgHom_id, AlgHom.id_apply] at h1
      exact h1
    -- Since `(ρ ∘ linTupleMap L') (e_{i₀}) = 0`, `h = linAlgHom ((linTupleMap L) ∘ ρ ∘ linTupleMap L') P`
    -- uses at most `k - 1` linear forms!
    cases k with
    | zero => exact Fin.elim0 i₀
    | succ k' =>
      let M : Fin k' → (Fin n → 𝔽) :=
        fun j => linTupleMap L (ρ (L' (i₀.succAbove j)))
      let kill : (Fin (k' + 1) → 𝔽) →ₗ[𝔽] (Fin k' → 𝔽) :=
        { toFun := fun v j => v (i₀.succAbove j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hcomp_kill : (linTupleMap M).comp kill =
          (linTupleMap L).comp (ρ.comp (linTupleMap L')) := by
        apply LinearMap.ext
        intro v
        have hv_sum : v = ∑ i : Fin (k' + 1), v i • Pi.single i (1 : 𝔽) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        have hkv_sum : kill v = ∑ j : Fin k', v (i₀.succAbove j) • Pi.single j (1 : 𝔽) := by
          funext j; simp [kill, Finset.sum_apply, Pi.single_apply]
        simp only [LinearMap.comp_apply]
        calc linTupleMap M (kill v)
            = ∑ j : Fin k', v (i₀.succAbove j) • M j := by
              rw [hkv_sum, map_sum]
              exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, linTupleMap_single])
          _ = v i₀ • linTupleMap L (ρ (L' i₀)) +
                ∑ j : Fin k', v (i₀.succAbove j) • linTupleMap L (ρ (L' (i₀.succAbove j))) := by
              simp [M, hρ_L'0]
          _ = ∑ i : Fin (k' + 1), v i • linTupleMap L (ρ (L' i)) :=
              (Fin.sum_univ_succAbove (fun i => v i • linTupleMap L (ρ (L' i))) i₀).symm
          _ = linTupleMap L (ρ (linTupleMap L' v)) := by
              conv_rhs => rw [hv_sum]
              rw [map_sum, map_sum, map_sum]
              exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, map_smul, map_smul, linTupleMap_single])
      have hdep_k' : DependsOnLinForms h k' := by
        refine ⟨M, linAlgHom kill P, ?_⟩
        rw [aeval_linForm_eq_linAlgHom, ← AlgHom.comp_apply, ← linAlgHom_comp, hcomp_kill,
          linAlgHom_comp, AlgHom.comp_apply, ← hQ_eq, ← aeval_linForm_eq_linAlgHom, ← hQ]
      exact hex.2 k' (Nat.lt_succ_self k') hdep_k'
  have hspan_eq : Submodule.span 𝔽 (Set.range L') = Submodule.span 𝔽 (Set.range L) := by
    have hle : Submodule.span 𝔽 (Set.range L') ≤ Submodule.span 𝔽 (Set.range L) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hsub i
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hr1 : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range L')) = k := by
      rw [finrank_span_eq_card hliL', Fintype.card_fin]
    have hr2 : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range L)) = k := by
      rw [finrank_span_eq_card hliL, Fintype.card_fin]
    rw [hr1, hr2]
  refine ⟨hspan_eq, ?_⟩
  let U : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 (Set.range L)
  have hcod_inj : Function.Injective ((linTupleMap L).codRestrict U
      (fun v => by show linTupleMap L v ∈ Submodule.span 𝔽 (Set.range L)
                   rw [← range_linTupleMap]; exact ⟨v, rfl⟩)) :=
    fun _ _ h => hinjL (congrArg Subtype.val h)
  let eU : (Fin k → 𝔽) ≃ₗ[𝔽] U :=
    LinearEquiv.ofBijective
      ((linTupleMap L).codRestrict U
        (fun v => by show linTupleMap L v ∈ Submodule.span 𝔽 (Set.range L)
                     rw [← range_linTupleMap]; exact ⟨v, rfl⟩))
      ⟨hcod_inj, fun ⟨u, hu⟩ => by
        have hu' : u ∈ LinearMap.range (linTupleMap L) := by
          rw [range_linTupleMap]; exact hu
        obtain ⟨v, rfl⟩ := hu'
        exact ⟨v, rfl⟩⟩
  have hinjL' : Function.Injective (linTupleMap L') := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_sum : v = ∑ i : Fin k, v i • Pi.single i (1 : 𝔽) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h0 : ∑ i : Fin k, v i • L' i = 0 := by
      have h1 : linTupleMap L' v = 0 := hv
      rw [hv_sum, map_sum] at h1
      simpa [map_smul, linTupleMap_single] using h1
    have hcoeff := Fintype.linearIndependent_iff.mp hliL' v h0
    funext i; exact hcoeff i
  have hcod_inj' : Function.Injective ((linTupleMap L').codRestrict U
      (fun v => by
        show (linTupleMap L') v ∈ Submodule.span 𝔽 (Set.range L)
        rw [← hspan_eq, ← range_linTupleMap]
        exact ⟨v, rfl⟩)) :=
    fun _ _ h => hinjL' (congrArg Subtype.val h)
  let eU' : (Fin k → 𝔽) ≃ₗ[𝔽] U :=
    LinearEquiv.ofBijective
      ((linTupleMap L').codRestrict U
        (fun v => by
          show (linTupleMap L') v ∈ Submodule.span 𝔽 (Set.range L)
          rw [← hspan_eq, ← range_linTupleMap]
          exact ⟨v, rfl⟩))
      ⟨hcod_inj', fun ⟨u, hu⟩ => by
        have hu' : u ∈ LinearMap.range (linTupleMap L') := by
          rw [range_linTupleMap, hspan_eq]
          exact hu
        obtain ⟨v, rfl⟩ := hu'
        exact ⟨v, rfl⟩⟩
  let T : (Fin k → 𝔽) ≃ₗ[𝔽] (Fin k → 𝔽) := eU'.trans eU.symm
  have hT_comp : (linTupleMap L).comp T.toLinearMap = linTupleMap L' := by
    apply LinearMap.ext
    intro v
    change (eU (eU.symm (eU' v)) : Fin n → 𝔽) = linTupleMap L' v
    rw [eU.apply_symm_apply]
    rfl
  refine ⟨T, hT_comp, ?_⟩
  apply linAlgHom_injective hinjL
  have hTeq : linAlgEquiv T P = linAlgHom T.toLinearMap P := rfl
  rw [hTeq, ← AlgHom.comp_apply, ← linAlgHom_comp, hT_comp, ← aeval_linForm_eq_linAlgHom,
    ← aeval_linForm_eq_linAlgHom, ← hQ, ← hP]

/-- Projection dropping the final coordinate `(Fin (s + 1) → 𝔽) →ₗ[𝔽] (Fin s → 𝔽)`. -/
def dropLastMap (s : Nat) : (Fin (s + 1) → 𝔽) →ₗ[𝔽] (Fin s → 𝔽) where
  toFun v i := v (Fin.castSucc i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection keeping the first `s` coordinates of `Fin (s + r) → 𝔽`. -/
def projInitMap (s r : Nat) : (Fin (s + r) → 𝔽) →ₗ[𝔽] (Fin s → 𝔽) where
  toFun v i := v (Fin.castAdd r i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension projection keeping the first `s` coordinates and the `(s + i)`-th coordinate. -/
def extProjMap (s r : Nat) (i : Fin r) : (Fin (s + r) → 𝔽) →ₗ[𝔽] (Fin (s + 1) → 𝔽) where
  toFun v := Fin.snoc (fun a : Fin s => v (Fin.castAdd r a)) (v (Fin.natAdd s i))
  map_add' _ _ := by
    funext j; refine Fin.lastCases ?_ (fun a => ?_) j <;> simp
  map_smul' _ _ := by
    funext j; refine Fin.lastCases ?_ (fun a => ?_) j <;> simp

/-- Composing `extProjMap s r i` with `dropLastMap s` recovers `projInitMap s r`. -/
@[simp] theorem dropLastMap_comp_extProjMap (s r : Nat) (i : Fin r) :
    (dropLastMap (𝔽 := 𝔽) s).comp (extProjMap (𝔽 := 𝔽) s r i) = projInitMap s r := by
  apply LinearMap.ext; intro v; funext a; simp [dropLastMap, extProjMap, projInitMap]

/-- Composing `linTupleMap L` on the left with a linear map `ψ` equals `linTupleMap (ψ ∘ L)`. -/
private theorem linTupleMap_comp_left {n m k : Nat} (ψ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (L : Fin k → (Fin n → 𝔽)) :
    ψ.comp (linTupleMap L) = linTupleMap (fun j => ψ (L j)) := by
  apply LinearMap.ext; intro v
  have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : 𝔽) := by
    funext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [LinearMap.comp_apply, hv, map_sum, map_sum]
  conv_rhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp)

/-- `DependsOnLinForms` is preserved under any linear substitution `linAlgHom ψ`. -/
theorem dependsOnLinForms_linAlgHom {n m k : Nat} {h : MvPolynomial (Fin n) 𝔽}
    (ψ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) (hd : DependsOnLinForms h k) :
    DependsOnLinForms (linAlgHom ψ h) k := by
  rcases hd with ⟨L, P, hP⟩
  refine ⟨fun j => ψ (L j), P, ?_⟩
  rw [aeval_linForm_eq_linAlgHom, ← linTupleMap_comp_left, linAlgHom_comp, AlgHom.comp_apply,
    ← aeval_linForm_eq_linAlgHom, ← hP]

/-- **Shpilka (2007/2009) Lemma 24 (`shpilka09_lem24_low_rank_lift_exact`):**
Let `h : MvPolynomial (Fin n) 𝔽` depend on `k` linear forms, and let `φ₁ : (Fin n → 𝔽) →ₗ (Fin (s + 1) → 𝔽)`
extend `φ := dropLastMap s ∘ φ₁` (representing a codimension-1 subspace extension `V_i = span(V, v_i)`).
If `h|_V := linAlgHom φ h` still depends on **exactly** `k` linear forms with base representation
`h|_V = aeval (linForm ∘ M₀) P`, then:
1. `h₁ := linAlgHom φ₁ h` also depends on **exactly** `k` linear forms;
2. there exists a **unique** lifted tuple `L₁ : Fin k → (Fin (s + 1) → 𝔽)` satisfying
   `h₁ = aeval (linForm ∘ L₁) P` and `∀ j, dropLastMap s (L₁ j) = M₀ j`. -/
theorem shpilka09_lem24_low_rank_lift_exact {n s k : Nat} {h : MvPolynomial (Fin n) 𝔽}
    (hdep : DependsOnLinForms h k)
    (φ₁ : (Fin n → 𝔽) →ₗ[𝔽] (Fin (s + 1) → 𝔽))
    (hexV : DependsOnExactly k (linAlgHom ((dropLastMap s).comp φ₁) h))
    {M₀ : Fin k → (Fin s → 𝔽)} {P : MvPolynomial (Fin k) 𝔽}
    (hbase : linAlgHom ((dropLastMap s).comp φ₁) h = MvPolynomial.aeval (fun j => linForm (M₀ j)) P) :
    DependsOnExactly k (linAlgHom φ₁ h) ∧
    ∃! L₁ : Fin k → (Fin (s + 1) → 𝔽),
      linAlgHom φ₁ h = MvPolynomial.aeval (fun j => linForm (L₁ j)) P ∧
      ∀ j : Fin k, dropLastMap s (L₁ j) = M₀ j := by
  have hdep1 : DependsOnLinForms (linAlgHom φ₁ h) k := dependsOnLinForms_linAlgHom φ₁ hdep
  have hex1 : DependsOnExactly k (linAlgHom φ₁ h) := by
    refine ⟨hdep1, fun k' hk' hd' => ?_⟩
    have hdV := dependsOnLinForms_linAlgHom (dropLastMap s) hd'
    rw [← AlgHom.comp_apply, ← linAlgHom_comp] at hdV
    exact hexV.2 k' hk' hdV
  refine ⟨hex1, ?_⟩
  rcases hdep1 with ⟨M₁, P₁, hM₁⟩
  have hM₁_V : linAlgHom ((dropLastMap s).comp φ₁) h =
      MvPolynomial.aeval (fun j => linForm (dropLastMap s (M₁ j))) P₁ := by
    rw [linAlgHom_comp, AlgHom.comp_apply, hM₁, aeval_linForm_eq_linAlgHom,
      aeval_linForm_eq_linAlgHom, ← AlgHom.comp_apply, ← linAlgHom_comp,
      linTupleMap_comp_left]
  obtain ⟨_, T, hT_comp, hP₁_eq⟩ := shpilka09_lem23_unique_span hexV hbase hM₁_V
  let L₁ : Fin k → (Fin (s + 1) → 𝔽) := fun j => linTupleMap M₁ (T (Pi.single j 1))
  have hL₁_map : linTupleMap L₁ = (linTupleMap M₁).comp T.toLinearMap := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : 𝔽) := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    conv_rhs => rw [LinearMap.comp_apply, hv, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun j _ => by simp [L₁])
  have hL₁_eval : linAlgHom φ₁ h = MvPolynomial.aeval (fun j => linForm (L₁ j)) P := by
    have hTeq : linAlgEquiv T P = linAlgHom T.toLinearMap P := rfl
    rw [hM₁, hP₁_eq, hTeq, aeval_linForm_eq_linAlgHom, aeval_linForm_eq_linAlgHom,
      hL₁_map, linAlgHom_comp, AlgHom.comp_apply]
  have hL₁_drop : ∀ j : Fin k, dropLastMap s (L₁ j) = M₀ j := by
    intro j
    calc dropLastMap s (L₁ j)
        = ((dropLastMap s).comp (linTupleMap M₁)) (T (Pi.single j 1)) := rfl
      _ = ((linTupleMap (fun a => dropLastMap s (M₁ a))).comp T.toLinearMap) (Pi.single j 1) := by
          rw [linTupleMap_comp_left]; rfl
      _ = linTupleMap M₀ (Pi.single j 1) := by rw [hT_comp]
      _ = M₀ j := linTupleMap_single M₀ j
  refine ⟨L₁, ⟨hL₁_eval, hL₁_drop⟩, ?_⟩
  rintro L₁' ⟨hL₁'_eval, hL₁'_drop⟩
  obtain ⟨_, S, hS_comp, _⟩ := shpilka09_lem23_unique_span hex1 hL₁'_eval hL₁_eval
  have hliM₀ : LinearIndependent 𝔽 M₀ := dependsOnExactly_linearIndependent hexV hbase
  have hinjM₀ : Function.Injective (linTupleMap M₀) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_sum : v = ∑ j : Fin k, v j • Pi.single j (1 : 𝔽) := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    have h0 : ∑ j : Fin k, v j • M₀ j = 0 := by
      have h1 : linTupleMap M₀ v = 0 := hv
      rw [hv_sum, map_sum] at h1
      simpa [map_smul, linTupleMap_single] using h1
    funext j; exact Fintype.linearIndependent_iff.mp hliM₀ v h0 j
  have hdrop_L₁ : (dropLastMap s).comp (linTupleMap L₁) = linTupleMap M₀ := by
    rw [linTupleMap_comp_left]; congr 1; funext j; exact hL₁_drop j
  have hdrop_L₁' : (dropLastMap s).comp (linTupleMap L₁') = linTupleMap M₀ := by
    rw [linTupleMap_comp_left]; congr 1; funext j; exact hL₁'_drop j
  have hS_id : ∀ v : Fin k → 𝔽, S v = v := by
    intro v
    apply hinjM₀
    have h1 : ((dropLastMap s).comp ((linTupleMap L₁).comp S.toLinearMap)) v =
        ((dropLastMap s).comp (linTupleMap L₁')) v := by rw [hS_comp]
    rw [← LinearMap.comp_assoc, hdrop_L₁, hdrop_L₁'] at h1
    exact h1
  funext j
  have h1 : linTupleMap L₁' (Pi.single j 1) = linTupleMap L₁ (S (Pi.single j 1)) := by
    rw [← hS_comp]; rfl
  rw [linTupleMap_single, hS_id, linTupleMap_single] at h1
  exact h1

/-- **Shpilka (2007/2009) Algorithm 3 Gluing (`shpilka09_alg3_basis_gluing_unique`):**
If `h : MvPolynomial (Fin (s + r)) 𝔽` depends on `k` linear forms and its restriction to the first
`s` coordinates (`projInitMap s r`) still depends on **exactly** `k` linear forms with base
representation `aeval (linForm ∘ M₀) P`, and for each `i : Fin r` we have the glued `(s + 1)`-variable
lift `L_ext i` on `extProjMap s r i`, then assembling the coordinatewise glued forms
`L_full j` uniquely reconstructs `h = aeval (linForm ∘ L_full) P` with `projInitMap s r ∘ L_full = M₀`. -/
theorem shpilka09_alg3_basis_gluing_unique {s r k : Nat} {h : MvPolynomial (Fin (s + r)) 𝔽}
    (hdep : DependsOnLinForms h k)
    (hexV : DependsOnExactly k (linAlgHom (projInitMap s r) h))
    {M₀ : Fin k → (Fin s → 𝔽)} {P : MvPolynomial (Fin k) 𝔽}
    (hbase : linAlgHom (projInitMap s r) h = MvPolynomial.aeval (fun j => linForm (M₀ j)) P)
    (L_ext : Fin r → Fin k → (Fin (s + 1) → 𝔽))
    (hext_eval : ∀ i : Fin r,
      linAlgHom (extProjMap s r i) h = MvPolynomial.aeval (fun j => linForm (L_ext i j)) P)
    (hext_drop : ∀ i : Fin r, ∀ j : Fin k, dropLastMap s (L_ext i j) = M₀ j) :
    let L_full : Fin k → (Fin (s + r) → 𝔽) := fun j =>
      Fin.addCases (M₀ j) (fun i => L_ext i j (Fin.last s))
    h = MvPolynomial.aeval (fun j => linForm (L_full j)) P ∧
    (∀ j : Fin k, projInitMap s r (L_full j) = M₀ j) ∧
    (∀ L' : Fin k → (Fin (s + r) → 𝔽),
      h = MvPolynomial.aeval (fun j => linForm (L' j)) P →
      (∀ j : Fin k, projInitMap s r (L' j) = M₀ j) →
      L' = L_full) := by
  intro L_full
  rcases hdep with ⟨L_true, Q_true, hQ_true⟩
  have hQ_V : linAlgHom (projInitMap s r) h =
      MvPolynomial.aeval (fun j => linForm (projInitMap s r (L_true j))) Q_true := by
    rw [hQ_true, aeval_linForm_eq_linAlgHom, aeval_linForm_eq_linAlgHom,
      ← AlgHom.comp_apply, ← linAlgHom_comp, linTupleMap_comp_left]
  obtain ⟨_, T, hT_comp, hQ_eq⟩ := shpilka09_lem23_unique_span hexV hbase hQ_V
  let L_canon : Fin k → (Fin (s + r) → 𝔽) := fun j => linTupleMap L_true (T (Pi.single j 1))
  have hL_canon_map : linTupleMap L_canon = (linTupleMap L_true).comp T.toLinearMap := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : 𝔽) := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    conv_rhs => rw [LinearMap.comp_apply, hv, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun j _ => by simp [L_canon])
  have hL_canon_eval : h = MvPolynomial.aeval (fun j => linForm (L_canon j)) P := by
    have hTeq : linAlgEquiv T P = linAlgHom T.toLinearMap P := rfl
    rw [hQ_true, hQ_eq, hTeq, aeval_linForm_eq_linAlgHom, aeval_linForm_eq_linAlgHom,
      hL_canon_map, linAlgHom_comp, AlgHom.comp_apply]
  have hL_canon_init : ∀ j : Fin k, projInitMap s r (L_canon j) = M₀ j := by
    intro j
    calc projInitMap s r (L_canon j)
        = ((projInitMap s r).comp (linTupleMap L_true)) (T (Pi.single j 1)) := rfl
      _ = ((linTupleMap (fun a => projInitMap s r (L_true a))).comp T.toLinearMap) (Pi.single j 1) := by
          rw [linTupleMap_comp_left]; rfl
      _ = linTupleMap M₀ (Pi.single j 1) := by rw [hT_comp]
      _ = M₀ j := linTupleMap_single M₀ j
  have huniq : ∀ L' : Fin k → (Fin (s + r) → 𝔽),
      h = MvPolynomial.aeval (fun j => linForm (L' j)) P →
      (∀ j : Fin k, projInitMap s r (L' j) = M₀ j) →
      L' = L_full := by
    intro L' hL'_eval hL'_init
    have hext_eq : ∀ i : Fin r, (fun j => extProjMap s r i (L' j)) = L_ext i := by
      intro i
      have hhexV : DependsOnExactly k (linAlgHom ((dropLastMap s).comp (extProjMap s r i)) h) := by
        rwa [dropLastMap_comp_extProjMap]
      have hhbase : linAlgHom ((dropLastMap s).comp (extProjMap s r i)) h =
          MvPolynomial.aeval (fun j => linForm (M₀ j)) P := by
        rwa [dropLastMap_comp_extProjMap]
      obtain ⟨_, ⟨L₁, _, hL₁_uniq⟩⟩ := shpilka09_lem24_low_rank_lift_exact
        ⟨L', P, hL'_eval⟩ (extProjMap s r i) hhexV hhbase
      have h1 : (fun j => extProjMap s r i (L' j)) = L₁ := by
        apply hL₁_uniq
        refine ⟨?_, fun j => ?_⟩
        · rw [hL'_eval, aeval_linForm_eq_linAlgHom, aeval_linForm_eq_linAlgHom,
            ← AlgHom.comp_apply, ← linAlgHom_comp, linTupleMap_comp_left]
        · have := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) (L' j)
          exact this.trans (hL'_init j)
      have h2 : L_ext i = L₁ := hL₁_uniq (L_ext i) ⟨hext_eval i, hext_drop i⟩
      exact h1.trans h2.symm
    funext j x
    refine Fin.addCases (fun a => ?_) (fun i => ?_) x
    · have h1 := congrFun (hL'_init j) a
      simpa [projInitMap, L_full] using h1
    · have h1 := congrFun (congrFun (hext_eq i) j) (Fin.last s)
      simpa [extProjMap, L_full] using h1
  have hcanon_eq : L_canon = L_full := huniq L_canon hL_canon_eval hL_canon_init
  refine ⟨hcanon_eq ▸ hL_canon_eval, hcanon_eq ▸ hL_canon_init, huniq⟩

end HighRankUniquenessAndExactLinForms

/-! ## Section 3: Multi-Projection Gluing via 2-Query Linear LDCs (`Theorem 29`, `Algorithm 5`) -/

section MultiProjectionLDCGluing

variable {𝔽 : Type*} [Field 𝔽]

/-- Drop coordinate `0` (`x₀ = 0` restriction) on `Fin (s + 1) → 𝔽`. -/
def dropZeroCoord {s : Nat} (v : Fin (s + 1) → 𝔽) : Fin s → 𝔽 :=
  fun j => v j.succ

/-- Two vectors `u, w : Fin s → 𝔽` are **projectively equivalent** (`w = c • u` for some `c ≠ 0`). -/
def ProjEqVec {s : Nat} (u w : Fin s → 𝔽) : Prop :=
  ∃ c : 𝔽, c ≠ 0 ∧ w = c • u

/-- Two vectors `u, w : Fin s → 𝔽` are **projectively equivalent modulo `e_j`** (i.e., after deleting
coordinate `j`, `w = c • u` for some `c ≠ 0`). -/
def ProjEqModCoord {s : Nat} (u w : Fin s → 𝔽) (j : Fin s) : Prop :=
  ∃ c : 𝔽, c ≠ 0 ∧ ∃ α : 𝔽, w - c • u = α • Pi.single j (1 : 𝔽)

/-- `u : Fin s → 𝔽` survives setting coordinate `j` to zero (it is not a scalar multiple of `e_j`). -/
def NotMultipleOfBasis {s : Nat} (u : Fin s → 𝔽) (j : Fin s) : Prop :=
  ∃ r : Fin s, r ≠ j ∧ u r ≠ 0

/-- An index `a : Fin m` is **isolated at coordinate `j : Fin s`** in the family `u : Fin m → (Fin s → 𝔽)`
(*Shpilka Algorithm 5, Step 1*) if `u a` is not a multiple of `e_j` and every `b : Fin m` projectively
equivalent to `u a` modulo `e_j` is already projectively equivalent to `u a`. -/
def IsIsolatedAt {s m : Nat} (u : Fin m → (Fin s → 𝔽)) (a : Fin m) (j : Fin s) : Prop :=
  NotMultipleOfBasis (u a) j ∧ ∀ b : Fin m, ProjEqModCoord (u a) (u b) j → ProjEqVec (u a) (u b)

private theorem projEqVec_refl {s : Nat} (u : Fin s → 𝔽) : ProjEqVec u u :=
  ⟨1, one_ne_zero, (one_smul 𝔽 u).symm⟩

private theorem projEqVec_symm {s : Nat} {u w : Fin s → 𝔽} (h : ProjEqVec u w) : ProjEqVec w u := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [inv_smul_smul₀ hc]⟩

private theorem projEqVec_trans {s : Nat} {u v w : Fin s → 𝔽}
    (h1 : ProjEqVec u v) (h2 : ProjEqVec v w) : ProjEqVec u w := by
  rcases h1 with ⟨c1, hc1, rfl⟩
  rcases h2 with ⟨c2, hc2, rfl⟩
  exact ⟨c2 * c1, mul_ne_zero hc2 hc1, by rw [mul_smul]⟩

private theorem projEqVec_imp_mod {s : Nat} {u w : Fin s → 𝔽} (j : Fin s)
    (h : ProjEqVec u w) : ProjEqModCoord u w j := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c, hc, 0, by simp⟩

private theorem projEqModCoord_symm {s : Nat} {u w : Fin s → 𝔽} {j : Fin s}
    (h : ProjEqModCoord u w j) : ProjEqModCoord w u j := by
  rcases h with ⟨c, hc, α, hsub⟩
  refine ⟨c⁻¹, inv_ne_zero hc, -(c⁻¹ * α), ?_⟩
  have h1 : u - c⁻¹ • w = -(c⁻¹ • (w - c • u)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_sub]
  rw [h1, hsub, smul_smul, neg_smul]

private theorem projEqModCoord_trans {s : Nat} {u v w : Fin s → 𝔽} {j : Fin s}
    (h1 : ProjEqModCoord u v j) (h2 : ProjEqModCoord v w j) : ProjEqModCoord u w j := by
  rcases h1 with ⟨c1, hc1, α1, hsub1⟩
  rcases h2 with ⟨c2, hc2, α2, hsub2⟩
  refine ⟨c2 * c1, mul_ne_zero hc2 hc1, α2 + c2 * α1, ?_⟩
  have h3 : w - (c2 * c1) • u = (w - c2 • v) + c2 • (v - c1 • u) := by
    rw [smul_sub, mul_smul]; abel
  rw [h3, hsub2, hsub1, smul_smul, add_smul]

/-- From any finite set `C : Finset (Fin q)` of cardinality at least `2`, we can greedily extract a
vertex-disjoint matching `M` supported inside `C` with `3 * M.card ≥ C.card`. -/
private theorem exists_matching_on_finset {q : Nat} (C : Finset (Fin q)) :
    ∃ M : Finset (Fin q × Fin q),
      IsMatching M ∧
      (∀ e ∈ M, e.1 ∈ C ∧ e.2 ∈ C) ∧
      2 * M.card + 1 ≥ C.card := by
  classical
  induction hcard : C.card using Nat.strong_induction_on generalizing C with
  | _ k ih =>
    by_cases hk : k ≤ 1
    · refine ⟨∅, ⟨by simp, by simp⟩, by simp, by omega⟩
    · have hne1 : C.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne1
      have hne2 : (C.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
      obtain ⟨y, hy⟩ := hne2
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyC : y ∈ C := (Finset.mem_erase.mp hy).2
      let C' := (C.erase x).erase y
      have hC'_card : C'.card = k - 2 := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hcard]; omega
      obtain ⟨M', hM'match, hM'sub, hM'card⟩ := ih C'.card (by omega) C' rfl
      have hxy_notmem : (x, y) ∉ M' := by
        intro hmem
        have hx' := (hM'sub (x, y) hmem).1
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1 rfl
      refine ⟨insert (x, y) M', ?_, ?_, ?_⟩
      · constructor
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact hyx.symm
          · exact hM'match.1 e he'
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
            rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact False.elim (hne rfl)
          · have hsub2 := hM'sub e₂ he₂'
            have h1x : e₂.1 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hsub2.1).2).1
            have h1y : e₂.1 ≠ y := (Finset.mem_erase.mp hsub2.1).1
            have h2x : e₂.2 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hsub2.2).2).1
            have h2y : e₂.2 ≠ y := (Finset.mem_erase.mp hsub2.2).1
            exact ⟨h1x.symm, h2x.symm, h1y.symm, h2y.symm⟩
          · have hsub1 := hM'sub e₁ he₁'
            have h1x : e₁.1 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hsub1.1).2).1
            have h1y : e₁.1 ≠ y := (Finset.mem_erase.mp hsub1.1).1
            have h2x : e₁.2 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hsub1.2).2).1
            have h2y : e₁.2 ≠ y := (Finset.mem_erase.mp hsub1.2).1
            exact ⟨h1x, h1y, h2x, h2y⟩
          · exact hM'match.2 e₁ he₁' e₂ he₂' hne
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨hx, hyC⟩
        · have hsub := hM'sub e he'
          exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hsub.1).2).2,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hsub.2).2).2⟩
      · rw [Finset.card_insert_of_notMem hxy_notmem]
        omega

/-- **Shpilka (2007/2009) Theorem 29 — LDC Isolation Core (`shpilka09_thm29_ldc_isolated_form_exists`):**
Given `m > 0` nonzero linear forms `u : Fin m → (Fin s → 𝔽)` in `s > 6 * (Nat.log 2 m + 1)`
variables (in particular, Shpilka's `t = s + 1 > 60 * Nat.log 2 m + 61`), there exist an index
`a : Fin m` and a coordinate `j : Fin s` such that `a` is isolated at `j` (`IsIsolatedAt u a j`).
Proved directly by constructing a `LinearTwoLDC 𝔽 s q` of density `1/6` on projective
representatives and invoking `PNP.DS07LinearTwoQueryLDCCore.ds07_two_query_ldc_log_bound`. -/
theorem shpilka09_thm29_ldc_isolated_form_exists {s m : Nat} (hm : 0 < m)
    (u : Fin m → (Fin s → 𝔽)) (hne : ∀ a : Fin m, u a ≠ 0)
    (hs : 6 * (Nat.log 2 m + 1) < s) :
    ∃ (a : Fin m) (j : Fin s), IsIsolatedAt u a j := by
  classical
  -- Choose canonical projective representatives: minimal index in each projective class.
  let pclass : Fin m → Finset (Fin m) := fun a => Finset.univ.filter (fun b => ProjEqVec (u a) (u b))
  have hpclass_ne : ∀ a : Fin m, (pclass a).Nonempty := fun a =>
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, projEqVec_refl (u a)⟩⟩
  let rep : Fin m → Fin m := fun a => (pclass a).min' (hpclass_ne a)
  have hrep_eq : ∀ a : Fin m, ProjEqVec (u a) (u (rep a)) := fun a =>
    (Finset.mem_filter.mp (Finset.min'_mem (pclass a) (hpclass_ne a))).2
  have hrep_inv : ∀ a b : Fin m, ProjEqVec (u a) (u b) → rep a = rep b := by
    intro a b hab
    have hcl : pclass a = pclass b := by
      ext x; simp only [pclass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => projEqVec_trans (projEqVec_symm hab) h, fun h => projEqVec_trans hab h⟩
    simp [rep, hcl]
  let Reps : Finset (Fin m) := Finset.univ.image rep
  have hReps_pos : 0 < Reps.card :=
    Finset.card_pos.mpr ⟨rep ⟨0, hm⟩, Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  have hReps_le : Reps.card ≤ m := by
    calc Reps.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ Reps
      _ = m := Fintype.card_fin m
  have hReps_distinct : ∀ x ∈ Reps, ∀ y ∈ Reps, x ≠ y → ¬ ProjEqVec (u x) (u y) := by
    intro x hx y hy hxy hproj
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    have hab : ProjEqVec (u a) (u b) :=
      projEqVec_trans (hrep_eq a) (projEqVec_trans hproj (projEqVec_symm (hrep_eq b)))
    exact hxy (hrep_inv a b hab)
  by_cases hq1 : Reps.card = 1
  · obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hq1
    have ha₀_mem : a₀ ∈ Reps := by rw [ha₀]; exact Finset.mem_singleton_self a₀
    have hall : ∀ b : Fin m, ProjEqVec (u a₀) (u b) := by
      intro b
      have hrb : rep b ∈ Reps := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      rw [ha₀, Finset.mem_singleton] at hrb
      exact hrb ▸ projEqVec_symm (hrep_eq b)
    have hex_r : ∃ r : Fin s, u a₀ r ≠ 0 := by
      by_contra h0; push Not at h0
      exact hne a₀ (funext h0)
    obtain ⟨r, hr⟩ := hex_r
    have hs2 : 2 ≤ s := by omega
    let j : Fin s := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hrj : r ≠ j := by
      intro heq
      by_cases h0 : r.val = 0
      · have : r.val = 1 := by simpa [j, h0] using congrArg Fin.val heq
        omega
      · have : r.val = 0 := by simpa [j, h0] using congrArg Fin.val heq
        exact h0 this
    exact ⟨a₀, j, ⟨⟨r, hrj, hr⟩, fun b _ => hall b⟩⟩
  · -- Case `q = Reps.card ≥ 2`: contradiction via `LinearTwoLDC 𝔽 s q`.
    have hq2 : 2 ≤ Reps.card := by omega
    by_contra hno
    push Not at hno
    let q := Reps.card
    let e : Fin q ≃ { x : Fin m // x ∈ Reps } := (Fintype.equivFinOfCardEq (Fintype.card_coe Reps)).symm
    let w : Fin q → (Fin s → 𝔽) := fun i => u (e i).val
    have hw_distinct : ∀ i₁ i₂ : Fin q, i₁ ≠ i₂ → ¬ ProjEqVec (w i₁) (w i₂) := by
      intro i₁ i₂ hne_i
      exact hReps_distinct (e i₁).val (e i₁).property (e i₂).val (e i₂).property
        (fun h => hne_i (e.injective (Subtype.ext h)))
    -- Build for every coordinate `j : Fin s` a matching `M j` of size `6 * (M j).card ≥ q`.
    have hmatch_ex : ∀ j : Fin s, ∃ M : Finset (Fin q × Fin q),
        IsMatching M ∧
        (∀ p ∈ M, ∃ α β : 𝔽, α • w p.1 + β • w p.2 = Pi.single j (1 : 𝔽)) ∧
        q ≤ 6 * M.card := by
      intro j
      let Sj : Finset (Fin q) := Finset.univ.filter (fun i => NotMultipleOfBasis (w i) j)
      have hSj_card : q - 1 ≤ Sj.card := by
        have hcomp_le : (Finset.univ \ Sj).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro i₁ hi₁ i₂ hi₂
          by_contra hne_i
          have hnm1 : ¬ NotMultipleOfBasis (w i₁) j := by
            intro h; exact (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hnm2 : ¬ NotMultipleOfBasis (w i₂) j := by
            intro h; exact (Finset.mem_sdiff.mp hi₂).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hw1_j : w i₁ j ≠ 0 := by
            intro h0
            apply hne (e i₁).val
            funext r
            by_cases hrj : r = j
            · exact hrj ▸ h0
            · by_contra hr0; exact hnm1 ⟨r, hrj, hr0⟩
          have hw2_j : w i₂ j ≠ 0 := by
            intro h0
            apply hne (e i₂).val
            funext r
            by_cases hrj : r = j
            · exact hrj ▸ h0
            · by_contra hr0; exact hnm2 ⟨r, hrj, hr0⟩
          apply hw_distinct i₁ i₂ hne_i
          refine ⟨w i₂ j * (w i₁ j)⁻¹, mul_ne_zero hw2_j (inv_ne_zero hw1_j), ?_⟩
          funext r
          by_cases hrj : r = j
          · subst hrj; simp [mul_assoc, inv_mul_cancel₀ hw1_j]
          · have h1r : w i₁ r = 0 := by by_contra hc; exact hnm1 ⟨r, hrj, hc⟩
            have h2r : w i₂ r = 0 := by by_contra hc; exact hnm2 ⟨r, hrj, hc⟩
            simp [h1r, h2r]
        have hsub : Sj ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hsum
        omega
      -- Partition `Sj` by equivalence classes under `ProjEqModCoord (w ·) (w ·) j`.
      let mclass : Fin q → Finset (Fin q) :=
        fun i => Sj.filter (fun i' => ProjEqModCoord (w i) (w i') j)
      have hmclass_ge2 : ∀ i ∈ Sj, 2 ≤ (mclass i).card := by
        intro i hi
        have hnm : NotMultipleOfBasis (w i) j := (Finset.mem_filter.mp hi).2
        have hnot_iso : ¬ IsIsolatedAt u (e i).val j := hno (e i).val j
        unfold IsIsolatedAt at hnot_iso
        push Not at hnot_iso
        obtain ⟨b, hmod_b, hnot_proj_b⟩ := hnot_iso hnm
        let i' : Fin q := e.symm ⟨rep b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
        have hwi' : w i' = u (rep b) := by simp [w, i']
        have hmod_i' : ProjEqModCoord (w i) (w i') j := by
          rw [hwi']
          exact projEqModCoord_trans hmod_b (projEqVec_imp_mod j (hrep_eq b))
        have hne_ii' : i' ≠ i := by
          intro heq
          apply hnot_proj_b
          have h1 : u (e i).val = u (rep b) := by rw [← hwi', heq]
          exact h1 ▸ projEqVec_symm (hrep_eq b)
        have hi'_Sj : i' ∈ Sj := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hnm with ⟨r, hrj, hwr⟩
          rcases hmod_i' with ⟨c, hc, α, hsub⟩
          refine ⟨r, hrj, ?_⟩
          have hr_eq := congrFun hsub r
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hrj, mul_zero] at hr_eq
          have hwr' : w i' r = c * w i r := sub_eq_zero.mp hr_eq
          rw [hwr']
          exact mul_ne_zero hc hwr
        have hmem1 : i ∈ mclass i := Finset.mem_filter.mpr ⟨hi, projEqVec_imp_mod j (projEqVec_refl _)⟩
        have hmem2 : i' ∈ mclass i := Finset.mem_filter.mpr ⟨hi'_Sj, hmod_i'⟩
        have hpair : ({i, i'} : Finset (Fin q)) ⊆ mclass i := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hmem1
          · exact Finset.mem_singleton.mp hz' ▸ hmem2
        have hpair_card : ({i, i'} : Finset (Fin q)).card = 2 :=
          Finset.card_pair hne_ii'.symm
        exact hpair_card ▸ Finset.card_le_card hpair
      let Classes : Finset (Finset (Fin q)) := Sj.image mclass
      have hdisj : (Classes : Set (Finset (Fin q))).PairwiseDisjoint id := by
        intro C₁ hC₁ C₂ hC₂ hneC
        rcases Finset.mem_image.mp hC₁ with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hC₂ with ⟨i₂, hi₂, rfl⟩
        rw [Function.onFun, Finset.disjoint_left]
        intro z hz₁ hz₂
        apply hneC
        have h1 : ProjEqModCoord (w i₁) (w z) j := (Finset.mem_filter.mp hz₁).2
        have h2 : ProjEqModCoord (w i₂) (w z) j := (Finset.mem_filter.mp hz₂).2
        have h12 : ProjEqModCoord (w i₁) (w i₂) j :=
          projEqModCoord_trans h1 (projEqModCoord_symm h2)
        ext x; simp only [mclass, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, projEqModCoord_trans (projEqModCoord_symm h12) h⟩,
          fun ⟨hx, h⟩ => ⟨hx, projEqModCoord_trans h12 h⟩⟩
      have hbiUnion_eq : Classes.biUnion id = Sj := by
        ext z
        simp only [Classes, Finset.mem_biUnion, Finset.mem_image, id_eq]
        constructor
        · rintro ⟨_, ⟨i, _, rfl⟩, hz⟩; exact (Finset.mem_filter.mp hz).1
        · intro hz
          exact ⟨mclass z, ⟨z, hz, rfl⟩,
            Finset.mem_filter.mpr ⟨hz, projEqVec_imp_mod j (projEqVec_refl _)⟩⟩
      have hsum_cards : ∑ C ∈ Classes, C.card = Sj.card := by
        have h1 := Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hneC => hdisj hC₁ hC₂ hneC)
        rw [hbiUnion_eq] at h1
        exact h1.symm
      -- Pick a matching on each equivalence class `C ∈ Classes`.
      choose mOn hmMatch hmSub hmCard using fun C : Finset (Fin q) => exists_matching_on_finset C
      let M : Finset (Fin q × Fin q) := Classes.biUnion mOn
      have hM_disj : (Classes : Set (Finset (Fin q))).PairwiseDisjoint mOn := by
        intro C₁ hC₁ C₂ hC₂ hneC
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        have hd := hdisj hC₁ hC₂ hneC
        exact Finset.disjoint_left.mp hd (hmSub C₁ p hp1).1 (hmSub C₂ p hp2).1
      refine ⟨M, ?_, ?_, ?_⟩
      · constructor
        · intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨C, _, hpC⟩
          exact (hmMatch C).1 p hpC
        · intro p₁ hp₁ p₂ hp₂ hnep
          rcases Finset.mem_biUnion.mp hp₁ with ⟨C₁, hC₁, hp₁C⟩
          rcases Finset.mem_biUnion.mp hp₂ with ⟨C₂, hC₂, hp₂C⟩
          by_cases hCC : C₁ = C₂
          · subst hCC; exact (hmMatch C₁).2 p₁ hp₁C p₂ hp₂C hnep
          · have hd := Finset.disjoint_left.mp (hdisj hC₁ hC₂ hCC)
            have hs1 := hmSub C₁ p₁ hp₁C
            have hs2 := hmSub C₂ p₂ hp₂C
            exact ⟨fun h => hd hs1.1 (h ▸ hs2.1), fun h => hd hs1.1 (h ▸ hs2.2),
              fun h => hd hs1.2 (h ▸ hs2.1), fun h => hd hs1.2 (h ▸ hs2.2)⟩
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨C, hC, hpC⟩
        rcases Finset.mem_image.mp hC with ⟨i₀, _, rfl⟩
        have hs := hmSub (mclass i₀) p hpC
        have h1 : ProjEqModCoord (w i₀) (w p.1) j := (Finset.mem_filter.mp hs.1).2
        have h2 : ProjEqModCoord (w i₀) (w p.2) j := (Finset.mem_filter.mp hs.2).2
        have h12 : ProjEqModCoord (w p.1) (w p.2) j :=
          projEqModCoord_trans (projEqModCoord_symm h1) h2
        rcases h12 with ⟨c, hc, α, hsub⟩
        have hα : α ≠ 0 := by
          intro hα0
          rw [hα0, zero_smul, sub_eq_zero] at hsub
          exact hw_distinct p.1 p.2 ((hmMatch (mclass i₀)).1 p hpC) ⟨c, hc, hsub⟩
        refine ⟨-(α⁻¹ * c), α⁻¹, ?_⟩
        calc (-(α⁻¹ * c)) • w p.1 + α⁻¹ • w p.2
            = α⁻¹ • (w p.2 - c • w p.1) := by
              rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg, add_comm]
          _ = α⁻¹ • (α • Pi.single j (1 : 𝔽)) := by rw [hsub]
          _ = Pi.single j (1 : 𝔽) := inv_smul_smul₀ hα _
      · have hM_card : M.card = ∑ C ∈ Classes, (mOn C).card :=
          Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hneC => hM_disj hC₁ hC₂ hneC)
        have h3 : Sj.card ≤ 3 * M.card := by
          rw [hM_card, ← hsum_cards, Finset.mul_sum]
          refine Finset.sum_le_sum (fun C hC => ?_)
          rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
          have hge2 := hmclass_ge2 i hi
          have h2m := hmCard (mclass i)
          omega
        omega
    choose M hM_match hM_span hM_card using hmatch_ex
    let ldc : LinearTwoLDC 𝔽 s q :=
      { vec := w
        matching := M
        isMatching := hM_match
        edge_spans := hM_span }
    have hdens : ldc.HasDensity 1 6 :=
      ⟨by norm_num, fun j => by change 1 * q ≤ 6 * (M j).card; rw [one_mul]; exact hM_card j⟩
    have hlog := ds07_two_query_ldc_log_bound ldc hReps_pos hdens
    have hmono : Nat.log 2 q ≤ Nat.log 2 m := Nat.log_mono_right hReps_le
    omega

/-- **Shpilka (2007/2009) Theorem 29 Corollary (Exact Paper Threshold):**
Shpilka's stated threshold `t > 60 * Nat.log 2 m + 61` (with `t = s + 1`) strictly implies
`6 * (Nat.log 2 m + 1) < s`, hence yields an isolated `(a, j)` via
`shpilka09_thm29_ldc_isolated_form_exists`. -/
theorem shpilka09_thm29_paper_threshold_isolated {s m : Nat} (hm : 0 < m)
    (u : Fin m → (Fin s → 𝔽)) (hne : ∀ a : Fin m, u a ≠ 0)
    (ht : 60 * Nat.log 2 m + 61 < s + 1) :
    ∃ (a : Fin m) (j : Fin s), IsIsolatedAt u a j :=
  shpilka09_thm29_ldc_isolated_form_exists hm u hne (by omega)

/-- Zeroing coordinate `i : Fin (s + 1)` on a linear form `v : Fin (s + 1) → 𝔽`. -/
def zeroOutCoord {s : Nat} (i : Fin (s + 1)) (v : Fin (s + 1) → 𝔽) : Fin (s + 1) → 𝔽 :=
  fun k => if k = i then 0 else v k

/-- **Shpilka (2007/2009) Algorithm 5 Single-Step Gluing Correctness (`shpilka09_thm29_alg5_step_correct`):**
Suppose two linear forms `v, v' : Fin (s + 1) → 𝔽` have `NotMultipleOfBasis (dropZeroCoord v) j`,
agree projectively on `x₀ = 0` (`ProjEqVec (dropZeroCoord v) (dropZeroCoord v')`), and agree
projectively on `x_{j+1} = 0` (`ProjEqVec (zeroOutCoord j.succ v) (zeroOutCoord j.succ v')`).
Then the two scaling constants coincide and `v` and `v'` are projectively equivalent globally
(`ProjEqVec v v'`). -/
theorem shpilka09_thm29_alg5_step_correct {s : Nat} (j : Fin s)
    {v v' : Fin (s + 1) → 𝔽}
    (hnm : NotMultipleOfBasis (dropZeroCoord v) j)
    (h0 : ProjEqVec (dropZeroCoord v) (dropZeroCoord v'))
    (hj : ProjEqVec (zeroOutCoord j.succ v) (zeroOutCoord j.succ v')) :
    ProjEqVec v v' := by
  rcases hnm with ⟨r, hrj, hvr⟩
  rcases h0 with ⟨c0, hc0, hv0⟩
  rcases hj with ⟨cj, hcj, hvj⟩
  have hcj_eq : cj = c0 := by
    have h1 := congrFun hv0 r
    have h2 := congrFun hvj r.succ
    have hrs : r.succ ≠ j.succ := fun h => hrj (Fin.succ_inj.mp h)
    simp only [dropZeroCoord, Pi.smul_apply, smul_eq_mul] at h1
    simp only [zeroOutCoord, hrs, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h2
    have hvr' : v r.succ ≠ 0 := hvr
    exact mul_right_cancel₀ hvr' (h2.symm.trans h1)
  refine ⟨c0, hc0, ?_⟩
  funext k
  refine Fin.cases ?_ (fun a => ?_) k
  · have h2 := congrFun hvj 0
    have h0ne : (0 : Fin (s + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [zeroOutCoord, h0ne, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hcj_eq] at h2
    exact h2
  · have h1 := congrFun hv0 a
    simpa [dropZeroCoord] using h1

/-- Two families of `m` linear forms in `Fin (s + 1) → 𝔽` are **projectively equivalent multisets**
if there exists a permutation `σ : Equiv.Perm (Fin m)` matching each form up to a nonzero scalar. -/
def ProjMultisetEquiv {n m : Nat} (L L' : Fin m → (Fin n → 𝔽)) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ a : Fin m, ProjEqVec (L a) (L' (σ a))

/-- **Shpilka (2007/2009) Theorem 29 Full Reconstruction (`shpilka09_thm29_alg5_full_reconstruct`):**
Let `L, L' : Fin m → (Fin (s + 1) → 𝔽)` be two multisets of `m` linear forms whose `x₀ = 0`
projections are all nonzero, in `s + 1` variables with `6 * (Nat.log 2 m + 1) < s`.
If for every coordinate `i : Fin (s + 1)` the projected multisets `L|_{x_i = 0}` and `L'|_{x_i = 0}`
are projectively equivalent (`ProjMultisetEquiv`), then `L` and `L'` are globally projectively
equivalent (`ProjMultisetEquiv L L'`), and consequently the products of their linear forms agree
up to a nonzero scalar constant! -/
theorem shpilka09_thm29_alg5_full_reconstruct {s m : Nat}
    (L L' : Fin m → (Fin (s + 1) → 𝔽))
    (hne : ∀ a : Fin m, dropZeroCoord (L a) ≠ 0)
    (hne' : ∀ a : Fin m, dropZeroCoord (L' a) ≠ 0)
    (hs : 6 * (Nat.log 2 m + 1) < s)
    (hproj : ∀ i : Fin (s + 1),
      ProjMultisetEquiv (fun a => zeroOutCoord i (L a)) (fun a => zeroOutCoord i (L' a))) :
    ProjMultisetEquiv L L' ∧
    ∃ c : 𝔽, c ≠ 0 ∧
      (∏ a : Fin m, linForm (L' a)) = MvPolynomial.C c * (∏ a : Fin m, linForm (L a)) := by
  classical
  -- Prove the multiset matching by strong induction on `m` (with `hs` parameterized by `m`).
  have hmain : ∀ k : Nat, ∀ (A B : Fin k → (Fin (s + 1) → 𝔽)),
      (∀ a, dropZeroCoord (A a) ≠ 0) →
      (∀ a, dropZeroCoord (B a) ≠ 0) →
      (k = 0 ∨ 6 * (Nat.log 2 k + 1) < s) →
      (∀ i : Fin (s + 1),
        ProjMultisetEquiv (fun a => zeroOutCoord i (A a)) (fun a => zeroOutCoord i (B a))) →
      ProjMultisetEquiv A B := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A B hA hB hk_s hP
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨Equiv.refl _, fun a => Fin.elim0 a⟩
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hs_k : 6 * (Nat.log 2 k + 1) < s := hk_s.resolve_left hk0
        obtain ⟨a₀, j, hnm_a₀, hiso_a₀⟩ :=
          shpilka09_thm29_ldc_isolated_form_exists hk_pos (fun a => dropZeroCoord (A a)) hA hs_k
        -- Helper: `zeroOutCoord 0` projective equivalence is equivalent to `dropZeroCoord` projective equivalence.
        have hzero0_iff : ∀ u w : Fin (s + 1) → 𝔽,
            ProjEqVec (zeroOutCoord 0 u) (zeroOutCoord 0 w) ↔
            ProjEqVec (dropZeroCoord u) (dropZeroCoord w) := by
          intro u w; constructor
          · rintro ⟨c, hc, heq⟩; refine ⟨c, hc, ?_⟩
            funext r
            have h1 := congrFun heq r.succ
            simpa [zeroOutCoord, dropZeroCoord] using h1
          · rintro ⟨c, hc, heq⟩; refine ⟨c, hc, ?_⟩
            funext r
            refine Fin.cases ?_ (fun r' => ?_) r
            · simp [zeroOutCoord]
            · have h1 := congrFun heq r'
              simpa [zeroOutCoord, dropZeroCoord] using h1
        have hzeroJ_imp_mod : ∀ u w : Fin (s + 1) → 𝔽,
            ProjEqVec (zeroOutCoord j.succ u) (zeroOutCoord j.succ w) →
            ProjEqModCoord (dropZeroCoord u) (dropZeroCoord w) j := by
          rintro u w ⟨c, hc, heq⟩
          refine ⟨c, hc, w j.succ - c * u j.succ, ?_⟩
          funext r
          by_cases hrj : r = j
          · subst hrj; simp [dropZeroCoord]
          · have h1 := congrFun heq r.succ
            have hrs : r.succ ≠ j.succ := fun h => hrj (Fin.succ_inj.mp h)
            simp only [zeroOutCoord, hrs, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h1
            simp [dropZeroCoord, Pi.single_eq_of_ne hrj, h1]
        obtain ⟨σ0, hσ0⟩ := hP 0
        obtain ⟨σj, hσj⟩ := hP j.succ
        let K : Finset (Fin k) := Finset.univ.filter (fun b => ProjEqVec (dropZeroCoord (A a₀)) (dropZeroCoord (A b)))
        let K' : Finset (Fin k) :=
          Finset.univ.filter (fun b' => ProjEqVec (dropZeroCoord (A a₀)) (dropZeroCoord (B b')))
        have ha₀_K : a₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, projEqVec_refl _⟩
        have hσ0_maps : ∀ b : Fin k, b ∈ K ↔ σ0 b ∈ K' := by
          intro b
          simp only [K, K', Finset.mem_filter, Finset.mem_univ, true_and]
          have h0b := (hzero0_iff (A b) (B (σ0 b))).mp (hσ0 b)
          exact ⟨fun h => projEqVec_trans h h0b, fun h => projEqVec_trans h (projEqVec_symm h0b)⟩
        have hσj_maps : ∀ b : Fin k, b ∈ K → σj b ∈ K' := by
          intro b hb
          have hb_proj : ProjEqVec (dropZeroCoord (A a₀)) (dropZeroCoord (A b)) :=
            (Finset.mem_filter.mp hb).2
          have hmod_b : ProjEqModCoord (dropZeroCoord (A b)) (dropZeroCoord (B (σj b))) j :=
            hzeroJ_imp_mod (A b) (B (σj b)) (hσj b)
          have hmod_a₀ : ProjEqModCoord (dropZeroCoord (A a₀)) (dropZeroCoord (B (σj b))) j :=
            projEqModCoord_trans (projEqVec_imp_mod j hb_proj) hmod_b
          let b₁ : Fin k := σ0.symm (σj b)
          have h0b₁ : ProjEqVec (dropZeroCoord (A b₁)) (dropZeroCoord (B (σj b))) := by
            have h1 := (hzero0_iff (A b₁) (B (σ0 b₁))).mp (hσ0 b₁)
            simpa [b₁] using h1
          have hmod_b₁ : ProjEqModCoord (dropZeroCoord (A a₀)) (dropZeroCoord (A b₁)) j :=
            projEqModCoord_trans hmod_a₀ (projEqVec_imp_mod j (projEqVec_symm h0b₁))
          have hproj_b₁ : ProjEqVec (dropZeroCoord (A a₀)) (dropZeroCoord (A b₁)) :=
            hiso_a₀ b₁ hmod_b₁
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, projEqVec_trans hproj_b₁ h0b₁⟩
        -- Since `|K| = |K'|` (via `σ0`) and `σj` injects `K` into `K'`, `σj` bijects `K` onto `K'`!
        have hcard_K : K.card = K'.card := by
          refine Finset.card_bij (fun b _ => σ0 b) (fun b hb => (hσ0_maps b).mp hb)
            (fun _ _ _ _ h => σ0.injective h) (fun b' hb' => ?_)
          exact ⟨σ0.symm b', (hσ0_maps (σ0.symm b')).mpr (by simpa using hb'), by simp⟩
        have hσj_image : K.image σj = K' := by
          apply Finset.eq_of_subset_of_card_le
          · intro b' hb'
            rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
            exact hσj_maps b hb
          · rw [Finset.card_image_of_injective K σj.injective, hcard_K]
        -- For every `b ∈ K`, `A b` and `B (σj b)` are globally projectively equivalent!
        have hK_global : ∀ b ∈ K, ProjEqVec (A b) (B (σj b)) := by
          intro b hb
          have hb_proj : ProjEqVec (dropZeroCoord (A a₀)) (dropZeroCoord (A b)) :=
            (Finset.mem_filter.mp hb).2
          have hb'_proj : ProjEqVec (dropZeroCoord (A a₀)) (dropZeroCoord (B (σj b))) :=
            (Finset.mem_filter.mp (hσj_maps b hb)).2
          have h0_eq : ProjEqVec (dropZeroCoord (A b)) (dropZeroCoord (B (σj b))) :=
            projEqVec_trans (projEqVec_symm hb_proj) hb'_proj
          have hnm_b : NotMultipleOfBasis (dropZeroCoord (A b)) j := by
            rcases hnm_a₀ with ⟨r, hrj, hra₀⟩
            rcases hb_proj with ⟨c, hc, hce⟩
            refine ⟨r, hrj, ?_⟩
            have h1 := congrFun hce r
            simpa using mul_ne_zero hc hra₀ |> (fun h => h1.symm ▸ h)
          exact shpilka09_thm29_alg5_step_correct j hnm_b h0_eq (hσj b)
        -- Now restrict to the complements `R = univ \ K` and `R' = univ \ K'`.
        let R : Finset (Fin k) := Finset.univ \ K
        let R' : Finset (Fin k) := Finset.univ \ K'
        have hR_card : R.card = R'.card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
          have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K')
          dsimp only [R, R']; omega
        have hR_lt : R.card < k := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
          have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨a₀, ha₀_K⟩
          rw [Finset.card_univ, Fintype.card_fin] at h1
          dsimp only [R]; omega
        let k' := R.card
        let eR : Fin k' ≃ { x : Fin k // x ∈ R } :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
        let eR' : Fin k' ≃ { x : Fin k // x ∈ R' } :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← hR_card])).symm
        let A_rem : Fin k' → (Fin (s + 1) → 𝔽) := fun a => A (eR a).val
        let B_rem : Fin k' → (Fin (s + 1) → 𝔽) := fun a => B (eR' a).val
        -- Show `A_rem` and `B_rem` still have projectively equivalent coordinate projections!
        have hP_rem : ∀ i : Fin (s + 1),
            ProjMultisetEquiv (fun a => zeroOutCoord i (A_rem a))
              (fun a => zeroOutCoord i (B_rem a)) := by
          intro i
          obtain ⟨σi, hσi⟩ := hP i
          -- For every `u`, count in `A_rem` equals count in `B_rem` because `K` and `K'` match via `σj`!
          have hproj_i_K : ∀ b ∈ K, ProjEqVec (zeroOutCoord i (A b)) (zeroOutCoord i (B (σj b))) := by
            intro b hb
            rcases hK_global b hb with ⟨c, hc, hce⟩
            refine ⟨c, hc, ?_⟩
            funext r; by_cases hri : r = i <;> simp [zeroOutCoord, hri, hce]
          -- Build a bijection `Fin k' ≃ Fin k'` preserving `ProjEqVec (zeroOutCoord i ·)` via class counts.
          -- In fact, each projective class `C_v` has equal cardinalities in `R` and `R'`.
          let pset : (Fin (s + 1) → 𝔽) → Finset (Fin k) := fun v =>
            Finset.univ.filter (fun a : Fin k => ProjEqVec (zeroOutCoord i (A a)) v)
          let repOf : (Fin (s + 1) → 𝔽) → (Fin (s + 1) → 𝔽) := fun v =>
            if hS : (pset v).Nonempty then zeroOutCoord i (A ((pset v).min' hS)) else v
          have hrep_self : ∀ a : Fin k, ProjEqVec (repOf (zeroOutCoord i (A a))) (zeroOutCoord i (A a)) := by
            intro a
            have hS : (pset (zeroOutCoord i (A a))).Nonempty :=
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, projEqVec_refl _⟩⟩
            simp only [repOf, hS, ↓reduceDIte]
            exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
          have hrep_B_eq : ∀ u w : Fin (s + 1) → 𝔽,
              (∃ a : Fin k, ProjEqVec (zeroOutCoord i (A a)) u) →
              ProjEqVec u w → repOf u = repOf w := by
            intro u w ⟨a, hau⟩ huw
            have hpset : pset u = pset w := by
              ext x; simp only [pset, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => projEqVec_trans h huw, fun h => projEqVec_trans h (projEqVec_symm huw)⟩
            have hSu : (pset u).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩⟩
            have hSw : (pset w).Nonempty := hpset ▸ hSu
            simp only [repOf, hSw, ↓reduceDIte, hpset]
          have hrep_B_self : ∀ b' : Fin k,
              ProjEqVec (repOf (zeroOutCoord i (B b'))) (zeroOutCoord i (B b')) := by
            intro b'
            let a := σi.symm b'
            have hab : ProjEqVec (zeroOutCoord i (A a)) (zeroOutCoord i (B b')) := by
              have := hσi a; simpa [a] using this
            have h1 := hrep_B_eq (zeroOutCoord i (A a)) (zeroOutCoord i (B b'))
              ⟨a, projEqVec_refl _⟩ hab
            rw [← h1]
            exact projEqVec_trans (hrep_self a) hab
          -- For every target vector `v`, the fibers in `R` and `R'` have the same cardinality.
          have hfiber_card : ∀ v : Fin (s + 1) → 𝔽,
              (Finset.univ.filter (fun a : Fin k' => repOf (zeroOutCoord i (A_rem a)) = v)).card =
              (Finset.univ.filter (fun a : Fin k' => repOf (zeroOutCoord i (B_rem a)) = v)).card := by
            intro v
            have hall_eq :
                (Finset.univ.filter (fun a : Fin k => repOf (zeroOutCoord i (A a)) = v)).card =
                (Finset.univ.filter (fun b : Fin k => repOf (zeroOutCoord i (B b)) = v)).card := by
              refine Finset.card_bij (fun a _ => σi a) ?_ (fun _ _ _ _ h => σi.injective h) ?_
              · intro a ha
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                rw [← ha]
                exact (hrep_B_eq _ _ ⟨a, projEqVec_refl _⟩ (hσi a)).symm
              · intro b hb
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
                refine ⟨σi.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
                rw [← hb]
                exact hrep_B_eq _ _ ⟨σi.symm b, projEqVec_refl _⟩ (by simpa using hσi (σi.symm b))
            have hK_eq :
                (K.filter (fun a : Fin k => repOf (zeroOutCoord i (A a)) = v)).card =
                (K'.filter (fun b : Fin k => repOf (zeroOutCoord i (B b)) = v)).card := by
              refine Finset.card_bij (fun a _ => σj a) ?_ (fun _ _ _ _ h => σj.injective h) ?_
              · intro a ha
                rcases Finset.mem_filter.mp ha with ⟨haK, hav⟩
                refine Finset.mem_filter.mpr ⟨hσj_maps a haK, ?_⟩
                rw [← hav]
                exact (hrep_B_eq _ _ ⟨a, projEqVec_refl _⟩ (hproj_i_K a haK)).symm
              · intro b hb
                rcases Finset.mem_filter.mp hb with ⟨hbK', hbv⟩
                rw [← hσj_image] at hbK'
                rcases Finset.mem_image.mp hbK' with ⟨a, haK, rfl⟩
                refine ⟨a, Finset.mem_filter.mpr ⟨haK, ?_⟩, rfl⟩
                rw [← hbv]
                exact hrep_B_eq _ _ ⟨a, projEqVec_refl _⟩ (hproj_i_K a haK)
            have hsplitA :
                (Finset.univ.filter (fun a : Fin k => repOf (zeroOutCoord i (A a)) = v)).card =
                (K.filter (fun a : Fin k => repOf (zeroOutCoord i (A a)) = v)).card +
                (R.filter (fun a : Fin k => repOf (zeroOutCoord i (A a)) = v)).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext a; simp [R]; tauto
              · rw [Finset.disjoint_left]; intro a h1 h2
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
            have hsplitB :
                (Finset.univ.filter (fun b : Fin k => repOf (zeroOutCoord i (B b)) = v)).card =
                (K'.filter (fun b : Fin k => repOf (zeroOutCoord i (B b)) = v)).card +
                (R'.filter (fun b : Fin k => repOf (zeroOutCoord i (B b)) = v)).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext b; simp [R']; tauto
              · rw [Finset.disjoint_left]; intro b h1 h2
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
            have hR_eq :
                (Finset.univ.filter (fun a : Fin k' => repOf (zeroOutCoord i (A_rem a)) = v)).card =
                (R.filter (fun a : Fin k => repOf (zeroOutCoord i (A a)) = v)).card := by
              refine Finset.card_bij (fun a _ => (eR a).val) ?_
                (fun _ _ _ _ h => eR.injective (Subtype.ext h)) ?_
              · intro a ha
                exact Finset.mem_filter.mpr ⟨(eR a).property, (Finset.mem_filter.mp ha).2⟩
              · intro a ha
                rcases Finset.mem_filter.mp ha with ⟨haR, hav⟩
                exact ⟨eR.symm ⟨a, haR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [A_rem] using hav⟩,
                  by simp⟩
            have hR'_eq :
                (Finset.univ.filter (fun a : Fin k' => repOf (zeroOutCoord i (B_rem a)) = v)).card =
                (R'.filter (fun b : Fin k => repOf (zeroOutCoord i (B b)) = v)).card := by
              refine Finset.card_bij (fun a _ => (eR' a).val) ?_
                (fun _ _ _ _ h => eR'.injective (Subtype.ext h)) ?_
              · intro a ha
                exact Finset.mem_filter.mpr ⟨(eR' a).property, (Finset.mem_filter.mp ha).2⟩
              · intro b hb
                rcases Finset.mem_filter.mp hb with ⟨hbR', hbv⟩
                exact ⟨eR'.symm ⟨b, hbR'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [B_rem] using hbv⟩,
                  by simp⟩
            omega
          -- Assemble a permutation `τ : Equiv.Perm (Fin k')` preserving `repOf` from fiber bijections.
          have hfiber_equiv : ∀ v : Fin (s + 1) → 𝔽,
              Nonempty ({ a : Fin k' // repOf (zeroOutCoord i (A_rem a)) = v } ≃
                { b : Fin k' // repOf (zeroOutCoord i (B_rem b)) = v }) := by
            intro v
            apply Fintype.card_eq.mp
            rw [Fintype.card_subtype, Fintype.card_subtype]
            exact hfiber_card v
          let eqF := fun v => Classical.choice (hfiber_equiv v)
          have hleft_aux : ∀ (v₁ v₂ : Fin (s + 1) → 𝔽), v₁ = v₂ →
              ∀ (x : { b : Fin k' // repOf (zeroOutCoord i (B_rem b)) = v₁ })
                (y : { b : Fin k' // repOf (zeroOutCoord i (B_rem b)) = v₂ }),
              x.val = y.val → ((eqF v₁).symm x).val = ((eqF v₂).symm y).val := by
            rintro v _ rfl x y hxy; rw [Subtype.ext hxy]
          have hright_aux : ∀ (v₁ v₂ : Fin (s + 1) → 𝔽), v₁ = v₂ →
              ∀ (x : { a : Fin k' // repOf (zeroOutCoord i (A_rem a)) = v₁ })
                (y : { a : Fin k' // repOf (zeroOutCoord i (A_rem a)) = v₂ }),
              x.val = y.val → (eqF v₁ x).val = (eqF v₂ y).val := by
            rintro v _ rfl x y hxy; rw [Subtype.ext hxy]
          let τ : Equiv.Perm (Fin k') :=
            { toFun := fun a => (eqF (repOf (zeroOutCoord i (A_rem a))) ⟨a, rfl⟩).val
              invFun := fun b => ((eqF (repOf (zeroOutCoord i (B_rem b)))).symm ⟨b, rfl⟩).val
              left_inv := fun a => by
                dsimp only
                set v := repOf (zeroOutCoord i (A_rem a))
                have hv : repOf (zeroOutCoord i (B_rem (eqF v ⟨a, rfl⟩).val)) = v :=
                  (eqF v ⟨a, rfl⟩).property
                have h1 := hleft_aux _ v hv ⟨(eqF v ⟨a, rfl⟩).val, rfl⟩ (eqF v ⟨a, rfl⟩) rfl
                rw [h1, Equiv.symm_apply_apply]
              right_inv := fun b => by
                dsimp only
                set v := repOf (zeroOutCoord i (B_rem b))
                have hv : repOf (zeroOutCoord i (A_rem ((eqF v).symm ⟨b, rfl⟩).val)) = v :=
                  ((eqF v).symm ⟨b, rfl⟩).property
                have h1 := hright_aux _ v hv ⟨((eqF v).symm ⟨b, rfl⟩).val, rfl⟩ ((eqF v).symm ⟨b, rfl⟩) rfl
                rw [h1, Equiv.apply_symm_apply] }
          refine ⟨τ, fun a => ?_⟩
          have hsame : repOf (zeroOutCoord i (B_rem (τ a))) = repOf (zeroOutCoord i (A_rem a)) :=
            (eqF (repOf (zeroOutCoord i (A_rem a))) ⟨a, rfl⟩).property
          have h1 := hrep_self (eR a).val
          have h2 := hrep_B_self (eR' (τ a)).val
          rw [hsame] at h2
          exact projEqVec_trans (projEqVec_symm h1) h2
        -- Apply induction hypothesis to `(A_rem, B_rem)` of size `k' < k`.
        have hk'_s : k' = 0 ∨ 6 * (Nat.log 2 k' + 1) < s := by
          right
          have hmono : Nat.log 2 k' ≤ Nat.log 2 k := Nat.log_mono_right (le_of_lt hR_lt)
          omega
        obtain ⟨σ_rem, hσ_rem⟩ := ih k' hR_lt A_rem B_rem (fun a => hA (eR a).val)
          (fun a => hB (eR' a).val) hk'_s hP_rem
        -- Stitch `σj` on `K → K'` and `σ_rem` on `R → R'` into a global permutation `σ : Perm (Fin k)`.
        let toFun : Fin k → Fin k := fun a =>
          if ha : a ∈ K then σj a
          else (eR' (σ_rem (eR.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩))).val
        let invFun : Fin k → Fin k := fun b =>
          if hb : b ∈ K' then σj.symm b
          else (eR (σ_rem.symm (eR'.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩))).val
        have hσj_symm_K : ∀ b ∈ K', σj.symm b ∈ K := by
          intro b hb
          rw [← hσj_image] at hb
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          simpa using ha
        let σ : Equiv.Perm (Fin k) :=
          { toFun := toFun
            invFun := invFun
            left_inv := fun a => by
              by_cases ha : a ∈ K
              · have hmem' : σj a ∈ K' := hσj_maps a ha
                simp [toFun, invFun, ha, hmem']
              · have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
                have hbR' : (eR' (σ_rem (eR.symm ⟨a, haR⟩))).val ∈ R' := (eR' _).property
                have hbK' : (eR' (σ_rem (eR.symm ⟨a, haR⟩))).val ∉ K' := (Finset.mem_sdiff.mp hbR').2
                simp only [toFun, invFun, ha, hbK', ↓reduceDIte]
                have hsub : (⟨(eR' (σ_rem (eR.symm ⟨a, haR⟩))).val,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbK'⟩⟩ : { x // x ∈ R' }) =
                    eR' (σ_rem (eR.symm ⟨a, haR⟩)) := Subtype.ext rfl
                rw [hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
            right_inv := fun b => by
              by_cases hb : b ∈ K'
              · have hmem : σj.symm b ∈ K := hσj_symm_K b hb
                simp [toFun, invFun, hb, hmem]
              · have hbR' : b ∈ R' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
                have haR : (eR (σ_rem.symm (eR'.symm ⟨b, hbR'⟩))).val ∈ R := (eR _).property
                have haK : (eR (σ_rem.symm (eR'.symm ⟨b, hbR'⟩))).val ∉ K := (Finset.mem_sdiff.mp haR).2
                simp only [invFun, toFun, hb, haK, ↓reduceDIte]
                have hsub : (⟨(eR (σ_rem.symm (eR'.symm ⟨b, hbR'⟩))).val,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haK⟩⟩ : { x // x ∈ R }) =
                    eR (σ_rem.symm (eR'.symm ⟨b, hbR'⟩)) := Subtype.ext rfl
                rw [hsub, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
        refine ⟨σ, fun a => ?_⟩
        by_cases ha : a ∈ K
        · simpa [σ, toFun, ha] using hK_global a ha
        · have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
          have h1 := hσ_rem (eR.symm ⟨a, haR⟩)
          simpa [σ, toFun, ha, A_rem, B_rem] using h1
  have hmeq : ProjMultisetEquiv L L' := hmain m L L' hne hne' (Or.inr hs) hproj
  refine ⟨hmeq, ?_⟩
  rcases hmeq with ⟨σ, hσ⟩
  choose c hc_ne hc_eq using hσ
  refine ⟨∏ a : Fin m, c a, Finset.prod_ne_zero_iff.mpr (fun a _ => hc_ne a), ?_⟩
  have hprod_perm : (∏ a : Fin m, linForm (L' a)) = ∏ a : Fin m, linForm (L' (σ a)) :=
    (Equiv.prod_comp σ (fun b => linForm (L' b))).symm
  rw [hprod_perm]
  calc ∏ a : Fin m, linForm (L' (σ a))
      = ∏ a : Fin m, (MvPolynomial.C (c a) * linForm (L a)) :=
        Finset.prod_congr rfl (fun a _ => by rw [hc_eq a, linForm_smul])
    _ = (∏ a : Fin m, MvPolynomial.C (c a)) * (∏ a : Fin m, linForm (L a)) :=
        Finset.prod_mul_distrib
    _ = MvPolynomial.C (∏ a : Fin m, c a) * (∏ a : Fin m, linForm (L a)) := by
        rw [map_prod]

end MultiProjectionLDCGluing

/-! ## Section 4: High-Rank Subspace Lifting (`Theorem 31`) and Sharpness Witnesses -/

section HighRankLiftingAndSharpness

variable {𝔽 : Type*} [Field 𝔽]

/-- `linAlgHom φ` fixes constant polynomials `MvPolynomial.C c`. -/
@[simp] theorem linAlgHom_C {n m : Nat} (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) (c : 𝔽) :
    linAlgHom φ (MvPolynomial.C c) = MvPolynomial.C c :=
  MultilinearVarLift.linAlgHom_C' φ c

/-- Restrict a product gate `M` along a linear map `φ` preserving nonvanishing of its factors. -/
def restrictGate {n m d : Nat} (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (M : ProdGate 𝔽 n d) (hnz : ∀ v ∈ M.factors, φ v ≠ 0) : ProdGate 𝔽 m d where
  coeff := M.coeff
  factors := M.factors.map φ
  factors_len_le := by rw [List.length_map]; exact M.factors_len_le
  factors_ne_zero := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact hnz v hv

/-- Evaluating a restricted gate commutes with `linAlgHom φ`. -/
theorem evalGate_restrictGate {n m d : Nat} (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (M : ProdGate 𝔽 n d) (hnz : ∀ v ∈ M.factors, φ v ≠ 0) :
    evalGate (restrictGate φ M hnz) = linAlgHom φ (evalGate M) := by
  simp only [evalGate, restrictGate, map_mul, linAlgHom_C, map_list_prod, List.map_map]
  have hmap : M.factors.map (linForm ∘ φ) = M.factors.map (linAlgHom φ ∘ linForm) :=
    List.map_congr_left (fun v _ => (linAlgHom_linForm φ v).symm)
  rw [hmap]

/-- Restrict a depth-3 circuit `C` along a linear map `φ` preserving nonvanishing of all factors. -/
def restrictCircuit {n m k d : Nat} (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (C : SPSCircuit 𝔽 n k d) (hnz : ∀ i : Fin k, ∀ v ∈ (C i).factors, φ v ≠ 0) :
    SPSCircuit 𝔽 m k d :=
  fun i => restrictGate φ (C i) (hnz i)

/-- Evaluating a restricted circuit commutes with `linAlgHom φ`. -/
theorem evalPoly_restrictCircuit {n m k d : Nat} (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (C : SPSCircuit 𝔽 n k d) (hnz : ∀ i : Fin k, ∀ v ∈ (C i).factors, φ v ≠ 0) :
    evalPoly (restrictCircuit φ C hnz) = linAlgHom φ (evalPoly C) := by
  simp only [evalPoly, restrictCircuit, map_sum]
  exact Finset.sum_congr rfl (fun i _ => evalGate_restrictGate φ (C i) (hnz i))

/-- Restriction along a linear map `φ` cannot increase `circuitRank`: `circuitRank (restrictCircuit φ C)`
is at most `circuitRank C`. -/
theorem circuitRank_restrictCircuit_le {n m k d : Nat} (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (C : SPSCircuit 𝔽 n k d) (hnz : ∀ i : Fin k, ∀ v ∈ (C i).factors, φ v ≠ 0) :
    circuitRank (restrictCircuit φ C hnz) ≤ circuitRank C := by
  have hle : circuitSpan (restrictCircuit φ C hnz) ≤ Submodule.map φ (circuitSpan C) := by
    unfold circuitSpan
    rw [Submodule.span_le]
    intro w hw
    rcases hw with ⟨i, hi⟩
    rcases List.mem_map.mp hi with ⟨v, hv, rfl⟩
    exact ⟨v, Submodule.subset_span ⟨i, hv⟩, rfl⟩
  calc circuitRank (restrictCircuit φ C hnz)
      = Module.finrank 𝔽 (circuitSpan (restrictCircuit φ C hnz)) := rfl
    _ ≤ Module.finrank 𝔽 (Submodule.map φ (circuitSpan C)) := Submodule.finrank_mono hle
    _ ≤ Module.finrank 𝔽 (circuitSpan C) := Submodule.finrank_map_le φ (circuitSpan C)

/-- Helper: if `linForm v ∣ MvPolynomial.C c`, then `c = 0`. -/
private theorem coeff_eq_zero_of_linForm_dvd_C {n : Nat} {v : Fin n → 𝔽} {c : 𝔽}
    (hdvd : linForm v ∣ MvPolynomial.C c) : c = 0 := by
  rcases hdvd with ⟨q, hq⟩
  have h0 := congrArg (MvPolynomial.eval (0 : Fin n → 𝔽)) hq
  simp [linForm] at h0
  exact h0

/-- **Single-Gate High-Rank Lifting Uniqueness (`shpilka09_single_gate_lift_unique`):**
If a product gate `M` has `M.coeff ≠ 0` and its factors restrict under `projInitMap s r` to nonzero
pairwise non-proportional linear forms on `V`, then any product gate `M'` whose factors also have
nonzero `V`-restrictions and which agrees with `M` on `V` and on every codimension-1 extension
`W_i` (`extProjMap s r i`) must compute the **exact same polynomial globally** (`evalGate M' = evalGate M`). -/
theorem shpilka09_single_gate_lift_unique {s r : Nat} :
    ∀ (fs fs' : List (Fin (s + r) → 𝔽)) (c c' : 𝔽),
      c ≠ 0 →
      (∀ u ∈ fs, projInitMap s r u ≠ 0) →
      (∀ w ∈ fs', projInitMap s r w ≠ 0) →
      fs.Pairwise (fun u₁ u₂ => ¬ ProjEqVec (projInitMap s r u₁) (projInitMap s r u₂)) →
      linAlgHom (projInitMap s r) (MvPolynomial.C c' * (fs'.map linForm).prod) =
        linAlgHom (projInitMap s r) (MvPolynomial.C c * (fs.map linForm).prod) →
      (∀ i : Fin r,
        linAlgHom (extProjMap s r i) (MvPolynomial.C c' * (fs'.map linForm).prod) =
        linAlgHom (extProjMap s r i) (MvPolynomial.C c * (fs.map linForm).prod)) →
      MvPolynomial.C c' * (fs'.map linForm).prod = MvPolynomial.C c * (fs.map linForm).prod := by
  intro fs
  induction fs with
  | nil =>
    intro fs' c c' hc _ hnz' _ hV _
    simp only [List.map_nil, List.prod_nil, mul_one, linAlgHom_C] at hV
    cases fs' with
    | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one, linAlgHom_C] at hV ⊢
      exact congrArg MvPolynomial.C (MvPolynomial.C_injective (Fin s) 𝔽 hV)
    | cons w ws =>
      exfalso
      have hdvd : linForm (projInitMap s r w) ∣ MvPolynomial.C c := by
        rw [← hV]
        simp only [map_mul, linAlgHom_C, List.map_cons, List.prod_cons, linAlgHom_linForm]
        exact ⟨MvPolynomial.C c' * linAlgHom (projInitMap s r) (ws.map linForm).prod, by ring⟩
      exact hc (coeff_eq_zero_of_linForm_dvd_C hdvd)
  | cons u us ih =>
    intro fs' c c' hc hnz hnz' hpw hV hW
    have huV : projInitMap s r u ≠ 0 := hnz u (List.mem_cons_self ..)
    have hpw_head : ∀ u' ∈ us, ¬ ProjEqVec (projInitMap s r u) (projInitMap s r u') :=
      (List.pairwise_cons.mp hpw).1
    have hpw_tail : us.Pairwise (fun u₁ u₂ => ¬ ProjEqVec (projInitMap s r u₁) (projInitMap s r u₂)) :=
      (List.pairwise_cons.mp hpw).2
    have hmap_lin : ∀ (m : Nat) (φ : (Fin (s + r) → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) (l : List (Fin (s + r) → 𝔽)),
        l.map (linAlgHom φ ∘ linForm) = l.map (fun v => linForm (φ v)) := fun _ φ l =>
      List.map_congr_left (fun v _ => linAlgHom_linForm φ v)
    have hc' : c' ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul, map_zero] at hV
      have hne : linAlgHom (projInitMap s r) (MvPolynomial.C c * ((u :: us).map linForm).prod) ≠ 0 := by
        simp only [map_mul, linAlgHom_C, map_list_prod, List.map_map]
        refine mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc) (List.prod_ne_zero ?_)
        intro h0m
        rcases List.mem_map.mp h0m with ⟨v, hv, h0v⟩
        simp only [Function.comp_apply, linAlgHom_linForm] at h0v
        exact linForm_ne_zero (hnz v hv) h0v
      exact hne hV.symm
    have hprod_V_eq : MvPolynomial.C c' * ((fs'.map (fun w => linForm (projInitMap s r w))).prod) =
        MvPolynomial.C c * (linForm (projInitMap s r u) *
          (us.map (fun v => linForm (projInitMap s r v))).prod) := by
      simpa only [map_mul, linAlgHom_C, List.map_cons, List.prod_cons, map_list_prod,
        List.map_map, linAlgHom_linForm, hmap_lin] using hV
    have hdvd_V : linForm (projInitMap s r u) ∣
        ((fs'.map (projInitMap s r)).map linForm).prod := by
      have h1 : linForm (projInitMap s r u) ∣
          MvPolynomial.C c' * (fs'.map (fun w => linForm (projInitMap s r w))).prod := by
        rw [hprod_V_eq]
        exact ⟨MvPolynomial.C c * (us.map (fun v => linForm (projInitMap s r v))).prod, by ring⟩
      rcases (prime_linForm huV).dvd_or_dvd h1 with hC | hP
      · exact False.elim (hc' (coeff_eq_zero_of_linForm_dvd_C hC))
      · simpa [List.map_map, Function.comp_def] using hP
    obtain ⟨v_w, hv_w_mem, α, hα_eq⟩ := (linForm_dvd_prod_iff huV (fs'.map (projInitMap s r))).mp hdvd_V
    rcases List.mem_map.mp hv_w_mem with ⟨w, hw_mem, rfl⟩
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hα_eq
      exact hnz' w hw_mem hα_eq.symm
    obtain ⟨ws', hperm⟩ := exists_perm_cons hw_mem
    -- Show NO element of `ws'` has `V`-projection proportional to `projInit u`.
    have hws'_not_prop : ∀ w' ∈ ws', ¬ ProjEqVec (projInitMap s r u) (projInitMap s r w') := by
      intro w' hw' ⟨β, hβ_ne, hβ_eq⟩
      have hprod_ws : MvPolynomial.C (c' * α) * (ws'.map (fun v => linForm (projInitMap s r v))).prod =
          MvPolynomial.C c * (us.map (fun v => linForm (projInitMap s r v))).prod := by
        have hmul : linForm (projInitMap s r u) *
            (MvPolynomial.C (c' * α) * (ws'.map (fun v => linForm (projInitMap s r v))).prod) =
            linForm (projInitMap s r u) *
            (MvPolynomial.C c * (us.map (fun v => linForm (projInitMap s r v))).prod) := by
          have hp1 : (fs'.map (fun v => linForm (projInitMap s r v))).prod =
              linForm (projInitMap s r w) * (ws'.map (fun v => linForm (projInitMap s r v))).prod := by
            rw [(hperm.map _).prod_eq, List.map_cons, List.prod_cons]
          calc linForm (projInitMap s r u) *
                (MvPolynomial.C (c' * α) * (ws'.map (fun v => linForm (projInitMap s r v))).prod)
              = MvPolynomial.C c' * ((MvPolynomial.C α * linForm (projInitMap s r u)) *
                  (ws'.map (fun v => linForm (projInitMap s r v))).prod) := by rw [map_mul]; ring
            _ = MvPolynomial.C c' * (fs'.map (fun v => linForm (projInitMap s r v))).prod := by
                rw [hp1, ← hα_eq, linForm_smul]
            _ = MvPolynomial.C c * (linForm (projInitMap s r u) *
                  (us.map (fun v => linForm (projInitMap s r v))).prod) := hprod_V_eq
            _ = linForm (projInitMap s r u) *
                  (MvPolynomial.C c * (us.map (fun v => linForm (projInitMap s r v))).prod) := by ring
        exact mul_left_cancel₀ (linForm_ne_zero huV) hmul
      have hdvd_us : linForm (projInitMap s r u) ∣
          ((us.map (projInitMap s r)).map linForm).prod := by
        have h1 : linForm (projInitMap s r u) ∣
            MvPolynomial.C c * (us.map (fun v => linForm (projInitMap s r v))).prod := by
          rw [← hprod_ws]
          obtain ⟨ws'', hp''⟩ := exists_perm_cons hw'
          rw [(hp''.map _).prod_eq, List.map_cons, List.prod_cons, hβ_eq, linForm_smul]
          exact ⟨MvPolynomial.C (c' * α) * MvPolynomial.C β *
            (ws''.map (fun v => linForm (projInitMap s r v))).prod, by ring⟩
        rcases (prime_linForm huV).dvd_or_dvd h1 with hC | hP
        · exact False.elim (hc (coeff_eq_zero_of_linForm_dvd_C hC))
        · simpa [List.map_map, Function.comp_def] using hP
      obtain ⟨_, hv, γ, hγ_eq⟩ := (linForm_dvd_prod_iff huV (us.map (projInitMap s r))).mp hdvd_us
      rcases List.mem_map.mp hv with ⟨u', hu', rfl⟩
      have hγ_ne : γ ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hγ_eq
        exact hnz u' (List.mem_cons_of_mem u hu') hγ_eq.symm
      exact hpw_head u' hu' ⟨γ, hγ_ne, hγ_eq.symm⟩
    -- Therefore, on every extension `W_i`, `extProj i w = α • extProj i u`, hence `w = α • u` globally!
    have hw_global : w = α • u := by
      funext x
      refine Fin.addCases (fun a => ?_) (fun i => ?_) x
      · exact (congrFun hα_eq a).symm
      · have huW : extProjMap s r i u ≠ 0 := by
          intro h0; apply huV
          have h1 := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) u
          rw [← h1, LinearMap.comp_apply, h0, map_zero]
        have hprod_Wi : MvPolynomial.C c' * ((fs'.map (fun v => linForm (extProjMap s r i v))).prod) =
            MvPolynomial.C c * (linForm (extProjMap s r i u) *
              (us.map (fun v => linForm (extProjMap s r i v))).prod) := by
          simpa only [map_mul, linAlgHom_C, List.map_cons, List.prod_cons, map_list_prod,
            List.map_map, linAlgHom_linForm, hmap_lin] using hW i
        have hdvd_Wi : linForm (extProjMap s r i u) ∣
            ((fs'.map (extProjMap s r i)).map linForm).prod := by
          have h1 : linForm (extProjMap s r i u) ∣
              MvPolynomial.C c' * (fs'.map (fun v => linForm (extProjMap s r i v))).prod := by
            rw [hprod_Wi]
            exact ⟨MvPolynomial.C c * (us.map (fun v => linForm (extProjMap s r i v))).prod, by ring⟩
          rcases (prime_linForm huW).dvd_or_dvd h1 with hC | hP
          · exact False.elim (hc' (coeff_eq_zero_of_linForm_dvd_C hC))
          · simpa [List.map_map, Function.comp_def] using hP
        obtain ⟨_, hv, β, hβ_eq⟩ := (linForm_dvd_prod_iff huW (fs'.map (extProjMap s r i))).mp hdvd_Wi
        rcases List.mem_map.mp hv with ⟨w_i, hw_i_mem, rfl⟩
        have hwi_V : projInitMap s r w_i = β • projInitMap s r u := by
          have h1 := congrArg (dropLastMap s) hβ_eq.symm
          rw [map_smul] at h1
          have h2 : dropLastMap s (extProjMap s r i w_i) = projInitMap s r w_i :=
            LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) w_i
          have h3 : dropLastMap s (extProjMap s r i u) = projInitMap s r u :=
            LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) u
          rwa [h2, h3] at h1
        have hβ_ne : β ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hwi_V
          exact hnz' w_i hw_i_mem hwi_V
        have hwi_eq_w : w_i = w := by
          have hmem_cons : w_i ∈ w :: ws' := hperm.subset hw_i_mem
          rcases List.mem_cons.mp hmem_cons with rfl | hmem_ws'
          · rfl
          · exact False.elim (hws'_not_prop w_i hmem_ws' ⟨β, hβ_ne, hwi_V⟩)
        subst hwi_eq_w
        have hβα : β = α := by
          have hdiff : (β - α) • projInitMap s r u = 0 := by
            rw [sub_smul, ← hwi_V, hα_eq, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right huV)
        have hlast := congrFun hβ_eq.symm (Fin.last s)
        simpa [extProjMap, hβα] using hlast
    -- Cancel `linForm u` on `V` and on every `W_i`, then invoke the induction hypothesis on `(us, ws')`!
    have hV_tail : linAlgHom (projInitMap s r) (MvPolynomial.C (c' * α) * (ws'.map linForm).prod) =
        linAlgHom (projInitMap s r) (MvPolynomial.C c * (us.map linForm).prod) := by
      apply mul_left_cancel₀ (linForm_ne_zero huV)
      have hp1 : (fs'.map linForm).prod = linForm w * (ws'.map linForm).prod := by
        rw [(hperm.map linForm).prod_eq, List.map_cons, List.prod_cons]
      have h1 : linAlgHom (projInitMap s r) (MvPolynomial.C c' * (fs'.map linForm).prod) =
          linForm (projInitMap s r u) *
            linAlgHom (projInitMap s r) (MvPolynomial.C (c' * α) * (ws'.map linForm).prod) := by
        rw [hp1, hw_global, linForm_smul]
        simp only [map_mul, linAlgHom_C, linAlgHom_linForm]; ring
      have h2 : linAlgHom (projInitMap s r) (MvPolynomial.C c * ((u :: us).map linForm).prod) =
          linForm (projInitMap s r u) *
            linAlgHom (projInitMap s r) (MvPolynomial.C c * (us.map linForm).prod) := by
        simp only [List.map_cons, List.prod_cons, map_mul, linAlgHom_C, linAlgHom_linForm]; ring
      rw [← h1, ← h2, hV]
    have hW_tail : ∀ i : Fin r,
        linAlgHom (extProjMap s r i) (MvPolynomial.C (c' * α) * (ws'.map linForm).prod) =
        linAlgHom (extProjMap s r i) (MvPolynomial.C c * (us.map linForm).prod) := by
      intro i
      have huW : extProjMap s r i u ≠ 0 := by
        intro h0; apply huV
        have h1 := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) u
        rw [← h1, LinearMap.comp_apply, h0, map_zero]
      apply mul_left_cancel₀ (linForm_ne_zero huW)
      have hp1 : (fs'.map linForm).prod = linForm w * (ws'.map linForm).prod := by
        rw [(hperm.map linForm).prod_eq, List.map_cons, List.prod_cons]
      have h1 : linAlgHom (extProjMap s r i) (MvPolynomial.C c' * (fs'.map linForm).prod) =
          linForm (extProjMap s r i u) *
            linAlgHom (extProjMap s r i) (MvPolynomial.C (c' * α) * (ws'.map linForm).prod) := by
        rw [hp1, hw_global, linForm_smul]
        simp only [map_mul, linAlgHom_C, linAlgHom_linForm]; ring
      have h2 : linAlgHom (extProjMap s r i) (MvPolynomial.C c * ((u :: us).map linForm).prod) =
          linForm (extProjMap s r i u) *
            linAlgHom (extProjMap s r i) (MvPolynomial.C c * (us.map linForm).prod) := by
        simp only [List.map_cons, List.prod_cons, map_mul, linAlgHom_C, linAlgHom_linForm]; ring
      rw [← h1, ← h2, hW i]
    have hih := ih ws' c (c' * α) hc
      (fun v hv => hnz v (List.mem_cons_of_mem u hv))
      (fun v hv => hnz' v (hperm.symm.subset (List.mem_cons_of_mem w hv)))
      hpw_tail hV_tail hW_tail
    have hp1 : (fs'.map linForm).prod = linForm w * (ws'.map linForm).prod := by
      rw [(hperm.map linForm).prod_eq, List.map_cons, List.prod_cons]
    calc MvPolynomial.C c' * (fs'.map linForm).prod
        = linForm u * (MvPolynomial.C (c' * α) * (ws'.map linForm).prod) := by
          rw [hp1, hw_global, linForm_smul, map_mul]; ring
      _ = linForm u * (MvPolynomial.C c * (us.map linForm).prod) := by rw [hih]
      _ = MvPolynomial.C c * ((u :: us).map linForm).prod := by
          simp only [List.map_cons, List.prod_cons]; ring

/-- **Shpilka (2007/2009) Theorem 31 — High-Rank Subspace Lifting (`shpilka09_thm31_high_rank_lifting_unique`):**
Suppose two `ΣΠΣ(2, d)` circuits `C₁, C₂` in `s + r` variables agree on the base subspace `V`
(`projInitMap s r`) and on every codimension-1 extension `W_i` (`extProjMap s r i`), and all
their factors restrict to nonzero linear forms on `V`.
Assume `C₁` factors globally as `G · S₁` where:
- all factors of `G` and `S₁` restrict to nonzero linear forms on `V`,
- `S₁|_V` is simple with nonzero gate coefficients and `shpilkaR4Bound d < circuitRank (S₁|_V)`, and
- both gates of `C₁` have pairwise non-proportional factors when restricted to `V`.
Then `C₁` and `C₂` have the **exact same two gates globally** (up to swapping gate `0` and gate `1`),
and in particular `evalPoly C₁ = evalPoly C₂`. -/
theorem shpilka09_thm31_high_rank_lifting_unique {s r d : Nat}
    (C₁ C₂ : SPSCircuit 𝔽 (s + r) 2 d)
    (hnz1 : ∀ g : Fin 2, ∀ v ∈ (C₁ g).factors, projInitMap s r v ≠ 0)
    (hnz2 : ∀ g : Fin 2, ∀ v ∈ (C₂ g).factors, projInitMap s r v ≠ 0)
    (hV_eq : linAlgHom (projInitMap s r) (evalPoly C₁) = linAlgHom (projInitMap s r) (evalPoly C₂))
    (hW_eq : ∀ i : Fin r,
      linAlgHom (extProjMap s r i) (evalPoly C₁) = linAlgHom (extProjMap s r i) (evalPoly C₂))
    (G : List (Fin (s + r) → 𝔽)) (hG_V : ∀ u ∈ G, projInitMap s r u ≠ 0)
    (S₁ : SPSCircuit 𝔽 (s + r) 2 d) (hS₁_V : ∀ g : Fin 2, ∀ v ∈ (S₁ g).factors, projInitMap s r v ≠ 0)
    (hsimpV : IsSimple (restrictCircuit (projInitMap s r) S₁ hS₁_V))
    (hc0 : (S₁ 0).coeff ≠ 0) (hc1 : (S₁ 1).coeff ≠ 0)
    (hfac : ∀ g : Fin 2, evalGate (C₁ g) = (G.map linForm).prod * evalGate (S₁ g))
    (hrankV : shpilkaR4Bound d < circuitRank (restrictCircuit (projInitMap s r) S₁ hS₁_V))
    (hpw0 : (C₁ 0).factors.Pairwise (fun u₁ u₂ => ¬ ProjEqVec (projInitMap s r u₁) (projInitMap s r u₂)))
    (hpw1 : (C₁ 1).factors.Pairwise (fun u₁ u₂ => ¬ ProjEqVec (projInitMap s r u₁) (projInitMap s r u₂))) :
    ((evalGate (C₁ 0) = evalGate (C₂ 0) ∧ evalGate (C₁ 1) = evalGate (C₂ 1)) ∨
     (evalGate (C₁ 0) = evalGate (C₂ 1) ∧ evalGate (C₁ 1) = evalGate (C₂ 0))) ∧
    evalPoly C₁ = evalPoly C₂ := by
  -- Helper: nonzero `V`-restriction implies nonzero `W_i`-restriction.
  have hnz_of_V : ∀ {v : Fin (s + r) → 𝔽} (i : Fin r), projInitMap s r v ≠ 0 → extProjMap s r i v ≠ 0 := by
    intro v i hv h0; apply hv
    have h1 := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v
    rw [← h1, LinearMap.comp_apply, h0, map_zero]
  -- Gate coefficients of `C₁` are nonzero (inherited from `S₁` via `hfac`).
  have hC1_ne : ∀ g : Fin 2, (C₁ g).coeff ≠ 0 := by
    intro g h0
    have hev0 : evalGate (C₁ g) = 0 := by simp [evalGate, h0]
    rw [hfac g] at hev0
    have hGne : (G.map linForm).prod ≠ 0 := List.prod_ne_zero (fun h0m => by
      rcases List.mem_map.mp h0m with ⟨u, hu, h0u⟩
      exact linForm_ne_zero (fun hu0 => hG_V u hu (by rw [hu0, map_zero])) h0u)
    have hsg : (S₁ g).coeff ≠ 0 := by
      fin_cases g
      · exact hc0
      · exact hc1
    have hSne : evalGate (S₁ g) ≠ 0 := by
      refine mul_ne_zero (MvPolynomial.C_ne_zero.mpr hsg)
        (List.prod_ne_zero (fun h0m => by
          rcases List.mem_map.mp h0m with ⟨v, hv, h0v⟩
          exact linForm_ne_zero ((S₁ g).factors_ne_zero v hv) h0v))
    exact mul_ne_zero hGne hSne hev0
  -- On `V`, Corollary 7 gives gate uniqueness (up to swap).
  have hC1_V_fac : ∀ g : Fin 2,
      evalGate (restrictCircuit (projInitMap s r) C₁ hnz1 g) =
      ((G.map (projInitMap s r)).map linForm).prod *
        evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V g) := by
    intro g
    dsimp only [restrictCircuit]
    rw [evalGate_restrictGate, evalGate_restrictGate, hfac g,
      map_mul, map_list_prod, List.map_map, List.map_map]
    have hmap : G.map (linAlgHom (projInitMap s r) ∘ linForm) =
        G.map (linForm ∘ projInitMap s r) :=
      List.map_congr_left (fun u _ => linAlgHom_linForm (projInitMap s r) u)
    rw [hmap]
  have hV_gates :
      (linAlgHom (projInitMap s r) (evalGate (C₁ 0)) = linAlgHom (projInitMap s r) (evalGate (C₂ 0)) ∧
       linAlgHom (projInitMap s r) (evalGate (C₁ 1)) = linAlgHom (projInitMap s r) (evalGate (C₂ 1))) ∨
      (linAlgHom (projInitMap s r) (evalGate (C₁ 0)) = linAlgHom (projInitMap s r) (evalGate (C₂ 1)) ∧
       linAlgHom (projInitMap s r) (evalGate (C₁ 1)) = linAlgHom (projInitMap s r) (evalGate (C₂ 0))) := by
    have h1 := shpilka09_cor7_sps2_uniqueness
      (restrictCircuit (projInitMap s r) C₁ hnz1)
      (restrictCircuit (projInitMap s r) C₂ hnz2)
      (by rw [evalPoly_restrictCircuit, evalPoly_restrictCircuit, hV_eq])
      (G.map (projInitMap s r))
      (fun u hu => by rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩; exact hG_V v hv)
      (restrictCircuit (projInitMap s r) S₁ hS₁_V)
      hsimpV hc0 hc1 hC1_V_fac hrankV
    simpa only [restrictCircuit, evalGate_restrictGate] using h1
  -- The two restricted gates on `V` are DISTINCT (otherwise `S₁|_V` has equal gates, forcing rank `0`).
  have hV_distinct : linAlgHom (projInitMap s r) (evalGate (C₁ 0)) ≠
      linAlgHom (projInitMap s r) (evalGate (C₁ 1)) := by
    intro heq
    have hS_eq : evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V 0) =
        evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V 1) := by
      apply mul_left_cancel₀ (show ((G.map (projInitMap s r)).map linForm).prod ≠ 0 from
        List.prod_ne_zero (fun h0m => by
          rcases List.mem_map.mp h0m with ⟨u, hu, h0u⟩
          rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
          exact linForm_ne_zero (hG_V v hv) h0u))
      rw [← hC1_V_fac 0, ← hC1_V_fac 1]
      simpa only [restrictCircuit, evalGate_restrictGate] using heq
    have hfac0_empty : ∀ g : Fin 2, (restrictCircuit (projInitMap s r) S₁ hS₁_V g).factors = [] := by
      intro g
      cases hfl : (restrictCircuit (projInitMap s r) S₁ hS₁_V g).factors with
      | nil => rfl
      | cons v vs =>
        exfalso
        have hv_ne : v ≠ 0 := (restrictCircuit (projInitMap s r) S₁ hS₁_V g).factors_ne_zero v
          (hfl ▸ List.mem_cons_self ..)
        have hdvd_both : ∀ g' : Fin 2, linForm v ∣ evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V g') := by
          intro g'
          have hdvd_g : linForm v ∣ evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V g) := by
            rw [evalGate, hfl, List.map_cons, List.prod_cons]
            exact ⟨MvPolynomial.C (restrictCircuit (projInitMap s r) S₁ hS₁_V g).coeff *
              (vs.map linForm).prod, by ring⟩
          fin_cases g <;> fin_cases g' <;> dsimp only at hdvd_g ⊢
          · exact hdvd_g
          · change linForm v ∣ evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V 1)
            rw [← hS_eq]; exact hdvd_g
          · change linForm v ∣ evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V 0)
            rw [hS_eq]; exact hdvd_g
          · exact hdvd_g
        exact hsimpV v hv_ne hdvd_both
    have hrank0 : circuitRank (restrictCircuit (projInitMap s r) S₁ hS₁_V) = 0 := by
      have hbot : circuitSpan (restrictCircuit (projInitMap s r) S₁ hS₁_V) = ⊥ := by
        unfold circuitSpan
        rw [Submodule.span_eq_bot]
        rintro v ⟨g, hg⟩
        rw [hfac0_empty g] at hg
        cases hg
      show Module.finrank 𝔽 (circuitSpan _) = 0
      rw [hbot, finrank_bot]
    omega
  -- On every `W_i`, Corollary 7 ALSO gives gate uniqueness (up to swap).
  have hW_gates : ∀ i : Fin r,
      (linAlgHom (extProjMap s r i) (evalGate (C₁ 0)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 0)) ∧
       linAlgHom (extProjMap s r i) (evalGate (C₁ 1)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 1))) ∨
      (linAlgHom (extProjMap s r i) (evalGate (C₁ 0)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 1)) ∧
       linAlgHom (extProjMap s r i) (evalGate (C₁ 1)) = linAlgHom (extProjMap s r i) (evalGate (C₂ 0))) := by
    intro i
    have hnz1W : ∀ g : Fin 2, ∀ v ∈ (C₁ g).factors, extProjMap s r i v ≠ 0 :=
      fun g v hv => hnz_of_V i (hnz1 g v hv)
    have hnz2W : ∀ g : Fin 2, ∀ v ∈ (C₂ g).factors, extProjMap s r i v ≠ 0 :=
      fun g v hv => hnz_of_V i (hnz2 g v hv)
    have hS1W : ∀ g : Fin 2, ∀ v ∈ (S₁ g).factors, extProjMap s r i v ≠ 0 :=
      fun g v hv => hnz_of_V i (hS₁_V g v hv)
    let SW := restrictCircuit (extProjMap s r i) S₁ hS1W
    have hsimpW : IsSimple SW := by
      intro w hw hdvd
      by_cases hdw : dropLastMap s w = 0
      · -- `w` is a multiple of `e_s`, so `linForm w` divides `evalGate (SW 0)`, hence some factor of `SW 0`
        -- is proportional to `w`, contradicting `projInit ≠ 0`!
        have h0 := (linForm_dvd_evalGate_iff hw hc0).mp (hdvd 0)
        rcases h0 with ⟨u, hu_mem, α, _, hα_eq⟩
        rcases List.mem_map.mp hu_mem with ⟨v, hv_mem, rfl⟩
        have hdrop := congrArg (dropLastMap s) hα_eq.symm
        rw [map_smul, hdw, smul_zero] at hdrop
        have hcomp := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v
        exact hS₁_V 0 v hv_mem (hcomp.symm.trans hdrop)
      · apply hsimpV (dropLastMap s w) hdw
        intro g
        rcases hdvd g with ⟨q, hq⟩
        refine ⟨linAlgHom (dropLastMap s) q, ?_⟩
        have h1 := congrArg (linAlgHom (dropLastMap s)) hq
        rw [map_mul, linAlgHom_linForm] at h1
        have h2 : linAlgHom (dropLastMap s) (evalGate (SW g)) =
            evalGate (restrictCircuit (projInitMap s r) S₁ hS₁_V g) := by
          dsimp only [SW, restrictCircuit]
          rw [evalGate_restrictGate, evalGate_restrictGate,
            ← AlgHom.comp_apply, ← linAlgHom_comp, dropLastMap_comp_extProjMap]
        exact h2 ▸ h1
    have hrankW : shpilkaR4Bound d < circuitRank SW := by
      have hV_eq_drop : restrictCircuit (projInitMap s r) S₁ hS₁_V =
          restrictCircuit (dropLastMap s) SW (fun g u hu => by
            rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
            have hcomp := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v
            exact hcomp.symm ▸ hS₁_V g v hv) := by
        funext g
        cases hCg : S₁ g with
        | mk coeff factors factors_len_le fnz =>
          simp only [restrictCircuit, restrictGate, SW, hCg, List.map_map]
          congr 1
          exact List.map_congr_left (fun v _ =>
            (LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v).symm)
      have hle := circuitRank_restrictCircuit_le (dropLastMap s) SW (fun g u hu => by
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        have hcomp := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) v
        exact hcomp.symm ▸ hS₁_V g v hv)
      rw [← hV_eq_drop] at hle
      omega
    have hC1_W_fac : ∀ g : Fin 2,
        evalGate (restrictCircuit (extProjMap s r i) C₁ hnz1W g) =
        ((G.map (extProjMap s r i)).map linForm).prod * evalGate (SW g) := by
      intro g
      dsimp only [SW, restrictCircuit]
      rw [evalGate_restrictGate, evalGate_restrictGate, hfac g,
        map_mul, map_list_prod, List.map_map, List.map_map]
      congr 1
      have hmap : G.map (linAlgHom (extProjMap s r i) ∘ linForm) =
          G.map (linForm ∘ extProjMap s r i) :=
        List.map_congr_left (fun u _ => linAlgHom_linForm (extProjMap s r i) u)
      rw [hmap]
    have h1 := shpilka09_cor7_sps2_uniqueness
      (restrictCircuit (extProjMap s r i) C₁ hnz1W)
      (restrictCircuit (extProjMap s r i) C₂ hnz2W)
      (by rw [evalPoly_restrictCircuit, evalPoly_restrictCircuit, hW_eq i])
      (G.map (extProjMap s r i))
      (fun u hu => by rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩; exact hnz_of_V i (hG_V v hv))
      SW hsimpW hc0 hc1 hC1_W_fac hrankW
    simpa only [restrictCircuit, evalGate_restrictGate] using h1
  -- Lock the swap orientation uniformly across all `i : Fin r`, then lift each gate via `single_gate_lift_unique`!
  have hlift_pair : ∀ (a b : Fin 2),
      linAlgHom (projInitMap s r) (evalGate (C₁ 0)) = linAlgHom (projInitMap s r) (evalGate (C₂ a)) →
      linAlgHom (projInitMap s r) (evalGate (C₁ 1)) = linAlgHom (projInitMap s r) (evalGate (C₂ b)) →
      a ≠ b →
      evalGate (C₁ 0) = evalGate (C₂ a) ∧ evalGate (C₁ 1) = evalGate (C₂ b) := by
    intro a b hV0 hV1 hab
    have hW_locked : ∀ i : Fin r,
        linAlgHom (extProjMap s r i) (evalGate (C₁ 0)) = linAlgHom (extProjMap s r i) (evalGate (C₂ a)) ∧
        linAlgHom (extProjMap s r i) (evalGate (C₁ 1)) = linAlgHom (extProjMap s r i) (evalGate (C₂ b)) := by
      intro i
      rcases hW_gates i with ⟨h00, h11⟩ | ⟨h01, h10⟩
      · fin_cases a <;> fin_cases b
        · exact False.elim (hab rfl)
        · exact ⟨h00, h11⟩
        · exfalso
          have h0V : linAlgHom (projInitMap s r) (evalGate (C₁ 0)) =
              linAlgHom (projInitMap s r) (evalGate (C₂ 0)) := by
            have := congrArg (linAlgHom (dropLastMap s)) h00
            simpa only [← AlgHom.comp_apply, ← linAlgHom_comp, dropLastMap_comp_extProjMap] using this
          exact hV_distinct (h0V.trans hV1.symm)
        · exact False.elim (hab rfl)
      · fin_cases a <;> fin_cases b
        · exact False.elim (hab rfl)
        · exfalso
          have h0V : linAlgHom (projInitMap s r) (evalGate (C₁ 0)) =
              linAlgHom (projInitMap s r) (evalGate (C₂ 1)) := by
            have := congrArg (linAlgHom (dropLastMap s)) h01
            simpa only [← AlgHom.comp_apply, ← linAlgHom_comp, dropLastMap_comp_extProjMap] using this
          exact hV_distinct (h0V.trans hV1.symm)
        · exact ⟨h01, h10⟩
        · exact False.elim (hab rfl)
    refine ⟨?_, ?_⟩
    · exact (shpilka09_single_gate_lift_unique (C₁ 0).factors (C₂ a).factors (C₁ 0).coeff (C₂ a).coeff
        (hC1_ne 0) (hnz1 0) (hnz2 a) hpw0 hV0.symm (fun i => (hW_locked i).1.symm)).symm
    · exact (shpilka09_single_gate_lift_unique (C₁ 1).factors (C₂ b).factors (C₁ 1).coeff (C₂ b).coeff
        (hC1_ne 1) (hnz1 1) (hnz2 b) hpw1 hV1.symm (fun i => (hW_locked i).2.symm)).symm
  rcases hV_gates with ⟨hV0, hV1⟩ | ⟨hV0, hV1⟩
  · have hres := hlift_pair 0 1 hV0 hV1 (by decide)
    refine ⟨Or.inl hres, ?_⟩
    simp only [evalPoly, Fin.sum_univ_two, hres.1, hres.2]
  · have hres := hlift_pair 1 0 hV0 hV1 (by decide)
    refine ⟨Or.inr hres, ?_⟩
    simp only [evalPoly, Fin.sum_univ_two, hres.1, hres.2, add_comm]

/-! ### Sharpness Witnesses -/

/-- **Shpilka (2007/2009) Footnote 6 Sharpness Witness (`shpilka09_footnote6_nonmultilinear_linear_factor`):**
Over **every** field `𝔽`, the non-multilinear degree-3 `ΣΠΣ(2)` polynomial
`(x₀ + x₁)(x₀ + x₂)(x₀ + x₃) - x₁ x₂ x₃` is divisible by the linear form `x₀`, even though `x₀`
divides neither multiplication gate! This demonstrates that the multilinearity hypothesis in
*Lemma 9* (`shpilka09_lemma9_multilinear_no_extra_linear_factor`) is sharp and cannot be dropped. -/
theorem shpilka09_footnote6_nonmultilinear_linear_factor :
    let g₁ : MvPolynomial (Fin 4) 𝔽 := (X 0 + X 1) * (X 0 + X 2) * (X 0 + X 3)
    let g₂ : MvPolynomial (Fin 4) 𝔽 := -(X 1 * X 2 * X 3)
    (X (0 : Fin 4) ∣ g₁ + g₂) ∧ ¬ (X (0 : Fin 4) ∣ g₁) ∧ ¬ (X (0 : Fin 4) ∣ g₂) := by
  intro g₁ g₂
  refine ⟨⟨X 0 ^ 2 + (X 1 + X 2 + X 3) * X 0 + (X 1 * X 2 + X 1 * X 3 + X 2 * X 3), by
      dsimp only [g₁, g₂]; ring⟩, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    have h0 := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i = 0 then (0 : 𝔽) else 1)) hq
    simp [g₁] at h0
  · rintro ⟨q, hq⟩
    have h0 := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i = 0 then (0 : 𝔽) else 1)) hq
    simp [g₂] at h0

/-- **Shpilka (2007/2009) Lemma 11 `n = 2d` Boundary Witness (`shpilka09_lemma11_n_eq_2d_tight`):**
Over **every** field `𝔽`, the quadratic `ΣΠΣ(2, 2)` polynomial `f = x₀ x₁ + x₂ x₃` in `n = 4 = 2 d`
variables has **no** nonzero linear factor `linForm v ∣ f`, yet zeroing **every** coordinate
`k : Fin 4` (`linAlgHom (zeroCoordMap k) f`) introduces a nonzero linear factor!
This proves that the strict threshold `2 * d < n` in *Lemma 11*
(`shpilka09_lemma11_zero_var_no_linear_factors`) is exact. -/
theorem shpilka09_lemma11_n_eq_2d_tight :
    let f : MvPolynomial (Fin 4) 𝔽 := X 0 * X 1 + X 2 * X 3
    (∀ v : Fin 4 → 𝔽, v ≠ 0 → ¬ (linForm v ∣ f)) ∧
    (∀ k : Fin 4, ∃ v : Fin 4 → 𝔽, v ≠ 0 ∧ linForm v ∣ linAlgHom (zeroCoordMap k) f) := by
  intro f
  constructor
  · intro v hv ⟨q, hq⟩
    have hne_pt : ∀ p : Fin 4 → 𝔽,
        (∑ i : Fin 4, v i * p i = 0) → p 0 * p 1 + p 2 * p 3 = 1 → False := by
      intro p hp0 hp1
      have h1 := congrArg (MvPolynomial.eval p) hq
      have hlin : MvPolynomial.eval p (linForm v) = 0 := by
        simp [linForm, Fin.sum_univ_four] at hp0 ⊢
        exact hp0
      simp only [f, map_add, map_mul, MvPolynomial.eval_X, hlin, zero_mul] at h1
      exact one_ne_zero (hp1.symm.trans h1)
    by_cases h0 : v 0 ≠ 0
    · refine hne_pt ![-(v 2 + v 3) * (v 0)⁻¹, 0, 1, 1] ?_ (by simp)
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have : v 0 * (-(v 2 + v 3) * (v 0)⁻¹) = -(v 2 + v 3) := by
        rw [mul_comm (-(v 2 + v 3)), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      rw [this]; ring
    · by_cases h1 : v 1 ≠ 0
      · refine hne_pt ![0, -(v 2 + v 3) * (v 1)⁻¹, 1, 1] ?_ (by simp)
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have : v 1 * (-(v 2 + v 3) * (v 1)⁻¹) = -(v 2 + v 3) := by
          rw [mul_comm (-(v 2 + v 3)), ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
        rw [this]; ring
      · by_cases h2 : v 2 ≠ 0
        · refine hne_pt ![1, 1, -(v 0 + v 1) * (v 2)⁻¹, 0] ?_ (by simp)
          simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have : v 2 * (-(v 0 + v 1) * (v 2)⁻¹) = -(v 0 + v 1) := by
            rw [mul_comm (-(v 0 + v 1)), ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
          rw [this]; ring
        · have h3 : v 3 ≠ 0 := by
            intro h3'; apply hv; funext i; fin_cases i <;> tauto
          refine hne_pt ![1, 1, 0, -(v 0 + v 1) * (v 3)⁻¹] ?_ (by simp)
          simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have : v 3 * (-(v 0 + v 1) * (v 3)⁻¹) = -(v 0 + v 1) := by
            rw [mul_comm (-(v 0 + v 1)), ← mul_assoc, mul_inv_cancel₀ h3, one_mul]
          rw [this]; ring
  · intro k
    have hX : ∀ j : Fin 4, linForm (Pi.single j (1 : 𝔽)) = X j := by
      intro j; simp [linForm, Pi.single_apply]
    fin_cases k
    · refine ⟨Pi.single (2 : Fin 4) (1 : 𝔽),
        fun h => one_ne_zero (α := 𝔽) (by simpa using congrFun h (2 : Fin 4)), ⟨X (3 : Fin 4), ?_⟩⟩
      rw [hX (2 : Fin 4)]; simp [f, linAlgHom, zeroCoordMap, linForm, Fin.sum_univ_four]
    · refine ⟨Pi.single (2 : Fin 4) (1 : 𝔽),
        fun h => one_ne_zero (α := 𝔽) (by simpa using congrFun h (2 : Fin 4)), ⟨X (3 : Fin 4), ?_⟩⟩
      rw [hX (2 : Fin 4)]; simp [f, linAlgHom, zeroCoordMap, linForm, Fin.sum_univ_four]
    · refine ⟨Pi.single (0 : Fin 4) (1 : 𝔽),
        fun h => one_ne_zero (α := 𝔽) (by simpa using congrFun h (0 : Fin 4)), ⟨X (1 : Fin 4), ?_⟩⟩
      rw [hX (0 : Fin 4)]; simp [f, linAlgHom, zeroCoordMap, linForm, Fin.sum_univ_four]
    · refine ⟨Pi.single (0 : Fin 4) (1 : 𝔽),
        fun h => one_ne_zero (α := 𝔽) (by simpa using congrFun h (0 : Fin 4)), ⟨X (1 : Fin 4), ?_⟩⟩
      rw [hX (0 : Fin 4)]; simp [f, linAlgHom, zeroCoordMap, linForm, Fin.sum_univ_four]

/-- **Low-Rank `ΣΠΣ(2, 2)` Non-Uniqueness Witness (`shpilka09_low_rank_nonuniqueness_witness`):**
Over `ℚ`, `(x₀ + x₁)² + (x₀ - x₁)² = 2 x₀² + 2 x₁²` exhibits two genuinely distinct rank-2
`ΣΠΣ(2, 2)` circuits computing the same polynomial (neither gate of the first equals either gate
of the second), confirming that a rank lower bound in *Corollary 7*
(`shpilka09_cor7_sps2_uniqueness`) is essential. -/
theorem shpilka09_low_rank_nonuniqueness_witness :
    let a₀ : MvPolynomial (Fin 2) ℚ := (X 0 + X 1) ^ 2
    let a₁ : MvPolynomial (Fin 2) ℚ := (X 0 - X 1) ^ 2
    let b₀ : MvPolynomial (Fin 2) ℚ := 2 * X 0 ^ 2
    let b₁ : MvPolynomial (Fin 2) ℚ := 2 * X 1 ^ 2
    (a₀ + a₁ = b₀ + b₁) ∧ a₀ ≠ b₀ ∧ a₀ ≠ b₁ := by
  intro a₀ a₁ b₀ b₁
  refine ⟨by dsimp only [a₀, a₁, b₀, b₁]; ring, ?_, ?_⟩
  · intro h
    have h1 := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℚ)) h
    norm_num [a₀, b₀] at h1
  · intro h
    have h1 := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℚ)) h
    norm_num [a₀, b₁] at h1

end HighRankLiftingAndSharpness

end PNP.Shpilka09Depth3Reconstruct
