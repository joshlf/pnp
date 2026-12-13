/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ST12AmortizedShrinkAndSATTheorem
import PNP.CK14B2AffineCorrTheorem

/-!
# Seto–Tamaki (2012/2013) Affine-Extractor Average-Case Hardness (`Theorem 1.2`) & 0-BB Existence

Formalizes Section 4 of Kazuhisa Seto and Suguru Tamaki, *"A Satisfiability Algorithm and
Average-Case Hardness for Formulas over the Full Binary Basis"* (*ECCC TR12-071*, 2012,
`https://eccc.weizmann.ac.il/report/2012/071/`; *CCC 2012*, `doi:10.1109/ccc.2012.29`;
*Computational Complexity* 22(2):245–274, 2013, `doi:10.1007/s00037-013-0067-7`), with zero
black boxes and zero external axioms:

1. **Exact Disjoint Leaf Subcube Partition & Affine-System Coset Bias (`Section 1`):**
   - Proves exact disjoint decomposition of `{0, 1}^n` over `CompTree.leaves`
     (`sum_eq_sum_compTree_leaves`) and subcube cardinality `|C(p)| = 2 ^ |A|`
     (`subcube_card_eq_two_pow`).
   - Proves Rank–Nullity dimension lower bound `n ≤ subspaceDim (eqsSubspace eqs) + eqs.length`
     (`subspaceDim_eqsSubspace_ge`) without pivoting and exact coset correlation bound
     `|∑_{x ∈ S} walshSignF ℝ (xor c (f_ext x))| ≤ ε * |S|` for any `(d, ε)`-affine extractor.
2. **Case-0 Subcube (`Fact 4.4`), Case-1 Affine-Fiber (`Fact 4.5`), & `Theorem 1.2` (`Section 2`):**
   - Proves **`Fact 4.4`** (`st12_fact4_4_case0_subcube_corr`) for `Case 0` leaves
     (`4 * L(ψ) < 3 * |A|`) and **`Fact 4.5`** (`st12_fact4_5_case1_affine_corr`) for `Case 1`
     leaves (`4 * #MLin(ψ) < 3 * |A|`) via `mlinList`, `evalGivenMlin_eq_eval`, and Rank–Nullity.
   - Combines shallow leaves (`d(p) ≤ D` and `[ST12-E5b]` `d(p) ≤ D + β`) with
     `st12_deep_leaf_measure_bound` to establish universal **`Theorem 1.2`**
     (`st12_theorem1_2_affine_extractor_corr`, exponential real version, agreement-probability form,
     and direct `FMP82FullBasisFormulaCore.B2Form` version) parameterized over
     `GPT22DirectionalAffineExtractorCore.IsAffineExtractor`.
3. **Zero-Black-Box Probabilistic Affine-Extractor Existence (`[ST12-E6]`) & `CK14` Transcendence:**
   - Proves the `[ST12-E6]` rational MGF base `3125 / 3456 < 1` (`st12_e6_mgf_base_lt_one`) and
     full pure-rational exponential-error `(d, 2^{-s})`-affine-extractor existence
     (`st12_exists_affine_extractor_exp_err`), eliminating external extractor black boxes.
   - Derives unconditional strong average-case hardness against `c₀ · n`-size `B_2` formulas for
     **every** constant `c₀ ≥ 1` (`st12_theorem1_2_unconditional_hard_fn`) and explicitly contrasts
     with `CK14B2AffineCorrTheorem.ck14_thm4_8_b2_affine_extractor_corr`'s `s < 2.5 n` ceiling
     (`st12_transcends_ck14_25n_ceiling`, `[ST12-P2-E9]`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ST12AffineExtractorHardnessTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.FMP82FullBasisFormulaCore (B2Form)
open PNP.XORCommFourierSparsityCore (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv
  vecZMod_xor vecZMod_injective f2Dot f2Dot_xor_right vecXor_comm vecXor_cancel_right
  walshSignF walshSignF_xor boolSign)
open PNP.HHLAffineSubspaceFourierCore (LinearSubspace subspaceDim subspaceEmbed
  vecZMod_subspaceEmbed_mem subspaceEmbed_xor subspaceEmbed_injective
  mem_subspace_iff_exists_subspaceEmbed subspaceLinearEquiv)
open PNP.GPT22DirectionalAffineExtractorCore (affBias affBias_eq_avg IsAffineExtractor)
open PNP.CK14DTAndParityCorrTheorem (boolCorr boolCorr_eq_agreement_gap)
open PNP.CK14B2AffineCorrTheorem (eqsLinearMap eqsSubspace ck14_thm4_8_b2_affine_extractor_corr)
open PNP.ST12B2FormulaLinearNodeCore
open PNP.ST12B2FormulaLinearNodeCore.STForm
open PNP.ST12AmortizedShrinkAndSATTheorem

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

/-! ## Section 1: Disjoint Subcube Partition & General Affine-System Coset Correlation -/

/-- Decidable membership of `x : Assignment n` in the subcube defined by partial assignment `pref`. -/
def inSubcube {n : Nat} (pref : List (Fin n × Bool)) (x : Assignment n) : Bool :=
  pref.all fun p => x p.1 == p.2

/-- Characterization of `inSubcube pref x = true`. -/
theorem inSubcube_iff {n : Nat} (pref : List (Fin n × Bool)) (x : Assignment n) :
    inSubcube pref x = true ↔ ∀ p ∈ pref, x p.1 = p.2 := by
  simp [inSubcube, List.all_eq_true]

/-- If `x` lies in `C(pref)`, then `updateList x pref = x`. -/
theorem updateList_eq_self_of_inSubcube {n : Nat} (pref : List (Fin n × Bool)) (x : Assignment n)
    (hin : inSubcube pref x = true) : updateList x pref = x := by
  induction pref with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨i, b⟩
      rw [inSubcube_iff] at hin
      have hhd : x i = b := hin (i, b) List.mem_cons_self
      have htl : inSubcube tl x = true :=
        (inSubcube_iff tl x).mpr fun p hp => hin p (List.mem_cons_of_mem _ hp)
      dsimp only [updateList]
      rw [ih htl]
      funext j; dsimp only [updateAssign]
      split_ifs with hji
      · subst hji; exact hhd.symm
      · rfl

private theorem sum_eq_sum_leavesAux {n : Nat} (t : CompTree n) (g : Assignment n → ℝ) :
    ∀ (pref : List (Fin n × Bool)),
      ∑ x ∈ Finset.univ.filter (fun x => inSubcube pref x = true), g x =
        ((t.leavesAux pref).map fun e =>
          ∑ x ∈ Finset.univ.filter (fun x => inSubcube e.1 x = true), g x).sum := by
  induction t with
  | leaf lbl ψ s A =>
      intro pref; simp [CompTree.leavesAux]
  | branch lbl φ s A v l r ihl ihr =>
      intro pref
      simp only [CompTree.leavesAux, List.map_append, List.sum_append]
      rw [← ihl ((v, false) :: pref), ← ihr ((v, true) :: pref)]
      set S := Finset.univ.filter fun x : Assignment n => inSubcube pref x = true
      set S0 := Finset.univ.filter fun x : Assignment n => inSubcube ((v, false) :: pref) x = true
      set S1 := Finset.univ.filter fun x : Assignment n => inSubcube ((v, true) :: pref) x = true
      have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x hx0 hx1 => by
        have h0 := (inSubcube_iff _ x).mp (Finset.mem_filter.mp hx0).2 (v, false) List.mem_cons_self
        have h1 := (inSubcube_iff _ x).mp (Finset.mem_filter.mp hx1).2 (v, true) List.mem_cons_self
        rw [h0] at h1; cases h1
      have hunion : S0 ∪ S1 = S := by
        ext x; simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          inSubcube_iff, List.mem_cons, forall_eq_or_imp]
        cases x v <;> simp
      rw [← hunion, Finset.sum_union hdisj]

/-- **Exact Disjoint Leaf Subcube Decomposition (`sum_eq_sum_compTree_leaves`):**
Every real-valued sum over `{0, 1}^n` decomposes exactly as the sum over the leaf subcubes of `t`. -/
theorem sum_eq_sum_compTree_leaves {n : Nat} (t : CompTree n) (g : Assignment n → ℝ) :
    ∑ x : Assignment n, g x =
      (t.leaves.map fun e =>
        ∑ x ∈ Finset.univ.filter (fun x => inSubcube e.1 x = true), g x).sum := by
  have h := sum_eq_sum_leavesAux t g []
  have hu : (Finset.univ.filter fun x : Assignment n => inSubcube [] x = true) = Finset.univ := by
    ext x; simp [inSubcube]
  rw [hu] at h; exact h

/-- Cardinality of a duplicate-free partial-assignment subcube: `|C(pref)| = 2 ^ |A|`. -/
theorem subcube_card_eq_two_pow {n : Nat} (pref : List (Fin n × Bool))
    (hnd : (pref.map Prod.fst).Nodup) (A : Finset (Fin n))
    (hA : A = Finset.univ \ (pref.map Prod.fst).toFinset) :
    (Finset.univ.filter fun x : Assignment n => inSubcube pref x = true).card = 2 ^ A.card := by
  classical
  have hlookup : ∀ (l : List (Fin n × Bool)) (hndL : (l.map Prod.fst).Nodup)
      (x0 : Assignment n) (i : Fin n) (b : Bool),
      (i, b) ∈ l → updateList x0 l i = b := by
    intro l; induction l with
    | nil => intro _ _ _ _ h; cases h
    | cons hd tl ih =>
        rcases hd with ⟨j, c⟩
        intro hndL x0 i b hm
        simp only [List.map_cons, List.nodup_cons] at hndL
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        dsimp only [updateList, updateAssign]
        rcases hm with ⟨rfl, rfl⟩ | htl
        · simp
        · have hij : i ≠ j := fun hEq => hndL.1 (hEq ▸ List.mem_map.mpr ⟨(i, b), htl, rfl⟩)
          simp only [hij, ↓reduceIte]
          exact ih hndL.2 x0 i b htl
  have houtside : ∀ (l : List (Fin n × Bool)) (x0 : Assignment n) (i : Fin n),
      i ∉ l.map Prod.fst → updateList x0 l i = x0 i := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons hd tl ih =>
        rcases hd with ⟨j, c⟩; intro x0 i hni
        simp only [List.map_cons, List.mem_cons, not_or] at hni
        dsimp only [updateList, updateAssign]
        simp only [hni.1, ↓reduceIte]; exact ih x0 i hni.2
  have hbij : (Finset.univ.filter fun x : Assignment n => inSubcube pref x = true).card =
      Fintype.card (A → Bool) := by
    refine Finset.card_bij (fun x _ (a : A) => x a.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x1 hx1 x2 hx2 hEq
      funext i
      by_cases hiA : i ∈ A
      · exact congrFun hEq ⟨i, hiA⟩
      · have him : i ∈ pref.map Prod.fst := by
          rw [hA] at hiA; simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset,
            true_and, not_not] at hiA; exact hiA
        obtain ⟨⟨j, b⟩, hmem, hj⟩ := List.mem_map.mp him
        dsimp only at hj; subst hj
        have e1 := (inSubcube_iff pref x1).mp (Finset.mem_filter.mp hx1).2 (j, b) hmem
        have e2 := (inSubcube_iff pref x2).mp (Finset.mem_filter.mp hx2).2 (j, b) hmem
        rw [e1, e2]
    · intro u _
      let x0 : Assignment n := fun i => if h : i ∈ A then u ⟨i, h⟩ else false
      refine ⟨updateList x0 pref, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [inSubcube_iff]; intro ⟨i, b⟩ hm; exact hlookup pref hnd x0 i b hm
      · funext ⟨i, hiA⟩
        have hni : i ∉ pref.map Prod.fst := by
          rw [hA] at hiA; exact fun hm => (Finset.mem_sdiff.mp hiA).2 (List.mem_toFinset.mpr hm)
        rw [houtside pref x0 i hni]; simp [x0, hiA]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Convert a coordinate-fixing partial assignment `pref` to linear equations `(e_i, b)`. -/
def prefEqs {n : Nat} (pref : List (Fin n × Bool)) : List (Assignment n × Bool) :=
  pref.map fun p => (vecUnit n p.1, p.2)

/-- Membership predicate for a system of `𝔽₂`-linear equations `eqs`. -/
def eqsSat {n : Nat} (eqs : List (Assignment n × Bool)) (x : Assignment n) : Bool :=
  eqs.all fun p => f2Dot p.1 x == p.2

private theorem f2Dot_vecUnit_left {n : Nat} (i : Fin n) (x : Assignment n) :
    f2Dot (vecUnit n i) x = x i := by
  dsimp only [f2Dot]
  have hsum : vecZMod (vecUnit n i) ⬝ᵥ vecZMod x = vecZMod x i := by
    dsimp only [dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [vecZMod, vecUnit]
    · intro j _ hji; simp [vecZMod, vecUnit, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum]; dsimp only [vecZMod]; by_cases hxi : x i <;> simp [hxi]

/-- `prefEqs` encodes `inSubcube` identically. -/
theorem eqsSat_prefEqs_iff {n : Nat} (pref : List (Fin n × Bool)) (x : Assignment n) :
    eqsSat (prefEqs pref) x = true ↔ inSubcube pref x = true := by
  simp only [eqsSat, prefEqs, inSubcube, List.all_map, Function.comp_def, f2Dot_vecUnit_left]

/-- **Rank–Nullity Dimension Lower Bound (`subspaceDim_eqsSubspace_ge`):**
For ANY list of `r` linear equations over `𝔽₂^n` (without requiring linear independence),
`n ≤ subspaceDim (eqsSubspace eqs) + eqs.length`. -/
theorem subspaceDim_eqsSubspace_ge {n : Nat} (eqs : List (Assignment n × Bool)) :
    n ≤ subspaceDim (eqsSubspace eqs) + eqs.length := by
  have hsum := Submodule.finrank_quotient_add_finrank (eqsSubspace eqs)
  rw [Module.finrank_fin_fun] at hsum
  have hq : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ eqsSubspace eqs) =
      Module.finrank (ZMod 2) (LinearMap.range (eqsLinearMap eqs)) :=
    (eqsLinearMap eqs).quotKerEquivRange.finrank_eq
  have hle : Module.finrank (ZMod 2) (LinearMap.range (eqsLinearMap eqs)) ≤ eqs.length := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (eqsLinearMap eqs))
  dsimp only [subspaceDim]; omega

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 :=
  match z with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private theorem eqsSat_iff_mem_eqsSubspace {n : Nat} (eqs : List (Assignment n × Bool))
    {a0 : Assignment n} (ha0 : eqsSat eqs a0 = true) (x : Assignment n) :
    eqsSat eqs x = true ↔ vecZMod (vecXor x a0) ∈ eqsSubspace eqs := by
  have hall : ∀ y, eqsSat eqs y = true ↔ ∀ k : Fin eqs.length, f2Dot (eqs[k].1) y = eqs[k].2 := fun y => by
    simp only [eqsSat, List.all_eq_true, beq_iff_eq]
    exact ⟨fun h k => h eqs[k] (List.getElem_mem k.isLt), fun h p hp => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp; exact h ⟨k, hk⟩⟩
  have ha0_k := (hall a0).mp ha0
  rw [hall x]; dsimp only [eqsSubspace]; rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun k => ?_
  dsimp only [eqsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hz : vecZMod (eqs[k].1) ⬝ᵥ vecZMod (vecXor x a0) = 0 ↔ f2Dot (eqs[k].1) (vecXor x a0) = false := by
    dsimp only [f2Dot]
    constructor
    · intro h; rw [h]; decide
    · intro h; rcases zmod2_eq_zero_or_one (vecZMod (eqs[k].1) ⬝ᵥ vecZMod (vecXor x a0)) with h0 | h1
      · exact h0
      · rw [h1] at h; cases h
  rw [hz, f2Dot_xor_right, ha0_k k]
  cases f2Dot (eqs[k].1) x <;> cases eqs[k].2 <;> decide

/-- **General Affine-Coset Correlation Bound (`affineSystem_sum_abs_le`):**
If `S = {x | eqsSat eqs x = true}` has `d_ext ≤ subspaceDim (eqsSubspace eqs)` and `f_ext` is a
`(d_ext, ε)`-affine extractor (`0 ≤ ε`), then for any constant Boolean `c`,
`|∑_{x ∈ S} walshSignF ℝ (xor c (f_ext x))| ≤ ε * |S|`. -/
theorem affineSystem_sum_abs_le {n d_ext : Nat} {ε : ℚ} (_hε : 0 ≤ ε)
    (eqs : List (Assignment n × Bool)) (c : Bool) (f_ext : Assignment n → Bool)
    (hExt : IsAffineExtractor n d_ext ε f_ext)
    (hdim : d_ext ≤ subspaceDim (eqsSubspace eqs)) :
    let S := Finset.univ.filter fun x : Assignment n => eqsSat eqs x = true
    |∑ x ∈ S, walshSignF ℝ (xor c (f_ext x))| ≤ (ε : ℝ) * (S.card : ℝ) := by
  intro S
  by_cases hne : S.Nonempty
  · obtain ⟨a0, ha0⟩ := hne
    have ha0_sat : eqsSat eqs a0 = true := (Finset.mem_filter.mp ha0).2
    set V := eqsSubspace eqs
    have hin : ∀ u ∈ (Finset.univ : Finset (Assignment (subspaceDim V))),
        vecXor a0 (subspaceEmbed V u) ∈ S := fun u _ => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [eqsSat_iff_mem_eqsSubspace eqs ha0_sat, vecXor_comm a0 _, vecXor_cancel_right]
      exact vecZMod_subspaceEmbed_mem V u
    have hinj : ∀ u1 ∈ (Finset.univ : Finset (Assignment (subspaceDim V))),
        ∀ u2 ∈ (Finset.univ : Finset (Assignment (subspaceDim V))),
        vecXor a0 (subspaceEmbed V u1) = vecXor a0 (subspaceEmbed V u2) → u1 = u2 := by
      intro u1 _ u2 _ hEq
      have h' : subspaceEmbed V u1 = subspaceEmbed V u2 := by
        have h2 := congrArg (vecXor a0) hEq
        simpa [vecXor_comm, vecXor_cancel_right] using h2
      exact subspaceEmbed_injective V h'
    have hsurj : ∀ y ∈ S, ∃ u,
        ∃ (_ : u ∈ (Finset.univ : Finset (Assignment (subspaceDim V)))),
          vecXor a0 (subspaceEmbed V u) = y := by
      intro y hy
      have hmem : vecZMod (vecXor y a0) ∈ V :=
        (eqsSat_iff_mem_eqsSubspace eqs ha0_sat y).mp (Finset.mem_filter.mp hy).2
      obtain ⟨u, hu⟩ := (mem_subspace_iff_exists_subspaceEmbed V (vecXor y a0)).mp hmem
      exact ⟨u, Finset.mem_univ _, by rw [hu, vecXor_comm a0 _, vecXor_cancel_right]⟩
    have hcard : S.card = 2 ^ subspaceDim V := by
      have hbij := Finset.card_bij (fun u _ => vecXor a0 (subspaceEmbed V u)) hin hinj hsurj
      simpa [S] using hbij.symm
    have hsum_bij : ∑ x ∈ S, walshSignF ℝ (xor c (f_ext x)) =
        ∑ u : Assignment (subspaceDim V), walshSignF ℝ (xor c (f_ext (vecXor a0 (subspaceEmbed V u)))) :=
      (Finset.sum_bij (fun u _ => vecXor a0 (subspaceEmbed V u)) hin hinj hsurj (fun _ _ => rfl)).symm
    have hfact : ∑ u : Assignment (subspaceDim V),
          walshSignF ℝ (xor c (f_ext (vecXor a0 (subspaceEmbed V u)))) =
        walshSignF ℝ c * ∑ u : Assignment (subspaceDim V),
          boolSign ℝ f_ext (vecXor a0 (subspaceEmbed V u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => walshSignF_xor ℝ c (f_ext (vecXor a0 (subspaceEmbed V u)))
    have hbias_cast : ((affBias f_ext V a0 : ℚ) : ℝ) =
        (2 ^ subspaceDim V : ℝ)⁻¹ *
          ∑ u : Assignment (subspaceDim V), boolSign ℝ f_ext (vecXor a0 (subspaceEmbed V u)) := by
      rw [affBias_eq_avg]; push_cast; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [boolSign, walshSignF]; cases f_ext (vecXor a0 (subspaceEmbed V u)) <;> simp
    have h2ne : (2 ^ subspaceDim V : ℝ) ≠ 0 := by positivity
    have hsum_eq : ∑ x ∈ S, walshSignF ℝ (xor c (f_ext x)) =
        walshSignF ℝ c * (2 ^ subspaceDim V : ℝ) * ((affBias f_ext V a0 : ℚ) : ℝ) := by
      rw [hsum_bij, hfact, hbias_cast]; field_simp [h2ne]
    have hsign_abs : |walshSignF ℝ c| = 1 := by cases c <;> simp [walshSignF]
    have hbias_le : |((affBias f_ext V a0 : ℚ) : ℝ)| ≤ (ε : ℝ) := by
      exact_mod_cast hExt V a0 hdim
    rw [hsum_eq, abs_mul, abs_mul, hsign_abs, one_mul, abs_of_pos (by positivity), hcard,
      Nat.cast_pow, Nat.cast_ofNat]
    calc (2 ^ subspaceDim V : ℝ) * |((affBias f_ext V a0 : ℚ) : ℝ)|
        ≤ (2 ^ subspaceDim V : ℝ) * (ε : ℝ) := mul_le_mul_of_nonneg_left hbias_le (by positivity)
      _ = (ε : ℝ) * (2 ^ subspaceDim V : ℝ) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

/-! ## Section 2: `Fact 4.4`, `Fact 4.5`, & Universal Average-Case Hardness (`Theorem 1.2`) -/

/-- **Fact 4.4 (`st12_fact4_4_case0_subcube_corr`):**
On any `Case 0` leaf `(pref, .case0, ψ, A)` with `4 * L(ψ) < 3 * |A|`, partitioning `C(pref)` by
the `≤ 3 |A| / 4` active variables of `ψ` produces subcubes of dimension `≥ |A| / 4` on each of
which `φ` is constant, yielding `|∑_{x ∈ C(pref)} walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤ ε * |C(pref)|`
for any `(d_ext, ε)`-affine extractor with `d_ext ≤ |A| / 4`. -/
theorem st12_fact4_4_case0_subcube_corr {n d_ext : Nat} {ε : ℚ} (hε : 0 ≤ ε)
    (φ ψ : STForm n) (pref : List (Fin n × Bool)) (A : Finset (Fin n))
    (hnd : (pref.map Prod.fst).Nodup) (hA : A = Finset.univ \ (pref.map Prod.fst).toFinset)
    (hL34 : 4 * ψ.leafSize < 3 * A.card)
    (hev : ∀ x : Assignment n, ψ.eval x = φ.eval (updateList x pref))
    (f_ext : Assignment n → Bool) (hExt : IsAffineExtractor n d_ext ε f_ext)
    (hd : d_ext ≤ A.card / 4) :
    let C := Finset.univ.filter fun x : Assignment n => inSubcube pref x = true
    |∑ x ∈ C, walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤ (ε : ℝ) * (C.card : ℝ) := by
  classical
  intro C
  let vs := (List.finRange n).filter fun i => 0 < ψ.freq i
  have hvs_len : vs.length = ψ.vars.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext i; simp [vs, vars]
  have hpref_len : pref.length + A.card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pref.map Prod.fst).toFinset)
    rw [← hA, List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_univ, Fintype.card_fin] at h1
    omega
  let proj : Assignment n → (Fin vs.length → Bool) := fun x k => x vs[k]
  have hfib := Finset.sum_fiberwise (s := C) (g := proj)
    (f := fun x => walshSignF ℝ (xor (φ.eval x) (f_ext x)))
  have hfib_card := Finset.sum_fiberwise (s := C) (g := proj) (f := fun _ => (1 : ℝ))
  have hbound_u : ∀ u : Fin vs.length → Bool,
      |∑ x ∈ C.filter (fun x => proj x = u), walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤
        (ε : ℝ) * ((C.filter (fun x => proj x = u)).card : ℝ) := by
    intro u
    let eqs_u : List (Assignment n × Bool) :=
      prefEqs pref ++ List.ofFn fun k : Fin vs.length => (vecUnit n vs[k], u k)
    have hS_eq : C.filter (fun x => proj x = u) =
        Finset.univ.filter fun x : Assignment n => eqsSat eqs_u x = true := by
      ext x
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, eqsSat, eqs_u, List.all_append,
        Bool.and_eq_true]
      have hp := eqsSat_prefEqs_iff pref x; dsimp only [eqsSat] at hp
      rw [← hp]
      refine and_congr_right fun _ => ?_
      simp only [List.all_eq_true, List.mem_ofFn, beq_iff_eq, forall_exists_index, forall_apply_eq_imp_iff,
        f2Dot_vecUnit_left, funext_iff, proj]
    have hdim : d_ext ≤ subspaceDim (eqsSubspace eqs_u) := by
      have hrn := subspaceDim_eqsSubspace_ge eqs_u
      have hlen : eqs_u.length = pref.length + vs.length := by simp [eqs_u, prefEqs]
      have hvl : ψ.vars.card ≤ ψ.leafSize := card_vars_le_leafSize ψ
      rw [hlen, hvs_len] at hrn; omega
    let x_u : Assignment n := fun i =>
      match (List.finRange vs.length).find? fun k => decide (vs[k] = i) with
      | some k => u k
      | none => false
    have hconst : ∀ x ∈ C.filter (fun x => proj x = u), φ.eval x = ψ.eval x_u := fun x hx => by
      obtain ⟨hxC, hxu⟩ := Finset.mem_filter.mp hx
      have hx_in : inSubcube pref x = true := (Finset.mem_filter.mp hxC).2
      have hev_x : φ.eval x = ψ.eval x := by rw [hev x, updateList_eq_self_of_inSubcube pref x hx_in]
      rw [hev_x]
      refine eval_eq_of_eq_on_vars ψ fun i hi => ?_
      have hivs : i ∈ vs := by simp [vs, mem_vars.mp hi]
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hivs
      dsimp only [x_u]
      cases hf : (List.finRange vs.length).find? fun j => decide (vs[j] = i) with
      | none =>
          have hn := List.find?_eq_none.mp hf ⟨k, hk⟩ (List.mem_finRange _)
          simp [hvk] at hn
      | some j =>
          have hj := List.find?_some hf; simp only [decide_eq_true_eq] at hj
          have hxj := congrFun hxu j
          dsimp only [proj] at hxj; rw [hj] at hxj; exact hxj
    have hcongr : ∑ x ∈ C.filter (fun x => proj x = u), walshSignF ℝ (xor (φ.eval x) (f_ext x)) =
        ∑ x ∈ Finset.univ.filter (fun x => eqsSat eqs_u x = true),
          walshSignF ℝ (xor (ψ.eval x_u) (f_ext x)) := by
      rw [← hS_eq]
      exact Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
    rw [hcongr, hS_eq]
    exact affineSystem_sum_abs_le hε eqs_u (ψ.eval x_u) f_ext hExt hdim
  calc |∑ x ∈ C, walshSignF ℝ (xor (φ.eval x) (f_ext x))|
      = |∑ u, ∑ x ∈ C.filter (fun x => proj x = u),
          walshSignF ℝ (xor (φ.eval x) (f_ext x))| := by rw [← hfib]
    _ ≤ ∑ u, |∑ x ∈ C.filter (fun x => proj x = u),
          walshSignF ℝ (xor (φ.eval x) (f_ext x))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, (ε : ℝ) * ((C.filter (fun x => proj x = u)).card : ℝ) :=
        Finset.sum_le_sum fun u _ => hbound_u u
    _ = (ε : ℝ) * ∑ u, ((C.filter (fun x => proj x = u)).card : ℝ) := by
        rw [Finset.mul_sum]
    _ = (ε : ℝ) * (C.card : ℝ) := by
        congr 1; simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hfib_card

/-- **Fact 4.5 (`st12_fact4_5_case1_affine_corr`):**
On any `Case 1` leaf `(pref, .case1, ψ, A)` with `4 * #MLin(ψ) < 3 * |A|`, partitioning `C(pref)`
by the `𝔽₂`-linear evaluation vector of all maximal linear nodes `mlinList ψ` yields disjoint
affine cosets of dimension `≥ |A| - #MLin(ψ) ≥ |A| / 4` on each of which `φ` is constant, giving
`|∑_{x ∈ C(pref)} walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤ ε * |C(pref)|`
for any `(d_ext, ε)`-affine extractor with `d_ext ≤ |A| / 4`. -/
theorem st12_fact4_5_case1_affine_corr {n d_ext : Nat} {ε : ℚ} (hε : 0 ≤ ε)
    (φ ψ : STForm n) (pref : List (Fin n × Bool)) (A : Finset (Fin n))
    (hnd : (pref.map Prod.fst).Nodup) (hA : A = Finset.univ \ (pref.map Prod.fst).toFinset)
    (hM34 : 4 * ψ.mlinCount < 3 * A.card)
    (hev : ∀ x : Assignment n, ψ.eval x = φ.eval (updateList x pref))
    (f_ext : Assignment n → Bool) (hExt : IsAffineExtractor n d_ext ε f_ext)
    (hd : d_ext ≤ A.card / 4) :
    let C := Finset.univ.filter fun x : Assignment n => inSubcube pref x = true
    |∑ x ∈ C, walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤ (ε : ℝ) * (C.card : ℝ) := by
  classical
  intro C
  let ms := mlinList ψ
  have hms_len : ms.length = ψ.mlinCount := by simp [ms, mlinList, mlinCount]
  have hms_lin : ∀ k : Fin ms.length, ms[k].isLinear = true := fun k => by
    have hm : ms[k] ∈ mlinList ψ := List.getElem_mem k.isLt
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    rw [← heq]; exact mlinTagged_all_linear .root ψ e he
  have hpref_len : pref.length + A.card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pref.map Prod.fst).toFinset)
    rw [← hA, List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_univ, Fintype.card_fin] at h1
    omega
  let ev : Assignment n → (Fin ms.length → Bool) := fun x k => ms[k].eval x
  have hfib := Finset.sum_fiberwise (s := C) (g := ev)
    (f := fun x => walshSignF ℝ (xor (φ.eval x) (f_ext x)))
  have hfib_card := Finset.sum_fiberwise (s := C) (g := ev) (f := fun _ => (1 : ℝ))
  have hbound_u : ∀ u : Fin ms.length → Bool,
      |∑ x ∈ C.filter (fun x => ev x = u), walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤
        (ε : ℝ) * ((C.filter (fun x => ev x = u)).card : ℝ) := by
    intro u
    let eqs_u : List (Assignment n × Bool) :=
      prefEqs pref ++ List.ofFn fun k : Fin ms.length => (linVec ms[k], xor (linConst ms[k]) (u k))
    have hS_eq : C.filter (fun x => ev x = u) =
        Finset.univ.filter fun x : Assignment n => eqsSat eqs_u x = true := by
      ext x
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, eqsSat, eqs_u, List.all_append,
        Bool.and_eq_true]
      have hp := eqsSat_prefEqs_iff pref x; dsimp only [eqsSat] at hp
      rw [← hp]
      refine and_congr_right fun _ => ?_
      simp only [List.all_eq_true, List.mem_ofFn, beq_iff_eq, forall_exists_index, forall_apply_eq_imp_iff,
        funext_iff, ev]
      refine forall_congr' fun k => ?_
      rw [eval_of_isLinear (hms_lin k) x]
      cases linConst ms[k] <;> cases f2Dot (linVec ms[k]) x <;> cases u k <;> decide
    have hdim : d_ext ≤ subspaceDim (eqsSubspace eqs_u) := by
      have hrn := subspaceDim_eqsSubspace_ge eqs_u
      have hlen : eqs_u.length = pref.length + ms.length := by simp [eqs_u, prefEqs]
      rw [hlen, hms_len] at hrn; omega
    let c_u : Bool := evalGivenMlin ψ (List.ofFn u)
    have hconst : ∀ x ∈ C.filter (fun x => ev x = u), φ.eval x = c_u := fun x hx => by
      obtain ⟨hxC, hxu⟩ := Finset.mem_filter.mp hx
      have hx_in : inSubcube pref x = true := (Finset.mem_filter.mp hxC).2
      have hev_x : φ.eval x = ψ.eval x := by rw [hev x, updateList_eq_self_of_inSubcube pref x hx_in]
      rw [hev_x, ← evalGivenMlin_eq_eval ψ x]
      dsimp only [c_u]
      congr 1
      refine List.ext_getElem (by simp [ms]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
      exact congrFun hxu ⟨i, by simpa [ms] using hi1⟩
    have hcongr : ∑ x ∈ C.filter (fun x => ev x = u), walshSignF ℝ (xor (φ.eval x) (f_ext x)) =
        ∑ x ∈ Finset.univ.filter (fun x => eqsSat eqs_u x = true),
          walshSignF ℝ (xor c_u (f_ext x)) := by
      rw [← hS_eq]
      exact Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
    rw [hcongr, hS_eq]
    exact affineSystem_sum_abs_le hε eqs_u c_u f_ext hExt hdim
  calc |∑ x ∈ C, walshSignF ℝ (xor (φ.eval x) (f_ext x))|
      = |∑ u, ∑ x ∈ C.filter (fun x => ev x = u),
          walshSignF ℝ (xor (φ.eval x) (f_ext x))| := by rw [← hfib]
    _ ≤ ∑ u, |∑ x ∈ C.filter (fun x => ev x = u),
          walshSignF ℝ (xor (φ.eval x) (f_ext x))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, (ε : ℝ) * ((C.filter (fun x => ev x = u)).card : ℝ) :=
        Finset.sum_le_sum fun u _ => hbound_u u
    _ = (ε : ℝ) * ∑ u, ((C.filter (fun x => ev x = u)).card : ℝ) := by
        rw [Finset.mul_sum]
    _ = (ε : ℝ) * (C.card : ℝ) := by
        congr 1; simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hfib_card

private theorem list_sum_abs_le_real {α : Type} (xs : List α) (f : α → ℝ) :
    |(xs.map f).sum| ≤ (xs.map fun a => |f a|).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private theorem list_sum_le_sum_real {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem list_sum_add_real {α : Type} (xs : List α) (f g : α → ℝ) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_mul_left_real {α : Type} (xs : List α) (c : ℝ) (f : α → ℝ) :
    (xs.map fun a => c * f a).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Theorem 1.2 (`st12_theorem1_2_affine_extractor_corr`, Universal `STForm` Average-Case Hardness):**
For every `c0 ≥ 1`, `n` satisfying `3 * (8 * c0) ≤ st12Alpha c0 * n`, every `φ : STForm n` with
`L(φ) ≤ c0 * n`, and every `(d_ext, ε)`-affine extractor `f_ext` (`0 ≤ ε`) with extraction
dimension `d_ext ≤ (n - (D + β)) / 4` (covering the full `[ST12-E5b]` `d(p) ≤ D + β` cutoff):
`boolCorr φ.eval f_ext ≤ ε + J / 2 ^ (B / 18)`. -/
theorem st12_theorem1_2_affine_extractor_corr {n c0 d_ext : Nat} {ε : ℚ} (hc0 : 1 ≤ c0)
    (hε : 0 ≤ ε) (φ : STForm n) (hcap : (φ.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ))
    (hn : 3 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ))
    (f_ext : Assignment n → Bool) (hExt : IsAffineExtractor n d_ext ε f_ext)
    (hd : d_ext ≤ (n - (st12Depth (st12Alpha c0) (8 * c0) n + 8 * c0)) / 4) :
    let α := st12Alpha c0
    let β := 8 * c0
    let B := st12BlockSize α β n
    let J := st12NumBlocks α β n
    boolCorr φ.eval f_ext ≤ (ε : ℝ) + (J : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ) := by
  classical
  intro α β B J
  set D := st12Depth α β n
  set t := buildCompTree φ
  obtain ⟨hv, hrem, hev_root, _, _⟩ := valid_buildCompTree hc0 φ hcap
  have hα0 : 0 < α := by
    have hδ0 : 0 < st12Delta c0 := by dsimp only [st12Delta]; positivity
    dsimp only [α, st12Alpha]; positivity
  have hα4 : α ≤ 1 / 4 := by
    have hδ2 : st12Delta c0 ≤ 1 / 2 := by
      dsimp only [st12Delta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hc1 : (1 : ℚ) ≤ (c0 : ℚ) := by exact_mod_cast hc0
      linarith
    have hδ0 : 0 ≤ st12Delta c0 := by dsimp only [st12Delta]; positivity
    have he1 : 1 ≤ 3 * (8 * c0) * (8 * c0 ^ 2) := by nlinarith
    have hpow : (st12Delta c0) ^ (3 * (8 * c0) * (8 * c0 ^ 2)) ≤ 1 / 2 :=
      (pow_le_pow_left₀ hδ0 hδ2 _).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) he1).trans (by rw [pow_one]))
    dsimp only [α, st12Alpha]; linarith
  obtain ⟨_, _, _, _, hDn, hnD_ge, _, _, _⟩ := st12_block_params_valid hα0 hα4 (by omega) hn
  have hdeep := (st12_deep_leaf_measure_bound hc0 φ hcap hn).2
  have hn_sub_ge : 2 * β ≤ n - D := by
    have hq : ((3 * β : Nat) : ℚ) ≤ ((n - D : Nat) : ℚ) := by push_cast; linarith
    have hnat : 3 * β ≤ n - D := by exact_mod_cast hq
    omega
  have hpart := sum_eq_sum_compTree_leaves t (fun x => walshSignF ℝ (xor (φ.eval x) (f_ext x)))
  have hleaf_bd : ∀ e ∈ t.leaves,
      |∑ x ∈ Finset.univ.filter (fun x => inSubcube e.1 x = true),
          walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤
        (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => inSubcube e.1 x = true)).card : ℝ) +
          if D + β < e.1.length then ((2 ^ e.2.2.2.card : Nat) : ℝ) else 0 := by
    intro e he
    rcases e with ⟨pref, lbl, ψ, A⟩
    obtain ⟨hnd, _, hA_eq, _, _, hev_leaf, hcase⟩ := hv.leavesSpec pref lbl ψ A he
    rw [hrem] at hA_eq
    have hcard := subcube_card_eq_two_pow pref hnd A hA_eq
    have hpref_len : pref.length + A.card = n := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pref.map Prod.fst).toFinset)
      rw [← hA_eq, List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_univ, Fintype.card_fin] at h1
      omega
    by_cases hdeep_e : D + β < pref.length
    · simp only [hdeep_e, ↓reduceIte]
      have htri : |∑ x ∈ Finset.univ.filter (fun x => inSubcube pref x = true),
            walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤
          ((Finset.univ.filter (fun x : Assignment n => inSubcube pref x = true)).card : ℝ) := by
        calc |∑ x ∈ Finset.univ.filter (fun x => inSubcube pref x = true),
                walshSignF ℝ (xor (φ.eval x) (f_ext x))|
            ≤ ∑ x ∈ Finset.univ.filter (fun x => inSubcube pref x = true),
                |walshSignF ℝ (xor (φ.eval x) (f_ext x))| := Finset.abs_sum_le_sum_abs _ _
          _ = ((Finset.univ.filter (fun x : Assignment n => inSubcube pref x = true)).card : ℝ) := by
              have h1 : ∀ x : Assignment n, |walshSignF ℝ (xor (φ.eval x) (f_ext x))| = 1 :=
                fun x => by cases xor (φ.eval x) (f_ext x) <;> simp [walshSignF]
              rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard] at htri ⊢
      have hε_nn : 0 ≤ (ε : ℝ) * ((2 ^ A.card : Nat) : ℝ) :=
        mul_nonneg (by exact_mod_cast hε) (Nat.cast_nonneg _)
      linarith
    · simp only [hdeep_e, ↓reduceIte, add_zero]
      have hA_ge : n - (D + β) ≤ A.card := by omega
      have hA_ge2 : 2 ≤ A.card := by omega
      have hdA : d_ext ≤ A.card / 4 := hd.trans (Nat.div_le_div_right hA_ge)
      have hev' : ∀ x : Assignment n, ψ.eval x = φ.eval (updateList x pref) :=
        fun x => (hev_leaf x).trans (hev_root _)
      rcases hcase with ⟨rfl, hA1⟩ | ⟨rfl, hL34⟩ | ⟨rfl, hM34⟩
      · omega
      · exact st12_fact4_4_case0_subcube_corr hε φ ψ pref A hnd hA_eq hL34 hev' f_ext hExt hdA
      · exact st12_fact4_5_case1_affine_corr hε φ ψ pref A hnd hA_eq hM34 hev' f_ext hExt hdA
  have hcards_sum : (t.leaves.map fun e =>
        ((Finset.univ.filter (fun x : Assignment n => inSubcube e.1 x = true)).card : ℝ)).sum =
      (2 ^ n : ℝ) := by
    have h1 := sum_eq_sum_compTree_leaves t (fun _ => (1 : ℝ))
    have hu : ∑ _x : Assignment n, (1 : ℝ) = (2 ^ n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment,
        nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [hu] at h1
    rw [h1]; congr 1; refine List.map_congr_left fun e _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_one]
  set deepSum : Nat :=
    ((t.leaves.filter fun e => D + β < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum
  have hdeep_eq : (t.leaves.map fun e =>
        if D + β < e.1.length then ((2 ^ e.2.2.2.card : Nat) : ℝ) else 0).sum =
      (deepSum : ℝ) := by
    have haux : ∀ (l : List (List (Fin n × Bool) × STCaseLabel × STForm n × Finset (Fin n))),
        (l.map fun e => if D + β < e.1.length then ((2 ^ e.2.2.2.card : Nat) : ℝ) else 0).sum =
          ((((l.filter fun e => D + β < e.1.length).map fun e => 2 ^ e.2.2.2.card).sum : Nat) : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons hd tl iht =>
          by_cases h : D + β < hd.1.length <;>
            simp only [List.map_cons, List.sum_cons, List.filter_cons, h, ↓reduceIte,
              decide_true, decide_false, Bool.false_eq_true, zero_add, Nat.cast_add, iht]
    exact haux t.leaves
  have hdeep_r : (deepSum : ℝ) ≤
      (J : ℝ) * (2 ^ n : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ (B / 18) : Nat) : ℝ))]
    have hcast : ((deepSum * 2 ^ (B / 18) : Nat) : ℝ) ≤ ((J * 2 ^ n : Nat) : ℝ) :=
      Nat.cast_le.mpr hdeep
    rw [Nat.cast_mul] at hcast
    have hrhs : ((J * 2 ^ n : Nat) : ℝ) = (J : ℝ) * (2 ^ n : ℝ) := by push_cast; rfl
    rwa [hrhs] at hcast
  have hsum_abs : |∑ x : Assignment n, walshSignF ℝ (xor (φ.eval x) (f_ext x))| ≤
      (ε : ℝ) * (2 ^ n : ℝ) + (J : ℝ) * (2 ^ n : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ) := by
    calc |∑ x : Assignment n, walshSignF ℝ (xor (φ.eval x) (f_ext x))|
        = |(t.leaves.map fun e => ∑ x ∈ Finset.univ.filter (fun x => inSubcube e.1 x = true),
            walshSignF ℝ (xor (φ.eval x) (f_ext x))).sum| := by rw [hpart]
      _ ≤ (t.leaves.map fun e => |∑ x ∈ Finset.univ.filter (fun x => inSubcube e.1 x = true),
            walshSignF ℝ (xor (φ.eval x) (f_ext x))|).sum := list_sum_abs_le_real _ _
      _ ≤ (t.leaves.map fun e =>
            (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => inSubcube e.1 x = true)).card : ℝ) +
              if D + β < e.1.length then ((2 ^ e.2.2.2.card : Nat) : ℝ) else 0).sum :=
          list_sum_le_sum_real _ _ _ hleaf_bd
      _ = (ε : ℝ) * (2 ^ n : ℝ) + (deepSum : ℝ) := by
          rw [list_sum_add_real, list_sum_mul_left_real, hcards_sum, hdeep_eq]
      _ ≤ (ε : ℝ) * (2 ^ n : ℝ) + (J : ℝ) * (2 ^ n : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ) :=
          add_le_add le_rfl hdeep_r
  dsimp only [boolCorr]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ)⁻¹)]
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  calc (2 ^ n : ℝ)⁻¹ * |∑ x : Assignment n, walshSignF ℝ (xor (φ.eval x) (f_ext x))|
      ≤ (2 ^ n : ℝ)⁻¹ * ((ε : ℝ) * (2 ^ n : ℝ) + (J : ℝ) * (2 ^ n : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = (ε : ℝ) + (J : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ) := by field_simp [h2n]

/-- **Theorem 1.2 (`st12_theorem1_2_b2form_affine_extractor_corr`, Direct `B2Form` & Agreement Form):**
For every `c0 ≥ 1`, every `F : B2Form n` of leaf size `≤ c0 * n`, and every `(d_ext, ε)`-affine
extractor `f_ext` with `d_ext ≤ (n - (D + β)) / 4`, both the correlation `boolCorr F.eval f_ext`
and agreement probability `Pr[F x = f_ext x]` obey the Seto–Tamaki exponential upper bound. -/
theorem st12_theorem1_2_b2form_affine_extractor_corr {n c0 d_ext : Nat} {ε : ℚ} (hc0 : 1 ≤ c0)
    (hε : 0 ≤ ε) (F : B2Form n) (hcap : (F.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ))
    (hn : 3 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ))
    (f_ext : Assignment n → Bool) (hExt : IsAffineExtractor n d_ext ε f_ext)
    (hd : d_ext ≤ (n - (st12Depth (st12Alpha c0) (8 * c0) n + 8 * c0)) / 4) :
    let α := st12Alpha c0
    let β := 8 * c0
    let B := st12BlockSize α β n
    let J := st12NumBlocks α β n
    let bound : ℝ := (ε : ℝ) + (J : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ)
    boolCorr F.eval f_ext ≤ bound ∧
    (2 ^ n : ℝ)⁻¹ * ((Finset.univ.filter fun x : Assignment n => decide (F.eval x = f_ext x)).card : ℝ) ≤
      1 / 2 + bound / 2 := by
  intro α β B J bound
  obtain ⟨hev, hls, _⟩ := st12_fact2_1_b2_to_st F
  have hcorr : boolCorr F.eval f_ext ≤ bound := by
    rw [PNP.CK14DTAndParityCorrTheorem.boolCorr_congr_left (fun x => (hev x).symm)]
    exact st12_theorem1_2_affine_extractor_corr hc0 hε (ofB2Form F)
      ((Nat.cast_le.mpr hls).trans hcap) hn f_ext hExt hd
  refine ⟨hcorr, ?_⟩
  rw [boolCorr_eq_agreement_gap] at hcorr
  have h1 := (abs_le.mp hcorr).2
  linarith

/-! ## Section 3: 0-BB Probabilistic Affine-Extractor Existence (`[ST12-E6]`) & `CK14` Transcendence -/

/-- **`[ST12-E6]` Exact Rational MGF Base Witness (`st12_e6_mgf_base_lt_one`):**
At error `ε = 1 / 5` and tilt `p = 3 / 5`, the exact pure-rational Chernoff MGF base is
`(5 / 4)^5 / (3 / 2)^3 = 3125 / 3456 < 1`. -/
theorem st12_e6_mgf_base_lt_one :
    ((5 / 4 : ℚ) ^ 5) / ((3 / 2 : ℚ) ^ 3) = 3125 / 3456 ∧ (3125 / 3456 : ℚ) < 1 := by
  norm_num

/-- Linear span of a `d`-tuple of vectors in `𝔽₂^n`. -/
def spanTuple {n d : Nat} (B : Fin d → Assignment n) : LinearSubspace n :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin d => vecZMod (B i))

private theorem exists_spanTuple_eq {n d : Nat} (V : LinearSubspace n) (hdim : subspaceDim V = d) :
    ∃ B : Fin d → Assignment n, spanTuple B = V := by
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofFinrankEq (Fin d → ZMod 2) V (by rw [Module.finrank_fin_fun]; exact hdim.symm)
  let B : Fin d → Assignment n := fun i => zmodToVec (e (vecZMod (vecUnit d i))).1
  refine ⟨B, le_antisymm ?_ ?_⟩
  · rw [spanTuple, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only [B]; rw [vecZMod_zmodToVec]; exact (e (vecZMod (vecUnit d i))).2
  · intro v hv
    let u : Fin d → ZMod 2 := e.symm ⟨v, hv⟩
    have huv : (e u).1 = v := by simp [u]
    have hu_exp : u = ∑ i : Fin d, u i • vecZMod (vecUnit d i) := by
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [vecZMod, vecUnit]
      · intro i _ hij; simp [vecZMod, vecUnit, hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hv_exp : v = ∑ i : Fin d, u i • vecZMod (B i) := by
      conv_lhs => rw [← huv, hu_exp]
      rw [map_sum]
      simp only [Submodule.coe_sum, map_smul, Submodule.coe_smul_of_tower]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [B]; rw [vecZMod_zmodToVec]
    rw [hv_exp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)

private theorem isAffineExtractor_of_exact_dim {n d : Nat} {ε : ℚ} {f : Assignment n → Bool}
    (h : ∀ (V : LinearSubspace n) (a : Assignment n), subspaceDim V = d → |affBias f V a| ≤ ε) :
    IsAffineExtractor n d ε f := by
  intro V a hdk
  set k := subspaceDim V
  let embL : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun u i => if hi : i.val < d then u ⟨i.val, hi⟩ else 0
      map_add' := fun u1 u2 => by funext i; by_cases hi : i.val < d <;> simp [hi]
      map_smul' := fun c u => by funext i; by_cases hi : i.val < d <;> simp [hi] }
  have hembL_inj : Function.Injective embL := fun u1 u2 hEq => by
    funext j
    have hj := congrFun hEq ⟨j.val, lt_of_lt_of_le j.isLt hdk⟩
    simpa [embL, j.isLt] using hj
  let phi : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    V.subtype.comp ((subspaceLinearEquiv V).toLinearMap.comp embL)
  have hphi_inj : Function.Injective phi :=
    Subtype.val_injective.comp ((subspaceLinearEquiv V).injective.comp hembL_inj)
  set W : LinearSubspace n := LinearMap.range phi
  have hW_dim : subspaceDim W = d := by
    dsimp only [subspaceDim, W]
    rw [(LinearEquiv.ofInjective phi hphi_inj).symm.finrank_eq, Module.finrank_fin_fun]
  let padL : Assignment d → Assignment k := fun u i => if hi : i.val < d then u ⟨i.val, hi⟩ else false
  let padR : Assignment (k - d) → Assignment k :=
    fun v i => if hi : i.val < d then false else v ⟨i.val - d, by omega⟩
  have hW_coset : ∀ (v : Assignment (k - d)),
      ∑ u : Assignment d, boolSign ℚ f (vecXor a (subspaceEmbed V (vecXor (padL u) (padR v)))) =
        (2 ^ d : ℚ) * affBias f W (vecXor a (subspaceEmbed V (padR v))) := by
    intro v
    set a' := vecXor a (subspaceEmbed V (padR v))
    have hW_eq : ∀ u : Assignment d, vecZMod (subspaceEmbed V (padL u)) = phi (vecZMod u) := fun u => by
      dsimp only [subspaceEmbed, phi, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype]
      rw [vecZMod_zmodToVec]; congr 2
      funext i; dsimp only [embL, LinearMap.coe_mk, AddHom.coe_mk, padL]
      split_ifs with hi <;> simp [vecZMod, hi]
    have hbij : ∑ u : Assignment d, boolSign ℚ f (vecXor a' (subspaceEmbed V (padL u))) =
        ∑ w : Assignment (subspaceDim W), boolSign ℚ f (vecXor a' (subspaceEmbed W w)) := by
      refine Fintype.sum_bijective
        (fun u => zmodToVec ((subspaceLinearEquiv W).symm ⟨phi (vecZMod u), ⟨vecZMod u, rfl⟩⟩))
        ⟨?_, ?_⟩ _ _ fun u => ?_
      · intro u1 u2 hEq
        have hz := congrArg vecZMod hEq
        rw [vecZMod_zmodToVec, vecZMod_zmodToVec] at hz
        have h1 := (subspaceLinearEquiv W).symm.injective hz
        have h2 : phi (vecZMod u1) = phi (vecZMod u2) :=
          congrArg (Subtype.val : W → Fin n → ZMod 2) h1
        exact vecZMod_injective _ (hphi_inj h2)
      · intro w
        obtain ⟨u_z, hu_z⟩ := (subspaceLinearEquiv W (vecZMod w)).2
        refine ⟨zmodToVec u_z, ?_⟩
        apply vecZMod_injective
        rw [vecZMod_zmodToVec, vecZMod_zmodToVec]
        have hsub : (⟨phi u_z, ⟨u_z, rfl⟩⟩ : W) = subspaceLinearEquiv W (vecZMod w) :=
          Subtype.ext hu_z
        rw [hsub, LinearEquiv.symm_apply_apply]
      · congr 2
        apply vecZMod_injective
        rw [hW_eq u]; dsimp only [subspaceEmbed]
        rw [vecZMod_zmodToVec, vecZMod_zmodToVec, LinearEquiv.apply_symm_apply]
    have hsplit_u : ∀ u : Assignment d,
        vecXor a (subspaceEmbed V (vecXor (padL u) (padR v))) =
          vecXor a' (subspaceEmbed V (padL u)) := fun u => by
      dsimp only [a']
      rw [subspaceEmbed_xor]
      funext j; simp [vecXor]; cases a j <;> cases subspaceEmbed V (padL u) j <;>
        cases subspaceEmbed V (padR v) j <;> decide
    simp_rw [hsplit_u, hbij]
    rw [affBias_eq_avg]
    have hpowW : (2 ^ subspaceDim W : ℚ) = (2 ^ d : ℚ) := by rw [hW_dim]
    have h2d : (2 ^ d : ℚ) ≠ 0 := by positivity
    rw [hpowW]; field_simp [h2d]
  let eqvK : Assignment k ≃ Assignment d × Assignment (k - d) :=
    { toFun := fun w => (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hdk⟩,
        fun j => w ⟨d + j.val, by omega⟩)
      invFun := fun p => vecXor (padL p.1) (padR p.2)
      left_inv := fun w => by
        funext i; dsimp only [vecXor, padL, padR]
        by_cases hi : i.val < d
        · simp [hi]
        · simp only [hi, ↓reduceDIte, Bool.false_xor]
          congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun p => by
        ext i
        · simp [vecXor, padL, padR, i.isLt]
        · simp [vecXor, padL, padR, show ¬ d + i.val < d by omega] }
  have hsum_split : ∑ w : Assignment k, boolSign ℚ f (vecXor a (subspaceEmbed V w)) =
      (2 ^ d : ℚ) * ∑ v : Assignment (k - d), affBias f W (vecXor a (subspaceEmbed V (padR v))) := by
    rw [Fintype.sum_equiv eqvK _ (fun p => boolSign ℚ f (vecXor a (subspaceEmbed V (vecXor (padL p.1) (padR p.2)))))
      (fun w => congrArg (fun z => boolSign ℚ f (vecXor a (subspaceEmbed V z))) (eqvK.left_inv w).symm)]
    rw [Fintype.sum_prod_type_right]
    simp_rw [hW_coset, ← Finset.mul_sum]
  rw [affBias_eq_avg, hsum_split]
  have hpowk : (2 ^ k : ℚ) = (2 ^ d : ℚ) * (2 ^ (k - d) : ℚ) := by
    rw [← pow_add, Nat.add_sub_of_le hdk]
  have h2d_ne : (2 ^ d : ℚ) ≠ 0 := by positivity
  have h2kd_pos : (0 : ℚ) < (2 ^ (k - d) : ℚ) := by positivity
  have hrew : (2 ^ k : ℚ)⁻¹ *
        ((2 ^ d : ℚ) * ∑ v : Assignment (k - d), affBias f W (vecXor a (subspaceEmbed V (padR v)))) =
      (2 ^ (k - d) : ℚ)⁻¹ * ∑ v : Assignment (k - d), affBias f W (vecXor a (subspaceEmbed V (padR v))) := by
    rw [hpowk]; field_simp [h2d_ne, h2kd_pos.ne']
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr h2kd_pos)]
  calc (2 ^ (k - d) : ℚ)⁻¹ * |∑ v : Assignment (k - d), affBias f W (vecXor a (subspaceEmbed V (padR v)))|
      ≤ (2 ^ (k - d) : ℚ)⁻¹ * ∑ v : Assignment (k - d), |affBias f W (vecXor a (subspaceEmbed V (padR v)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr h2kd_pos.le)
    _ ≤ (2 ^ (k - d) : ℚ)⁻¹ * ∑ _v : Assignment (k - d), ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => h W _ hW_dim) (inv_nonneg.mpr h2kd_pos.le)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment,
          nsmul_eq_mul]
        push_cast; field_simp [h2kd_pos.ne']

/-- Pure-rational exponential-tilted MGF weight `∏_{x ∈ S} (1 + ε · (-1)^{f(x)})`. -/
def mgfCosetWeight {n : Nat} (S : Finset (Assignment n)) (ε : ℚ) (f : Assignment n → Bool) : ℚ :=
  ∏ x ∈ S, (1 + ε * boolSign ℚ f x)

private theorem mgfCosetWeight_nonneg {n : Nat} (S : Finset (Assignment n)) {ε : ℚ}
    (hε : |ε| ≤ 1) (f : Assignment n → Bool) : 0 ≤ mgfCosetWeight S ε f := by
  refine Finset.prod_nonneg fun x _ => ?_
  have h1 := abs_le.mp hε
  dsimp only [boolSign, walshSignF]; cases f x <;> simp <;> linarith

private theorem sum_mgfCosetWeight {n : Nat} (S : Finset (Assignment n)) (ε : ℚ) :
    ∑ f : Assignment n → Bool, mgfCosetWeight S ε f = (2 : ℚ) ^ (2 ^ n) := by
  have hrew : ∀ f : Assignment n → Bool,
      mgfCosetWeight S ε f =
        ∏ x : Assignment n, if x ∈ S then (1 + ε * if f x then (-1 : ℚ) else 1) else 1 := fun f => by
    dsimp only [mgfCosetWeight, boolSign, walshSignF]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext x; simp
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (x : Assignment n) (b : Bool) =>
    if x ∈ S then (1 + ε * if b then (-1 : ℚ) else 1) else 1)]
  have hfac : ∀ x : Assignment n,
      (∑ b : Bool, if x ∈ S then (1 + ε * if b then (-1 : ℚ) else 1) else 1) = 2 := fun x => by
    by_cases hx : x ∈ S
    · simp [Fintype.sum_bool, hx]; ring
    · simp [Fintype.sum_bool, hx]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment]

private theorem mgfCosetWeight_ge_of_bias {n d s : Nat} (hds : 2 * s + 1 ≤ d)
    (V : LinearSubspace n) (hdim : subspaceDim V = d) (a : Assignment n)
    (f : Assignment n → Bool) (hbias : (1 : ℚ) / (2 ^ s : ℚ) ≤ affBias f V a) :
    let S := Finset.univ.image fun u : Assignment (subspaceDim V) => vecXor a (subspaceEmbed V u)
    (2 : ℚ) ^ (2 ^ (d - 2 * s - 1)) ≤ mgfCosetWeight S (1 / (2 ^ s : ℚ)) f := by
  classical
  intro S
  set ε : ℚ := 1 / (2 ^ s : ℚ)
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow s 2 (by decide)
  have hinj_emb : Function.Injective (fun u : Assignment (subspaceDim V) => vecXor a (subspaceEmbed V u)) := by
    intro u1 u2 hEq
    have h' : subspaceEmbed V u1 = subspaceEmbed V u2 := by
      have h2 := congrArg (vecXor a) hEq
      simpa [vecXor_comm, vecXor_cancel_right] using h2
    exact subspaceEmbed_injective V h'
  have hScard : S.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ hinj_emb, Finset.card_univ,
      PNP.XORCommFourierSparsityCore.card_assignment, hdim]
  set Sp := S.filter fun x => f x = false
  set Sm := S.filter fun x => f x = true
  have hdisj : Disjoint Sp Sm := Finset.disjoint_left.mpr fun x h1 h2 => by
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; cases e2
  have hunion : Sp ∪ Sm = S := by
    ext x; simp only [Sp, Sm, Finset.mem_union, Finset.mem_filter]
    cases f x <;> simp
  have hsum_card : Sp.card + Sm.card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hprod_eq : mgfCosetWeight S ε f = (1 + ε) ^ Sp.card * (1 - ε) ^ Sm.card := by
    dsimp only [mgfCosetWeight]
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · have hp : ∀ x ∈ Sp, 1 + ε * boolSign ℚ f x = 1 + ε := fun x hx => by
        simp [boolSign, walshSignF, (Finset.mem_filter.mp hx).2]
      rw [Finset.prod_congr rfl hp, Finset.prod_const]
    · have hm : ∀ x ∈ Sm, 1 + ε * boolSign ℚ f x = 1 - ε := fun x hx => by
        simp [boolSign, walshSignF, (Finset.mem_filter.mp hx).2]; ring
      rw [Finset.prod_congr rfl hm, Finset.prod_const]
  have hbias_eq : affBias f V a = ((Sp.card : ℚ) - (Sm.card : ℚ)) / (2 ^ d : ℚ) := by
    rw [affBias_eq_avg]
    have hpowV : (2 ^ subspaceDim V : ℚ) = (2 ^ d : ℚ) := by rw [hdim]
    rw [hpowV]
    have hsum_S : ∑ u : Assignment (subspaceDim V), boolSign ℚ f (vecXor a (subspaceEmbed V u)) =
        ∑ x ∈ S, boolSign ℚ f x :=
      (Finset.sum_image (fun u1 _ u2 _ h => hinj_emb h)).symm
    rw [hsum_S, ← hunion, Finset.sum_union hdisj]
    have hp : ∑ x ∈ Sp, boolSign ℚ f x = (Sp.card : ℚ) := by
      have hp1 : ∀ x ∈ Sp, boolSign ℚ f x = (1 : ℚ) :=
        fun x hx => by simp [boolSign, walshSignF, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hp1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hm : ∑ x ∈ Sm, boolSign ℚ f x = -(Sm.card : ℚ) := by
      have hm1 : ∀ x ∈ Sm, boolSign ℚ f x = (-1 : ℚ) :=
        fun x hx => by simp [boolSign, walshSignF, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hm1, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hp, hm]; ring
  have hgap_nat : 2 ^ (d - s) ≤ Sp.card - Sm.card ∧ Sm.card ≤ Sp.card := by
    rw [hbias_eq] at hbias
    have hmul : (2 ^ (d - s) : ℚ) ≤ (Sp.card : ℚ) - (Sm.card : ℚ) := by
      have hpow : (2 ^ d : ℚ) = (2 ^ s : ℚ) * (2 ^ (d - s) : ℚ) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h2d_pos : (0 : ℚ) < (2 ^ d : ℚ) := by positivity
      have h2s_ne : (2 ^ s : ℚ) ≠ 0 := by positivity
      have h1 := (div_le_div_iff₀ (by positivity : (0 : ℚ) < (2 ^ s : ℚ)) h2d_pos).mp hbias
      rw [hpow] at h1
      nlinarith [show (0 : ℚ) < (2 ^ s : ℚ) by positivity]
    have hle_sp : Sm.card ≤ Sp.card := by
      have h1 : (Sm.card : ℚ) ≤ (Sp.card : ℚ) := by linarith [show (0 : ℚ) < (2 ^ (d - s) : ℚ) by positivity]
      exact_mod_cast h1
    have hsub_q : ((2 ^ (d - s) : Nat) : ℚ) ≤ ((Sp.card - Sm.card : Nat) : ℚ) := by
      rw [Nat.cast_sub hle_sp]; push_cast; exact hmul
    exact ⟨by exact_mod_cast hsub_q, hle_sp⟩
  set M := 2 ^ (d - s - 1)
  have h2M : 2 * M = 2 ^ (d - s) := by
    dsimp only [M]; rw [← pow_succ', show d - s - 1 + 1 = d - s by omega]
  have hSm_le : Sm.card ≤ (2 ^ s - 1) * M := by
    have h2d_eq : 2 ^ d = 2 ^ s * (2 * M) := by
      rw [h2M, ← pow_add, Nat.add_sub_of_le (by omega)]
    have h1 : 2 * Sm.card + 2 * M ≤ 2 ^ s * (2 * M) := by omega
    have h2 : (2 ^ s - 1) * (2 * M) + 2 * M = 2 ^ s * (2 * M) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide))]
    have h3 : 2 * Sm.card ≤ 2 * ((2 ^ s - 1) * M) := by nlinarith
    omega
  have hdiff_ge : 2 * M ≤ Sp.card - Sm.card := by omega
  have hprod_split : (1 + ε) ^ Sp.card * (1 - ε) ^ Sm.card =
      (1 - ε ^ 2) ^ Sm.card * (1 + ε) ^ (Sp.card - Sm.card) := by
    have hsp : Sp.card = Sm.card + (Sp.card - Sm.card) := (Nat.add_sub_of_le hgap_nat.2).symm
    conv_lhs => rw [hsp, pow_add]
    calc (1 + ε) ^ Sm.card * (1 + ε) ^ (Sp.card - Sm.card) * (1 - ε) ^ Sm.card
        = ((1 + ε) * (1 - ε)) ^ Sm.card * (1 + ε) ^ (Sp.card - Sm.card) := by rw [mul_pow]; ring
      _ = (1 - ε ^ 2) ^ Sm.card * (1 + ε) ^ (Sp.card - Sm.card) := by congr 2; ring
  have h1m_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have h1m_le1 : 1 - ε ^ 2 ≤ 1 := by nlinarith
  have hfac1 : ((1 - ε ^ 2) ^ (2 ^ s - 1)) ^ M ≤ (1 - ε ^ 2) ^ Sm.card := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h1m_nn h1m_le1 hSm_le
  have hfac2 : ((1 + ε) ^ 2) ^ M ≤ (1 + ε) ^ (Sp.card - Sm.card) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hdiff_ge
  have hbern1 : 1 - ε + ε ^ 2 ≤ (1 - ε ^ 2) ^ (2 ^ s - 1) := by
    have hb := rat_bernoulli_ge_neg_one (x := -(ε ^ 2)) (by nlinarith) (2 ^ s - 1)
    have hcast : ((2 ^ s - 1 : Nat) : ℚ) * ε = 1 - ε := by
      rw [Nat.cast_sub (Nat.one_le_pow s 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      dsimp only [ε]; field_simp [show (2 ^ s : ℚ) ≠ 0 by positivity]
    have hrew : (1 : ℚ) + ((2 ^ s - 1 : Nat) : ℚ) * -(ε ^ 2) = 1 - ε + ε ^ 2 := by
      have h1 : ((2 ^ s - 1 : Nat) : ℚ) * (ε ^ 2) = (((2 ^ s - 1 : Nat) : ℚ) * ε) * ε := by ring
      nlinarith
    have hbase : (1 : ℚ) + -(ε ^ 2) = 1 - ε ^ 2 := by ring
    rw [hbase, hrew] at hb; exact hb
  have hbase_ge : 1 + ε ≤ (1 - ε ^ 2) ^ (2 ^ s - 1) * (1 + ε) ^ 2 := by
    have hpoly : 1 + ε ≤ (1 - ε + ε ^ 2) * (1 + ε) ^ 2 := by
      have hnn : 0 ≤ ε ^ 3 + ε ^ 4 := by positivity
      linarith [show (1 - ε + ε ^ 2) * (1 + ε) ^ 2 = (1 + ε) + (ε ^ 3 + ε ^ 4) by ring]
    exact hpoly.trans (mul_le_mul_of_nonneg_right hbern1 (by positivity))
  have hbern2 : (2 : ℚ) ≤ (1 + ε) ^ (2 ^ s) := by
    have hb := rat_bernoulli_ge_neg_one (x := ε) (by linarith) (2 ^ s)
    have hmul : ((2 ^ s : Nat) : ℚ) * ε = 1 := by
      dsimp only [ε]; push_cast; field_simp [show (2 ^ s : ℚ) ≠ 0 by positivity]
    linarith
  have hM_split : M = 2 ^ s * 2 ^ (d - 2 * s - 1) := by
    dsimp only [M]; rw [← pow_add, show s + (d - 2 * s - 1) = d - s - 1 by omega]
  rw [hprod_eq, hprod_split]
  calc (2 : ℚ) ^ (2 ^ (d - 2 * s - 1))
      ≤ ((1 + ε) ^ (2 ^ s)) ^ (2 ^ (d - 2 * s - 1)) := pow_le_pow_left₀ (by norm_num) hbern2 _
    _ = (1 + ε) ^ M := by rw [← pow_mul, hM_split]
    _ ≤ ((1 - ε ^ 2) ^ (2 ^ s - 1) * (1 + ε) ^ 2) ^ M := pow_le_pow_left₀ (by linarith) hbase_ge M
    _ = ((1 - ε ^ 2) ^ (2 ^ s - 1)) ^ M * ((1 + ε) ^ 2) ^ M := mul_pow _ _ M
    _ ≤ (1 - ε ^ 2) ^ Sm.card * (1 + ε) ^ (Sp.card - Sm.card) :=
        mul_le_mul hfac1 hfac2 (by positivity) (by positivity)

/-- **Zero-Black-Box Probabilistic Affine-Extractor Existence (`st12_exists_affine_extractor_exp_err`, `[ST12-E6]`):**
Eliminating external black-box affine extractors (`[5, 18, 33]`), for ANY `n, d, s` with
`2 * s + 1 ≤ d` and `(d + 1) * n + 1 < 2 ^ (d - 2 * s - 1)`, there EXISTS a Boolean function
`f : Assignment n → Bool` satisfying `IsAffineExtractor n d (1 / 2 ^ s) f`. -/
theorem st12_exists_affine_extractor_exp_err {n d s : Nat} (hds : 2 * s + 1 ≤ d)
    (hcond : (d + 1) * n + 1 < 2 ^ (d - 2 * s - 1)) :
    ∃ f : Assignment n → Bool, IsAffineExtractor n d (1 / (2 ^ s : ℚ)) f := by
  classical
  set ε : ℚ := 1 / (2 ^ s : ℚ)
  have hε_abs : |ε| ≤ 1 := by
    rw [abs_of_pos (by dsimp only [ε]; positivity)]
    dsimp only [ε]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow s 2 (by decide)
  have hnegε_abs : |-ε| ≤ 1 := by simpa [abs_neg] using hε_abs
  let cosetOf : Assignment n × (Fin d → Assignment n) → Finset (Assignment n) := fun p =>
    Finset.univ.image fun u : Assignment (subspaceDim (spanTuple p.2)) =>
      vecXor p.1 (subspaceEmbed (spanTuple p.2) u)
  let totalW : (Assignment n → Bool) → ℚ := fun f =>
    ∑ p : Assignment n × (Fin d → Assignment n),
      if subspaceDim (spanTuple p.2) = d then
        mgfCosetWeight (cosetOf p) ε f + mgfCosetWeight (cosetOf p) (-ε) f
      else 0
  have hsum_W : ∑ f : Assignment n → Bool, totalW f ≤
      (2 : ℚ) ^ ((d + 1) * n + 1) * (2 : ℚ) ^ (2 ^ n) := by
    dsimp only [totalW]
    rw [Finset.sum_comm]
    have hterm : ∀ p : Assignment n × (Fin d → Assignment n),
        (∑ f : Assignment n → Bool,
          if subspaceDim (spanTuple p.2) = d then
            mgfCosetWeight (cosetOf p) ε f + mgfCosetWeight (cosetOf p) (-ε) f
          else 0) ≤ 2 * (2 : ℚ) ^ (2 ^ n) := fun p => by
      by_cases hd_eq : subspaceDim (spanTuple p.2) = d
      · simp only [hd_eq, ↓reduceIte, Finset.sum_add_distrib, sum_mgfCosetWeight]; ring_nf; exact le_rfl
      · simp only [hd_eq, ↓reduceIte, Finset.sum_const_zero]; positivity
    calc (∑ p : Assignment n × (Fin d → Assignment n),
            ∑ f : Assignment n → Bool,
              if subspaceDim (spanTuple p.2) = d then
                mgfCosetWeight (cosetOf p) ε f + mgfCosetWeight (cosetOf p) (-ε) f
              else 0)
        ≤ ∑ _p : Assignment n × (Fin d → Assignment n), (2 * (2 : ℚ) ^ (2 ^ n)) :=
          Finset.sum_le_sum fun p _ => hterm p
      _ = (2 : ℚ) ^ ((d + 1) * n + 1) * (2 : ℚ) ^ (2 ^ n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          push_cast
          have hpow : (2 : ℚ) ^ n * ((2 : ℚ) ^ n) ^ d * 2 = (2 : ℚ) ^ ((d + 1) * n + 1) := by
            rw [← pow_mul, ← pow_add, pow_succ, show n + n * d = (d + 1) * n by ring]
          calc (2 : ℚ) ^ n * ((2 : ℚ) ^ n) ^ d * (2 * (2 : ℚ) ^ (2 ^ n))
              = ((2 : ℚ) ^ n * ((2 : ℚ) ^ n) ^ d * 2) * (2 : ℚ) ^ (2 ^ n) := by ring
            _ = (2 : ℚ) ^ ((d + 1) * n + 1) * (2 : ℚ) ^ (2 ^ n) := by rw [hpow]
  have hstrict : ∑ f : Assignment n → Bool, totalW f <
      ∑ _f : Assignment n → Bool, (2 : ℚ) ^ (2 ^ (d - 2 * s - 1)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      PNP.XORCommFourierSparsityCore.card_assignment, nsmul_eq_mul]
    push_cast
    have hlt_pow : (2 : ℚ) ^ ((d + 1) * n + 1) < (2 : ℚ) ^ (2 ^ (d - 2 * s - 1)) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hcond
    calc ∑ f : Assignment n → Bool, totalW f
        ≤ (2 : ℚ) ^ ((d + 1) * n + 1) * (2 : ℚ) ^ (2 ^ n) := hsum_W
      _ < (2 : ℚ) ^ (2 ^ (d - 2 * s - 1)) * (2 : ℚ) ^ (2 ^ n) :=
          mul_lt_mul_of_pos_right hlt_pow (by positivity)
      _ = (2 : ℚ) ^ (2 ^ n) * (2 : ℚ) ^ (2 ^ (d - 2 * s - 1)) := by ring
  obtain ⟨f, _, hf_lt⟩ := Finset.exists_lt_of_sum_lt hstrict
  refine ⟨f, isAffineExtractor_of_exact_dim fun V a hVdim => ?_⟩
  obtain ⟨B, hB⟩ := exists_spanTuple_eq V hVdim
  have hsingle_le : mgfCosetWeight (cosetOf (a, B)) ε f + mgfCosetWeight (cosetOf (a, B)) (-ε) f ≤
      totalW f := by
    have hnn : ∀ p : Assignment n × (Fin d → Assignment n),
        0 ≤ (if subspaceDim (spanTuple p.2) = d then
          mgfCosetWeight (cosetOf p) ε f + mgfCosetWeight (cosetOf p) (-ε) f else 0) := fun p => by
      split_ifs
      · exact add_nonneg (mgfCosetWeight_nonneg _ hε_abs f) (mgfCosetWeight_nonneg _ hnegε_abs f)
      · exact le_rfl
    have hmem := Finset.single_le_sum (f := fun p : Assignment n × (Fin d → Assignment n) =>
      if subspaceDim (spanTuple p.2) = d then
        mgfCosetWeight (cosetOf p) ε f + mgfCosetWeight (cosetOf p) (-ε) f else 0)
      (fun p _ => hnn p) (Finset.mem_univ (a, B))
    simpa [hB, hVdim] using hmem
  by_contra hgt
  push Not at hgt
  rcases lt_or_ge (affBias f V a) 0 with hneg | hpos
  · have hbias_neg : ε ≤ affBias (fun x => !(f x)) V a := by
      have habs : -affBias f V a = |affBias f V a| := (abs_of_neg hneg).symm
      have hflip : affBias (fun x => !(f x)) V a = -affBias f V a := by
        rw [affBias_eq_avg, affBias_eq_avg, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [boolSign, walshSignF]
        by_cases hb : f (vecXor a (subspaceEmbed V u)) <;> simp [hb]
      linarith
    have hge : (2 : ℚ) ^ (2 ^ (d - 2 * s - 1)) ≤
        mgfCosetWeight (Finset.univ.image fun u : Assignment (subspaceDim V) =>
          vecXor a (subspaceEmbed V u)) ε (fun x => !(f x)) :=
      mgfCosetWeight_ge_of_bias hds V hVdim a (fun x => !(f x)) hbias_neg
    have hneg_eq : mgfCosetWeight (cosetOf (a, B)) (-ε) f =
        mgfCosetWeight (Finset.univ.image fun u : Assignment (subspaceDim V) =>
          vecXor a (subspaceEmbed V u)) ε (fun x => !(f x)) := by
      have hS_eq : cosetOf (a, B) = Finset.univ.image fun u : Assignment (subspaceDim V) =>
          vecXor a (subspaceEmbed V u) := by
        dsimp only [cosetOf]; rw [hB]
      rw [hS_eq]; dsimp only [mgfCosetWeight]
      refine Finset.prod_congr rfl fun x _ => ?_
      dsimp only [boolSign, walshSignF]; by_cases hfx : f x <;> simp [hfx]
    have hnn1 := mgfCosetWeight_nonneg (cosetOf (a, B)) hε_abs f
    rw [← hneg_eq] at hge; linarith
  · have hbias_pos : ε ≤ affBias f V a := by
      rw [abs_of_nonneg hpos] at hgt; exact hgt.le
    have hge : (2 : ℚ) ^ (2 ^ (d - 2 * s - 1)) ≤
        mgfCosetWeight (Finset.univ.image fun u : Assignment (subspaceDim V) =>
          vecXor a (subspaceEmbed V u)) ε f :=
      mgfCosetWeight_ge_of_bias hds V hVdim a f hbias_pos
    have hS_eq : cosetOf (a, B) = Finset.univ.image fun u : Assignment (subspaceDim V) =>
        vecXor a (subspaceEmbed V u) := by dsimp only [cosetOf]; rw [hB]
    have hnn2 := mgfCosetWeight_nonneg (cosetOf (a, B)) hnegε_abs f
    rw [← hS_eq] at hge; linarith

/-- **Unconditional Strong Average-Case Hardness (`st12_theorem1_2_unconditional_hard_fn`):**
For EVERY constant `c0 ≥ 1` and every `n` satisfying `108 * (8 * c0) ≤ st12Alpha c0 * n` and
`(d + 1) * n + 1 < 2 ^ (d - 2 * s - 1)` (where `d = (n - (D + β)) / 4` and `s = d / 3`), there
EXISTS a Boolean function `f_hard : Assignment n → Bool` (zero external black boxes) such that
EVERY `B2Form n` of leaf size `≤ c0 * n` has exponentially small correlation
`boolCorr F.eval f_hard ≤ (1 / 2 ^ s : ℝ) + (n : ℝ) * (2 : ℝ) ^ (-(st12SavingsExp c0 * n))`. -/
theorem st12_theorem1_2_unconditional_hard_fn {n c0 : Nat} (hc0 : 1 ≤ c0)
    (hn : 108 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ))
    (hdim_cond :
      let d := (n - (st12Depth (st12Alpha c0) (8 * c0) n + 8 * c0)) / 4
      (d + 1) * n + 1 < 2 ^ (d - 2 * (d / 3) - 1)) :
    let α := st12Alpha c0
    let β := 8 * c0
    let d := (n - (st12Depth α β n + β)) / 4
    let s := d / 3
    let μ := st12SavingsExp c0
    0 < μ ∧ 1 ≤ s ∧
    ∃ f_hard : Assignment n → Bool,
      IsAffineExtractor n d (1 / (2 ^ s : ℚ)) f_hard ∧
      ∀ F : B2Form n, (F.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ) →
        boolCorr F.eval f_hard ≤ (1 / (2 ^ s : ℝ)) + (n : ℝ) * (2 : ℝ) ^ (-(μ * (n : ℝ))) := by
  intro α β d s μ
  have hα0 : 0 < α := by
    have hδ0 : 0 < st12Delta c0 := by dsimp only [st12Delta]; positivity
    dsimp only [α, st12Alpha]; positivity
  have hα4 : α ≤ 1 / 4 := by
    have hδ2 : st12Delta c0 ≤ 1 / 2 := by
      dsimp only [st12Delta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hc1 : (1 : ℚ) ≤ (c0 : ℚ) := by exact_mod_cast hc0
      linarith
    have hδ0 : 0 ≤ st12Delta c0 := by dsimp only [st12Delta]; positivity
    have he1 : 1 ≤ 3 * (8 * c0) * (8 * c0 ^ 2) := by nlinarith
    have hpow : (st12Delta c0) ^ (3 * (8 * c0) * (8 * c0 ^ 2)) ≤ 1 / 2 :=
      (pow_le_pow_left₀ hδ0 hδ2 _).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) he1).trans (by rw [pow_one]))
    dsimp only [α, st12Alpha]; linarith
  have hn3 : 3 * (β : ℚ) ≤ α * (n : ℚ) := by
    have hβ_nn : (0 : ℚ) ≤ (β : ℚ) := Nat.cast_nonneg _
    linarith
  obtain ⟨hB1, _, _, _, hDn, hnD_ge, _, _, _⟩ := st12_block_params_valid hα0 hα4 (by omega) hn3
  have hd_ge : 200 ≤ d := by
    have h108 : ((108 * β : Nat) : ℚ) ≤ ((n - st12Depth α β n : Nat) : ℚ) := by
      push_cast; linarith
    have h108n : 108 * β ≤ n - st12Depth α β n := by exact_mod_cast h108
    have hβ8 : 8 ≤ β := by omega
    dsimp only [d]; omega
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hds : 2 * s + 1 ≤ d := by dsimp only [s]; omega
  obtain ⟨f_hard, hExt⟩ := st12_exists_affine_extractor_exp_err hds hdim_cond
  have hμ0 : 0 < μ := by
    have hα0_r : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
    dsimp only [μ, st12SavingsExp]; positivity
  refine ⟨hμ0, hs1, f_hard, hExt, fun F hcap => ?_⟩
  have hε0 : (0 : ℚ) ≤ 1 / (2 ^ s : ℚ) := by positivity
  have hthm := (st12_theorem1_2_b2form_affine_extractor_corr hc0 hε0 F hcap hn3 f_hard hExt le_rfl).1
  set B := st12BlockSize α β n
  set J := st12NumBlocks α β n
  have hJ_le : (J : ℝ) ≤ (n : ℝ) := by
    have hM_le : st12Steps α β n ≤ n := by
      have h1 : β * st12Steps α β n < n := hDn
      have h2 : st12Steps α β n ≤ β * st12Steps α β n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact_mod_cast (Nat.div_le_self _ _).trans hM_le
  have hμn_le : μ * (n : ℝ) ≤ ((B / 18 : Nat) : ℝ) := by
    have hfl_gt : α * (n : ℚ) / (3 * (β : ℚ)) - 1 < (B : ℚ) := by
      have h := Nat.lt_floor_add_one (α * (n : ℚ) / (3 * (β : ℚ)))
      dsimp only [B, st12BlockSize]; linarith
    have hdiv_ge : (B : ℚ) - 17 ≤ 18 * ((B / 18 : Nat) : ℚ) := by
      have h1 : B ≤ 18 * (B / 18) + 17 := by omega
      have h1q : (B : ℚ) ≤ ((18 * (B / 18) + 17 : Nat) : ℚ) := by exact_mod_cast h1
      push_cast at h1q; linarith
    have hβpos_q : (0 : ℚ) < (β : ℚ) := by positivity
    have hq_ge : α * (n : ℚ) / (108 * (β : ℚ)) ≤ ((B / 18 : Nat) : ℚ) := by
      have h54 : α * (n : ℚ) / (54 * (β : ℚ)) - 1 < ((B / 18 : Nat) : ℚ) := by
        have hcomb : α * (n : ℚ) / (3 * (β : ℚ)) - 18 < 18 * ((B / 18 : Nat) : ℚ) := by linarith
        have hrew : (α * (n : ℚ) / (3 * (β : ℚ)) - 18) / 18 = α * (n : ℚ) / (54 * (β : ℚ)) - 1 := by
          field_simp [hβpos_q.ne']; ring
        linarith
      have hge2 : (2 : ℚ) ≤ α * (n : ℚ) / (54 * (β : ℚ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hhalf : α * (n : ℚ) / (108 * (β : ℚ)) = (α * (n : ℚ) / (54 * (β : ℚ))) / 2 := by
        field_simp [hβpos_q.ne']; ring
      linarith
    have hr_ge : (α : ℝ) * (n : ℝ) / (108 * (β : ℝ)) ≤ ((B / 18 : Nat) : ℝ) := by exact_mod_cast hq_ge
    have hrew : μ * (n : ℝ) = (α : ℝ) * (n : ℝ) / (108 * (β : ℝ)) := by
      dsimp only [μ, st12SavingsExp, β]; push_cast; ring
    linarith
  have h2pow_le : (2 : ℝ) ^ (μ * (n : ℝ)) ≤ ((2 ^ (B / 18) : Nat) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (B / 18)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hμn_le
  have htail_le : (J : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(μ * (n : ℝ))) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv]
    calc (J : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ)
        ≤ (n : ℝ) / ((2 ^ (B / 18) : Nat) : ℝ) :=
          div_le_div_of_nonneg_right hJ_le (by positivity)
      _ ≤ (n : ℝ) / (2 : ℝ) ^ (μ * (n : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) (Real.rpow_pos_of_pos (by norm_num) _) h2pow_le
  have hε_cast : (((1 / (2 ^ s : ℚ)) : ℚ) : ℝ) = 1 / (2 ^ s : ℝ) := by push_cast; rfl
  rw [hε_cast] at hthm
  linarith

/-- **Explicit Transcendence of `CK14`'s `s < 2.5 n` Ceiling (`st12_transcends_ck14_25n_ceiling`, `[ST12-P2-E9]`):**
Packages live `CK14B2AffineCorrTheorem.ck14_thm4_8_b2_affine_extractor_corr` (restricted to circuits
with `2 * s < 5 * n`) alongside `st12_theorem1_2_b2form_affine_extractor_corr` and
`st12_theorem1_2_unconditional_hard_fn` holding for **every** arbitrary linear formula-size
constant `c0 ≥ 3` (strictly exceeding `2.5 n`, e.g., `c0 = 3, 10, 100`). -/
theorem st12_transcends_ck14_25n_ceiling (c0 : Nat) (hc0 : 3 ≤ c0) :
    (5 : ℚ) / 2 < (c0 : ℚ) ∧
    type_of% @ck14_thm4_8_b2_affine_extractor_corr ∧
    (∀ (n : Nat),
      108 * ((8 * c0 : Nat) : ℚ) ≤ st12Alpha c0 * (n : ℚ) →
      (let d := (n - (st12Depth (st12Alpha c0) (8 * c0) n + 8 * c0)) / 4
       (d + 1) * n + 1 < 2 ^ (d - 2 * (d / 3) - 1)) →
      let d := (n - (st12Depth (st12Alpha c0) (8 * c0) n + 8 * c0)) / 4
      let s := d / 3
      let μ := st12SavingsExp c0
      0 < μ ∧ 1 ≤ s ∧
      ∃ f_hard : Assignment n → Bool,
        IsAffineExtractor n d (1 / (2 ^ s : ℚ)) f_hard ∧
        ∀ F : B2Form n, (F.leafSize : ℚ) ≤ (c0 : ℚ) * (n : ℚ) →
          boolCorr F.eval f_hard ≤ (1 / (2 ^ s : ℝ)) + (n : ℝ) * (2 : ℝ) ^ (-(μ * (n : ℝ)))) :=
  ⟨by have h3 : (3 : ℚ) ≤ (c0 : ℚ) := Nat.cast_le.mpr hc0; linarith,
   @ck14_thm4_8_b2_affine_extractor_corr,
   fun _ hn hdim => st12_theorem1_2_unconditional_hard_fn (by omega) hn hdim⟩

end PNP.ST12AffineExtractorHardnessTheorem
