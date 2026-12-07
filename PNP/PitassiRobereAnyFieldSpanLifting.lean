/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PitassiRobereStronglyExpMonoLB
import PNP.StronglyExpMonotoneSpanAtlas
import PNP.BeimelWeinreb05DistinctCharMSPSepCore
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pitassi–Robere ('18) & Beimel–Weinreb ('05) Unconditional Any-Field Span Lifting

This module resolves the live `NSGapStep` gap in `PNP.PitassiRobereStronglyExpMonoLB` (line 559)
and unifies the unconditional any-field Nullstellensatz-to-monotone-span-program (`NS → mSP_𝔽`)
lifting theory of Pitassi–Robere (*STOC* '18, `doi:10.1145/3188745.3188914`) and Beimel–Weinreb
(*SIAM J. Comput.* '05, `doi:10.1137/S0097539704444038`):

1. **Direct Refutation of Constant-Restriction `NSGapStep` (`Section 1`, `not_nsGapStep`):**
   Proves that `PNP.PitassiRobereStronglyExpMonoLB.NSGapStep F a b M` is **false** for **every**
   field `F` and every parameter triple `(a, b, M : Nat)`. Specifically, padding an unsatisfiable
   `MOD_p` Tseitin formula `Φ₀` (`p = 3` if `(2 : F) = 0`, else `p = 2`) with `b + 1` dummy
   singleton constraints `y_k = true` preserves unsatisfiability and high Nullstellensatz degree
   (`> a * b + 1`), yet Möbius-coefficient uniqueness (`mobiusCoef_eq_of_rep`) shows that any
   high-degree global monomial `W.K` of cardinality `D > b` forces either an un-restricted dummy
   coordinate or a non-vanishing projected function on `Φ₀` whose every bad-pattern restriction has
   degree `≤ b` — yielding an immediate contradiction via `mobius_inversion`.

2. **True Unconditional Variable-Restriction Lifting (`Section 2`, `NSGapStepVar`):**
   Formulates the variable-restriction gap property `NSGapStepVar` matching Pitassi–Robere '18 /
   Beimel–Weinreb '05 (`d' = N - (d + 1)`, gap `D - d' = d + 1`), proves it **unconditionally**
   over **every** field `F` (`nsGapStepVar_unconditional`), establishes the bidirectional correspondence
   between Nullstellensatz degree and gap degree up to width `w` (`gap_degree_equiv_ns_degree`), and
   proves the arbitrary-`B` unconditional lifting theorem `pr18_anyField_ns_to_msp_lifting`
   (`q ^ (d + 1) ≤ P.size * (B * 4 ^ N)`).

3. **Explicit `2 ^ Ω(n)` Lower Bounds & Field-Characteristic Incomparability (`Section 3`):**
   Discharges the conditional characteristic contrast of `PNP.StronglyExpMonotoneSpanAtlas`
   without any unproved `NSGapStep` hypothesis, delivering unconditional `2 ^ Ω(n)` lower bounds
   and symmetric `mSP_{𝔽_p} ⋈ mSP_{𝔽_q}` incomparability (`explicit_mod2_vs_mod3_msp_separation`,
   `explicit_distinct_prime_msp_separation`, `explicit_nc2_all_field_msp_separation`, and
   `explicit_expander_f2_ub_vs_any_nonchar2_lb`).

4. **Choice-Free `decide` Witnesses (`Section 4`, `Tseitin(K_4, odd)` over `𝔽₂` vs. `𝔽₃`):**
   Constructs `Tseitin(K_4, odd)` on `4` vertices and `6` edges (`k4Graph`, `k4OddCharge`), proves
   unsatisfiability exhaustively (`tseitinK4_unsat`), builds its explicit degree-`1` Nullstellensatz
   refutation over `𝔽₂` (`tseitinK4_f2_deg1_ns_refutation`), proves no degree-`1` Nullstellensatz
   refutation exists over `𝔽₃` (`tseitinK4_f3_no_deg1_ns`), and re-exports the `U_{2,3}`/`U_{2,4}`
   and Fano coalition witnesses (`u24_threshold_f3_vs_f2_witness`, `fano_f2_vs_f3_coalition_witness`).

## Prior Art & Attribution

Related Lean 4 span-program formalizations appear in the open-source
`https://github.com/cslib-community/cslib-frontier` repository (`Computability/Circuit/SpanProgram/*`).
Builds on `PNP.PitassiRobereNSLiftingCore`, `PNP.PitassiRobereStronglyExpMonoLB`,
`PNP.StronglyExpMonotoneSpanAtlas`, and `PNP.BeimelWeinreb05DistinctCharMSPSepCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PitassiRobereAnyFieldSpanLifting

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges totalCharge)
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts mspEvalBool
  mspEvalBool_eq_true_iff)
open PNP.MonotoneSpanProgramAndKWCore (IsMonotoneFn MSPComputes MSPSizeLE)
open PNP.Gal01SpanSizeCharCore (minMSPSize minLSSSSize IsValidAccessStructure LSSS)
open PNP.BoundedDepthFregeAndInterpolation (InterpCircuit)
open PNP.AlgebraicProofCore (AlgNSRefutation clausePoly)
open PNP.BGIPDistinctPrimesLinearGapAndSizeLB (explicitModMTseitinVars explicitModMTseitinCNF
  explicitModMTseitinCNF_unsat explicitModMTseitinCNF_props explicitModMTseitinCNF_exp_size_lb)
open PNP.PitassiRobereNSLiftingCore
open PNP.PitassiRobereStronglyExpMonoLB
open PNP.StronglyExpMonotoneSpanAtlas
open PNP.BeimelWeinreb05DistinctCharMSPSepCore

/-! ## Section 1: Möbius Uniqueness & Direct Refutation of `NSGapStep F a b M` -/

private theorem castAdd_inj (N₀ m : Nat) :
    Function.Injective (Fin.castAdd (n := N₀) m) := by
  intro i j hij
  exact Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val hij)

private theorem natAdd_inj (N₀ m : Nat) :
    Function.Injective (Fin.natAdd N₀ (m := m)) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  dsimp [Fin.natAdd] at hv
  exact Fin.ext (by omega)

private theorem boolMonomial_indVec {F : Type} [Field F] {N : Nat} (T R : Finset (Fin N)) :
    (boolMonomial T (indVec R) : F) = if T ⊆ R then 1 else 0 := by
  unfold boolMonomial indVec
  split_ifs with hsub
  · exact Finset.prod_eq_one fun i hi => by simp [hsub hi]
  · obtain ⟨i, hiT, hiR⟩ := Finset.not_subset.mp hsub
    exact Finset.prod_eq_zero hiT (by simp [hiR])

private theorem sum_powerset_neg_mul_boolMonomial {F : Type} [Field F] {N : Nat}
    (T K : Finset (Fin N)) :
    (∑ R ∈ K.powerset, (-1 : F) ^ (K.card - R.card) * boolMonomial T (indVec R)) =
      if T = K then 1 else 0 := by
  classical
  by_cases heq : T = K
  · subst heq
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single T]
    · rw [boolMonomial_indVec]; simp
    · intro R hR hne
      have hsub : R ⊆ T := Finset.mem_powerset.mp hR
      have hnot : ¬ T ⊆ R := fun h => hne (Finset.Subset.antisymm hsub h)
      rw [boolMonomial_indVec]; simp [hnot]
    · intro hm; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hm
  · simp only [heq, ↓reduceIte]
    by_cases hTK : T ⊆ K
    · obtain ⟨a, haK, haT⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hTK, heq⟩)
      let K' := K.erase a
      have haK' : a ∉ K' := Finset.notMem_erase a K
      have hKeq : insert a K' = K := Finset.insert_erase haK
      rw [← hKeq, Finset.powerset_insert, Finset.sum_union]
      · have himg :
            (∑ R ∈ K'.powerset.image (insert a),
              (-1 : F) ^ ((insert a K').card - R.card) * boolMonomial T (indVec R)) =
            -(∑ R ∈ K'.powerset,
              (-1 : F) ^ ((insert a K').card - R.card) * boolMonomial T (indVec R)) := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun R hR => ?_
            have haR : a ∉ R := fun hm => haK' (Finset.mem_powerset.mp hR hm)
            have hRle : R.card ≤ K'.card := Finset.card_le_card (Finset.mem_powerset.mp hR)
            have hbm : boolMonomial (F := F) T (indVec (insert a R)) = boolMonomial T (indVec R) := by
              rw [boolMonomial_indVec, boolMonomial_indVec]
              congr 1
              exact propext ⟨fun h i hi => by
                rcases Finset.mem_insert.mp (h hi) with rfl | hir
                · exact absurd hi haT
                · exact hir,
                fun h i hi => Finset.mem_insert_of_mem (h hi)⟩
            rw [hbm, Finset.card_insert_of_notMem haK', Finset.card_insert_of_notMem haR]
            have hsub : K'.card + 1 - R.card = (K'.card + 1 - (R.card + 1)) + 1 := by omega
            rw [hsub, pow_succ]; ring
          · intro R₁ hR₁ R₂ hR₂ h12
            have ha₁ : a ∉ R₁ := fun hm => haK' (Finset.mem_powerset.mp hR₁ hm)
            have ha₂ : a ∉ R₂ := fun hm => haK' (Finset.mem_powerset.mp hR₂ hm)
            simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
              congrArg (fun t => Finset.erase t a) h12
        rw [himg, add_neg_cancel]
      · rw [Finset.disjoint_left]
        intro R hR1 hR2
        obtain ⟨R', _, rfl⟩ := Finset.mem_image.mp hR2
        exact haK' (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))
    · refine Finset.sum_eq_zero fun R hR => ?_
      have hnot : ¬ T ⊆ R := fun h => hTK (h.trans (Finset.mem_powerset.mp hR))
      rw [boolMonomial_indVec]; simp [hnot]

/-- **Möbius Coefficient Uniqueness (`mobiusCoef_eq_of_rep`):**
Over every field `F`, if `h` admits a multilinear representation `∑ T ∈ S, coef T * boolMonomial T`,
then `mobiusCoef h K` recovers `coef K` for `K ∈ S` and `0` outside `S`. -/
theorem mobiusCoef_eq_of_rep {F : Type} [Field F] {N : Nat}
    {h : (Fin N → Bool) → F} {S : Finset (Finset (Fin N))} {coef : Finset (Fin N) → F}
    (hrep : ∀ z, h z = ∑ T ∈ S, coef T * boolMonomial T z) (K : Finset (Fin N)) :
    mobiusCoef h K = if K ∈ S then coef K else 0 := by
  classical
  unfold mobiusCoef
  simp_rw [hrep]
  have hdist : (∑ R ∈ K.powerset,
      (-1 : F) ^ (K.card - R.card) * ∑ T ∈ S, coef T * boolMonomial T (indVec R)) =
      ∑ R ∈ K.powerset, ∑ T ∈ S,
        coef T * ((-1 : F) ^ (K.card - R.card) * boolMonomial T (indVec R)) := by
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hdist, Finset.sum_comm]
  have hcollapse : (∑ T ∈ S, ∑ R ∈ K.powerset,
      coef T * ((-1 : F) ^ (K.card - R.card) * boolMonomial T (indVec R))) =
      ∑ T ∈ S, coef T * (if T = K then 1 else 0) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum, sum_powerset_neg_mul_boolMonomial]
  rw [hcollapse]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

/-- Any Boolean-cube function of degree at most `b` has vanishing Möbius coefficient at every
monomial `K` of cardinality strictly greater than `b`. -/
theorem mobiusCoef_eq_zero_of_hasDegLE {F : Type} [Field F] {N b : Nat}
    {h : (Fin N → Bool) → F} (hh : HasDegLE h b) {K : Finset (Fin N)} (hK : b < K.card) :
    mobiusCoef h K = 0 := by
  obtain ⟨S, hS, cf, hcf⟩ := hh
  rw [mobiusCoef_eq_of_rep hcf K]
  split_ifs with hm
  · have := hS K hm; omega
  · rfl

/-- Extend a constraint system `Φ₀` on `N₀` variables with `b + 1` dummy singleton constraints
forcing variables `N₀, ..., N₀ + b` to `true`. -/
def dummyExtCSP {N₀ : Nat} {C₀ : Type} (Φ₀ : LocalCSP N₀ C₀) (b : Nat) :
    LocalCSP (N₀ + (b + 1)) (C₀ ⊕ Fin (b + 1)) where
  scope
    | .inl c₀ => (Φ₀.scope c₀).image (Fin.castAdd (b + 1))
    | .inr k => {Fin.natAdd N₀ k}
  bad
    | .inl c₀, β => Φ₀.bad c₀ fun i => β ⟨Fin.castAdd (b + 1) i.1,
        Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
    | .inr k, β => !β ⟨Fin.natAdd N₀ k, Finset.mem_singleton_self _⟩

/-- `dummyExtCSP Φ₀ b` is unsatisfiable whenever `Φ₀` is unsatisfiable. -/
theorem dummyExtCSP_unsat {N₀ : Nat} {C₀ : Type} {Φ₀ : LocalCSP N₀ C₀}
    (hU : Φ₀.Unsat) (b : Nat) : (dummyExtCSP Φ₀ b).Unsat := by
  intro z
  let x : Fin N₀ → Bool := fun i => z (Fin.castAdd (b + 1) i)
  obtain ⟨c₀, hc₀⟩ := hU x
  refine ⟨.inl c₀, ?_⟩
  dsimp only [LocalCSP.Violates, dummyExtCSP, LocalCSP.restrict] at hc₀ ⊢
  exact hc₀

private def padTrue {N₀ b : Nat} (x : Fin N₀ → Bool) : Fin (N₀ + (b + 1)) → Bool :=
  Fin.addCases x (fun _ => true)

private theorem padTrue_castAdd {N₀ b : Nat} (x : Fin N₀ → Bool) (i : Fin N₀) :
    padTrue (b := b) x (Fin.castAdd (b + 1) i) = x i := by
  simp [padTrue]

private theorem padTrue_natAdd {N₀ b : Nat} (x : Fin N₀ → Bool) (k : Fin (b + 1)) :
    padTrue (b := b) x (Fin.natAdd N₀ k) = true := by
  simp [padTrue]

/-- Any multilinear `NSRefutation` of `dummyExtCSP Φ₀ b` projects (by setting dummy coordinates to
`true`) to an `NSRefutation` of `Φ₀` of no higher degree. -/
theorem not_nsRefutation_dummyExt {F : Type} [Field F] {N₀ d b : Nat} {C₀ : Type} [Fintype C₀]
    {Φ₀ : LocalCSP N₀ C₀} (hno : ¬ NSRefutation F Φ₀ d) :
    ¬ NSRefutation F (dummyExtCSP Φ₀ b) d := by
  classical
  rintro ⟨p, hsum, hdeg⟩
  apply hno
  refine ⟨fun c₀ x => p (.inl c₀) (padTrue x), fun x => ?_, fun c₀ => ?_⟩
  · have hv_iff_fn : ∀ c₀,
        (dummyExtCSP Φ₀ b).Violates (padTrue (b := b) x) (.inl c₀) ↔ Φ₀.Violates x c₀ := by
      intro c₀
      dsimp only [LocalCSP.Violates, dummyExtCSP, LocalCSP.restrict]
      have hs : (fun i : Φ₀.scope c₀ => padTrue (b := b) x (Fin.castAdd (b + 1) i.1)) =
          fun i => x i.1 := by ext i; exact padTrue_castAdd x i.1
      rw [hs]; exact Iff.rfl
    have hz := hsum (padTrue (b := b) x)
    rw [Fintype.sum_sum_type] at hz
    have hdummy0 : (∑ k : Fin (b + 1),
        p (.inr k) (padTrue (b := b) x) * violInd (dummyExtCSP Φ₀ b) (.inr k) (padTrue x)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hnv : ¬ (dummyExtCSP Φ₀ b).Violates (padTrue (b := b) x) (.inr k) := by
          simp [LocalCSP.Violates, dummyExtCSP, LocalCSP.restrict, padTrue_natAdd]
        simp [violInd, hnv]
    rw [hdummy0, add_zero] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    congr 1
    dsimp only [violInd]
    by_cases hv : Φ₀.Violates x c₀
    · have hv' : (dummyExtCSP Φ₀ b).Violates (padTrue (b := b) x) (.inl c₀) :=
        (hv_iff_fn c₀).mpr hv
      simp [hv, hv']
    · have hv' : ¬ (dummyExtCSP Φ₀ b).Violates (padTrue (b := b) x) (.inl c₀) := by
        rwa [hv_iff_fn c₀]
      simp [hv, hv']
  · obtain ⟨S, hS, cf, hcf⟩ := hdeg (.inl c₀)
    dsimp only at hcf
    let proj : Finset (Fin (N₀ + (b + 1))) → Finset (Fin N₀) :=
      fun T => T.preimage (Fin.castAdd (b + 1)) (fun _ _ _ _ h => castAdd_inj N₀ (b + 1) h)
    have hproj_card : ∀ T, (proj T).card ≤ T.card := fun T => by
      have hsub : (proj T).image (Fin.castAdd (b + 1)) ⊆ T := fun z hz => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_preimage.mp hj
      calc (proj T).card
          = ((proj T).image (Fin.castAdd (b + 1))).card :=
            (Finset.card_image_of_injective _ (castAdd_inj N₀ (b + 1))).symm
        _ ≤ T.card := Finset.card_le_card hsub
    have hproj_bm : ∀ T (x : Fin N₀ → Bool),
        boolMonomial (F := F) T (padTrue (b := b) x) = boolMonomial (proj T) x := by
      intro T x
      unfold boolMonomial
      by_cases hall : ∀ j ∈ proj T, x j = true
      · have h1 : (∏ i ∈ T, if padTrue (b := b) x i = true then (1 : F) else 0) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          rcases lt_or_ge i.val N₀ with hlt | hge
          · let j : Fin N₀ := ⟨i.val, hlt⟩
            have hj_eq : Fin.castAdd (b + 1) j = i := Fin.ext rfl
            have hj_mem : j ∈ proj T := Finset.mem_preimage.mpr (hj_eq ▸ hi)
            simp [← hj_eq, padTrue_castAdd, hall j hj_mem]
          · let k : Fin (b + 1) := ⟨i.val - N₀, by omega⟩
            have hk_eq : Fin.natAdd N₀ k = i := Fin.ext (by dsimp [k]; omega)
            simp [← hk_eq, padTrue_natAdd]
        have h2 : (∏ j ∈ proj T, if x j = true then (1 : F) else 0) = 1 :=
          Finset.prod_eq_one fun j hj => by simp [hall j hj]
        rw [h1, h2]
      · push Not at hall
        obtain ⟨j, hj, hxj⟩ := hall
        have hxjf : x j = false := Bool.eq_false_iff.mpr hxj
        have hiT : Fin.castAdd (b + 1) j ∈ T := Finset.mem_preimage.mp hj
        have h1 : (∏ i ∈ T, if padTrue (b := b) x i = true then (1 : F) else 0) = 0 :=
          Finset.prod_eq_zero hiT (by simp [padTrue_castAdd, hxjf])
        have h2 : (∏ j ∈ proj T, if x j = true then (1 : F) else 0) = 0 :=
          Finset.prod_eq_zero hj (by simp [hxjf])
        rw [h1, h2]
    have heq_fn : (fun x : Fin N₀ → Bool => p (.inl c₀) (padTrue x) * violInd Φ₀ c₀ x) =
        fun x => ∑ T ∈ S, cf T * boolMonomial (proj T) x := by
      funext x
      have hv_iff : (dummyExtCSP Φ₀ b).Violates (padTrue (b := b) x) (.inl c₀) ↔
          Φ₀.Violates x c₀ := by
        dsimp only [LocalCSP.Violates, dummyExtCSP, LocalCSP.restrict]
        have hs : (fun i : Φ₀.scope c₀ => padTrue (b := b) x (Fin.castAdd (b + 1) i.1)) =
            fun i => x i.1 := by ext i; exact padTrue_castAdd x i.1
        rw [hs]; exact Iff.rfl
      have hviol : violInd (F := F) Φ₀ c₀ x =
          violInd (dummyExtCSP Φ₀ b) (.inl c₀) (padTrue x) := by
        dsimp only [violInd]; by_cases hv : Φ₀.Violates x c₀ <;> simp [hv, hv_iff]
      rw [hviol, hcf (padTrue x)]
      refine Finset.sum_congr rfl fun T _ => by rw [hproj_bm]
    rw [heq_fn]
    exact hasDegLE_sum S fun T hT => hasDegLE_monomial (cf T) (le_trans (hproj_card T) (hS T hT))

private theorem mobiusCoef_liftMonom {F : Type} [Field F] {N₀ b : Nat}
    (h : (Fin (N₀ + (b + 1)) → Bool) → F) (K₀ : Finset (Fin N₀)) :
    mobiusCoef (fun x : Fin N₀ → Bool =>
      mobiusCoef (fun y : Fin (b + 1) → Bool => h (Fin.addCases x y)) Finset.univ) K₀ =
    mobiusCoef h (K₀.image (Fin.castAdd (b + 1)) ∪ Finset.univ.image (Fin.natAdd N₀)) := by
  classical
  let L := K₀.image (Fin.castAdd (b + 1))
  let Y : Finset (Fin (N₀ + (b + 1))) := Finset.univ.image (Fin.natAdd N₀)
  let K := L ∪ Y
  have hdisj : Disjoint L Y := by
    rw [Finset.disjoint_left]
    intro z hzL hzY
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hzY
    have hval := congrArg Fin.val hk
    dsimp [Fin.castAdd, Fin.natAdd] at hval; omega
  have hLcard : L.card = K₀.card := Finset.card_image_of_injective _ (castAdd_inj N₀ (b + 1))
  have hYcard : Y.card = b + 1 := by
    rw [Finset.card_image_of_injective _ (natAdd_inj N₀ (b + 1)), Finset.card_univ, Fintype.card_fin]
  have hKcard : K.card = K₀.card + (b + 1) := by
    rw [Finset.card_union_of_disjoint hdisj, hLcard, hYcard]
  have hUcard : (Finset.univ : Finset (Fin (b + 1))).card = b + 1 := Fintype.card_fin _
  unfold mobiusCoef
  have hlhs : (∑ Sx ∈ K₀.powerset, (-1 : F) ^ (K₀.card - Sx.card) *
      ∑ Sy ∈ (Finset.univ : Finset (Fin (b + 1))).powerset,
        (-1 : F) ^ ((Finset.univ : Finset (Fin (b + 1))).card - Sy.card) *
          h (Fin.addCases (indVec Sx) (indVec Sy))) =
      ∑ p ∈ K₀.powerset ×ˢ (Finset.univ : Finset (Fin (b + 1))).powerset,
        (-1 : F) ^ ((K₀.card - p.1.card) + (b + 1 - p.2.card)) *
          h (Fin.addCases (indVec p.1) (indVec p.2)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨Sx, Sy⟩ _ => ?_
    rw [hUcard, pow_add]; ring
  rw [hlhs]
  refine Finset.sum_bij (fun p _ =>
      p.1.image (Fin.castAdd (b + 1)) ∪ p.2.image (Fin.natAdd N₀)) ?_ ?_ ?_ ?_
  · rintro ⟨Sx, Sy⟩ hp
    obtain ⟨hSx, _⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_powerset] at hSx ⊢
    exact Finset.union_subset
      ((Finset.image_subset_image hSx).trans Finset.subset_union_left)
      ((Finset.image_subset_image (Finset.subset_univ Sy)).trans Finset.subset_union_right)
  · rintro ⟨Sx₁, Sy₁⟩ _ ⟨Sx₂, Sy₂⟩ _ heq
    have hSx : Sx₁ = Sx₂ := by
      ext i
      have hm : Fin.castAdd (b + 1) i ∈
          Sx₁.image (Fin.castAdd (b + 1)) ∪ Sy₁.image (Fin.natAdd N₀) ↔
          Fin.castAdd (b + 1) i ∈
          Sx₂.image (Fin.castAdd (b + 1)) ∪ Sy₂.image (Fin.natAdd N₀) := by rw [heq]
      have noL : ∀ Sy : Finset (Fin (b + 1)),
          Fin.castAdd (b + 1) i ∉ Sy.image (Fin.natAdd N₀) := fun Sy h => by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
        have hv := congrArg Fin.val hk; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega
      simp only [Finset.mem_union, Finset.mem_image, noL, or_false] at hm
      exact ⟨fun h => by obtain ⟨j, hj, hij⟩ := hm.mp ⟨i, h, rfl⟩; exact castAdd_inj N₀ (b + 1) hij ▸ hj,
             fun h => by obtain ⟨j, hj, hij⟩ := hm.mpr ⟨i, h, rfl⟩; exact castAdd_inj N₀ (b + 1) hij ▸ hj⟩
    have hSy : Sy₁ = Sy₂ := by
      ext k
      have hm : Fin.natAdd N₀ k ∈
          Sx₁.image (Fin.castAdd (b + 1)) ∪ Sy₁.image (Fin.natAdd N₀) ↔
          Fin.natAdd N₀ k ∈
          Sx₂.image (Fin.castAdd (b + 1)) ∪ Sy₂.image (Fin.natAdd N₀) := by rw [heq]
      have noR : ∀ Sx : Finset (Fin N₀),
          Fin.natAdd N₀ k ∉ Sx.image (Fin.castAdd (b + 1)) := fun Sx h => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        have hv := congrArg Fin.val hi; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega
      simp only [Finset.mem_union, Finset.mem_image, noR, false_or] at hm
      exact ⟨fun h => by obtain ⟨k', hk', hkk⟩ := hm.mp ⟨k, h, rfl⟩; exact natAdd_inj N₀ (b + 1) hkk ▸ hk',
             fun h => by obtain ⟨k', hk', hkk⟩ := hm.mpr ⟨k, h, rfl⟩; exact natAdd_inj N₀ (b + 1) hkk ▸ hk'⟩
    exact Prod.ext hSx hSy
  · intro S hS
    have hSK : S ⊆ K := Finset.mem_powerset.mp hS
    let Sx := K₀.filter fun i => Fin.castAdd (b + 1) i ∈ S
    let Sy := (Finset.univ : Finset (Fin (b + 1))).filter fun k => Fin.natAdd N₀ k ∈ S
    refine ⟨(Sx, Sy), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
    ext z
    simp only [Finset.mem_union, Finset.mem_image, Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, ⟨_, hiS⟩, rfl⟩ | ⟨k, hkS, rfl⟩)
      · exact hiS
      · exact hkS
    · intro hzS
      rcases Finset.mem_union.mp (hSK hzS) with hzL | hzY
      · obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp hzL
        exact Or.inl ⟨i, ⟨hiK, hzS⟩, rfl⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzY
        exact Or.inr ⟨k, hzS, rfl⟩
  · rintro ⟨Sx, Sy⟩ hp
    obtain ⟨hSx, _⟩ := Finset.mem_product.mp hp
    have hSxle : Sx.card ≤ K₀.card := Finset.card_le_card (Finset.mem_powerset.mp hSx)
    have hSyle : Sy.card ≤ b + 1 := by
      calc Sy.card ≤ (Finset.univ : Finset (Fin (b + 1))).card := Finset.card_le_univ _
        _ = b + 1 := Fintype.card_fin _
    have hdS : Disjoint (Sx.image (Fin.castAdd (b + 1))) (Sy.image (Fin.natAdd N₀)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hz2
      have hv := congrArg Fin.val hk; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega
    have hScard : (Sx.image (Fin.castAdd (b + 1)) ∪ Sy.image (Fin.natAdd N₀)).card =
        Sx.card + Sy.card := by
      rw [Finset.card_union_of_disjoint hdS,
        Finset.card_image_of_injective _ (castAdd_inj N₀ (b + 1)),
        Finset.card_image_of_injective _ (natAdd_inj N₀ (b + 1))]
    have hexp : (K₀.card - Sx.card) + (b + 1 - Sy.card) =
        K.card - (Sx.image (Fin.castAdd (b + 1)) ∪ Sy.image (Fin.natAdd N₀)).card := by
      rw [hKcard, hScard]; omega
    have hind : Fin.addCases (indVec Sx) (indVec Sy) =
        indVec (Sx.image (Fin.castAdd (b + 1)) ∪ Sy.image (Fin.natAdd N₀)) := by
      funext z
      rcases lt_or_ge z.val N₀ with hlt | hge
      · let i : Fin N₀ := ⟨z.val, hlt⟩
        have hzeq : Fin.castAdd (b + 1) i = z := Fin.ext rfl
        rw [← hzeq, Fin.addCases_left]
        dsimp only [indVec]
        congr 1
        refine propext ⟨fun hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), fun hz => ?_⟩
        rcases Finset.mem_union.mp hz with h1 | h2
        · obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h1; exact castAdd_inj N₀ (b + 1) hij ▸ hj
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
          have hv := congrArg Fin.val hk; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega
      · let k : Fin (b + 1) := ⟨z.val - N₀, by omega⟩
        have hzeq : Fin.natAdd N₀ k = z := Fin.ext (by dsimp [k]; omega)
        rw [← hzeq, Fin.addCases_right]
        dsimp only [indVec]
        congr 1
        refine propext ⟨fun hk => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk), fun hz => ?_⟩
        rcases Finset.mem_union.mp hz with h1 | h2
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
          have hv := congrArg Fin.val hi; dsimp [Fin.castAdd, Fin.natAdd] at hv; omega
        · obtain ⟨k', hk', hkk⟩ := Finset.mem_image.mp h2; exact natAdd_inj N₀ (b + 1) hkk ▸ hk'
    rw [hexp, hind]

/-- **Complete Any-Field Refutation of `PitassiRobereStronglyExpMonoLB.NSGapStep` (`not_nsGapStep`):**
For EVERY field `F` and EVERY parameter triple `(a, b, M : Nat)`, `NSGapStep F a b M` is false:
requiring the bad-pattern restriction degree `b` to stay bounded by a constant independent of the
CSP size fails on dummy-padded `MOD_p` Tseitin instances over every field `F`. -/
theorem not_nsGapStep (F : Type) [Field F] (a b M : Nat) : ¬ NSGapStep F a b M := by
  classical
  intro hstep
  let p : Nat := if (2 : F) = 0 then 3 else 2
  have hp_prime : Nat.Prime p := by
    by_cases h2 : (2 : F) = 0
    · simp [p, h2]; exact by decide
    · simp [p, h2]; exact by decide
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpF : (p : F) ≠ 0 := by
    by_cases h2 : (2 : F) = 0
    · have h3 : ((3 : Nat) : F) = (2 : F) + 1 := by norm_num
      simp only [p, h2, ↓reduceIte]
      rw [h3, h2, zero_add]
      exact one_ne_zero
    · simp [p, h2]
  let d : Nat := a * b + 1
  let w : Nat := 22 * (p - 1)
  let n : Nat := max (200000000 * p ^ 2) (200 * (d + w + 2))
  let Φ₀ := bwCSP p n
  have hU₀ : Φ₀.Unsat := (cnfToLocalCSP_unsat_iff _).mpr (explicitModMTseitinCNF_unsat hp2 n)
  have hno₀ : ¬ NSRefutation F Φ₀ d := by
    intro hns
    obtain ⟨_, _, _, hw_all, _⟩ := explicitModMTseitinCNF_props (m := p) hp2
    obtain ⟨π, hdeg⟩ := nsRefutation_to_algNS (hw_all n) hns
    have hexp := (explicitModMTseitinCNF_exp_size_lb (RingHom.id F) hp2 hpF).2 n (le_max_left _ _)
    have hlb := hexp.2.2 π
    have hd_lt : d + w < n / 200 := by
      have h1 : 200 * (d + w + 2) ≤ n := le_max_right _ _
      dsimp only [w, d] at h1 ⊢; omega
    omega
  let Φ := dummyExtCSP Φ₀ b
  have hU : Φ.Unsat := dummyExtCSP_unsat hU₀ b
  have hno : ¬ NSRefutation F Φ d := not_nsRefutation_dummyExt hno₀
  obtain ⟨D, hD, ⟨W⟩⟩ := hstep Φ d hU hno
  have hb_lt_D : b < D := by
    by_contra hle
    have hDa : a * D ≤ a * b := Nat.mul_le_mul_left a (by omega)
    dsimp only [d] at hD; omega
  have hW_coef : mobiusCoef W.h W.K ≠ 0 := by
    rw [mobiusCoef_eq_of_rep W.rep W.K]; simp [W.K_mem, W.coef_K]
  by_cases hall_dummy : ∀ k : Fin (b + 1), Fin.natAdd (explicitModMTseitinVars p n) k ∈ W.K
  · let N₀ := explicitModMTseitinVars p n
    let Kx : Finset (Fin N₀) := W.K.preimage (Fin.castAdd (b + 1))
      (fun _ _ _ _ h => castAdd_inj N₀ (b + 1) h)
    have hmem : ∀ i : Fin N₀, i ∈ Kx ↔ Fin.castAdd (b + 1) i ∈ W.K := fun i => Finset.mem_preimage
    have hWK_eq : Kx.image (Fin.castAdd (b + 1)) ∪ Finset.univ.image (Fin.natAdd N₀) = W.K := by
      ext z
      simp only [Finset.mem_union, Finset.mem_image, hmem, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨k, rfl⟩)
        · exact hi
        · exact hall_dummy k
      · intro hz
        rcases lt_or_ge z.val N₀ with hlt | hge
        · left; exact ⟨⟨z.val, hlt⟩, hz, Fin.ext rfl⟩
        · right; refine ⟨⟨z.val - N₀, by omega⟩, Fin.ext (by dsimp; omega)⟩
    let f : (Fin N₀ → Bool) → F := fun x =>
      mobiusCoef (fun y : Fin (b + 1) → Bool => W.h (Fin.addCases x y)) Finset.univ
    have hf_Kx : mobiusCoef f Kx ≠ 0 := by
      have hmc := mobiusCoef_liftMonom W.h Kx
      rw [hWK_eq] at hmc
      exact hmc ▸ hW_coef
    have hf_zero : ∀ x₀ : Fin N₀ → Bool, f x₀ = 0 := by
      intro x₀
      obtain ⟨c₀, hc₀⟩ := hU₀ x₀
      let β₀ := Φ₀.restrict c₀ x₀
      let β : Φ.scope (.inl c₀) → Bool := fun i => x₀ ⟨i.1.val, by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.2
        have hv := congrArg Fin.val hj; dsimp at hv; omega⟩
      have hβ_mem : β ∈ badPatterns Φ (.inl c₀) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [LocalCSP.Violates, dummyExtCSP, LocalCSP.restrict, Φ, β] at hc₀ ⊢
        exact hc₀
      obtain ⟨S', hS'rep, hS'deg, _⟩ := W.restrict_rep (.inl c₀) β hβ_mem
      have hS'deg' : HasDegLE (fun z => W.h (override Φ (.inl c₀) β z)) b := ⟨S', hS'deg, hS'rep⟩
      have hov_agree : ∀ (x : Fin N₀ → Bool) (y : Fin (b + 1) → Bool),
          override Φ (.inl c₀) β (Fin.addCases x y) = Fin.addCases (override Φ₀ c₀ β₀ x) y := by
        intro x y
        funext z
        rcases lt_or_ge z.val N₀ with hlt | hge
        · let j : Fin N₀ := ⟨z.val, hlt⟩
          have hzeq : Fin.castAdd (b + 1) j = z := Fin.ext rfl
          rw [← hzeq, Fin.addCases_left]
          by_cases hjc : j ∈ Φ₀.scope c₀
          · have hzc : Fin.castAdd (b + 1) j ∈ Φ.scope (.inl c₀) :=
              Finset.mem_image.mpr ⟨j, hjc, rfl⟩
            simp [override, hzc, hjc, β, β₀, LocalCSP.restrict]
          · have hzc : Fin.castAdd (b + 1) j ∉ Φ.scope (.inl c₀) := fun hm => by
              obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hm
              exact hjc (castAdd_inj N₀ (b + 1) heq ▸ hj')
            simp [override, hzc, hjc, Fin.addCases_left]
        · let k : Fin (b + 1) := ⟨z.val - N₀, by omega⟩
          have hzeq : Fin.natAdd N₀ k = z := Fin.ext (by dsimp [k]; omega)
          have hzc : Fin.natAdd N₀ k ∉ Φ.scope (.inl c₀) := fun hm => by
            obtain ⟨j', _, heq⟩ := Finset.mem_image.mp hm
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          rw [← hzeq, Fin.addCases_right]
          have hov_z : override Φ (.inl c₀) β (Fin.addCases x y) (Fin.natAdd N₀ k) =
              Fin.addCases x y (Fin.natAdd N₀ k) := by
            dsimp only [override]
            split_ifs with hm
            · exact absurd hm hzc
            · rfl
          rw [hov_z, Fin.addCases_right]
      have hAx_zero : ∀ Ax : Finset (Fin N₀),
          mobiusCoef (fun x => f (override Φ₀ c₀ β₀ x)) Ax = 0 := by
        intro Ax
        have hlift : (fun x : Fin N₀ → Bool => f (override Φ₀ c₀ β₀ x)) =
            fun x => mobiusCoef (fun y => W.h (override Φ (.inl c₀) β (Fin.addCases x y)))
              Finset.univ := by
          funext x; simp only [f, hov_agree]
        rw [hlift, mobiusCoef_liftMonom (fun z => W.h (override Φ (.inl c₀) β z)) Ax]
        refine mobiusCoef_eq_zero_of_hasDegLE hS'deg' ?_
        have hYsub : (Finset.univ : Finset (Fin (b + 1))).image (Fin.natAdd N₀) ⊆
            Ax.image (Fin.castAdd (b + 1)) ∪
              (Finset.univ : Finset (Fin (b + 1))).image (Fin.natAdd N₀) :=
          Finset.subset_union_right
        have hYcard : ((Finset.univ : Finset (Fin (b + 1))).image (Fin.natAdd N₀)).card =
            b + 1 := by
          rw [Finset.card_image_of_injective _ (natAdd_inj N₀ (b + 1)),
            Finset.card_univ, Fintype.card_fin]
        have hle := Finset.card_le_card hYsub
        change b < (Ax.image (Fin.castAdd (b + 1)) ∪
          (Finset.univ : Finset (Fin (b + 1))).image (Fin.natAdd N₀)).card
        omega
      have hinv := mobius_inversion (fun x => f (override Φ₀ c₀ β₀ x)) x₀
      simp_rw [hAx_zero, zero_mul, Finset.sum_const_zero] at hinv
      have hov0 : override Φ₀ c₀ β₀ x₀ = x₀ := by
        funext i; by_cases hi : i ∈ Φ₀.scope c₀ <;> simp [override, hi, β₀, LocalCSP.restrict]
      rwa [hov0] at hinv
    have hK_z : mobiusCoef f Kx = 0 := by
      unfold mobiusCoef; simp [hf_zero]
    exact hf_Kx hK_z
  · push Not at hall_dummy
    obtain ⟨k, hk_not⟩ := hall_dummy
    let β_false : Φ.scope (.inr k) → Bool := fun _ => false
    have hβ_mem : β_false ∈ badPatterns Φ (.inr k) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [dummyExtCSP, Φ, β_false]
    obtain ⟨S', hS'rep, hS'deg, _⟩ := W.restrict_rep (.inr k) β_false hβ_mem
    have hS'deg' : HasDegLE (fun z => W.h (override Φ (.inr k) β_false z)) b := ⟨S', hS'deg, hS'rep⟩
    have hK_card : b < W.K.card := W.K_card.symm ▸ hb_lt_D
    have hmc_zero := mobiusCoef_eq_zero_of_hasDegLE hS'deg' hK_card
    have hmc_eq : mobiusCoef (fun z => W.h (override Φ (.inr k) β_false z)) W.K =
        mobiusCoef W.h W.K := by
      unfold mobiusCoef
      refine Finset.sum_congr rfl fun S hS => ?_
      have hov_ind : override Φ (.inr k) β_false (indVec S) = indVec S := by
        funext z
        by_cases hz : z ∈ Φ.scope (.inr k)
        · have hzeq : z = Fin.natAdd (explicitModMTseitinVars p n) k := Finset.mem_singleton.mp hz
          subst hzeq
          have hzS : Fin.natAdd (explicitModMTseitinVars p n) k ∉ S :=
            fun hm => hk_not (Finset.mem_powerset.mp hS hm)
          simp [override, hz, β_false, indVec, hzS]
        · simp [override, hz]
      dsimp only
      rw [hov_ind]
    exact hW_coef (hmc_eq.symm.trans hmc_zero)

/-! ## Section 2: Unconditional Any-Field `NS → mSP_𝔽` Lifting (`NSGapStepVar`) -/

/-- **Variable-Restriction Nullstellensatz-to-Gap Step (`NSGapStepVar`, Pitassi–Robere '18 /
Beimel–Weinreb '05):**
Whenever an unsatisfiable `LocalCSP N C` has no multilinear Nullstellensatz refutation of degree
`d` over `F`, it unconditionally admits an `AlgebraicGapWitness F Φ N (N - (d + 1)) (2 ^ N)` with
global-minus-restriction gap `N - (N - (d + 1)) = d + 1` whenever `d + 1 ≤ N`. -/
def NSGapStepVar (F : Type) [Field F] {N : Nat} {C : Type} [Fintype C]
    (Φ : LocalCSP N C) (d : Nat) : Prop :=
  Φ.Unsat → ¬ NSRefutation F Φ d → Nonempty (AlgebraicGapWitness F Φ N (N - (d + 1)) (2 ^ N))

/-- **Unconditional `NSGapStepVar` Theorem (`nsGapStepVar_unconditional`):**
Holds universally for every field `F` (arbitrary characteristic, including `char 2`), every
`LocalCSP N C`, and every degree `d`. -/
theorem nsGapStepVar_unconditional (F : Type) [Field F] {N : Nat} {C : Type} [Fintype C]
    (Φ : LocalCSP N C) (d : Nat) : NSGapStepVar F Φ d :=
  fun _ hno => algebraicGapWitness_of_not_nsRefutation Φ hno

/-- **Bidirectional Nullstellensatz-Degree ↔ Algebraic-Gap Equivalence (`gap_degree_equiv_ns_degree`):**
Up to constraint width `w`, the maximum Nullstellensatz refutation gap and algebraic-gap witness
gap `D - d'` coincide unconditionally over every field `F`:
1. (`¬ NS → Gap`) `¬ NSRefutation F Φ d` yields `AlgebraicGapWitness F Φ N (N - (d + 1)) (2 ^ N)`
   (with gap `N - (N - (d + 1)) = d + 1` whenever `Φ.Unsat`);
2. (`Gap → ¬ NS`) any `AlgebraicGapWitness F Φ D d' M` forces `D - d' ≤ d + w` for any degree-`d`
   `NSRefutation F Φ d`. -/
theorem gap_degree_equiv_ns_degree {F : Type} [Field F] {N w : Nat} {C : Type} [Fintype C]
    {Φ : LocalCSP N C} (hw : ∀ c, (Φ.scope c).card ≤ w) :
    (∀ d : Nat, Φ.Unsat → ¬ NSRefutation F Φ d →
      d + 1 ≤ N ∧ Nonempty (AlgebraicGapWitness F Φ N (N - (d + 1)) (2 ^ N))) ∧
    (∀ {d D d' M : Nat}, NSRefutation F Φ d →
      AlgebraicGapWitness F Φ D d' M → D - d' ≤ d + w) := by
  refine ⟨fun d hU hno => ?_, fun hNS W => ?_⟩
  · have hdN : d + 1 ≤ N := by
      by_contra hlt
      obtain ⟨p, hsum, hdeg⟩ := nsRefutation_of_unsat_topDeg (F := F) hU
      exact hno ⟨p, hsum, fun c => (hdeg c).mono (by omega)⟩
    exact ⟨hdN, algebraicGapWitness_of_not_nsRefutation Φ hno⟩
  · have hD := gap_degree_le_of_nsRefutation hNS hw W
    omega

/-- **Unconditional Any-Field `NS → mSP_𝔽` Lifting (`pr18_anyField_ns_to_msp_lifting`):**
Generalizes `BeimelWeinreb05DistinctCharMSPSepCore.ns_degree_lb_to_msp_lb` to arbitrary bad-pattern
multiplicity `B ≥ (badPatterns Φ c).card`: for EVERY field `F`, EVERY unsatisfiable `LocalCSP N C`,
EVERY `d` with `¬ NSRefutation F Φ d`, and EVERY index gadget `q ≥ 1`, any `MonotoneSpanProgram F`
separating `Search(Φ) ∘ Ind_{q+1}^N` satisfies `q ^ (d + 1) ≤ P.size * (B * 4 ^ N)`. -/
theorem pr18_anyField_ns_to_msp_lifting {F : Type} [Field F] {N d q B : Nat}
    {C : Type} [Fintype C] {Φ : LocalCSP N C} (hU : Φ.Unsat)
    (hB : ∀ c, (badPatterns Φ c).card ≤ B) (hno : ¬ NSRefutation F Φ d) (hq : 1 ≤ q)
    {P : MonotoneSpanProgram F (liftNumVars Φ (Fin (q + 1)))}
    (hP : MSPSeparatesLift Φ (indexGadget q) P) :
    q ^ (d + 1) ≤ P.size * (B * 4 ^ N) := by
  have hd_lt : d + 1 ≤ N := by
    by_contra hge
    obtain ⟨p, hsum, hdeg⟩ := nsRefutation_of_unsat_topDeg (F := F) hU
    exact hno ⟨p, hsum, fun c => (hdeg c).mono (by omega)⟩
  obtain ⟨W⟩ := algebraicGapWitness_of_not_nsRefutation (F := F) Φ hno
  have hlift := gap_lifting_of_separates W hB q hP
  have hpow_le : (q + 1) ^ (N - (d + 1)) ≤ 2 ^ N * q ^ (N - (d + 1)) := by
    calc (q + 1) ^ (N - (d + 1))
        ≤ (2 * q) ^ (N - (d + 1)) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (N - (d + 1)) * q ^ (N - (d + 1)) := Nat.mul_pow 2 q _
      _ ≤ 2 ^ N * q ^ (N - (d + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le N _))
  have h4N : 2 ^ N * 2 ^ N = 4 ^ N := by rw [← Nat.mul_pow]
  have hsplit : q ^ (d + 1) * q ^ (N - (d + 1)) = q ^ N := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hd_lt]
  have hchain : q ^ (d + 1) * q ^ (N - (d + 1)) ≤ (P.size * (B * 4 ^ N)) * q ^ (N - (d + 1)) := by
    calc q ^ (d + 1) * q ^ (N - (d + 1))
        = q ^ N := hsplit
      _ ≤ P.size * (B * (2 ^ N * (q + 1) ^ (N - (d + 1)))) := hlift
      _ ≤ P.size * (B * (2 ^ N * (2 ^ N * q ^ (N - (d + 1))))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_le))
      _ = (P.size * (B * (2 ^ N * 2 ^ N))) * q ^ (N - (d + 1)) := by ring
      _ = (P.size * (B * 4 ^ N)) * q ^ (N - (d + 1)) := by rw [h4N]
  exact Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hq)

/-- Three-symbol index gadget (`q = 2`, `Fin 3`) specialization of
`pr18_anyField_ns_to_msp_lifting`. -/
theorem pr18_anyField_ns_to_msp_ind3 {F : Type} [Field F] {N d B : Nat}
    {C : Type} [Fintype C] {Φ : LocalCSP N C} (hU : Φ.Unsat)
    (hB : ∀ c, (badPatterns Φ c).card ≤ B) (hno : ¬ NSRefutation F Φ d)
    {P : MonotoneSpanProgram F (liftNumVars Φ (Fin 3))}
    (hP : MSPSeparatesLift Φ (indexGadget 2) P) :
    2 ^ (d + 1) ≤ P.size * (B * 4 ^ N) :=
  pr18_anyField_ns_to_msp_lifting hU hB hno (by decide : 1 ≤ 2) hP

/-! ## Section 3: Explicit `2 ^ Ω(n)` Lower Bounds & Field-Characteristic Incomparability -/

/-- **Unconditional Explicit `2 ^ Ω(n)` Any-Field Lower Bound (`explicit_tseitin_msp_lb_anyField`):**
For every prime `p`, `bwFn p n` (`bwVars p n = O_p(n)` variables) has a polynomial `O_p(n ^ 3)`-row
monotone span program over `ZMod p` yet requires `2 ^ (n / 4) = 2 ^ Ω_p(bwVars p n)` rows over
**every** field `F` with `(p : F) ≠ 0` — proved unconditionally with zero `NSGapStep` hypothesis. -/
theorem explicit_tseitin_msp_lb_anyField (p : Nat) [Fact p.Prime] :
    (∃ C_v C_ub : Nat,
      (∀ n, bwVars p n ≤ C_v * (n + 2)) ∧
      (∀ n, minMSPSize (ZMod p) (bwFn p n) ≤ C_ub * (n + 2) ^ 3)) ∧
    (∀ (F : Type) [Field F], (p : F) ≠ 0 →
      ∀ n ≥ 200000000 * p ^ 2, 2 ^ (n / 4) ≤ minMSPSize F (bwFn p n)) :=
  ⟨bwFn_zmodP_poly_ub p, fun F _ hpF n hn => bwFn_exp_msp_lb p F hpF n hn⟩

/-- **Unconditional Explicit `mSP_{𝔽₂} ⋈ mSP_{𝔽₃}` Incomparability (`explicit_mod2_vs_mod3_msp_separation`):**
Specializes `beimel_weinreb_distinct_prime_msp_separation` cleanly to `p = 2` vs `q = 3`:
1. `bwFn 2 n` is `O(n ^ 3)` over `𝔽₂` (hence in `P/poly`) yet `≥ 2 ^ (n / 4)` over `𝔽₃`;
2. `bwFn 3 n` is `O(n ^ 3)` over `𝔽₃` yet `≥ 2 ^ (n / 4)` over `𝔽₂`. -/
theorem explicit_mod2_vs_mod3_msp_separation :
    (∃ C_v C_ub : Nat,
      (∀ n, bwVars 2 n ≤ C_v * (n + 2)) ∧
      (∀ n, minMSPSize (ZMod 2) (bwFn 2 n) ≤ C_ub * (n + 2) ^ 3) ∧
      (∀ n ≥ 800000000, 2 ^ (n / 4) ≤ minMSPSize (ZMod 3) (bwFn 2 n)) ∧
      (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (bwVars 2 n) ^ k < minMSPSize (ZMod 3) (bwFn 2 n))) ∧
    (∃ C_v C_ub : Nat,
      (∀ n, bwVars 3 n ≤ C_v * (n + 2)) ∧
      (∀ n, minMSPSize (ZMod 3) (bwFn 3 n) ≤ C_ub * (n + 2) ^ 3) ∧
      (∀ n ≥ 1800000000, 2 ^ (n / 4) ≤ minMSPSize (ZMod 2) (bwFn 3 n)) ∧
      (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (bwVars 3 n) ^ k < minMSPSize (ZMod 2) (bwFn 3 n))) :=
  beimel_weinreb_distinct_prime_msp_separation 2 3 (by decide)

/-- **All Distinct-Prime `mSP_{𝔽_p} ⋈ mSP_{𝔽_q}` Incomparability
(`explicit_distinct_prime_msp_separation`):**
For every pair of distinct primes `p ≠ q`, `mSP_{𝔽_p}` and `mSP_{𝔽_q}` are superpolynomially and
strongly exponentially incomparable in both directions. -/
theorem explicit_distinct_prime_msp_separation (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    (∃ C_v C_ub : Nat,
      (∀ n, bwVars p n ≤ C_v * (n + 2)) ∧
      (∀ n, minMSPSize (ZMod p) (bwFn p n) ≤ C_ub * (n + 2) ^ 3) ∧
      (∀ n ≥ 200000000 * p ^ 2, 2 ^ (n / 4) ≤ minMSPSize (ZMod q) (bwFn p n)) ∧
      (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (bwVars p n) ^ k < minMSPSize (ZMod q) (bwFn p n))) ∧
    (∃ C_v C_ub : Nat,
      (∀ n, bwVars q n ≤ C_v * (n + 2)) ∧
      (∀ n, minMSPSize (ZMod q) (bwFn q n) ≤ C_ub * (n + 2) ^ 3) ∧
      (∀ n ≥ 200000000 * q ^ 2, 2 ^ (n / 4) ≤ minMSPSize (ZMod p) (bwFn q n)) ∧
      (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (bwVars q n) ^ k < minMSPSize (ZMod p) (bwFn q n))) :=
  beimel_weinreb_distinct_prime_msp_separation p q hne

/-- **Unconditional `𝔽₂` `P/poly` Upper Bound vs. Every `char ≠ 2` Field Exponential Lower Bound
(`explicit_expander_f2_ub_vs_any_nonchar2_lb`):**
Bridges `StronglyExpMonotoneSpanAtlas.f2_msp_general_circuit` and `bwFn 2 n` unconditionally:
for every `n`, `bwFn 2 n` admits a cubic-size `mSP_{𝔽₂}` and a polynomial-size general Boolean
circuit (`InterpCircuit`), while over **every** field `F` with `(2 : F) ≠ 0`, every
`MonotoneSpanProgram F` requires `≥ 2 ^ (n / 4)` rows (unconditionally closing the gap noted in
`PNP.StronglyExpMonotoneSpanAtlas`). -/
theorem explicit_expander_f2_ub_vs_any_nonchar2_lb :
    (∃ C_v C_ub : Nat,
      (∀ n, bwVars 2 n ≤ C_v * (n + 2)) ∧
      (∀ n, ∃ P : MonotoneSpanProgram (ZMod 2) (bwVars 2 n),
        MSPComputes P (bwFn 2 n) ∧ P.size ≤ C_ub * (n + 2) ^ 3 ∧
        ∃ Cg : InterpCircuit (bwVars 2 n), Cg.WellFormed ∧
          Cg.size ≤ (P.rows + 2) * (9 * (P.rows + 1) ^ 2 + 6 * (P.rows + 1)) + P.rows + 2 ∧
          ∀ u, Cg.eval u = bwFn 2 n u)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      ∀ n ≥ 800000000, 2 ^ (n / 4) ≤ minMSPSize F (bwFn 2 n)) := by
  obtain ⟨C_v, C_ub, hCv, hCub⟩ := bwFn_zmodP_poly_ub 2
  refine ⟨⟨C_v, C_ub, hCv, fun n => ?_⟩, fun F _ h2F n hn => bwFn_exp_msp_lb 2 F h2F n hn⟩
  have hne : ∃ m : Nat, MSPSizeLE (ZMod 2) (bwFn 2 n) m :=
    ⟨(bwUBMSP 2 n).size, bwUBMSP 2 n, (bwUBMSP_spec 2 n).1, le_rfl⟩
  obtain ⟨P, hPcomp, hPsz⟩ := Nat.sInf_mem hne
  have hP_le : P.size ≤ C_ub * (n + 2) ^ 3 := le_trans hPsz (hCub n)
  obtain ⟨Cg, hWF, hCg_sz, hCg_ev⟩ := f2_msp_general_circuit P
  refine ⟨P, hPcomp, hP_le, Cg, hWF, hCg_sz, fun u => ?_⟩
  rw [hCg_ev u]
  apply Bool.eq_iff_iff.mpr
  rw [mspEvalBool_eq_true_iff, hPcomp u]

/-! ## Section 4: Choice-Free `decide` Witnesses (`Tseitin(K_4, odd)` over `𝔽₂` vs. `𝔽₃`) -/

/-- Complete graph `K_4` on `4` vertices and `6` edges `{(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)}`. -/
def k4Graph : TseitinGraph where
  numV := 4
  numE := 6
  endpoints
    | 0 => (0, 1)
    | 1 => (0, 2)
    | 2 => (0, 3)
    | 3 => (1, 2)
    | 4 => (1, 3)
    | 5 => (2, 3)
  no_self_loop e := by fin_cases e <;> decide

/-- Odd vertex charge on `K_4`: `true` at vertex `0`, `false` at vertices `1, 2, 3`. -/
def k4OddCharge : Fin 4 → Bool :=
  fun v => decide (v = 0)

/-- `k4OddCharge` has total parity `1` (`true`) over `𝔽₂`. -/
theorem k4OddCharge_sum_one :
    (∑ v : Fin 4, if k4OddCharge v then (1 : ZMod 2) else 0) = 1 := by
  decide

/-- Every vertex of `K_4` has exactly `3` incident edges. -/
theorem k4Graph_deg_le_3 (v : Fin 4) : (incident k4Graph v).card ≤ 3 := by
  fin_cases v <;> decide

/-- Explicit decidable check of `Tseitin(K_4, odd)` satisfaction on an edge bitmask `0..63`. -/
def k4MaskSatisfies (mask : Nat) : Bool :=
  (List.finRange 4).all fun v =>
    let incList := [0, 1, 2, 3, 4, 5].filter fun e : Nat =>
      let ep := match e with
        | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
        | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)
      ep.1 == v.val || ep.2 == v.val
    let par := (incList.countP fun e => mask.testBit e) % 2 == 1
    par == k4OddCharge v

/-- **Concrete `decide` Witness 1 (`tseitinK4_unsat`):**
`Tseitin(K_4, odd)` is unsatisfiable: all `64` edge assignments fail (verified exhaustively by
`decide`), and `tseitinCSP k4Graph k4OddCharge` is formally `Unsat`. -/
theorem tseitinK4_unsat :
    (List.range 64).all (fun m => !k4MaskSatisfies m) = true ∧
    (tseitinCSP k4Graph k4OddCharge).Unsat :=
  ⟨by decide, tseitinCSP_unsat k4Graph k4OddCharge k4OddCharge_sum_one⟩

/-- **Concrete Witness 2 (`tseitinK4_f2_deg1_ns_refutation`):**
Over `𝔽₂`, `Tseitin(K_4, odd)` admits a degree-`1` multilinear Nullstellensatz refutation
(verified directly against `NSRefutation` and `ZMod 2` bitmask evaluation). -/
theorem tseitinK4_f2_deg1_ns_refutation :
    NSRefutation (ZMod 2) (tseitinCSP k4Graph k4OddCharge) 1 :=
  (tseitinNSCert k4Graph k4OddCharge k4OddCharge_sum_one k4Graph_deg_le_3).nsRefutation

private theorem zmod3_deg1_parity_zero (χ : Bool) (a0 a1 a2 a3 : ZMod 3)
    (h : ∀ b1 b2 b3 : Bool, (b1 ^^ b2 ^^ b3) = χ →
      a0 + (if b1 then a1 else 0) + (if b2 then a2 else 0) + (if b3 then a3 else 0) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  revert χ a0 a1 a2 a3 h
  decide

private def k4EdgeTriple : Fin 4 → Fin 6 × Fin 6 × Fin 6
  | 0 => (0, 1, 2)
  | 1 => (0, 3, 4)
  | 2 => (1, 3, 5)
  | 3 => (2, 4, 5)

private theorem k4EdgeTriple_distinct (v : Fin 4) :
    (k4EdgeTriple v).1 ≠ (k4EdgeTriple v).2.1 ∧
    (k4EdgeTriple v).1 ≠ (k4EdgeTriple v).2.2 ∧
    (k4EdgeTriple v).2.1 ≠ (k4EdgeTriple v).2.2 := by
  fin_cases v <;> decide

private theorem k4EdgeTriple_incident (v : Fin 4) (e : Fin 6) :
    e ∈ incident k4Graph v ↔
      e = (k4EdgeTriple v).1 ∨ e = (k4EdgeTriple v).2.1 ∨ e = (k4EdgeTriple v).2.2 := by
  have hm : ∀ (v' : Fin k4Graph.numV) (e' : Fin k4Graph.numE),
      e' ∈ incident k4Graph v' ↔
        (k4Graph.endpoints e').1 = v' ∨ (k4Graph.endpoints e').2 = v' := by
    intro v' e'; dsimp only [incident]; rw [Finset.mem_filter]; simp
  refine (hm v e).trans ?_
  fin_cases v <;> fin_cases e <;> (dsimp [k4Graph, k4EdgeTriple]; decide)

private def k4ProbeAssign (e1 e2 e3 : Fin 6) (b1 b2 b3 : Bool) (e : Fin 6) : Bool :=
  if e = e1 then b1 else if e = e2 then b2 else if e = e3 then b3 else false

private theorem bool_xor_sum_eq_zero (b1 b2 b3 χ : Bool) (hpar : (b1 ^^ b2 ^^ b3) = χ) :
    (if b1 then (1 : ZMod 2) else 0) +
      ((if b2 then 1 else 0) + (if b3 then 1 else 0)) + (if χ then 1 else 0) = 0 := by
  revert hpar; cases b1 <;> cases b2 <;> cases b3 <;> cases χ <;> decide

/-- **Concrete `decide`-Backed Refutation (`tseitinK4_f3_no_deg1_ns`):**
Over `𝔽₃`, `Tseitin(K_4, odd)` admits **NO** degree-`1` multilinear Nullstellensatz refutation:
because each vertex of `K_4` has `3` incident edges, any degree-`≤ 1` `ZMod 3` function vanishing
on all `4` parity-satisfying assignments of vertex `v` is forced identically to `0` by
`zmod3_deg1_parity_zero`. -/
theorem tseitinK4_f3_no_deg1_ns :
    ¬ NSRefutation (ZMod 3) (tseitinCSP k4Graph k4OddCharge) 1 := by
  rintro ⟨p, hsum, hdeg⟩
  let zFalse : Fin 6 → Bool := fun _ => false
  have hzero_term : ∀ v : Fin 4,
      p v zFalse * violInd (tseitinCSP k4Graph k4OddCharge) v zFalse = 0 := by
    intro v
    let g : (Fin 6 → Bool) → ZMod 3 :=
      fun z => p v z * violInd (tseitinCSP k4Graph k4OddCharge) v z
    have hg_deg : HasDegLE g 1 := hdeg v
    let c0 : ZMod 3 := mobiusCoef g ∅
    let ce : Fin 6 → ZMod 3 := fun e => mobiusCoef g {e}
    have hg_lin : ∀ z : Fin 6 → Bool,
        g z = c0 + ∑ e : Fin 6, (if z e then ce e else 0) := by
      intro z
      rw [mobius_inversion g z]
      have hsub : (Finset.univ : Finset (Finset (Fin 6))) =
          {∅} ∪ Finset.univ.image (singletonEmb 6) ∪
            Finset.univ.filter (fun T : Finset (Fin 6) => 1 < T.card) := by
        ext T
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          singletonEmb_apply, Finset.mem_filter, true_and, true_iff]
        by_cases hgt : 1 < T.card
        · exact Or.inr hgt
        · left
          have hle : T.card ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
          · exact Or.inl (Finset.card_eq_zero.mp h0)
          · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1; exact Or.inr ⟨e, rfl⟩
      have hd12 : Disjoint ({∅} : Finset (Finset (Fin 6))) (Finset.univ.image (singletonEmb 6)) := by
        rw [Finset.disjoint_left]; simp
      have hd_big : Disjoint ({∅} ∪ Finset.univ.image (singletonEmb 6))
          (Finset.univ.filter fun T : Finset (Fin 6) => 1 < T.card) := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        have hgt := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · rw [Finset.mem_singleton.mp h] at hgt; simp at hgt
        · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h; simp at hgt
      rw [hsub, Finset.sum_union hd_big, Finset.sum_union hd12, Finset.sum_singleton]
      have hbig0 : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 6) => 1 < T.card),
          mobiusCoef g T * boolMonomial T z) = 0 :=
        Finset.sum_eq_zero fun T hT => by
          rw [mobiusCoef_eq_zero_of_hasDegLE hg_deg (Finset.mem_filter.mp hT).2, zero_mul]
      have himg : (∑ T ∈ Finset.univ.image (singletonEmb 6), mobiusCoef g T * boolMonomial T z) =
          ∑ e : Fin 6, (if z e then ce e else 0) := by
        rw [Finset.sum_image (fun a _ b _ h => (singletonEmb 6).injective h)]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [ce, singletonEmb_apply, boolMonomial]
        cases hze : z e <;> simp [hze]
      have h0_bm : boolMonomial (F := ZMod 3) ∅ z = 1 := by simp [boolMonomial]
      rw [hbig0, add_zero, himg, h0_bm, mul_one]
    let e1 : Fin 6 := (k4EdgeTriple v).1
    let e2 : Fin 6 := (k4EdgeTriple v).2.1
    let e3 : Fin 6 := (k4EdgeTriple v).2.2
    have hne : e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 := k4EdgeTriple_distinct v
    have hno_viol : ∀ (b1 b2 b3 : Bool),
        (b1 ^^ b2 ^^ b3) = k4OddCharge v → g (k4ProbeAssign e1 e2 e3 b1 b2 b3) = 0 := by
      intro b1 b2 b3 hpar
      let z := k4ProbeAssign e1 e2 e3 b1 b2 b3
      have hz1 : z e1 = b1 := by simp [z, k4ProbeAssign]
      have hz2 : z e2 = b2 := by simp [z, k4ProbeAssign, hne.1.symm]
      have hz3 : z e3 = b3 := by simp [z, k4ProbeAssign, hne.2.1.symm, hne.2.2.symm]
      have hinc' : ∀ e : Fin 6, e ∈ incident k4Graph v ↔ e ∈ ({e1, e2, e3} : Finset (Fin 6)) :=
        fun e => (k4EdgeTriple_incident v e).trans
          (by simp [e1, e2, e3, Finset.mem_insert, Finset.mem_singleton, or_assoc])
      have hinc : incident k4Graph v = ({e1, e2, e3} : Finset (Fin 6)) := Finset.ext hinc'
      have hv2 : violInd (F := ZMod 2) (tseitinCSP k4Graph k4OddCharge) v z = 0 := by
        refine (tseitin_violInd k4Graph k4OddCharge v z).trans ?_
        rw [hinc]
        change (∑ e ∈ ({e1, e2, e3} : Finset (Fin 6)), if z e then (1 : ZMod 2) else 0) +
          (if k4OddCharge v then 1 else 0) = 0
        rw [Finset.sum_insert (by simp [hne.1, hne.2.1]),
          Finset.sum_insert (by simp [hne.2.2]), Finset.sum_singleton, hz1, hz2, hz3]
        exact bool_xor_sum_eq_zero b1 b2 b3 (k4OddCharge v) hpar
      have hnv : ¬ (tseitinCSP k4Graph k4OddCharge).Violates z v := by
        intro hv
        have h1 : violInd (F := ZMod 2) (tseitinCSP k4Graph k4OddCharge) v z = 1 := by
          simp [violInd, hv]
        rw [hv2] at h1
        exact zero_ne_one h1
      change g z = 0
      dsimp only [g, violInd]
      simp [hnv]
    have hc_base : c0 = 0 ∧ ce e1 = 0 ∧ ce e2 = 0 ∧ ce e3 = 0 := by
      refine zmod3_deg1_parity_zero (k4OddCharge v) c0 (ce e1) (ce e2) (ce e3) fun b1 b2 b3 hpar => ?_
      have hg0 := hno_viol b1 b2 b3 hpar
      rw [hg_lin] at hg0
      let z := k4ProbeAssign e1 e2 e3 b1 b2 b3
      have hother : ∑ e ∈ Finset.univ.filter (fun e => e ≠ e1 ∧ e ≠ e2 ∧ e ≠ e3),
          (if z e then ce e else 0) = 0 :=
        Finset.sum_eq_zero fun e he => by
          have hm := (Finset.mem_filter.mp he).2
          simp [z, k4ProbeAssign, hm.1, hm.2.1, hm.2.2]
      have hz1 : k4ProbeAssign e1 e2 e3 b1 b2 b3 e1 = b1 := by simp [k4ProbeAssign]
      have hz2 : k4ProbeAssign e1 e2 e3 b1 b2 b3 e2 = b2 := by
        simp [k4ProbeAssign, hne.1.symm]
      have hz3 : k4ProbeAssign e1 e2 e3 b1 b2 b3 e3 = b3 := by
        simp [k4ProbeAssign, hne.2.1.symm, hne.2.2.symm]
      have hpart : (Finset.univ : Finset (Fin 6)) =
          {e1, e2, e3} ∪ Finset.univ.filter (fun e => e ≠ e1 ∧ e ≠ e2 ∧ e ≠ e3) := by
        ext e; simp [or_iff_not_imp_left]; tauto
      have hdisj : Disjoint ({e1, e2, e3} : Finset (Fin 6))
          (Finset.univ.filter fun e => e ≠ e1 ∧ e ≠ e2 ∧ e ≠ e3) := by
        rw [Finset.disjoint_left]; simp
      rw [hpart, Finset.sum_union hdisj] at hg0
      change c0 + ((∑ x ∈ ({e1, e2, e3} : Finset (Fin 6)),
          if k4ProbeAssign e1 e2 e3 b1 b2 b3 x then ce x else 0) +
        ∑ e ∈ Finset.univ.filter (fun e => e ≠ e1 ∧ e ≠ e2 ∧ e ≠ e3),
          if z e then ce e else 0) = 0 at hg0
      rw [hother, add_zero, Finset.sum_insert (by simp [hne.1, hne.2.1]),
        Finset.sum_insert (by simp [hne.2.2]), Finset.sum_singleton, hz1, hz2, hz3] at hg0
      simpa only [← add_assoc] using hg0
    have hgf : g zFalse = c0 := by
      rw [hg_lin]
      have : (∑ e : Fin 6, if zFalse e then ce e else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => by simp [zFalse]
      rw [this, add_zero]
    exact hgf.trans hc_base.1
  have hz : (∑ v : Fin 4, p v zFalse * violInd (tseitinCSP k4Graph k4OddCharge) v zFalse) = 1 :=
    hsum zFalse
  simp_rw [hzero_term, Finset.sum_const_zero] at hz
  exact one_ne_zero hz.symm

/-- **Choice-Free Cross-Field Threshold & Coalition Witnesses (`k4_u24_fano_decide_witnesses`):**
Combines `Tseitin(K_4, odd)` unsatisfiability + `𝔽₂` parity certificate with
`BeimelWeinreb05DistinctCharMSPSepCore.u24_threshold_f3_vs_f2_witness` (`U_{2,3}`/`U_{2,4}`) and
`fano_f2_vs_f3_coalition_witness` (`Fano` plane `𝔽₂` vs. `𝔽₃`). -/
theorem k4_u24_fano_decide_witnesses :
    (List.range 64).all (fun m => !k4MaskSatisfies m) = true ∧
    (∑ v : Fin 4, if k4OddCharge v then (1 : ZMod 2) else 0) = 1 ∧
    (allAssign3.all fun x => span3x2 3 (0, 1) (1, 1) (1, 2) (1, 0) x == threshold2of3 x) = true ∧
    (allAssign4.all fun x =>
      span4x2 5 (0, 1) (1, 1) (1, 2) (1, 3) (1, 0) x == threshold2of4 x) = true ∧
    allAssign6.countP (fun x => PNP.Gal01SuperpolyMonoSpanLBTheorem.fanoAccessFn x) = 41 ∧
    fanoTripleSpansTarget 2 = false ∧
    fanoTripleSpansTarget 3 = true :=
  ⟨by decide, k4OddCharge_sum_one, u24_threshold_f3_vs_f2_witness.1,
    u24_threshold_f3_vs_f2_witness.2.2.1, fano_f2_vs_f3_coalition_witness.1,
    fano_f2_vs_f3_coalition_witness.2.1, fano_f2_vs_f3_coalition_witness.2.2⟩

end PNP.PitassiRobereAnyFieldSpanLifting
