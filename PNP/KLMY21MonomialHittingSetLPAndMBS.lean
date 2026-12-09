/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BBCMWQuantumQueryPolyCore
import PNP.RationalPolyhedronBitSizeCore

/-!
# Monomial Hitting-Set Complexity, LP Duality, and Monotone Block Sensitivity (KLMY '21)

This module formalizes Sections 2 and 3.2–3.3 of Knop, Lovett, McGuire, and Yuan (*STOC 2021*,
pp. 113–122, https://doi.org/10.1145/3406325.3450999 ; arXiv:2010.08994v2), establishing the
multilinear representation theory, the four combinatorial/LP complexity measures (`MBS`, `FMBS`,
`FHSC`, `HSC`), strong LP duality, the quadratic fractional-vs-integral theorem, and the greedy
hitting-set theorem:

1. **Multilinear Expansion, Möbius Inversion, & Restrictions (`Section 1`):**
   - Canonical Möbius coefficients `mlCoeff f S`, exact multilinear expansion `mlCoeff_eval`,
     uniqueness `mlCoeff_unique`, integrality `mlCoeff_bool_int` for `{0, 1}`-valued functions,
     sparsity `spar f`, non-constant monomial system `nonconstMonos f` (`M(f)`), and `L₁` norm
     `mlL1Norm f`.
   - Exact coefficient formulas under upward fixing `restrictAtOne f z` and single-bit restrictions
     `restrictBit f i b`, proving `|M(f|_{x_i = 1})| ≤ |M(f)|`, `spar(f|_{x_i = b}) ≤ spar(f)`,
     and exact monomial removal `nonconstMonos (restrictBit f i false) = (nonconstMonos f).filter
     (fun S => i ∉ S)`.
2. **Sensitive Blocks `W(f, z)` and Claim 2.1 (`Section 2`):**
   - Formalizes `W f z` (`{w ⊆ [n] \ z | f(z ∨ w) ≠ f(z)}`) and proves **Claim 2.1**
     (`claim_2_1_minimal_W_iff_minimal_M`): `w` is minimal in `W(f, z)` iff `w` is minimal in
     `M(f_z)`.
3. **The Four Complexity Measures & LP Duality (`Section 3`, Claim 2.15):**
   - Defines `mbsAt`/`mbs` (`MBS`), `hscAt`/`hsc` (`HSC`), and fractional packing/covering LP
     values `fmbsAt`/`fmbs` (`FMBS`) and `fhscAt`/`fhsc` (`FHSC`) with exact handling of the empty
     set system `W = ∅` (`FMBS = FHSC = 0`) and corrected maximization of the hitting probability
     `p` in Definition 2.13 (fixing the printed "smallest" inversion).
   - Proves exact LP attainment via compactness and strong duality `FMBS(f, z) = FHSC(f, z)`
     (**Claim 2.15**) via `PNP.RationalPolyhedronBitSizeCore.farkas_affine_iff` over `ℚ`, together
     with equivalence to smooth/hitting probability distributions (`fmbsAt_smooth_dist_iff`,
     `fhscAt_hitting_dist_iff`).
4. **Fractional-vs-Integral MBS (`Section 4`, Claim 3.5 & Lemma 3.2):**
   - Proves **Claim 3.5** (`claim_3_5_smooth_noise_bound`) and **Lemma 3.2**
     (`lemma_3_2_fmbs_le_six_mbs_sq`): `FMBS(f) ≤ 6 · MBS(f)² ≤ 9 · MBS(f)²` unconditionally for
     every real-valued function `f : {0, 1}^n → ℝ`, using unordered pair counts `C(k, 2) p²`,
     explicit restriction `u_t \ w_t ⊆ [n] \ (z ∨ w_t)`, and clean handling of `FMBS(f) ≤ 6`.
5. **Heavy Hitting Coordinate, Restriction Monotonicity, & Greedy Hitting Set (`Section 5`,
   Claims 3.6–3.7 & Lemma 3.3):**
   - Proves **Claim 3.6** (`claim_3_6_heavy_hitting_coord`), **Claim 3.7**
     (`claim_3_7_fhsc_restrictBit_le`), and the repaired **Lemma 3.3**
     (`lemma_3_3_hsc_le_fmbs_mul_log`): tracking `|M(f')|` directly gives
     `HSC(f) ≤ ⌊FMBS(f) · ln |M(f)|⌋ + 1` for `|M(f)| ≥ 1` (and `0` when `|M(f)| = 0`), plus the
     explicit `f(x_0) = x_0` counterexample showing why the `+ 1` term is necessary when `r = 1`.
6. **Informative Examples (`Section 6`, `AND_n`, `OR_n`, Examples 2.16–2.17):**
   - `AND_n` and `OR_n`, the projective-plane separation (`mbsAt = 1` vs `fmbsAt = (m²+m+1)/(m+1)`,
     instantiated on the Fano plane `n = 7` with `7 / 3 > 1`), and even-`n` Majority (`fhscAt = 2`
     vs `hscAt = n/2 + 1`). (Examples 2.18–2.19 appear in `KLMY21SparsityMBSAndNonBoolExtensions`.)

## References

- Alexander Knop, Shachar Lovett, Sam McGuire, and Weiqiang Yuan (2021), *Log-rank and lifting for
  AND-functions*, Proc. 53rd ACM STOC, pp. 113–122, https://doi.org/10.1145/3406325.3450999 ;
  full version arXiv:2010.08994v2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.KLMY21MonomialHittingSetLPAndMBS

open scoped BigOperators
open Finset Matrix
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono mono_eq_ite mono_empty mono_mul)
open PNP.RationalPolyhedronBitSizeCore (farkas_affine_iff)

/-! ## Section 1: Assignments, Multilinear Expansion, Möbius Inversion, and Restrictions -/

section Multilinear

variable {n : ℕ}

/-- The all-zero Boolean assignment `0^n`. -/
def assignZero (n : ℕ) : Assignment n := fun _ => false

/-- The all-one Boolean assignment `1^n`. -/
def assignOne (n : ℕ) : Assignment n := fun _ => true

/-- Bitwise OR (union) of two Boolean assignments. -/
def assignOr (z w : Assignment n) : Assignment n := fun i => z i || w i

/-- Bitwise AND (intersection) of two Boolean assignments. -/
def assignAnd (z w : Assignment n) : Assignment n := fun i => z i && w i

/-- Indicator assignment of a finite subset `S ⊆ Fin n`. -/
def setToAssign (S : Finset (Fin n)) : Assignment n := fun i => decide (i ∈ S)

/-- Support subset `{i | x i = true}` of an assignment `x`. -/
def assignToSet (x : Assignment n) : Finset (Fin n) := Finset.univ.filter fun i => x i = true

/-- Two assignments are disjoint when no coordinate is `true` in both. -/
def assignDisjoint (z w : Assignment n) : Prop := ∀ i : Fin n, !(z i && w i)

/-- Membership in `assignToSet x` is `x i = true`. -/
@[simp] theorem mem_assignToSet (x : Assignment n) (i : Fin n) :
    i ∈ assignToSet x ↔ x i = true := by
  simp [assignToSet]

/-- `setToAssign` and `assignToSet` are left/right inverses. -/
@[simp] theorem assignToSet_setToAssign (S : Finset (Fin n)) :
    assignToSet (setToAssign S) = S := by
  ext i
  simp [assignToSet, setToAssign]

/-- `setToAssign (assignToSet x) = x`. -/
@[simp] theorem setToAssign_assignToSet (x : Assignment n) :
    setToAssign (assignToSet x) = x := by
  funext i
  cases hx : x i <;> simp [setToAssign, assignToSet, hx]

/-- `assignToSet` of `assignZero` is empty. -/
@[simp] theorem assignToSet_zero (n : ℕ) : assignToSet (assignZero n) = ∅ := by
  ext i; simp [assignToSet, assignZero]

/-- `setToAssign` of empty set is `assignZero`. -/
@[simp] theorem setToAssign_empty (n : ℕ) : setToAssign (∅ : Finset (Fin n)) = assignZero n := by
  funext i; simp [setToAssign, assignZero]

/-- `assignToSet` of `assignOr` is the union of supports. -/
@[simp] theorem assignToSet_or (z w : Assignment n) :
    assignToSet (assignOr z w) = assignToSet z ∪ assignToSet w := by
  ext i; simp [assignToSet, assignOr]

/-- `assignToSet` of `assignAnd` is the intersection of supports. -/
@[simp] theorem assignToSet_and (z w : Assignment n) :
    assignToSet (assignAnd z w) = assignToSet z ∩ assignToSet w := by
  ext i; simp [assignToSet, assignAnd]

/-- `assignOr` corresponds to union under `setToAssign`. -/
theorem assignOr_setToAssign (S T : Finset (Fin n)) :
    assignOr (setToAssign S) (setToAssign T) = setToAssign (S ∪ T) := by
  funext i; simp [assignOr, setToAssign]

/-- `assignOr` with `assignZero` on the right is the identity. -/
@[simp] theorem assignOr_zero_right (z : Assignment n) : assignOr z (assignZero n) = z := by
  funext i; simp [assignOr, assignZero]

/-- `assignOr` with `assignZero` on the left is the identity. -/
@[simp] theorem assignOr_zero_left (z : Assignment n) : assignOr (assignZero n) z = z := by
  funext i; simp [assignOr, assignZero]

/-- `assignDisjoint` is equivalent to disjointness of support sets. -/
theorem assignDisjoint_iff_disjoint (z w : Assignment n) :
    assignDisjoint z w ↔ Disjoint (assignToSet z) (assignToSet w) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hz hw
    have hi := h i
    rw [mem_assignToSet] at hz hw
    simp [hz, hw] at hi
  · intro h i
    by_cases hz : z i = true
    · have hw : w i ≠ true := fun hw' => h ((mem_assignToSet z i).mpr hz) ((mem_assignToSet w i).mpr hw')
      have hwf : w i = false := Bool.eq_false_iff.mpr hw
      simp [hz, hwf]
    · have hzf : z i = false := Bool.eq_false_iff.mpr hz
      simp [hzf]

/-- Monomial evaluation as subset indicator: `mono ℝ S x = 1` iff `S ⊆ assignToSet x`. -/
theorem mono_eq_ite_subset (S : Finset (Fin n)) (x : Assignment n) :
    mono ℝ S x = if S ⊆ assignToSet x then 1 else 0 := by
  rw [mono_eq_ite]
  congr 1
  simp [Finset.subset_iff]

/-- Monomial evaluation on `setToAssign T`. -/
theorem mono_setToAssign (S T : Finset (Fin n)) :
    mono ℝ S (setToAssign T) = if S ⊆ T then 1 else 0 := by
  rw [mono_eq_ite_subset, assignToSet_setToAssign]

/-- Monomials split multiplicatively across `assignAnd`. -/
theorem mono_assignAnd (S : Finset (Fin n)) (x y : Assignment n) :
    mono ℝ S (assignAnd x y) = mono ℝ S x * mono ℝ S y := by
  simp only [mono, assignAnd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp [bitVal]

/-- Canonical Möbius multilinear coefficient of `f : Assignment n → ℝ` at monomial `S`. -/
def mlCoeff (f : Assignment n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * f (setToAssign T)

/-- Integer-valued Möbius coefficient of a Boolean function `f : Assignment n → Bool`. -/
def mlCoeffInt (f : Assignment n → Bool) (S : Finset (Fin n)) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (if f (setToAssign T) then 1 else 0)

/-- The real multilinear coefficient of a Boolean function is the cast of `mlCoeffInt`. -/
theorem mlCoeff_bool_eq_intCast (f : Assignment n → Bool) (S : Finset (Fin n)) :
    mlCoeff (fun x => bitVal ℝ (f x)) S = (mlCoeffInt f S : ℝ) := by
  unfold mlCoeff mlCoeffInt
  push_cast
  refine Finset.sum_congr rfl fun T _ => ?_
  cases f (setToAssign T) <;> simp [bitVal]

/-- Alternating binomial sum over subsets of a finite set `A`: `1` if `A = ∅`, else `0`. -/
private theorem sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hterm : ∀ U ∈ s.powerset, (-1 : ℝ) ^ (insert a U).card = -((-1 : ℝ) ^ U.card) := by
            intro U hU
            have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
            rw [Finset.card_insert_of_notMem haU, pow_succ]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel]
          simp [Finset.insert_ne_empty]
        · intro U₁ hU₁ U₂ hU₂ heq
          have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
          have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]
        intro U hU hImg
        rcases Finset.mem_image.mp hImg with ⟨V, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))

/-- **Exact Möbius inversion on the Boolean cube:** every `f : Assignment n → ℝ` equals the sum of
its canonical multilinear monomials. -/
theorem mlCoeff_eval (f : Assignment n → ℝ) (x : Assignment n) :
    f x = ∑ S : Finset (Fin n), mlCoeff f S * mono ℝ S x := by
  let X := assignToSet x
  have h1 : ∑ S : Finset (Fin n), mlCoeff f S * mono ℝ S x =
      ∑ S ∈ X.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * f (setToAssign T) := by
    have hsub : ∀ S : Finset (Fin n),
        mlCoeff f S * mono ℝ S x = if S ∈ X.powerset then mlCoeff f S else 0 := by
      intro S
      rw [mono_eq_ite_subset]
      by_cases hS : S ⊆ X
      · simp [hS, Finset.mem_powerset, X]
      · simp [hS, Finset.mem_powerset, X]
    simp_rw [hsub]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S ∈ X.powerset) =
        X.powerset := by
      ext S; simp
    rw [hfilt]
    rfl
  rw [h1]
  have hswap :
      ∑ S ∈ X.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * f (setToAssign T) =
      ∑ T ∈ X.powerset, (∑ S ∈ X.powerset.filter (fun S => T ⊆ S),
        (-1 : ℝ) ^ (S.card - T.card)) * f (setToAssign T) := by
    have hL :
        ∑ S ∈ X.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * f (setToAssign T) =
        ∑ S ∈ X.powerset, ∑ T ∈ X.powerset,
          if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * f (setToAssign T) else 0 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTS => ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h => h.2⟩
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hswap]
  have hinner : ∀ T ∈ X.powerset,
      ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card) =
      if T = X then 1 else 0 := by
    intro T hT
    have hTX : T ⊆ X := Finset.mem_powerset.mp hT
    have hbij : ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card) =
        ∑ U ∈ (X \ T).powerset, (-1 : ℝ) ^ U.card := by
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSX, _⟩ := Finset.mem_filter.mp hS
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSX)
          (Finset.Subset.refl T))
      · intro S₁ hS₁ S₂ hS₂ heq
        have hT1 := (Finset.mem_filter.mp hS₁).2
        have hT2 := (Finset.mem_filter.mp hS₂).2
        calc S₁ = (S₁ \ T) ∪ T := (Finset.sdiff_union_of_subset hT1).symm
          _ = (S₂ \ T) ∪ T := by rw [heq]
          _ = S₂ := Finset.sdiff_union_of_subset hT2
      · intro U hU
        have hUXT : U ⊆ X \ T := Finset.mem_powerset.mp hU
        have hdisj : Disjoint U T := Finset.disjoint_left.mpr fun i hiU hiT =>
          (Finset.mem_sdiff.mp (hUXT hiU)).2 hiT
        refine ⟨U ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (hUXT.trans Finset.sdiff_subset) hTX),
          Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
      · intro S hS
        have hTS := (Finset.mem_filter.mp hS).2
        rw [Finset.card_sdiff_of_subset hTS]
    rw [hbij, sum_powerset_neg_one_pow_card]
    have hiff : X \ T = ∅ ↔ T = X := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hXT => Finset.Subset.antisymm hTX hXT, fun h => h ▸ Finset.Subset.refl X⟩
    by_cases hEq : T = X
    · simp [hEq]
    · have hne : X \ T ≠ ∅ := fun h => hEq (hiff.mp h)
      simp [hEq, hne]
  have hsum : ∑ T ∈ X.powerset, (∑ S ∈ X.powerset.filter (fun S => T ⊆ S),
      (-1 : ℝ) ^ (S.card - T.card)) * f (setToAssign T) = f (setToAssign X) := by
    calc _ = ∑ T ∈ X.powerset, (if T = X then 1 else 0) * f (setToAssign T) :=
            Finset.sum_congr rfl fun T hT => by rw [hinner T hT]
      _ = ∑ T ∈ X.powerset, if T = X then f (setToAssign T) else 0 :=
            Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      _ = f (setToAssign X) := by
            rw [Finset.sum_ite_eq']
            simp [Finset.mem_powerset]
  rw [hsum, setToAssign_assignToSet]

/-- Möbius coefficient of a single monomial `mono ℝ U` is the Kronecker delta. -/
theorem mlCoeff_mono (U S : Finset (Fin n)) :
    mlCoeff (fun x => mono ℝ U x) S = if S = U then 1 else 0 := by
  unfold mlCoeff
  simp_rw [mono_setToAssign]
  by_cases hUS : U ⊆ S
  · have hfilt : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (if U ⊆ T then 1 else 0) =
        ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (S.card - T.card) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [hfilt]
    have hbij : ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (S.card - T.card) =
        ∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card := by
      refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨_, hUT⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hUT)
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
        have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
        ext i
        by_cases hiS : i ∈ S
        · have hiff : i ∈ S \ T₁ ↔ i ∈ S \ T₂ := by rw [heq]
          simp only [Finset.mem_sdiff, hiS, true_and] at hiff
          tauto
        · exact ⟨fun h => absurd (h1 h) hiS, fun h => absurd (h2 h) hiS⟩
      · intro V hV
        have hVSU : V ⊆ S \ U := Finset.mem_powerset.mp hV
        have hVS : V ⊆ S := hVSU.trans Finset.sdiff_subset
        have hUV : Disjoint U V := Finset.disjoint_left.mpr fun i hiU hiV =>
          (Finset.mem_sdiff.mp (hVSU hiV)).2 hiU
        refine ⟨S \ V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩, ?_⟩
        · intro i hiU
          exact Finset.mem_sdiff.mpr ⟨hUS hiU, fun hiV => Finset.disjoint_left.mp hUV hiU hiV⟩
        · ext i
          simp only [Finset.mem_sdiff]
          exact ⟨fun ⟨hiS, hnot⟩ => by by_contra hiV; exact hnot ⟨hiS, hiV⟩,
            fun hiV => ⟨hVS hiV, fun h => h.2 hiV⟩⟩
      · intro T hT
        have hTS := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        rw [Finset.card_sdiff_of_subset hTS]
    rw [hbij, sum_powerset_neg_one_pow_card]
    have hiff : S \ U = ∅ ↔ S = U := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hSU => Finset.Subset.antisymm hSU hUS, fun h => h ▸ Finset.Subset.refl U⟩
    by_cases hEq : S = U
    · simp [hEq]
    · have hne : S \ U ≠ ∅ := fun h => hEq (hiff.mp h)
      simp [hEq, hne]
  · have hne : S ≠ U := fun h => hUS (h ▸ Finset.Subset.refl U)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hnot : ¬ U ⊆ T := fun hUT => hUS (hUT.trans (Finset.mem_powerset.mp hT))
    simp [hnot]

/-- Linearity of `mlCoeff` under addition. -/
theorem mlCoeff_add (f g : Assignment n → ℝ) (S : Finset (Fin n)) :
    mlCoeff (fun x => f x + g x) S = mlCoeff f S + mlCoeff g S := by
  unfold mlCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- Linearity of `mlCoeff` under scalar multiplication. -/
theorem mlCoeff_const_mul (a : ℝ) (f : Assignment n → ℝ) (S : Finset (Fin n)) :
    mlCoeff (fun x => a * f x) S = a * mlCoeff f S := by
  unfold mlCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- Linearity of `mlCoeff` under finite sums. -/
theorem mlCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → Assignment n → ℝ) (S : Finset (Fin n)) :
    mlCoeff (fun x => ∑ i ∈ s, f i x) S = ∑ i ∈ s, mlCoeff (f i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mlCoeff]
  | insert a t ha ih =>
      have heq : (fun x => ∑ i ∈ insert a t, f i x) =
          (fun x => f a x + ∑ i ∈ t, f i x) := by
        funext x; exact Finset.sum_insert ha
      rw [heq, mlCoeff_add, ih, Finset.sum_insert ha]

/-- **Uniqueness of multilinear coefficients:** if `f x = ∑ S, c S * mono ℝ S x` for all `x`,
then `c = mlCoeff f`. -/
theorem mlCoeff_unique {f : Assignment n → ℝ} {c : Finset (Fin n) → ℝ}
    (hrep : ∀ x, f x = ∑ S : Finset (Fin n), c S * mono ℝ S x) :
    c = mlCoeff f := by
  funext S
  have hfun : f = fun x => ∑ U : Finset (Fin n), c U * mono ℝ U x := funext hrep
  rw [hfun, mlCoeff_sum]
  have hterm : ∀ U : Finset (Fin n),
      mlCoeff (fun x => c U * mono ℝ U x) S = if U = S then c U else 0 := by
    intro U
    rw [mlCoeff_const_mul, mlCoeff_mono]
    by_cases hEq : U = S
    · subst hEq; simp
    · have hne : S ≠ U := Ne.symm hEq
      simp [hEq, hne]
  simp_rw [hterm]
  simp

/-- Constant coefficient `mlCoeff f ∅` equals `f (assignZero n)`. -/
@[simp] theorem mlCoeff_empty (f : Assignment n → ℝ) :
    mlCoeff f ∅ = f (assignZero n) := by
  simp [mlCoeff, setToAssign_empty]

/-- Support of the multilinear expansion of `f`. -/
noncomputable def mlSupport (f : Assignment n → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S => mlCoeff f S ≠ 0

/-- Membership in `mlSupport f`. -/
@[simp] theorem mem_mlSupport (f : Assignment n → ℝ) (S : Finset (Fin n)) :
    S ∈ mlSupport f ↔ mlCoeff f S ≠ 0 := by
  classical
  simp [mlSupport]

/-- Monomial sparsity `spar(f)`: number of nonzero multilinear coefficients. -/
noncomputable def spar (f : Assignment n → ℝ) : ℕ := (mlSupport f).card

/-- Non-constant monomial set system `M(f) = {S ≠ ∅ | mlCoeff f S ≠ 0}`. -/
noncomputable def nonconstMonos (f : Assignment n → ℝ) : Finset (Finset (Fin n)) :=
  (mlSupport f).erase ∅

/-- Membership in `nonconstMonos f`. -/
@[simp] theorem mem_nonconstMonos (f : Assignment n → ℝ) (S : Finset (Fin n)) :
    S ∈ nonconstMonos f ↔ S ≠ ∅ ∧ mlCoeff f S ≠ 0 := by
  simp [nonconstMonos]

/-- Empty set is never in `nonconstMonos f`. -/
theorem empty_notMem_nonconstMonos (f : Assignment n → ℝ) : ∅ ∉ nonconstMonos f := by
  simp [nonconstMonos]

/-- `|M(f)| ≤ spar(f)`. -/
theorem nonconstMonos_card_le_spar (f : Assignment n → ℝ) :
    (nonconstMonos f).card ≤ spar f :=
  Finset.card_erase_le

/-- `spar(f) ≤ |M(f)| + 1`. -/
theorem spar_le_nonconstMonos_card_add_one (f : Assignment n → ℝ) :
    spar f ≤ (nonconstMonos f).card + 1 := by
  unfold nonconstMonos spar
  by_cases h : (∅ : Finset (Fin n)) ∈ mlSupport f
  · rw [Finset.card_erase_of_mem h]
    have hpos : 0 < (mlSupport f).card := Finset.card_pos.mpr ⟨∅, h⟩
    omega
  · rw [Finset.erase_eq_of_notMem h]; omega

/-- `M(f) = ∅` iff `f` is constant (equal to `f 0^n` everywhere). -/
theorem nonconstMonos_empty_iff_const (f : Assignment n → ℝ) :
    nonconstMonos f = ∅ ↔ ∀ x, f x = f (assignZero n) := by
  constructor
  · intro hempty x
    rw [mlCoeff_eval f x]
    have hzero : ∀ S : Finset (Fin n), S ≠ ∅ → mlCoeff f S * mono ℝ S x = 0 := by
      intro S hSne
      have hnot : S ∉ nonconstMonos f := by rw [hempty]; exact Finset.notMem_empty S
      have hc : mlCoeff f S = 0 := by
        by_contra hne
        exact hnot ((mem_nonconstMonos f S).mpr ⟨hSne, hne⟩)
      simp [hc]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hSne; exact hzero S hSne
    · intro h; exact absurd (Finset.mem_univ ∅) h
  · intro hconst
    have huniq := mlCoeff_unique (f := f) (c := fun S => if S = ∅ then f (assignZero n) else 0)
      (fun x => by simp [hconst x])
    ext S
    simp only [mem_nonconstMonos, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hSne
    have := congrFun huniq S
    simp [hSne] at this
    exact this.symm

/-- `L₁` norm of multilinear coefficients `‖f‖₁ = ∑_S |f_S|`. -/
def mlL1Norm (f : Assignment n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), |mlCoeff f S|

/-- For any Boolean function, `spar(f) ≤ ‖f‖₁` because every nonzero coefficient is a nonzero
integer of absolute value at least `1`. -/
theorem spar_le_mlL1Norm_bool (f : Assignment n → Bool) :
    (spar (fun x => bitVal ℝ (f x)) : ℝ) ≤ mlL1Norm (fun x => bitVal ℝ (f x)) := by
  classical
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  unfold spar mlL1Norm
  have h1 : ∀ S ∈ mlSupport fR, (1 : ℝ) ≤ |mlCoeff fR S| := by
    intro S hS
    have hne : mlCoeff fR S ≠ 0 := (mem_mlSupport fR S).mp hS
    rw [mlCoeff_bool_eq_intCast f S] at hne ⊢
    have hneZ : mlCoeffInt f S ≠ 0 := by exact_mod_cast hne
    have hge : (1 : ℤ) ≤ |mlCoeffInt f S| := Int.one_le_abs hneZ
    exact_mod_cast hge
  calc ((mlSupport fR).card : ℝ)
      = ∑ _S ∈ mlSupport fR, (1 : ℝ) := by simp
    _ ≤ ∑ S ∈ mlSupport fR, |mlCoeff fR S| := Finset.sum_le_sum h1
    _ ≤ ∑ S : Finset (Fin n), |mlCoeff fR S| :=
        Finset.sum_le_univ_sum_of_nonneg fun S => abs_nonneg _

/-- Upward restriction `f_z(w) = f(z ∨ w)`, retaining ambient dimension `n`. -/
def restrictAtOne (f : Assignment n → ℝ) (z : Assignment n) : Assignment n → ℝ :=
  fun w => f (assignOr z w)

/-- Single-bit restriction `f|_{x_i = b}` retaining ambient dimension `n`. -/
def restrictBit (f : Assignment n → ℝ) (i : Fin n) (b : Bool) : Assignment n → ℝ :=
  fun x => f (fun j => if j = i then b else x j)

/-- `restrictAtOne` at `assignZero` is the identity function. -/
@[simp] theorem restrictAtOne_zero (f : Assignment n → ℝ) :
    restrictAtOne f (assignZero n) = f := by
  funext w; simp [restrictAtOne]

/-- Multilinear coefficients of `restrictAtOne f z`: zero on sets meeting `z`, and the sum over
subsets of `z` on sets disjoint from `z`. -/
theorem mlCoeff_restrictAtOne (f : Assignment n → ℝ) (z : Assignment n) (S : Finset (Fin n)) :
    mlCoeff (restrictAtOne f z) S =
      if Disjoint S (assignToSet z) then
        ∑ U ∈ (assignToSet z).powerset, mlCoeff f (S ∪ U)
      else 0 := by
  let Z := assignToSet z
  let c : Finset (Fin n) → ℝ := fun T =>
    if Disjoint T Z then ∑ U ∈ Z.powerset, mlCoeff f (T ∪ U) else 0
  have hrep : ∀ w : Assignment n, restrictAtOne f z w = ∑ T : Finset (Fin n), c T * mono ℝ T w := by
    intro w
    dsimp only [restrictAtOne]
    rw [mlCoeff_eval f (assignOr z w)]
    have hmon : ∀ A : Finset (Fin n), mono ℝ A (assignOr z w) = mono ℝ (A \ Z) w := by
      intro A
      rw [mono_eq_ite_subset, mono_eq_ite_subset, assignToSet_or]
      congr 1
      apply propext
      constructor
      · intro h i hi
        obtain ⟨hiA, hiZ⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (h hiA) with hz' | hw'
        · exact absurd hz' hiZ
        · exact hw'
      · intro h i hiA
        by_cases hiZ : i ∈ Z
        · exact Finset.mem_union_left _ hiZ
        · exact Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨hiA, hiZ⟩))
    simp_rw [hmon]
    have hsplit : ∑ A : Finset (Fin n), mlCoeff f A * mono ℝ (A \ Z) w =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => Disjoint T Z),
          ∑ U ∈ Z.powerset, mlCoeff f (T ∪ U) * mono ℝ T w := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun A _ => (A \ Z, A ∩ Z)) ?_ ?_ ?_ ?_
      · intro A _
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩
        exact disjoint_sdiff_self_left
      · intro A₁ _ A₂ _ heq
        have h1 : A₁ \ Z = A₂ \ Z := congrArg Prod.fst heq
        have h2 : A₁ ∩ Z = A₂ ∩ Z := congrArg Prod.snd heq
        calc A₁ = (A₁ \ Z) ∪ (A₁ ∩ Z) := (Finset.sdiff_union_inter A₁ Z).symm
          _ = (A₂ \ Z) ∪ (A₂ ∩ Z) := by rw [h1, h2]
          _ = A₂ := Finset.sdiff_union_inter A₂ Z
      · rintro ⟨T, U⟩ hTU
        obtain ⟨hT, hU⟩ := Finset.mem_product.mp hTU
        have hTZ : Disjoint T Z := (Finset.mem_filter.mp hT).2
        have hUZ : U ⊆ Z := Finset.mem_powerset.mp hU
        refine ⟨T ∪ U, Finset.mem_univ _, Prod.ext ?_ ?_⟩
        · ext i
          simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hTU', hiZ⟩ => hTU'.resolve_right (fun hiU => hiZ (hUZ hiU)),
            fun hiT => ⟨Or.inl hiT, fun hiZ => Finset.disjoint_left.mp hTZ hiT hiZ⟩⟩
        · ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hTU', hiZ⟩ => hTU'.resolve_left (fun hiT => Finset.disjoint_left.mp hTZ hiT hiZ),
            fun hiU => ⟨Or.inr hiU, hUZ hiU⟩⟩
      · intro A _
        rw [Finset.sdiff_union_inter A Z]
    rw [hsplit]
    have hRHS : ∑ T : Finset (Fin n), c T * mono ℝ T w =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => Disjoint T Z),
          (∑ U ∈ Z.powerset, mlCoeff f (T ∪ U)) * mono ℝ T w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by dsimp only [c]; split_ifs <;> ring
    rw [hRHS]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul]
  exact (congrFun (mlCoeff_unique hrep) S).symm

/-- `mlCoeff` under fixing bit `i` to `false`: kills every monomial containing `i`. -/
theorem mlCoeff_restrictBit_false (f : Assignment n → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    mlCoeff (restrictBit f i false) S = if i ∈ S then 0 else mlCoeff f S := by
  let c : Finset (Fin n) → ℝ := fun T => if i ∈ T then 0 else mlCoeff f T
  have hrep : ∀ x : Assignment n, restrictBit f i false x =
      ∑ T : Finset (Fin n), c T * mono ℝ T x := by
    intro x
    dsimp only [restrictBit]
    rw [mlCoeff_eval f (fun j => if j = i then false else x j)]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hi : i ∈ T
    · have hm : mono ℝ T (fun j => if j = i then false else x j) = 0 := by
        rw [mono_eq_ite, ite_eq_right]
        intro hall
        have := hall i hi
        simp at this
      rw [hm, mul_zero]
      simp [c, hi]
    · have hm : mono ℝ T (fun j => if j = i then false else x j) = mono ℝ T x := by
        unfold mono
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
      rw [hm]
      simp [c, hi]
  exact (congrFun (mlCoeff_unique hrep) S).symm

/-- `mlCoeff` under fixing bit `i` to `true`: merges `S` with `insert i S`. -/
theorem mlCoeff_restrictBit_true (f : Assignment n → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    mlCoeff (restrictBit f i true) S =
      if i ∈ S then 0 else mlCoeff f S + mlCoeff f (insert i S) := by
  have heq : restrictBit f i true = restrictAtOne f (setToAssign {i}) := by
    funext x
    dsimp only [restrictBit, restrictAtOne]
    congr 1
    funext j
    dsimp only [assignOr, setToAssign]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [heq, mlCoeff_restrictAtOne, assignToSet_setToAssign]
  have hdisj : Disjoint S {i} ↔ i ∉ S := by simp
  by_cases hi : i ∈ S
  · have hnd : ¬ Disjoint S {i} := fun h => (hdisj.mp h) hi
    simp [hi, hnd]
  · have hd : Disjoint S {i} := hdisj.mpr hi
    simp only [hi, ↓reduceIte, hd]
    have hpow : ({i} : Finset (Fin n)).powerset = {∅, {i}} := by
      ext U; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (by simp)]
    simp [Finset.union_comm]

/-- Non-constant monomials under `x_i = false` are precisely those not containing `i`. -/
theorem nonconstMonos_restrictBit_false (f : Assignment n → ℝ) (i : Fin n) :
    nonconstMonos (restrictBit f i false) = (nonconstMonos f).filter fun S => i ∉ S := by
  ext S
  simp only [mem_nonconstMonos, Finset.mem_filter, mlCoeff_restrictBit_false]
  by_cases hi : i ∈ S <;> simp [hi]

/-- Non-constant monomial count never increases under `x_i = true`. -/
theorem nonconstMonos_card_restrictBit_true_le (f : Assignment n → ℝ) (i : Fin n) :
    (nonconstMonos (restrictBit f i true)).card ≤ (nonconstMonos f).card := by
  classical
  let φ : Finset (Fin n) → Finset (Fin n) := fun S =>
    if S ∈ nonconstMonos f then S else insert i S
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro S hS
    obtain ⟨hSne, hcoeff⟩ := (mem_nonconstMonos _ S).mp hS
    rw [mlCoeff_restrictBit_true] at hcoeff
    have hi : i ∉ S := by intro hi; simp [hi] at hcoeff
    simp only [hi, ↓reduceIte] at hcoeff
    dsimp only [φ]
    by_cases hSm : S ∈ nonconstMonos f
    · simp [hSm]
    · simp only [hSm, ↓reduceIte]
      have hc0 : mlCoeff f S = 0 := by
        by_contra hc; exact hSm ((mem_nonconstMonos f S).mpr ⟨hSne, hc⟩)
      rw [hc0, zero_add] at hcoeff
      exact (mem_nonconstMonos f (insert i S)).mpr ⟨Finset.insert_ne_empty i S, hcoeff⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hi1 : i ∉ S₁ := by
      have hc := ((mem_nonconstMonos _ S₁).mp hS₁).2
      rw [mlCoeff_restrictBit_true] at hc
      intro h; simp [h] at hc
    have hi2 : i ∉ S₂ := by
      have hc := ((mem_nonconstMonos _ S₂).mp hS₂).2
      rw [mlCoeff_restrictBit_true] at hc
      intro h; simp [h] at hc
    dsimp only [φ] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact hEq
    · exfalso; exact hi1 (hEq ▸ Finset.mem_insert_self i S₂)
    · exfalso; exact hi2 (hEq.symm ▸ Finset.mem_insert_self i S₁)
    · have := congrArg (fun t => t.erase i) hEq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this

/-- Non-constant monomial count never increases under `restrictAtOne f z`. -/
theorem nonconstMonos_card_restrictAtOne_le (f : Assignment n → ℝ) (z : Assignment n) :
    (nonconstMonos (restrictAtOne f z)).card ≤ (nonconstMonos f).card := by
  classical
  have hex : ∀ S ∈ nonconstMonos (restrictAtOne f z),
      ∃ U ∈ (assignToSet z).powerset, S ∪ U ∈ nonconstMonos f := by
    intro S hS
    obtain ⟨hSne, hc⟩ := (mem_nonconstMonos _ S).mp hS
    rw [mlCoeff_restrictAtOne] at hc
    have hd : Disjoint S (assignToSet z) := by
      by_contra hnd; simp [hnd] at hc
    simp only [hd, ↓reduceIte] at hc
    have hexU : ∃ U ∈ (assignToSet z).powerset, mlCoeff f (S ∪ U) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (Finset.sum_eq_zero hall)
    obtain ⟨U, hU, hcu⟩ := hexU
    refine ⟨U, hU, (mem_nonconstMonos f (S ∪ U)).mpr ⟨?_, hcu⟩⟩
    intro hempty
    exact hSne (Finset.union_eq_empty.mp hempty).1
  let φ : Finset (Fin n) → Finset (Fin n) := fun S =>
    if hS : S ∈ nonconstMonos (restrictAtOne f z) then S ∪ Classical.choose (hex S hS) else ∅
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro S hS
    have hS' : S ∈ nonconstMonos (restrictAtOne f z) := hS
    change (if h : S ∈ nonconstMonos (restrictAtOne f z) then S ∪ Classical.choose (hex S h) else ∅) ∈
      nonconstMonos f
    rw [dite_eq_left hS']
    exact (Classical.choose_spec (hex S hS')).2
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hS₁' : S₁ ∈ nonconstMonos (restrictAtOne f z) := hS₁
    have hS₂' : S₂ ∈ nonconstMonos (restrictAtOne f z) := hS₂
    have hd1 : Disjoint S₁ (assignToSet z) := by
      have hc := ((mem_nonconstMonos _ S₁).mp hS₁').2
      rw [mlCoeff_restrictAtOne] at hc
      by_contra hnd; simp [hnd] at hc
    have hd2 : Disjoint S₂ (assignToSet z) := by
      have hc := ((mem_nonconstMonos _ S₂).mp hS₂').2
      rw [mlCoeff_restrictAtOne] at hc
      by_contra hnd; simp [hnd] at hc
    have hEq' : S₁ ∪ Classical.choose (hex S₁ hS₁') = S₂ ∪ Classical.choose (hex S₂ hS₂') := by
      dsimp only [φ] at hEq
      rwa [dite_eq_left hS₁', dite_eq_left hS₂'] at hEq
    have hU1 : Classical.choose (hex S₁ hS₁') ⊆ assignToSet z :=
      Finset.mem_powerset.mp (Classical.choose_spec (hex S₁ hS₁')).1
    have hU2 : Classical.choose (hex S₂ hS₂') ⊆ assignToSet z :=
      Finset.mem_powerset.mp (Classical.choose_spec (hex S₂ hS₂')).1
    have hs1 : (S₁ ∪ Classical.choose (hex S₁ hS₁')) \ assignToSet z = S₁ := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, hnz⟩ => h1.resolve_right (fun hu => hnz (hU1 hu)),
        fun hi => ⟨Or.inl hi, fun hz => Finset.disjoint_left.mp hd1 hi hz⟩⟩
    have hs2 : (S₂ ∪ Classical.choose (hex S₂ hS₂')) \ assignToSet z = S₂ := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h2, hnz⟩ => h2.resolve_right (fun hu => hnz (hU2 hu)),
        fun hi => ⟨Or.inl hi, fun hz => Finset.disjoint_left.mp hd2 hi hz⟩⟩
    calc S₁ = (S₁ ∪ Classical.choose (hex S₁ hS₁')) \ assignToSet z := hs1.symm
      _ = (S₂ ∪ Classical.choose (hex S₂ hS₂')) \ assignToSet z := by rw [hEq']
      _ = S₂ := hs2

/-- Sparsity never increases under `restrictBit f i false`. -/
theorem spar_restrictBit_false_le (f : Assignment n → ℝ) (i : Fin n) :
    spar (restrictBit f i false) ≤ spar f := by
  refine Finset.card_le_card fun S hS => ?_
  rw [mem_mlSupport, mlCoeff_restrictBit_false] at hS
  by_cases hi : i ∈ S
  · simp [hi] at hS
  · simp only [hi, ↓reduceIte] at hS
    exact (mem_mlSupport f S).mpr hS

/-- Sparsity never increases under `restrictBit f i true`. -/
theorem spar_restrictBit_true_le (f : Assignment n → ℝ) (i : Fin n) :
    spar (restrictBit f i true) ≤ spar f := by
  classical
  let φ : Finset (Fin n) → Finset (Fin n) := fun S =>
    if S ∈ mlSupport f then S else insert i S
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro S hS
    have hc := (mem_mlSupport _ S).mp hS
    rw [mlCoeff_restrictBit_true] at hc
    have hi : i ∉ S := by intro h; simp [h] at hc
    simp only [hi, ↓reduceIte] at hc
    dsimp only [φ]
    by_cases hSm : S ∈ mlSupport f
    · simp [hSm]
    · simp only [hSm, ↓reduceIte]
      have hc0 : mlCoeff f S = 0 := by
        by_contra hne; exact hSm ((mem_mlSupport f S).mpr hne)
      rw [hc0, zero_add] at hc
      exact (mem_mlSupport f (insert i S)).mpr hc
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hi1 : i ∉ S₁ := by
      have hc := (mem_mlSupport _ S₁).mp hS₁
      rw [mlCoeff_restrictBit_true] at hc; intro h; simp [h] at hc
    have hi2 : i ∉ S₂ := by
      have hc := (mem_mlSupport _ S₂).mp hS₂
      rw [mlCoeff_restrictBit_true] at hc; intro h; simp [h] at hc
    dsimp only [φ] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact hEq
    · exfalso; exact hi1 (hEq ▸ Finset.mem_insert_self i S₂)
    · exfalso; exact hi2 (hEq.symm ▸ Finset.mem_insert_self i S₁)
    · have := congrArg (fun t => t.erase i) hEq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this

end Multilinear

/-! ## Section 2: Sensitive-Block System `W(f, z)` and Claim 2.1 -/

section SensitiveBlocks

variable {n : ℕ}

/-- Sensitive-block family `W(f, z) = {w ⊆ [n] \ z | f(z ∨ w) ≠ f(z)}`. -/
noncomputable def sensBlocks (f : Assignment n → ℝ) (z : Assignment n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun w =>
    Disjoint w (assignToSet z) ∧ f (assignOr z (setToAssign w)) ≠ f z

/-- Membership in `sensBlocks f z`. -/
@[simp] theorem mem_sensBlocks (f : Assignment n → ℝ) (z : Assignment n) (w : Finset (Fin n)) :
    w ∈ sensBlocks f z ↔ Disjoint w (assignToSet z) ∧ f (assignOr z (setToAssign w)) ≠ f z := by
  classical
  simp [sensBlocks]

/-- The empty set never belongs to `sensBlocks f z`. -/
theorem empty_notMem_sensBlocks (f : Assignment n → ℝ) (z : Assignment n) :
    ∅ ∉ sensBlocks f z := by
  simp [mem_sensBlocks, setToAssign_empty]

/-- Every element of `sensBlocks f z` is nonempty. -/
theorem nonempty_of_mem_sensBlocks {f : Assignment n → ℝ} {z : Assignment n} {w : Finset (Fin n)}
    (hw : w ∈ sensBlocks f z) : w.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact empty_notMem_sensBlocks f z hw

/-- `sensBlocks f z = sensBlocks (restrictAtOne f z) (assignZero n)` restricted to sets disjoint
from `z`. -/
theorem sensBlocks_restrictAtOne_zero (f : Assignment n → ℝ) (z : Assignment n) :
    sensBlocks f z = (sensBlocks (restrictAtOne f z) (assignZero n)).filter
      fun w => Disjoint w (assignToSet z) := by
  ext w
  simp [mem_sensBlocks, restrictAtOne]
  tauto

/-- Minimal element predicate in a set system `F`. -/
def IsMinimalIn (F : Finset (Finset (Fin n))) (w : Finset (Fin n)) : Prop :=
  w ∈ F ∧ ∀ w' ∈ F, w' ⊆ w → w' = w

/-- Every element of a finite set system `F` contains a minimal element of `F`. -/
theorem exists_minimal_subset {F : Finset (Finset (Fin n))} {w : Finset (Fin n)} (hw : w ∈ F) :
    ∃ w' : Finset (Fin n), w' ⊆ w ∧ IsMinimalIn F w' := by
  classical
  let sub := F.filter fun u => u ⊆ w
  have hne : sub.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, Finset.Subset.refl w⟩⟩
  obtain ⟨w', hw'm, hmin⟩ := Finset.exists_min_image sub Finset.card hne
  obtain ⟨hw'F, hw'sub⟩ := Finset.mem_filter.mp hw'm
  refine ⟨w', hw'sub, hw'F, fun u hu huw' => ?_⟩
  have huSub : u ∈ sub := Finset.mem_filter.mpr ⟨hu, huw'.trans hw'sub⟩
  have hcard : w'.card ≤ u.card := hmin u huSub
  exact Finset.eq_of_subset_of_card_le huw' hcard

/-- **KLMY '21 Claim 2.1 (`claim_2_1_minimal_W_iff_minimal_M`):**
For any `f : {0, 1}^n → ℝ` and `z ∈ {0, 1}^n`, `w` is minimal in `W(f, z)` iff `w` is minimal in
`M(f_z)`. -/
theorem claim_2_1_minimal_W_iff_minimal_M (f : Assignment n → ℝ) (z : Assignment n)
    (w : Finset (Fin n)) :
    IsMinimalIn (sensBlocks f z) w ↔ IsMinimalIn (nonconstMonos (restrictAtOne f z)) w := by
  let fz := restrictAtOne f z
  have hfz0 : fz (assignZero n) = f z := by simp [fz, restrictAtOne]
  have hdisjM : ∀ u ∈ nonconstMonos fz, Disjoint u (assignToSet z) := by
    intro u hu
    have hc := ((mem_nonconstMonos fz u).mp hu).2
    rw [mlCoeff_restrictAtOne] at hc
    by_contra hnd; simp [hnd] at hc
  constructor
  · rintro ⟨hwW, hwMin⟩
    obtain ⟨hwDisj, hne⟩ := (mem_sensBlocks f z w).mp hwW
    have hnoProper : ∀ u : Finset (Fin n), u ⊂ w → u ∉ nonconstMonos fz := by
      intro u huSub huM
      obtain ⟨v, hvu, hvMinM⟩ := exists_minimal_subset huM
      have hvDisj : Disjoint v (assignToSet z) := hdisjM v hvMinM.1
      have hfv : fz (setToAssign v) = fz (assignZero n) + mlCoeff fz v := by
        rw [mlCoeff_eval fz (setToAssign v)]
        have hvNe : (∅ : Finset (Fin n)) ≠ v :=
          Ne.symm ((mem_nonconstMonos fz v).mp hvMinM.1).1
        have hpair : ∑ S ∈ ({∅, v} : Finset (Finset (Fin n))),
            mlCoeff fz S * mono ℝ S (setToAssign v) = mlCoeff fz ∅ + mlCoeff fz v := by
          rw [Finset.sum_pair hvNe, mono_setToAssign, mono_setToAssign]
          simp
        rw [← mlCoeff_empty fz, ← hpair]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
        rw [mono_setToAssign]
        by_cases hSv : S ⊆ v
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hSnot
          have hSnotM : S ∉ nonconstMonos fz := fun hSm =>
            hSnot.2 (hvMinM.2 S hSm hSv)
          have hc0 : mlCoeff fz S = 0 := by
            by_contra hc
            exact hSnotM ((mem_nonconstMonos fz S).mpr ⟨hSnot.1, hc⟩)
          simp [hc0]
        · simp [hSv]
      have hvW : v ∈ sensBlocks f z := by
        refine (mem_sensBlocks f z v).mpr ⟨hvDisj, ?_⟩
        change fz (setToAssign v) ≠ f z
        rw [hfv, hfz0]
        have hcv : mlCoeff fz v ≠ 0 := ((mem_nonconstMonos fz v).mp hvMinM.1).2
        intro hEq
        exact hcv (by linarith)
      have hvEq : v = w := hwMin v hvW (hvu.trans (Finset.ssubset_iff_subset_ne.mp huSub).1)
      have hwu : w ⊆ u := hvEq ▸ hvu
      exact (Finset.ssubset_iff_subset_ne.mp huSub).2 (Finset.Subset.antisymm
        (Finset.ssubset_iff_subset_ne.mp huSub).1 hwu)
    have hfw : fz (setToAssign w) = fz (assignZero n) + mlCoeff fz w := by
      rw [mlCoeff_eval fz (setToAssign w)]
      have hwNe : (∅ : Finset (Fin n)) ≠ w :=
        Ne.symm (Finset.nonempty_iff_ne_empty.mp (nonempty_of_mem_sensBlocks hwW))
      have hpair : ∑ S ∈ ({∅, w} : Finset (Finset (Fin n))),
          mlCoeff fz S * mono ℝ S (setToAssign w) = mlCoeff fz ∅ + mlCoeff fz w := by
        rw [Finset.sum_pair hwNe, mono_setToAssign, mono_setToAssign]
        simp
      rw [← mlCoeff_empty fz, ← hpair]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
      rw [mono_setToAssign]
      by_cases hSw : S ⊆ w
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hSnot
        have hSss : S ⊂ w := Finset.ssubset_iff_subset_ne.mpr ⟨hSw, hSnot.2⟩
        have hc0 : mlCoeff fz S = 0 := by
          by_contra hc
          exact hnoProper S hSss ((mem_nonconstMonos fz S).mpr ⟨hSnot.1, hc⟩)
        simp [hc0]
      · simp [hSw]
    have hcw : mlCoeff fz w ≠ 0 := by
      intro hc0
      have : f (assignOr z (setToAssign w)) = f z := by
        change fz (setToAssign w) = f z
        rw [hfw, hc0, add_zero, hfz0]
      exact hne this
    refine ⟨(mem_nonconstMonos fz w).mpr
      ⟨Finset.nonempty_iff_ne_empty.mp (nonempty_of_mem_sensBlocks hwW), hcw⟩,
      fun u hu huw => ?_⟩
    by_contra hune
    exact hnoProper u (Finset.ssubset_iff_subset_ne.mpr ⟨huw, hune⟩) hu
  · rintro ⟨hwM, hwMinM⟩
    obtain ⟨hwNe, hcw⟩ := (mem_nonconstMonos fz w).mp hwM
    have hwDisj : Disjoint w (assignToSet z) := hdisjM w hwM
    have hfw : fz (setToAssign w) = fz (assignZero n) + mlCoeff fz w := by
      rw [mlCoeff_eval fz (setToAssign w)]
      have hpair : ∑ S ∈ ({∅, w} : Finset (Finset (Fin n))),
          mlCoeff fz S * mono ℝ S (setToAssign w) = mlCoeff fz ∅ + mlCoeff fz w := by
        rw [Finset.sum_pair hwNe.symm, mono_setToAssign, mono_setToAssign]
        simp
      rw [← mlCoeff_empty fz, ← hpair]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
      rw [mono_setToAssign]
      by_cases hSw : S ⊆ w
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hSnot
        have hc0 : mlCoeff fz S = 0 := by
          by_contra hc
          exact hSnot.2 (hwMinM S ((mem_nonconstMonos fz S).mpr ⟨hSnot.1, hc⟩) hSw)
        simp [hc0]
      · simp [hSw]
    have hwW : w ∈ sensBlocks f z := by
      refine (mem_sensBlocks f z w).mpr ⟨hwDisj, ?_⟩
      change fz (setToAssign w) ≠ f z
      rw [hfw, hfz0]
      intro hEq; exact hcw (by linarith)
    refine ⟨hwW, fun u huW huw => ?_⟩
    by_contra hune
    have hfu : fz (setToAssign u) = fz (assignZero n) := by
      rw [mlCoeff_eval fz (setToAssign u)]
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro S _ hSne
        rw [mono_setToAssign]
        by_cases hSu : S ⊆ u
        · have hc0 : mlCoeff fz S = 0 := by
            by_contra hc
            have hEq := hwMinM S ((mem_nonconstMonos fz S).mpr ⟨hSne, hc⟩) (hSu.trans huw)
            exact hune (Finset.Subset.antisymm huw (hEq ▸ hSu))
          simp [hc0]
        · simp [hSu]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    have hneU := ((mem_sensBlocks f z u).mp huW).2
    exact hneU (by change fz (setToAssign u) = f z; rw [hfu, hfz0])

end SensitiveBlocks

/-! ## Section 3: The Four Measures (`MBS`, `FMBS`, `FHSC`, `HSC`) & LP Duality (Claim 2.15) -/

section ComplexityMeasuresAndLP

variable {n : ℕ}

/-- Monotone block sensitivity `MBS(f, z)`: maximum number of pairwise disjoint sets in `W(f, z)`. -/
noncomputable def mbsAt (f : Assignment n → ℝ) (z : Assignment n) : ℕ := by
  classical
  exact ((sensBlocks f z).powerset.filter fun (P : Finset (Finset (Fin n))) =>
    (P : Set (Finset (Fin n))).PairwiseDisjoint id).sup Finset.card

/-- Global monotone block sensitivity `MBS(f) = max_z MBS(f, z)`. -/
noncomputable def mbs (f : Assignment n → ℝ) : ℕ :=
  Finset.univ.sup fun z => mbsAt f z

/-- Characterization of `k ≤ mbsAt f z` via a pairwise disjoint packing of size `k`. -/
theorem le_mbsAt_iff (f : Assignment n → ℝ) (z : Assignment n) (k : ℕ) :
    k ≤ mbsAt f z ↔
      ∃ P : Finset (Finset (Fin n)),
        P ⊆ sensBlocks f z ∧ (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧ k ≤ P.card := by
  classical
  unfold mbsAt
  constructor
  · intro hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨∅, Finset.empty_subset _, by simp, Nat.zero_le _⟩
    · have hne : ((sensBlocks f z).powerset.filter fun (P : Finset (Finset (Fin n))) =>
          (P : Set (Finset (Fin n))).PairwiseDisjoint id).Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
      obtain ⟨P, hPm, hPeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
      obtain ⟨hPsub, hPdisj⟩ := Finset.mem_filter.mp hPm
      exact ⟨P, Finset.mem_powerset.mp hPsub, hPdisj, hPeq ▸ hk⟩
  · rintro ⟨P, hPsub, hPdisj, hcard⟩
    exact hcard.trans (Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPsub, hPdisj⟩))

/-- Indexed witness characterization of `k ≤ mbsAt f z`. -/
theorem le_mbsAt_of_indexed {f : Assignment n → ℝ} {z : Assignment n} {k : ℕ}
    (w : Fin k → Finset (Fin n)) (hmem : ∀ i, w i ∈ sensBlocks f z)
    (hdisj : ∀ i j, i ≠ j → Disjoint (w i) (w j)) : k ≤ mbsAt f z := by
  classical
  have hinj : Function.Injective w := by
    intro i j heq
    by_contra hne
    have hd := hdisj i j hne
    rw [heq, Finset.disjoint_iff_inter_eq_empty, Finset.inter_self] at hd
    exact empty_notMem_sensBlocks f z (hd ▸ hmem j)
  rw [le_mbsAt_iff]
  refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact hmem i
  · intro u hu v hv hne
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact hdisj i j fun hij => hne (hij ▸ rfl)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Extracting an indexed family of `k` pairwise disjoint blocks from `k ≤ mbsAt f z`. -/
theorem indexed_of_le_mbsAt {f : Assignment n → ℝ} {z : Assignment n} {k : ℕ}
    (hk : k ≤ mbsAt f z) :
    ∃ w : Fin k → Finset (Fin n),
      (∀ i, w i ∈ sensBlocks f z) ∧ (∀ i j, i ≠ j → Disjoint (w i) (w j)) := by
  classical
  obtain ⟨P, hPsub, hPdisj, hPcard⟩ := (le_mbsAt_iff f z k).mp hk
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hPcard
  let e : Fin k ≃ Q := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQcard])).symm
  refine ⟨fun i => (e i).1, fun i => hPsub (hQP (e i).2), fun i j hij => ?_⟩
  have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
  exact hPdisj (hQP (e i).2) (hQP (e j).2) hne

/-- `mbsAt f z = 0` iff `W(f, z) = ∅`. -/
theorem mbsAt_eq_zero_iff (f : Assignment n → ℝ) (z : Assignment n) :
    mbsAt f z = 0 ↔ sensBlocks f z = ∅ := by
  constructor
  · intro h0
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have h1 : 1 ≤ mbsAt f z := (le_mbsAt_iff f z 1).mpr
      ⟨{w}, Finset.singleton_subset_iff.mpr hw, by simp, by simp⟩
    omega
  · intro hempty
    by_contra hne
    have h1 : 1 ≤ mbsAt f z := by omega
    obtain ⟨P, hPsub, _, hPcard⟩ := (le_mbsAt_iff f z 1).mp h1
    rw [hempty, Finset.subset_empty] at hPsub
    simp [hPsub] at hPcard

/-- `mbs f` is attained at some `z : Assignment n`. -/
theorem exists_mbs_attained (f : Assignment n → ℝ) :
    ∃ z : Assignment n, mbs f = mbsAt f z := by
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Assignment n)))
    Finset.univ_nonempty (fun z => mbsAt f z)
  exact ⟨z, hz⟩

/-- Pointwise bound `mbsAt f z ≤ mbs f`. -/
theorem mbsAt_le_mbs (f : Assignment n → ℝ) (z : Assignment n) : mbsAt f z ≤ mbs f :=
  Finset.le_sup (f := fun z => mbsAt f z) (Finset.mem_univ z)

/-- Predicate that `H ⊆ Fin n` is a hitting set for the set system `F`. -/
def IsHittingSet (F : Finset (Finset (Fin n))) (H : Finset (Fin n)) : Prop :=
  ∀ w ∈ F, (H ∩ w).Nonempty

/-- `IsHittingSet` on `W(f, z)` is identical to `IsHittingSet` on `M(f_z)`. -/
theorem isHittingSet_sensBlocks_iff_nonconstMonos (f : Assignment n → ℝ) (z : Assignment n)
    (H : Finset (Fin n)) :
    IsHittingSet (sensBlocks f z) H ↔ IsHittingSet (nonconstMonos (restrictAtOne f z)) H := by
  constructor
  · intro hH w hwM
    obtain ⟨w', hw'w, hw'Min⟩ := exists_minimal_subset hwM
    have hw'W : w' ∈ sensBlocks f z := ((claim_2_1_minimal_W_iff_minimal_M f z w').mpr hw'Min).1
    obtain ⟨i, hi⟩ := hH w' hw'W
    obtain ⟨hiH, hiw'⟩ := Finset.mem_inter.mp hi
    exact ⟨i, Finset.mem_inter.mpr ⟨hiH, hw'w hiw'⟩⟩
  · intro hH w hwW
    obtain ⟨w', hw'w, hw'Min⟩ := exists_minimal_subset hwW
    have hw'M : w' ∈ nonconstMonos (restrictAtOne f z) :=
      ((claim_2_1_minimal_W_iff_minimal_M f z w').mp hw'Min).1
    obtain ⟨i, hi⟩ := hH w' hw'M
    obtain ⟨hiH, hiw'⟩ := Finset.mem_inter.mp hi
    exact ⟨i, Finset.mem_inter.mpr ⟨hiH, hw'w hiw'⟩⟩

/-- Hitting set complexity `HSC(F)` of any set system `F` with `∅ ∉ F`. -/
noncomputable def hscSetSystem (F : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact if hne : ((Finset.univ : Finset (Finset (Fin n))).filter (IsHittingSet F)).Nonempty then
    ((Finset.univ : Finset (Finset (Fin n))).filter (IsHittingSet F)).inf' hne Finset.card
  else n

/-- Hitting set complexity `HSC(f, z)` at input `z`. -/
noncomputable def hscAt (f : Assignment n → ℝ) (z : Assignment n) : ℕ :=
  hscSetSystem (sensBlocks f z)

/-- Global hitting set complexity `HSC(f) = max_z HSC(f, z)`. -/
noncomputable def hsc (f : Assignment n → ℝ) : ℕ :=
  Finset.univ.sup fun z => hscAt f z

/-- If `∅ ∉ F`, then `Finset.univ` is a hitting set of `F`. -/
theorem isHittingSet_univ {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F) :
    IsHittingSet F Finset.univ := fun w hw => by
  have hwne : w.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => h0 (h ▸ hw)
  simpa using hwne

/-- Characterization of `hscSetSystem F ≤ h` for any `F` with `∅ ∉ F`. -/
theorem hscSetSystem_le_iff {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F) (h : ℕ) :
    hscSetSystem F ≤ h ↔ ∃ H : Finset (Fin n), IsHittingSet F H ∧ H.card ≤ h := by
  classical
  have hne : ((Finset.univ : Finset (Finset (Fin n))).filter (IsHittingSet F)).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isHittingSet_univ h0⟩⟩
  unfold hscSetSystem
  rw [dite_eq_left hne]
  constructor
  · intro hle
    obtain ⟨H, hHm, hHeq⟩ := Finset.exists_mem_eq_inf' hne Finset.card
    exact ⟨H, (Finset.mem_filter.mp hHm).2, hHeq ▸ hle⟩
  · rintro ⟨H, hH, hcard⟩
    exact (Finset.inf'_le (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)).trans hcard

/-- Characterization of `hscAt f z ≤ h`. -/
theorem hscAt_le_iff (f : Assignment n → ℝ) (z : Assignment n) (h : ℕ) :
    hscAt f z ≤ h ↔ ∃ H : Finset (Fin n), IsHittingSet (sensBlocks f z) H ∧ H.card ≤ h :=
  hscSetSystem_le_iff (empty_notMem_sensBlocks f z) h

/-- `hscAt f z` equals `hscSetSystem (nonconstMonos (restrictAtOne f z))`. -/
theorem hscAt_eq_hsc_nonconstMonos (f : Assignment n → ℝ) (z : Assignment n) :
    hscAt f z = hscSetSystem (nonconstMonos (restrictAtOne f z)) := by
  unfold hscAt hscSetSystem
  have hpred : IsHittingSet (sensBlocks f z) =
      IsHittingSet (nonconstMonos (restrictAtOne f z)) :=
    funext fun H => propext (isHittingSet_sensBlocks_iff_nonconstMonos f z H)
  rw [hpred]

/-- `hscAt f z ≤ hsc f`. -/
theorem hscAt_le_hsc (f : Assignment n → ℝ) (z : Assignment n) : hscAt f z ≤ hsc f :=
  Finset.le_sup (f := fun z => hscAt f z) (Finset.mem_univ z)

/-- A real fractional packing of set system `F`: `a ≥ 0`, supported on `F`, with coordinate loads
at most `1`. -/
def IsFracPacking (F : Finset (Finset (Fin n))) (a : Finset (Fin n) → ℝ) : Prop :=
  (∀ w, 0 ≤ a w) ∧ (∀ w, w ∉ F → a w = 0) ∧
    (∀ i : Fin n, ∑ w ∈ F.filter (fun w => i ∈ w), a w ≤ 1)

/-- A real fractional cover (fractional hitting set) of `F`: `b ≥ 0` hitting every `w ∈ F` with
weight at least `1`. -/
def IsFracCover (F : Finset (Finset (Fin n))) (b : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ b i) ∧ (∀ w ∈ F, 1 ≤ ∑ i ∈ w, b i)

/-- **Weak LP Duality:** every fractional packing value is at most every fractional cover value. -/
theorem fracPacking_le_fracCover {F : Finset (Finset (Fin n))}
    {a : Finset (Fin n) → ℝ} {b : Fin n → ℝ}
    (ha : IsFracPacking F a) (hb : IsFracCover F b) :
    ∑ w ∈ F, a w ≤ ∑ i : Fin n, b i := by
  calc ∑ w ∈ F, a w
      ≤ ∑ w ∈ F, a w * (∑ i ∈ w, b i) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have := mul_le_mul_of_nonneg_left (hb.2 w hw) (ha.1 w)
        simpa using this
    _ = ∑ w ∈ F, ∑ i : Fin n, if i ∈ w then a w * b i else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        ext i; simp
    _ = ∑ i : Fin n, (∑ w ∈ F.filter (fun w => i ∈ w), a w) * b i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ i : Fin n, 1 * b i := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha.2.2 i) (hb.1 i)
    _ = ∑ i : Fin n, b i := by simp

/-- Every fractional packing of `F` (when `∅ ∉ F`) is bounded in `[0, 1]` at every `w`. -/
private theorem fracPacking_le_one {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F)
    {a : Finset (Fin n) → ℝ} (ha : IsFracPacking F a) (w : Finset (Fin n)) : a w ≤ 1 := by
  by_cases hw : w ∈ F
  · have hwne : w.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => h0 (h ▸ hw)
    obtain ⟨i, hi⟩ := hwne
    calc a w ≤ ∑ u ∈ F.filter (fun u => i ∈ u), a u :=
          Finset.single_le_sum (fun u _ => ha.1 u) (Finset.mem_filter.mpr ⟨hw, hi⟩)
      _ ≤ 1 := ha.2.2 i
  · rw [ha.2.1 w hw]; norm_num

/-- Exact existence of an optimal fractional packing via compactness of `[0, 1]^{2^n}`. -/
private theorem exists_opt_fracPacking {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F) :
    ∃ a : Finset (Fin n) → ℝ, IsFracPacking F a ∧
      ∀ a', IsFracPacking F a' → ∑ w ∈ F, a' w ≤ ∑ w ∈ F, a w := by
  let K : Set (Finset (Fin n) → ℝ) := {a | IsFracPacking F a}
  let B : Set (Finset (Fin n) → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hKB : K ⊆ B := fun a ha w _ => ⟨ha.1 w, fracPacking_le_one h0 ha w⟩
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {a : Finset (Fin n) → ℝ | ∀ w, 0 ≤ a w} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)
    have h2 : IsClosed {a : Finset (Fin n) → ℝ | ∀ w, w ∉ F → a w = 0} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun w => ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_eq (continuous_apply w) continuous_const
    have h3 : IsClosed {a : Finset (Fin n) → ℝ |
        ∀ i : Fin n, ∑ w ∈ F.filter (fun w => i ∈ w), a w ≤ 1} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le
        (continuous_finsetSum (F.filter fun w => i ∈ w) fun w _ => continuous_apply w)
        continuous_const
    have hKeq : K = ({a : Finset (Fin n) → ℝ | ∀ w, 0 ≤ a w} ∩
        {a : Finset (Fin n) → ℝ | ∀ w, w ∉ F → a w = 0}) ∩
        {a : Finset (Fin n) → ℝ | ∀ i : Fin n, ∑ w ∈ F.filter (fun w => i ∈ w), a w ≤ 1} := by
      ext a; simp only [K, IsFracPacking, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hKeq]
    exact (h1.inter h2).inter h3
  have hKcomp : IsCompact K := hB.of_isClosed_subset hKclosed hKB
  have hKne : K.Nonempty := ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩
  have hcont : ContinuousOn (fun a : Finset (Fin n) → ℝ => ∑ w ∈ F, a w) K :=
    (continuous_finsetSum F fun w _ => continuous_apply w).continuousOn
  obtain ⟨a, haK, haMax⟩ := hKcomp.exists_isMaxOn hKne hcont
  exact ⟨a, haK, fun a' ha' => haMax ha'⟩

/-- Exact existence of an optimal fractional cover via compactness of `[0, 1]^n`. -/
private theorem exists_opt_fracCover {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F) :
    ∃ b : Fin n → ℝ, IsFracCover F b ∧
      ∀ b', IsFracCover F b' → ∑ i : Fin n, b i ≤ ∑ i : Fin n, b' i := by
  let K : Set (Fin n → ℝ) := {b | IsFracCover F b ∧ ∀ i, b i ≤ 1}
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hKB : K ⊆ B := fun b hb i _ => ⟨hb.1.1 i, hb.2 i⟩
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {b : Fin n → ℝ | ∀ i, 0 ≤ b i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {b : Fin n → ℝ | ∀ w ∈ F, 1 ≤ ∑ i ∈ w, b i} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun w => ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le continuous_const
        (continuous_finsetSum w fun i _ => continuous_apply i)
    have h3 : IsClosed {b : Fin n → ℝ | ∀ i, b i ≤ 1} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
    have hKeq : K = ({b : Fin n → ℝ | ∀ i, 0 ≤ b i} ∩
        {b : Fin n → ℝ | ∀ w ∈ F, 1 ≤ ∑ i ∈ w, b i}) ∩
        {b : Fin n → ℝ | ∀ i, b i ≤ 1} := by
      ext b; simp only [K, IsFracCover, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hKeq]
    exact (h1.inter h2).inter h3
  have hKcomp : IsCompact K := hB.of_isClosed_subset hKclosed hKB
  have hKne : K.Nonempty := by
    refine ⟨fun _ => 1, ⟨fun _ => by norm_num, fun w hw => ?_⟩, fun _ => le_rfl⟩
    have hwne : w.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => h0 (h ▸ hw)
    have h1 : (1 : ℕ) ≤ w.card := Finset.card_pos.mpr hwne
    simpa using (show (1 : ℝ) ≤ (w.card : ℝ) by exact_mod_cast h1)
  have hcont : ContinuousOn (fun b : Fin n → ℝ => ∑ i : Fin n, b i) K :=
    (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).continuousOn
  obtain ⟨b, hbK, hbMin⟩ := hKcomp.exists_isMinOn hKne hcont
  refine ⟨b, hbK.1, fun b' hb' => ?_⟩
  let bClamp : Fin n → ℝ := fun i => min (b' i) 1
  have hclampK : bClamp ∈ K := by
    refine ⟨⟨fun i => le_min (hb'.1 i) (by norm_num), fun w hw => ?_⟩, fun i => min_le_right _ _⟩
    by_cases hex : ∃ i ∈ w, 1 ≤ b' i
    · obtain ⟨i, hi, hbi⟩ := hex
      have h1 : bClamp i = 1 := min_eq_right hbi
      calc (1 : ℝ) = bClamp i := h1.symm
        _ ≤ ∑ j ∈ w, bClamp j :=
            Finset.single_le_sum (fun j _ => le_min (hb'.1 j) (by norm_num)) hi
    · push Not at hex
      have heq : ∑ i ∈ w, bClamp i = ∑ i ∈ w, b' i :=
        Finset.sum_congr rfl fun i hi => min_eq_left (le_of_lt (hex i hi))
      rw [heq]; exact hb'.2 w hw
  have hle : ∑ i : Fin n, b i ≤ ∑ i : Fin n, bClamp i := hbMin hclampK
  exact hle.trans (Finset.sum_le_sum fun i _ => min_le_left _ _)

/-- **LP Packing Value `fmbsSetSystem F`:** maximum value of a fractional packing of `F`. -/
noncomputable def fmbsSetSystem (F : Finset (Finset (Fin n))) : ℝ :=
  if h0 : ∅ ∉ F then
    ∑ w ∈ F, Classical.choose (exists_opt_fracPacking h0) w
  else 0

/-- **LP Covering Value `fhscSetSystem F`:** minimum value of a fractional cover of `F`. -/
noncomputable def fhscSetSystem (F : Finset (Finset (Fin n))) : ℝ :=
  if h0 : ∅ ∉ F then
    ∑ i : Fin n, Classical.choose (exists_opt_fracCover h0) i
  else 0

/-- Existence of an attaining fractional packing for `fmbsSetSystem F`. -/
theorem exists_attaining_fracPacking {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F) :
    ∃ a : Finset (Fin n) → ℝ, IsFracPacking F a ∧ ∑ w ∈ F, a w = fmbsSetSystem F := by
  refine ⟨Classical.choose (exists_opt_fracPacking h0),
    (Classical.choose_spec (exists_opt_fracPacking h0)).1, ?_⟩
  simp [fmbsSetSystem, h0]

/-- Every fractional packing has value at most `fmbsSetSystem F`. -/
theorem sum_le_fmbsSetSystem {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F)
    {a : Finset (Fin n) → ℝ} (ha : IsFracPacking F a) :
    ∑ w ∈ F, a w ≤ fmbsSetSystem F := by
  simp only [fmbsSetSystem, h0, ↓reduceDIte]
  exact (Classical.choose_spec (exists_opt_fracPacking h0)).2 a ha

/-- Existence of an attaining fractional cover for `fhscSetSystem F`. -/
theorem exists_attaining_fracCover {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F) :
    ∃ b : Fin n → ℝ, IsFracCover F b ∧ ∑ i : Fin n, b i = fhscSetSystem F := by
  refine ⟨Classical.choose (exists_opt_fracCover h0),
    (Classical.choose_spec (exists_opt_fracCover h0)).1, ?_⟩
  simp [fhscSetSystem, h0]

/-- `fhscSetSystem F` is at most the value of any fractional cover. -/
theorem fhscSetSystem_le_sum {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F)
    {b : Fin n → ℝ} (hb : IsFracCover F b) :
    fhscSetSystem F ≤ ∑ i : Fin n, b i := by
  simp only [fhscSetSystem, h0, ↓reduceDIte]
  exact (Classical.choose_spec (exists_opt_fracCover h0)).2 b hb

/-- **Strong LP Duality for Set-System Packing vs. Covering via Rational Farkas' Lemma:**
For every finite set system `F` with `∅ ∉ F`, `fmbsSetSystem F = fhscSetSystem F`. -/
theorem fmbsSetSystem_eq_fhscSetSystem {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F) :
    fmbsSetSystem F = fhscSetSystem F := by
  classical
  obtain ⟨aStar, haStar, haval⟩ := exists_attaining_fracPacking h0
  obtain ⟨bStar, hbStar, hbval⟩ := exists_attaining_fracCover h0
  have hle : fmbsSetSystem F ≤ fhscSetSystem F := by
    rw [← haval, ← hbval]
    exact fracPacking_le_fracCover haStar hbStar
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  -- Set up the `(m + n) × n` rational constraint matrix for fractional covers of `F`.
  let m := F.card
  let e : Fin m ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let A : Matrix (Fin (m + n)) (Fin n) ℚ :=
    Matrix.of fun r i =>
      if hr : r.val < m then
        if i ∈ (e ⟨r.val, hr⟩).1 then (-1 : ℚ) else 0
      else
        if i.val = r.val - m then (-1 : ℚ) else 0
  let rhs : Fin (m + n) → ℚ := fun r => if r.val < m then -1 else 0
  let c : Fin n → ℚ := fun _ => -1
  have hne : ∃ x0 : Fin n → ℚ, A *ᵥ x0 ≤ rhs := by
    refine ⟨fun _ => 1, fun r => ?_⟩
    simp only [A, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hr : r.val < m
    · simp only [hr, ↓reduceDIte, ↓reduceIte]
      have hcard : 1 ≤ (e ⟨r.val, hr⟩).1.card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr fun h => h0 (h ▸ (e ⟨r.val, hr⟩).2))
      have hsum : ∑ i : Fin n, (if i ∈ (e ⟨r.val, hr⟩).1 then (-1 : ℚ) else 0) * 1 =
          -((e ⟨r.val, hr⟩).1.card : ℚ) := by
        simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
      rw [hsum]
      have h1 : (1 : ℚ) ≤ ((e ⟨r.val, hr⟩).1.card : ℚ) := by exact_mod_cast hcard
      linarith
    · simp only [hr, ↓reduceDIte, ↓reduceIte]
      have hnonpos : ∀ i : Fin n, (if i.val = r.val - m then (-1 : ℚ) else 0) * 1 ≤ 0 := by
        intro i; split_ifs <;> norm_num
      exact Finset.sum_nonpos fun i _ => hnonpos i
  have himp : ∀ x : Fin n → ℚ, A *ᵥ x ≤ rhs → c ⬝ᵥ x ≤ -q := by
    intro x hx
    have hxR : IsFracCover F (fun i => (x i : ℝ)) := by
      constructor
      · intro i
        let r : Fin (m + n) := ⟨m + i.val, by omega⟩
        have hr := hx r
        simp only [A, rhs, r, Matrix.mulVec, dotProduct, Matrix.of_apply,
          show ¬ m + i.val < m by omega, ↓reduceDIte, ↓reduceIte,
          show m + i.val - m = i.val by omega] at hr
        have hsum : ∑ j : Fin n, (if j.val = i.val then (-1 : ℚ) else 0) * x j = -x i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have : j.val ≠ i.val := fun h => hji (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hsum] at hr
        have hqnn : (0 : ℚ) ≤ x i := by linarith
        show (0 : ℝ) ≤ (x i : ℝ)
        exact_mod_cast hqnn
      · intro w hw
        let j : Fin m := e.symm ⟨w, hw⟩
        let r : Fin (m + n) := ⟨j.val, by omega⟩
        have hr := hx r
        simp only [A, rhs, r, Matrix.mulVec, dotProduct, Matrix.of_apply, j.isLt, ↓reduceDIte,
          ↓reduceIte, Fin.eta, Equiv.apply_symm_apply, j] at hr
        have hsum : ∑ i : Fin n, (if i ∈ w then (-1 : ℚ) else 0) * x i = -∑ i ∈ w, x i := by
          rw [← Finset.sum_neg_distrib]
          calc ∑ i : Fin n, (if i ∈ w then (-1 : ℚ) else 0) * x i
              = ∑ i ∈ w, (if i ∈ w then (-1 : ℚ) else 0) * x i := by
                symm
                exact Finset.sum_subset (Finset.subset_univ w) fun i _ hi => by simp [hi]
            _ = ∑ i ∈ w, -x i := Finset.sum_congr rfl fun i hi => by simp [hi]
        have hsum' : ∑ i : Fin n, (if i ∈ w then (-1 : ℚ) else 0) * x i ≤ -1 := hr
        rw [hsum] at hsum'
        have h1q : (1 : ℚ) ≤ ∑ i ∈ w, x i := by linarith
        show (1 : ℝ) ≤ ∑ i ∈ w, (x i : ℝ)
        exact_mod_cast h1q
    have hgeR : (q : ℝ) < ∑ i : Fin n, (x i : ℝ) :=
      lt_of_lt_of_le hq2 (fhscSetSystem_le_sum h0 hxR)
    have hgeQ : q ≤ ∑ i : Fin n, x i := by
      have : (q : ℝ) < ((∑ i : Fin n, x i : ℚ) : ℝ) := by simpa using hgeR
      exact le_of_lt (by exact_mod_cast this)
    have hdot : c ⬝ᵥ x = -(∑ i : Fin n, x i) := by
      simp [c, dotProduct]
    rw [hdot]; linarith
  obtain ⟨y, hy_nn, hy_eq, hy_rhs⟩ := (farkas_affine_iff A rhs c (-q) hne).mp himp
  let aQ : Finset (Fin n) → ℝ := fun w =>
    if hw : w ∈ F then (y ⟨(e.symm ⟨w, hw⟩).val, by omega⟩ : ℝ) else 0
  have haQ : IsFracPacking F aQ := by
    refine ⟨fun w => ?_, fun w hw => by simp [aQ, hw], fun i => ?_⟩
    · dsimp only [aQ]
      split_ifs
      · exact_mod_cast hy_nn _
      · rfl
    · have hi := congrFun hy_eq i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, c] at hi
      have hsplit : ∑ r : Fin (m + n), A r i * y r =
          (∑ j : Fin m, (if i ∈ (e j).1 then (-1 : ℚ) else 0) * y ⟨j.val, by omega⟩) +
          (∑ k : Fin n, (if i.val = k.val then (-1 : ℚ) else 0) * y ⟨m + k.val, by omega⟩) := by
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hcast : Fin.castAdd n j = ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [hcast]
          simp only [A, Matrix.of_apply, j.isLt, ↓reduceDIte, Fin.eta]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hnat : Fin.natAdd m k = ⟨m + k.val, by omega⟩ := Fin.ext rfl
          rw [hnat]
          simp only [A, Matrix.of_apply, show ¬ m + k.val < m by omega,
            ↓reduceDIte, show m + k.val - m = k.val by omega]
      have hhi : ∑ r : Fin (m + n), A r i * y r = -1 := hi
      rw [hsplit] at hhi
      have hsecond : ∑ k : Fin n, (if i.val = k.val then (-1 : ℚ) else 0) *
          y ⟨m + k.val, by omega⟩ = -y ⟨m + i.val, by omega⟩ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          have : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsecond] at hhi
      have hfirst : ∑ j : Fin m, (if i ∈ (e j).1 then (-1 : ℚ) else 0) * y ⟨j.val, by omega⟩ =
          -(∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => i ∈ (e j).1),
            y ⟨j.val, by omega⟩) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hfirst] at hhi
      have hyk_nn : 0 ≤ y ⟨m + i.val, by omega⟩ := hy_nn _
      have hsumQ : ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => i ∈ (e j).1),
          y ⟨j.val, by omega⟩ ≤ 1 := by linarith
      have hbij : ∑ w ∈ F.filter (fun w => i ∈ w), aQ w =
          ((∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => i ∈ (e j).1),
            y ⟨j.val, by omega⟩ : ℚ) : ℝ) := by
        push_cast
        refine Finset.sum_bij (fun w hw => e.symm ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwF, hiw⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiw⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have := congrArg (fun j => (e j).1) heq
          simpa using this
        · intro j hj
          have hij : i ∈ (e j).1 := (Finset.mem_filter.mp hj).2
          exact ⟨(e j).1, Finset.mem_filter.mpr ⟨(e j).2, hij⟩, by simp⟩
        · intro w hw
          have hwF := (Finset.mem_filter.mp hw).1
          simp [aQ, hwF]
      rw [hbij]
      exact_mod_cast hsumQ
  have hsum_val : (q : ℝ) ≤ ∑ w ∈ F, aQ w := by
    have hrhs_eq : y ⬝ᵥ rhs = -(∑ j : Fin m, y ⟨j.val, by omega⟩) := by
      rw [dotProduct, Fin.sum_univ_add]
      have h1 : ∑ j : Fin m, y (Fin.castAdd n j) * rhs (Fin.castAdd n j) =
          -(∑ j : Fin m, y ⟨j.val, by omega⟩) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcast : Fin.castAdd n j = ⟨j.val, by omega⟩ := Fin.ext rfl
        rw [hcast]
        simp [rhs, j.isLt]
      have h2 : ∑ k : Fin n, y (Fin.natAdd m k) * rhs (Fin.natAdd m k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [rhs]
      rw [h1, h2, add_zero]
    rw [hrhs_eq] at hy_rhs
    have hq_le : q ≤ ∑ j : Fin m, y ⟨j.val, by omega⟩ := by linarith
    have hbij : ∑ w ∈ F, aQ w = ((∑ j : Fin m, y ⟨j.val, by omega⟩ : ℚ) : ℝ) := by
      push_cast
      refine Finset.sum_bij (fun w hw => e.symm ⟨w, hw⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ hw₁ w₂ hw₂ heq
        have := congrArg (fun j => (e j).1) heq
        simpa using this
      · intro j _; exact ⟨(e j).1, (e j).2, by simp⟩
      · intro w hw; simp [aQ, hw]
    rw [hbij]
    exact_mod_cast hq_le
  have hcontra := sum_le_fmbsSetSystem h0 haQ
  linarith

/-- `fmbsSetSystem F` is non-negative. -/
theorem fmbsSetSystem_nonneg (F : Finset (Finset (Fin n))) : 0 ≤ fmbsSetSystem F := by
  by_cases h0 : ∅ ∉ F
  · have hz : IsFracPacking F (fun _ => 0) := ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩
    have := sum_le_fmbsSetSystem h0 hz
    simpa using this
  · simp [fmbsSetSystem, h0]

/-- `fmbsSetSystem ∅ = 0` and `fhscSetSystem ∅ = 0`. -/
@[simp] theorem fmbsSetSystem_empty : fmbsSetSystem (∅ : Finset (Finset (Fin n))) = 0 := by
  have h0 : (∅ : Finset (Fin n)) ∉ (∅ : Finset (Finset (Fin n))) := Finset.notMem_empty _
  simp [fmbsSetSystem, h0]

/-- `fhscSetSystem ∅ = 0`. -/
@[simp] theorem fhscSetSystem_empty : fhscSetSystem (∅ : Finset (Finset (Fin n))) = 0 := by
  rw [← fmbsSetSystem_eq_fhscSetSystem (Finset.notMem_empty _), fmbsSetSystem_empty]

/-- If `F` is nonempty with `∅ ∉ F`, then `1 ≤ fmbsSetSystem F`. -/
theorem one_le_fmbsSetSystem_of_nonempty {F : Finset (Finset (Fin n))} (h0 : ∅ ∉ F)
    (hne : F.Nonempty) : 1 ≤ fmbsSetSystem F := by
  classical
  obtain ⟨w₀, hw₀⟩ := hne
  let a : Finset (Fin n) → ℝ := fun w => if w = w₀ then 1 else 0
  have ha : IsFracPacking F a := by
    refine ⟨fun w => by dsimp only [a]; split_ifs <;> norm_num,
      fun w hw => by
        dsimp only [a]
        exact ite_eq_right fun h => absurd (h ▸ hw₀) hw,
      fun i => ?_⟩
    by_cases hi : i ∈ w₀
    · have : ∑ w ∈ F.filter (fun w => i ∈ w), a w = 1 := by
        rw [Finset.sum_eq_single w₀]
        · simp [a]
        · intro w _ hwne; simp [a, hwne]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hw₀, hi⟩) h
      linarith
    · have : ∑ w ∈ F.filter (fun w => i ∈ w), a w = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwne : w ≠ w₀ := fun h => hi (h ▸ (Finset.mem_filter.mp hw).2)
        simp [a, hwne]
      linarith
  have hle := sum_le_fmbsSetSystem h0 ha
  simpa [a, hw₀] using hle

/-- Monotonicity of `fhscSetSystem` under set-system inclusion. -/
theorem fhscSetSystem_mono {F₁ F₂ : Finset (Finset (Fin n))} (h0 : ∅ ∉ F₂) (hsub : F₁ ⊆ F₂) :
    fhscSetSystem F₁ ≤ fhscSetSystem F₂ := by
  have h01 : ∅ ∉ F₁ := fun h => h0 (hsub h)
  obtain ⟨b, hb, hbval⟩ := exists_attaining_fracCover h0
  rw [← hbval]
  exact fhscSetSystem_le_sum h01 ⟨hb.1, fun w hw => hb.2 w (hsub hw)⟩

/-- Fractional monotone block sensitivity `FMBS(f, z)`. -/
noncomputable def fmbsAt (f : Assignment n → ℝ) (z : Assignment n) : ℝ :=
  fmbsSetSystem (sensBlocks f z)

/-- Fractional hitting set complexity `FHSC(f, z)`. -/
noncomputable def fhscAt (f : Assignment n → ℝ) (z : Assignment n) : ℝ :=
  fhscSetSystem (sensBlocks f z)

/-- Global `FMBS(f) = max_z FMBS(f, z)`. -/
noncomputable def fmbs (f : Assignment n → ℝ) : ℝ :=
  (Finset.univ : Finset (Assignment n)).sup' Finset.univ_nonempty fun z => fmbsAt f z

/-- Global `FHSC(f) = max_z FHSC(f, z)`. -/
noncomputable def fhsc (f : Assignment n → ℝ) : ℝ :=
  (Finset.univ : Finset (Assignment n)).sup' Finset.univ_nonempty fun z => fhscAt f z

/-- Pointwise `fmbsAt f z ≤ fmbs f`. -/
theorem fmbsAt_le_fmbs (f : Assignment n → ℝ) (z : Assignment n) : fmbsAt f z ≤ fmbs f :=
  Finset.le_sup' (f := fun z => fmbsAt f z) (Finset.mem_univ z)

/-- Pointwise `fhscAt f z ≤ fhsc f`. -/
theorem fhscAt_le_fhsc (f : Assignment n → ℝ) (z : Assignment n) : fhscAt f z ≤ fhsc f :=
  Finset.le_sup' (f := fun z => fhscAt f z) (Finset.mem_univ z)

/-- `fmbs f` is attained at some `z : Assignment n`. -/
theorem exists_fmbs_attained (f : Assignment n → ℝ) :
    ∃ z : Assignment n, fmbs f = fmbsAt f z := by
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z => fmbsAt f z)
  exact ⟨z, hz⟩

/-- `0 ≤ fmbsAt f z`. -/
theorem fmbsAt_nonneg (f : Assignment n → ℝ) (z : Assignment n) : 0 ≤ fmbsAt f z :=
  fmbsSetSystem_nonneg _

/-- `0 ≤ fmbs f`. -/
theorem fmbs_nonneg (f : Assignment n → ℝ) : 0 ≤ fmbs f :=
  (fmbsAt_nonneg f (assignZero n)).trans (fmbsAt_le_fmbs f (assignZero n))

/-- `fhscAt f z = fhscSetSystem (nonconstMonos (restrictAtOne f z))` via Claim 2.1. -/
theorem fhscAt_eq_fhsc_nonconstMonos (f : Assignment n → ℝ) (z : Assignment n) :
    fhscAt f z = fhscSetSystem (nonconstMonos (restrictAtOne f z)) := by
  have hiff : ∀ b : Fin n → ℝ,
      IsFracCover (sensBlocks f z) b ↔ IsFracCover (nonconstMonos (restrictAtOne f z)) b := by
    intro b
    constructor
    · rintro ⟨hnn, hcov⟩
      refine ⟨hnn, fun w hwM => ?_⟩
      obtain ⟨w', hw'w, hw'Min⟩ := exists_minimal_subset hwM
      have hw'W := ((claim_2_1_minimal_W_iff_minimal_M f z w').mpr hw'Min).1
      exact (hcov w' hw'W).trans (Finset.sum_le_sum_of_subset_of_nonneg hw'w fun i _ _ => hnn i)
    · rintro ⟨hnn, hcov⟩
      refine ⟨hnn, fun w hwW => ?_⟩
      obtain ⟨w', hw'w, hw'Min⟩ := exists_minimal_subset hwW
      have hw'M := ((claim_2_1_minimal_W_iff_minimal_M f z w').mp hw'Min).1
      exact (hcov w' hw'M).trans (Finset.sum_le_sum_of_subset_of_nonneg hw'w fun i _ _ => hnn i)
  have h0W := empty_notMem_sensBlocks f z
  have h0M := empty_notMem_nonconstMonos (restrictAtOne f z)
  obtain ⟨b1, hb1, hb1v⟩ := exists_attaining_fracCover h0W
  obtain ⟨b2, hb2, hb2v⟩ := exists_attaining_fracCover h0M
  refine le_antisymm ?_ ?_
  · unfold fhscAt
    rw [← hb2v]
    exact fhscSetSystem_le_sum h0W ((hiff b2).mpr hb2)
  · unfold fhscAt
    rw [← hb1v]
    exact fhscSetSystem_le_sum h0M ((hiff b1).mp hb1)

/-- **KLMY '21 Claim 2.15 (`claim_2_15_chain`):**
For every `f : {0, 1}^n → ℝ` and `z ∈ {0, 1}^n`,
`MBS(f, z) ≤ FMBS(f, z) = FHSC(f, z) ≤ HSC(f, z)`. -/
theorem claim_2_15_chain (f : Assignment n → ℝ) (z : Assignment n) :
    (mbsAt f z : ℝ) ≤ fmbsAt f z ∧ fmbsAt f z = fhscAt f z ∧ fhscAt f z ≤ (hscAt f z : ℝ) := by
  classical
  have h0 := empty_notMem_sensBlocks f z
  have heq : fmbsAt f z = fhscAt f z := fmbsSetSystem_eq_fhscSetSystem h0
  have h1 : (mbsAt f z : ℝ) ≤ fmbsAt f z := by
    obtain ⟨P, hPsub, hPdisj, hPcard⟩ := (le_mbsAt_iff f z (mbsAt f z)).mp le_rfl
    let a : Finset (Fin n) → ℝ := fun w => if w ∈ P then 1 else 0
    have ha : IsFracPacking (sensBlocks f z) a := by
      refine ⟨fun w => by dsimp only [a]; split_ifs <;> norm_num,
        fun w hw => by dsimp only [a]; exact ite_eq_right fun h => hw (hPsub h), fun i => ?_⟩
      by_cases hex : ∃ w ∈ P, i ∈ w
      · obtain ⟨w₀, hw₀P, hiw₀⟩ := hex
        have hsum : ∑ w ∈ (sensBlocks f z).filter (fun w => i ∈ w), a w = 1 := by
          rw [Finset.sum_eq_single w₀]
          · simp [a, hw₀P]
          · intro w hw hwne
            have hiw := (Finset.mem_filter.mp hw).2
            have hnotP : w ∉ P := fun hwP =>
              Finset.disjoint_left.mp (hPdisj hwP hw₀P hwne) hiw hiw₀
            simp [a, hnotP]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨hPsub hw₀P, hiw₀⟩) h
        linarith
      · push Not at hex
        have hsum : ∑ w ∈ (sensBlocks f z).filter (fun w => i ∈ w), a w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have hnotP : w ∉ P := fun hwP => hex w hwP (Finset.mem_filter.mp hw).2
          simp [a, hnotP]
        linarith
    have hsumP : ∑ w ∈ sensBlocks f z, a w = (P.card : ℝ) := by
      dsimp only [a]
      rw [← Finset.sum_filter]
      have hfilt : (sensBlocks f z).filter (fun w => w ∈ P) = P := by
        ext w; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hPsub h, h⟩⟩
      simp [hfilt]
    have hle : (P.card : ℝ) ≤ fmbsAt f z := hsumP ▸ sum_le_fmbsSetSystem h0 ha
    exact (show (mbsAt f z : ℝ) ≤ (P.card : ℝ) by exact_mod_cast hPcard).trans hle
  have h2 : fhscAt f z ≤ (hscAt f z : ℝ) := by
    obtain ⟨H, hH, hHcard⟩ := (hscAt_le_iff f z (hscAt f z)).mp le_rfl
    let b : Fin n → ℝ := fun i => if i ∈ H then 1 else 0
    have hb : IsFracCover (sensBlocks f z) b := by
      refine ⟨fun i => by dsimp only [b]; split_ifs <;> norm_num, fun w hw => ?_⟩
      obtain ⟨i, hi⟩ := hH w hw
      obtain ⟨hiH, hiw⟩ := Finset.mem_inter.mp hi
      calc (1 : ℝ) = b i := by simp [b, hiH]
        _ ≤ ∑ j ∈ w, b j :=
            Finset.single_le_sum (fun j _ => by dsimp only [b]; split_ifs <;> norm_num) hiw
    have hsumH : ∑ i : Fin n, b i = (H.card : ℝ) := by
      simp [b]
    have hle : fhscAt f z ≤ (H.card : ℝ) := hsumH ▸ fhscSetSystem_le_sum h0 hb
    exact hle.trans (by exact_mod_cast hHcard)
  exact ⟨h1, heq, h2⟩

/-- Global Claim 2.15 chain: `MBS(f) ≤ FMBS(f) = FHSC(f) ≤ HSC(f)`. -/
theorem claim_2_15_global (f : Assignment n → ℝ) :
    (mbs f : ℝ) ≤ fmbs f ∧ fmbs f = fhsc f ∧ fhsc f ≤ (hsc f : ℝ) := by
  have heq : fmbs f = fhsc f := by
    unfold fmbs fhsc
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun z _ => (claim_2_15_chain f z).2.1
  have h1 : (mbs f : ℝ) ≤ fmbs f := by
    obtain ⟨z, hz⟩ := exists_mbs_attained f
    rw [hz]
    exact (claim_2_15_chain f z).1.trans (fmbsAt_le_fmbs f z)
  have h2 : fhsc f ≤ (hsc f : ℝ) := by
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z => fhscAt f z)
    change fhsc f = fhscAt f z at hz
    rw [hz]
    exact (claim_2_15_chain f z).2.2.trans (by exact_mod_cast hscAt_le_hsc f z)
  exact ⟨h1, heq, h2⟩

/-- **Definition 2.5 (Smooth distribution):** `D` is a `p`-smooth probability distribution supported
on `S ⊆ Finset (Fin n)`. -/
def IsSmoothDistOn (S : Finset (Finset (Fin n))) (p : ℝ) (D : Finset (Fin n) → ℝ) : Prop :=
  (∀ w, 0 ≤ D w) ∧ (∀ w, w ∉ S → D w = 0) ∧ (∑ w ∈ S, D w = 1) ∧
    (∀ i : Fin n, ∑ w ∈ S.filter (fun w => i ∈ w), D w ≤ p)

/-- **Definition 2.6 Equivalence (`fmbsAt_smooth_dist_iff`):**
When `W(f, z)` is nonempty, `1 / FMBS(f, z)` is the **smallest** `p > 0` admitting a `p`-smooth
distribution supported on `W(f, z)`. -/
theorem fmbsAt_smooth_dist_iff {f : Assignment n → ℝ} {z : Assignment n}
    (hne : (sensBlocks f z).Nonempty) :
    (∃ D, IsSmoothDistOn (sensBlocks f z) ((fmbsAt f z)⁻¹) D) ∧
    (∀ p > 0, (∃ D, IsSmoothDistOn (sensBlocks f z) p D) → (fmbsAt f z)⁻¹ ≤ p) := by
  have h0 := empty_notMem_sensBlocks f z
  have hVge1 : 1 ≤ fmbsAt f z := one_le_fmbsSetSystem_of_nonempty h0 hne
  have hVpos : 0 < fmbsAt f z := lt_of_lt_of_le zero_lt_one hVge1
  constructor
  · obtain ⟨a, ha, haval⟩ := exists_attaining_fracPacking h0
    change ∑ w ∈ sensBlocks f z, a w = fmbsAt f z at haval
    refine ⟨fun w => a w / fmbsAt f z,
      fun w => div_nonneg (ha.1 w) hVpos.le,
      fun w hw => by simp [ha.2.1 w hw], ?_, fun i => ?_⟩
    · rw [← Finset.sum_div, haval, div_self hVpos.ne']
    · rw [← Finset.sum_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (ha.2.2 i) hVpos.le
  · rintro p hp ⟨D, hnn, hsupp, hsum1, hsm⟩
    let a : Finset (Fin n) → ℝ := fun w => D w / p
    have ha : IsFracPacking (sensBlocks f z) a := by
      refine ⟨fun w => div_nonneg (hnn w) hp.le,
        fun w hw => by simp [a, hsupp w hw], fun i => ?_⟩
      dsimp only [a]
      rw [← Finset.sum_div]
      exact (div_le_one hp).mpr (hsm i)
    have hle : p⁻¹ ≤ fmbsAt f z := by
      have h := sum_le_fmbsSetSystem h0 ha
      dsimp only [a] at h
      rw [← Finset.sum_div, hsum1, one_div] at h
      exact h
    exact (inv_le_comm₀ hp hVpos).mp hle

/-- **Definition 2.13 Equivalence (Repaired: largest `p > 0`):**
When `W(f, z)` is nonempty, `1 / FHSC(f, z)` is the **largest** `p > 0` admitting a probability
distribution `D` over `Fin n` that hits every `w ∈ W(f, z)` with probability at least `p`. -/
def IsHittingDistOn (F : Finset (Finset (Fin n))) (p : ℝ) (D : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ D i) ∧ (∑ i : Fin n, D i = 1) ∧ (∀ w ∈ F, p ≤ ∑ i ∈ w, D i)

/-- Equivalence between `FHSC(f, z)` and the **maximum** hitting probability `p > 0`
(repairing the printed "smallest" inversion in Definition 2.13). -/
theorem fhscAt_hitting_dist_iff {f : Assignment n → ℝ} {z : Assignment n}
    (hne : (sensBlocks f z).Nonempty) :
    (∃ D, IsHittingDistOn (sensBlocks f z) ((fhscAt f z)⁻¹) D) ∧
    (∀ p > 0, (∃ D, IsHittingDistOn (sensBlocks f z) p D) → p ≤ (fhscAt f z)⁻¹) := by
  have h0 := empty_notMem_sensBlocks f z
  have hVge1 : 1 ≤ fhscAt f z := by
    rw [← (claim_2_15_chain f z).2.1]
    exact one_le_fmbsSetSystem_of_nonempty h0 hne
  have hVpos : 0 < fhscAt f z := lt_of_lt_of_le zero_lt_one hVge1
  constructor
  · obtain ⟨b, hb, hbval⟩ := exists_attaining_fracCover h0
    change ∑ i : Fin n, b i = fhscAt f z at hbval
    refine ⟨fun i => b i / fhscAt f z,
      fun i => div_nonneg (hb.1 i) hVpos.le, ?_, fun w hw => ?_⟩
    · rw [← Finset.sum_div, hbval, div_self hVpos.ne']
    · rw [← Finset.sum_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (hb.2 w hw) hVpos.le
  · rintro p hp ⟨D, hnn, hsum1, hhit⟩
    let b : Fin n → ℝ := fun i => D i / p
    have hb : IsFracCover (sensBlocks f z) b := by
      refine ⟨fun i => div_nonneg (hnn i) hp.le, fun w hw => ?_⟩
      dsimp only [b]
      rw [← Finset.sum_div]
      exact (one_le_div hp).mpr (hhit w hw)
    have hle : fhscAt f z ≤ p⁻¹ := by
      have h := fhscSetSystem_le_sum h0 hb
      dsimp only [b] at h
      rw [← Finset.sum_div, hsum1, one_div] at h
      exact h
    exact (le_inv_comm₀ hVpos hp).mp hle

end ComplexityMeasuresAndLP

/-! ## Section 4: Claim 3.5 & Lemma 3.2 (`FMBS(f) ≤ 6 · MBS(f)² ≤ 9 · MBS(f)²`) -/

section Lemma32

variable {n : ℕ}

/-- **KLMY '21 Claim 3.5 (`claim_3_5_smooth_noise_bound`):**
For any `q`-smooth distribution `D` supported on subsets disjoint from `z`,
`Pr_{w ∼ D}[f(z) ≠ f(z ∨ w)] ≤ q · FMBS(f, z)`. -/
theorem claim_3_5_smooth_noise_bound (f : Assignment n → ℝ) (z : Assignment n)
    {q : ℝ} (hq : 0 ≤ q) (D : Finset (Fin n) → ℝ)
    (hnn : ∀ w, 0 ≤ D w)
    (_hdisj : ∀ w, D w ≠ 0 → Disjoint w (assignToSet z))
    (hsmooth : ∀ i : Fin n, ∑ w ∈ Finset.univ.filter (fun w => i ∈ w), D w ≤ q) :
    ∑ w ∈ sensBlocks f z, D w ≤ q * fmbsAt f z := by
  have h0 := empty_notMem_sensBlocks f z
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · have hzero : ∀ w ∈ sensBlocks f z, D w = 0 := by
      intro w hw
      obtain ⟨i, hi⟩ := nonempty_of_mem_sensBlocks hw
      have hle : D w ≤ ∑ u ∈ Finset.univ.filter (fun u => i ∈ u), D u :=
        Finset.single_le_sum (fun u _ => hnn u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have := hsmooth i
      linarith [hnn w]
    rw [Finset.sum_eq_zero hzero, zero_mul]
  · let a : Finset (Fin n) → ℝ := fun w => if w ∈ sensBlocks f z then D w / q else 0
    have ha : IsFracPacking (sensBlocks f z) a := by
      refine ⟨fun w => ?_, fun w hw => ite_eq_right hw, fun i => ?_⟩
      · dsimp only [a]
        split_ifs
        · exact div_nonneg (hnn w) hqpos.le
        · rfl
      have hsub : (sensBlocks f z).filter (fun w => i ∈ w) ⊆
          Finset.univ.filter (fun w => i ∈ w) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hsum : ∑ w ∈ (sensBlocks f z).filter (fun w => i ∈ w), a w =
          (∑ w ∈ (sensBlocks f z).filter (fun w => i ∈ w), D w) / q := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun w hw => by
          dsimp only [a]; exact ite_eq_left (Finset.mem_filter.mp hw).1
      rw [hsum]
      exact (div_le_one hqpos).mpr
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hnn u).trans (hsmooth i))
    have hle := sum_le_fmbsSetSystem h0 ha
    have hsum : ∑ w ∈ sensBlocks f z, a w = (∑ w ∈ sensBlocks f z, D w) / q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w hw => by dsimp only [a]; exact ite_eq_left hw
    rw [hsum] at hle
    exact ((div_le_iff₀ hqpos).mp hle).trans_eq (mul_comm _ _)

/-- Pushforward weight of a finite map `φ : α → Finset (Fin n)` under weights `μ : α → ℝ`. -/
private def pushWeight {α : Type*} [Fintype α] (μ : α → ℝ) (φ : α → Finset (Fin n))
    (S : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => φ x = S), μ x

private theorem sum_pushWeight_filter {α : Type*} [Fintype α] (μ : α → ℝ)
    (φ : α → Finset (Fin n)) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ∑ S ∈ Finset.univ.filter P, pushWeight μ φ S = ∑ x ∈ Finset.univ.filter (fun x => P (φ x)), μ x := by
  classical
  unfold pushWeight
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨S, hPS, hEq⟩ => hEq ▸ hPS, fun hP => ⟨φ x, hP, rfl⟩⟩
  · intro S₁ _ S₂ _ hne
    exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)

/-- Pairwise overlap set `u(w) = ⋃_{i ≠ j} (w i ∩ w j)`. -/
private def overlapSet {k : ℕ} (w : Fin k → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun ℓ => ∃ i j : Fin k, i ≠ j ∧ ℓ ∈ w i ∧ ℓ ∈ w j

/-- Pairwise overlap set excluding index `t`: `u_t(w) = ⋃_{i ≠ j, i ≠ t, j ≠ t} (w i ∩ w j)`. -/
private def overlapSetExcept {k : ℕ} (t : Fin k) (w : Fin k → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun ℓ => ∃ i j : Fin k, i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ ℓ ∈ w i ∧ ℓ ∈ w j

private theorem union_overlapSet_eq {k : ℕ} (t : Fin k) (w : Fin k → Finset (Fin n)) :
    w t ∪ overlapSet w = w t ∪ overlapSetExcept t w := by
  ext ℓ
  simp only [Finset.mem_union, overlapSet, overlapSetExcept, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (ht | ⟨i, j, hij, hi, hj⟩)
    · exact Or.inl ht
    · by_cases hit : i = t
      · exact Or.inl (hit ▸ hi)
      · by_cases hjt : j = t
        · exact Or.inl (hjt ▸ hj)
        · exact Or.inr ⟨i, j, hij, hit, hjt, hi, hj⟩
  · rintro (ht | ⟨i, j, hij, _, _, hi, hj⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨i, j, hij, hi, hj⟩

/-- Helper: cardinality of strictly ordered pairs `{(i, j) : Fin k × Fin k | i < j}` is
`k * (k - 1) / 2` (exact `2 * card = k * (k - 1)`). -/
private theorem card_lt_pairs_mul_two (k : ℕ) :
    2 * ((Finset.univ : Finset (Fin k × Fin k)).filter fun ij => ij.1 < ij.2).card =
      k * (k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
      let S := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun ij => ij.1 < ij.2
      let A := S.filter fun ij => ij.2.val < m
      let B := S.filter fun ij => ij.2.val = m
      have hAB : S = A ∪ B := by
        ext ij
        simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt := ij.2.isLt
        constructor
        · intro h; rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hA : A.card = ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij => ij.1 < ij.2).card := by
        refine Finset.card_bij (fun ij hij =>
            (⟨ij.1.val, Nat.lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2
              (Finset.mem_filter.mp hij).2⟩,
             ⟨ij.2.val, (Finset.mem_filter.mp hij).2⟩)) ?_ ?_ ?_
        · intro ij hij
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2⟩
        · intro a _ b _ heq
          have h1 : a.1.val = b.1.val := congrArg (fun p => p.1.val) heq
          have h2 : a.2.val = b.2.val := congrArg (fun p => p.2.val) heq
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · intro ij hij
          have hlt := (Finset.mem_filter.mp hij).2
          refine ⟨(⟨ij.1.val, Nat.lt_succ_of_lt ij.1.isLt⟩, ⟨ij.2.val, Nat.lt_succ_of_lt ij.2.isLt⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ij.2.isLt⟩, rfl⟩
      have hB : B.card = m := by
        refine (Finset.card_bij (fun ij hij =>
            (⟨ij.1.val, Nat.lt_of_lt_of_eq
              (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2
              (Finset.mem_filter.mp hij).2⟩ : Fin m)) ?_ ?_ ?_).trans
          (by rw [Finset.card_univ, Fintype.card_fin])
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb heq
          have h1 : a.1.val = b.1.val := by simpa using congrArg Fin.val heq
          have h2a := (Finset.mem_filter.mp ha).2
          have h2b := (Finset.mem_filter.mp hb).2
          exact Prod.ext (Fin.ext h1) (Fin.ext (h2a.trans h2b.symm))
        · intro i _
          refine ⟨(⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨m, Nat.lt_succ_self m⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩, rfl⟩
      have hScard : S.card = A.card + B.card := by rw [hAB, Finset.card_union_of_disjoint hdisj]
      change 2 * S.card = (m + 1) * (m + 1 - 1)
      rw [hScard, hA, hB, Nat.mul_add, ih]
      cases m with
      | zero => rfl
      | succ t => simp [Nat.mul_succ, Nat.succ_mul]; omega

/-- Single-pair marginal bound: for distinct `i ≠ j : Fin k`,
`Pr_{w ∼ D^k}[ℓ ∈ w i ∧ ℓ ∈ w j] ≤ p²`. -/
private theorem pair_overlap_prob_le {k : ℕ} {D : Finset (Fin n) → ℝ} {p : ℝ}
    (hnn : ∀ v, 0 ≤ D v) (hsum1 : ∑ v : Finset (Fin n), D v = 1)
    (hsmooth : ∀ ℓ : Fin n, ∑ v ∈ Finset.univ.filter (fun v => ℓ ∈ v), D v ≤ p)
    (ℓ : Fin n) {i j : Fin k} (hne : i ≠ j) :
    ∑ w ∈ (Finset.univ : Finset (Fin k → Finset (Fin n))).filter (fun w => ℓ ∈ w i ∧ ℓ ∈ w j),
      (∏ r : Fin k, D (w r)) ≤ p ^ 2 := by
  classical
  let g : Fin k → Finset (Fin n) → ℝ := fun r v =>
    if r = i ∨ r = j then (if ℓ ∈ v then D v else 0) else D v
  have hprod_eq : ∀ w : Fin k → Finset (Fin n),
      (if ℓ ∈ w i ∧ ℓ ∈ w j then ∏ r : Fin k, D (w r) else 0) = ∏ r : Fin k, g r (w r) := by
    intro w
    by_cases hcond : ℓ ∈ w i ∧ ℓ ∈ w j
    · rw [ite_eq_left hcond]
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [g]
      by_cases hr : r = i ∨ r = j
      · rw [ite_eq_left hr, ite_eq_left (by rcases hr with rfl | rfl <;> [exact hcond.1; exact hcond.2])]
      · rw [ite_eq_right hr]
    · rw [ite_eq_right hcond]
      symm
      by_cases hi' : ℓ ∈ w i
      · have hj' : ℓ ∉ w j := fun h => hcond ⟨hi', h⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        dsimp only [g]
        rw [ite_eq_left (Or.inr rfl), ite_eq_right hj']
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only [g]
        rw [ite_eq_left (Or.inl rfl), ite_eq_right hi']
  rw [Finset.sum_filter]
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum g]
  have hfac : ∀ r : Fin k, ∑ v : Finset (Fin n), g r v =
      if r = i ∨ r = j then ∑ v ∈ Finset.univ.filter (fun v => ℓ ∈ v), D v else 1 := by
    intro r
    dsimp only [g]
    by_cases hr : r = i ∨ r = j
    · simp_rw [ite_eq_left hr]
      rw [Finset.sum_filter]
    · simp_rw [ite_eq_right hr]
      exact hsum1
  simp_rw [hfac]
  have hset : (Finset.univ : Finset (Fin k)).filter (fun r => r = i ∨ r = j) = {i, j} := by
    ext r; simp
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hset, Finset.prod_pair hne]
  have hp_nn : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v => ℓ ∈ v), D v :=
    Finset.sum_nonneg fun v _ => hnn v
  have hle := hsmooth ℓ
  nlinarith

/-- Marginal probability of coordinate `ℓ` under `k` independent draws from `D`, bounded by
`C(k, 2) * p^2` for any `p`-smooth probability distribution `D`. -/
private theorem overlap_prob_le {k : ℕ} {D : Finset (Fin n) → ℝ} {p : ℝ}
    (hnn : ∀ v, 0 ≤ D v) (hsum1 : ∑ v : Finset (Fin n), D v = 1)
    (hsmooth : ∀ ℓ : Fin n, ∑ v ∈ Finset.univ.filter (fun v => ℓ ∈ v), D v ≤ p)
    (ℓ : Fin n) :
    ∑ w ∈ (Finset.univ : Finset (Fin k → Finset (Fin n))).filter (fun w => ℓ ∈ overlapSet w),
      (∏ r : Fin k, D (w r)) ≤ ((k * (k - 1) : ℕ) / 2 : ℝ) * p ^ 2 := by
  classical
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun ij => ij.1 < ij.2
  have hpairs_card : (pairs.card : ℝ) = ((k * (k - 1) : ℕ) / 2 : ℝ) := by
    have h2 : (2 : ℝ) * (pairs.card : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast card_lt_pairs_mul_two k
    linarith
  have hprod_nn : ∀ w : Fin k → Finset (Fin n), 0 ≤ ∏ r : Fin k, D (w r) :=
    fun w => Finset.prod_nonneg fun r _ => hnn (w r)
  have hpoint : ∀ w : Fin k → Finset (Fin n),
      (if ℓ ∈ overlapSet w then ∏ r : Fin k, D (w r) else 0) ≤
        ∑ ij ∈ pairs, if ℓ ∈ w ij.1 ∧ ℓ ∈ w ij.2 then ∏ r : Fin k, D (w r) else 0 := by
    intro w
    by_cases hℓ : ℓ ∈ overlapSet w
    · rw [ite_eq_left hℓ]
      simp only [overlapSet, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      obtain ⟨i, j, hij, hi, hj⟩ := hℓ
      have hterm_nn : ∀ ij ∈ pairs,
          (0 : ℝ) ≤ if ℓ ∈ w ij.1 ∧ ℓ ∈ w ij.2 then ∏ r : Fin k, D (w r) else 0 := by
        intro ij _; split_ifs; exact hprod_nn w; rfl
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.single_le_sum hterm_nn hmem
        rwa [ite_eq_left ⟨hi, hj⟩] at hle
      · have hmem : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have hle := Finset.single_le_sum hterm_nn hmem
        rwa [ite_eq_left ⟨hj, hi⟩] at hle
    · rw [ite_eq_right hℓ]
      exact Finset.sum_nonneg fun ij _ => by split_ifs; exact hprod_nn w; rfl
  rw [Finset.sum_filter]
  calc ∑ w : Fin k → Finset (Fin n), (if ℓ ∈ overlapSet w then ∏ r : Fin k, D (w r) else 0)
      ≤ ∑ w : Fin k → Finset (Fin n),
          ∑ ij ∈ pairs, if ℓ ∈ w ij.1 ∧ ℓ ∈ w ij.2 then ∏ r : Fin k, D (w r) else 0 :=
        Finset.sum_le_sum fun w _ => hpoint w
    _ = ∑ ij ∈ pairs,
          ∑ w ∈ (Finset.univ : Finset (Fin k → Finset (Fin n))).filter
            (fun w => ℓ ∈ w ij.1 ∧ ℓ ∈ w ij.2), ∏ r : Fin k, D (w r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ij _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _ij ∈ pairs, p ^ 2 :=
        Finset.sum_le_sum fun ⟨i, j⟩ hij =>
          pair_overlap_prob_le hnn hsum1 hsmooth ℓ (ne_of_lt (Finset.mem_filter.mp hij).2)
    _ = (pairs.card : ℝ) * p ^ 2 := by simp
    _ = ((k * (k - 1) : ℕ) / 2 : ℝ) * p ^ 2 := by rw [hpairs_card]

/-- **KLMY '21 Lemma 3.2 (`lemma_3_2_fmbs_le_six_mbs_sq`):**
For every real-valued function `f : {0, 1}^n → ℝ`, `FMBS(f) ≤ 6 · MBS(f)²` (and hence
`FMBS(f) ≤ 9 · MBS(f)²`). -/
theorem lemma_3_2_fmbs_le_six_mbs_sq (f : Assignment n → ℝ) :
    fmbs f ≤ 6 * (mbs f : ℝ) ^ 2 := by
  classical
  by_cases hle6 : fmbs f ≤ 6
  · by_cases h0 : fmbs f = 0
    · rw [h0]; positivity
    · obtain ⟨z, hz⟩ := exists_fmbs_attained f
      have hneW : (sensBlocks f z).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        apply h0
        rw [hz, fmbsAt, hempty, fmbsSetSystem_empty]
      have hmbs_pos : 1 ≤ mbs f := by
        have hm1 : 1 ≤ mbsAt f z := by
          by_contra hlt
          have h0m : mbsAt f z = 0 := by omega
          exact (Finset.nonempty_iff_ne_empty.mp hneW) ((mbsAt_eq_zero_iff f z).mp h0m)
        exact hm1.trans (mbsAt_le_mbs f z)
      have hmR : (1 : ℝ) ≤ (mbs f : ℝ) := by exact_mod_cast hmbs_pos
      nlinarith
  push Not at hle6
  set V := fmbs f
  have hVpos : 0 < V := by linarith
  obtain ⟨z, hz⟩ := exists_fmbs_attained f
  have hneW : (sensBlocks f z).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have : V = 0 := by
      change fmbs f = 0
      rw [hz, fmbsAt, hempty, fmbsSetSystem_empty]
    linarith
  obtain ⟨D, hDnn, hDsupp, hDsumW, hDsmoothW⟩ := (fmbsAt_smooth_dist_iff hneW).1
  rw [← hz] at hDsmoothW
  set p : ℝ := V⁻¹
  have hp_pos : 0 < p := inv_pos.mpr hVpos
  have hDsumAll : ∑ v : Finset (Fin n), D v = 1 := by
    rw [← hDsumW]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hDsupp v hv
  have hDsmoothAll : ∀ ℓ : Fin n, ∑ v ∈ Finset.univ.filter (fun v => ℓ ∈ v), D v ≤ p := by
    intro ℓ
    have heq : ∑ v ∈ Finset.univ.filter (fun v => ℓ ∈ v), D v =
        ∑ v ∈ (sensBlocks f z).filter (fun v => ℓ ∈ v), D v := by
      symm
      exact Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun v hv hvnot =>
        hDsupp v fun hvW => hvnot (Finset.mem_filter.mpr ⟨hvW, (Finset.mem_filter.mp hv).2⟩)
    rw [heq]; exact hDsmoothW ℓ
  -- Pick the largest integer `k` with `2 * k * (k - 1) ≤ V`.
  have hexK : ∃ k : ℕ, V < (2 * (k + 1) * k : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt V
    refine ⟨N + 1, lt_of_lt_of_le hN ?_⟩
    have h1 : N ≤ 2 * (N + 1 + 1) * (N + 1) := by nlinarith
    exact_mod_cast h1
  let k := Nat.find hexK
  have hk_gt : V < (2 * (k + 1) * k : ℝ) := Nat.find_spec hexK
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k ≤ 1 := by omega
    have h4 : (2 * (k + 1) * k : ℝ) ≤ 4 := by
      have : 2 * (k + 1) * k ≤ 4 := by
        interval_cases k <;> norm_num
      exact_mod_cast this
    linarith
  have hk_le : (2 * k * (k - 1) : ℝ) ≤ V := by
    have hprev := Nat.find_min hexK (show k - 1 < k by omega)
    push Not at hprev
    have heq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1 : ℕ) + 1 = k := by omega
      exact_mod_cast this
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using (Nat.cast_sub (show 1 ≤ k by omega) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ))
    rw [heq, hsub] at hprev
    exact hprev
  set q : ℝ := ((k * (k - 1) : ℕ) / 2 : ℝ) * p ^ 2
  have hq_nn : 0 ≤ q := by positivity
  have hqV : q * V ≤ 1 / 4 := by
    dsimp only [q, p]
    have h1 : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by push_cast; rfl
    have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using (Nat.cast_sub (show 1 ≤ k by omega) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ))
    have hbound : 2 * ((k * (k - 1) : ℕ) : ℝ) ≤ V := by
      rw [h1, h2]; linarith
    have hcalc : ((k * (k - 1) : ℕ) / 2 : ℝ) * V⁻¹ ^ 2 * V =
        ((k * (k - 1) : ℕ) : ℝ) / (2 * V) := by
      field_simp [hVpos.ne']
    rw [hcalc, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * V)]
    linarith
  -- Product distribution `μ` on `Fin k → Finset (Fin n)`.
  let μ : (Fin k → Finset (Fin n)) → ℝ := fun w => ∏ r : Fin k, D (w r)
  have hμ_nn : ∀ w, 0 ≤ μ w := fun w => Finset.prod_nonneg fun r _ => hDnn (w r)
  have hμ_sum : ∑ w : Fin k → Finset (Fin n), μ w = 1 := by
    dsimp only [μ]
    rw [← Fintype.prod_sum (fun (_ : Fin k) v => D v)]
    simp [hDsumAll]
  -- Bad event `E0`: `f(z) ≠ f(z ∨ u(w))`.
  let E0 : (Fin k → Finset (Fin n)) → Prop := fun w =>
    f (assignOr z (setToAssign (overlapSet w))) ≠ f z
  have hPrE0 : ∑ w ∈ Finset.univ.filter E0, μ w ≤ 1 / 4 := by
    let Du : Finset (Fin n) → ℝ := pushWeight μ overlapSet
    have hDu_nn : ∀ S, 0 ≤ Du S := fun S => Finset.sum_nonneg fun w _ => hμ_nn w
    have hDu_disj : ∀ S, Du S ≠ 0 → Disjoint S (assignToSet z) := by
      intro S hSne
      have hexW : ∃ w ∈ Finset.univ.filter (fun w => overlapSet w = S), μ w ≠ 0 := by
        by_contra hall; push Not at hall; exact hSne (Finset.sum_eq_zero hall)
      obtain ⟨w, hw, hμne⟩ := hexW
      have hEq : overlapSet w = S := (Finset.mem_filter.mp hw).2
      rw [← hEq, Finset.disjoint_left]
      intro ℓ hℓ hℓz
      simp only [overlapSet, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      obtain ⟨i, _, _, hi, _⟩ := hℓ
      have hDi : D (w i) ≠ 0 := fun h0' =>
        hμne (Finset.prod_eq_zero (Finset.mem_univ i) h0')
      have hwW : w i ∈ sensBlocks f z := by
        by_contra hnot; exact hDi (hDsupp (w i) hnot)
      exact Finset.disjoint_left.mp ((mem_sensBlocks f z (w i)).mp hwW).1 hi hℓz
    have hDu_smooth : ∀ ℓ : Fin n, ∑ S ∈ Finset.univ.filter (fun S => ℓ ∈ S), Du S ≤ q := by
      intro ℓ
      rw [sum_pushWeight_filter]
      exact overlap_prob_le hDnn hDsumAll hDsmoothAll ℓ
    have hcl := claim_3_5_smooth_noise_bound f z hq_nn Du hDu_nn hDu_disj hDu_smooth
    have hE0_le : ∑ w ∈ Finset.univ.filter E0, μ w ≤ ∑ S ∈ sensBlocks f z, Du S := by
      have hS_eq : ∑ S ∈ sensBlocks f z, Du S =
          ∑ S ∈ Finset.univ.filter (fun S => S ∈ sensBlocks f z), Du S := by
        congr 1; ext S; simp
      rw [hS_eq, sum_pushWeight_filter]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hμ0 : μ w = 0
      · simp [hμ0]
      · by_cases hE : E0 w
        · have hd : Disjoint (overlapSet w) (assignToSet z) := by
            rw [Finset.disjoint_left]
            intro ℓ hℓ hℓz
            simp only [overlapSet, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
            obtain ⟨i, _, _, hi, _⟩ := hℓ
            have hDi : D (w i) ≠ 0 := fun h0' =>
              hμ0 (Finset.prod_eq_zero (Finset.mem_univ i) h0')
            have hwW : w i ∈ sensBlocks f z := by
              by_contra hnot; exact hDi (hDsupp (w i) hnot)
            exact Finset.disjoint_left.mp ((mem_sensBlocks f z (w i)).mp hwW).1 hi hℓz
          have hmem : overlapSet w ∈ sensBlocks f z := (mem_sensBlocks f z _).mpr ⟨hd, hE⟩
          rw [ite_eq_left hE, ite_eq_left hmem]
        · rw [ite_eq_right hE]
          split_ifs
          · exact hμ_nn w
          · rfl
    calc ∑ w ∈ Finset.univ.filter E0, μ w
        ≤ ∑ S ∈ sensBlocks f z, Du S := hE0_le
      _ ≤ q * fmbsAt f z := hcl
      _ = q * V := by rw [← hz]
      _ ≤ 1 / 4 := hqV
  -- Bad events `Et`: `f(z ∨ w t) ≠ f(z ∨ w t ∨ u(w))`.
  let Et : Fin k → (Fin k → Finset (Fin n)) → Prop := fun t w =>
    f (assignOr (assignOr z (setToAssign (w t))) (setToAssign (overlapSet w))) ≠
      f (assignOr z (setToAssign (w t)))
  have hPrEt : ∀ t : Fin k, ∑ w ∈ Finset.univ.filter (Et t), μ w ≤ 1 / 4 := by
    intro t
    -- Split `Fin k → Finset (Fin n)` into coordinate `t` and the rest `r ≠ t`.
    let Rest := {r : Fin k // r ≠ t} → Finset (Fin n)
    let combine : Finset (Fin n) → Rest → (Fin k → Finset (Fin n)) :=
      fun vt wr r => if hr : r = t then vt else wr ⟨r, hr⟩
    let μR : Rest → ℝ := fun wr => ∏ r : {r : Fin k // r ≠ t}, D (wr r)
    have hμR_nn : ∀ wr, 0 ≤ μR wr := fun wr => Finset.prod_nonneg fun r _ => hDnn (wr r)
    have hμR_sum : ∑ wr : Rest, μR wr = 1 := by
      dsimp only [μR]
      rw [← Fintype.prod_sum (fun (_ : {r : Fin k // r ≠ t}) v => D v)]
      simp [hDsumAll]
    have hsplit_sum : ∀ g : (Fin k → Finset (Fin n)) → ℝ,
        ∑ w : Fin k → Finset (Fin n), μ w * g w =
        ∑ vt : Finset (Fin n), D vt * ∑ wr : Rest, μR wr * g (combine vt wr) := by
      intro g
      let eSplit : (Finset (Fin n) × Rest) ≃ (Fin k → Finset (Fin n)) :=
        { toFun := fun p => combine p.1 p.2
          invFun := fun w => (w t, fun r => w r.1)
          left_inv := fun ⟨vt, wr⟩ => Prod.ext (by simp [combine]) (funext fun ⟨r, hr⟩ => by simp [combine, hr])
          right_inv := fun w => funext fun r => by
            dsimp only [combine]
            split_ifs with hr
            · subst hr; rfl
            · rfl }
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun vt _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun wr _ => ?_
      have hμ_fac : μ (combine vt wr) = D vt * μR wr := by
        dsimp only [μ, μR]
        rw [← Finset.mul_prod_erase Finset.univ (fun r => D (combine vt wr r)) (Finset.mem_univ t)]
        have hvt : D (combine vt wr t) = D vt := by simp [combine]
        rw [hvt]
        congr 1
        refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ h; exact congrArg Subtype.val h
        · rintro ⟨r, hr⟩ _; exact ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩, rfl⟩
        · intro r hr; simp [combine, (Finset.mem_erase.mp hr).1]
      change μ (combine vt wr) * g (combine vt wr) = D vt * (μR wr * g (combine vt wr))
      rw [hμ_fac]; ring
    -- Overlap set computed purely from `wr : Rest`.
    let uR : Rest → Finset (Fin n) := fun wr =>
      Finset.univ.filter fun ℓ => ∃ i j : {r : Fin k // r ≠ t}, i ≠ j ∧ ℓ ∈ wr i ∧ ℓ ∈ wr j
    have huR_eq : ∀ vt wr, overlapSetExcept t (combine vt wr) = uR wr := by
      intro vt wr
      ext ℓ
      simp only [overlapSetExcept, uR, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, j, hij, hit, hjt, hi, hj⟩
        refine ⟨⟨i, hit⟩, ⟨j, hjt⟩, fun h => hij (congrArg Subtype.val h), ?_, ?_⟩
        · simpa [combine, hit] using hi
        · simpa [combine, hjt] using hj
      · rintro ⟨⟨i, hit⟩, ⟨j, hjt⟩, hij, hi, hj⟩
        refine ⟨i, j, fun h => hij (Subtype.ext h), hit, hjt, ?_, ?_⟩
        · simpa [combine, hit] using hi
        · simpa [combine, hjt] using hj
    -- Conditional bound for each fixed `vt ∈ W(f, z)`.
    have hcond : ∀ vt ∈ sensBlocks f z,
        ∑ wr : Rest, μR wr * (if Et t (combine vt wr) then (1 : ℝ) else 0) ≤ 1 / 4 := by
      intro vt hvtW
      let zt := assignOr z (setToAssign vt)
      let φ : Rest → Finset (Fin n) := fun wr => uR wr \ vt
      let Dφ : Finset (Fin n) → ℝ := pushWeight μR φ
      have hDφ_nn : ∀ S, 0 ≤ Dφ S := fun S => Finset.sum_nonneg fun wr _ => hμR_nn wr
      have hDφ_disj : ∀ S, Dφ S ≠ 0 → Disjoint S (assignToSet zt) := by
        intro S hSne
        have hexR : ∃ wr ∈ Finset.univ.filter (fun wr => φ wr = S), μR wr ≠ 0 := by
          by_contra hall; push Not at hall; exact hSne (Finset.sum_eq_zero hall)
        obtain ⟨wr, hwr, hμne⟩ := hexR
        rw [← (Finset.mem_filter.mp hwr).2, Finset.disjoint_left]
        intro ℓ hℓ hℓzt
        obtain ⟨hℓu, hℓvt⟩ := Finset.mem_sdiff.mp hℓ
        simp only [zt, assignToSet_or, assignToSet_setToAssign, Finset.mem_union] at hℓzt
        rcases hℓzt with hℓz | hℓvt'
        · simp only [uR, Finset.mem_filter, Finset.mem_univ, true_and] at hℓu
          obtain ⟨i, _, _, hi, _⟩ := hℓu
          have hDi : D (wr i) ≠ 0 := fun h0' =>
            hμne (Finset.prod_eq_zero (Finset.mem_univ i) h0')
          have hwW : wr i ∈ sensBlocks f z := by
            by_contra hnot; exact hDi (hDsupp (wr i) hnot)
          exact Finset.disjoint_left.mp ((mem_sensBlocks f z (wr i)).mp hwW).1 hi hℓz
        · exact hℓvt hℓvt'
      have hDφ_smooth : ∀ ℓ : Fin n, ∑ S ∈ Finset.univ.filter (fun S => ℓ ∈ S), Dφ S ≤ q := by
        intro ℓ
        rw [sum_pushWeight_filter]
        -- Lift `μR` back to `μ` via `D` summing to `1` on coordinate `t`.
        have hlift : ∑ wr ∈ Finset.univ.filter (fun wr => ℓ ∈ φ wr), μR wr ≤
            ∑ w ∈ Finset.univ.filter (fun w => ℓ ∈ overlapSet w), μ w := by
          have h1 : ∑ wr ∈ Finset.univ.filter (fun wr => ℓ ∈ φ wr), μR wr =
              ∑ vt' : Finset (Fin n), D vt' *
                ∑ wr : Rest, μR wr * (if ℓ ∈ φ wr then (1 : ℝ) else 0) := by
            rw [← Finset.sum_mul, hDsumAll, one_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun wr _ => by split_ifs <;> ring
          rw [h1]
          have h2 : ∑ w ∈ Finset.univ.filter (fun w => ℓ ∈ overlapSet w), μ w =
              ∑ vt' : Finset (Fin n), D vt' *
                ∑ wr : Rest, μR wr * (if ℓ ∈ overlapSet (combine vt' wr) then (1 : ℝ) else 0) := by
            rw [← hsplit_sum (fun w => if ℓ ∈ overlapSet w then (1 : ℝ) else 0), Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
          rw [h2]
          refine Finset.sum_le_sum fun vt' _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun wr _ => mul_le_mul_of_nonneg_left ?_ (hμR_nn wr)) (hDnn vt')
          by_cases hφ : ℓ ∈ φ wr
          · have hℓu : ℓ ∈ overlapSet (combine vt' wr) := by
              have h1' : ℓ ∈ uR wr := (Finset.mem_sdiff.mp hφ).1
              rw [← huR_eq vt' wr] at h1'
              simp only [overlapSetExcept, overlapSet, Finset.mem_filter, Finset.mem_univ,
                true_and] at h1' ⊢
              obtain ⟨i, j, hij, _, _, hi, hj⟩ := h1'
              exact ⟨i, j, hij, hi, hj⟩
            simp [hφ, hℓu]
          · simp only [hφ, ↓reduceIte]; split_ifs <;> norm_num
        exact hlift.trans (overlap_prob_le hDnn hDsumAll hDsmoothAll ℓ)
      have hcl := claim_3_5_smooth_noise_bound f zt hq_nn Dφ hDφ_nn hDφ_disj hDφ_smooth
      have heq_set : ∀ wr : Rest,
          assignOr zt (setToAssign (φ wr)) =
            assignOr (assignOr z (setToAssign vt)) (setToAssign (overlapSet (combine vt wr))) := by
        intro wr
        have h1 : vt ∪ φ wr = vt ∪ uR wr := Finset.union_sdiff_self_eq_union
        have h2 : vt ∪ uR wr = vt ∪ overlapSet (combine vt wr) := by
          have hvt_eq : combine vt wr t = vt := by simp [combine]
          have hu_eq := union_overlapSet_eq t (combine vt wr)
          rw [hvt_eq, huR_eq vt wr] at hu_eq
          exact hu_eq.symm
        funext ℓ
        have hmem : ℓ ∈ vt ∪ φ wr ↔ ℓ ∈ vt ∪ overlapSet (combine vt wr) := by rw [h1, h2]
        simp only [Finset.mem_union] at hmem
        simp only [zt, assignOr, setToAssign]
        by_cases hℓz : z ℓ = true
        · simp [hℓz]
        · have hzf : z ℓ = false := Bool.eq_false_iff.mpr hℓz
          simp only [hzf, Bool.false_or]
          by_cases hℓvt : ℓ ∈ vt <;> by_cases hℓφ : ℓ ∈ φ wr <;>
            by_cases hℓo : ℓ ∈ overlapSet (combine vt wr) <;> simp_all
      have hle_sum : ∑ wr : Rest, μR wr * (if Et t (combine vt wr) then (1 : ℝ) else 0) ≤
          ∑ S ∈ sensBlocks f zt, Dφ S := by
        have hS_eq : ∑ S ∈ sensBlocks f zt, Dφ S =
            ∑ S ∈ Finset.univ.filter (fun S => S ∈ sensBlocks f zt), Dφ S := by
          congr 1; ext S; simp
        rw [hS_eq, sum_pushWeight_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun wr _ => ?_
        by_cases hμ0 : μR wr = 0
        · simp [hμ0]
        · by_cases hE : Et t (combine vt wr)
          · have hd : Disjoint (φ wr) (assignToSet zt) := by
              rw [Finset.disjoint_left]
              intro ℓ hℓ hℓzt
              obtain ⟨hℓu, hℓvt⟩ := Finset.mem_sdiff.mp hℓ
              simp only [zt, assignToSet_or, assignToSet_setToAssign, Finset.mem_union] at hℓzt
              rcases hℓzt with hℓz | hℓvt'
              · simp only [uR, Finset.mem_filter, Finset.mem_univ, true_and] at hℓu
                obtain ⟨i, _, _, hi, _⟩ := hℓu
                have hDi : D (wr i) ≠ 0 := fun h0' =>
                  hμ0 (Finset.prod_eq_zero (Finset.mem_univ i) h0')
                have hwW : wr i ∈ sensBlocks f z := by
                  by_contra hnot; exact hDi (hDsupp (wr i) hnot)
                exact Finset.disjoint_left.mp ((mem_sensBlocks f z (wr i)).mp hwW).1 hi hℓz
              · exact hℓvt hℓvt'
            have hne' : f (assignOr zt (setToAssign (φ wr))) ≠ f zt := by
              rw [heq_set wr]
              simpa [Et, combine, zt] using hE
            have hmem : φ wr ∈ sensBlocks f zt := (mem_sensBlocks f zt _).mpr ⟨hd, hne'⟩
            simp [hE, hmem]
          · simp only [hE, ↓reduceIte, mul_zero]
            split_ifs
            · exact hμR_nn wr
            · rfl
      calc ∑ wr : Rest, μR wr * (if Et t (combine vt wr) then (1 : ℝ) else 0)
          ≤ ∑ S ∈ sensBlocks f zt, Dφ S := hle_sum
        _ ≤ q * fmbsAt f zt := hcl
        _ ≤ q * V := mul_le_mul_of_nonneg_left (fmbsAt_le_fmbs f zt) hq_nn
        _ ≤ 1 / 4 := hqV
    have hEt_split : ∑ w ∈ Finset.univ.filter (Et t), μ w =
        ∑ vt : Finset (Fin n), D vt *
          ∑ wr : Rest, μR wr * (if Et t (combine vt wr) then (1 : ℝ) else 0) := by
      rw [← hsplit_sum (fun w => if Et t w then (1 : ℝ) else 0), Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [hEt_split]
    calc ∑ vt : Finset (Fin n), D vt *
            ∑ wr : Rest, μR wr * (if Et t (combine vt wr) then (1 : ℝ) else 0)
        = ∑ vt ∈ sensBlocks f z, D vt *
            ∑ wr : Rest, μR wr * (if Et t (combine vt wr) then (1 : ℝ) else 0) := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun vt _ hnot => by simp [hDsupp vt hnot]
      _ ≤ ∑ vt ∈ sensBlocks f z, D vt * (1 / 4) :=
          Finset.sum_le_sum fun vt hvt => mul_le_mul_of_nonneg_left (hcond vt hvt) (hDnn vt)
      _ = (∑ vt ∈ sensBlocks f z, D vt) * (1 / 4) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 4 := by rw [hDsumW, one_mul]
  -- Averaging: find `w` in the support of `μ` with `¬ E0 w` and `|{t | ¬ Et t w}| ≥ (2/3) * k`.
  let goodCnt : (Fin k → Finset (Fin n)) → ℕ := fun w =>
    (Finset.univ.filter fun t : Fin k => ¬ Et t w).card
  have hex_good : ∃ w : Fin k → Finset (Fin n),
      μ w > 0 ∧ ¬ E0 w ∧ (2 * k : ℝ) ≤ 3 * (goodCnt w : ℝ) := by
    let P0 : ℝ := ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w), μ w
    have hP0_eq : P0 + ∑ w ∈ Finset.univ.filter E0, μ w = 1 := by
      dsimp only [P0]
      rw [← hμ_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : E0 w
      · rw [ite_eq_right (not_not.mpr h), ite_eq_left h, zero_add]
      · rw [ite_eq_left h, ite_eq_right h, add_zero]
    have hP0_ge : 3 / 4 ≤ P0 := by linarith
    have hE_good : (2 / 3 : ℝ) * (k : ℝ) * P0 ≤
        ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w), μ w * (goodCnt w : ℝ) := by
      have hswap : ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w), μ w * (goodCnt w : ℝ) =
          ∑ t : Fin k, ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w ∧ ¬ Et t w), μ w := by
        have hgc : ∀ w, μ w * (goodCnt w : ℝ) =
            ∑ t : Fin k, if ¬ Et t w then μ w else 0 := by
          intro w
          dsimp only [goodCnt]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
        simp_rw [hgc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h0' : E0 w <;> by_cases ht' : Et t w <;> simp [h0', ht']
      rw [hswap]
      have hterm : ∀ t : Fin k, (2 / 3 : ℝ) * P0 ≤
          ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w ∧ ¬ Et t w), μ w := by
        intro t
        have hdecomp : ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w ∧ ¬ Et t w), μ w +
            ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w ∧ Et t w), μ w = P0 := by
          dsimp only [P0]
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => by
            by_cases h0' : E0 w <;> by_cases ht' : Et t w <;> simp [h0', ht']
        have hsub : ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w ∧ Et t w), μ w ≤
            ∑ w ∈ Finset.univ.filter (Et t), μ w :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩)
            fun w _ _ => hμ_nn w
        have ht14 := hPrEt t
        linarith
      calc (2 / 3 : ℝ) * (k : ℝ) * P0
          = ∑ _t : Fin k, (2 / 3 : ℝ) * P0 := by simp; ring
        _ ≤ ∑ t : Fin k, ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w ∧ ¬ Et t w), μ w :=
            Finset.sum_le_sum fun t _ => hterm t
    by_contra hno
    push Not at hno
    have hlt : ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w), μ w * (goodCnt w : ℝ) <
        ∑ w ∈ Finset.univ.filter (fun w => ¬ E0 w), μ w * ((2 / 3 : ℝ) * (k : ℝ)) := by
      have hex_pos : ∃ w ∈ Finset.univ.filter (fun w => ¬ E0 w), 0 < μ w := by
        by_contra hall
        push Not at hall
        have hP0_0 : P0 ≤ 0 := Finset.sum_nonpos fun w hw => hall w hw
        linarith
      refine Finset.sum_lt_sum ?_ ?_
      · intro w hw
        have hn0 := (Finset.mem_filter.mp hw).2
        rcases eq_or_lt_of_le (hμ_nn w) with h0' | hpos
        · simp [← h0']
        · have hlt' := hno w hpos hn0
          exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
      · obtain ⟨w, hw, hpos⟩ := hex_pos
        have hn0 := (Finset.mem_filter.mp hw).2
        exact ⟨w, hw, mul_lt_mul_of_pos_left (by linarith [hno w hpos hn0]) hpos⟩
    rw [← Finset.sum_mul] at hlt
    change _ < P0 * ((2 / 3 : ℝ) * (k : ℝ)) at hlt
    linarith
  obtain ⟨w, hμpos, hnE0, hgood_ge⟩ := hex_good
  -- Construct pairwise disjoint blocks `w'_t = w t \ u(w)` at `z' = z ∨ u(w)`.
  let u := overlapSet w
  let z' := assignOr z (setToAssign u)
  let G : Finset (Fin k) := Finset.univ.filter fun t => ¬ Et t w
  have hwW : ∀ t : Fin k, w t ∈ sensBlocks f z := by
    intro t
    by_contra hnot
    have h0' : μ w = 0 := Finset.prod_eq_zero (Finset.mem_univ t) (hDsupp (w t) hnot)
    linarith
  have hG_mbs : G.card ≤ mbsAt f z' := by
    rw [le_mbsAt_iff]
    let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    let P : Finset (Finset (Fin n)) := G.image fun t => w t \ u
    have hmemP : ∀ t ∈ G, w t \ u ∈ sensBlocks f z' := by
      intro t ht
      have hnt : ¬ Et t w := (Finset.mem_filter.mp ht).2
      have hdisj_t : Disjoint (w t \ u) (assignToSet z') := by
        rw [Finset.disjoint_left]
        intro ℓ hℓ hℓz'
        obtain ⟨hℓwt, hℓnu⟩ := Finset.mem_sdiff.mp hℓ
        simp only [z', assignToSet_or, assignToSet_setToAssign, Finset.mem_union] at hℓz'
        rcases hℓz' with hℓz | hℓu
        · exact Finset.disjoint_left.mp ((mem_sensBlocks f z (w t)).mp (hwW t)).1 hℓwt hℓz
        · exact hℓnu hℓu
      have hf_eq1 : f z' = f z := by
        by_contra hne; exact hnE0 hne
      have hf_eq2 : f (assignOr z' (setToAssign (w t \ u))) = f (assignOr z (setToAssign (w t))) := by
        have hset : assignOr z' (setToAssign (w t \ u)) =
            assignOr (assignOr z (setToAssign (w t))) (setToAssign u) := by
          funext ℓ
          simp only [z', assignOr, setToAssign, Finset.mem_sdiff]
          by_cases hℓz : z ℓ = true <;> by_cases hℓu : ℓ ∈ u <;> by_cases hℓw : ℓ ∈ w t <;>
            simp [hℓz, hℓu, hℓw]
        rw [hset]
        by_contra hne; exact hnt hne
      refine (mem_sensBlocks f z' _).mpr ⟨hdisj_t, ?_⟩
      rw [hf_eq1, hf_eq2]
      exact ((mem_sensBlocks f z (w t)).mp (hwW t)).2
    have hdisj_pair : ∀ t₁ ∈ G, ∀ t₂ ∈ G, t₁ ≠ t₂ → Disjoint (w t₁ \ u) (w t₂ \ u) := by
      intro t₁ _ t₂ _ hne
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      obtain ⟨hℓ1, hℓnu⟩ := Finset.mem_sdiff.mp h1
      obtain ⟨hℓ2, _⟩ := Finset.mem_sdiff.mp h2
      exact hℓnu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₁, t₂, hne, hℓ1, hℓ2⟩)
    have hinj : Set.InjOn (fun t => w t \ u) G := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have hd := hdisj_pair t₁ ht₁ t₂ ht₂ hne
      change w t₁ \ u = w t₂ \ u at heq
      rw [heq, Finset.disjoint_iff_inter_eq_empty, Finset.inter_self] at hd
      exact empty_notMem_sensBlocks f z' (hd ▸ hmemP t₂ ht₂)
    refine ⟨P, ?_, ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨t, ht, rfl⟩
      exact hmemP t ht
    · intro S₁ hS₁ S₂ hS₂ hne
      rcases Finset.mem_image.mp hS₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨t₂, ht₂, rfl⟩
      exact hdisj_pair t₁ ht₁ t₂ ht₂ fun h => hne (h ▸ rfl)
    · rw [Finset.card_image_of_injOn hinj]
  have hm_ge : 2 * k ≤ 3 * mbs f := by
    have h1 : G.card ≤ mbs f := hG_mbs.trans (mbsAt_le_mbs f z')
    have h2 : (2 * k : ℝ) ≤ 3 * (G.card : ℝ) := hgood_ge
    have h2N : 2 * k ≤ 3 * G.card := by exact_mod_cast h2
    omega
  have hm_ge2 : 2 ≤ mbs f := by omega
  have hquadN : 2 * (k + 1) * k ≤ 6 * (mbs f) ^ 2 := by
    nlinarith
  have hquadR : (2 * (k + 1) * k : ℝ) ≤ 6 * (mbs f : ℝ) ^ 2 := by exact_mod_cast hquadN
  linarith

/-- Corollary of Lemma 3.2: `FMBS(f) ≤ 9 · MBS(f)²`. -/
theorem lemma_3_2_fmbs_le_nine_mbs_sq (f : Assignment n → ℝ) :
    fmbs f ≤ 9 * (mbs f : ℝ) ^ 2 :=
  (lemma_3_2_fmbs_le_six_mbs_sq f).trans (by nlinarith [sq_nonneg (mbs f : ℝ)])

end Lemma32

/-! ## Section 5: Claims 3.6–3.7 and Repaired Lemma 3.3 (Greedy Hitting Set) -/

section Lemma33

variable {n : ℕ}

/-- **KLMY '21 Claim 3.6 (`claim_3_6_heavy_hitting_coord`):**
If `M(f)` is nonempty, then `FHSC(f, 0^n) ≥ 1`, there is a distribution `D` on `Fin n` hitting
every `w ∈ M(f)` with probability at least `1 / FHSC(f, 0^n)`, and there exists a coordinate
`i : Fin n` belonging to at least a `1 / FHSC(f, 0^n)`-fraction of `M(f)`. -/
theorem claim_3_6_heavy_hitting_coord (f : Assignment n → ℝ)
    (hne : (nonconstMonos f).Nonempty) :
    1 ≤ fhscAt f (assignZero n) ∧
    (∃ D : Fin n → ℝ, IsHittingDistOn (nonconstMonos f) ((fhscAt f (assignZero n))⁻¹) D) ∧
    ∃ i : Fin n,
      ((nonconstMonos f).card : ℝ) ≤
        fhscAt f (assignZero n) * (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) := by
  have hWne : (sensBlocks f (assignZero n)).Nonempty := by
    obtain ⟨w, hwM⟩ := hne
    obtain ⟨w', _, hw'Min⟩ := exists_minimal_subset hwM
    have hM0 : nonconstMonos (restrictAtOne f (assignZero n)) = nonconstMonos f := by
      simp [restrictAtOne_zero]
    rw [← hM0] at hw'Min
    exact ⟨w', ((claim_2_1_minimal_W_iff_minimal_M f (assignZero n) w').mpr hw'Min).1⟩
  have hge1 : 1 ≤ fhscAt f (assignZero n) := by
    rw [← (claim_2_15_chain f (assignZero n)).2.1]
    exact one_le_fmbsSetSystem_of_nonempty (empty_notMem_sensBlocks f (assignZero n)) hWne
  have hpos : 0 < fhscAt f (assignZero n) := lt_of_lt_of_le zero_lt_one hge1
  obtain ⟨D, hDnn, hDsum, hDhitW⟩ := (fhscAt_hitting_dist_iff hWne).1
  have hDhitM : IsHittingDistOn (nonconstMonos f) ((fhscAt f (assignZero n))⁻¹) D := by
    refine ⟨hDnn, hDsum, fun w hwM => ?_⟩
    obtain ⟨w', hw'w, hw'Min⟩ := exists_minimal_subset hwM
    have hM0 : nonconstMonos (restrictAtOne f (assignZero n)) = nonconstMonos f := by
      simp [restrictAtOne_zero]
    rw [← hM0] at hw'Min
    have hw'W := ((claim_2_1_minimal_W_iff_minimal_M f (assignZero n) w').mpr hw'Min).1
    exact (hDhitW w' hw'W).trans (Finset.sum_le_sum_of_subset_of_nonneg hw'w fun i _ _ => hDnn i)
  refine ⟨hge1, ⟨D, hDhitM⟩, ?_⟩
  -- Averaging over `D`.
  have havg : ((nonconstMonos f).card : ℝ) * (fhscAt f (assignZero n))⁻¹ ≤
      ∑ i : Fin n, D i * (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) := by
    calc ((nonconstMonos f).card : ℝ) * (fhscAt f (assignZero n))⁻¹
        = ∑ _w ∈ nonconstMonos f, (fhscAt f (assignZero n))⁻¹ := by simp
      _ ≤ ∑ w ∈ nonconstMonos f, ∑ i ∈ w, D i := Finset.sum_le_sum fun w hw => hDhitM.2.2 w hw
      _ = ∑ w ∈ nonconstMonos f, ∑ i : Fin n, if i ∈ w then D i else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext i; simp
      _ = ∑ i : Fin n, D i * (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  by_contra hno
  push Not at hno
  have hlt : ∑ i : Fin n, D i * (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) <
      ∑ i : Fin n, D i * (((nonconstMonos f).card : ℝ) * (fhscAt f (assignZero n))⁻¹) := by
    have hexD : ∃ i : Fin n, 0 < D i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, D i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    refine Finset.sum_lt_sum ?_ ?_
    · intro i _
      have hi_lt : (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) <
          ((nonconstMonos f).card : ℝ) * (fhscAt f (assignZero n))⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]
        exact hno i
      exact mul_le_mul_of_nonneg_left hi_lt.le (hDnn i)
    · obtain ⟨i, hi_pos⟩ := hexD
      have hi_lt : (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) <
          ((nonconstMonos f).card : ℝ) * (fhscAt f (assignZero n))⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]
        exact hno i
      exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi_lt hi_pos⟩
  rw [← Finset.sum_mul, hDsum, one_mul] at hlt
  linarith

/-- **KLMY '21 Claim 3.7 (`claim_3_7_fhsc_restrictBit_le`):**
Restricting a single bit never increases `FHSC(f)` (nor `FMBS(f)`). -/
theorem claim_3_7_fhsc_restrictBit_le (f : Assignment n → ℝ) (i : Fin n) (b : Bool) :
    fhsc (restrictBit f i b) ≤ fhsc f := by
  unfold fhsc
  refine Finset.sup'_le _ _ fun z _ => ?_
  cases b
  · -- `b = false`: `z*` zeroes bit `i` in `z`, and `M(f'_z) ⊆ M(f_{z*})`.
    let zStar : Assignment n := fun j => if j = i then false else z j
    have heq : restrictAtOne (restrictBit f i false) z =
        restrictBit (restrictAtOne f zStar) i false := by
      funext w
      dsimp only [restrictAtOne, restrictBit]
      congr 1; funext j
      dsimp only [assignOr, zStar]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [fhscAt_eq_fhsc_nonconstMonos, heq, nonconstMonos_restrictBit_false]
    have hle : fhscSetSystem ((nonconstMonos (restrictAtOne f zStar)).filter fun S => i ∉ S) ≤
        fhscSetSystem (nonconstMonos (restrictAtOne f zStar)) :=
      fhscSetSystem_mono (empty_notMem_nonconstMonos _) (Finset.filter_subset _ _)
    rw [← fhscAt_eq_fhsc_nonconstMonos] at hle
    exact hle.trans (fhscAt_le_fhsc f zStar)
  · -- `b = true`: `z*` sets bit `i` to `true` in `z`, giving exact function equality.
    let zStar : Assignment n := fun j => if j = i then true else z j
    have heq : restrictAtOne (restrictBit f i true) z = restrictAtOne f zStar := by
      funext w
      dsimp only [restrictAtOne, restrictBit]
      congr 1; funext j
      dsimp only [assignOr, zStar]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [fhscAt_eq_fhsc_nonconstMonos, heq, ← fhscAt_eq_fhsc_nonconstMonos]
    exact fhscAt_le_fhsc f zStar

/-- `FMBS` is also non-increasing under `restrictBit`. -/
theorem fmbs_restrictBit_le (f : Assignment n → ℝ) (i : Fin n) (b : Bool) :
    fmbs (restrictBit f i b) ≤ fmbs f := by
  rw [(claim_2_15_global _).2.1, (claim_2_15_global _).2.1]
  exact claim_3_7_fhsc_restrictBit_le f i b

/-- `FHSC` is non-increasing under `restrictAtOne f z`. -/
theorem fhsc_restrictAtOne_le (f : Assignment n → ℝ) (z : Assignment n) :
    fhsc (restrictAtOne f z) ≤ fhsc f := by
  unfold fhsc
  refine Finset.sup'_le _ _ fun w _ => ?_
  have heq : restrictAtOne (restrictAtOne f z) w = restrictAtOne f (assignOr z w) := by
    funext u
    dsimp only [restrictAtOne]
    congr 1; funext j
    dsimp only [assignOr]
    cases z j <;> cases w j <;> cases u j <;> rfl
  rw [fhscAt_eq_fhsc_nonconstMonos, heq, ← fhscAt_eq_fhsc_nonconstMonos]
  exact fhscAt_le_fhsc f (assignOr z w)

/-- Helper: if `(1 - 1 / K)^t * |M(f)| < 1` with `FHSC(f) ≤ K` and `1 ≤ K`, then `M(f)` has a
hitting set of size at most `t`. -/
private theorem exists_hittingSet_of_decay {K : ℝ} (hK : 1 ≤ K) :
    ∀ (t : ℕ) (f : Assignment n → ℝ),
      fhsc f ≤ K →
      ((nonconstMonos f).card = 0 ∨ (1 - 1 / K) ^ t * ((nonconstMonos f).card : ℝ) < 1) →
      ∃ H : Finset (Fin n), IsHittingSet (nonconstMonos f) H ∧ H.card ≤ t
  | 0, f, _, hdec => by
      have h0 : (nonconstMonos f).card = 0 := by
        rcases hdec with h | hlt
        · exact h
        · rw [pow_zero, one_mul] at hlt
          have h0' : (nonconstMonos f).card < 1 := by exact_mod_cast hlt
          omega
      have hempty : nonconstMonos f = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨∅, fun w hw => ?_, le_rfl⟩
      rw [hempty] at hw; cases hw
  | t + 1, f, hfhsc, hdec => by
      by_cases hempty : nonconstMonos f = ∅
      · refine ⟨∅, fun w hw => ?_, Nat.zero_le _⟩
        rw [hempty] at hw; cases hw
      have hne : (nonconstMonos f).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨hge1, _, i, hi⟩ := claim_3_6_heavy_hitting_coord f hne
      let f' := restrictBit f i false
      have hfhsc' : fhsc f' ≤ K := (claim_3_7_fhsc_restrictBit_le f i false).trans hfhsc
      have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hcard_splitN :
          (nonconstMonos f').card + ((nonconstMonos f).filter fun w => i ∈ w).card =
            (nonconstMonos f).card := by
        rw [nonconstMonos_restrictBit_false]
        have hdisj : Disjoint ((nonconstMonos f).filter fun w => i ∉ w)
            ((nonconstMonos f).filter fun w => i ∈ w) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext w
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : i ∈ w <;> simp [h]
      have hcard_split :
          ((nonconstMonos f').card : ℝ) +
            (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) =
          ((nonconstMonos f).card : ℝ) := by exact_mod_cast hcard_splitN
      have hK_le : fhscAt f (assignZero n) ≤ K := (fhscAt_le_fhsc f (assignZero n)).trans hfhsc
      have hhit_ge : ((nonconstMonos f).card : ℝ) / K ≤
          (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) := by
        rw [div_le_iff₀ hKpos]
        have h1 : ((nonconstMonos f).card : ℝ) ≤
            K * (((nonconstMonos f).filter fun w => i ∈ w).card : ℝ) :=
          hi.trans (mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg _))
        linarith
      have hcard_drop : ((nonconstMonos f').card : ℝ) ≤
          (1 - 1 / K) * ((nonconstMonos f).card : ℝ) := by
        have h1 : (1 - 1 / K) * ((nonconstMonos f).card : ℝ) =
            ((nonconstMonos f).card : ℝ) - ((nonconstMonos f).card : ℝ) / K := by ring
        linarith
      have hdec' : (nonconstMonos f').card = 0 ∨
          (1 - 1 / K) ^ t * ((nonconstMonos f').card : ℝ) < 1 := by
        rcases hdec with h0 | hlt
        · exact absurd (Finset.card_eq_zero.mp h0) hempty
        · right
          have hnn : 0 ≤ (1 - 1 / K) ^ t := pow_nonneg (by
            have : 1 / K ≤ 1 := (div_le_one hKpos).mpr hK
            linarith) t
          calc (1 - 1 / K) ^ t * ((nonconstMonos f').card : ℝ)
              ≤ (1 - 1 / K) ^ t * ((1 - 1 / K) * ((nonconstMonos f).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hcard_drop hnn
            _ = (1 - 1 / K) ^ (t + 1) * ((nonconstMonos f).card : ℝ) := by
                rw [pow_succ]; ring
            _ < 1 := hlt
      obtain ⟨H', hH'hit, hH'card⟩ := exists_hittingSet_of_decay hK t f' hfhsc' hdec'
      refine ⟨insert i H', fun w hw => ?_, (Finset.card_insert_le i H').trans (by omega)⟩
      by_cases hiw : i ∈ w
      · exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_insert_self i H', hiw⟩⟩
      · have hw' : w ∈ nonconstMonos f' := by
          rw [nonconstMonos_restrictBit_false]
          exact Finset.mem_filter.mpr ⟨hw, hiw⟩
        obtain ⟨j, hj⟩ := hH'hit w hw'
        obtain ⟨hjH', hjw⟩ := Finset.mem_inter.mp hj
        exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hjH', hjw⟩⟩

/-- Key analytic decay lemma: for `K ≥ 1`, `r ≥ 1`, and `t = ⌊K * ln r⌋ + 1`,
`(1 - 1 / K)^t * r < 1`. -/
theorem decay_lt_one_of_floor_add_one {K : ℝ} (hK : 1 ≤ K) {r : ℕ} (hr : 1 ≤ r) :
    (1 - 1 / K) ^ (Nat.floor (K * Real.log r) + 1) * (r : ℝ) < 1 := by
  set t := Nat.floor (K * Real.log r) + 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  rcases eq_or_lt_of_le hK with rfl | hKgt1
  · simp [t]
  · have hbase_nn : 0 ≤ 1 - 1 / K := by
      have : 1 / K ≤ 1 := (div_le_one hKpos).mpr hK
      linarith
    have hstep : 1 - 1 / K ≤ Real.exp (-(1 / K)) := by
      have := Real.add_one_le_exp (-(1 / K))
      linarith
    have hpow : (1 - 1 / K) ^ t ≤ Real.exp (-(t : ℝ) / K) := by
      calc (1 - 1 / K) ^ t ≤ (Real.exp (-(1 / K))) ^ t :=
            pow_le_pow_left₀ hbase_nn hstep t
        _ = Real.exp ((t : ℝ) * -(1 / K)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(t : ℝ) / K) := by ring_nf
    have ht_gt : K * Real.log r < (t : ℝ) := by
      dsimp only [t]
      push_cast
      exact Nat.lt_floor_add_one (K * Real.log r)
    have hdiv_gt : Real.log r < (t : ℝ) / K := (lt_div_iff₀ hKpos).mpr (by linarith)
    have hexp_lt : Real.exp (-(t : ℝ) / K) < Real.exp (-Real.log r) := by
      refine Real.exp_lt_exp.mpr ?_
      have heq : -(t : ℝ) / K = -((t : ℝ) / K) := neg_div K (t : ℝ)
      linarith
    calc (1 - 1 / K) ^ t * (r : ℝ)
        ≤ Real.exp (-(t : ℝ) / K) * (r : ℝ) := mul_le_mul_of_nonneg_right hpow hrpos.le
      _ < Real.exp (-Real.log r) * (r : ℝ) := mul_lt_mul_of_pos_right hexp_lt hrpos
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hrpos, inv_mul_cancel₀ hrpos.ne']

/-- **KLMY '21 Lemma 3.3 (Repaired via direct `|M(f')|` tracking):**
For every `f : {0, 1}^n → ℝ`:
- if `|M(f)| = 0`, then `HSC(f) = 0`;
- if `|M(f)| ≥ 1`, then `HSC(f) ≤ ⌊FMBS(f) · ln |M(f)|⌋ + 1 ≤ ⌊FMBS(f) · ln(spar(f))⌋ + 1`. -/
theorem lemma_3_3_hsc_le_fmbs_mul_log (f : Assignment n → ℝ) :
    ((nonconstMonos f).card = 0 → hsc f = 0) ∧
    (1 ≤ (nonconstMonos f).card →
      hsc f ≤ Nat.floor (fmbs f * Real.log (nonconstMonos f).card) + 1) := by
  constructor
  · intro h0
    have hempty : nonconstMonos f = ∅ := Finset.card_eq_zero.mp h0
    have hconst := (nonconstMonos_empty_iff_const f).mp hempty
    refine Nat.eq_zero_of_le_zero ?_
    unfold hsc
    refine Finset.sup_le fun z _ => ?_
    rw [hscAt_le_iff]
    refine ⟨∅, fun w hw => ?_, by simp⟩
    exfalso
    have hne := ((mem_sensBlocks f z w).mp hw).2
    rw [hconst (assignOr z (setToAssign w)), hconst z] at hne
    exact hne rfl
  · intro hge1
    have hfhsc_eq : fmbs f = fhsc f := (claim_2_15_global f).2.1
    have hMne : (nonconstMonos f).Nonempty := Finset.card_pos.mp hge1
    have hKge1 : 1 ≤ fmbs f := by
      rw [hfhsc_eq]
      exact (claim_3_6_heavy_hitting_coord f hMne).1.trans (fhscAt_le_fhsc f (assignZero n))
    set t := Nat.floor (fmbs f * Real.log (nonconstMonos f).card) + 1
    unfold hsc
    refine Finset.sup_le fun z _ => ?_
    rw [hscAt_eq_hsc_nonconstMonos]
    rw [hscSetSystem_le_iff (empty_notMem_nonconstMonos _)]
    have hfhsc_z : fhsc (restrictAtOne f z) ≤ fmbs f := by
      rw [hfhsc_eq]; exact fhsc_restrictAtOne_le f z
    have hcard_z : (nonconstMonos (restrictAtOne f z)).card ≤ (nonconstMonos f).card :=
      nonconstMonos_card_restrictAtOne_le f z
    have hdec : (nonconstMonos (restrictAtOne f z)).card = 0 ∨
        (1 - 1 / fmbs f) ^ t * ((nonconstMonos (restrictAtOne f z)).card : ℝ) < 1 := by
      by_cases h0z : (nonconstMonos (restrictAtOne f z)).card = 0
      · exact Or.inl h0z
      · right
        have hbase_nn : 0 ≤ (1 - 1 / fmbs f) ^ t := pow_nonneg (by
          have hpos : 0 < fmbs f := lt_of_lt_of_le zero_lt_one hKge1
          have : 1 / fmbs f ≤ 1 := (div_le_one hpos).mpr hKge1
          linarith) t
        calc (1 - 1 / fmbs f) ^ t * ((nonconstMonos (restrictAtOne f z)).card : ℝ)
            ≤ (1 - 1 / fmbs f) ^ t * ((nonconstMonos f).card : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_z) hbase_nn
          _ < 1 := decay_lt_one_of_floor_add_one hKge1 hge1
    exact exists_hittingSet_of_decay hKge1 t (restrictAtOne f z) hfhsc_z hdec

/-- Corollary of Lemma 3.3 in terms of `spar(f)`: when `1 ≤ |M(f)|`,
`HSC(f) ≤ ⌊FMBS(f) · ln(spar(f))⌋ + 1`. -/
theorem lemma_3_3_hsc_le_fmbs_mul_log_spar (f : Assignment n → ℝ)
    (hge1 : 1 ≤ (nonconstMonos f).card) :
    hsc f ≤ Nat.floor (fmbs f * Real.log (spar f)) + 1 := by
  have h1 := (lemma_3_3_hsc_le_fmbs_mul_log f).2 hge1
  have hle_spar : (nonconstMonos f).card ≤ spar f := nonconstMonos_card_le_spar f
  have hlog_le : Real.log (nonconstMonos f).card ≤ Real.log (spar f) :=
    Real.log_le_log (by exact_mod_cast hge1) (by exact_mod_cast hle_spar)
  have hmul : fmbs f * Real.log (nonconstMonos f).card ≤ fmbs f * Real.log (spar f) :=
    mul_le_mul_of_nonneg_left hlog_le (fmbs_nonneg f)
  exact h1.trans (Nat.add_le_add_right (Nat.floor_mono hmul) 1)

/-- **Explicit Boundary Counterexample to Unrepaired Lemma 3.3 (`f(x_0) = x_0`):**
For `n = 1` and `f(x) = x_0`, we have `spar(f) = 1`, `|M(f)| = 1`, `FMBS(f) = 1`, and `HSC(f) = 1`,
whereas `FMBS(f) · ln(spar(f)) = 0 < 1 = HSC(f)`, proving the `+ 1` additive term is required. -/
theorem lemma_3_3_single_var_counterexample :
    let f : Assignment 1 → ℝ := fun x => bitVal ℝ (x 0)
    spar f = 1 ∧ (nonconstMonos f).card = 1 ∧ fmbs f = 1 ∧ hsc f = 1 ∧
      fmbs f * Real.log (spar f) < (hsc f : ℝ) := by
  intro f
  have hrep : ∀ x : Assignment 1, f x =
      ∑ S : Finset (Fin 1), (if S = {0} then (1 : ℝ) else 0) * mono ℝ S x := by
    intro x
    rw [Finset.sum_eq_single {0}]
    · simp [f, mono]
    · intro S _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoeff : mlCoeff f = fun S => if S = {0} then 1 else 0 := (mlCoeff_unique hrep).symm
  have hsupp : mlSupport f = {{0}} := by
    ext S; simp [mem_mlSupport, hcoeff]
  have hspar : spar f = 1 := by simp [spar, hsupp]
  have hM : nonconstMonos f = {{0}} := by
    ext S
    simp only [nonconstMonos, hsupp, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨by simp, rfl⟩
  have hMcard : (nonconstMonos f).card = 1 := by simp [hM]
  have hW0 : sensBlocks f (assignZero 1) = {{0}} := by
    ext w
    simp only [mem_sensBlocks, assignToSet_zero, Finset.disjoint_empty_right, true_and,
      assignOr_zero_left, Finset.mem_singleton]
    constructor
    · intro hne
      have hw0 : (0 : Fin 1) ∈ w := by
        by_contra hnot
        have h0' : setToAssign w 0 = false := by simp [setToAssign, hnot]
        simp [f, assignZero, h0'] at hne
      ext i; fin_cases i; simp [hw0]
    · rintro rfl
      simp [f, setToAssign, assignZero, bitVal]
  have hWsub : ∀ z : Assignment 1, sensBlocks f z ⊆ {{0}} := by
    intro z w hw
    have hwne := nonempty_of_mem_sensBlocks hw
    obtain ⟨i, hi⟩ := hwne
    have h0i : i = 0 := Subsingleton.elim i 0
    subst h0i
    rw [Finset.mem_singleton]
    ext j; fin_cases j; simp [hi]
  have hfmbs : fmbs f = 1 := by
    refine le_antisymm ?_ ?_
    · unfold fmbs
      refine Finset.sup'_le _ _ fun z _ => ?_
      rw [(claim_2_15_chain f z).2.1]
      refine (claim_2_15_chain f z).2.2.trans ?_
      have hhsc1 : hscAt f z ≤ 1 := by
        rw [hscAt_le_iff]
        refine ⟨{0}, fun w hw => ?_, by simp⟩
        have hw0 : w = {0} := Finset.mem_singleton.mp (hWsub z hw)
        simp [hw0]
      exact_mod_cast hhsc1
    · have h1 : 1 ≤ fmbsAt f (assignZero 1) :=
        one_le_fmbsSetSystem_of_nonempty (empty_notMem_sensBlocks f (assignZero 1))
          (by rw [hW0]; exact Finset.singleton_nonempty _)
      exact h1.trans (fmbsAt_le_fmbs f (assignZero 1))
  have hhsc : hsc f = 1 := by
    refine le_antisymm ?_ ?_
    · unfold hsc
      refine Finset.sup_le fun z _ => ?_
      rw [hscAt_le_iff]
      refine ⟨{0}, fun w hw => ?_, by simp⟩
      have hw0 : w = {0} := Finset.mem_singleton.mp (hWsub z hw)
      simp [hw0]
    · have h1 : (1 : ℝ) ≤ (hsc f : ℝ) := by
        calc (1 : ℝ) = fmbs f := hfmbs.symm
          _ = fhsc f := (claim_2_15_global f).2.1
          _ ≤ (hsc f : ℝ) := (claim_2_15_global f).2.2
      exact_mod_cast h1
  refine ⟨hspar, hMcard, hfmbs, hhsc, ?_⟩
  rw [hspar, hfmbs, hhsc]
  simp

end Lemma33

/-! ## Section 6: Informative Examples (Examples 2.16–2.19, `AND_n`, `OR_n`) -/

section Examples

/-- The `n`-bit Boolean conjunction `AND_n`. -/
def andFn (n : ℕ) : Assignment n → Bool := fun x => decide (∀ i : Fin n, x i = true)

/-- The `n`-bit Boolean disjunction `OR_n`. -/
def orFn (n : ℕ) : Assignment n → Bool := fun x => decide (∃ i : Fin n, x i = true)

/-- For `n ≥ 1`, `AND_n` has `MBS(AND_n) = 1` and `HSC(AND_n) = 1`. -/
theorem andFn_mbs_and_hsc {n : ℕ} (hn : 1 ≤ n) :
    mbs (fun x => bitVal ℝ (andFn n x)) = 1 ∧ hsc (fun x => bitVal ℝ (andFn n x)) = 1 := by
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (andFn n x)
  have hhsc_le : hsc fR ≤ 1 := by
    unfold hsc
    refine Finset.sup_le fun z _ => ?_
    rw [hscAt_le_iff]
    by_cases hz : ∀ i : Fin n, z i = true
    · refine ⟨∅, fun w hw => ?_, by simp⟩
      exfalso
      have hne := ((mem_sensBlocks fR z w).mp hw).2
      have h1 : andFn n (assignOr z (setToAssign w)) = true := by
        simp [andFn, assignOr, hz]
      have h2 : andFn n z = true := by simp [andFn, hz]
      simp [fR, h1, h2] at hne
    · push Not at hz
      obtain ⟨i₀, hi₀⟩ := hz
      refine ⟨{i₀}, fun w hw => ?_, by simp⟩
      have hne := ((mem_sensBlocks fR z w).mp hw).2
      have hfz : andFn n z = false := by
        simp only [andFn, decide_eq_false_iff_not, not_forall]; exact ⟨i₀, hi₀⟩
      have hfw : andFn n (assignOr z (setToAssign w)) = true := by
        cases h : andFn n (assignOr z (setToAssign w))
        · exfalso; simp [fR, h, hfz] at hne
        · rfl
      have hall := of_decide_eq_true hfw
      have hi₀w : i₀ ∈ w := by
        have h' := hall i₀
        have hzf : z i₀ = false := Bool.eq_false_iff.mpr hi₀
        simp [assignOr, setToAssign, hzf] at h'
        exact h'
      exact ⟨i₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hi₀w⟩⟩
  have hmbs_ge : 1 ≤ mbs fR := by
    have hmem : (Finset.univ : Finset (Fin n)) ∈ sensBlocks fR (assignZero n) := by
      refine (mem_sensBlocks fR (assignZero n) Finset.univ).mpr ⟨by simp, ?_⟩
      have h0f : andFn n (assignZero n) = false :=
        decide_eq_false fun h => by have := h ⟨0, hn⟩; simp [assignZero] at this
      have h1t : andFn n (assignOr (assignZero n) (setToAssign Finset.univ)) = true := by
        rw [assignOr_zero_left]
        dsimp only [andFn]
        exact decide_eq_true fun i => by simp [setToAssign]
      dsimp only [fR]
      rw [h0f, h1t]
      simp [bitVal]
    have h1 : 1 ≤ mbsAt fR (assignZero n) := (le_mbsAt_iff fR (assignZero n) 1).mpr
      ⟨{Finset.univ}, Finset.singleton_subset_iff.mpr hmem, by simp, by simp⟩
    exact h1.trans (mbsAt_le_mbs fR (assignZero n))
  have hchain : mbs fR ≤ hsc fR := by
    have h := (claim_2_15_global fR).1.trans
      ((claim_2_15_global fR).2.1.le.trans (claim_2_15_global fR).2.2)
    exact_mod_cast h
  change mbs fR = 1 ∧ hsc fR = 1
  exact ⟨by omega, by omega⟩

/-- For every `n`, `OR_n` has `MBS(OR_n) = n` and `HSC(OR_n) = n`. -/
theorem orFn_mbs_and_hsc (n : ℕ) :
    mbs (fun x => bitVal ℝ (orFn n x)) = n ∧ hsc (fun x => bitVal ℝ (orFn n x)) = n := by
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (orFn n x)
  have hmbs_ge : n ≤ mbs fR := by
    have h1 : n ≤ mbsAt fR (assignZero n) := by
      refine le_mbsAt_of_indexed (fun i : Fin n => {i}) (fun i => ?_) (fun i j hij => by simp [hij])
      refine (mem_sensBlocks fR (assignZero n) {i}).mpr ⟨by simp, ?_⟩
      have h0f : orFn n (assignZero n) = false := by simp [orFn, assignZero]
      have h1t : orFn n (assignOr (assignZero n) (setToAssign {i})) = true := by
        rw [assignOr_zero_left]
        dsimp only [orFn]
        exact decide_eq_true ⟨i, by simp [setToAssign]⟩
      dsimp only [fR]
      rw [h0f, h1t]
      simp [bitVal]
    exact h1.trans (mbsAt_le_mbs fR (assignZero n))
  have hhsc_le : hsc fR ≤ n := by
    unfold hsc
    refine Finset.sup_le fun z _ => ?_
    rw [hscAt_le_iff]
    exact ⟨Finset.univ, isHittingSet_univ (empty_notMem_sensBlocks fR z), by simp⟩
  have hchain : mbs fR ≤ hsc fR := by
    have h := (claim_2_15_global fR).1.trans
      ((claim_2_15_global fR).2.1.le.trans (claim_2_15_global fR).2.2)
    exact_mod_cast h
  change mbs fR = n ∧ hsc fR = n
  exact ⟨by omega, by omega⟩

/-- **Example 2.16 (General Projective Plane Separation):**
For any projective-plane-like family `L` of `(m + 1)`-subsets of `Fin n` where every two lines
intersect and every point lies on at most `m + 1` lines, the line-DNF `f(z) = ⋁_{ℓ ∈ L} ⋀_{i ∈ ℓ}
z_i` satisfies `MBS(f, 0^n) = 1` while `FMBS(f, 0^n) = FHSC(f, 0^n) ≥ |L| / (m + 1)`. -/
theorem example_2_16_projective_plane_gap {n m : ℕ} (L : Finset (Finset (Fin n)))
    (hLne : L.Nonempty)
    (hlineCard : ∀ ℓ ∈ L, ℓ.card = m + 1)
    (hdeg : ∀ i : Fin n, (L.filter fun ℓ => i ∈ ℓ).card ≤ m + 1)
    (hinter : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, (ℓ₁ ∩ ℓ₂).Nonempty) :
    let f : Assignment n → ℝ := fun z =>
      bitVal ℝ (decide (∃ ℓ ∈ L, ∀ i ∈ ℓ, z i = true))
    mbsAt f (assignZero n) = 1 ∧ (L.card : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ fmbsAt f (assignZero n) := by
  classical
  intro f
  have hf0 : f (assignZero n) = 0 := by
    have hno : ¬ ∃ ℓ ∈ L, ∀ i ∈ ℓ, assignZero n i = true := by
      rintro ⟨ℓ, hℓ, hall⟩
      have hne : ℓ.Nonempty := Finset.card_pos.mp (by rw [hlineCard ℓ hℓ]; omega)
      obtain ⟨i, hi⟩ := hne
      have := hall i hi
      simp [assignZero] at this
    simp [f, hno, bitVal]
  have hW_iff : ∀ w : Finset (Fin n), w ∈ sensBlocks f (assignZero n) ↔ ∃ ℓ ∈ L, ℓ ⊆ w := by
    intro w
    simp only [mem_sensBlocks, assignToSet_zero, Finset.disjoint_empty_right, true_and,
      assignOr_zero_left, hf0, f]
    constructor
    · intro hne
      have ht : decide (∃ ℓ ∈ L, ∀ i ∈ ℓ, setToAssign w i = true) = true := by
        cases h : decide (∃ ℓ ∈ L, ∀ i ∈ ℓ, setToAssign w i = true)
        · simp [h, bitVal] at hne
        · rfl
      obtain ⟨ℓ, hℓ, hall⟩ := of_decide_eq_true ht
      exact ⟨ℓ, hℓ, fun i hi => by simpa [setToAssign] using hall i hi⟩
    · rintro ⟨ℓ, hℓ, hsub⟩
      have ht : decide (∃ ℓ' ∈ L, ∀ i ∈ ℓ', setToAssign w i = true) = true :=
        decide_eq_true ⟨ℓ, hℓ, fun i hi => by simp [setToAssign, hsub hi]⟩
      simp [ht, bitVal]
  have hLsub : L ⊆ sensBlocks f (assignZero n) := fun ℓ hℓ =>
    (hW_iff ℓ).mpr ⟨ℓ, hℓ, Finset.Subset.refl ℓ⟩
  have hmbs1 : mbsAt f (assignZero n) = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have h2 : 2 ≤ mbsAt f (assignZero n) := by omega
      obtain ⟨w, hwW, hwDisj⟩ := indexed_of_le_mbsAt h2
      obtain ⟨ℓ₀, hℓ₀, hsub₀⟩ := (hW_iff (w 0)).mp (hwW 0)
      obtain ⟨ℓ₁, hℓ₁, hsub₁⟩ := (hW_iff (w 1)).mp (hwW 1)
      obtain ⟨i, hi⟩ := hinter ℓ₀ hℓ₀ ℓ₁ hℓ₁
      obtain ⟨hi0, hi1⟩ := Finset.mem_inter.mp hi
      exact Finset.disjoint_left.mp (hwDisj 0 1 (by decide)) (hsub₀ hi0) (hsub₁ hi1)
    · obtain ⟨ℓ, hℓ⟩ := hLne
      exact (le_mbsAt_iff f (assignZero n) 1).mpr
        ⟨{ℓ}, Finset.singleton_subset_iff.mpr (hLsub hℓ), by simp, by simp⟩
  have hfmbs : (L.card : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ fmbsAt f (assignZero n) := by
    let a : Finset (Fin n) → ℝ := fun w => if w ∈ L then (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0
    have ha : IsFracPacking (sensBlocks f (assignZero n)) a := by
      refine ⟨fun w => by dsimp only [a]; split_ifs; positivity; rfl,
        fun w hw => by dsimp only [a]; exact ite_eq_right fun h => hw (hLsub h), fun i => ?_⟩
      have hsum : ∑ w ∈ (sensBlocks f (assignZero n)).filter (fun w => i ∈ w), a w =
          ((L.filter fun ℓ => i ∈ ℓ).card : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        dsimp only [a]
        rw [← Finset.sum_filter]
        have hfilt : ((sensBlocks f (assignZero n)).filter (fun w => i ∈ w)).filter (fun w => w ∈ L) =
            L.filter (fun ℓ => i ∈ ℓ) := by
          ext w
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hi⟩, hL⟩ => ⟨hL, hi⟩, fun ⟨hL, hi⟩ => ⟨⟨hLsub hL, hi⟩, hL⟩⟩
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hsum, div_le_one (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
      exact_mod_cast hdeg i
    have hle := sum_le_fmbsSetSystem (empty_notMem_sensBlocks f (assignZero n)) ha
    have hval : ∑ w ∈ sensBlocks f (assignZero n), a w = (L.card : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      dsimp only [a]
      rw [← Finset.sum_filter]
      have hfilt : (sensBlocks f (assignZero n)).filter (fun w => w ∈ L) = L := by
        ext w; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hLsub h, h⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [← hval]; exact hle
  exact ⟨hmbs1, hfmbs⟩

/-- Individual line `k` of the Fano plane `PG(2, 2)` on `Fin 7`. -/
def fanoLine (k : Fin 7) : Finset (Fin 7) := {k, k + 1, k + 3}

/-- The seven lines of the Fano plane `PG(2, 2)` on `Fin 7` (cyclic shifts of `{0, 1, 3}`). -/
def fanoLines : Finset (Finset (Fin 7)) :=
  Finset.univ.image fanoLine

/-- **Example 2.16 Concrete Witness (Fano Plane `n = 7`):**
`MBS(f_Fano, 0^7) = 1 < 7 / 3 = FMBS(f_Fano, 0^7) = FHSC(f_Fano, 0^7)`. -/
theorem example_2_16_fano_plane :
    let f : Assignment 7 → ℝ := fun z =>
      bitVal ℝ (decide (∃ ℓ ∈ fanoLines, ∀ i ∈ ℓ, z i = true))
    mbsAt f (assignZero 7) = 1 ∧ fmbsAt f (assignZero 7) = 7 / 3 ∧
      fhscAt f (assignZero 7) = 7 / 3 := by
  intro f
  have hne : fanoLines.Nonempty := ⟨fanoLine 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hinj : Function.Injective fanoLine := by
    intro a b hEq
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hEq; decide)
  have hcard7 : fanoLines.card = 7 := by
    rw [fanoLines, Finset.card_image_of_injective _ hinj]; simp
  have hlineCard : ∀ ℓ ∈ fanoLines, ℓ.card = 2 + 1 := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨k, _, rfl⟩
    fin_cases k <;> decide
  have hdeg : ∀ i : Fin 7, (fanoLines.filter fun ℓ => i ∈ ℓ).card ≤ 2 + 1 := by
    intro i
    have heq : (fanoLines.filter fun ℓ => i ∈ ℓ).card =
        ((Finset.univ : Finset (Fin 7)).filter fun k => i ∈ fanoLine k).card := by
      refine Finset.card_bij (fun ℓ hℓ => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hℓ).1))
        ?_ ?_ ?_
      · intro ℓ hℓ
        have hmem := (Finset.mem_filter.mp hℓ).1
        have hi := (Finset.mem_filter.mp hℓ).2
        have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.symm ▸ hi⟩
      · intro ℓ₁ h1 ℓ₂ h2 hEq
        have hs1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h1).1)).2
        have hs2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h2).1)).2
        rw [← hs1, ← hs2, hEq]
      · intro k hk
        have hik := (Finset.mem_filter.mp hk).2
        refine ⟨fanoLine k, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), hik⟩, ?_⟩
        apply hinj
        exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem fanoLine (Finset.mem_univ k)))).2
    rw [heq]
    fin_cases i <;> decide
  have hinter : ∀ ℓ₁ ∈ fanoLines, ∀ ℓ₂ ∈ fanoLines, (ℓ₁ ∩ ℓ₂).Nonempty := by
    intro ℓ₁ h1 ℓ₂ h2
    rcases Finset.mem_image.mp h1 with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k₂, _, rfl⟩
    fin_cases k₁ <;> fin_cases k₂ <;> decide
  obtain ⟨hmbs1, hge⟩ := example_2_16_projective_plane_gap fanoLines hne hlineCard hdeg hinter
  rw [hcard7] at hge
  have hle : fhscAt f (assignZero 7) ≤ 7 / 3 := by
    let b : Fin 7 → ℝ := fun _ => 1 / 3
    have hb : IsFracCover (sensBlocks f (assignZero 7)) b := by
      refine ⟨fun _ => by norm_num, fun w hw => ?_⟩
      have hne0 := ((mem_sensBlocks f (assignZero 7) w).mp hw).2
      have hf0 : f (assignZero 7) = 0 := by
        have hno : ¬ ∃ ℓ ∈ fanoLines, ∀ i ∈ ℓ, assignZero 7 i = true := by
          rintro ⟨ℓ, hℓ, hall⟩
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hlineCard ℓ hℓ]; omega)
          have := hall i hi; simp [assignZero] at this
        dsimp only [f]
        rw [decide_eq_false hno]; rfl
      rw [assignOr_zero_left, hf0] at hne0
      have ht : decide (∃ ℓ ∈ fanoLines, ∀ i ∈ ℓ, setToAssign w i = true) = true := by
        by_contra hnot
        have hf' : decide (∃ ℓ ∈ fanoLines, ∀ i ∈ ℓ, setToAssign w i = true) = false :=
          Bool.eq_false_iff.mpr hnot
        have hEq : f (setToAssign w) = 0 := by dsimp only [f]; rw [hf']; rfl
        exact hne0 hEq
      obtain ⟨ℓ, hℓ, hall⟩ := of_decide_eq_true ht
      have hsub : ℓ ⊆ w := fun i hi => by simpa [setToAssign] using hall i hi
      have h3 : 3 ≤ w.card := (hlineCard ℓ hℓ).symm.le.trans (Finset.card_le_card hsub)
      have h3R : (3 : ℝ) ≤ (w.card : ℝ) := by exact_mod_cast h3
      have hsum : ∑ i ∈ w, b i = (w.card : ℝ) * (1 / 3) := by simp [b]
      rw [hsum]; linarith
    have := fhscSetSystem_le_sum (empty_notMem_sensBlocks f (assignZero 7)) hb
    have hsum7 : ∑ _i : Fin 7, b _i = 7 / 3 := by simp [b]; norm_num
    simpa [fhscAt, hsum7] using this
  have heq := (claim_2_15_chain f (assignZero 7)).2.1
  have h73 : fmbsAt f (assignZero 7) = 7 / 3 := by
    have hge' : (7 : ℝ) / 3 ≤ fmbsAt f (assignZero 7) := by norm_num at hge; exact hge
    linarith
  exact ⟨hmbs1, h73, heq.symm.trans h73⟩

/-- **Example 2.17 (Even-`n` Majority Separation):**
For `m ≥ 1` and `n = 2 * m`, Majority `f(z) = 1[|z| ≥ m]` satisfies `HSC(f, 0^n) = m + 1` while
`FHSC(f, 0^n) = 2`. -/
theorem example_2_17_majority_gap {m : ℕ} (hm : 1 ≤ m) :
    let f : Assignment (2 * m) → ℝ := fun z => bitVal ℝ (decide (m ≤ (assignToSet z).card))
    hscAt f (assignZero (2 * m)) = m + 1 ∧ fhscAt f (assignZero (2 * m)) = 2 := by
  intro f
  have hW_iff : ∀ w : Finset (Fin (2 * m)),
      w ∈ sensBlocks f (assignZero (2 * m)) ↔ m ≤ w.card := by
    intro w
    simp only [mem_sensBlocks, assignToSet_zero, Finset.disjoint_empty_right, true_and,
      assignOr_zero_left, assignToSet_setToAssign, f, Finset.card_empty]
    have h0f : decide (m ≤ 0) = false := decide_eq_false (by omega)
    rw [h0f]
    by_cases hmw : m ≤ w.card <;> simp [hmw, bitVal]
  have hhsc : hscAt f (assignZero (2 * m)) = m + 1 := by
    refine le_antisymm ?_ ?_
    · rw [hscAt_le_iff]
      obtain ⟨H, _, hHcard⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (2 * m)))) (n := m + 1) (by simp; omega)
      refine ⟨H, fun w hw => ?_, hHcard.le⟩
      have hmw := (hW_iff w).mp hw
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint H w := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hle := Finset.card_le_univ (H ∪ w)
      rw [Finset.card_union_of_disjoint hdisj, hHcard, Fintype.card_fin] at hle
      omega
    · by_contra hlt
      have hle : hscAt f (assignZero (2 * m)) ≤ m := by omega
      obtain ⟨H, hH, hHcard⟩ := (hscAt_le_iff _ _ _).mp hle
      have hcompl : m ≤ Hᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨i, hi⟩ := hH Hᶜ ((hW_iff Hᶜ).mpr hcompl)
      obtain ⟨hiH, hiHc⟩ := Finset.mem_inter.mp hi
      exact (Finset.mem_compl.mp hiHc) hiH
  have hfhsc : fhscAt f (assignZero (2 * m)) = 2 := by
    refine le_antisymm ?_ ?_
    · let b : Fin (2 * m) → ℝ := fun _ => (1 : ℝ) / (m : ℝ)
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hb : IsFracCover (sensBlocks f (assignZero (2 * m))) b := by
        refine ⟨fun _ => by positivity, fun w hw => ?_⟩
        have hmw : (m : ℝ) ≤ (w.card : ℝ) := by exact_mod_cast (hW_iff w).mp hw
        simp only [b, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact (one_le_div hmpos).mpr hmw
      have hle := fhscSetSystem_le_sum (empty_notMem_sensBlocks f (assignZero (2 * m))) hb
      have hsum : ∑ _i : Fin (2 * m), b _i = 2 := by
        simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hmpos.ne']
      simpa [fhscAt, hsum] using hle
    · rw [← (claim_2_15_chain f (assignZero (2 * m))).2.1]
      obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (2 * m)))) (n := m) (by simp; omega)
      have hAc : Aᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, hAcard]; omega
      have h2 : 2 ≤ mbsAt f (assignZero (2 * m)) := by
        refine le_mbsAt_of_indexed (fun i : Fin 2 => if i = 0 then A else Aᶜ) ?_ ?_
        · intro i; fin_cases i
          · exact (hW_iff A).mpr hAcard.ge
          · exact (hW_iff Aᶜ).mpr hAc.ge
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [disjoint_compl_right, disjoint_compl_left]
      exact (show (2 : ℝ) ≤ (mbsAt f (assignZero (2 * m)) : ℝ) by exact_mod_cast h2).trans
        (claim_2_15_chain f (assignZero (2 * m))).1
  exact ⟨hhsc, hfhsc⟩

end Examples

end PNP.KLMY21MonomialHittingSetLPAndMBS
