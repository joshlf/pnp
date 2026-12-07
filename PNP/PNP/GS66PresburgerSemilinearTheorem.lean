/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GS66SemilinearAndPresburgerCore
import PNP.GS66EffectiveBooleanClosureCore
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ginsburg–Spanier (1966) Theorem: Presburger Definability Equals Semilinearity

This module proves the flagship theorems of Seymour Ginsburg and Edwin H. Spanier,
*Semigroups, Presburger formulas, and languages*, Pacific Journal of Mathematics 16(2):285–296,
1966 (`doi:10.2140/pjm.1966.16.285`), assembling the core definitions from
`PNP.GS66SemilinearAndPresburgerCore` and the quantifier-elimination and Hilbert-basis engines
from `PNP.GS66EffectiveBooleanClosureCore`.

## Main results

1. **Ginsburg–Spanier Theorem 1.3 (`gs66_presburger_iff_semilinear`):** a subset `S ⊆ ℕ^k` is
   semilinear if and only if `S` is first-order definable in Presburger arithmetic `(ℕ, +, ≤, ∣)`.
   Moreover, every Presburger-definable set is definable both by a quantifier-free formula and by
   an existential positive formula (`gs66_presburger_normal_forms`).
2. **Effective Boolean algebra closure (`gs66_semilinear_boolean_algebra`):** semilinear subsets of
   `ℕ^k` contain `∅` and `Set.univ` and are closed under union (`∪`), intersection (`∩`),
   complement (`ᶜ`), set difference (`\`), Minkowski sum (`+`), Kleene closure, inverse affine
   images, additive homomorphism images, and coordinate projections.
3. **1D characterization (`isSemilinear_1d_iff_ultimately_periodic`):** a subset `S ⊆ ℕ` (viewed
   in `ℕ¹`) is semilinear iff it is ultimately periodic.
4. **Decidability of semilinear sets (`semilinear_equiv_iff_presburger`, `decideSemilinearEq`,
   `decideSemilinearSubset`, `decideSemilinearEmpty`, `decideSemilinearMem`):** membership,
   emptiness, containment, and equality of concrete semilinear sets reduce to Presburger formulas
   and are decided by executable Boolean procedures backed by `gsQE`.
5. **Sharp non-semilinear separations (`parabola_not_semilinear`, `expGraph_not_semilinear`,
   `mulGraph_not_semilinear`, `squares1D_not_semilinear`):** the parabola `{(n, n²)}`, the
   exponential graph `{(n, 2^n)}`, the multiplication graph `{(a, b, a · b)}`, and the 1D squares
   `{n²}` are not semilinear and hence not Presburger-definable, separating `(ℕ, +)` from
   `(ℕ, +, ×)`.
6. **Concrete kernel-verified witnesses:** explicit complement of `{(2a, 2b)}` in `ℕ²` as 3
   linear sets, intersection of `{(2a, 3a)}` and `{(b, b + c)}` in `ℕ²`, intersection of
   `{(2a, 3b)}` with the diagonal `{(x, x)}`, and the `3x + 5y ≥ 8` Frobenius-cone decomposition
   plus 1D Frobenius `(3, 5)` coin set (all kernel-checked directly).
7. **Master bundle (`gs66_decidability_and_non_semilinear_separations`):** combines decidability,
   non-semilinear separations, and concrete witnesses.
-/

namespace PNP.GS66PresburgerSemilinearTheorem

open scoped BigOperators Pointwise
open PNP.GS66SemilinearAndPresburgerCore
open PNP.GS66EffectiveBooleanClosureCore

/-! ## Section 1: Flagship Theorem 1 — Ginsburg–Spanier Theorem 1.3 -/

/-- Every quantifier-free Presburger formula defines a semilinear subset of `ℕ^k`, and its
negation also defines a semilinear subset of `ℕ^k` (proved simultaneously by structural induction,
using De Morgan's laws and closure under union and intersection). -/
theorem qf_semilinear_and_compl {k : ℕ} {φ : GSPresForm} (hφ : φ.IsQF) :
    IsSemilinear {x : Fin k → ℕ | φ.Sat (gsEnv x)} ∧
    IsSemilinear {x : Fin k → ℕ | ¬ φ.Sat (gsEnv x)} := by
  induction φ with
  | le s t =>
    obtain ⟨c, u, hs⟩ := GSTerm.exists_affine k s
    obtain ⟨d, v, ht⟩ := GSTerm.exists_affine k t
    refine ⟨(isSemilinear_le_atom u v c d).congr (fun x => by simp [hs, ht]),
      (isSemilinear_not_le_atom u v c d).congr (fun x => by simp [hs, ht])⟩
  | dvd m t =>
    obtain ⟨c, u, ht⟩ := GSTerm.exists_affine k t
    refine ⟨(isSemilinear_dvd_atom m u c).congr (fun x => by simp [ht]),
      (isSemilinear_not_dvd_atom m u c).congr (fun x => by simp [ht])⟩
  | not φ ih =>
    obtain ⟨hpos, hneg⟩ := ih hφ
    refine ⟨hneg.congr (fun x => by simp), hpos.congr (fun x => by simp)⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨hφp, hφn⟩ := ihφ hφ.1
    obtain ⟨hψp, hψn⟩ := ihψ hφ.2
    refine ⟨(isSemilinear_inter hφp hψp).congr (fun x => by simp),
      (hφn.union hψn).congr (fun x => by
        simp only [Set.mem_ofPred_eq, GSPresForm.sat_and, Set.mem_union, not_and_or])⟩
  | or φ ψ ihφ ihψ =>
    obtain ⟨hφp, hφn⟩ := ihφ hφ.1
    obtain ⟨hψp, hψn⟩ := ihψ hφ.2
    refine ⟨(hφp.union hψp).congr (fun x => by simp),
      (isSemilinear_inter hφn hψn).congr (fun x => by simp [not_or])⟩
  | ex _ _ => exact hφ.elim
  | all _ _ => exact hφ.elim

/-- **Hard direction of Ginsburg–Spanier (1966), Theorem 1.3:** every Presburger-definable subset
of `ℕ^k` is semilinear, via quantifier elimination (`gs66_presburger_qe`) followed by
`qf_semilinear_and_compl`. -/
theorem presburger_definable_is_semilinear {k : ℕ} {S : Set (Fin k → ℕ)}
    (hS : IsPresburgerDefinable S) : IsSemilinear S := by
  obtain ⟨φ, hφ⟩ := hS
  obtain ⟨ψ, hψqf, hψsat⟩ := gs66_presburger_qe φ
  refine (qf_semilinear_and_compl (k := k) hψqf).1.congr (fun x => ?_)
  simp only [Set.mem_ofPred_eq, hφ x, hψsat (gsEnv x)]

/-- **Flagship Theorem 1 (`gs66_presburger_iff_semilinear`, Ginsburg–Spanier 1966 Theorem 1.3):**
a subset `S ⊆ ℕ^k` is semilinear if and only if `S` is definable by a first-order Presburger
formula over `(ℕ, +, ≤, ∣)`. -/
theorem gs66_presburger_iff_semilinear {k : ℕ} (S : Set (Fin k → ℕ)) :
    IsSemilinear S ↔ IsPresburgerDefinable S :=
  ⟨semilinear_is_presburger_definable, presburger_definable_is_semilinear⟩

/-- **Normal forms for Presburger-definable sets:** every Presburger-definable subset of `ℕ^k` is
simultaneously definable by a quantifier-free formula and by an existential positive formula. -/
theorem gs66_presburger_normal_forms {k : ℕ} {S : Set (Fin k → ℕ)}
    (hS : IsPresburgerDefinable S) :
    (∃ ψ : GSPresForm, ψ.IsQF ∧ ∀ x : Fin k → ℕ, x ∈ S ↔ ψ.Sat (gsEnv x)) ∧
    (∃ χ : GSPresForm, χ.IsExistentialPositive ∧ ∀ x : Fin k → ℕ, x ∈ S ↔ χ.Sat (gsEnv x)) := by
  refine ⟨?_, semilinear_is_existentially_definable (presburger_definable_is_semilinear hS)⟩
  obtain ⟨φ, hφ⟩ := hS
  obtain ⟨ψ, hψqf, hψsat⟩ := gs66_presburger_qe φ
  exact ⟨ψ, hψqf, fun x => (hφ x).trans (hψsat (gsEnv x)).symm⟩

/-! ## Section 2: Flagship Theorem 2 — Effective Boolean Algebra Closure -/

/-- **Complement closure of semilinear sets:** the complement `Sᶜ` of any semilinear subset of
`ℕ^k` is semilinear, obtained by negating its Presburger definition and applying
`gs66_presburger_iff_semilinear`. -/
theorem isSemilinear_compl {k : ℕ} {S : Set (Fin k → ℕ)} (hS : IsSemilinear S) :
    IsSemilinear Sᶜ := by
  obtain ⟨φ, hφ⟩ := semilinear_is_presburger_definable hS
  refine presburger_definable_is_semilinear ⟨GSPresForm.not φ, fun x => ?_⟩
  simp [hφ x]

/-- **Set-difference closure of semilinear sets:** `S \ T` is semilinear whenever `S` and `T` are
semilinear. -/
theorem isSemilinear_sdiff {k : ℕ} {S T : Set (Fin k → ℕ)} (hS : IsSemilinear S)
    (hT : IsSemilinear T) : IsSemilinear (S \ T) :=
  (isSemilinear_inter hS (isSemilinear_compl hT)).congr (fun _ => Iff.rfl)

/-- **Flagship Theorem 2 (`gs66_semilinear_boolean_algebra` — Ginsburg–Spanier 1966 closure
theorem):** for every dimension `k`, the semilinear subsets of `ℕ^k` form a Boolean algebra
containing `∅` and `Set.univ` and closed under union (`∪`), intersection (`∩`), complement (`ᶜ`),
set difference (`\`), Minkowski sum (`+`), Kleene closure, inverse affine images, additive
homomorphism images, and coordinate projections. -/
theorem gs66_semilinear_boolean_algebra (k : ℕ) :
    IsSemilinear (∅ : Set (Fin k → ℕ)) ∧
    IsSemilinear (Set.univ : Set (Fin k → ℕ)) ∧
    (∀ {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T → IsSemilinear (S ∪ T)) ∧
    (∀ {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T → IsSemilinear (S ∩ T)) ∧
    (∀ {S : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear Sᶜ) ∧
    (∀ {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T → IsSemilinear (S \ T)) ∧
    (∀ {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T → IsSemilinear (S + T)) ∧
    (∀ {S : Set (Fin k → ℕ)}, IsSemilinear S →
      IsSemilinear (AddSubmonoid.closure S : Set (Fin k → ℕ))) ∧
    (∀ {j : ℕ} (A : (Fin j → ℕ) →+ (Fin k → ℕ)) (c : Fin k → ℕ) {S : Set (Fin k → ℕ)},
      IsSemilinear S → IsSemilinear {x : Fin j → ℕ | c + A x ∈ S}) ∧
    (∀ {j : ℕ} (σ : Fin j → Fin k) {S : Set (Fin k → ℕ)},
      IsSemilinear S → IsSemilinear ((fun x : Fin k → ℕ => x ∘ σ) '' S)) :=
  ⟨isSemilinear_empty, isSemilinear_univ, fun hS hT => hS.union hT,
   fun hS hT => isSemilinear_inter hS hT, fun hS => isSemilinear_compl hS,
   fun hS hT => isSemilinear_sdiff hS hT, fun hS hT => hS.add hT, fun hS => hS.star,
   fun A c _ hS => isSemilinear_preimage A c hS, fun σ _ hS => hS.proj σ⟩

/-! ## Section 3: 1D Semilinear Sets Are Ultimately Periodic -/

/-- Lift a subset `S ⊆ ℕ` to a subset of `ℕ¹ = Fin 1 → ℕ`. -/
def lift1D (S : Set ℕ) : Set (Fin 1 → ℕ) := {x | x 0 ∈ S}

/-- **1D semilinearity equals ultimate periodicity:** a subset `S ⊆ ℕ` lifts to a semilinear subset
of `ℕ¹` if and only if `S` is ultimately periodic (`∃ N p, 0 < p ∧ ∀ n ≥ N, n ∈ S ↔ n + p ∈ S`). -/
theorem isSemilinear_1d_iff_ultimately_periodic (S : Set ℕ) :
    IsSemilinear (lift1D S) ↔ ∃ N : ℕ, ∃ p > 0, ∀ n ≥ N, n ∈ S ↔ n + p ∈ S := by
  rw [isSemilinear_iff_isSemilinearSet, ← Nat.isSemilinearSet_iff_ultimately_periodic]
  let e : (Fin 1 → ℕ) ≃+ ℕ := AddEquiv.funUnique (Fin 1) ℕ
  have hImg : e '' lift1D S = S := by
    ext n
    simp only [Set.mem_image, lift1D, Set.mem_ofPred_eq, e, AddEquiv.funUnique_apply]
    exact ⟨fun ⟨x, hx, hxn⟩ => hxn ▸ hx, fun hn => ⟨fun _ => n, hn, rfl⟩⟩
  exact (isSemilinearSet_image_iff e (s := lift1D S)).symm.trans (by rw [hImg])

/-! ## Section 4: Decidable Equality, Containment, Emptiness, and Membership -/

/-- Prepending `v : Fin k → ℕ` to the all-zero environment equals `gsEnv v`. -/
theorem gsEnvAppend_zero {k : ℕ} (v : Fin k → ℕ) : gsEnvAppend v (fun _ => 0) = gsEnv v := by
  funext i
  simp only [gsEnvAppend, gsEnv]

/-- Closed Presburger sentence asserting `T₁.toSet ⊆ T₂.toSet`. -/
def semilinearSubsetForm {k : ℕ} (T₁ T₂ : GSSemilinearSet k) : GSPresForm :=
  GSPresForm.allN k (GSPresForm.imp (semilinearToPresForm T₁) (semilinearToPresForm T₂))

/-- `semilinearSubsetForm T₁ T₂` holds in the zero environment iff `T₁.toSet ⊆ T₂.toSet`. -/
theorem sat_semilinearSubsetForm {k : ℕ} (T₁ T₂ : GSSemilinearSet k) :
    (semilinearSubsetForm T₁ T₂).Sat (fun _ => 0) ↔ T₁.toSet ⊆ T₂.toSet := by
  simp only [semilinearSubsetForm, GSPresForm.sat_allN, GSPresForm.sat_imp, gsEnvAppend_zero,
    sat_semilinearToPresForm_gsEnv, Set.subset_def]

/-- Closed Presburger sentence asserting `T₁.toSet = T₂.toSet`. -/
def semilinearEqForm {k : ℕ} (T₁ T₂ : GSSemilinearSet k) : GSPresForm :=
  GSPresForm.allN k (GSPresForm.iff (semilinearToPresForm T₁) (semilinearToPresForm T₂))

/-- **Presburger reduction of semilinear equivalence (`semilinear_equiv_iff_presburger`):** two
concrete semilinear sets denote the same subset of `ℕ^k` iff the closed Presburger sentence
`semilinearEqForm T₁ T₂` holds. -/
theorem semilinear_equiv_iff_presburger {k : ℕ} (T₁ T₂ : GSSemilinearSet k) :
    T₁.toSet = T₂.toSet ↔ (semilinearEqForm T₁ T₂).Sat (fun _ => 0) := by
  simp only [semilinearEqForm, GSPresForm.sat_allN, GSPresForm.sat_iff, gsEnvAppend_zero,
    sat_semilinearToPresForm_gsEnv, Set.ext_iff]

/-- Closed Presburger sentence asserting `T.toSet = ∅`. -/
def semilinearEmptyForm {k : ℕ} (T : GSSemilinearSet k) : GSPresForm :=
  GSPresForm.not (GSPresForm.exN k (semilinearToPresForm T))

/-- `semilinearEmptyForm T` holds in the zero environment iff `T.toSet = ∅`. -/
theorem sat_semilinearEmptyForm {k : ℕ} (T : GSSemilinearSet k) :
    (semilinearEmptyForm T).Sat (fun _ => 0) ↔ T.toSet = ∅ := by
  simp only [semilinearEmptyForm, GSPresForm.sat_not, GSPresForm.sat_exN, gsEnvAppend_zero,
    sat_semilinearToPresForm_gsEnv, Set.eq_empty_iff_forall_notMem, not_exists]

/-- Executable decision procedure for membership `x ∈ T.toSet`. -/
def decideSemilinearMem {k : ℕ} (T : GSSemilinearSet k) (x : Fin k → ℕ) : Bool :=
  gsDecide (semilinearToPresForm T) (gsEnv x)

/-- Soundness and completeness of `decideSemilinearMem`. -/
theorem decideSemilinearMem_iff {k : ℕ} (T : GSSemilinearSet k) (x : Fin k → ℕ) :
    decideSemilinearMem T x = true ↔ x ∈ T.toSet :=
  (gsDecide_iff _ _).trans (sat_semilinearToPresForm_gsEnv T x)

/-- Executable decision procedure for containment `T₁.toSet ⊆ T₂.toSet`. -/
def decideSemilinearSubset {k : ℕ} (T₁ T₂ : GSSemilinearSet k) : Bool :=
  gsDecide (semilinearSubsetForm T₁ T₂) (fun _ => 0)

/-- Soundness and completeness of `decideSemilinearSubset`. -/
theorem decideSemilinearSubset_iff {k : ℕ} (T₁ T₂ : GSSemilinearSet k) :
    decideSemilinearSubset T₁ T₂ = true ↔ T₁.toSet ⊆ T₂.toSet :=
  (gsDecide_iff _ _).trans (sat_semilinearSubsetForm T₁ T₂)

/-- Executable decision procedure for equality `T₁.toSet = T₂.toSet`. -/
def decideSemilinearEq {k : ℕ} (T₁ T₂ : GSSemilinearSet k) : Bool :=
  gsDecide (semilinearEqForm T₁ T₂) (fun _ => 0)

/-- Soundness and completeness of `decideSemilinearEq`. -/
theorem decideSemilinearEq_iff {k : ℕ} (T₁ T₂ : GSSemilinearSet k) :
    decideSemilinearEq T₁ T₂ = true ↔ T₁.toSet = T₂.toSet :=
  (gsDecide_iff _ _).trans (semilinear_equiv_iff_presburger T₁ T₂).symm

/-- Executable decision procedure for emptiness `T.toSet = ∅`. -/
def decideSemilinearEmpty {k : ℕ} (T : GSSemilinearSet k) : Bool :=
  gsDecide (semilinearEmptyForm T) (fun _ => 0)

/-- Soundness and completeness of `decideSemilinearEmpty`. -/
theorem decideSemilinearEmpty_iff {k : ℕ} (T : GSSemilinearSet k) :
    decideSemilinearEmpty T = true ↔ T.toSet = ∅ :=
  (gsDecide_iff _ _).trans (sat_semilinearEmptyForm T)

/-- Decidable containment for concrete semilinear sets (via `decideSemilinearSubset`). -/
instance decidableSemilinearSubset {k : ℕ} (T₁ T₂ : GSSemilinearSet k) :
    Decidable (T₁.toSet ⊆ T₂.toSet) :=
  decidable_of_iff _ (decideSemilinearSubset_iff T₁ T₂)

/-- Decidable equality for concrete semilinear sets (via `decideSemilinearEq`). -/
instance decidableSemilinearEq {k : ℕ} (T₁ T₂ : GSSemilinearSet k) :
    Decidable (T₁.toSet = T₂.toSet) :=
  decidable_of_iff _ (decideSemilinearEq_iff T₁ T₂)

/-- Decidable emptiness for concrete semilinear sets (via `decideSemilinearEmpty`). -/
instance decidableSemilinearEmpty {k : ℕ} (T : GSSemilinearSet k) :
    Decidable (T.toSet = ∅) :=
  decidable_of_iff _ (decideSemilinearEmpty_iff T)

/-! ## Section 5: Sharp Non-Semilinear Separations -/

/-- If every linear component of a semilinear set `T` has only zero periods, then `T.toSet` is
finite (in fact contained in the set of component bases). -/
theorem finite_of_all_periods_zero {k : ℕ} (T : GSSemilinearSet k)
    (hzero : ∀ L ∈ T.components, ∀ p ∈ L.periods, p = 0) : T.toSet.Finite := by
  refine (List.finite_toSet (T.components.map GSLinearSet.base)).subset ?_
  intro x hx
  obtain ⟨L, hL, hxL⟩ := hx
  obtain ⟨n, rfl⟩ := GSLinearSet.mem_toSet.1 hxL
  have hsum : ∑ i : Fin L.periods.length, n i • L.periods.get i = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hzero L hL _ (List.get_mem _ _), smul_zero]
  rw [hsum, add_zero]
  exact List.mem_map.2 ⟨L, hL, rfl⟩

/-- The parabola `{(n, n²) | n ∈ ℕ} ⊆ ℕ²`. -/
def parabolaSet : Set (Fin 2 → ℕ) := {x | x 1 = x 0 * x 0}

/-- **Parabola is not semilinear:** any linear subset of `{(n, n²)}` has zero second finite
difference, forcing every period to be `0`, so a semilinear subset of `parabolaSet` is finite,
whereas `parabolaSet` is infinite. -/
theorem parabola_not_semilinear : ¬ IsSemilinear parabolaSet := by
  rintro ⟨T, hT⟩
  have hzero : ∀ L ∈ T.components, ∀ p ∈ L.periods, p = 0 := by
    intro L hL p hp
    have h0 : L.base ∈ parabolaSet := hT ▸ ⟨L, hL, L.base_mem⟩
    have h1 : L.base + 1 • p ∈ parabolaSet := hT ▸ ⟨L, hL, L.add_nsmul_period_mem L.base_mem hp 1⟩
    have h2 : L.base + 2 • p ∈ parabolaSet := hT ▸ ⟨L, hL, L.add_nsmul_period_mem L.base_mem hp 2⟩
    simp only [parabolaSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      one_mul] at h0 h1 h2
    have hu : p 0 = 0 := by nlinarith
    have hv : p 1 = 0 := by rw [hu] at h1; linarith
    funext i
    fin_cases i
    · exact hu
    · exact hv
  have hfin : parabolaSet.Finite := hT ▸ finite_of_all_periods_zero T hzero
  have hinf : parabolaSet.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ![n, n * n]) ?_ (fun n => by
      simp [parabolaSet])
    intro m n hmn
    have := congrFun hmn 0
    simpa using this
  exact hinf hfin

/-- **Parabola is not Presburger-definable:** immediate corollary of `parabola_not_semilinear` and
`gs66_presburger_iff_semilinear`. -/
theorem parabola_not_presburger_definable : ¬ IsPresburgerDefinable parabolaSet := fun h =>
  parabola_not_semilinear ((gs66_presburger_iff_semilinear parabolaSet).2 h)

/-- The exponential graph `{(n, 2^n) | n ∈ ℕ} ⊆ ℕ²`. -/
def expGraphSet : Set (Fin 2 → ℕ) := {x | x 1 = 2 ^ x 0}

/-- **Exponential graph is not semilinear:** any linear subset of `{(n, 2^n)}` forces every period
to be `0` (via `2^{a+2u} - 2^a = 2(2^{a+u} - 2^a) ⇒ (2^u - 1)² = 0`), contradicting infinitude. -/
theorem expGraph_not_semilinear : ¬ IsSemilinear expGraphSet := by
  rintro ⟨T, hT⟩
  have hzero : ∀ L ∈ T.components, ∀ p ∈ L.periods, p = 0 := by
    intro L hL p hp
    have h0 : L.base ∈ expGraphSet := hT ▸ ⟨L, hL, L.base_mem⟩
    have h1 : L.base + 1 • p ∈ expGraphSet := hT ▸ ⟨L, hL, L.add_nsmul_period_mem L.base_mem hp 1⟩
    have h2 : L.base + 2 • p ∈ expGraphSet := hT ▸ ⟨L, hL, L.add_nsmul_period_mem L.base_mem hp 2⟩
    simp only [expGraphSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      one_mul] at h0 h1 h2
    have hpow1 : 2 ^ (L.base 0 + p 0) = 2 ^ L.base 0 * 2 ^ p 0 := Nat.pow_add 2 _ _
    have hpow2 : 2 ^ (L.base 0 + 2 * p 0) = 2 ^ L.base 0 * (2 ^ p 0 * 2 ^ p 0) := by
      rw [Nat.pow_add, two_mul, Nat.pow_add]
    have hpos : 0 < 2 ^ L.base 0 := Nat.two_pow_pos _
    have hqpos : 1 ≤ 2 ^ p 0 := Nat.one_le_two_pow
    have hq : 2 ^ p 0 = 1 := by
      have hlin : 2 ^ L.base 0 * (2 ^ p 0 * 2 ^ p 0) + 2 ^ L.base 0 =
          2 * (2 ^ L.base 0 * 2 ^ p 0) := by
        linarith [h0, h1, h2, hpow1, hpow2]
      have hfac : 2 ^ L.base 0 * (2 ^ p 0 * 2 ^ p 0 + 1) = 2 ^ L.base 0 * (2 * 2 ^ p 0) := by
        linarith
      have hcancel : 2 ^ p 0 * 2 ^ p 0 + 1 = 2 * 2 ^ p 0 := Nat.eq_of_mul_eq_mul_left hpos hfac
      nlinarith
    have hu : p 0 = 0 := by
      by_contra hne
      have hge : 2 ^ 1 ≤ 2 ^ p 0 := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne)
      omega
    have hv : p 1 = 0 := by rw [hu, add_zero] at h1; linarith
    funext i
    fin_cases i
    · exact hu
    · exact hv
  have hfin : expGraphSet.Finite := hT ▸ finite_of_all_periods_zero T hzero
  have hinf : expGraphSet.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ![n, 2 ^ n]) ?_ (fun n => by
      simp [expGraphSet])
    intro m n hmn
    have := congrFun hmn 0
    simpa using this
  exact hinf hfin

/-- **Exponential graph is not Presburger-definable:** immediate corollary of
`expGraph_not_semilinear` and `gs66_presburger_iff_semilinear`. -/
theorem expGraph_not_presburger_definable : ¬ IsPresburgerDefinable expGraphSet := fun h =>
  expGraph_not_semilinear ((gs66_presburger_iff_semilinear expGraphSet).2 h)

/-- The multiplication graph `{(a, b, a · b) | a, b ∈ ℕ} ⊆ ℕ³`. -/
def mulGraphSet : Set (Fin 3 → ℕ) := {x | x 2 = x 0 * x 1}

/-- **Multiplication graph is not semilinear** (separating `(ℕ, +)` from `(ℕ, +, ×)`): its
preimage under the diagonal map `(n, m) ↦ (n, n, m)` is the parabola `{(n, n²)}`. -/
theorem mulGraph_not_semilinear : ¬ IsSemilinear mulGraphSet := by
  intro h
  let diagHom : (Fin 2 → ℕ) →+ (Fin 3 → ℕ) :=
    { toFun := fun x => ![x 0, x 0, x 1]
      map_zero' := by funext i; fin_cases i <;> rfl
      map_add' := fun x y => by funext i; fin_cases i <;> rfl }
  have hpre := isSemilinear_preimage diagHom 0 h
  refine parabola_not_semilinear (hpre.congr (fun x => ?_))
  simp [parabolaSet, mulGraphSet, diagHom]

/-- **Multiplication graph is not Presburger-definable.** -/
theorem mulGraph_not_presburger_definable : ¬ IsPresburgerDefinable mulGraphSet := fun h =>
  mulGraph_not_semilinear ((gs66_presburger_iff_semilinear mulGraphSet).2 h)

/-- The 1D set of perfect squares `{n² | n ∈ ℕ} ⊆ ℕ`. -/
def squares1D : Set ℕ := {m | ∃ n : ℕ, m = n * n}

/-- **Perfect squares in `ℕ` are not semilinear** (and hence not ultimately periodic): if periodic
from `N` with period `p > 0`, taking `k = max N p` gives `(k + 1)² - k² = 2k + 1 > p`, so
`k² + p` lies strictly between consecutive squares `k²` and `(k + 1)²`. -/
theorem squares1D_not_semilinear : ¬ IsSemilinear (lift1D squares1D) := by
  rw [isSemilinear_1d_iff_ultimately_periodic]
  rintro ⟨N, p, hp, hper⟩
  let k := max N p
  have hkN : N ≤ k * k := le_trans (le_max_left N p) (Nat.le_mul_self k)
  have hmem : k * k + p ∈ squares1D := (hper (k * k) hkN).1 ⟨k, rfl⟩
  obtain ⟨m, hm⟩ := hmem
  have hkp : p ≤ k := le_max_right N p
  have hgt : k < m := by nlinarith
  have hlt : m < k + 1 := by nlinarith
  omega

/-! ## Section 6: Concrete Kernel-Verified Witnesses -/

/-- The linear set `{(2a, 2b) | a, b ∈ ℕ}` of all-even pairs in `ℕ²`. -/
def evenPairsLinear : GSLinearSet 2 := ⟨![0, 0], [![2, 0], ![0, 2]]⟩

/-- The three explicit linear sets partitioning the complement of `{(2a, 2b)}` in `ℕ²`:
`(odd, even)`, `(even, odd)`, and `(odd, odd)`. -/
def evenPairsComplSemilinear : GSSemilinearSet 2 :=
  ⟨[⟨![1, 0], [![2, 0], ![0, 2]]⟩,
    ⟨![0, 1], [![2, 0], ![0, 2]]⟩,
    ⟨![1, 1], [![2, 0], ![0, 2]]⟩]⟩

/-- Characterization of `evenPairsLinear.toSet` by coordinate parity. -/
theorem mem_evenPairsLinear (x : Fin 2 → ℕ) :
    x ∈ evenPairsLinear.toSet ↔ x 0 % 2 = 0 ∧ x 1 % 2 = 0 := by
  simp only [GSLinearSet.mem_toSet, evenPairsLinear]
  constructor
  · rintro ⟨n, rfl⟩
    simp [Fin.sum_univ_two]
  · rintro ⟨h0, h1⟩
    refine ⟨![x 0 / 2, x 1 / 2], funext fun i => ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two] <;> omega

/-- **Concrete witness 1 (2D complement as 3 linear sets):** the complement of `{(2a, 2b)}` in `ℕ²`
equals the exact 3-component semilinear set `evenPairsComplSemilinear`. -/
theorem witness_evenPairs_compl : evenPairsLinear.toSetᶜ = evenPairsComplSemilinear.toSet := by
  ext x
  rw [Set.mem_compl_iff, mem_evenPairsLinear]
  simp only [GSSemilinearSet.mem_toSet, evenPairsComplSemilinear, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left, GSLinearSet.mem_toSet]
  constructor
  · intro h
    by_cases h0 : x 0 % 2 = 0
    · have h1 : x 1 % 2 = 1 := by omega
      right; left
      refine ⟨![x 0 / 2, x 1 / 2], funext fun i => ?_⟩
      fin_cases i <;> simp [Fin.sum_univ_two] <;> omega
    · by_cases h1 : x 1 % 2 = 0
      · left
        refine ⟨![x 0 / 2, x 1 / 2], funext fun i => ?_⟩
        fin_cases i <;> simp [Fin.sum_univ_two] <;> omega
      · right; right
        refine ⟨![x 0 / 2, x 1 / 2], funext fun i => ?_⟩
        fin_cases i <;> simp [Fin.sum_univ_two] <;> omega
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩) <;> simp [Fin.sum_univ_two]

/-- The linear set `{(2a, 3a) | a ∈ ℕ}` in `ℕ²`. -/
def ray23Linear : GSLinearSet 2 := ⟨![0, 0], [![2, 3]]⟩

/-- The linear set `{(b, b + c) | b, c ∈ ℕ}` (upper half-plane `x₀ ≤ x₁`) in `ℕ²`. -/
def upperConeLinear : GSLinearSet 2 := ⟨![0, 0], [![1, 1], ![0, 1]]⟩

/-- **Concrete witness 2 (2D intersection):** `{(2a, 3a)} ∩ {(b, b + c)} = {(2a, 3a)}`. -/
theorem witness_ray23_inter_upperCone :
    ray23Linear.toSet ∩ upperConeLinear.toSet = ray23Linear.toSet := by
  ext x
  simp only [Set.mem_inter_iff, GSLinearSet.mem_toSet, ray23Linear, upperConeLinear]
  constructor
  · exact And.left
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n, rfl⟩, ⟨![2 * n 0, n 0], funext fun i => ?_⟩⟩
    fin_cases i <;> simp [Fin.sum_univ_two] <;> ring

/-- The linear set `{(2a, 3b) | a, b ∈ ℕ}` in `ℕ²`. -/
def grid23Linear : GSLinearSet 2 := ⟨![0, 0], [![2, 0], ![0, 3]]⟩

/-- The diagonal `{(x, x) | x ∈ ℕ}` in `ℕ²`. -/
def diagLinear : GSLinearSet 2 := ⟨![0, 0], [![1, 1]]⟩

/-- The LCM diagonal `{(6k, 6k) | k ∈ ℕ}` in `ℕ²`. -/
def diag6Linear : GSLinearSet 2 := ⟨![0, 0], [![6, 6]]⟩

/-- **Concrete witness 2b (non-trivial 2D LCM intersection):**
`{(2a, 3b)} ∩ {(x, x)} = {(6k, 6k)}`. -/
theorem witness_grid23_inter_diag :
    grid23Linear.toSet ∩ diagLinear.toSet = diag6Linear.toSet := by
  ext x
  simp only [Set.mem_inter_iff, GSLinearSet.mem_toSet, grid23Linear, diagLinear, diag6Linear]
  constructor
  · rintro ⟨⟨n, h1⟩, ⟨m, h2⟩⟩
    have hx0 := congrFun h1 0
    have hx1 := congrFun h1 1
    have hy0 := congrFun h2 0
    have hy1 := congrFun h2 1
    simp [Fin.sum_univ_two] at hx0 hx1 hy0 hy1
    refine ⟨![x 0 / 6], funext fun i => ?_⟩
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    refine ⟨⟨![3 * k 0, 2 * k 0], funext fun i => ?_⟩, ⟨![6 * k 0], funext fun i => ?_⟩⟩ <;>
      (fin_cases i <;> simp [Fin.sum_univ_two] <;> ring)

/-- The 3-cone semilinear decomposition of `{(x, y) ∈ ℕ² | 3x + 5y ≥ 8}` above its minimal
elements `(3, 0)`, `(1, 1)`, and `(0, 2)`. -/
def frobenius35ConeSemilinear : GSSemilinearSet 2 :=
  ⟨[GSLinearSet.cone ![3, 0], GSLinearSet.cone ![1, 1], GSLinearSet.cone ![0, 2]]⟩

/-- **Concrete witness 3 (Frobenius-cone decomposition in `ℕ²`):**
`{(x, y) ∈ ℕ² | 8 ≤ 3x + 5y} = cone(3, 0) ∪ cone(1, 1) ∪ cone(0, 2)`. -/
theorem witness_frobenius35_cone :
    {v : Fin 2 → ℕ | 8 ≤ 3 * v 0 + 5 * v 1} = frobenius35ConeSemilinear.toSet := by
  ext v
  simp only [Set.mem_ofPred_eq, GSSemilinearSet.mem_toSet, frobenius35ConeSemilinear,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    GSLinearSet.toSet_cone, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

/-- The 1D Frobenius `(3, 5)` coin set `{3a + 5b | a, b ∈ ℕ} ⊆ ℕ¹` expressed as the explicit
5-component semilinear set `{0} ∪ {3} ∪ {5} ∪ {6} ∪ (8 + ⟨1⟩)`. -/
def frobenius35CoinSemilinear : GSSemilinearSet 1 :=
  ⟨[GSLinearSet.singleton ![0], GSLinearSet.singleton ![3], GSLinearSet.singleton ![5],
    GSLinearSet.singleton ![6], GSLinearSet.cone ![8]]⟩

/-- **Concrete witness 3b (1D Frobenius `(3, 5)` coin theorem & sharpness at `7`):**
`{z ∈ ℕ | ∃ a b, 3a + 5b = z}` lifts to `frobenius35CoinSemilinear`, and `7` is not represented. -/
theorem witness_frobenius35_coin :
    {v : Fin 1 → ℕ | ∃ a b : ℕ, 3 * a + 5 * b = v 0} = frobenius35CoinSemilinear.toSet ∧
    ¬ ∃ a b : ℕ, 3 * a + 5 * b = 7 := by
  refine ⟨?_, by rintro ⟨a, b, h⟩; omega⟩
  ext v
  simp only [Set.mem_ofPred_eq, GSSemilinearSet.mem_toSet, frobenius35CoinSemilinear,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    GSLinearSet.toSet_singleton, Set.mem_singleton_iff, GSLinearSet.toSet_cone, funext_iff,
    Pi.le_def, Fin.forall_fin_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨a, b, h⟩
    rcases b with _ | _ | b <;> omega
  · intro h
    rcases h with h | h | h | h | h
    · exact ⟨0, 0, by omega⟩
    · exact ⟨1, 0, by omega⟩
    · exact ⟨0, 1, by omega⟩
    · exact ⟨2, 0, by omega⟩
    · have hmod : v 0 % 3 = 0 ∨ v 0 % 3 = 1 ∨ v 0 % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · exact ⟨v 0 / 3, 0, by omega⟩
      · exact ⟨(v 0 - 10) / 3, 2, by omega⟩
      · exact ⟨(v 0 - 5) / 3, 1, by omega⟩

/-- The 1D linear set of even numbers `{2n | n ∈ ℕ}` in `ℕ¹`. -/
def evens1DLinear : GSLinearSet 1 := ⟨![0], [![2]]⟩

/-- The 1D linear set of odd numbers `{2n + 1 | n ∈ ℕ}` in `ℕ¹`. -/
def odds1DLinear : GSLinearSet 1 := ⟨![1], [![2]]⟩

/-- **Concrete witness 4 (1D complement):** the complement of `{2n}` in `ℕ¹` is `{2n + 1}`. -/
theorem witness_evens1D_compl : evens1DLinear.toSetᶜ = odds1DLinear.toSet := by
  ext v
  simp only [Set.mem_compl_iff, GSLinearSet.mem_toSet, evens1DLinear, odds1DLinear,
    funext_iff, Fin.forall_fin_one, Pi.add_apply, Matrix.cons_val_zero]
  constructor
  · intro h
    have hodd : v 0 % 2 = 1 := by
      by_contra hne
      exact h ⟨![v 0 / 2], by simp; omega⟩
    exact ⟨![v 0 / 2], by simp; omega⟩
  · rintro ⟨n, hn⟩ ⟨m, hm⟩
    simp at hn hm
    omega

/-! ## Section 7: Flagship Theorem 3 — Decidability, Separations, and Witnesses -/

/-- **Flagship Theorem 3 (`gs66_decidability_and_non_semilinear_separations`):** bundles
1. Presburger-backed decidable equality, containment, emptiness, and membership for concrete
   semilinear sets;
2. sharp non-semilinear and non-Presburger-definable separations (`{(n, n²)}`, `{(n, 2^n)}`,
   `{(a, b, a · b)}`, and `{n²}`);
3. kernel-verified concrete witnesses in `ℕ¹` and `ℕ²`. -/
theorem gs66_decidability_and_non_semilinear_separations :
    -- (1) Decidable equality, containment, emptiness, and membership via Presburger QE:
    ((∀ {k : ℕ} (T₁ T₂ : GSSemilinearSet k),
        decideSemilinearEq T₁ T₂ = true ↔ T₁.toSet = T₂.toSet) ∧
     (∀ {k : ℕ} (T₁ T₂ : GSSemilinearSet k),
        decideSemilinearSubset T₁ T₂ = true ↔ T₁.toSet ⊆ T₂.toSet) ∧
     (∀ {k : ℕ} (T : GSSemilinearSet k),
        decideSemilinearEmpty T = true ↔ T.toSet = ∅) ∧
     (∀ {k : ℕ} (T : GSSemilinearSet k) (x : Fin k → ℕ),
        decideSemilinearMem T x = true ↔ x ∈ T.toSet)) ∧
    -- (2) Sharp non-semilinear / non-Presburger separations:
    (¬ IsSemilinear parabolaSet ∧ ¬ IsPresburgerDefinable parabolaSet ∧
     ¬ IsSemilinear expGraphSet ∧ ¬ IsPresburgerDefinable expGraphSet ∧
     ¬ IsSemilinear mulGraphSet ∧ ¬ IsPresburgerDefinable mulGraphSet ∧
     ¬ IsSemilinear (lift1D squares1D)) ∧
    -- (3) Kernel-verified concrete witnesses in ℕ¹ and ℕ²:
    (evenPairsLinear.toSetᶜ = evenPairsComplSemilinear.toSet ∧
     ray23Linear.toSet ∩ upperConeLinear.toSet = ray23Linear.toSet ∧
     grid23Linear.toSet ∩ diagLinear.toSet = diag6Linear.toSet ∧
     {v : Fin 2 → ℕ | 8 ≤ 3 * v 0 + 5 * v 1} = frobenius35ConeSemilinear.toSet ∧
     ({v : Fin 1 → ℕ | ∃ a b : ℕ, 3 * a + 5 * b = v 0} = frobenius35CoinSemilinear.toSet ∧
      ¬ ∃ a b : ℕ, 3 * a + 5 * b = 7) ∧
     evens1DLinear.toSetᶜ = odds1DLinear.toSet) :=
  ⟨⟨fun T₁ T₂ => decideSemilinearEq_iff T₁ T₂,
    fun T₁ T₂ => decideSemilinearSubset_iff T₁ T₂,
    fun T => decideSemilinearEmpty_iff T,
    fun T x => decideSemilinearMem_iff T x⟩,
   ⟨parabola_not_semilinear, parabola_not_presburger_definable,
    expGraph_not_semilinear, expGraph_not_presburger_definable,
    mulGraph_not_semilinear, mulGraph_not_presburger_definable,
    squares1D_not_semilinear⟩,
   ⟨witness_evenPairs_compl, witness_ray23_inter_upperCone, witness_grid23_inter_diag,
    witness_frobenius35_cone, witness_frobenius35_coin, witness_evens1D_compl⟩⟩

end PNP.GS66PresburgerSemilinearTheorem
