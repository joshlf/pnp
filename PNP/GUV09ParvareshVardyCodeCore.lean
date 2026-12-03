/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parvaresh–Vardy Correlated Polynomial Codes & GUV Multivariate Interpolation (`GUV09ParvareshVardyCodeCore`)

This module formalizes the algebraic core of Venkatesan Guruswami, Christopher Umans, and Salil
Vadhan, *"Unbalanced Expanders and Randomness Extractors from Parvaresh–Vardy Codes"*, *J. ACM*
56(4):Article 20 (2009), `doi:10.1145/1538902.1538904` (preliminary *CCC 2007*,
`doi:10.1109/ccc.2007.38`):

1. **Base-`h` Monomial Indexing (`Section 1`):**
   - `baseHDigit h t j := (t / h ^ j) % h` maps each index `t < K ≤ h ^ m` to an `m`-tuple of
     individual `Z_j`-degrees in `{0, …, h - 1}` whose base-`h` value recovers `t` exactly
     (`sum_baseHDigit_mul_pow`).
   - Indexing `Z`-monomials by `t : Fin K` simultaneously yields both the full `K = h ^ m` box and
     the truncated `K ≤ h ^ m` box needed for arbitrary-subset vertex expansion in
     `GUV09UnbalancedExpanderCore`.
2. **Message Polynomials & Finite-Field Irreducible Non-Vacuity (`Section 2`):**
   - `MsgPoly F n := Fin n → F` with coefficient-to-polynomial embedding `msgToPoly`, proved
     injective modulo any irreducible `E : Polynomial F` of degree `n`
     (`adjoinRoot_mk_msgToPoly_injective`).
   - Unconditional non-vacuity: for every prime `p` and degree `n ≥ 1`, there exists an irreducible
     polynomial of degree `n` over `ZMod p` (`exists_irreducible_zmod`) and over `GaloisField p r`
     (`exists_irreducible_galoisField`), plus an explicit degree-2 witness `X ^ 2 + 1` over `ZMod 3`.
3. **Parvaresh–Vardy `m`-Fold Correlated Encoding & `Γ_PV` (`Section 3`):**
   - `pvCoord E h f j := (msgToPoly f) ^ (h ^ j) % E` and explicit neighbor map
     `pvNeighbor E h m f y := (y, fun j => (pvCoord E h f j).eval y)`.
4. **Multivariate Interpolation & Univariate Vanishing (`Sections 4–5`):**
   - Finite-field cardinality pigeonhole (`exists_nonzero_interpolating_poly`) produces a nonzero
     `Q` of `Y`-degree `< dY` supported on `t : Fin K` vanishing on any target set `T` with
     `|T| < K * dY`.
   - Any message `f` with at least `dY + (n - 1) * (h - 1) * m` neighbors in `T` forces
     `substPV Q E h m f = 0` in `F[Y]` (`substPV_eq_zero_of_agreement`).
   - Factoring out the maximal power `E ^ k` dividing every `Q t` (`factorOutIrredPow`) yields a
     reduced family `Q'` not all divisible by `E` still satisfying `substPV Q' E h m f = 0`.
5. **Lifting to `(𝔽_q[Y]/(E(Y)))[X]` & Exact GUV List-Size Bound (`Section 6`):**
   - Reducing `Q'` modulo `E` yields a nonzero univariate polynomial `liftToAdjoinRoot E Q'` over
     the extension field `AdjoinRoot E` of degree `< K` having `AdjoinRoot.mk E (msgToPoly f)` as
     a root (`eval_liftToAdjoinRoot_eq_zero`).
   - Consequently, strictly fewer than `K` (and in particular at most `h ^ m - 1`) messages can
     have at least `dY + (n - 1) * (h - 1) * m` neighbors in `T`
     (`guv09_pv_list_size_lt_of_agreement`, `guv09_pv_full_neighborhood_list_size_lt`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GUV09ParvareshVardyCodeCore

open scoped BigOperators
open Polynomial

/-! ## Section 1: Base-`h` Digit Representation -/

section BaseHDigits

/-- The `j`-th base-`h` digit `(t / h ^ j) % h` of a natural number `t`. -/
def baseHDigit (h t j : Nat) : Nat :=
  (t / h ^ j) % h

/-- Every base-`h` digit is strictly less than `h` when `1 ≤ h`. -/
theorem baseHDigit_lt {h : Nat} (hh : 1 ≤ h) (t j : Nat) :
    baseHDigit h t j < h :=
  Nat.mod_lt _ (by omega)

/-- Every base-`h` digit is at most `h - 1` when `1 ≤ h`. -/
theorem baseHDigit_le {h : Nat} (hh : 1 ≤ h) (t j : Nat) :
    baseHDigit h t j ≤ h - 1 := by
  have hlt := baseHDigit_lt hh t j
  omega

/-- Reconstructing `t < h ^ m` from its first `m` base-`h` digits. -/
theorem sum_baseHDigit_mul_pow {h : Nat} (hh : 1 ≤ h) :
    ∀ {m t : Nat}, t < h ^ m →
      ∑ j : Fin m, baseHDigit h t (j : Nat) * h ^ (j : Nat) = t := by
  intro m
  induction m with
  | zero =>
    intro t ht
    simp only [pow_zero] at ht
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ m ih =>
    intro t ht
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero]
    have h0 : baseHDigit h t 0 * h ^ 0 = t % h := by
      simp [baseHDigit]
    rw [h0]
    have hshift :
        ∑ i : Fin m, baseHDigit h t (i.succ : Nat) * h ^ (i.succ : Nat) =
          h * ∑ i : Fin m, baseHDigit h (t / h) (i : Nat) * h ^ (i : Nat) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, baseHDigit, pow_succ, Nat.div_div_eq_div_mul, mul_comm (h ^ (i : Nat)) h]
      ring
    rw [hshift]
    have hdiv_lt : t / h < h ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < h)]
      simpa [pow_succ, mul_comm] using ht
    rw [ih hdiv_lt]
    exact Nat.mod_add_div t h

end BaseHDigits

/-! ## Section 2: Message Polynomials, Irreducible Field Extensions, & Non-Vacuity -/

section MsgPolys

/-- A message polynomial of degree `< n` over a field `F`, represented by its coefficient vector. -/
abbrev MsgPoly (F : Type*) (n : Nat) : Type _ := Fin n → F

/-- Embeds a coefficient vector `f : MsgPoly F n` as the univariate polynomial
`∑ i : Fin n, C (f i) * X ^ (i : Nat)`. -/
noncomputable def msgToPoly {F : Type*} [Semiring F] {n : Nat} (f : MsgPoly F n) : Polynomial F :=
  ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : Nat)

/-- Coefficient extraction of `msgToPoly f` at index `k < n`. -/
theorem coeff_msgToPoly_lt {F : Type*} [Semiring F] {n : Nat} (f : MsgPoly F n)
    {k : Nat} (hk : k < n) :
    (msgToPoly f).coeff k = f ⟨k, hk⟩ := by
  unfold msgToPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i : Fin n,
      (Polynomial.C (f i) * Polynomial.X ^ (i : Nat)).coeff k =
        if k = (i : Nat) then f i else 0 := by
    intro i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
  · simp
  · intro i _ hne
    have hval : k ≠ (i : Nat) := fun heq => hne (Fin.ext heq.symm)
    simp [hval]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) hmem

/-- Coefficient extraction of `msgToPoly f` at index `k ≥ n` vanishes. -/
theorem coeff_msgToPoly_ge {F : Type*} [Semiring F] {n : Nat} (f : MsgPoly F n)
    {k : Nat} (hk : n ≤ k) :
    (msgToPoly f).coeff k = 0 := by
  unfold msgToPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : k ≠ (i : Nat) := by omega
  simp [hne]

/-- `msgToPoly` is injective on `MsgPoly F n`. -/
theorem msgToPoly_injective {F : Type*} [Semiring F] (n : Nat) :
    Function.Injective (msgToPoly (F := F) (n := n)) := by
  intro f g hfg
  funext i
  have h := congrArg (fun p => p.coeff (i : Nat)) hfg
  rw [coeff_msgToPoly_lt f i.isLt, coeff_msgToPoly_lt g i.isLt] at h
  exact h

/-- `msgToPoly` preserves zero. -/
@[simp] theorem msgToPoly_zero {F : Type*} [Semiring F] {n : Nat} :
    msgToPoly (0 : MsgPoly F n) = 0 := by
  unfold msgToPoly
  simp

/-- `msgToPoly` is additive. -/
theorem msgToPoly_add {F : Type*} [Semiring F] {n : Nat} (f g : MsgPoly F n) :
    msgToPoly (f + g) = msgToPoly f + msgToPoly g := by
  unfold msgToPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.add_apply, map_add, add_mul]

/-- `msgToPoly` preserves subtraction over a ring. -/
theorem msgToPoly_sub {F : Type*} [Ring F] {n : Nat} (f g : MsgPoly F n) :
    msgToPoly (f - g) = msgToPoly f - msgToPoly g := by
  unfold msgToPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.sub_apply, map_sub, sub_mul]

/-- For `1 ≤ n`, every `msgToPoly f` has `natDegree < n`. -/
theorem natDegree_msgToPoly_lt {F : Type*} [Semiring F] {n : Nat} (hn : 1 ≤ n)
    (f : MsgPoly F n) :
    (msgToPoly f).natDegree < n := by
  by_cases h0 : msgToPoly f = 0
  · rw [h0, Polynomial.natDegree_zero]
    omega
  · by_contra hge
    push Not at hge
    have hlc : (msgToPoly f).coeff (msgToPoly f).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr h0
    exact hlc (coeff_msgToPoly_ge f hge)

/-- Every `msgToPoly f` has `natDegree ≤ n - 1`. -/
theorem natDegree_msgToPoly_le {F : Type*} [Semiring F] {n : Nat} (f : MsgPoly F n) :
    (msgToPoly f).natDegree ≤ n - 1 := by
  cases n with
  | zero =>
    have h0 : msgToPoly f = 0 := by unfold msgToPoly; simp
    rw [h0, Polynomial.natDegree_zero]
  | succ m =>
    have hlt := natDegree_msgToPoly_lt (by omega : 1 ≤ m + 1) f
    omega

/-- Every irreducible polynomial over a field has `natDegree ≥ 1`. -/
theorem one_le_natDegree_of_irreducible {F : Type*} [Field F] {E : Polynomial F}
    (hE : Irreducible E) :
    1 ≤ E.natDegree := by
  have hne : E ≠ 0 := hE.ne_zero
  by_contra hlt
  push Not at hlt
  have hdeg0 : E.natDegree = 0 := by omega
  have hC : E = Polynomial.C (E.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : E.coeff 0 ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hC
    exact hne hC
  have hu : IsUnit E := by
    rw [hC]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  exact hE.not_isUnit hu

/-- Reducing `msgToPoly f` modulo an irreducible polynomial `E` of degree `n` is injective on
`MsgPoly F n`. -/
theorem adjoinRoot_mk_msgToPoly_injective {F : Type*} [Field F] {E : Polynomial F}
    (hE : Irreducible E) :
    Function.Injective (fun f : MsgPoly F E.natDegree => AdjoinRoot.mk E (msgToPoly f)) := by
  intro f g hfg
  dsimp only at hfg
  have hsub0 : AdjoinRoot.mk E (msgToPoly (f - g)) = 0 := by
    rw [msgToPoly_sub, map_sub, hfg, sub_self]
  have hdvd : E ∣ msgToPoly (f - g) := (AdjoinRoot.mk_eq_zero).mp hsub0
  have hfg0 : msgToPoly (f - g) = 0 := by
    by_contra hne
    have hle : E.natDegree ≤ (msgToPoly (f - g)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : (msgToPoly (f - g)).natDegree < E.natDegree :=
      natDegree_msgToPoly_lt (one_le_natDegree_of_irreducible hE) (f - g)
    omega
  have hfg_eq : f - g = 0 := by
    apply msgToPoly_injective E.natDegree
    rw [hfg0, msgToPoly_zero]
  exact sub_eq_zero.mp hfg_eq

/-- For any finite field `F` with a degree-`n` field extension `L` (`Module.finrank F L = n`,
`[Finite L]`), there exists an irreducible polynomial `E : Polynomial F` of degree `n`, realized
as the minimal polynomial of a cyclic generator of `Lˣ`. -/
theorem exists_irreducible_of_finite_extension {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] {n : Nat} (hfin : Module.finrank F L = n) :
    ∃ E : Polynomial F, Irreducible E ∧ E.natDegree = n := by
  have : Fintype L := Fintype.ofFinite L
  have : Module.Finite F L := Module.Finite.of_finite
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  let α : L := (g : L)
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hirr : Irreducible (minpoly F α) := minpoly.irreducible hint
  have htop : IntermediateField.adjoin F ({α} : Set L) = ⊤ := by
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · let ux : Lˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ := hg ux
      have hα_mem : α ∈ IntermediateField.adjoin F ({α} : Set L) :=
        IntermediateField.subset_adjoin F ({α} : Set L) (Set.mem_singleton α)
      have hpow : α ^ k ∈ IntermediateField.adjoin F ({α} : Set L) :=
        zpow_mem hα_mem k
      have hval : α ^ k = x := by
        have h1 : ((g ^ k : Lˣ) : L) = (ux : L) := congrArg Units.val hk
        simpa [α, ux] using h1
      rwa [hval] at hpow
  have hdeg : (minpoly F α).natDegree = n := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [htop] at h1
    have h2 : Module.finrank F (⊤ : IntermediateField F L) = Module.finrank F L :=
      IntermediateField.finrank_top'
    omega
  exact ⟨minpoly F α, hirr, hdeg⟩

/-- **Non-Vacuity over Prime Fields (`ZMod p`):** for every prime `p` and `n ≥ 1`, there exists
an irreducible polynomial `E : Polynomial (ZMod p)` of degree `n`. -/
theorem exists_irreducible_zmod (p : Nat) [Fact p.Prime] (n : Nat) (hn : 1 ≤ n) :
    ∃ E : Polynomial (ZMod p), Irreducible E ∧ E.natDegree = n :=
  exists_irreducible_of_finite_extension (F := ZMod p) (L := GaloisField p n)
    (GaloisField.finrank p (by omega : n ≠ 0))

/-- **Non-Vacuity over Prime-Power Fields (`GaloisField p r`):** for every prime `p`, `r ≥ 1`, and
`n ≥ 1`, there exists an irreducible polynomial `E : Polynomial (GaloisField p r)` of degree `n`. -/
theorem exists_irreducible_galoisField (p r n : Nat) [Fact p.Prime] (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ∃ E : Polynomial (GaloisField p r), Irreducible E ∧ E.natDegree = n := by
  have : NeZero r := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  exact exists_irreducible_of_finite_extension
    (F := GaloisField p r)
    (L := FiniteField.Extension (GaloisField p r) p n)
    (FiniteField.finrank_extension (k := GaloisField p r) (p := p) (n := n))

/-- Concrete sanity witness: `X ^ 2 + 1` is irreducible of degree `2` over `ZMod 3`. -/
theorem irreducible_X_sq_add_one_zmod3 :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) ∧
      (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).natDegree = 2 := by
  let p : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1
  have hdeg : p.natDegree = 2 := by
    dsimp only [p]
    compute_degree!
  have hne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨?_, hdeg⟩
  change Irreducible p
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def] at ha
  have hev : a ^ 2 + 1 = 0 := by
    simpa [p] using ha
  fin_cases a <;> exact absurd hev (by decide)

end MsgPolys

/-! ## Section 3: Parvaresh–Vardy `m`-Fold Correlated Polynomial Encoding & `Γ_PV` -/

section PVEncoding

/-- The `j`-th correlated polynomial `f_j = f ^ (h ^ j) mod E` in the Parvaresh–Vardy encoding
of a message polynomial `f : MsgPoly F n`. -/
noncomputable def pvCoord {F : Type*} [Field F] (E : Polynomial F) (h : Nat) {n : Nat}
    (f : MsgPoly F n) (j : Nat) : Polynomial F :=
  (msgToPoly f) ^ (h ^ j) % E

/-- The `0`-th correlated polynomial equals `msgToPoly f` verbatim when `E` is irreducible of
degree `n`. -/
theorem pvCoord_zero {F : Type*} [Field F] {E : Polynomial F} (hE : Irreducible E)
    (h : Nat) (f : MsgPoly F E.natDegree) :
    pvCoord E h f 0 = msgToPoly f := by
  unfold pvCoord
  simp only [pow_zero, pow_one]
  have h1 := one_le_natDegree_of_irreducible hE
  have hdiv : msgToPoly f = E * (msgToPoly f / E) + msgToPoly f % E :=
    (EuclideanDomain.div_add_mod _ _).symm
  have hdvd : E ∣ msgToPoly f - msgToPoly f % E :=
    ⟨msgToPoly f / E, by
      have := congrArg (fun x => x - msgToPoly f % E) hdiv
      simpa using this⟩
  have hlt1 : (msgToPoly f).natDegree < E.natDegree := natDegree_msgToPoly_lt h1 f
  have hlt2 : (msgToPoly f % E).natDegree < E.natDegree := by
    by_cases hrem : msgToPoly f % E = 0
    · rw [hrem, Polynomial.natDegree_zero]; omega
    · have hdeg := Polynomial.degree_mod_lt (msgToPoly f) hE.ne_zero
      rw [Polynomial.degree_eq_natDegree hrem, Polynomial.degree_eq_natDegree hE.ne_zero] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
  have hsub0 : msgToPoly f - msgToPoly f % E = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hsub_le := Polynomial.natDegree_sub_le (msgToPoly f) (msgToPoly f % E)
    omega
  exact (sub_eq_zero.mp hsub0).symm

/-- Every correlated polynomial `pvCoord E h f j` has `natDegree < E.natDegree`. -/
theorem natDegree_pvCoord_lt {F : Type*} [Field F] {E : Polynomial F} (hE : Irreducible E)
    (h : Nat) {n : Nat} (f : MsgPoly F n) (j : Nat) :
    (pvCoord E h f j).natDegree < E.natDegree := by
  unfold pvCoord
  have h1 := one_le_natDegree_of_irreducible hE
  by_cases hrem : (msgToPoly f) ^ (h ^ j) % E = 0
  · rw [hrem, Polynomial.natDegree_zero]
    omega
  · have hdeg := Polynomial.degree_mod_lt ((msgToPoly f) ^ (h ^ j)) hE.ne_zero
    rw [Polynomial.degree_eq_natDegree hrem, Polynomial.degree_eq_natDegree hE.ne_zero] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

/-- Every correlated polynomial `pvCoord E h f j` has `natDegree ≤ E.natDegree - 1`. -/
theorem natDegree_pvCoord_le {F : Type*} [Field F] {E : Polynomial F} (hE : Irreducible E)
    (h : Nat) {n : Nat} (f : MsgPoly F n) (j : Nat) :
    (pvCoord E h f j).natDegree ≤ E.natDegree - 1 := by
  have hlt := natDegree_pvCoord_lt hE h f j
  omega

/-- Modulo `E`, the `j`-th correlated polynomial equals `(f mod E) ^ (h ^ j)` in `AdjoinRoot E`. -/
theorem adjoinRoot_mk_pvCoord {F : Type*} [Field F] (E : Polynomial F) (h : Nat) {n : Nat}
    (f : MsgPoly F n) (j : Nat) :
    AdjoinRoot.mk E (pvCoord E h f j) = (AdjoinRoot.mk E (msgToPoly f)) ^ (h ^ j) := by
  unfold pvCoord
  have hdiv : (msgToPoly f) ^ (h ^ j) = E * ((msgToPoly f) ^ (h ^ j) / E) +
      (msgToPoly f) ^ (h ^ j) % E := (EuclideanDomain.div_add_mod _ _).symm
  have hmk : AdjoinRoot.mk E ((msgToPoly f) ^ (h ^ j)) =
      AdjoinRoot.mk E ((msgToPoly f) ^ (h ^ j) % E) := by
    conv_lhs => rw [hdiv]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add]
  rw [← hmk, map_pow]

/-- The explicit GUV Parvaresh–Vardy bipartite neighbor map
`Γ_PV(f, y) = (y, f_0(y), f_1(y), …, f_{m-1}(y)) ∈ F × (Fin m → F)`. -/
noncomputable def pvNeighbor {F : Type*} [Field F] (E : Polynomial F) (h m : Nat) {n : Nat}
    (f : MsgPoly F n) (y : F) : F × (Fin m → F) :=
  (y, fun j : Fin m => (pvCoord E h f (j : Nat)).eval y)

/-- Cardinality of the left vertex set `MsgPoly F n` equals `|F| ^ n`. -/
theorem card_msgPoly (F : Type*) [Fintype F] (n : Nat) :
    Fintype.card (MsgPoly F n) = (Fintype.card F) ^ n := by
  simp [MsgPoly]

/-- Cardinality of the right vertex set `F × (Fin m → F)` equals `|F| ^ (m + 1)`. -/
theorem card_pvRight (F : Type*) [Fintype F] (m : Nat) :
    Fintype.card (F × (Fin m → F)) = (Fintype.card F) ^ (m + 1) := by
  simp [pow_succ, mul_comm]

end PVEncoding

/-! ## Section 4: Multivariate Interpolation via Finite-Field Pigeonhole -/

section MultivariateInterpolation

/-- Coefficient table for a multivariate polynomial `Q(Y, Z_0, …, Z_{m-1})` with `Y`-degree `< dY`
and `Z`-monomials indexed by `t : Fin K` (where `K ≤ h ^ m`). -/
abbrev CoeffBox (F : Type*) (K dY : Nat) : Type _ := Fin K → Fin dY → F

/-- Converts a `CoeffBox F K dY` into a family `Q : Fin K → Polynomial F` of `Y`-polynomials
of degree `< dY`. -/
noncomputable def boxToPolyFamily {F : Type*} [Semiring F] {K dY : Nat}
    (c : CoeffBox F K dY) : Fin K → Polynomial F :=
  fun t => msgToPoly (c t)

/-- Evaluates a `Z`-monomial family `Q : Fin K → Polynomial F` at a right-side point
`p = (y, z) ∈ F × (Fin m → F)` using base-`h` exponent tuples `baseHDigit h t`. -/
noncomputable def evalPolyFamily {F : Type*} [CommSemiring F] {K : Nat}
    (Q : Fin K → Polynomial F) (h m : Nat) (p : F × (Fin m → F)) : F :=
  ∑ t : Fin K, (Q t).eval p.1 * ∏ j : Fin m, (p.2 j) ^ (baseHDigit h (t : Nat) (j : Nat))

/-- `evalPolyFamily (boxToPolyFamily c)` is additive in `c`. -/
theorem evalPolyFamily_boxToPolyFamily_sub {F : Type*} [CommRing F] {K dY : Nat}
    (c₁ c₂ : CoeffBox F K dY) (h m : Nat) (p : F × (Fin m → F)) :
    evalPolyFamily (boxToPolyFamily (c₁ - c₂)) h m p =
      evalPolyFamily (boxToPolyFamily c₁) h m p - evalPolyFamily (boxToPolyFamily c₂) h m p := by
  unfold evalPolyFamily boxToPolyFamily
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Pi.sub_apply, msgToPoly_sub, Polynomial.eval_sub, sub_mul]

/-- **GUV Multivariate Interpolation Lemma:**
Given any finite target set `T : Finset (F × (Fin m → F))` with `T.card < K * dY`, there exists a
nonzero coefficient box `c : CoeffBox F K dY` whose polynomial `Q = boxToPolyFamily c` vanishes at
every point `p ∈ T`. -/
theorem exists_nonzero_interpolating_poly {F : Type*} [Field F] [Fintype F]
    {K dY m : Nat} (h : Nat) (T : Finset (F × (Fin m → F))) (hT : T.card < K * dY) :
    ∃ c : CoeffBox F K dY, c ≠ 0 ∧
      ∀ p ∈ T, evalPolyFamily (boxToPolyFamily c) h m p = 0 := by
  classical
  let evalMap : CoeffBox F K dY → ({p : F × (Fin m → F) // p ∈ T} → F) :=
    fun c ⟨p, _⟩ => evalPolyFamily (boxToPolyFamily c) h m p
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcard_dom : Fintype.card (CoeffBox F K dY) = (Fintype.card F) ^ (K * dY) := by
    simp only [CoeffBox, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  have hcard_cod : Fintype.card ({p : F × (Fin m → F) // p ∈ T} → F) = (Fintype.card F) ^ T.card := by
    simp [Fintype.card_coe]
  have hlt : Fintype.card ({p : F × (Fin m → F) // p ∈ T} → F) < Fintype.card (CoeffBox F K dY) := by
    rw [hcard_cod, hcard_dom]
    exact Nat.pow_lt_pow_right (by omega : 1 < Fintype.card F) hT
  obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt evalMap hlt
  refine ⟨c₁ - c₂, sub_ne_zero.mpr hne, fun p hp => ?_⟩
  rw [evalPolyFamily_boxToPolyFamily_sub]
  have hp_eq : evalMap c₁ ⟨p, hp⟩ = evalMap c₂ ⟨p, hp⟩ := congrFun heq ⟨p, hp⟩
  dsimp only [evalMap] at hp_eq
  rw [hp_eq, sub_self]

end MultivariateInterpolation

/-! ## Section 5: Univariate Substitution, Degree Bound, Vanishing, & `E`-Divisibility Reduction -/

section UnivariateVanishing

/-- Substitutes the Parvaresh–Vardy correlated polynomials `pvCoord E h f` into the `Z`-variables
of `Q : Fin K → Polynomial F`, producing a univariate polynomial in `F[Y]`. -/
noncomputable def substPV {F : Type*} [Field F] {K : Nat} (Q : Fin K → Polynomial F)
    (E : Polynomial F) (h m : Nat) {n : Nat} (f : MsgPoly F n) : Polynomial F :=
  ∑ t : Fin K, Q t * ∏ j : Fin m, (pvCoord E h f (j : Nat)) ^ (baseHDigit h (t : Nat) (j : Nat))

/-- Evaluating `substPV Q E h m f` at `y : F` equals evaluating `Q` at `pvNeighbor E h m f y`. -/
theorem eval_substPV {F : Type*} [Field F] {K : Nat} (Q : Fin K → Polynomial F)
    (E : Polynomial F) (h m : Nat) {n : Nat} (f : MsgPoly F n) (y : F) :
    (substPV Q E h m f).eval y = evalPolyFamily Q h m (pvNeighbor E h m f y) := by
  unfold substPV evalPolyFamily pvNeighbor
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.eval_pow]

/-- Degree bound for a product of `m` polynomials of degree `≤ d` raised to powers `≤ h - 1`. -/
private theorem natDegree_prod_pvCoord_pow_le {F : Type*} [Field F] {E : Polynomial F}
    (hE : Irreducible E) {h : Nat} (hh : 1 ≤ h) (m : Nat) {n : Nat} (f : MsgPoly F n) (t : Nat) :
    (∏ j : Fin m, (pvCoord E h f (j : Nat)) ^ (baseHDigit h t (j : Nat))).natDegree ≤
      (E.natDegree - 1) * (h - 1) * m := by
  calc
    (∏ j : Fin m, (pvCoord E h f (j : Nat)) ^ (baseHDigit h t (j : Nat))).natDegree
        ≤ ∑ j : Fin m, ((pvCoord E h f (j : Nat)) ^ (baseHDigit h t (j : Nat))).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ j : Fin m, baseHDigit h t (j : Nat) * (pvCoord E h f (j : Nat)).natDegree := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Polynomial.natDegree_pow_le
    _ ≤ ∑ _j : Fin m, (h - 1) * (E.natDegree - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Nat.mul_le_mul (baseHDigit_le hh t (j : Nat)) (natDegree_pvCoord_le hE h f (j : Nat))
    _ = (E.natDegree - 1) * (h - 1) * m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-- Exact `Y`-degree upper bound for `substPV (boxToPolyFamily c) E h m f`:
`natDegree ≤ (dY - 1) + (E.natDegree - 1) * (h - 1) * m`. -/
theorem natDegree_substPV_le {F : Type*} [Field F] {K dY m : Nat}
    (c : CoeffBox F K dY) {E : Polynomial F} (hE : Irreducible E)
    {h : Nat} (hh : 1 ≤ h) {n : Nat} (f : MsgPoly F n) :
    (substPV (boxToPolyFamily c) E h m f).natDegree ≤
      (dY - 1) + (E.natDegree - 1) * (h - 1) * m := by
  unfold substPV
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
  calc
    (boxToPolyFamily c t *
        ∏ j : Fin m, (pvCoord E h f (j : Nat)) ^ (baseHDigit h (t : Nat) (j : Nat))).natDegree
        ≤ (boxToPolyFamily c t).natDegree +
            (∏ j : Fin m, (pvCoord E h f (j : Nat)) ^ (baseHDigit h (t : Nat) (j : Nat))).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ (dY - 1) + (E.natDegree - 1) * (h - 1) * m :=
          Nat.add_le_add (natDegree_msgToPoly_le (c t))
            (natDegree_prod_pvCoord_pow_le hE hh m f (t : Nat))

/-- **GUV Univariate Vanishing Lemma (Agreement Form):**
If `Q = boxToPolyFamily c` vanishes on `T` and message `f` has at least
`dY + (E.natDegree - 1) * (h - 1) * m` neighbors `pvNeighbor E h m f y ∈ T`, then the substituted
univariate polynomial `substPV Q E h m f` is identically zero in `F[Y]`. -/
theorem substPV_eq_zero_of_agreement {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {K dY m : Nat} (c : CoeffBox F K dY) {E : Polynomial F} (hE : Irreducible E)
    {h : Nat} (hh : 1 ≤ h) (hdY : 1 ≤ dY)
    (T : Finset (F × (Fin m → F)))
    (hvan : ∀ p ∈ T, evalPolyFamily (boxToPolyFamily c) h m p = 0)
    (f : MsgPoly F E.natDegree)
    (hagree : dY + (E.natDegree - 1) * (h - 1) * m ≤
      (Finset.univ.filter fun y : F => pvNeighbor E h m f y ∈ T).card) :
    substPV (boxToPolyFamily c) E h m f = 0 := by
  by_contra hne
  let P := substPV (boxToPolyFamily c) E h m f
  let goodY : Finset F := Finset.univ.filter fun y : F => pvNeighbor E h m f y ∈ T
  have hsub : goodY ⊆ P.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    have hmem : pvNeighbor E h m f y ∈ T := (Finset.mem_filter.mp hy).2
    simpa only [P, eval_substPV] using hvan _ hmem
  have hcard_le : goodY.card ≤ P.natDegree := by
    calc
      goodY.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hdeg_le : P.natDegree ≤ (dY - 1) + (E.natDegree - 1) * (h - 1) * m :=
    natDegree_substPV_le c hE hh f
  have hagree' : dY + (E.natDegree - 1) * (h - 1) * m ≤ goodY.card := hagree
  omega

/-- **GUV Univariate Vanishing Lemma (Full-Neighborhood Corollary):**
If every neighbor `pvNeighbor E h m f y` (`y ∈ F`) belongs to `T` and
`dY + (E.natDegree - 1) * (h - 1) * m ≤ Fintype.card F`, then `substPV Q E h m f = 0`. -/
theorem substPV_eq_zero_of_full_neighborhood {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {K dY m : Nat} (c : CoeffBox F K dY) {E : Polynomial F} (hE : Irreducible E)
    {h : Nat} (hh : 1 ≤ h) (hdY : 1 ≤ dY)
    (T : Finset (F × (Fin m → F)))
    (hvan : ∀ p ∈ T, evalPolyFamily (boxToPolyFamily c) h m p = 0)
    (f : MsgPoly F E.natDegree)
    (hfull : ∀ y : F, pvNeighbor E h m f y ∈ T)
    (hq : dY + (E.natDegree - 1) * (h - 1) * m ≤ Fintype.card F) :
    substPV (boxToPolyFamily c) E h m f = 0 := by
  refine substPV_eq_zero_of_agreement c hE hh hdY T hvan f ?_
  have hfilt : (Finset.univ.filter fun y : F => pvNeighbor E h m f y ∈ T) = Finset.univ := by
    ext y
    simp [hfull y]
  rw [hfilt, Finset.card_univ]
  exact hq

/-- **Dividing Out the Maximal Power of `E`:**
Given an irreducible polynomial `E : Polynomial F` and a nonzero family `Q : Fin K → Polynomial F`,
there exist `k : Nat` and a reduced family `Q' : Fin K → Polynomial F` such that every
`Q t = E ^ k * Q' t` and at least one `Q' t₀` is not divisible by `E`. -/
theorem factorOutIrredPow {F : Type*} [Field F] {K : Nat} {E : Polynomial F}
    (hE : Irreducible E) (Q : Fin K → Polynomial F) (hQ : ∃ t : Fin K, Q t ≠ 0) :
    ∃ (k : Nat) (Q' : Fin K → Polynomial F),
      (∀ t : Fin K, Q t = E ^ k * Q' t) ∧ (∃ t : Fin K, ¬ (E ∣ Q' t)) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hQ
  let P : Nat → Prop := fun k => ∀ t : Fin K, E ^ k ∣ Q t
  have hP0 : P 0 := fun t => by simp
  have hbound : ∀ k : Nat, P k → k ≤ (Q t₀).natDegree := by
    intro k hk
    have hdvd : E ^ k ∣ Q t₀ := hk t₀
    have hdeg_le : (E ^ k).natDegree ≤ (Q t₀).natDegree := Polynomial.natDegree_le_of_dvd hdvd ht₀
    have hdeg_pow : (E ^ k).natDegree = k * E.natDegree := Polynomial.natDegree_pow E k
    have hE1 : 1 ≤ E.natDegree := one_le_natDegree_of_irreducible hE
    nlinarith
  let kMax := Nat.findGreatest P (Q t₀).natDegree
  have hkMax : P kMax := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax_not : ¬ P (kMax + 1) := by
    intro hsucc
    have hle : kMax + 1 ≤ (Q t₀).natDegree := hbound (kMax + 1) hsucc
    have hge : kMax + 1 ≤ kMax := Nat.le_findGreatest hle hsucc
    omega
  choose Q' hQ' using hkMax
  refine ⟨kMax, Q', hQ', ?_⟩
  by_contra hall
  push Not at hall
  apply hmax_not
  intro t
  obtain ⟨r, hr⟩ := hall t
  refine ⟨r, ?_⟩
  rw [hQ' t, hr, pow_succ]
  ring

/-- Factoring out `E ^ k` preserves `substPV Q E h m f = 0`. -/
theorem substPV_reduced_eq_zero {F : Type*} [Field F] {K m : Nat}
    {E : Polynomial F} (hE : Irreducible E) {h : Nat} {n : Nat}
    {Q Q' : Fin K → Polynomial F} {k : Nat}
    (hfac : ∀ t : Fin K, Q t = E ^ k * Q' t)
    {f : MsgPoly F n} (hzero : substPV Q E h m f = 0) :
    substPV Q' E h m f = 0 := by
  have hmul : substPV Q E h m f = E ^ k * substPV Q' E h m f := by
    unfold substPV
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hfac t, mul_assoc]
  rw [hmul] at hzero
  have hEk : E ^ k ≠ 0 := pow_ne_zero k hE.ne_zero
  exact (mul_eq_zero.mp hzero).resolve_left hEk

end UnivariateVanishing

/-! ## Section 6: Lifting to `(𝔽_q[Y]/(E(Y)))[X]` & Exact GUV List-Size Bound -/

section LiftAndListSize

/-- Lifts a reduced polynomial family `Q' : Fin K → Polynomial F` into the univariate polynomial
ring `(AdjoinRoot E)[X]` by mapping `Q' t ↦ (Q' t mod E) * X ^ t`. -/
noncomputable def liftToAdjoinRoot {F : Type*} [Field F] {K : Nat}
    (E : Polynomial F) (Q' : Fin K → Polynomial F) : Polynomial (AdjoinRoot E) :=
  ∑ t : Fin K, Polynomial.C (AdjoinRoot.mk E (Q' t)) * Polynomial.X ^ (t : Nat)

/-- Coefficient of `X ^ r` (`r < K`) in `liftToAdjoinRoot E Q'` is `AdjoinRoot.mk E (Q' r)`. -/
theorem coeff_liftToAdjoinRoot_lt {F : Type*} [Field F] {K : Nat}
    (E : Polynomial F) (Q' : Fin K → Polynomial F) {r : Nat} (hr : r < K) :
    (liftToAdjoinRoot E Q').coeff r = AdjoinRoot.mk E (Q' ⟨r, hr⟩) := by
  unfold liftToAdjoinRoot
  exact coeff_msgToPoly_lt (fun t : Fin K => AdjoinRoot.mk E (Q' t)) hr

/-- `liftToAdjoinRoot E Q'` has `natDegree < K` whenever `1 ≤ K`. -/
theorem natDegree_liftToAdjoinRoot_lt {F : Type*} [Field F] {K : Nat} (hK : 1 ≤ K)
    (E : Polynomial F) (Q' : Fin K → Polynomial F) :
    (liftToAdjoinRoot E Q').natDegree < K := by
  unfold liftToAdjoinRoot
  exact natDegree_msgToPoly_lt hK (fun t : Fin K => AdjoinRoot.mk E (Q' t))

/-- If some `Q' t₀` is not divisible by `E`, then `liftToAdjoinRoot E Q'` is nonzero in
`(AdjoinRoot E)[X]`. -/
theorem liftToAdjoinRoot_ne_zero {F : Type*} [Field F] {K : Nat}
    (E : Polynomial F) (Q' : Fin K → Polynomial F)
    (hndvd : ∃ t : Fin K, ¬ (E ∣ Q' t)) :
    liftToAdjoinRoot E Q' ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := hndvd
  intro hzero
  have hc : (liftToAdjoinRoot E Q').coeff (t₀ : Nat) = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  rw [coeff_liftToAdjoinRoot_lt E Q' t₀.isLt] at hc
  exact ht₀ ((AdjoinRoot.mk_eq_zero).mp hc)

/-- **Root-Lifting Identity:**
When `1 ≤ h` and `K ≤ h ^ m`, evaluating `liftToAdjoinRoot E Q'` at `AdjoinRoot.mk E (msgToPoly f)`
equals `AdjoinRoot.mk E (substPV Q' E h m f)`. In particular, `substPV Q' E h m f = 0` implies that
`AdjoinRoot.mk E (msgToPoly f)` is a root of `liftToAdjoinRoot E Q'`. -/
theorem eval_liftToAdjoinRoot_eq_mk_substPV {F : Type*} [Field F] {K m : Nat}
    (E : Polynomial F) (Q' : Fin K → Polynomial F)
    {h : Nat} (hh : 1 ≤ h) (hK : K ≤ h ^ m) {n : Nat} (f : MsgPoly F n) :
    (liftToAdjoinRoot E Q').eval (AdjoinRoot.mk E (msgToPoly f)) =
      AdjoinRoot.mk E (substPV Q' E h m f) := by
  unfold liftToAdjoinRoot substPV
  rw [Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_prod]
  congr 1
  have hprod :
      ∏ j : Fin m, AdjoinRoot.mk E
          ((pvCoord E h f (j : Nat)) ^ (baseHDigit h (t : Nat) (j : Nat))) =
        ∏ j : Fin m,
          (AdjoinRoot.mk E (msgToPoly f)) ^ (baseHDigit h (t : Nat) (j : Nat) * h ^ (j : Nat)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, adjoinRoot_mk_pvCoord, ← pow_mul, mul_comm]
  rw [hprod, Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (sum_baseHDigit_mul_pow hh (lt_of_lt_of_le t.isLt hK)).symm

/-- **GUV List-Size Bound (Agreement Form, Theorem 3.3 / Lemma 3.4):**
Let `E : Polynomial F` be irreducible of degree `n = E.natDegree`, `1 ≤ h`, `1 ≤ dY`, `K ≤ h ^ m`,
and let `T : Finset (F × (Fin m → F))` satisfy `T.card < K * dY`. Then the set of messages
`f : MsgPoly F n` having at least `dY + (n - 1) * (h - 1) * m` neighbors `pvNeighbor E h m f y ∈ T`
has cardinality strictly less than `K` (and hence at most `h ^ m - 1`). -/
theorem guv09_pv_list_size_lt_of_agreement {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {K dY m h : Nat}
    (hh : 1 ≤ h) (hdY : 1 ≤ dY) (hK : K ≤ h ^ m)
    (T : Finset (F × (Fin m → F))) (hT : T.card < K * dY) :
    (Finset.univ.filter fun f : MsgPoly F E.natDegree =>
      dY + (E.natDegree - 1) * (h - 1) * m ≤
        (Finset.univ.filter fun y : F => pvNeighbor E h m f y ∈ T).card).card < K := by
  classical
  have hKpos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, zero_mul] at hT
    omega
  obtain ⟨c, hc_ne, hvan⟩ := exists_nonzero_interpolating_poly (K := K) (dY := dY) (m := m) h T hT
  have hQ_ne : ∃ t : Fin K, boxToPolyFamily c t ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc_ne
    funext t
    exact msgToPoly_injective dY (by simpa [boxToPolyFamily] using hall t)
  obtain ⟨k, Q', hfac, hndvd⟩ := factorOutIrredPow hE (boxToPolyFamily c) hQ_ne
  have : Fact (Irreducible E) := ⟨hE⟩
  let R : Polynomial (AdjoinRoot E) := liftToAdjoinRoot E Q'
  have hR_ne : R ≠ 0 := liftToAdjoinRoot_ne_zero E Q' hndvd
  let L : Finset (MsgPoly F E.natDegree) :=
    Finset.univ.filter fun f : MsgPoly F E.natDegree =>
      dY + (E.natDegree - 1) * (h - 1) * m ≤
        (Finset.univ.filter fun y : F => pvNeighbor E h m f y ∈ T).card
  have hinj : Set.InjOn (fun f : MsgPoly F E.natDegree => AdjoinRoot.mk E (msgToPoly f)) L :=
    fun f _ g _ hfg => adjoinRoot_mk_msgToPoly_injective hE hfg
  have hmaps : L.image (fun f => AdjoinRoot.mk E (msgToPoly f)) ⊆ R.roots.toFinset := by
    intro ξ hξ
    obtain ⟨f, hfL, rfl⟩ := Finset.mem_image.mp hξ
    have hagree := (Finset.mem_filter.mp hfL).2
    have hsub0 : substPV (boxToPolyFamily c) E h m f = 0 :=
      substPV_eq_zero_of_agreement c hE hh hdY T hvan f hagree
    have hsub0' : substPV Q' E h m f = 0 := substPV_reduced_eq_zero hE hfac hsub0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    rw [show R.eval (AdjoinRoot.mk E (msgToPoly f)) = AdjoinRoot.mk E (substPV Q' E h m f) from
      eval_liftToAdjoinRoot_eq_mk_substPV E Q' hh hK f, hsub0', map_zero]
  have hcard_L : L.card ≤ R.natDegree := by
    calc
      L.card = (L.image (fun f => AdjoinRoot.mk E (msgToPoly f))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hmaps
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
  exact lt_of_le_of_lt hcard_L (natDegree_liftToAdjoinRoot_lt hKpos E Q')

/-- **GUV Full-Neighborhood List-Size Bound (`< K ≤ h ^ m`):**
Under `dY + (E.natDegree - 1) * (h - 1) * m ≤ Fintype.card F` and `T.card < K * dY` (`K ≤ h ^ m`),
strictly fewer than `K` messages have their entire `Γ_PV`-neighborhood contained in `T`. -/
theorem guv09_pv_full_neighborhood_list_size_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {K dY m h : Nat}
    (hh : 1 ≤ h) (hdY : 1 ≤ dY) (hK : K ≤ h ^ m)
    (hq : dY + (E.natDegree - 1) * (h - 1) * m ≤ Fintype.card F)
    (T : Finset (F × (Fin m → F))) (hT : T.card < K * dY) :
    (Finset.univ.filter fun f : MsgPoly F E.natDegree =>
      ∀ y : F, pvNeighbor E h m f y ∈ T).card < K := by
  have hsub :
      (Finset.univ.filter fun f : MsgPoly F E.natDegree => ∀ y : F, pvNeighbor E h m f y ∈ T) ⊆
      (Finset.univ.filter fun f : MsgPoly F E.natDegree =>
        dY + (E.natDegree - 1) * (h - 1) * m ≤
          (Finset.univ.filter fun y : F => pvNeighbor E h m f y ∈ T).card) := by
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, ?_⟩
    have hfilt : (Finset.univ.filter fun y : F => pvNeighbor E h m f y ∈ T) = Finset.univ := by
      ext y
      simp [hf.2 y]
    rw [hfilt, Finset.card_univ]
    exact hq
  exact lt_of_le_of_lt (Finset.card_le_card hsub)
    (guv09_pv_list_size_lt_of_agreement hE hh hdY hK T hT)

/-- **GUV Full-Box List-Size Bound (`≤ h ^ m - 1`):**
Specializing `K = h ^ m`, strictly fewer than `h ^ m` messages (i.e., at most `h ^ m - 1`) have
their entire `Γ_PV`-neighborhood contained in any target set `T` of size `< h ^ m * dY`. -/
theorem guv09_pv_list_size_le_h_pow_sub_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {dY m h : Nat}
    (hh : 1 ≤ h) (hdY : 1 ≤ dY)
    (hq : dY + (E.natDegree - 1) * (h - 1) * m ≤ Fintype.card F)
    (T : Finset (F × (Fin m → F))) (hT : T.card < h ^ m * dY) :
    (Finset.univ.filter fun f : MsgPoly F E.natDegree =>
      ∀ y : F, pvNeighbor E h m f y ∈ T).card ≤ h ^ m - 1 := by
  have hlt := guv09_pv_full_neighborhood_list_size_lt hE hh hdY le_rfl hq T hT
  omega

end LiftAndListSize

end PNP.GUV09ParvareshVardyCodeCore
